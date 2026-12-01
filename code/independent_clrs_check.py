"""Generate and replay rational-key witnesses for the paper, or run the finite experiments."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from pathlib import Path
import argparse
import json
import re
import sys

class Node:
    def __init__(self,k=None,c='B'): self.k=k; self.c=c; self.l=self.r=self.p=None

class RB:
    def __init__(self,t=None):
        self.nil=Node(); self.nil.l=self.nil.r=self.nil.p=self.nil
        self.events=[]; self.tags=Counter(); self.ops=[]; self.P=0; self.Q=0; self.A=0; self.active=set()
        def load(t,p):
            if t is None:return self.nil
            c,k,l,r=t; n=Node(k,c); n.p=p; n.l=load(l,n); n.r=load(r,n); return n
        self.root=load(t,self.nil); self.boundary()
    def snap(self,n=None):
        if n is None:n=self.root
        if n is self.nil:return None
        return (n.c,n.k,self.snap(n.l),self.snap(n.r))
    def find(self,k):
        n=self.root
        while n is not self.nil and n.k!=k:n=n.l if k<n.k else n.r
        assert n is not self.nil, ('missing',k)
        return n
    def nodes(self,n=None):
        if n is None:n=self.root
        if n is self.nil:return []
        return self.nodes(n.l)+[n]+self.nodes(n.r)
    def validate(self):
        assert self.root.c=='B', 'the root must be black'
        def go(n,lo=None,hi=None):
            if n is self.nil:return 0
            assert (lo is None or lo<n.k) and (hi is None or n.k<hi), f'invalid BST order at key {n.k}'
            if n.c=='R':assert n.l.c==n.r.c=='B', f'red child of red node at key {n.k}'
            a=go(n.l,lo,n.k); b=go(n.r,n.k,hi); assert a==b, f'unequal child black heights at key {n.k}: {a} and {b}'
            return a+(n.c=='B')
        return go(self.root)
    def boundary(self):
        self.validate(); ks={n.k for n in self.nodes()}; self.P=max(self.P,len(ks)); self.Q=max(self.Q,len(ks & self.active))
    def event(self,tag,x=None):
        self.tags[tag]+=1
        self.events.append({'tag':tag,'focus':self.snap(x) if x is not None else None,'parent':None if x is None or x.p is self.nil else x.p.k})
    def left(self,x):
        y=x.r; assert y is not self.nil
        x.r=y.l
        if y.l is not self.nil:y.l.p=x
        y.p=x.p
        if x.p is self.nil:self.root=y
        elif x is x.p.l:x.p.l=y
        else:x.p.r=y
        y.l=x; x.p=y
    def right(self,x):
        y=x.l; assert y is not self.nil
        x.l=y.r
        if y.r is not self.nil:y.r.p=x
        y.p=x.p
        if x.p is self.nil:self.root=y
        elif x is x.p.r:x.p.r=y
        else:x.p.l=y
        y.r=x; x.p=y
    def insert(self,k):
        p=self.nil; x=self.root
        while x is not self.nil:
            p=x; assert k!=x.k; x=x.l if k<x.k else x.r
        z=Node(k,'R'); z.l=z.r=self.nil; z.p=p
        if p is self.nil:self.root=z
        elif k<p.k:p.l=z
        else:p.r=z
        while True:
            self.event('insert_focus',z)
            if z.p.c!='R':break
            g=z.p.p
            if z.p is g.l:
                y=g.r
                if y.c=='R':
                    self.event('insert_uncle_red_left',z); z.p.c=y.c='B'; g.c='R'; z=g
                else:
                    if z is z.p.r:
                        self.event('insert_triangle_left',z); z=z.p; self.left(z)
                    self.event('insert_line_left',z); z.p.c='B'; z.p.p.c='R'; self.right(z.p.p)
            else:
                y=g.l
                if y.c=='R':
                    self.event('insert_uncle_red_right',z); z.p.c=y.c='B'; g.c='R'; z=g
                else:
                    if z is z.p.l:
                        self.event('insert_triangle_right',z); z=z.p; self.right(z)
                    self.event('insert_line_right',z); z.p.c='B'; z.p.p.c='R'; self.left(z.p.p)
        self.root.c='B'; self.ops.append(('I',k)); self.boundary()
    def transplant(self,u,v):
        if u.p is self.nil:self.root=v
        elif u is u.p.l:u.p.l=v
        else:u.p.r=v
        v.p=u.p
    def delete(self,k):
        z=self.find(k); assert z.l is self.nil or z.r is self.nil, ('two_child_branch',k)
        # Exactly the zero/one-child CLRS subcase used in the paper.
        c=z.c; x=z.r if z.l is self.nil else z.l
        self.transplant(z,x)
        if c=='B':
            while x is not self.root and x.c=='B':
                self.event('delete_boundary',x)
                if x is x.p.l:
                    w=x.p.r
                    if w.c=='R':
                        self.event('delete_red_sibling_left',x); w.c='B'; x.p.c='R'; self.left(x.p); w=x.p.r
                    if w.l.c==w.r.c=='B':
                        self.event('delete_push_left',x); assert w is not self.nil; w.c='R'; x=x.p
                    else:
                        if w.r.c=='B':
                            self.event('delete_near_left',x); w.l.c='B'; w.c='R'; self.right(w); w=x.p.r
                        self.event('delete_far_left',x); w.c=x.p.c; x.p.c='B'; w.r.c='B'; self.left(x.p); x=self.root
                else:
                    w=x.p.l
                    if w.c=='R':
                        self.event('delete_red_sibling_right',x); w.c='B'; x.p.c='R'; self.right(x.p); w=x.p.l
                    if w.r.c==w.l.c=='B':
                        self.event('delete_push_right',x); assert w is not self.nil; w.c='R'; x=x.p
                    else:
                        if w.l.c=='B':
                            self.event('delete_near_right',x); w.r.c='B'; w.c='R'; self.left(w); w=x.p.l
                        self.event('delete_far_right',x); w.c=x.p.c; x.p.c='B'; w.l.c='B'; self.right(x.p); x=self.root
            if x.c=='R':self.event('delete_red_absorb',x)
            elif x is self.root:self.event('delete_root_exit',x)
            x.c='B'
        self.root.c='B'; self.ops.append(('D',k)); self.boundary()

# Colored shapes have no labels. Literal trees use (color,key,left,right).
def E(h):return None if h==0 else ('B',E(h-1),E(h-1))
def U(h):return None if h==0 else ('B',E(h-1),('R',E(h-1),U(h-1)))
def label(s):
    i=0
    def go(s):
        nonlocal i
        if s is None:return None
        c,l,r=s; l=go(l); i+=1; k=F(i); r=go(r); return (c,k,l,r)
    return go(s)
def rootblack(t):return t is None or t[0]=='B'
def shapeE(t,h):return t is None if h==0 else t is not None and t[0]=='B' and shapeE(t[2],h-1) and shapeE(t[3],h-1)
def shapeU(t,h):return t is None if h==0 else t is not None and t[0]=='B' and shapeE(t[2],h-1) and t[3] is not None and t[3][0]=='R' and shapeE(t[3][2],h-1) and shapeU(t[3][3],h-1)
def keys(t):return [] if t is None else keys(t[2])+[t[1]]+keys(t[3])
def core(t):return None if t is None else ('B',t[1],t[2],t[3][2])
def hole(t,p):
    if not p:return t
    return hole(t[2 if p[0]=='L' else 3],p[1:])
def context(t,p):
    if not p:return 'HOLE'
    c,k,l,r=t
    return (c,k,context(l,p[1:]),r) if p[0]=='L' else (c,k,l,context(r,p[1:]))
def supply(t,p,m):
    lo=None; hi=None; n=t
    for side in p:
        if side=='L':hi=n[1]; n=n[2]
        else:lo=n[1]; n=n[3]
    a=max(keys(n)) if n is not None else (lo if lo is not None else (hi-1 if hi is not None else F(0)))
    b=hi if hi is not None else a+1
    return [a+(b-a)*F(i,m+1) for i in range(1,m+1)]
def wrap(s,h,mode,side):
    if mode=='root':return s,''
    sib=E(h)
    parent=('B' if mode=='black' else 'R',s,sib) if side=='L' else ('B' if mode=='black' else 'R',sib,s)
    if mode=='black':return parent,side
    uncle=E(h) if mode=='red_black_uncle' else ('R',E(h),E(h))
    return ('B',parent,uncle),'L'+side

@lru_cache(None)
def local(n):
    if n==0:return ((None,0),)
    result=[]
    for a in range(n):
        for l,hl in local(a):
            for r,hr in local(n-1-a):
                if hl!=hr:continue
                result.append((('B',l,r),hl+1))
                if (l is None or l[0]=='B') and (r is None or r[0]=='B'):result.append((('R',l,r),hl))
    return tuple(result)

stats={'AB':Counter(),'delete_aux':Counter(),'recolor':Counter(),'prune_restore':Counter(),'global_targets':Counter(),'tags':Counter()}

def attack_ab():
    for h in range(6):
        for which in ['A','B']:
            for mode in ['root','black','red_black_uncle','red_red_uncle']:
                for side in ['L','R'] if mode!='root' else ['L']:
                    s,p=wrap(E(h) if which=='A' else U(h),h,mode,side); t=label(s); original=hole(t,p); expected_core=original if which=='A' else core(original)
                    r=RB(t); ctx=context(t,p); m=2**h-(which=='A'); ks=supply(t,p,m)
                    for i,k in enumerate(ks):
                        r.insert(k)
                        if which=='A' or i<m-1:assert context(r.snap(),p)==ctx
                    if which=='A':
                        end=hole(r.snap(),p); assert shapeU(end,h)
                        assert (end is None and original is None) or (end[1]==original[1] and end[2]==original[2] and end[3][2]==original[3])
                    else:
                        found=[e for e in r.events if e['tag']=='insert_focus' and e['focus'] is not None and e['focus'][0]=='R' and e['focus'][2]==expected_core and shapeU(e['focus'][3],h) and set(keys(e['focus']))==set(keys(original)+ks)]
                        assert found, ('missing_B_boundary',h,mode,side)
                        if mode in ['root','black']:
                            end=hole(r.snap(),p); assert end==(('B' if mode=='root' else 'R'),found[-1]['focus'][1],expected_core,found[-1]['focus'][3])
                    stats['AB'][which+str(h)]+=1; stats['tags'].update(r.tags)

def attack_delete():
    for n in range(13):
        for v,h in local(n):
            if v is not None and v[0]!='B':continue
            if h>3:continue
            for side in ['L','R']:
                inner=('R',E(h),v); s,p=wrap(inner,h,'black',side); t=label(s); q=hole(t,p); z=q[1]; ec=q[2]; vk=keys(q[3]); r=RB(t); ctx=context(t,p)
                for k in sorted(vk,reverse=True)+[z]:r.delete(k)
                assert context(r.snap(),p)==ctx and hole(r.snap(),p)==ec
                if h>0:assert any(e['tag']=='delete_boundary' and e['parent']==z for e in r.events)
                stats['delete_aux'][f'h{h}_n{n}']+=1; stats['tags'].update(r.tags)

def recolor(r,qkey,h):
    q=r.find(qkey); before=r.snap(q); assert q.c=='B' and q.l.c==q.r.c=='R'
    assert all(shapeE(x,h) for x in [before[2][2],before[2][3],before[3][2],before[3][3]])
    assert q.p is r.nil or q.p.c=='B'
    # The rightmost E lies before the closest upper ancestor bound.
    right=q.r.r; a=max([n.k for n in r.nodes(right)],default=q.r.k)
    b=q.p; top=q
    while b is not r.nil and top is b.r:top=b; b=b.p
    upper=b.k if b is not r.nil else a+1
    m=2**(h+1)-1; ks=[a+(upper-a)*F(i,m+1) for i in range(1,m+1)]
    # A tighter upper gap avoids any off-path keys even for a nonempty E4.
    existing={n.k for n in r.nodes()}; assert not existing.intersection(ks)
    r.active=set(ks); r.A+=m
    for k in ks:r.insert(k)
    assert r.active.issubset({n.k for n in r.nodes()})
    for k in reversed(ks):r.delete(k)
    assert not r.active.intersection({n.k for n in r.nodes()}); r.active=set()
    after=r.snap(r.find(qkey)); color='B' if q.p is r.nil else 'R'
    want=(color,qkey,('B',before[2][1],before[2][2],before[2][3]),('B',before[3][1],before[3][2],before[3][3]))
    assert after==want

def attack_recolor():
    for h in range(5):
        s=('B',('R',E(h),E(h)),('R',E(h),E(h)))
        for mode in ['root','black']:
            for side in ['L','R'] if mode!='root' else ['L']:
                w,p=wrap(s,h+1,mode,side); t=label(w); q=hole(t,p)[1]; r=RB(t); n=len(keys(t)); ctx=context(t,p)
                recolor(r,q,h); m=2**(h+1)-1
                assert context(r.snap(),p)==ctx; assert r.P==n+m and r.Q==m and r.A==m and len(r.ops)==2*m
                stats['recolor'][f'h{h}_{mode}_{side}']+=1; stats['tags'].update(r.tags)

def select(t):
    red=[]
    def go(t,p):
        if t is None:return
        if t[0]=='R':red.append((len(p),p,t))
        go(t[2],p+'L'); go(t[3],p+'R')
    go(t,'')
    leaves=[x for x in red if x[2][2] is x[2][3] is None]
    if leaves:return 'leaf',leaves[0][1],leaves[0][2][1],[]
    p=max(red,key=lambda x:x[0])[1] if red else ''
    q=hole(t,p); spine=[q[1]]; x=q[2]
    while x[2] is not None:spine.append(x[1]); x=x[2]
    return 'complex',p,x[1],spine

def restore(r,target,kind,leaf,spine):
    r.insert(leaf)
    if kind=='complex':
        for h,q in enumerate(reversed(spine)):recolor(r,q,h)
    assert r.snap()==target

@lru_cache(None)
def build(target):
    n=len(keys(target))
    if n==0:return RB()
    if n==1:
        r=RB(); r.insert(target[1]); assert r.snap()==target; return r
    kind,_,leaf,spine=select(target); pr=RB(target); pr.delete(leaf); smaller=pr.snap()
    if kind=='complex':assert not any('sibling' in e['tag'] or 'near' in e['tag'] or 'far' in e['tag'] for e in pr.events)
    # Cached witnesses must never be mutated across targets.
    prior=build(smaller); r=RB()
    for tag,k in prior.ops:
        if tag=='I':r.insert(k)
        else:r.delete(k)
    r.A=prior.A; r.Q=prior.Q
    restore(r,target,kind,leaf,spine)
    I=sum(x[0]=='I' for x in r.ops); D=len(r.ops)-I
    assert I==n+r.A and D==r.A and len(r.ops)==n+2*r.A
    assert len(r.ops)+2*n<=n*n+2 and 2*r.P+1<=3*n and 2*r.Q+1<=n
    return r

def attack_targets():
    for n in range(13):
        for s,h in local(n):
            if s is not None and s[0]!='B':continue
            t=label(s)
            if n>1:
                kind,_,leaf,spine=select(t); pr=RB(t); pr.delete(leaf); r=RB(pr.snap())
                restore(r,t,kind,leaf,spine)
                if kind=='complex':
                    H=len(spine)+1; c=2**H-H-1; m=2**(H-1)-1
                    assert r.A==c and len(r.ops)==1+2*c and r.P==n+m and r.Q==m
                else:assert r.A==r.Q==0 and len(r.ops)==1 and r.P==n
                stats['prune_restore'][kind]+=1; stats['tags'].update(r.tags)
            r=build(t); assert r.snap()==t; stats['global_targets'][str(n)]+=1

# Additional deep restore and premise-necessity attacks, separate from positive cases.
def attack_deep_restore():
    for s in range(1,6):
        top=('R',E(s),E(s))
        configurations=[(E(s+1),'')]
        for side in ['L','R']:
            sh,p=wrap(top,s,'black',side); configurations.append((sh,p))
        for sh,p in configurations:
            t=label(sh); q=hole(t,p); spine=[q[1]]; x=q[2]
            while x[2] is not None:spine.append(x[1]); x=x[2]
            leaf=x[1]; pr=RB(t); pr.delete(leaf)
            assert not any('sibling' in e['tag'] or 'near' in e['tag'] or 'far' in e['tag'] for e in pr.events)
            stats['tags'].update(pr.tags)
            r=RB(pr.snap()); restore(r,t,'complex',leaf,spine)
            H=s+1; n=len(keys(t)); c=2**H-H-1; m=2**(H-1)-1
            assert r.A==c and len(r.ops)==1+2*c and r.P==n+m and r.Q==m
            stats['prune_restore'][f'deep_s{s}']+=1; stats['tags'].update(r.tags)

def premise_attacks():
    witnesses=[]
    # B0 below red parent: complete endpoint differs from pending local red leaf.
    t=('B',F(2),('R',F(1),None,None),None); r=RB(t); r.insert(F(3,2))
    assert r.snap()==('B',F(3,2),('R',F(1),None,None),('R',F(2),None,None))
    witnesses.append({'name':'B0_red_parent_is_not_complete_local_endpoint','input':t,'insert':F(3,2),'endpoint':r.snap(),'input_nodes':2,'violated_strengthening':'Treat pending B boundary as unconditional completed local result.'})
    # DeleteAux with locally legal black core, but not all-black/perfect E1.
    core_bad=('B',('R',None,None),('R',None,None)); sh,p=wrap(('R',core_bad,E(1)),1,'black','L'); t=label(sh); q=hole(t,p); r=RB(t)
    for k in reversed(keys(q[3])):r.delete(k)
    r.delete(q[1]); assert hole(r.snap(),p)!=q[2]
    witnesses.append({'name':'all_black_core_is_essential','input':t,'endpoint':r.snap(),'core_before':q[2],'core_after':hole(r.snap(),p),'input_nodes':len(keys(t)),'violated_premise':'Core is E_h; here it merely has the same black-height.'})
    # Recolor h0 under red external parent: normal continuation changes context.
    s=('B',('R',None,None),('R',None,None)); sh,p=wrap(s,1,'red_black_uncle','L'); t=label(sh); q=hole(t,p); ks=supply(t,p+'RR',1); r=RB(t)
    r.insert(ks[0]); r.delete(ks[0]); assert context(r.snap(),p)!=context(t,p)
    witnesses.append({'name':'black_external_parent_is_essential_for_Recolor','input':t,'temporary_key':ks[0],'endpoint':r.snap(),'input_nodes':len(keys(t)),'violated_premise':'External parent is black or q is global root.'})
    return witnesses

def attack_F_and_deep_cleanup():
    stats['F_recursive']=Counter()
    for n in range(13):
        for v,h in local(n):
            if h>3:continue
            inner=('B',('R',E(h),E(h)),v)
            for side in ['L','R']:
                s,p=wrap(inner,h+1,'black',side); t=label(s); f=hole(t,p); core=('B',f[2][1],f[2][2],f[2][3]); z=f[1]; ctx=context(t,p); r=RB(t)
                for key in reversed(keys(f[3])):r.delete(key)
                r.delete(z); assert hole(r.snap(),p)==core and context(r.snap(),p)==ctx
                stats['F_recursive'][f'k{h+1}_Vroot'+('nil' if v is None else v[0])]+=1; stats['tags'].update(r.tags)
    stats['deep_cleanup']=Counter()
    for h in range(1,6):
        for vn,v in [('E',E(h)),('U',U(h))]:
            for side in ['L','R']:
                s,p=wrap(('R',E(h),v),h,'black',side); t=label(s); q=hole(t,p); r=RB(t); ctx=context(t,p)
                for key in reversed(keys(q[3])):r.delete(key)
                r.delete(q[1]); assert hole(r.snap(),p)==q[2] and context(r.snap(),p)==ctx
                stats['deep_cleanup'][f'h{h}_{vn}']+=1; stats['tags'].update(r.tags)


def run_experiments():
    """Run the original finite experiments and return their counts."""
    for category in list(stats):
        stats[category].clear()
    for experiment in (
        attack_ab, attack_delete, attack_recolor, attack_targets,
        attack_deep_restore, attack_F_and_deep_cleanup,
    ):
        experiment()
    premise_examples = premise_attacks()
    return {
        "status": "all_assertions_passed",
        "scope": {
            "all_global_colored_shapes_max_nodes": 12,
            "all_black_root_aux_shapes_max_nodes": 12,
            "aux_black_height_max": 3,
            "AB_height_max": 5,
            "recolor_height_max": 4,
            "explicit_complex_child_height_max": 5,
            "F_black_height_max": 4,
            "explicit_delete_aux_height_max": 5,
        },
        "configurations": {
            category: sum(counts.values())
            for category, counts in stats.items() if category != "tags"
        },
        "counts": {category: dict(counts) for category, counts in stats.items()},
        "premise_necessity_examples": premise_examples,
    }


def parse_tree(value, position="root"):
    """Read an exact, ordered tree from a JSON value."""
    if value is None:
        return None
    if not isinstance(value, list) or len(value) != 4:
        raise ValueError(f"{position}: expected null or [color, key, left, right]")
    color, key, left, right = value
    if color not in ("B", "R"):
        raise ValueError(f"{position}: color must be B or R")
    if type(key) is not int and not (
        isinstance(key, str) and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", key)
    ):
        raise ValueError(f"{position}: key must be an integer or a quoted exact rational")
    try:
        rational = F(key)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{position}: invalid rational key {key!r}") from exc
    return (
        color, rational,
        parse_tree(left, f"{position}.left"),
        parse_tree(right, f"{position}.right"),
    )


def generate_witness(target):
    """Return the selected program, its metrics and the result of a fresh replay."""
    try:
        RB(target)
    except AssertionError as exc:
        raise ValueError(f"illegal target tree: {exc}") from exc

    selected = build(target)
    replay = RB()
    operations = []
    for tag, key in selected.ops:
        if tag == "I":
            replay.insert(key)
            operation = "insert"
        else:
            replay.delete(key)
            operation = "delete"
        operations.append({"op": operation, "key": str(key)})

    final_tree = replay.snap()
    if final_tree != target or replay.P != selected.P:
        raise RuntimeError("replay failed to reproduce the exact tree or boundary peak")

    insertions = sum(tag == "I" for tag, _ in selected.ops)
    return {
        "target": target,
        "operations": operations,
        "final_tree": final_tree,
        "exact_replay": True,
        "metrics": {
            "n": len(keys(target)), "I": insertions, "D": len(operations) - insertions,
            "L": len(operations), "A": selected.A, "P": replay.P, "Q": selected.Q,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    witness = modes.add_parser("witness", help="generate and replay a witness")
    witness.add_argument("target", help="path to target JSON, or - for standard input")
    modes.add_parser("audit", help="run the finite construction experiments")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run Python without -O so that construction assertions are enabled")
    try:
        if args.mode == "witness":
            raw = sys.stdin.read() if args.target == "-" else Path(args.target).read_text(encoding="utf-8")
            result = generate_witness(parse_tree(json.loads(raw)))
        else:
            result = run_experiments()
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()

