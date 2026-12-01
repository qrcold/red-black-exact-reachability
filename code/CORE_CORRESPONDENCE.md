# Core correspondence

The result numbers refer to the [48-page English manuscript](../paper/main.pdf) dated 2026-10-31. For the full index see [THEOREM_MAP.md](THEOREM_MAP.md).

## Lemma 3.5: A/B insertions

`RedBlackRat.Construction.aStatement_correct` at [ABSpec.lean:1938](RedBlackRat/Construction/ABSpec.lean#L1938) proves `AStatement`; `RedBlackRat.Construction.bStatement_correct` at [ABSpec.lean:1589](RedBlackRat/Construction/ABSpec.lean#L1589) proves `BStatement`.

The actual quantified premises are `AInput`/`BInput` and a `RightAuxSupply`. `LocalInput` requires global `RBTree`, an actual located subtree with interval fitting, local BST, valid interval, and protected-key presence. A additionally requires `IsE height subtree` and exact coverage by the protected core. B requires `IsU height subtree`, the literal `IsE` core and `AIdentityLayout`, exact core coverage, disjoint classification of existing auxiliaries, and classification of all input keys. Supply records ordered, pairwise distinct, current-whole-tree-fresh keys, above the focus and inside the actual interval. These are the paper's legal located configuration, specified core identities, and ordered auxiliary supply, rather than a change in key or operation model.

`AWitness` at line 308 stores a complete `RBInsertRun` of `2^h−1` insertions, exact identity layout and same-context endpoint. `BWitness` at line 384 stores a prefix and the last complete `InsertTrace`, with `2^h` total insertions and a `BoundaryOccurrence` inside that trace. A red-parent B boundary is not a universally legal completed endpoint; normal continuation is retained in the same insertion.

## Lemma 3.6: auxiliary deletion

`RedBlackRat.Construction.DeleteAuxInput.exists_witness` at [DeleteAuxSpec.lean:3141](RedBlackRat/Construction/DeleteAuxSpec.lean#L3141) and `RedBlackRat.Construction.deleteAuxStatement_correct` at line 3220 provide the required witness.

`DeleteAuxInput` at line 74 requires global legality, exact location of `R_z(coreTree,auxTree)`, local legality, `IsE height coreTree`, locally legal auxTree of matching black height, a chosen protected core with exact keys, and auxiliary disjointness. Global validity at the red `z` forces a black external parent and nonroot context; the paper's all-black perfect core condition is retained, rather than replaced by an arbitrary same-height tree.

`DeleteAuxProgram` at line 204 fixes a strictly descending permutation of all original auxTree keys followed by `z`. `DeleteAuxWitness` at line 214 fixes a concrete complete `LocalDeleteRun` to **`context.plug coreTree`**, with exactly `auxTree.nodeCount+1` deletions and preserved protected endpoints.

`RedBlackRat.Construction.DeleteAuxRecursiveInput.exists_complete` at line 3020 explicitly has `nonroot : context.cursor ≠ []`. This is established for the actual recursive calls, not silently removed. `DeleteAuxRecursiveInput` at line 1506 has no black-root premise for the remaining auxiliary region: local validity and black height suffice there, and a red root is allowed. The consumed boundary requires a black focus carrying a genuine deficit; red replacement absorption is distinct. `DeleteFixupWithin` concerns `.fixup` states; root-finalization after a discharged deficit is not asserted to keep the procedural variable at the original focus. The revised paper explicitly retains that distinction.

## Lemma 3.7: Recolor

`RedBlackRat.Construction.RecolorInput.exists_witness` at [RecolorSpec.lean:544](RedBlackRat/Construction/RecolorSpec.lean#L544), `RedBlackRat.Construction.recolorStatement_correct` at line 625 and `RedBlackRat.Construction.recolor4_general` at line 629 prove `RecolorStatement`.

`RecolorInput` at line 10 requires a globally legal located black `q` with two red children and four literal `IsE height` subtrees, and `blackParentOrRoot`. `recolorResult` at line 26 makes the two children black and the local root red, except that the global-root variant keeps it black. The external-parent condition is not dropped. `RecolorWitness` at line 49 stores genuine insertions followed by complete deletions, each of count `2^(h+1)−1`, matching auxiliary key permutations, freshness, final legality, and complete cleanup.

The batch's exact node peak and live-temporary peak are `RedBlackRat.Construction.RecolorWitness.boundaryPeak_exact` ([BoundaryPeak.lean:304](RedBlackRat/Construction/BoundaryPeak.lean#L304)) and `RedBlackRat.Construction.RecolorWitness.batchLivePeak_exact` ([AuxLive.lean:143](RedBlackRat/Construction/AuxLive.lean#L143)). Start/finish live-zero facts apply to that same batch.

## Lemma 4.4: Prune–Restore

The actual outer variants are `RedBlackRat.Construction.BlackLeftPrune.redTop_prune_restore_peak_live_located` at [PruneRestoreSpec.lean:1554](RedBlackRat/Construction/PruneRestoreSpec.lean#L1554) and `RedBlackRat.Construction.BlackLeftPrune.allBlackRoot_prune_restore_peak_live_located` at line 1793. Their actual deletion traces are supplied by `.deleteBelowRed` at line 834 and `.deleteAtRoot` at line 800.

The red-top variant quantifies a `BlackLeftPrune (height+1)` path, matching right `IsE (height+1)`, legal target and exact red-top location. The all-black variant quantifies the same path/right shape and legality of the displayed **global black-root tree**. It is not an arbitrary black-top nonroot variant. The returned subtype fixes the same literal smaller tree, actual deletion, restored endpoint, counts and exact peaks.

`PruneRestoreQuantitativeWitness` at line 1475 stores `smaller`, `DeleteTrace target deletedKey smaller`, smaller legality, one-node count decrement, a genuine forward `run : GenuineRun program smaller target`, exact insertion/deletion counts and both peak certificates. The prune deletion defines the predecessor and is not charged as a forward restoration operation.

The inner theorem `RedBlackRat.Construction.BlackLeftPrune.restoreBelowBlackParent_quantitative` at line 1225 explicitly requires original BST, original interval fitting, legal located predecessor, black external parent, and freshness of the deleted leaf key. The outer witnesses establish these from the target and actual pruning; fresh keys or black parents are not assumed without that connection. For paper parameters `s,H`, `s=Lean height+1`, `H=s+1=Lean height+2`; formulas must use this shift.

## Theorem 4.5: exact reachability

At [Reachability.lean:971](RedBlackRat/Construction/Reachability.lean#L971):

```lean
RedBlackRat.Construction.reachableAll :
  ∀ target : RedBlackRat.Tree,
    RedBlackRat.RBTree target → RedBlackRat.Construction.Reachable target
```

`Reachable` at line 9 is `∃ program, GenuineRun program .nil target`. The endpoint is the full `Tree`, with no shape quotient or abstract external update parameter. `GenuineOperationStep` at [GenuineRunSpec.lean:9](RedBlackRat/Construction/GenuineRunSpec.lean#L9) dispatches directly to `Insert` and `Delete`. Coverage is `RedBlackRat.Construction.pruneCoverage` at [PruneCoverage.lean:717](RedBlackRat/Construction/PruneCoverage.lean#L717). Strong induction uses the actual same predecessor and concrete restore. The rational-key, finite-tree, strict BST and black-root premises agree with the paper.

## Theorem 5.6: simultaneous quantitative reachability

At [Reachability.lean:353](RedBlackRat/Construction/Reachability.lean#L353):

```lean
RedBlackRat.Construction.reachableAll_quantitative_history :
  ∀ target : RedBlackRat.Tree, RedBlackRat.RBTree target →
    Nonempty (RedBlackRat.Construction.ReachabilityHistoryWitness target)
```

Given its one returned `history`, set `b=history.bounded`, `program=b.witness.program`, and `run=b.witness.run`. `ReachabilityQuantitativeWitness` at line 213 fixes this program/run, actual length and selected cost recurrence. `ReachabilityBoundedWitness` at line 320 contains:

| Paper quantity | Actual field/certificate on this same witness |
|---|---|
| `L` | `b.witness.updateCount`, with `programLength : program.length = L` |
| `I,D` | `programInsertCount program`, `programDeleteCount program`, with `insertCountExact`, `deleteCountExact` |
| `A` | `b.auxCreationCount`, certified by `auxRecurrence` and the selected restore history |
| `L=n+2A` | `updateAuxRelation` (also proved from actual tag counts at line 880) |
| `L+2n≤n²+2` | `upperBound` |
| `P` | `b.peak`, with `peakCert : BoundaryPeak run b.peak` |
| `2P+1≤3n` when `n>0` | `peakBound` |
| `Q` | `b.auxLivePeak`, with `auxLiveCert : AuxiliaryLivePeak run b.auxLivePeak` and serial-batch recurrence |
| `2Q+1≤n` when `n>0` | `auxLiveBound` |

`ReachabilityHistoryWitness` at line 343 further aligns the actual program/count with the reverse prune chain. Count projections at lines 850, 855, 873 and 880 use that same `b`. Separate existential projection theorems at lines 937, 948, 959 are not the basis for mixing independently chosen programs. `A` counts events, and `Q` is the batch-decomposition peak including complete-operation boundaries; these are not reinterpreted as permanent avoidance of target key values or machine memory.

The paper's integer-floor/O-notation corollaries and history-sum expansion are marked **derived** in the map. Neither main theorem depends on a new across-scale complexity argument. The actual environment dependency export allows tracing each named theorem down to A/B, DeleteAux, Recolor, prune/restore, and genuine CLRS rules.
