import RedBlackRat
import Lean

open Lean Elab Command

-- This reads imported declarations; it is not part of the proof library.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let entries := env.constants.toList.toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (name, info) in entries do
    if name.toString.startsWith "RedBlackRat." ||
        name.toString.startsWith "_private.RedBlackRat." then
      let kind := match info with
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .thmInfo _ => "theorem"
        | .defnInfo val => if val.safety == .unsafe then "unsafe" else "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      let deps := info.getUsedConstantsAsSet.toList.filter (fun n =>
        n.toString.startsWith "RedBlackRat." ||
        n.toString.startsWith "_private.RedBlackRat.")
      let axs ← Lean.collectAxioms name
      logInfo m!"AUDITDECL {name} | {kind} | AXIOMS {axs.toList} | DEPS {deps}"
      if kind == "axiom" || kind == "opaque" || kind == "unsafe" then
        throwError "Unexpected project declaration: {name} ({kind})"
      for ax in axs do
        if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
          throwError "Unexpected axiom dependency: {name} -> {ax}"
