import RedBlackRat
open RedBlackRat RedBlackRat.CLRS RedBlackRat.Construction
namespace PublicationAudit
set_option maxRecDepth 10000
def coloredThree : Tree := .node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)
def blackThree : Tree := .node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil .nil)
theorem blackThree_legal : RBTree blackThree := by
  refine ⟨⟨?_, ?_, ⟨2, ?_⟩⟩, rfl⟩
  · simp [blackThree, BST, Tree.keys]; decide
  · simp [blackThree, RedChildrenBlack]
  · exact BlackHeight.black (BlackHeight.black .nil .nil) (BlackHeight.black .nil .nil)
theorem blackThree_ne_coloredThree : blackThree ≠ coloredThree := by decide
theorem p123_i0 : Insert .nil 1 (.node .black 1 .nil .nil) := by
  refine ⟨{
    states := [⟨1, .nil, [], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [], .fixup⟩,
      ⟨1, (.node .red 1 .nil .nil), [], .rootFinalize⟩,
      ⟨1, (.node .black 1 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p123_i1 : Insert (.node .black 1 .nil .nil) 2 (.node .black 1 .nil (.node .red 2 .nil .nil)) := by
  refine ⟨{
    states := [⟨2, (.node .black 1 .nil .nil), [], .descend⟩,
      ⟨2, .nil, [Frame.right .black 1 .nil], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [Frame.right .black 1 .nil], .fixup⟩,
      ⟨2, (.node .black 1 .nil (.node .red 2 .nil .nil)), [], .rootFinalize⟩,
      ⟨2, (.node .black 1 .nil (.node .red 2 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p123_i2 : Insert (.node .black 1 .nil (.node .red 2 .nil .nil)) 3 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨3, (.node .black 1 .nil (.node .red 2 .nil .nil)), [], .descend⟩,
      ⟨3, (.node .red 2 .nil .nil), [Frame.right .black 1 .nil], .descend⟩,
      ⟨3, .nil, [Frame.right .red 2 .nil, Frame.right .black 1 .nil], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .red 2 .nil, Frame.right .black 1 .nil], .fixup⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .black 2 (.node .red 1 .nil .nil)], .fixup⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.lineRight (by decide) (by decide))
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p123_run : InsertRun [1, 2, 3] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p123_i0 (.cons p123_i1 (.cons p123_i2 (.nil _)))
theorem p132_i0 : Insert .nil 1 (.node .black 1 .nil .nil) := by
  refine ⟨{
    states := [⟨1, .nil, [], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [], .fixup⟩,
      ⟨1, (.node .red 1 .nil .nil), [], .rootFinalize⟩,
      ⟨1, (.node .black 1 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p132_i1 : Insert (.node .black 1 .nil .nil) 3 (.node .black 1 .nil (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨3, (.node .black 1 .nil .nil), [], .descend⟩,
      ⟨3, .nil, [Frame.right .black 1 .nil], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .black 1 .nil], .fixup⟩,
      ⟨3, (.node .black 1 .nil (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨3, (.node .black 1 .nil (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p132_i2 : Insert (.node .black 1 .nil (.node .red 3 .nil .nil)) 2 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨2, (.node .black 1 .nil (.node .red 3 .nil .nil)), [], .descend⟩,
      ⟨2, (.node .red 3 .nil .nil), [Frame.right .black 1 .nil], .descend⟩,
      ⟨2, .nil, [Frame.left .red 3 .nil, Frame.right .black 1 .nil], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [Frame.left .red 3 .nil, Frame.right .black 1 .nil], .fixup⟩,
      ⟨2, (.node .red 3 .nil .nil), [Frame.right .red 2 .nil, Frame.right .black 1 .nil], .fixup⟩,
      ⟨2, (.node .red 3 .nil .nil), [Frame.right .black 2 (.node .red 1 .nil .nil)], .fixup⟩,
      ⟨2, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨2, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.triangleRight (by decide))
  apply InsertChain.cons (InsertStep.lineRight (by decide) (by decide))
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p132_run : InsertRun [1, 3, 2] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p132_i0 (.cons p132_i1 (.cons p132_i2 (.nil _)))
theorem p213_i0 : Insert .nil 2 (.node .black 2 .nil .nil) := by
  refine ⟨{
    states := [⟨2, .nil, [], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .fixup⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .rootFinalize⟩,
      ⟨2, (.node .black 2 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p213_i1 : Insert (.node .black 2 .nil .nil) 1 (.node .black 2 (.node .red 1 .nil .nil) .nil) := by
  refine ⟨{
    states := [⟨1, (.node .black 2 .nil .nil), [], .descend⟩,
      ⟨1, .nil, [Frame.left .black 2 .nil], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .black 2 .nil], .fixup⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .rootFinalize⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p213_i2 : Insert (.node .black 2 (.node .red 1 .nil .nil) .nil) 3 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨3, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .descend⟩,
      ⟨3, .nil, [Frame.right .black 2 (.node .red 1 .nil .nil)], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .black 2 (.node .red 1 .nil .nil)], .fixup⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p213_run : InsertRun [2, 1, 3] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p213_i0 (.cons p213_i1 (.cons p213_i2 (.nil _)))
theorem p231_i0 : Insert .nil 2 (.node .black 2 .nil .nil) := by
  refine ⟨{
    states := [⟨2, .nil, [], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .fixup⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .rootFinalize⟩,
      ⟨2, (.node .black 2 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p231_i1 : Insert (.node .black 2 .nil .nil) 3 (.node .black 2 .nil (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨3, (.node .black 2 .nil .nil), [], .descend⟩,
      ⟨3, .nil, [Frame.right .black 2 .nil], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .black 2 .nil], .fixup⟩,
      ⟨3, (.node .black 2 .nil (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨3, (.node .black 2 .nil (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p231_i2 : Insert (.node .black 2 .nil (.node .red 3 .nil .nil)) 1 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨1, (.node .black 2 .nil (.node .red 3 .nil .nil)), [], .descend⟩,
      ⟨1, .nil, [Frame.left .black 2 (.node .red 3 .nil .nil)], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .black 2 (.node .red 3 .nil .nil)], .fixup⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p231_run : InsertRun [2, 3, 1] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p231_i0 (.cons p231_i1 (.cons p231_i2 (.nil _)))
theorem p312_i0 : Insert .nil 3 (.node .black 3 .nil .nil) := by
  refine ⟨{
    states := [⟨3, .nil, [], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [], .fixup⟩,
      ⟨3, (.node .red 3 .nil .nil), [], .rootFinalize⟩,
      ⟨3, (.node .black 3 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p312_i1 : Insert (.node .black 3 .nil .nil) 1 (.node .black 3 (.node .red 1 .nil .nil) .nil) := by
  refine ⟨{
    states := [⟨1, (.node .black 3 .nil .nil), [], .descend⟩,
      ⟨1, .nil, [Frame.left .black 3 .nil], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .black 3 .nil], .fixup⟩,
      ⟨1, (.node .black 3 (.node .red 1 .nil .nil) .nil), [], .rootFinalize⟩,
      ⟨1, (.node .black 3 (.node .red 1 .nil .nil) .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p312_i2 : Insert (.node .black 3 (.node .red 1 .nil .nil) .nil) 2 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨2, (.node .black 3 (.node .red 1 .nil .nil) .nil), [], .descend⟩,
      ⟨2, (.node .red 1 .nil .nil), [Frame.left .black 3 .nil], .descend⟩,
      ⟨2, .nil, [Frame.right .red 1 .nil, Frame.left .black 3 .nil], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [Frame.right .red 1 .nil, Frame.left .black 3 .nil], .fixup⟩,
      ⟨2, (.node .red 1 .nil .nil), [Frame.left .red 2 .nil, Frame.left .black 3 .nil], .fixup⟩,
      ⟨2, (.node .red 1 .nil .nil), [Frame.left .black 2 (.node .red 3 .nil .nil)], .fixup⟩,
      ⟨2, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨2, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.triangleLeft (by decide))
  apply InsertChain.cons (InsertStep.lineLeft (by decide) (by decide))
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p312_run : InsertRun [3, 1, 2] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p312_i0 (.cons p312_i1 (.cons p312_i2 (.nil _)))
theorem p321_i0 : Insert .nil 3 (.node .black 3 .nil .nil) := by
  refine ⟨{
    states := [⟨3, .nil, [], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [], .fixup⟩,
      ⟨3, (.node .red 3 .nil .nil), [], .rootFinalize⟩,
      ⟨3, (.node .black 3 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p321_i1 : Insert (.node .black 3 .nil .nil) 2 (.node .black 3 (.node .red 2 .nil .nil) .nil) := by
  refine ⟨{
    states := [⟨2, (.node .black 3 .nil .nil), [], .descend⟩,
      ⟨2, .nil, [Frame.left .black 3 .nil], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [Frame.left .black 3 .nil], .fixup⟩,
      ⟨2, (.node .black 3 (.node .red 2 .nil .nil) .nil), [], .rootFinalize⟩,
      ⟨2, (.node .black 3 (.node .red 2 .nil .nil) .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p321_i2 : Insert (.node .black 3 (.node .red 2 .nil .nil) .nil) 1 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨1, (.node .black 3 (.node .red 2 .nil .nil) .nil), [], .descend⟩,
      ⟨1, (.node .red 2 .nil .nil), [Frame.left .black 3 .nil], .descend⟩,
      ⟨1, .nil, [Frame.left .red 2 .nil, Frame.left .black 3 .nil], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .red 2 .nil, Frame.left .black 3 .nil], .fixup⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .black 2 (.node .red 3 .nil .nil)], .fixup⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.lineLeft (by decide) (by decide))
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p321_run : InsertRun [3, 2, 1] .nil (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) :=
  .cons p321_i0 (.cons p321_i1 (.cons p321_i2 (.nil _)))
theorem p2134_i0 : Insert .nil 2 (.node .black 2 .nil .nil) := by
  refine ⟨{
    states := [⟨2, .nil, [], .descend⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .fixup⟩,
      ⟨2, (.node .red 2 .nil .nil), [], .rootFinalize⟩,
      ⟨2, (.node .black 2 .nil .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p2134_i1 : Insert (.node .black 2 .nil .nil) 1 (.node .black 2 (.node .red 1 .nil .nil) .nil) := by
  refine ⟨{
    states := [⟨1, (.node .black 2 .nil .nil), [], .descend⟩,
      ⟨1, .nil, [Frame.left .black 2 .nil], .descend⟩,
      ⟨1, (.node .red 1 .nil .nil), [Frame.left .black 2 .nil], .fixup⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .rootFinalize⟩,
      ⟨1, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendLeft (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p2134_i2 : Insert (.node .black 2 (.node .red 1 .nil .nil) .nil) 3 (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) := by
  refine ⟨{
    states := [⟨3, (.node .black 2 (.node .red 1 .nil .nil) .nil), [], .descend⟩,
      ⟨3, .nil, [Frame.right .black 2 (.node .red 1 .nil .nil)], .descend⟩,
      ⟨3, (.node .red 3 .nil .nil), [Frame.right .black 2 (.node .red 1 .nil .nil)], .fixup⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨3, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p2134_i3 : Insert (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)) 4 (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))) := by
  refine ⟨{
    states := [⟨4, (.node .black 2 (.node .red 1 .nil .nil) (.node .red 3 .nil .nil)), [], .descend⟩,
      ⟨4, (.node .red 3 .nil .nil), [Frame.right .black 2 (.node .red 1 .nil .nil)], .descend⟩,
      ⟨4, .nil, [Frame.right .red 3 .nil, Frame.right .black 2 (.node .red 1 .nil .nil)], .descend⟩,
      ⟨4, (.node .red 4 .nil .nil), [Frame.right .red 3 .nil, Frame.right .black 2 (.node .red 1 .nil .nil)], .fixup⟩,
      ⟨4, (.node .red 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .fixup⟩,
      ⟨4, (.node .red 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .rootFinalize⟩,
      ⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .done⟩]
    begins := rfl
    ends := rfl
    fresh := by decide
    chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.uncleRedRight (by decide) (by decide))
  apply InsertChain.cons (InsertStep.fixupAtRoot)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem p2134_run : InsertRun [2, 1, 3, 4] .nil (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))) :=
  .cons p2134_i0 (.cons p2134_i1 (.cons p2134_i2 (.cons p2134_i3 (.nil _))))
theorem delete_temporary : Delete (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))) 4 blackThree := by
  refine ⟨{ states := [⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .search⟩,
      ⟨4, (.node .black 3 .nil (.node .red 4 .nil .nil)), [Frame.right .black 2 (.node .black 1 .nil .nil)], .search⟩,
      ⟨4, (.node .red 4 .nil .nil), [Frame.right .black 3 .nil, Frame.right .black 2 (.node .black 1 .nil .nil)], .search⟩,
      ⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil .nil)), [], .rootFinalize⟩,
      ⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil .nil)), [], .done⟩]
            begins := rfl, ends := rfl, chain := ?_ }⟩
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons DeleteStep.eraseNoLeftRed
  apply DeleteChain.cons DeleteStep.finalizeRoot
  exact .singleton _
theorem reinsert_same_value : Insert blackThree 4 (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))) := by
  refine ⟨{ states := [⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil .nil)), [], .descend⟩,
      ⟨4, (.node .black 3 .nil .nil), [Frame.right .black 2 (.node .black 1 .nil .nil)], .descend⟩,
      ⟨4, .nil, [Frame.right .black 3 .nil, Frame.right .black 2 (.node .black 1 .nil .nil)], .descend⟩,
      ⟨4, (.node .red 4 .nil .nil), [Frame.right .black 3 .nil, Frame.right .black 2 (.node .black 1 .nil .nil)], .fixup⟩,
      ⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .rootFinalize⟩,
      ⟨4, (.node .black 2 (.node .black 1 .nil .nil) (.node .black 3 .nil (.node .red 4 .nil .nil))), [], .done⟩]
            begins := rfl, ends := rfl, fresh := by decide, chain := ?_ }⟩
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.descendRight (by decide))
  apply InsertChain.cons (InsertStep.place)
  apply InsertChain.cons (InsertStep.parentBlack)
  apply InsertChain.cons (InsertStep.finalizeRoot)
  exact .singleton _
theorem run_unique {keys before after₁ after₂} (a : InsertRun keys before after₁)
    (b : InsertRun keys before after₂) : after₁ = after₂ := by
  induction a generalizing after₂ with
  | nil => cases b; rfl
  | cons insertion tail ih =>
    cases b with
    | cons other suffix =>
      have eq := Insert.deterministic insertion other
      subst eq
      exact ih suffix
theorem p123_cannot_black (run : InsertRun [1, 2, 3] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p123_run)
theorem p132_cannot_black (run : InsertRun [1, 3, 2] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p132_run)
theorem p213_cannot_black (run : InsertRun [2, 1, 3] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p213_run)
theorem p231_cannot_black (run : InsertRun [2, 3, 1] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p231_run)
theorem p312_cannot_black (run : InsertRun [3, 1, 2] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p312_run)
theorem p321_cannot_black (run : InsertRun [3, 2, 1] .nil blackThree) : False := by
  exact blackThree_ne_coloredThree (run_unique run p321_run)
#print axioms blackThree_legal
#print axioms p123_cannot_black
#print axioms delete_temporary
end PublicationAudit
