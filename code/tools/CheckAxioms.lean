import RedBlackRat

-- Checked against actual declarations by elaboration; no proof is added.
#check RedBlackRat.Construction.reachableAll
#print axioms RedBlackRat.Construction.reachableAll
#check RedBlackRat.Construction.insert_singleton
#print axioms RedBlackRat.Construction.insert_singleton
#check RedBlackRat.CLRS.Insert.preservesRBTree
#print axioms RedBlackRat.CLRS.Insert.preservesRBTree
#check RedBlackRat.CLRS.Insert.preservesBST
#print axioms RedBlackRat.CLRS.Insert.preservesBST
#check RedBlackRat.CLRS.Insert.keysPerm
#print axioms RedBlackRat.CLRS.Insert.keysPerm
#check RedBlackRat.CLRS.Insert.total_of_fresh
#print axioms RedBlackRat.CLRS.Insert.total_of_fresh
#check RedBlackRat.CLRS.Insert.deterministic
#print axioms RedBlackRat.CLRS.Insert.deterministic
#check RedBlackRat.CLRS.Delete.deterministic
#print axioms RedBlackRat.CLRS.Delete.deterministic
#check RedBlackRat.CLRS.DeleteExtraBlackInvariant.existsChainToDone
#print axioms RedBlackRat.CLRS.DeleteExtraBlackInvariant.existsChainToDone
#check RedBlackRat.CLRS.delete_located_blackLeaf_complete
#print axioms RedBlackRat.CLRS.delete_located_blackLeaf_complete
#check RedBlackRat.CLRS.delete_located_redLeaf_complete_correct
#print axioms RedBlackRat.CLRS.delete_located_redLeaf_complete_correct
#check RedBlackRat.CLRS.delete_located_black_with_redLeft_complete_correct
#print axioms RedBlackRat.CLRS.delete_located_black_with_redLeft_complete_correct
#check RedBlackRat.CLRS.delete_maximal_located_subtree
#print axioms RedBlackRat.CLRS.delete_maximal_located_subtree
#check RedBlackRat.CLRS.BoundaryTransition.toInsertStep
#print axioms RedBlackRat.CLRS.BoundaryTransition.toInsertStep
#check RedBlackRat.CLRS.DeleteBoundaryTransition.toDeleteStep
#print axioms RedBlackRat.CLRS.DeleteBoundaryTransition.toDeleteStep
#check RedBlackRat.Construction.aStatement_correct
#print axioms RedBlackRat.Construction.aStatement_correct
#check RedBlackRat.Construction.bStatement_correct
#print axioms RedBlackRat.Construction.bStatement_correct
#check RedBlackRat.Construction.deleteAuxStatement_correct
#print axioms RedBlackRat.Construction.deleteAuxStatement_correct
#check RedBlackRat.Construction.DeleteAuxInput.exists_witness
#print axioms RedBlackRat.Construction.DeleteAuxInput.exists_witness
#check RedBlackRat.Construction.recolorStatement_correct
#print axioms RedBlackRat.Construction.recolorStatement_correct
#check RedBlackRat.Construction.recolor4_general
#print axioms RedBlackRat.Construction.recolor4_general
#check RedBlackRat.Construction.RecolorInput.exists_witness
#print axioms RedBlackRat.Construction.RecolorInput.exists_witness
#check RedBlackRat.Construction.pruneCoverage
#print axioms RedBlackRat.Construction.pruneCoverage
#check RedBlackRat.Construction.redLeaf_prune_restore
#print axioms RedBlackRat.Construction.redLeaf_prune_restore
#check RedBlackRat.Construction.BlackLeftPrune.redTop_prune_restore
#print axioms RedBlackRat.Construction.BlackLeftPrune.redTop_prune_restore
#check RedBlackRat.Construction.BlackLeftPrune.allBlackRoot_prune_restore
#print axioms RedBlackRat.Construction.BlackLeftPrune.allBlackRoot_prune_restore
#check RedBlackRat.Construction.reachableAll_quantitative_history
#print axioms RedBlackRat.Construction.reachableAll_quantitative_history
#check RedBlackRat.Construction.reachableAll_quantitative_bounded
#print axioms RedBlackRat.Construction.reachableAll_quantitative_bounded
#check RedBlackRat.Construction.reachableAll_quantitative
#print axioms RedBlackRat.Construction.reachableAll_quantitative
#check RedBlackRat.Construction.reachableAll_updateCount_bound
#print axioms RedBlackRat.Construction.reachableAll_updateCount_bound
#check RedBlackRat.Construction.reachableAll_boundaryPeak_bound
#print axioms RedBlackRat.Construction.reachableAll_boundaryPeak_bound
#check RedBlackRat.Construction.reachableAll_auxLivePeak_bound
#print axioms RedBlackRat.Construction.reachableAll_auxLivePeak_bound
#check RedBlackRat.Construction.reachableAll_auxCreation_bound
#print axioms RedBlackRat.Construction.reachableAll_auxCreation_bound
#check RedBlackRat.Construction.ReachabilityBoundedWitness.deleteCount_eq_auxCreationCount
#print axioms RedBlackRat.Construction.ReachabilityBoundedWitness.deleteCount_eq_auxCreationCount
#check RedBlackRat.Construction.ReachabilityBoundedWitness.insertCount_eq_nodeCount_add_aux
#print axioms RedBlackRat.Construction.ReachabilityBoundedWitness.insertCount_eq_nodeCount_add_aux
#check RedBlackRat.Construction.ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux_from_counts
#print axioms RedBlackRat.Construction.ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux_from_counts
#check RedBlackRat.Construction.ReachabilityBoundedWitness.auxCreation_bound
#print axioms RedBlackRat.Construction.ReachabilityBoundedWitness.auxCreation_bound
#check RedBlackRat.Construction.BoundaryPeak.unique
#print axioms RedBlackRat.Construction.BoundaryPeak.unique
#check RedBlackRat.Construction.RecolorWitness.boundaryPeak_exact
#print axioms RedBlackRat.Construction.RecolorWitness.boundaryPeak_exact
#check RedBlackRat.Construction.RecolorWitness.batchLivePeak_exact
#print axioms RedBlackRat.Construction.RecolorWitness.batchLivePeak_exact
#check RedBlackRat.Construction.restoreUpdateCount_closed
#print axioms RedBlackRat.Construction.restoreUpdateCount_closed
#check RedBlackRat.Construction.restoreAuxCreationCount_closed
#print axioms RedBlackRat.Construction.restoreAuxCreationCount_closed
#check RedBlackRat.Construction.restoreUpdateCount_eq_one_add_twice_aux
#print axioms RedBlackRat.Construction.restoreUpdateCount_eq_one_add_twice_aux
#check RedBlackRat.Construction.ActiveComponents.advance_root_death_absent
#print axioms RedBlackRat.Construction.ActiveComponents.advance_root_death_absent
#check RedBlackRat.Construction.FixedScaleTrace.chargeCount_mul_le_deletions
#print axioms RedBlackRat.Construction.FixedScaleTrace.chargeCount_mul_le_deletions
#check RedBlackRat.Construction.ReachabilityHistoryWitness.scaleChargeCount_bound
#print axioms RedBlackRat.Construction.ReachabilityHistoryWitness.scaleChargeCount_bound
#check RedBlackRat.Construction.ReachabilityHistoryWitness.scaleRestoreCost_bound
#print axioms RedBlackRat.Construction.ReachabilityHistoryWitness.scaleRestoreCost_bound
#check RedBlackRat.Construction.ComponentLifecycle.componentPayment
#print axioms RedBlackRat.Construction.ComponentLifecycle.componentPayment
#check RedBlackRat.Construction.BlackLeftPrune.deleteAtRoot
#print axioms RedBlackRat.Construction.BlackLeftPrune.deleteAtRoot
#check RedBlackRat.Construction.BlackLeftPrune.deleteBelowRed
#print axioms RedBlackRat.Construction.BlackLeftPrune.deleteBelowRed
#check RedBlackRat.Construction.BlackLeftPrune.restoreBelowBlackParent_quantitative
#print axioms RedBlackRat.Construction.BlackLeftPrune.restoreBelowBlackParent_quantitative
#check RedBlackRat.Construction.BlackLeftPrune.redTop_prune_restore_peak_live_located
#print axioms RedBlackRat.Construction.BlackLeftPrune.redTop_prune_restore_peak_live_located
#check RedBlackRat.Construction.BlackLeftPrune.allBlackRoot_prune_restore_peak_live_located
#print axioms RedBlackRat.Construction.BlackLeftPrune.allBlackRoot_prune_restore_peak_live_located
#check RedBlackRat.Construction.ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux
#print axioms RedBlackRat.Construction.ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux
#check RedBlackRat.Construction.RecolorWitness.batchLive_start_zero
#print axioms RedBlackRat.Construction.RecolorWitness.batchLive_start_zero
#check RedBlackRat.Construction.RecolorWitness.batchLive_finish_zero
#print axioms RedBlackRat.Construction.RecolorWitness.batchLive_finish_zero
#check RedBlackRat.Construction.DeleteAuxRecursiveInput.exists_complete
#print axioms RedBlackRat.Construction.DeleteAuxRecursiveInput.exists_complete

-- Exact model and same-program witness interfaces.
#print RedBlackRat.RBTree
#print RedBlackRat.Construction.Reachable
#print RedBlackRat.Construction.GenuineOperationStep
#print RedBlackRat.Construction.AStatement
#print RedBlackRat.Construction.BStatement
#print RedBlackRat.Construction.DeleteAuxStatement
#print RedBlackRat.Construction.RecolorStatement
#print RedBlackRat.Construction.ReachabilityQuantitativeWitness
#print RedBlackRat.Construction.ReachabilityBoundedWitness
#print RedBlackRat.Construction.ReachabilityHistoryWitness
