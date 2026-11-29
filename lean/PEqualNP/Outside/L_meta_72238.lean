import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72238

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [3, 10] }, { op := GateOp.or, inputs := [4, 11] }, { op := GateOp.and, inputs := [5, 12] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [3, 14] }, { op := GateOp.and, inputs := [6, 15] }, { op := GateOp.or, inputs := [4, 14] }, { op := GateOp.and, inputs := [7, 17] }, { op := GateOp.and, inputs := [8, 10] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.and, inputs := [9, 20] }, { op := GateOp.or, inputs := [13, 16] }, { op := GateOp.or, inputs := [18, 22] }, { op := GateOp.or, inputs := [19, 23] }, { op := GateOp.or, inputs := [21, 24] }],
    output := 25 }

end PEqualNP.Outside.L_meta_72238

theorem PEqualNP.Outside.L_meta_72238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658342 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72238.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72238.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
