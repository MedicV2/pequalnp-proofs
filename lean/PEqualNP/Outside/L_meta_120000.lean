import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_120000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162886 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
