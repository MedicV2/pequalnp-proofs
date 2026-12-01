import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_116134 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079521 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
