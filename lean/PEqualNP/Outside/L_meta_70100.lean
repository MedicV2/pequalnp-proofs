import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70100

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [16, 14]⟩], 17⟩

theorem fan : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end PEqualNP.Outside.L_meta_70100

theorem PEqualNP.Outside.L_meta_70100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741539 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70100.wit, PEqualNP.Outside.L_meta_70100.fan,
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩
