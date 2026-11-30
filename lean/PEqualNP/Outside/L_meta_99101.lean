import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99101
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [8, 8]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [15, 13]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.not, [3]⟩], 0⟩
end PEqualNP.Outside.L_meta_99101

theorem PEqualNP.Outside.L_meta_99101 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (56347107620863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446683328555419648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99101.C0, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99101.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99101.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99101.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
