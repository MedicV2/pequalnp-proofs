import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99183
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.not, [19]⟩], 0⟩
end PEqualNP.Outside.L_meta_99183

theorem PEqualNP.Outside.L_meta_99183 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18824925877535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446720850465450688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99183.C0, ?_, by decide, ?_, 21, 20, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99183.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 16 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99183.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99183.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
