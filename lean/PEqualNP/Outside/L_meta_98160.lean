import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98160
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [10, 12]⟩], output := 13 }

end PEqualNP.Outside.L_meta_98160

theorem PEqualNP.Outside.L_meta_98160 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 16918030114510921920 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 4) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 16918030114510921920 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 4 then 2 ^ j.val else 0)) := by
  refine ⟨PEqualNP.Outside.L_meta_98160.C, 10, ?_, by decide, by decide, by decide,
    ⟨{w | w ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]}, by decide, ?_⟩, by decide⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_98160.C] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro w hw
    simp only [Set.mem_setOf_eq] at hw
    fin_cases hw <;> decide
