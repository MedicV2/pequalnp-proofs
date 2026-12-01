import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3583

def R : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))

def b (v : Bool) : ZMod 2 := if v then 1 else 0

lemma par_mem : ∀ p ∈ R, (∑ i : Fin 4, b (p i)) = 1 := by decide

lemma par_back : ∀ x : Fin 4 → Bool, (∑ i : Fin 4, b (x i)) = 1 → x ∈ R := by decide

lemma fwd (x : Fin 4 → Bool) (c : (Fin 4 → Bool) → ZMod 2)
    (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * b (p i)) = b (x i)) : x ∈ R := by
  apply par_back
  calc (∑ i : Fin 4, b (x i)) = ∑ i : Fin 4, ∑ p ∈ R, c p * b (p i) := by simp [h2]
    _ = ∑ p ∈ R, c p * ∑ i : Fin 4, b (p i) := by
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ = ∑ p ∈ R, c p := Finset.sum_congr rfl (fun p hp => by rw [par_mem p hp, mul_one])
    _ = 1 := h1

end PEqualNP.Outside.L_lib_3583

theorem PEqualNP.Outside.L_lib_3583 :
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel := by
  intro rel bit InHull hull
  show hull 2 PEqualNP.Outside.L_lib_3583.R = PEqualNP.Outside.L_lib_3583.R
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    exact PEqualNP.Outside.L_lib_3583.fwd x c h1 h2
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_ite_eq' _ _ (fun _ => (1 : ZMod 2))]; simp [hx]
    · intro i
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']; simp [hx]
