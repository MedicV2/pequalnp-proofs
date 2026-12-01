import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_3500

def R14 : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ ({1, 4} : Finset Nat))

def bt (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

lemma bt_map (m : Nat) (h : 3 ∣ m) (v : Bool) : ZMod.castHom h (ZMod 3) (bt m v) = bt 3 v := by
  cases v
  · simp only [bt, Bool.false_eq_true, ite_false, map_zero]
  · simp only [bt, ite_true, map_one]

lemma wt_R : ∀ p ∈ R14, (∑ i, bt 3 (p i)) = 1 := by
  unfold R14 bt; decide

lemma wt_back : ∀ x : Fin 5 → Bool, (∑ i, bt 3 (x i)) = 1 → x ∈ R14 := by
  unfold R14 bt; decide

lemma hull_sub (m : Nat) (h : 3 ∣ m) (x : Fin 5 → Bool) (c : (Fin 5 → Bool) → ZMod m)
    (h1 : (∑ p ∈ R14, c p) = 1) (h2 : ∀ i, (∑ p ∈ R14, c p * bt m (p i)) = bt m (x i)) :
    x ∈ R14 := by
  apply wt_back
  have key : (∑ i, bt m (x i)) = ∑ p ∈ R14, c p * ∑ i, bt m (p i) := by
    simp_rw [← h2, Finset.mul_sum]
    exact Finset.sum_comm
  have := congrArg (ZMod.castHom h (ZMod 3)) key
  simp only [map_sum, map_mul, bt_map] at this
  rw [this, ← (ZMod.castHom h (ZMod 3)).map_one, ← h1, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [wt_R p hp, mul_one]

def ej (j : Fin 5) : Fin 5 → Bool := fun k => decide (k = j)
def q0 : Fin 5 → Bool := fun k => decide (k ≠ 0)

lemma ej_mem (j : Fin 5) : ej j ∈ R14 := by revert j; unfold R14 ej; decide
lemma q0_mem : q0 ∈ R14 := by unfold R14 q0; decide

lemma ej_inj (j j' : Fin 5) : ej j = ej j' ↔ j = j' := by revert j j'; unfold ej; decide
lemma q0_ne (j : Fin 5) : ej j ≠ q0 := by revert j; unfold ej q0; decide

lemma all_in (m : Nat) (h : ¬ 3 ∣ m) (x : Fin 5 → Bool) : ∃ c : (Fin 5 → Bool) → ZMod m,
    (∑ p ∈ R14, c p) = 1 ∧ ∀ i, (∑ p ∈ R14, c p * bt m (p i)) = bt m (x i) := by
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h
  set U := ZMod.unitOfCoprime 3 hc
  have hU : ((U : ZMod m)) * ((U⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv U
  rw [ZMod.coe_unitOfCoprime] at hU
  set u : ZMod m := ((U⁻¹ : (ZMod m)ˣ) : ZMod m)
  set s : ZMod m := ∑ i, bt m (x i)
  set t : ZMod m := u * (s - 1)
  let a : Fin 5 → ZMod m := fun j => bt m (x j) - (if j = 0 then 0 else t)
  refine ⟨fun p => (∑ j, if p = ej j then a j else 0) + (if p = q0 then t else 0), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', ej_mem, q0_mem, ite_true]
    simp only [a, Finset.sum_sub_distrib, Fin.sum_univ_five, s, t]
    simp [Fin.sum_univ_five]
    push_cast at hU
    linear_combination (1 - (bt m (x 0) + bt m (x 1) + bt m (x 2) + bt m (x 3) + bt m (x 4))) * hU
  · intro i
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', ej_mem, q0_mem, ite_true]
    fin_cases i <;> simp [a, ej, q0, bt]
end PEqualNP.Outside.L_lib_3500

theorem PEqualNP.Outside.L_lib_3500 :
  let weightRel : Finset Nat → Finset (Fin 5 → Bool) := fun W =>
    Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 5 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
    @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ m : Nat,
    (3 ∣ m → hull m (weightRel {1, 4}) = weightRel {1, 4}) ∧
    (¬ 3 ∣ m → hull m (weightRel {1, 4}) = Finset.univ) := by
  intro weightRel bit InHull hull m
  have hR : weightRel {1, 4} = PEqualNP.Outside.L_lib_3500.R14 := rfl
  have hb : bit = PEqualNP.Outside.L_lib_3500.bt := rfl
  simp only [hull, InHull, hR, hb]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, h1, h2⟩
      exact PEqualNP.Outside.L_lib_3500.hull_sub m h x c h1 h2
    · intro hx
      refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
      · simp [hx]
      · intro i
        simp [hx]
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact PEqualNP.Outside.L_lib_3500.all_in m h x
