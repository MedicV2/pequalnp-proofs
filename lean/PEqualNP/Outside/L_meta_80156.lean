import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80156

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [5, 9]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [11, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [12, 23]⟩, ⟨GateOp.or, [16, 24]⟩, ⟨GateOp.or, [20, 22]⟩,
    ⟨GateOp.or, [0, 25]⟩, ⟨GateOp.and, [27, 28]⟩, ⟨GateOp.or, [15, 29]⟩, ⟨GateOp.and, [26, 30]⟩], 31⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49142977811 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80156

theorem PEqualNP.Outside.L_meta_80156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49142977811 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80156.main_aux
