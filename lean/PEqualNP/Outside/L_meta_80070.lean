import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80070

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.or, [15, 20]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [18, 23]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [19, 26]⟩,
    ⟨GateOp.or, [25, 27]⟩, ⟨GateOp.or, [24, 28]⟩], 29⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64223888905 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80070

theorem PEqualNP.Outside.L_meta_80070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64223888905 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80070.main_aux
