import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80218

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.and, [15, 21]⟩,
    ⟨GateOp.and, [12, 22]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [17, 24]⟩,
    ⟨GateOp.and, [25, 27]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [23, 30]⟩,
    ⟨GateOp.or, [26, 31]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42380506003 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80218

theorem PEqualNP.Outside.L_meta_80218 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42380506003 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80218.main_aux
