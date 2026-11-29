import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75976

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [19, 21]⟩,
    ⟨GateOp.or, [11, 23]⟩, ⟨GateOp.and, [20, 24]⟩, ⟨GateOp.or, [4, 25]⟩, ⟨GateOp.or, [14, 22]⟩,
    ⟨GateOp.and, [24, 27]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [12, 29]⟩, ⟨GateOp.and, [26, 30]⟩,
    ⟨GateOp.or, [28, 31]⟩], 32⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63743412852 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_75976

theorem PEqualNP.Outside.L_meta_75976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63743412852 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_75976.main_aux
