import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81209

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [5, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [14, 22]⟩,
    ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [16, 23]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [21, 26]⟩,
    ⟨GateOp.or, [10, 27]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.and, [20, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_81209

theorem PEqualNP.Outside.L_meta_81209 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_81209.main_aux
