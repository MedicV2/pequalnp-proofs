import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53522

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [5, 11]⟩,
    ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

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

theorem main_aux : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (817144 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_53522

theorem PEqualNP.Outside.L_meta_53522 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (817144 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  PEqualNP.Outside.L_meta_53522.main_aux
