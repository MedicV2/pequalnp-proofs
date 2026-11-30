import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93713

def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 16]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 21]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 23]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 27]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [29, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 28]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 30]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 32]⟩]
  output := 33

def outA : ℕ := 33

def outB : ℕ := 18


theorem evA : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool), (witness.wires [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).getD 33 false = ((b0 && b1 && b4) || (b0 && b2 && b5) || (b0 && b3 && b6) || (b1 && b2 && b7) || (b1 && b3 && b8) || (b2 && b3 && b9) || (b4 && b5 && b7) || (b4 && b6 && b8) || (b5 && b6 && b9) || (b7 && b8 && b9)) := by
  decide +kernel

theorem evB : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool), (witness.wires [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).getD 18 false = ((b0 && b1 && b4) || (b0 && b2 && b5) || (b1 && b2 && b7) || (b4 && b5 && b7)) := by
  decide +kernel

def isAO : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.and => true
  | PEqualNP.CircuitLowerBounds.GateOp.or => true
  | _ => false

theorem ops : ∀ g ∈ witness.gates, isAO g.op = true ∧ g.inputs.length ≤ 2 := by
  decide +kernel

theorem idx : ∀ p ∈ witness.gates.zipIdx, ∀ a ∈ p.1.inputs, a < 10 + p.2 := by
  decide +kernel

end PEqualNP.Outside.L_meta_93713

theorem PEqualNP.Outside.L_meta_93713 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 25 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 4) || (x 0 && x 2 && x 5) || (x 0 && x 3 && x 6) || (x 1 && x 2 && x 7) || (x 1 && x 3 && x 8) || (x 2 && x 3 && x 9) || (x 4 && x 5 && x 7) || (x 4 && x 6 && x 8) || (x 5 && x 6 && x 9) || (x 7 && x 8 && x 9))) ∧ (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 4) || (x 0 && x 2 && x 5) || (x 1 && x 2 && x 7) || (x 4 && x 5 && x 7))) := by
  refine ⟨PEqualNP.Outside.L_meta_93713.witness, ?_, ?_, ?_, 33, 18, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_meta_93713.ops g hg
    refine ⟨?_, h2⟩
    revert h1
    cases g.op <;> simp [PEqualNP.Outside.L_meta_93713.isAO]
  · decide +kernel
  · intro k g h a ha
    have hm : (g, k) ∈ PEqualNP.Outside.L_meta_93713.witness.gates.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using h
    exact PEqualNP.Outside.L_meta_93713.idx (g, k) hm a ha
  · intro x
    have := PEqualNP.Outside.L_meta_93713.evA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    simpa [List.ofFn_succ] using this
  · intro x
    have := PEqualNP.Outside.L_meta_93713.evB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    simpa [List.ofFn_succ] using this
