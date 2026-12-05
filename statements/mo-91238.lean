import Mathlib

namespace OMA.S_mo_91238

def Multiple (d : ℕ) (r : ℚ) : Prop := ∃ k : ℕ, r = ((k + 1 : ℕ) : ℚ) * d

def Related (x y : List ℚ) : Prop :=
  List.Forall₂ (fun r s =>
    (Multiple 1 r → Multiple 1 s) ∧ (¬ Multiple 1 r → r = s) ∧
      List.Forall₂ (fun u v => (r < u ↔ s < v)) x y) x y

def Uniform (T : List ℚ → List ℚ) : Prop :=
  ∀ x, Related (x ++ T x) (T x ++ T (T x))

noncomputable def mark (d : ℕ) (r : ℚ) : ℚ := by
  classical
  exact if Multiple d r then 0 else max 0 r

noncomputable def threshold (d : ℕ) (x : List ℚ) : ℚ :=
  (x.map (mark d)).foldr max 0

def move (d : ℕ) (c r : ℚ) : ℚ := if c < r then r + d else r

noncomputable def upperShift (d : ℕ) (x : List ℚ) : List ℚ :=
  x.map (move d (threshold d x))

theorem main : (∀ d : ℕ, 0 < d → Uniform (upperShift d)) ∧
    upperShift 2 ≠ upperShift 1 := by sorry

end OMA.S_mo_91238
