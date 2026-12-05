import Mathlib

/-! A polytope associated with the Hadamard Transform.
https://mathoverflow.net/questions/70637 -/
namespace OMA.S_mo_70637
abbrev G (n : ℕ) := Fin n → ZMod 2
abbrev Row (n : ℕ) := G n ⊕ G n

def hadamard (n : ℕ) (c : Row n) (x : G n → ℝ) : ℝ :=
  match c with
  | .inl i => x i
  | .inr k => ∑ i : G n, (if (∑ j : Fin n, k j * i j) = 0 then 1 else -1) * x i

def slice (n : ℕ) (a b : ℝ) : Set (G n → ℝ) :=
  {x | x 0 = a ∧ (∑ i, x i) = b ∧ ∀ c, 0 ≤ hadamard n c x}

/-- Vertex criterion: a feasible point is not the midpoint of distinct feasible
points iff the coordinate and character rows vanishing there, together with the
two normalization rows, have trivial common kernel. -/
theorem main : ∀ (n : ℕ) (a b : ℝ), 0 < a → 0 < b → ∀ x ∈ slice n a b,
  (∀ y ∈ slice n a b, ∀ z ∈ slice n a b, y + z = x + x → y = z) ↔
    ∀ d : G n → ℝ, d 0 = 0 → (∑ i, d i) = 0 →
      (∀ c, hadamard n c x = 0 → hadamard n c d = 0) → d = 0 := by sorry
end OMA.S_mo_70637
