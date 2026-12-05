import Mathlib

/-!
# A rank and eigenvalue bound for a sign-matrix encoding

Source: https://mathoverflow.net/questions/290898 (Turbo, CC BY-SA 4.0)

Each integer entry is encoded by its own sign matrix. The candidate submatrices are
the ones obtained by taking the same position from every block, giving the stated
number of candidates. They are symmetric because the input is symmetric.
For these matrices the quadratic-form bound expresses the largest-eigenvalue bound.
-/

namespace OMA.S_mo_290898

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def bound (b : ℕ) : ℤ := 2 ^ (b ^ 2 - 1) - 1

abbrev Bounded (b : ℕ) := {z : ℤ // |z| ≤ bound b}

abbrev SignMatrices (b : ℕ) := {A : Mat b // ∀ i j, A i j = 1 ∨ A i j = -1}

def select {n b : ℕ} (M : Mat n) (h : ∀ i j, |M i j| ≤ bound b)
    (σ : Bounded b → SignMatrices b) (u v : Fin b) : Mat n :=
  fun i j => (σ ⟨M i j, h i j⟩).val u v

def eigenvalueBound {n : ℕ} (A : Mat n) (upper : ℝ) : Prop :=
  ∀ x : Fin n → ℝ,
    dotProduct x ((A.map (Int.castRingHom ℝ)).mulVec x) ≤ upper * dotProduct x x

theorem main : ∀ (n b r : ℕ) (upper : ℝ), 0 < n → 0 < b →
    ∀ (M : Mat n), M.IsSymm → M.rank = r →
    ∀ (h : ∀ i j, |M i j| ≤ bound b), eigenvalueBound M upper →
    ∃ σ : Bounded b → SignMatrices b, Function.Injective σ ∧
      ∃ u v : Fin b, (select M h σ u v).rank ≤ r ∧
        eigenvalueBound (select M h σ u v) upper := by
  sorry

end OMA.S_mo_290898
