import Mathlib

/-! Source: https://mathoverflow.net/questions/379827 -/

namespace OMA.S_mo_379827

open scoped BigOperators

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Alg (n : ℕ) := Subalgebra ℂ C(V n, ℂ)

noncomputable def slope {n : ℕ} {A : Alg n} (f : A) (x : V n) (i : Fin n) : ℂ :=
  deriv (fun z : ℂ => f.val (x + z • Pi.single i 1)) 0

noncomputable def remainder {n : ℕ} {A : Alg n} (coord : Fin n → A) (f : A) (x : V n) : A :=
  f - algebraMap ℂ A (f.val x) -
    ∑ i, slope f x i • (coord i - algebraMap ℂ A (x i))

/-- The first-order jet decomposition gives a compact-open continuity criterion for derivations on algebras of entire functions. -/
theorem main : ∀ (n : ℕ) (A : Alg n) (coord : Fin n → A),
    (∀ i x, (coord i).val x = x i) →
    (∀ f : A, Differentiable ℂ (f.val : V n → ℂ)) →
    (∀ (f : A) (x : V n), ∃ (k : ℕ) (u v : Fin k → A),
      (∀ j, (u j).val x = 0 ∧ (v j).val x = 0) ∧
        remainder coord f x = ∑ j, u j * v j) →
    ∀ (D : Derivation ℂ A A) (K : Set (V n)), IsCompact K →
      ∃ L : Set (V n), IsCompact L ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (f : A) (M : ℝ), 0 ≤ M → (∀ x ∈ L, ‖f.val x‖ ≤ M) →
          ∀ x ∈ K, ‖(D f).val x‖ ≤ C * M := by sorry

end OMA.S_mo_379827
