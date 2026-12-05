import Mathlib

/-!
# Polyhedral structure of functions writable as finite signed sums of maxima of linear functions

Source: https://mathoverflow.net/questions/271918
Credit: @jaredwilder

READING CHOICES:
- The original question asks for a structure theorem or a necessary property of the polyhedral structure.
- The answer given here is a full finite conical-cell decomposition valid for every positive n and k.
- Strict linear maps, not affine maps, are used, because the source explicitly calls them linear.
- Each linear map is from real n-space to the real numbers; the domain is represented by Fin n → ℝ.
- There are finitely many summands m, with arbitrary finite m including zero for the empty sum.
- Each summand is the maximum of exactly k linear maps; k is positive, encoded with NeZero k.
- Coefficients σ_i are either +1 or -1, encoded by Bool with exactly those two options.
- For each summand a winning index is chosen; the cells are intersections of the weak linear
  inequalities comparing that winner against every other index of that same summand.
- All such cells cover the entire domain, and on each cell the function equals a linear map.
- Each cell is closed under nonnegative scalar multiplication, hence it is a conical chamber.
- The function vanishes at zero and is positively homogeneous; these necessary conditions
  can be used to certify that some candidate functions are not representable.
- This provides a universal polyhedral necessary structure and a rejection test, not a
  sufficient test or complete classification for an arbitrary black-box function.
-/

namespace OMA.S_mo_271918

noncomputable def maxLinear (n k : ℕ) [NeZero k]
    (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => L j x)

noncomputable def signedSum (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (σ : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x

def winnerCell (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (sel : Fin m → Fin k) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, ∀ j : Fin k, L i j x ≤ L i (sel i) x}

noncomputable def selectedLinear (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (σ : Fin m → Bool) (sel : Fin m → Fin k) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • L i (sel i)

/-- Every representable function admits a finite decomposition by linear-inequality
cones covering the domain, and on each cone equals a fixed linear functional. -/
theorem main :
    ∀ (n k : ℕ) [NeZero k], 0 < n →
      ∀ f : (Fin n → ℝ) → ℝ,
        (∃ (m : ℕ)
          (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
          (σ : Fin m → Bool),
          f = signedSum n k m L σ) →
        ∃ (m : ℕ)
          (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
          (σ : Fin m → Bool),
          (∀ x : Fin n → ℝ, ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel) ∧
          (∀ (sel : Fin m → Fin k) (x : Fin n → ℝ),
            x ∈ winnerCell n k m L sel →
              f x = selectedLinear n k m L σ sel x) ∧
          (∀ (sel : Fin m → Fin k) (x : Fin n → ℝ)
            (c : ℝ), 0 ≤ c → x ∈ winnerCell n k m L sel →
              c • x ∈ winnerCell n k m L sel) ∧
          f 0 = 0 ∧
          (∀ (x : Fin n → ℝ) (c : ℝ), 0 ≤ c → f (c • x) = c * f x) := by
  sorry

end OMA.S_mo_271918
