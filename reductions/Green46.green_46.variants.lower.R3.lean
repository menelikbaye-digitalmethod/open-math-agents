import FormalConjectures.GreensOpenProblems.«46»

-- Reduction Green46.green_46.variants.lower.R3 of Ben Green's Open Problem 46 — lower
-- Credit: @max-otc
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Ford, Green, Konyagin, Maynard and Tao, Long gaps between primes, J. Amer. Math. Soc. 31 (2018).

* H1 bounds every covered length by the product of the primes up to `x`: by the Chinese remainder
  theorem some `m` in `[1, P]` satisfies `m ≡ a p + 1 (mod p)` for every prime `p ≤ x`. It makes the
  set of covered lengths bounded above, so `maxY x` is its maximum.
* H2 is their covering theorem in residue-class form: for large `x` some choice of classes
  `a p (mod p)`, `p ≤ x`, covers `[1, y]` with `y ≥ c x log x log log log x / log log x`.
* `main` compares `bestLower x` with `y ≤ maxY x`; `bestLower x ≥ 0` for large `x` is proved below.
-/

namespace OMA.R_Green46_green_46_variants_lower_R3

open Filter Asymptotics

/-- A covered length is less than the product of the primes up to `x`. -/
def H1 : Prop :=
  ∀ x y : ℕ, Green46.IsCoveredByResidues x y →
    y < ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p

/-- Ford-Green-Konyagin-Maynard-Tao: covering lengths of order `x log x log₃ x / log₂ x`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∃ y : ℕ,
    Green46.IsCoveredByResidues x y ∧ c * Green46.bestLower x ≤ y

lemma bestLower_nonneg : ∀ᶠ x : ℕ in atTop, 0 ≤ Green46.bestLower x := by
  have hl : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hl.eventually_ge_atTop 1, eventually_ge_atTop 1] with x hx h1
  unfold Green46.bestLower
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast h1
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hx1)) (Real.log_nonneg hx)
  · linarith

theorem main : H1 → H2 → type_of% @Green46.green_46.variants.lower := by
  intro h1 h2
  obtain ⟨c, hc, h⟩ := h2
  have hbdd (x : ℕ) : BddAbove {y | Green46.IsCoveredByResidues x y} :=
    ⟨_, fun y hy => (h1 x y hy).le⟩
  refine IsBigO.of_bound (1 / c) ?_
  filter_upwards [h, bestLower_nonneg] with x ⟨y, hcov, hl⟩ hnn
  have hy : (y : ℝ) ≤ Green46.maxY x := by
    unfold Green46.maxY
    exact_mod_cast le_csSup (hbdd x) hcov
  have hm : 0 ≤ Green46.maxY x := by
    unfold Green46.maxY
    positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hm, one_div, inv_mul_eq_div, le_div_iff₀ hc]
  linarith

end OMA.R_Green46_green_46_variants_lower_R3
