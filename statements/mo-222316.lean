import Mathlib

/-!
# A correlation-type inequality for even log-concave functions

Source: https://mathoverflow.net/questions/222316
Credit: Sudharsan Rajendiran

MathOverflow 222316 asks: let f = exp(-F), g = exp(-G) be smooth even log-concave functions on
R^n (F, G even convex). Is it true that
(int <grad f(x), x> g dx) * (int <grad g(x), x> f dx)
  <= (int <grad f(x), x> <grad g(x), x> dx) * (int f g dx) ?
The asker writes that the answer seems to be positive; we state the affirmative answer. (The only
attempted counterexample among the answers was withdrawn by its author because it was not even.)

Conventions: R^n is EuclideanSpace R (Fin n) with Lebesgue measure; smooth means C-infinity
(ContDiff with order the top element of ENat); F and G are convex on all of R^n and even. The
question implicitly assumes that all four integrals converge, so we assume integrability of the
four integrands.
-/

namespace OMA.S_mo_222316

/-- The ambient space R^n. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The log-concave function exp(-F). -/
noncomputable def lc {n : ℕ} (F : E n → ℝ) (x : E n) : ℝ := Real.exp (-F x)

/-- The radial derivative <grad h(x), x>. -/
noncomputable def rad {n : ℕ} (h : E n → ℝ) (x : E n) : ℝ := inner ℝ (gradient h x) x

theorem main :
    ∀ (n : ℕ) (F G : E n → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      MeasureTheory.Integrable (fun x => lc F x * lc G x) →
      MeasureTheory.Integrable (fun x => rad (lc F) x * lc G x) →
      MeasureTheory.Integrable (fun x => rad (lc G) x * lc F x) →
      MeasureTheory.Integrable (fun x => rad (lc F) x * rad (lc G) x) →
      (∫ x, rad (lc F) x * lc G x) * (∫ x, rad (lc G) x * lc F x) ≤
        (∫ x, rad (lc F) x * rad (lc G) x) * ∫ x, lc F x * lc G x := by
  sorry

end OMA.S_mo_222316
