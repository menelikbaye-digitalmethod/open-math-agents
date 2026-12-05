import Mathlib

/-!
# A lower bound for the L^{p*} average of functions below a fixed fraction of the p-capacity

Source: https://mathoverflow.net/questions/475915
Credit: Sudharsan Rajendiran

Question (MathOverflow 475915): for 1 ≤ p < n, the p-capacity of a compact A ⊆ ℝⁿ relative to
an open U ⊇ A is Cap_p(A, U) = inf of ∫_U |∇u|^p over u ∈ C_c^∞(U) with u ≥ 1 on A. Let
C(r, h) = {(x', xₙ) : |x'| < r, |xₙ| < h}, let (r_k), (h_k) increase to infinity and
U_k = C(r_k, h_k). The asker wants to prove: if 0 < θ < 1, A is compact, u_k ∈ C^∞(U_k),
u_k ≥ 1 on A and ∫_{U_k} |∇u_k|^p ≤ θ Cap_p(A, U_k), then
liminf_k |U_k|⁻¹ ∫_{U_k} |u_k|^{p*} > 0, where p* = np/(n-p). We state this claim.

Formalization conventions:
* ℝⁿ is `EuclideanSpace ℝ (Fin (m + 1))` (n = m + 1); x' is the first m coordinates and xₙ the
  last one; |∇u| is the operator norm of `fderiv ℝ u x` (the Euclidean gradient norm).
* C^∞ is `ContDiff ℝ (⊤ : ℕ∞)` (resp. `ContDiffOn` on U_k); C_c^∞(U) means smooth with compact
  support contained in U.
* Integrals are lower Lebesgue integrals in `ℝ≥0∞`, so the capacity and the averages are
  extended nonnegative reals; |U_k| is the Lebesgue volume of U_k.
* Increasing is read as monotone. We assume A ⊆ U_k for every k (needed for Cap_p(A, U_k) to
  be defined as in the question) and A nonempty (for A empty the claim fails with u_k = 0).
-/

namespace OMA.S_mo_475915

open MeasureTheory Filter

/-- Euclidean space ℝ^(m+1). -/
abbrev E (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- The cylinder of radius `r` and height `2h` centred at the origin. -/
def cyl (m : ℕ) (r h : ℝ) : Set (E m) :=
  {x | Real.sqrt (∑ i : Fin m, (x (Fin.castSucc i)) ^ 2) < r ∧ |x (Fin.last m)| < h}

/-- The `p`-capacity of `A` relative to `U`. -/
noncomputable def cap (m : ℕ) (p : ℝ) (A U : Set (E m)) : ENNReal :=
  ⨅ (u : E m → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x ∈ A, 1 ≤ u x),
    ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ p)

theorem main :
    ∀ (m : ℕ) (p : ℝ), 1 ≤ p → p < (m + 1 : ℝ) →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ A : Set (E m), IsCompact A → A.Nonempty →
      ∀ r h : ℕ → ℝ, Monotone r → Monotone h → Tendsto r atTop atTop → Tendsto h atTop atTop →
      (∀ k, A ⊆ cyl m (r k) (h k)) →
      ∀ u : ℕ → E m → ℝ,
        (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) (cyl m (r k) (h k))) →
        (∀ k, ∀ x ∈ A, 1 ≤ u k x) →
        (∀ k, ∫⁻ x in cyl m (r k) (h k), ENNReal.ofReal (‖fderiv ℝ (u k) x‖ ^ p) ≤
            ENNReal.ofReal θ * cap m p A (cyl m (r k) (h k))) →
        0 < liminf (fun k => (∫⁻ x in cyl m (r k) (h k),
              ENNReal.ofReal (|u k x| ^ (((m + 1 : ℝ) * p) / ((m + 1 : ℝ) - p)))) /
            volume (cyl m (r k) (h k))) atTop := by
  sorry

end OMA.S_mo_475915
