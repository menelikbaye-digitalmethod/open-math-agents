import Mathlib

/-!
# Diameter-volume ratio and the isodiametric deficit
Source: https://mathoverflow.net/questions/360140
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_360140
/-- Diameter to the dth power divided by the set's positive d-volume. -/
noncomputable def ratio (d : ℕ) (D V : ℝ) := D^d/V
/-- Maggi–Ponsiglione–Pratelli's normalized isodiametric deficit. -/
noncomputable def deficit (d : ℕ) (ω D V : ℝ) := ω*(D/2)^d/V-1

theorem main :
(∀ (d : ℕ) (ω D V : ℝ), 0<ω → 0<V →
  ratio d D V = 2^d/ω*(1+deficit d ω D V)) ∧
(∀ (d : ℕ) (D V s : ℝ), 0<s → ratio d (s*D) (s^d*V) = ratio d D V) ∧
(∀ b c α : ℝ, 0<b → b≤c → c<2*b → 0<Real.sin α →
  let area := c*b*Real.sin α/2
  2/Real.sin α ≤ ratio 2 c area ∧ ratio 2 c area < 4/Real.sin α) := by
  sorry
end OMA.S_mo_360140
