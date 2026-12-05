import Mathlib

/-!
Extension of smooth outward unit normals across a three-dimensional shell.
Source: https://mathoverflow.net/questions/397934
Credit: @RGerhardt-Pressmind

The outer sphere is centered at zero by translation. The bounded inner smooth domain is given by a regular defining function d<0, so its outward normal is the normalized gradient of d. An inner domain diffeomorphic to a ball has connected boundary and simply connected interior. For a smooth compact domain in R³, the source hypotheses excluding handles and cavities give this connected genus-zero boundary case. The smooth annulus theorem supplies a transverse field. Its normalization is a separate analytical step.
-/
namespace OMA.S_mo_397934

abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def unit (v:E) := ‖v‖⁻¹ • v
def inner (d:E→ℝ) : Set E := {x | d x < 0}
def shell (R:ℝ) (d:E→ℝ) : Set E := {x | 0 ≤ d x ∧ ‖x‖ ≤ R}
def assumptions (R:ℝ) (d:E→ℝ) : Prop := 0<R ∧ ContDiff ℝ (⊤ : ℕ∞) d ∧
  (∀ x, d x = 0 → gradient d x ≠ 0) ∧ {x | d x ≤ 0} ⊆ Metric.ball 0 R ∧
  (inner d).Nonempty ∧ SimplyConnectedSpace (inner d) ∧ IsConnected {x | d x=0}

theorem main : ∀ R d, assumptions R d → ∃ V:E→E, ContDiffOn ℝ (⊤ : ℕ∞) V (shell R d) ∧
  (∀ x ∈ shell R d, ‖V x‖=1) ∧ (∀ x, d x=0 → V x = unit (gradient d x)) ∧
  (∀ x, ‖x‖=R → V x = unit x) := by
  sorry

end OMA.S_mo_397934
