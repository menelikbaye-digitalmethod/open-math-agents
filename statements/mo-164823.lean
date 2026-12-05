import Mathlib

/-!
A continuous pointwise limit of functions with uniformly bounded Wiener norms
has absolutely summable Fourier coefficients, with the same norm bound.
Source: https://mathoverflow.net/questions/164823
-/

open Filter Topology

namespace OMA.S_mo_164823

theorem main :
    ∀ (f : ℕ → C(UnitAddCircle, ℂ)) (g : C(UnitAddCircle, ℂ)) (M : ℝ),
    0 < M →
    (∀ n, Summable (fun k : ℤ => ‖fourierCoeff (f n) k‖)) →
    (∀ n, (∑' k : ℤ, ‖fourierCoeff (f n) k‖) ≤ M) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    Summable (fun k : ℤ => ‖fourierCoeff g k‖) ∧
      (∑' k : ℤ, ‖fourierCoeff g k‖) ≤ M := by sorry

end OMA.S_mo_164823
