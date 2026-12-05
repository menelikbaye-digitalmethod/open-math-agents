import Mathlib

namespace OMA.S_mo_135671

def poch (a : ℂ) (q : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - a * (q : ℂ)^j)

noncomputable def phi21 (a b c : ℂ) (q : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, poch a q n * poch b q n / (poch c q n * poch q q n) * z^n

theorem main : ∀ (q : ℝ), 0 < q → q < 1 → ∀ (t : ℂ),
    HasSum (fun n : ℕ => (t * (q : ℂ))^n * poch q q n)
      (phi21 q q 0 q (t * (q : ℂ))) ↔ ‖t * (q : ℂ)‖ < 1 := by
  sorry

end OMA.S_mo_135671
