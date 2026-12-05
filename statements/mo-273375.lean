import Mathlib

/-!
# A convergent relation between the integral at positive and negative integers

Source: https://mathoverflow.net/questions/273375
The inner sums are grouped by k. The identities recover each value from
values at multiples of the opposite argument.
-/

namespace OMA.S_mo_273375

noncomputable def f (n : ℤ) : ℝ :=
  ∫ x in (0:ℝ)..1, ((Real.pi*x/2)/Real.sin (Real.pi*x/2)) ^ (2*n)

theorem main :
    ∀ n : ℕ, let w : ℝ := (2/Real.pi)^(2*n)
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k+1),
      (-1:ℝ)^j * k.choose j * f (-(n:ℤ)*j)) (f n) ∧
    HasSum (fun k : ℕ ↦ w * ∑ j ∈ Finset.range (k+1),
      (-1:ℝ)^j * k.choose j * w^j * f ((n:ℤ)*j)) (f (-(n:ℤ))) := by
  sorry

end OMA.S_mo_273375
