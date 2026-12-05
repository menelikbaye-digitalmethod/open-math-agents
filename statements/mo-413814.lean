import Mathlib

/-! Best constant for Sobolev-type inequality. Source: https://mathoverflow.net/questions/413814 -/
namespace OMA.S_mo_413814

/-- The three coordinates are the gradient-square, lower-power and upper-power
integrals of nonzero competitors. The closure laws express multiplication of a
competitor by a positive constant and spatial dilation with compensating amplitude.
The correspondence is for every constant, hence also for the sharp bounds. -/
theorem main : ∀ (d p J : ℝ), 0 < d → 1 < p → 0 < J →
  let a := 2 - d + d / p
  let b := d * (p - 1) / (2 * p)
  0 < a →
  let u := b / (a + b)
  let v := a / (a + b)
  let k := 2*u + (p+1)*v
  let θ := 2*u/k
  ∀ (S : Set (ℝ × ℝ × ℝ)),
    (∀ x y z, (x,y,z) ∈ S → 0 < x ∧ 0 < y ∧ 0 < z) →
    (∀ x y z, (x,y,z) ∈ S → ∀ s : ℝ, 0 < s →
      (s ^ (2:ℝ) * x, s ^ (p+1) * y, s ^ (2*p) * z) ∈ S) →
    (∀ x y z, (x,y,z) ∈ S → ∀ t : ℝ, 0 < t →
      (t ^ a * x, t ^ (-b) * y, z) ∈ S) →
    ∀ A : ℝ, 0 < A →
    ((∀ x y z, (x,y,z) ∈ S → z ^ (1/(2*p)) ≤
      A * (x ^ (1/2:ℝ)) ^ θ * (y ^ (1/(p+1))) ^ (1-θ)) ↔
     (∀ x y z, (x,y,z) ∈ S → z = 2*p*J →
       ((2*p*J) ^ (k/(2*p)) / (A ^ k * (2*u) ^ u * ((p+1)*v) ^ v)) ≤
       x/2 + y/(p+1))) := by sorry

end OMA.S_mo_413814
