import Mathlib

/-!
# Order of E[max_i |x_i + z_i| - max_i |z_i|]

Source: https://mathoverflow.net/questions/484099
Credit: @zarnab222-dev

Let z_1, ..., z_n be iid standard normal, x in R^n, and F(x) = E[ ||x + z||_inf - ||z||_inf ].
The source asserts: in fact, we easily see (1/2)||x||_inf <= F(x) <= ||x||_inf if
||x||_inf >= 2 E||z||_inf. Stated here for every n and every x : Fin n -> R. Conventions: the law
of z is the product of n copies of gaussianReal 0 1; the norm on Fin n -> R is Mathlib's sup norm,
which is max_i |u_i| (and 0 when n = 0); E is the Bochner integral.
-/

namespace OMA.S_mo_484099

/-- The law of a vector of `n` iid standard normal variables. -/
noncomputable def gauss (n : ℕ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

/-- F(x) = E[ ||x + z||_inf - ||z||_inf ]. -/
noncomputable def F (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∫ z, (‖x + z‖ - ‖z‖) ∂(gauss n)

theorem main : ∀ n : ℕ, ∀ x : Fin n → ℝ, 2 * (∫ z, ‖z‖ ∂(gauss n)) ≤ ‖x‖ →
    ‖x‖ / 2 ≤ F n x ∧ F n x ≤ ‖x‖ := by
  sorry

end OMA.S_mo_484099
