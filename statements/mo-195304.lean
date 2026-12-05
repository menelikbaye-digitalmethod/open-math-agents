import Mathlib
/-! # Solution to a parabolic PDE
https://mathoverflow.net/questions/195304

The initial heat potential uses initial source time zero. At time zero the operator is assigned the initial trace.
-/
namespace OMA.S_mo_195304
open scoped ContDiff
noncomputable def w (n : ℕ) : ℝ := (n + 1/2 : ℝ) * Real.pi
noncomputable def G (x y t : ℝ) : ℝ := ∑' n : ℕ, 2 * Real.cos (w n*x) * Real.cos (w n*y) * Real.exp (-(w n)^2*t)
noncomputable def F (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := if t = 0 then f x else
  (∫ y in (0:ℝ)..1, G x y t * f y) - (∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..1, deriv (fun z => G x z (t-s)) y * b y * u y s) + (∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..1, G x y (t-s)*(l y - deriv b y)*u y s) + (∫ s in (0:ℝ)..t, G x 1 (t-s)*(1+b 1)*(∫ y in (0:ℝ)..1, k y*u y t)) - ∫ s in (0:ℝ)..t, G x 0 (t-s)*(b 0+q)*u 0 s
theorem main : ∀ (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ), ContDiff ℝ 1 b → ContDiff ℝ 1 l → ContDiff ℝ ∞ k → ContDiff ℝ ∞ f → deriv f 0 = q*f 0 → f 1 = (∫ y in (0:ℝ)..1, k y*f y) → (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ t ≥ 0, u x t = F b l k f q u x t) → (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ t > 0, deriv (u x) t = deriv (fun y => deriv (fun z => u z t) y) x + b x * deriv (fun y => u y t) x + l x * u x t) ∧ (∀ x ∈ Set.Icc (0:ℝ) 1, u x 0 = f x) ∧ (∀ t > 0, derivWithin (fun x => u x t) (Set.Ici 0) 0 = q*u 0 t) ∧ (∀ t > 0, u 1 t = ∫ y in (0:ℝ)..1, k y*u y t) := by sorry
end OMA.S_mo_195304
