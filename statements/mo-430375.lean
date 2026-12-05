import Mathlib
/-! # High-dimensional uniform distribution
Source: https://mathoverflow.net/questions/430375

Counterexample even when the mean equations HAVE a finite Gibbs solution. On a
three-letter counting space take the two observables f and -f, both with target
zero. Their one-sided windows force an exact equality. Irrationality makes the
uniform shell miss both nonzero letters at EVERY width and dimension. In
contrast the moment-matched Gibbs iid calculation gives positive probability
to the first coordinate being the positive letter.
-/
namespace OMA.S_mo_430375
abbrev A := Option Bool
noncomputable def f : A → ℝ
  | none => 0
  | some true => 1
  | some false => -Real.sqrt 2
noncomputable def mean (g : A → ℝ) {n : ℕ} (x : Fin (n+1) → A) := (∑ i, g (x i)) / (n+1 : ℝ)
noncomputable def shell (n : ℕ) (δ : ℝ) := Finset.univ.filter fun x : Fin (n+1) → A =>
  mean f x ∈ Set.Icc 0 δ ∧ mean (fun a => -f a) x ∈ Set.Icc 0 δ
noncomputable def mass (n : ℕ) (δ : ℝ) : ℝ := ((shell n δ).filter (fun x => x 0 = some true)).card / ((shell n δ).card : ℝ)
/-- Effective parameter t = λ₁ - λ₂, since the second observable is -f. -/
noncomputable def p (t : ℝ) (a : A) := Real.exp (t*f a) / ∑ b : A, Real.exp (t*f b)
theorem main :
  (∀ n δ, 0 < δ → shell n δ = {fun _ => none}) ∧
  (∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0) ∧
  (∀ n δ, 0 < δ → mass n δ = 0) ∧
  (∃ L : ℝ → ℝ, (∀ δ, 0 < δ → Filter.Tendsto (fun n => mass n δ) Filter.atTop (nhds (L δ))) ∧
    Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ t, 0 < p t (some true)) := by sorry
end OMA.S_mo_430375
