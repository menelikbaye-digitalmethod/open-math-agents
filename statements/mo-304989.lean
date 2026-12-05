import Mathlib

/-! # Higher traces in Hochschild cohomology
https://mathoverflow.net/questions/304989

Use bar representatives of self-extension classes of a finite dimensional representation.
We express the cochain-map identity pointwise, so it applies both to the cocycle condition and to changes of representative by coboundaries.
-/
namespace OMA.S_mo_304989

abbrev C (k A V : Type*) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] (n : ℕ) := MultilinearMap k (fun _ : Fin n => A) V

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- Inputs for the internal bar face multiplying entries i and i+1. -/
def merge {n : ℕ} (x : Fin (n+1) → A) (i j : Fin n) : A :=
  if j < i then x j.castSucc else if j = i then x i.castSucc * x i.succ else x j.succ

/-- Pointwise Hochschild coboundary for the given left and right actions. -/
def delta {V : Type*} [AddCommGroup V] [Module k V] (L : A → V → V) (R : V → A → V) {n : ℕ} (f : C k A V n) (x : Fin (n+1) → A) : V :=
  L (x 0) (f (fun i => x i.succ)) + (∑ i : Fin n, (-1 : k)^(i.val+1) • f (merge x i)) + (-1 : k)^(n+1) • R (f (fun i => x i.castSucc)) (x (Fin.last n))

noncomputable def dEnd (ρ : A →ₐ[k] Module.End k M) {n : ℕ} := @delta k A _ _ _ (Module.End k M) _ _ (fun a t => ρ a * t) (fun t a => t * ρ a) n

noncomputable def dDual {n : ℕ} := @delta k A _ _ _ (Module.Dual k A) _ _ (fun a f => f.comp (LinearMap.mulRight k a)) (fun f a => f.comp (LinearMap.mulLeft k a)) n

theorem main : ∀ [Module.Finite k M] (ρ : A →ₐ[k] Module.End k M), ∃ τ : Module.End k M →ₗ[k] Module.Dual k A,
  (∀ t a, τ t a = LinearMap.trace k M (ρ a * t)) ∧
  (∀ (n : ℕ) (f : C k A (Module.End k M) n) x, dDual (τ.compMultilinearMap f) x = τ (dEnd ρ f x)) ∧
  (∀ a, τ 1 a = LinearMap.trace k M (ρ a)) := by sorry

end OMA.S_mo_304989
