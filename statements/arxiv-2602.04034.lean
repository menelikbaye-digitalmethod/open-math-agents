import Mathlib

/-!
# Transferring uniform generation from the regular module

Stefano Fioravanti, Michael Kompatscher, and Bernardo Rossi,
*Clonoids over vector spaces*, Corollary 35.
https://arxiv.org/abs/2602.04034

For each arity, a uniform generation formula uses fixed coefficients and
fixed input substitutions that factor through tuples of the prescribed arity.
If all functions into the regular module satisfy such a formula, the same
formula works for all functions into every module over the ring.
-/

namespace OMA.S_arxiv_2602_04034

open scoped BigOperators

def Minor {A : Type} (ops : (n : ℕ) → Set ((Fin n → A) → A))
    (k n : ℕ) (g : (Fin n → A) → (Fin n → A)) : Prop :=
  ∃ (u : Fin n → (Fin k → A) → A) (v : Fin k → (Fin n → A) → A),
    (∀ i, u i ∈ ops k) ∧ (∀ i, v i ∈ ops n) ∧
      g = fun x i ↦ u i (fun j ↦ v j x)

def Uniform {A R B : Type} [Ring R] [AddCommGroup B] [Module R B]
    (ops : (n : ℕ) → Set ((Fin n → A) → A)) (k n : ℕ) : Prop :=
  ∃ (t : ℕ) (c : Fin t → R) (g : Fin t → (Fin n → A) → (Fin n → A)),
    (∀ i, Minor ops k n (g i)) ∧
      ∀ (f : (Fin n → A) → B) x, ∑ i, c i • f (g i x) = f x

theorem main : ∀ (A R B : Type) [Fintype A] [Ring R] [AddCommGroup B] [Module R B]
    (ops : (n : ℕ) → Set ((Fin n → A) → A)) (k : ℕ),
    (∀ n : ℕ, Uniform (R := R) (B := R) ops k n) →
      ∀ n : ℕ, Uniform (R := R) (B := B) ops k n := by
  sorry

end OMA.S_arxiv_2602_04034
