import Mathlib

/-! # Completion of an algebra
Source: https://mathoverflow.net/questions/235551 -/

namespace OMA.S_mo_235551

variable {A : Type*} [Ring A]

def bracketWord : (n : ℕ) → (Fin (n+1) → A) → A
  | 0, x => x 0
  | n+1, x => x 0 * bracketWord n (fun i => x i.succ) -
      bracketWord n (fun i => x i.succ) * x 0

def weightedWord : List (ℕ × A) → A
  | [] => 1
  | (_, a) :: l => a * weightedWord l

def generators (d : ℕ) : Set A :=
  { a | ∃ l : List (ℕ × A),
      (∀ p ∈ l, ∃ x, bracketWord p.1 x = p.2) ∧
      (l.map Prod.fst).sum = d ∧ weightedWord l = a }

def nc (A : Type*) [Ring A] (d : ℕ) : TwoSidedIdeal A :=
  TwoSidedIdeal.span (generators d)

abbrev Q (A : Type*) [Ring A] (d : ℕ) := ((nc A d).ringCon).Quotient

def q (A : Type*) [Ring A] (d : ℕ) : A →+* Q A d := (nc A d).ringCon.mk'

theorem main :
    ∀ (R A : Type) [CommRing R] [IsNoetherianRing R] [Ring A] [Algebra R A],
    ∃ t : ∀ i j : ℕ, i ≤ j → Q A j →+* Q A i,
      (∀ i j h, (t i j h).comp (q A j) = q A i) ∧
      ∃ C : Subalgebra R (∀ d : ℕ, Q A d),
      (∀ x : ∀ d : ℕ, Q A d, x ∈ C ↔ ∀ i j h, t i j h (x j) = x i) ∧
      ∃ η : A →ₐ[R] C, ∀ a d, (η a : ∀ d : ℕ, Q A d) d = q A d a := by sorry

end OMA.S_mo_235551
