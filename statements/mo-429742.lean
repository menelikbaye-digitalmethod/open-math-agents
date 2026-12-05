import Mathlib

/-!
# Finite groups whose polynomials share two common properties with polynomials on commutative groups

Source: https://mathoverflow.net/questions/429742
Credit: @zarnab222-dev

A function f : X -> X on a group X is a polynomial if f(x) = a_0 x a_1 x ... x a_n for all x, for some
n >= 1 and a_0, ..., a_n in X; the least such n is the degree deg(f). The source states that on a
commutative group X every polynomial has the form a x^n, which implies that any polynomial f on X has
deg(f) <= exp(X), and that the constant polynomial 1_X has deg(1_X) = exp(X), where
exp(X) = min{n >= 1 : x^n = 1 for all x}.
This states these two consequences for every finite commutative group X.
Conventions: a_0 x a_1 x ... x a_n is written a_0 (x a_1) (x a_2) ... (x a_n); exp(X) is Mathlib's
`Monoid.exponent`, which for a finite group is exactly that minimum.
-/

namespace OMA.S_mo_429742

/-- `f` has a representation a_0 x a_1 x ... x a_n with `n` occurrences of x. -/
def IsRep {X : Type} [Group X] (f : X → X) (n : ℕ) : Prop :=
  ∃ a : Fin (n + 1) → X, ∀ x, f x = a 0 * (List.ofFn fun i : Fin n => x * a i.succ).prod

/-- `f` is a polynomial. -/
def IsPoly {X : Type} [Group X] (f : X → X) : Prop := ∃ n, 1 ≤ n ∧ IsRep f n

/-- The degree of a polynomial: the least `n >= 1` admitting a representation. -/
noncomputable def deg {X : Type} [Group X] (f : X → X) : ℕ := sInf {n | 1 ≤ n ∧ IsRep f n}

theorem main : ∀ (X : Type) [CommGroup X] [Finite X],
    (∀ f : X → X, IsPoly f → deg f ≤ Monoid.exponent X) ∧
      deg (fun _ : X => (1 : X)) = Monoid.exponent X := by
  sorry

end OMA.S_mo_429742
