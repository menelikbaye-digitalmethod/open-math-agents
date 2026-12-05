import Mathlib

/-!
Let `R` be a real closed field and `f : R → R`. Let `F(f)` be the set of semialgebraic
subsets of `R^2` containing `(t, f t)` for all `0 < t < ε`, for some `ε > 0`.
If `(R, f)` is an o-minimal structure, then `F(f)` is an ultrafilter
(for every semialgebraic `s`, either `s` or its complement lies in `F(f)`).
Source: https://mathoverflow.net/questions/91928
-- Credit: @max-otc
-/

universe u

namespace OMA.S_mo_91928

/-- Semialgebraic subsets of `R × R`: Boolean combinations of sets `{p = 0}`, `{p > 0}`
with `p` a polynomial in two variables. -/
inductive Semialgebraic {R : Type u} [Field R] [LinearOrder R] :
    Set (R × R) → Prop
  | zero (p : MvPolynomial (Fin 2) R) :
      Semialgebraic {z | MvPolynomial.eval ![z.1, z.2] p = 0}
  | pos (p : MvPolynomial (Fin 2) R) :
      Semialgebraic {z | 0 < MvPolynomial.eval ![z.1, z.2] p}
  | compl {s : Set (R × R)} : Semialgebraic s → Semialgebraic sᶜ
  | inter {s t : Set (R × R)} : Semialgebraic s → Semialgebraic t → Semialgebraic (s ∩ t)

/-- Subsets of `R^n` definable (with parameters) in the structure `(R, +, *, 0, 1, <, f)`. -/
inductive Definable {R : Type u} [Field R] [LinearOrder R] (f : R → R) :
    (n : ℕ) → Set (Fin n → R) → Prop
  | zero {n : ℕ} (p : MvPolynomial (Fin n) R) :
      Definable f n {x | MvPolynomial.eval x p = 0}
  | pos {n : ℕ} (p : MvPolynomial (Fin n) R) :
      Definable f n {x | 0 < MvPolynomial.eval x p}
  | graph {n : ℕ} (i j : Fin n) : Definable f n {x | x i = f (x j)}
  | compl {n : ℕ} {s : Set (Fin n → R)} : Definable f n s → Definable f n sᶜ
  | inter {n : ℕ} {s t : Set (Fin n → R)} :
      Definable f n s → Definable f n t → Definable f n (s ∩ t)
  | proj {n : ℕ} {s : Set (Fin (n + 1) → R)} :
      Definable f (n + 1) s →
      Definable f n {x | ∃ y : R, Fin.snoc (α := fun _ => R) x y ∈ s}

/-- `(R, f)` is o-minimal: every definable subset of `R` is a finite union of
points and intervals, i.e. a finite union of order-convex sets. -/
def IsOMinimalWith {R : Type u} [Field R] [LinearOrder R] (f : R → R) : Prop :=
  ∀ s : Set (Fin 1 → R), Definable f 1 s →
    ∃ T : Finset (Set R), (∀ I ∈ T, I.OrdConnected) ∧
      s = {x | x 0 ∈ ⋃ I ∈ T, I}

def EventuallyOnPositiveGraph {R : Type u} [Field R] [LinearOrder R]
    (f : R → R) (s : Set (R × R)) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → (t, f t) ∈ s

def SemialgebraicUltrafilterClaim {R : Type u} [Field R] [LinearOrder R]
    (f : R → R) : Prop :=
  ∀ s : Set (R × R), Semialgebraic s →
    EventuallyOnPositiveGraph f s ∨ EventuallyOnPositiveGraph f sᶜ

theorem main :
    ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (f : R → R), IsOMinimalWith f → SemialgebraicUltrafilterClaim f := by
  sorry

end OMA.S_mo_91928
