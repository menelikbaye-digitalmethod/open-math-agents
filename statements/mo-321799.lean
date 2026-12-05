import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate

/-!
# MathOverflow 321799
https://mathoverflow.net/questions/321799

The question asks for weighted systems of identities on finite algebras for which
every one-entry local minimum satisfies all the identities. A family is given
by any collection of unary iteration identities with a common exponent
difference. The post also discusses the method for semigroups and lattices.
-/

namespace OMA.S_mo_321799

open Function

universe u v

/-- The number of assignments violating one identity. -/
def failures {A : Type u} [Fintype A] {B : Type v} [DecidableEq B]
    (left right : A → B) : ℕ :=
  (Finset.univ.filter fun x => left x ≠ right x).card

def unaryScore {A : Type u} [Fintype A] [DecidableEq A] {I : Type v} [Fintype I]
    (d : ℕ) (depth weight : I → ℕ) (f : A → A) : ℕ :=
  ∑ i, weight i * failures (f^[depth i + d]) (f^[depth i])

def assocScore {A : Type u} [Fintype A] [DecidableEq A] (m : A × A → A) : ℕ :=
  failures (fun t : A × A × A => m (m (t.1, t.2.1), t.2.2))
    (fun t => m (t.1, m (t.2.1, t.2.2)))

/-- The sum of the eight violation probabilities in the post,
multiplied by the cube of the carrier size. -/
def latticeScore {A : Type u} [Fintype A] [DecidableEq A] (m j : A × A → A) : ℕ :=
  let n := Fintype.card A
  n * failures m (fun t => m t.swap) +
  n * failures j (fun t => j t.swap) +
  n ^ 2 * failures (fun x => m (x, x)) id +
  n ^ 2 * failures (fun x => j (x, x)) id +
  assocScore m + assocScore j +
  n * failures (fun t => j (m t, t.1)) (fun t => t.1) +
  n * failures (fun t => m (j t, t.1)) (fun t => t.1)

theorem main :
    (∀ (A : Type u) [Fintype A] [DecidableEq A]
        (I : Type v) [Fintype I] (d : ℕ) (depth weight : I → ℕ),
      (∀ i, 0 < weight i) → ∀ f : A → A,
      (∀ x y, unaryScore d depth weight f ≤ unaryScore d depth weight (update f x y)) →
      ∀ i x, (f^[depth i + d]) x = (f^[depth i]) x) ∧
    (∃ m : Fin 3 × Fin 3 → Fin 3,
      0 < assocScore m ∧ ∀ t y, assocScore m ≤ assocScore (update m t y)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ m j : Fin n × Fin n → Fin n,
      0 < latticeScore m j ∧
      (∀ t y, y ≠ m t → latticeScore m j < latticeScore (update m t y) j) ∧
      (∀ t y, y ≠ j t → latticeScore m j < latticeScore m (update j t y))) := by sorry

end OMA.S_mo_321799
