import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A model of bounded arithmetic isomorphic to its intersection of definable cuts

Source: https://mathoverflow.net/questions/390617
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This formalizes Question 2. The arithmetic language has zero, one, addition,
multiplication and strict order, with successor given by adding one. Its base
theory is the discretely ordered commutative semiring axioms. Bounded induction
gives IΔ₀, and full first-order induction gives PA. Cuts may use parameters.
-/

namespace OMA.S_mo_390617

inductive Term (n : ℕ) where
  | var (i : Fin n)
  | zero
  | one
  | add (s t : Term n)
  | mul (s t : Term n)

def Term.eval {M : Type*} [CommSemiring M] {n : ℕ} (a : Fin n → M) : Term n → M
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .add s t => s.eval a + t.eval a
  | .mul s t => s.eval a * t.eval a

/-- Formulas with a fixed number of variables. Quantifiers append one variable. -/
inductive Formula : ℕ → Type where
  | falsum {n : ℕ} : Formula n
  | equal {n : ℕ} (s t : Term n) : Formula n
  | less {n : ℕ} (s t : Term n) : Formula n
  | imp {n : ℕ} (φ ψ : Formula n) : Formula n
  | allLt {n : ℕ} (bound : Term n) (φ : Formula (n + 1)) : Formula n
  | all {n : ℕ} (φ : Formula (n + 1)) : Formula n

def Formula.IsBounded : {n : ℕ} → Formula n → Prop
  | _, .falsum | _, .equal _ _ | _, .less _ _ => True
  | _, .imp φ ψ => φ.IsBounded ∧ ψ.IsBounded
  | _, .allLt _ φ => φ.IsBounded
  | _, .all _ => False

def Formula.Realize {M : Type*} [CommSemiring M] [LinearOrder M] :
    {n : ℕ} → Formula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, a => s.eval a = t.eval a
  | _, .less s t, a => s.eval a < t.eval a
  | _, .imp φ ψ, a => φ.Realize a → ψ.Realize a
  | _, .allLt bound φ, a => ∀ x < bound.eval a, φ.Realize (Fin.snoc a x)
  | _, .all φ, a => ∀ x, φ.Realize (Fin.snoc a x)

/-- One induction axiom, with the parameters universally quantified. -/
def InductionHolds (M : Type*) [CommSemiring M] [LinearOrder M]
    {n : ℕ} (φ : Formula (n + 1)) : Prop :=
  ∀ a : Fin n → M,
    φ.Realize (Fin.snoc a 0) →
    (∀ x, φ.Realize (Fin.snoc a x) → φ.Realize (Fin.snoc a (x + 1))) →
    ∀ x, φ.Realize (Fin.snoc a x)

def IsCut {M : Type*} [CommSemiring M] [LinearOrder M] (P : M → Prop) : Prop :=
  P 0 ∧ (∀ x y, x < y → P y → P x) ∧ (∀ x, P x → P (x + 1))

def InEveryDefinableCut {M : Type*} [CommSemiring M] [LinearOrder M] (x : M) : Prop :=
  ∀ (n : ℕ) (φ : Formula (n + 1)) (a : Fin n → M),
    IsCut (fun y => φ.Realize (Fin.snoc a y)) → φ.Realize (Fin.snoc a x)

universe u

theorem main : ∃ (M : Type u) (_ : CommSemiring M) (_ : LinearOrder M),
    (0 : M) ≠ 1 ∧
    (∀ x y : M, x < y ↔ ∃ z, y = x + z + 1) ∧
    (∀ (n : ℕ) (φ : Formula (n + 1)), φ.IsBounded → InductionHolds M φ) ∧
    (∃ (n : ℕ) (φ : Formula (n + 1)), ¬ InductionHolds M φ) ∧
    ∃ e : M ≃ {x : M // InEveryDefinableCut x},
      (e 0).val = 0 ∧ (e 1).val = 1 ∧
      (∀ x y, (e (x + y)).val = (e x).val + (e y).val) ∧
      (∀ x y, (e (x * y)).val = (e x).val * (e y).val) ∧
      ∀ x y, x < y ↔ (e x).val < (e y).val := by
  sorry

end OMA.S_mo_390617
