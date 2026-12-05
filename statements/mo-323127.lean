import Mathlib

/-! A family of nondegenerate, finitely supported probability distributions
with a discrete parameter space, closed under addition and multiplication of
independent samples. The parameters are finite expressions built from a
two-point law using sums and products.

Source: https://mathoverflow.net/questions/323127
-/

namespace OMA.S_mo_323127

inductive Parameter
  | coin
  | add (left right : Parameter)
  | mul (left right : Parameter)
  deriving DecidableEq

theorem main :
    ∃ law : Parameter → PMF ℝ,
      (∀ p, (law p).support.Finite ∧
        ∃ x y : ℝ, x ∈ (law p).support ∧ y ∈ (law p).support ∧ x ≠ y) ∧
      (∀ p q, law (.add p q) = (law p).bind (fun x => (law q).map (fun y => x + y))) ∧
      (∀ p q, law (.mul p q) = (law p).bind (fun x => (law q).map (fun y => x * y))) :=
  by sorry

end OMA.S_mo_323127
