import Mathlib
/- Title: Principle of unique choice in homotopy type theory. Source: https://mathoverflow.net/questions/426106 -/
namespace OMA.S_mo_426106
universe u
structure IsContr (alpha : Sort u) where
  center : alpha
  contr : forall x : alpha, x = center
 theorem main :
    forall (A B : Type u) (R : A -> B -> Prop),
      (forall x : A, IsContr {y : B // R x y}) ->
        Nonempty (Sigma fun f : A -> B => forall x : A, IsContr (R x (f x))) := by
  sorry
end OMA.S_mo_426106
