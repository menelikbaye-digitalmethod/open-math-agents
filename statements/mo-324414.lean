import Mathlib

/-!
# Traceless sobolev forms on compact manifolds with boundary
https://mathoverflow.net/questions/324414

We use a finite localized coefficient presentation of Sobolev forms. `V` is
H¹ of the p-forms, `W` is boundary L² of the p-forms, and `S` is the image
of the smooth forms. Each coefficient is either tangential or contains the
boundary normal covector. `read` takes localized coefficients in a boundary
adapted frame, and `put` reconstructs from one coefficient using a cutoff.
The scalar spaces are H¹ and boundary L², with smooth subspace `A` and scalar
trace `t`. Interior coefficients can be treated as normal coefficients (they
have no boundary contribution). The two scalar density facts are the usual
smooth approximation and the degree-zero fact in the question.
-/
namespace OMA.S_mo_324414

theorem main :
    ∀ {U B V W : Type*}
      [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (A : Submodule ℝ U) (S : Submodule ℝ V)
      (t : U →L[ℝ] B) (T : V →L[ℝ] W)
      (n : ℕ) (tan : Fin n → Prop) [DecidablePred tan]
      (read : Fin n → V →L[ℝ] U) (put : Fin n → U →L[ℝ] V)
      (bRead : Fin n → W →L[ℝ] B) (bPut : Fin n → B →L[ℝ] W),
      Dense (A : Set U) →
      (∀ u : U, t u = 0 → u ∈ closure ((A : Set U) ∩ {x | t x = 0})) →
      (∀ v, ∑ j, put j (read j v) = v) →
      (∀ j u, u ∈ A → put j u ∈ S) →
      (∀ j, tan j → ∀ v, t (read j v) = bRead j (T v)) →
      (∀ j u, T (put j u) = if tan j then bPut j (t u) else 0) →
      closure ((S : Set V) ∩ {v | T v = 0}) = {v | T v = 0} := by sorry

end OMA.S_mo_324414
