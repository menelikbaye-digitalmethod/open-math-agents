import Mathlib

/-!
# An affine simplex coequalizer that is not a finite Δ-complex

Source: https://mathoverflow.net/questions/215178

Take both spaces to be the single 1-simplex [0,1]. The two maps are the identity
and the affine closed embedding onto [0,1/2]. The topological coequalizer identifies
each x with x/2. Its nonclosed class of 1 prevents it from being the realization
of a finite Δ-complex, since such realizations are Hausdorff.
-/

namespace OMA.S_mo_215178

abbrev Simplex := Set.Icc (0 : ℝ) 1

noncomputable def half (x : Simplex) : Simplex :=
  ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

def RelationOnSimplex (x y : Simplex) : Prop := half x = y

abbrev Coequalizer := Quot RelationOnSimplex

theorem main : ¬ T1Space Coequalizer := by
  sorry

end OMA.S_mo_215178
