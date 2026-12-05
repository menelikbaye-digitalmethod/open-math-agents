import Mathlib

/-!
# Multiplicative maps separating a quasigroup force a group

Takao Inoué, *Constructive Peter–Weyl Theory: What Is Known and What Remains Open*,
Lemma 8.1. https://arxiv.org/abs/2603.17618

A nonempty quasigroup is given by a multiplication whose left and right
translations are bijections. If a family of multiplicative maps to groups
jointly separates its points, its multiplication is associative and extends
to a group structure on the same carrier.
-/

namespace OMA.S_arxiv_2603_17618

theorem main : ∀ {Q I : Type*} [Nonempty Q] (product : Q → Q → Q)
    (leftDiv : ∀ a, Function.Bijective (product a))
    (rightDiv : ∀ a, Function.Bijective (fun x => product x a))
    (K : I → Type*) [∀ i, Group (K i)] (ρ : ∀ i, Q → K i)
    (mapProduct : ∀ i x y, ρ i (product x y) = ρ i x * ρ i y)
    (separates : ∀ x y, (∀ i, ρ i x = ρ i y) → x = y),
    (∀ x y z, product (product x y) z = product x (product y z)) ∧
      ∃ grp : Group Q, letI := grp; ∀ x y, x * y = product x y := by
  sorry

end OMA.S_arxiv_2603_17618
