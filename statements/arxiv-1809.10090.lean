import Mathlib

/-!
# Restriction of quasi-fundamental weights

Christopher Daw, Alexander Gorodnik, and Emmanuel Ullmo,
*Convergence of measures on compactifications of locally symmetric spaces*, Lemma 2.6.
https://arxiv.org/abs/1809.10090

Use the orthogonal coordinates of the paper's character-space decomposition (2),
with the first factor the rational character space of the Levi's split torus.
The simple roots indexed by I lie in the first factor and restrict to its simple
root basis. The corresponding quasi-fundamental weights restrict to
quasi-fundamental weights with the same positive normalization constants.
-/

namespace OMA.S_arxiv_1809_10090

def QuasiFundamental {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    (B : LinearMap.BilinForm ℚ V) (root weight : ι → V) (d : ι → ℚ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, B (weight i) (root j) = if i = j then d i else 0)

theorem main : ∀ {ι U W : Type*} [DecidableEq ι] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup W] [Module ℚ W]
    (I : Set ι) (B : LinearMap.BilinForm ℚ (U × W))
    (root weight : ι → U × W) (d : ι → ℚ) (rootI : Module.Basis I ℚ U)
    (horth : ∀ u w, B (0, w) (u, 0) = 0)
    (hroot : ∀ i : I, root i = (rootI i, 0))
    (hweight : QuasiFundamental B root weight d),
    QuasiFundamental (B.comp (LinearMap.inl ℚ U W) (LinearMap.inl ℚ U W))
      rootI (fun i : I => (weight i).1) (fun i : I => d i) := by
  sorry

end OMA.S_arxiv_1809_10090
