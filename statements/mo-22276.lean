import Mathlib

/-!
# The determinant of a quasi-isomorphism of two-term complexes

Source: https://mathoverflow.net/questions/22276

With the determinant line det(E₀) ⊗ det(E₁)*, we order the degree-zero basis as
(boundaries, homology lifts) and the degree-one basis as (boundary lifts, cycles).
In an adapted frame the differential is the identity on the boundary summand. Its
two determinant factors cancel, leaving the determinant of H₀ divided by that of H₁.

Choose a maximal nonsingular minor in each differential by row and column permutations.
The formula also allows arbitrary invertible changes of supplied bases. In the new
coordinates the upper left minor is the pivot. Its Schur complement vanishes. The two
smaller matrices below give the induced maps on the cokernel and kernel. Their determinants
test the quasi-isomorphism condition even when neither chain map is square.
-/
namespace OMA.S_mo_22276
open Matrix
abbrev V (r h:ℕ) := Fin r ⊕ Fin h
abbrev Sq (i:Type*) := Matrix i i ℂ
abbrev BasisChange (r h:ℕ) := (Sq (V r h))ˣ
abbrev Diff (r a b:ℕ) := Matrix (V r a) (V r b) ℂ
abbrev MapAt (s r h:ℕ) := Matrix (V s h) (V r h) ℂ

noncomputable def standard (r a b:ℕ) : Diff r a b := fromBlocks 1 0 0 0
structure Frame {r a b:ℕ} (d:Diff r a b) where
  zeroBasis : BasisChange r a
  oneBasis : BasisChange r b
  compatible : d*oneBasis.val= zeroBasis.val*standard r a b

noncomputable def change {r s a b:ℕ} (target:BasisChange s a) (source:BasisChange r b)
    (f:Matrix (V s a) (V r b) ℂ) : Matrix (V s a) (V r b) ℂ := (target⁻¹).val*f*source.val
noncomputable def volumeRatio {r a b:ℕ} (p:BasisChange r a) (q:BasisChange r b) := p.val.det/q.val.det
noncomputable def pivot {r a b:ℕ} (d:Diff r a b) : Prop :=
  d.toBlocks₁₁.det≠0 ∧ d.toBlocks₂₂=d.toBlocks₂₁*d.toBlocks₁₁⁻¹*d.toBlocks₁₂

noncomputable def onCoker {s r a b:ℕ} (dF:Diff s a b) (f:MapAt s r a) :=
  f.toBlocks₂₂-dF.toBlocks₂₁*dF.toBlocks₁₁⁻¹*f.toBlocks₁₂
noncomputable def onKer {s r a b:ℕ} (dE:Diff r a b) (f:MapAt s r b) :=
  f.toBlocks₂₂-f.toBlocks₂₁*dE.toBlocks₁₁⁻¹*dE.toBlocks₁₂

/-- Characterization of the induced scalar in the original bases by its action on
every homology determinant generator. Frames use matched boundary bases in both degrees. -/
noncomputable def represents {r s a b:ℕ} (dE:Diff r a b) (dF:Diff s a b)
    (f₀:MapAt s r a) (f₁:MapAt s r b) (z:ℂ) : Prop :=
  Nonempty (Frame dE) ∧ Nonempty (Frame dF) ∧
  ∀ (P:Frame dE) (Q:Frame dF),
    let H₀ := (change Q.zeroBasis P.zeroBasis f₀).toBlocks₂₂
    let H₁ := (change Q.oneBasis P.oneBasis f₁).toBlocks₂₂
    H₀.det≠0 ∧ H₁.det≠0 ∧ z*volumeRatio P.zeroBasis P.oneBasis =
      volumeRatio Q.zeroBasis Q.oneBasis*(H₀.det/H₁.det)

theorem main :
    (∀ {r s a b:ℕ} (dE:Diff r a b) (dF:Diff s a b) (f₀:MapAt s r a) (f₁:MapAt s r b)
      (E₀:BasisChange r a) (E₁:BasisChange r b) (F₀:BasisChange s a) (F₁:BasisChange s b),
      let e:=change E₀ E₁ dE
      let f:=change F₀ F₁ dF
      let A:=onCoker f (change F₀ E₀ f₀)
      let B:=onKer e (change F₁ E₁ f₁)
      f₀*dE=dF*f₁ → pivot e → pivot f → A.det≠0 → B.det≠0 →
      represents dE dF f₀ f₁
        ((volumeRatio F₀ F₁/volumeRatio E₀ E₁)*(f.toBlocks₁₁.det/e.toBlocks₁₁.det)*(A.det/B.det))) ∧
    (∀ {r s t a b:ℕ} (dE:Diff r a b) (dF:Diff s a b) (dG:Diff t a b)
      (f₀:MapAt s r a) (f₁:MapAt s r b) (g₀:MapAt t s a) (g₁:MapAt t s b) (z w:ℂ),
      f₀*dE=dF*f₁ → g₀*dF=dG*g₁ → represents dE dF f₀ f₁ z → represents dF dG g₀ g₁ w →
      represents dE dG (g₀*f₀) (g₁*f₁) (w*z)) := by
  sorry
end OMA.S_mo_22276
