import Mathlib

open scoped ContDiff

/-!
# MathOverflow 288487: Extension of a generalized function to the plane

Let `φ` be a distribution (generalized function) on `ℝ² \ {0}` whose distributional differential
`dφ = (∂₁ φ, ∂₂ φ)` extends to a pair of distributions `(U, V)` on the whole plane `ℝ²`.

Then `φ` itself extends to a distribution `φ_ext` on `ℝ²`.
-/

namespace OMA.S_mo_288487

/-- First partial derivative `∂₁ f(x, y)` of a function `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2)) p.1

/-- Second partial derivative `∂₂ f(x, y)` of a function `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- Iterated partial derivative `∂₁^i ∂₂^j f`. -/
noncomputable def iterPartial (i j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialX^[i] (partialY^[j] f)

/-- Smooth compactly supported test functions `C_c^∞(Ω, ℝ)` on a subset `Ω ⊆ ℝ × ℝ`. -/
def TestFunc (Ω : Set (ℝ × ℝ)) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f : ℝ × ℝ → ℝ | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add _ _).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun c {f} hf =>
    ⟨hf.1.const_smul c, hf.2.1.comp_left (smul_zero c),
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩

/-- First partial derivative on test functions `TestFunc Ω`. -/
noncomputable def testPartialX {Ω : Set (ℝ × ℝ)} (f : TestFunc Ω) : TestFunc Ω :=
  ⟨partialX f.1,
    by
      have heq : partialX f.1 = fun p : ℝ × ℝ => fderiv ℝ f.1 p (1, 0) := by
        funext p
        have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        have h2 : HasFDerivAt f.1 (fderiv ℝ f.1 p) p :=
          (f.2.1.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact (h2.comp_hasDerivAt p.1 h1).deriv
      rw [heq]
      exact (f.2.1.fderiv_right (by simp)).clm_apply contDiff_const,
    HasCompactSupport.of_support_subset_isCompact f.2.2.1 (fun p hp => by
      by_contra hnot
      have hU : (tsupport f.1)ᶜ ∈ nhds p := (isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot
      have hzero : (fun x : ℝ => f.1 (x, p.2)) =ᶠ[nhds p.1] fun _ => 0 := by
        have hcont : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 :=
          continuousAt_id.prodMk continuousAt_const
        filter_upwards [hcont.preimage_mem_nhds hU] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      have hderiv0 : partialX f.1 p = 0 := by
        unfold partialX
        rw [hzero.deriv_eq, deriv_const]
      exact hp hderiv0),
    (closure_minimal (fun p hp => by
      by_contra hnot
      have hU : (tsupport f.1)ᶜ ∈ nhds p := (isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot
      have hzero : (fun x : ℝ => f.1 (x, p.2)) =ᶠ[nhds p.1] fun _ => 0 := by
        have hcont : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 :=
          continuousAt_id.prodMk continuousAt_const
        filter_upwards [hcont.preimage_mem_nhds hU] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      have hderiv0 : partialX f.1 p = 0 := by
        unfold partialX
        rw [hzero.deriv_eq, deriv_const]
      exact hp hderiv0) (isClosed_tsupport f.1)).trans f.2.2.2⟩

/-- Second partial derivative on test functions `TestFunc Ω`. -/
noncomputable def testPartialY {Ω : Set (ℝ × ℝ)} (f : TestFunc Ω) : TestFunc Ω :=
  ⟨partialY f.1,
    by
      have heq : partialY f.1 = fun p : ℝ × ℝ => fderiv ℝ f.1 p (0, 1) := by
        funext p
        have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        have h2 : HasFDerivAt f.1 (fderiv ℝ f.1 p) p :=
          (f.2.1.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact (h2.comp_hasDerivAt p.2 h1).deriv
      rw [heq]
      exact (f.2.1.fderiv_right (by simp)).clm_apply contDiff_const,
    HasCompactSupport.of_support_subset_isCompact f.2.2.1 (fun p hp => by
      by_contra hnot
      have hU : (tsupport f.1)ᶜ ∈ nhds p := (isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot
      have hzero : (fun y : ℝ => f.1 (p.1, y)) =ᶠ[nhds p.2] fun _ => 0 := by
        have hcont : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hcont.preimage_mem_nhds hU] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hderiv0 : partialY f.1 p = 0 := by
        unfold partialY
        rw [hzero.deriv_eq, deriv_const]
      exact hp hderiv0),
    (closure_minimal (fun p hp => by
      by_contra hnot
      have hU : (tsupport f.1)ᶜ ∈ nhds p := (isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot
      have hzero : (fun y : ℝ => f.1 (p.1, y)) =ᶠ[nhds p.2] fun _ => 0 := by
        have hcont : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hcont.preimage_mem_nhds hU] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hderiv0 : partialY f.1 p = 0 := by
        unfold partialY
        rw [hzero.deriv_eq, deriv_const]
      exact hp hderiv0) (isClosed_tsupport f.1)).trans f.2.2.2⟩

/-- Natural inclusion of test functions `C_c^∞(Ω₁) ↪ C_c^∞(Ω₂)` for `Ω₁ ⊆ Ω₂`. -/
def includeTest {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hΩ : Ω₁ ⊆ Ω₂) (f : TestFunc Ω₁) : TestFunc Ω₂ :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hΩ⟩

/-- Continuity condition defining a Schwartz distribution `T ∈ D'(Ω)`: on every compact `K ⊆ Ω`,
`|T f|` is bounded by a finite-order `C^N` seminorm of `f` on `K`. -/
def IsDist {Ω : Set (ℝ × ℝ)} (T : TestFunc Ω →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : TestFunc Ω, tsupport f.1 ⊆ K →
        |T f| ≤ C * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K)

/-- The punctured plane `ℝ² \ {0}`. -/
abbrev puncturedPlane : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ≠ (0, 0)}

/-- The whole plane `ℝ²`. -/
abbrev plane : Set (ℝ × ℝ) := Set.univ

/-- Answer to MathOverflow 288487: if a distribution `φ ∈ D'(ℝ² \ {0})` has distributional
differential `(∂₁ φ, ∂₂ φ)` extending to distributions `(U, V) ∈ D'(ℝ²)²`, then `φ` itself extends
to a distribution `φ_ext ∈ D'(ℝ²)`. -/
theorem main :
    ∀ (φ : TestFunc puncturedPlane →ₗ[ℝ] ℝ) (U V : TestFunc plane →ₗ[ℝ] ℝ),
      IsDist φ → IsDist U → IsDist V →
      (∀ f : TestFunc puncturedPlane,
        U (includeTest (Set.subset_univ _) f) = -φ (testPartialX f)) →
      (∀ f : TestFunc puncturedPlane,
        V (includeTest (Set.subset_univ _) f) = -φ (testPartialY f)) →
      ∃ φ_ext : TestFunc plane →ₗ[ℝ] ℝ,
        IsDist φ_ext ∧
        ∀ f : TestFunc puncturedPlane,
          φ_ext (includeTest (Set.subset_univ _) f) = φ f := by
  sorry

end OMA.S_mo_288487
