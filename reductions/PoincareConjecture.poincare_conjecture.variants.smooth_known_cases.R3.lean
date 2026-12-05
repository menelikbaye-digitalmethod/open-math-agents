import FormalConjectures.Millennium.Poincare

/-! The high-dimensional cases reduce to a two-disk presentation and an
isotopy of a single angular transition. A smooth radial cutoff constructs a
diffeomorphism without differentiating a nonlinear cone at its vertex.
Every normalized invertible linear change has such a filling. The raw
cone is differentiable at its vertex precisely for similarities. The compactly
supported correction is glued in stereographic coordinates.
The two-disk approach comes from desk note #467001 and PR 112711. -/
-- uses note #467001

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

open Metric Set Filter PoincareConjecture IsManifold InnerProductSpace
open scoped Manifold ContDiff ContinuousMap Topology EuclideanGeometry RealInnerProductSpace

universe u

/-- The low-dimensional classifications. Dimension five lies below the smooth
h-cobordism range for a cobordism obtained by removing the two disks. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({1, 2, 3, 5} : Set ℕ) → SmoothConjectureFor.{0} n

/-- A two-disk presentation of a homotopy sphere, expressed in a stereographic
chart. The transition is the positively homogeneous extension of a smooth
diffeomorphism of its single unit sphere. The two smooth regions overlap. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M], M ≃ₕ S →
    ∀ h : OnePoint E ≃ₜ S, let j := fun z : E => h (z : OnePoint E)
    (∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) →
    ∃ (f : S ≃ₜ M) (t : E ≃ₜ E),
      (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x) ∧ (∀ x, ‖t x‖ = ‖x‖) ∧
      (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) ∧
      (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => f (j (t.symm z))) x) ∧
      (∀ y, y ∉ j '' closedBall 0 (1/2) →
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y))

/-- Angular isotopy in dimensions with trivial group of homotopy spheres.
A homogeneous map records its action on unit directions. All endpoint,
smoothness and norm tests for the isotopy are on that one sphere. Angular
changes induced by invertible linear maps already have an explicit filling. -/
def H3 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ t : E ≃ₜ E, (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x) →
      (∀ x, ‖t x‖ = ‖x‖) →
      (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) →
      (¬∃ B : E ≃L[ℝ] E, ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
        (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
        (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,u) ∧
          ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,u))

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive homogeneity forces the derivative at the vertex to determine the entire map. -/
theorem derivative_of_positive_homogeneous {f : E → F} {L : E →L[ℝ] F}
    (hf : HasFDerivAt f L 0) (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x) (x : E) :
    L x = f x := by
  have line (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have post : HasDerivAt (fun t : ℝ => t • f x) (f x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f x)
  have comp := hf.comp_hasDerivAt_of_eq 0 (line x) (by simp)
  have other : HasDerivWithinAt (fun t : ℝ => f (t • x)) (f x) (Ici 0) 0 :=
    post.hasDerivWithinAt.congr_of_mem (fun t ht => h t ht x) (by simp)
  exact (comp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (other.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem differentiableAt_zero_iff_linear {f : E → F}
    (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x) :
    DifferentiableAt ℝ f 0 ↔ ∃ L : E →L[ℝ] F, ∀ x, f x = L x := by
  constructor
  · intro hf
    exact ⟨_, fun x => (derivative_of_positive_homogeneous hf.hasFDerivAt h x).symm⟩
  · rintro ⟨L, hL⟩
    have he : f = L := funext hL
    rw [he]
    exact L.differentiableAt

theorem cone_is_orthogonal {f : E → E}
    (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x)
    (hnorm : ∀ x, ‖f x‖ = ‖x‖) (hsurj : Function.Surjective f) :
    DifferentiableAt ℝ f 0 ↔ ∃ A : E ≃ₗᵢ[ℝ] E, ∀ x, f x = A x := by
  constructor
  · intro hf
    obtain ⟨L, hL⟩ := (differentiableAt_zero_iff_linear h).mp hf
    let a : E →ₗᵢ[ℝ] E := ⟨L.toLinearMap, fun x => (congrArg norm (hL x).symm).trans (hnorm x)⟩
    have ha : Function.Surjective a := by simpa only [show (⇑a : E → E) = f from (funext hL).symm] using hsurj
    exact ⟨LinearIsometryEquiv.ofSurjective a ha, hL⟩
  · rintro ⟨A, hA⟩
    exact (differentiableAt_zero_iff_linear h).mpr ⟨A.toContinuousLinearEquiv.toContinuousLinearMap, hA⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_linear_homogeneous (q : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    (‖r • x‖ / ‖q (r • x)‖) • q (r • x) = r • ((‖x‖ / ‖q x‖) • q x) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hx : x = 0
  · simp [hx]
  have hq : q x ≠ 0 := by simpa using hx
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, smul_smul]
  congr 1
  field_simp [hr0, norm_ne_zero_iff.mpr hq]

/-- The homogeneous extension of a normalized linear change is differentiable
at the origin exactly when the linear map is a similarity. -/
theorem normalized_cone_differentiable_iff_similarity (B : E ≃L[ℝ] E) :
    DifferentiableAt ℝ (fun x => (‖x‖ / ‖B x‖) • B x) 0 ↔
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖B x‖ = c * ‖x‖ := by
  let f := fun x => (‖x‖ / ‖B x‖) • B x
  have hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x := normalized_linear_homogeneous B
  constructor
  · intro hd
    obtain ⟨L, hL⟩ := (differentiableAt_zero_iff_linear hom).mp hd
    let K := B.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap
    have hkx (x : E) : K x = (‖x‖ / ‖B x‖) • x := by
      change B.symm (L x) = _
      rw [← hL]
      change B.symm ((‖x‖ / ‖B x‖) • B x) = _
      rw [map_smul, B.symm_apply_apply]
    obtain ⟨k, hk⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := K) fun x => by
      by_cases hx : x = 0
      · simp [hx, linearIndependent_fin2]
      · intro hi
        exact (LinearIndependent.pair_iff' hx).mp hi _ (hkx x).symm
    have hval (x : E) (hx : x ≠ 0) : k = ‖x‖ / ‖B x‖ := by
      apply smul_left_injective ℝ hx
      have he := hkx x
      rw [hk] at he
      exact he
    by_cases triv : ∀ x : E, x = 0
    · exact ⟨1, zero_lt_one, fun x => by simp [triv x]⟩
    · push Not at triv
      obtain ⟨z,hz⟩ := triv
      have hp : 0 < k := by rw [hval z hz]; exact div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr (by simpa using hz))
      refine ⟨k⁻¹, inv_pos.mpr hp, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · have hn : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
        rw [hval x hx]
        field_simp [norm_ne_zero_iff.mpr hx, hn]
  · rintro ⟨c,hc,hB⟩
    apply (differentiableAt_zero_iff_linear hom).mpr
    refine ⟨c⁻¹ • B.toContinuousLinearMap, fun x => ?_⟩
    change (‖x‖ / ‖B x‖) • B x = c⁻¹ • B x
    by_cases hx : x = 0
    · simp [hx]
    · rw [hB]
      congr 1
      field_simp [hc.ne', norm_ne_zero_iff.mpr hx]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_direction {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [norm_smul, norm_ne_zero_iff.mpr hx]

theorem positive_homogeneous_reconstruct (v : E → E)
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x) (x : E) :
    v x = ‖x‖ • v (‖x‖⁻¹ • x) := by
  by_cases hx : x = 0
  · have hz := hv 0 (le_refl _) (0 : E)
    simpa [hx] using hz
  · rw [← hv _ (norm_nonneg _), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem on_sphere_determines_cone {v w : E → E}
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x)
    (hw : ∀ (r : ℝ), 0 ≤ r → ∀ x, w (r • x) = r • w x)
    (h : ∀ u, ‖u‖ = 1 → v u = w u) (x : E) : v x = w x := by
  rw [positive_homogeneous_reconstruct v hv x, positive_homogeneous_reconstruct w hw x]
  by_cases hx : x = 0
  · simp [hx]
  · rw [h _ (unit_direction hx)]

theorem inverse_positive_homogeneous (v : E ≃ E)
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    v.symm (r • x) = r • v.symm x := by
  apply v.injective
  rw [v.apply_symm_apply, hv r hr, v.apply_symm_apply]

theorem jointly_smooth_of_unit_directions (v : ℝ → E → E)
    (hv : ∀ s (r : ℝ), 0 ≤ r → ∀ x, v s (r • x) = r • v s x)
    (s : ℝ) (hs : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,u))
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,x) := by
  let direction (z : ℝ × E) := ‖z.2‖⁻¹ • z.2
  have hn : ContDiffAt ℝ ∞ (fun z : ℝ × E => ‖z.2‖) (s,x) := contDiffAt_snd.norm ℝ hx
  have hd : ContDiffAt ℝ ∞ direction (s,x) := (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have he := (hs _ (unit_direction hx)).comp (f := fun z : ℝ × E => (z.1, direction z)) (s,x)
    (contDiffAt_fst.prodMk hd)
  apply (hn.smul he).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun z => positive_homogeneous_reconstruct (v z.1) (hv z.1) z.2

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smooth_radial_interpolation (t : E ≃ₜ E)
    (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E)
    (hzero : ∀ x, A 0 x = a x) (hone : ∀ x, A 1 x = t x)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖A s x‖ = ‖x‖)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ x : E, x ≠ 0 →
      ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,x) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,x)) :
    ∃ D : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E,
      (∀ x, ‖D x‖ = ‖x‖) ∧
      (∀ x, ‖x‖ ≤ 1/4 → D x = a x) ∧ (∀ x, 1/2 ≤ ‖x‖ → D x = t x) := by
  let w (x : E) := Real.smoothTransition (8 * ‖x‖^2 - 1)
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hrange (x : E) : w x ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have inner (x : E) (hx : ‖x‖ ≤ 1/4) : w x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (show 0 ≤ (1/4:ℝ)-‖x‖ by linarith)]
  have outer (x : E) (hx : 1/2 ≤ ‖x‖) : w x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hx]
  let F (x : E) := A (w x) x
  let G (x : E) := (A (w x)).symm x
  have fnorm (x : E) : ‖F x‖ = ‖x‖ := hr _ (hrange x) x
  have gnorm (x : E) : ‖G x‖ = ‖x‖ := by
    simpa [G] using (hr _ (hrange x) (G x)).symm
  have wi {x y : E} (h : ‖x‖ = ‖y‖) : w x = w y := by simp only [w, h]
  have linv (x : E) : G (F x) = x := by
    change (A (w (F x))).symm (A (w x) x) = x
    rw [wi (fnorm x), Equiv.symm_apply_apply]
  have rinv (x : E) : F (G x) = x := by
    change A (w (G x)) ((A (w x)).symm x) = x
    rw [wi (gnorm x), Equiv.apply_symm_apply]
  have gz (x : E) : (A 0).symm x = a.symm x := by
    apply (A 0).injective
    rw [Equiv.apply_symm_apply, hzero, a.apply_symm_apply]
  have small : ∀ᶠ y : E in 𝓝 0, ‖y‖ < 1/4 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have getSmooth (v : ℝ → E → E) (b : E ≃ₗᵢ[ℝ] E) (h0 : ∀ x, v 0 x = b x)
      (hv : ∀ s ∈ Icc (0:ℝ) 1, ∀ x : E, x ≠ 0 →
        ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,x)) :
      ContDiff ℝ ∞ (fun x => v (w x) x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply b.toContinuousLinearEquiv.contDiff.contDiffAt.congr_of_eventuallyEq
      filter_upwards [small] with y hy
      change v (w y) y = b y
      rw [inner y hy.le, h0]
    · exact (hv _ (hrange x) x hx).comp (f := fun y => (w y, y)) x
        (hw.contDiffAt.prodMk contDiffAt_id)
  have hF : ContDiff ℝ ∞ F := getSmooth (fun s x => A s x) a hzero (fun s st x hx => (hs s st x hx).1)
  have hG : ContDiff ℝ ∞ G := getSmooth (fun s x => (A s).symm x) a.symm gz (fun s st x hx => (hs s st x hx).2)
  let D : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E :=
    { toEquiv := ⟨F, G, linv, rinv⟩
      contMDiff_toFun := hF.contMDiff
      contMDiff_invFun := hG.contMDiff }
  exact ⟨D, fnorm, fun x hx => (congrArg (fun s => A s x) (inner x hx)).trans (hzero x),
    fun x hx => (congrArg (fun s => A s x) (outer x hx)).trans (hone x)⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Choose a linear isometry in the same component of the general linear
group by normalizing the images of a right singular vector basis. The entire
straight segment to the original linear map is nonsingular. -/
theorem regular_segment_from_isometry (B : E ≃L[ℝ] E) :
    ∃ a : E ≃ₗᵢ[ℝ] E, ∀ s ∈ Icc (0:ℝ) 1,
      Function.Bijective (((1-s) • a.toContinuousLinearEquiv.toContinuousLinearMap +
        s • B.toContinuousLinearMap) : E →L[ℝ] E) := by
  classical
  let L := B.toLinearEquiv.toLinearMap
  let T := (LinearMap.adjoint L).comp L
  have hs : T.IsSymmetric := (LinearMap.isPositive_adjoint_comp_self L).isSymmetric
  let b := hs.eigenvectorBasis rfl
  let v := fun i => B (b i)
  have hn (i) : v i ≠ 0 := by
    simpa [v] using b.toBasis.ne_zero i
  have horth : Pairwise fun i j => inner ℝ (v i) (v j) = 0 := by
    intro i j hij
    have he : T (b j) = (hs.eigenvalues rfl j) • b j := hs.apply_eigenvectorBasis rfl j
    calc
      inner ℝ (v i) (v j) = inner ℝ (b i) (T (b j)) :=
        (LinearMap.adjoint_inner_right L (b i) (L (b j))).symm
      _ = 0 := by rw [he, real_inner_smul_right, b.orthonormal.2 hij, mul_zero]
  have card : Module.finrank ℝ E = Fintype.card (Fin (Module.finrank ℝ E)) := by simp
  let c := gramSchmidtOrthonormalBasis (𝕜 := ℝ) card v
  have hc (i) : c i = ‖v i‖⁻¹ • v i := gramSchmidtOrthonormalBasis_apply_of_orthogonal card horth (hn i)
  have hv (i) : v i = ‖v i‖ • c i := by rw [hc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn i)), one_smul]
  let a := b.equiv c (Equiv.refl _)
  refine ⟨a, fun s st => ?_⟩
  let S : E →L[ℝ] E := (1-s) • a.toContinuousLinearEquiv.toContinuousLinearMap + s • B.toContinuousLinearMap
  let w := fun i => 1-s+s*‖v i‖
  have hp (i) : 0 < w i := by
    by_cases h : s = 0
    · simp [w,h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr st.2)
        (mul_pos (lt_of_le_of_ne st.1 (Ne.symm h)) (norm_pos_iff.mpr (hn i)))
  have hd (i) : S (b i) = w i • c i := by
    change (1-s) • a (b i) + s • v i = (1-s+s*‖v i‖) • c i
    rw [show a (b i) = c i from b.equiv_apply_basis c (Equiv.refl _) i, add_smul, mul_smul, ← hv i]
  have surj : Function.Surjective S := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← c.toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨(w i)⁻¹ • b i, by change S ((w i)⁻¹ • b i) = c i; rw [map_smul, hd, smul_smul, inv_mul_cancel₀ (hp i).ne', one_smul]⟩
  exact ⟨S.toLinearMap.injective_iff_surjective.mpr surj, surj⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every normalized invertible linear change of directions extends over a
disk, including changes for which its homogeneous cone is singular at zero. -/
theorem fill_normalized_linear_twist (t : E ≃ₜ E)
    (ht : ∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x)
    (B : E ≃L[ℝ] E) (hB : ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) :
    ∃ (a : E ≃ₗᵢ[ℝ] E) (D : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E),
      (∀ x, ‖D x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ 1/4 → D x = a x) ∧
      (∀ x, 1/2 ≤ ‖x‖ → D x = t x) := by
  classical
  obtain ⟨a, step⟩ := regular_segment_from_isometry B
  let C (s : ℝ) : E →L[ℝ] E :=
    (1 - Real.smoothTransition s) • a.toContinuousLinearEquiv.toContinuousLinearMap +
    Real.smoothTransition s • B.toContinuousLinearMap
  have hC (s : ℝ) : Function.Bijective (C s) :=
    step _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let L (s : ℝ) := ContinuousLinearEquiv.ofBijective (C s)
    (LinearMap.ker_eq_bot.mpr (hC s).1) (LinearMap.range_eq_top.mpr (hC s).2)
  have lin (s : ℝ) (x : E) : L s x = C s x := rfl
  have l0 (x : E) : L 0 x = a x := by rw [lin]; simp [C]
  have l1 (x : E) : L 1 x = B x := by rw [lin]; simp [C]
  have smoothL : ContDiff ℝ ∞ (fun s => (L s).toContinuousLinearMap) := by
    change ContDiff ℝ ∞ C
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  have smoothInv : ContDiff ℝ ∞ (fun s => (L s).symm.toContinuousLinearMap) := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hh := (contDiffAt_map_inverse (n := ∞) (L s)).comp
      (f := fun q => (L q).toContinuousLinearMap) s smoothL.contDiffAt
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using hh
  let R (q : E ≃L[ℝ] E) (x : E) := (‖x‖ / ‖q x‖) • q x
  have rn (q : E ≃L[ℝ] E) (x : E) : ‖R q x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [R,hx]
    · have hq : q x ≠ 0 := by simpa using hx
      simp [R, norm_smul, norm_ne_zero_iff.mpr hq]
  have rh (q : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r) (x : E) : R q (r • x) = r • R q x :=
    normalized_linear_homogeneous q r hr x
  have ri (q : E ≃L[ℝ] E) (x : E) : R q.symm (R q x) = x := by
    by_cases hx : x = 0
    · simp [R,hx]
    have hq : q x ≠ 0 := by simpa using hx
    change R q.symm ((‖x‖ / ‖q x‖) • q x) = x
    rw [rh q.symm _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [R, q.symm_apply_apply, smul_smul]
    convert! (one_smul ℝ x) using 2
    field_simp [norm_ne_zero_iff.mpr hq, norm_ne_zero_iff.mpr hx]
  let A (s : ℝ) : E ≃ E := ⟨R (L s), R (L s).symm, ri (L s), ri (L s).symm⟩
  have sm (q : ℝ → E ≃L[ℝ] E) (hq : ContDiff ℝ ∞ (fun s => (q s).toContinuousLinearMap))
      (s : ℝ) (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℝ × E => R (q z.1) z.2) (s,x) := by
    have hval : ContDiffAt ℝ ∞ (fun z : ℝ × E => q z.1 z.2) (s,x) :=
      (hq.comp contDiff_fst).contDiffAt.clm_apply contDiffAt_snd
    have hn : q s x ≠ 0 := by simpa using hx
    exact ((contDiffAt_snd.norm ℝ hx).div (hval.norm ℝ hn) (norm_ne_zero_iff.mpr hn)).smul hval
  have ha (x) : A 0 x = a x := by
    change (‖x‖ / ‖L 0 x‖) • L 0 x = a x
    by_cases hx : x = 0
    · simp [hx,l0]
    · rw [l0, a.norm_map, div_self (norm_ne_zero_iff.mpr hx), one_smul]
  have ht1 (x) : A 1 x = t x := by
    apply on_sphere_determines_cone (rh (L 1)) ht
    intro u hu
    change (‖u‖ / ‖L 1 u‖) • L 1 u = t u
    rw [hu, one_div, l1, hB u hu]
  exact ⟨a, smooth_radial_interpolation t a A ha ht1 (fun s _ x => rn (L s) x)
    (fun s _ x hx => ⟨sm L smoothL s x hx, sm (fun v => (L v).symm) smoothInv s x hx⟩)⟩

end

section

variable {n : ℕ} {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

/-- Test smoothness after a parametrization by a local diffeomorphism. -/
theorem smooth_from_chart (j : P → X) (f : X → Y) (p : P)
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j p)
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (f ∘ j) p) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (j p) := by
  have hi := hj.localInverse_left_inv hj.localInverse_mem_target
  apply (hf.comp_of_eq hj.localInverse_contMDiffAt hi).congr_of_eventuallyEq
  filter_upwards [hj.localInverse_eventuallyEq_right] with y hy
  exact congrArg f hy.symm

theorem smooth_pair_from_charts (f : X ≃ₜ Y) (j : P → X) (g : P → Y) (p : P)
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j p)
    (hg : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g p)
    (h : ∀ x, f (j x) = g x) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (j p) ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f (j p)) := by
  constructor
  · apply smooth_from_chart j f p hj
    simpa only [show (⇑f ∘ j) = g from funext h] using hg.contMDiffAt
  · rw [h p]
    apply smooth_from_chart g f.symm p hg
    have hinv : (⇑f.symm ∘ g) = j := funext fun z => by
      change f.symm (g z) = j z
      rw [← h, f.symm_apply_apply]
    simpa only [hinv] using hj.contMDiffAt

/-- A correction supported in a compact coordinate ball gives a diffeomorphism
between the two manifolds once their parametrizations agree smoothly on that ball. -/
theorem glue_compact_chart [T2Space X]
    (h : OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ X) (f : X ≃ₜ Y)
    (t : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    (hn : ∀ x, ‖D x‖ = ‖x‖) (hc : ∀ x, 1/2 ≤ ‖x‖ → D x = t x) :
    let j := fun x : EuclideanSpace ℝ (Fin n) => h (x : OnePoint _)
    (∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) →
    (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => f (j (t.symm z))) x) →
    (∀ y, y ∉ j '' closedBall 0 (1/2) →
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) →
    Nonempty (X ≃ₘ⟮𝓡 n,𝓡 n⟯ Y) := by
  intro j hj hlocal hout
  let k := D.toHomeomorph.trans t.symm
  let d := ((h.symm.trans k.onePointCongr).trans h).trans f
  let g := fun x => f (j (t.symm x))
  have hfinite (x : EuclideanSpace ℝ (Fin n)) : d (j x) = g (D x) := by
    change f (h (k.onePointCongr (h.symm (h (x : OnePoint _))))) = _
    rw [h.symm_apply_apply]
    rfl
  let core := j '' closedBall 0 (1/2)
  have closed : IsClosed core :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/2)).image
      (h.continuous.comp OnePoint.continuous_coe)).isClosed
  have agrees (y : X) (hy : y ∉ core) : d y = f y := by
    obtain ⟨q, rfl⟩ := h.surjective y
    induction q using OnePoint.rec with
    | infty =>
      change f (h (k.onePointCongr (h.symm (h _)))) = _
      rw [h.symm_apply_apply]
      rfl
    | coe x =>
      have hx : 1/2 ≤ ‖x‖ := by
        by_contra! hl
        exact hy ⟨x, mem_closedBall_zero_iff.mpr hl.le, rfl⟩
      change d (j x) = f (j x)
      rw [hfinite, hc x hx]
      exact congrArg (fun u => f (j u)) (t.symm_apply_apply x)
  have both (y : X) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ d y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ d.symm (d y) := by
    by_cases hy : y ∈ core
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' : ‖x‖ ≤ 1/2 := mem_closedBall_zero_iff.mp hx
      have hg := hlocal (D x) (by rw [hn]; linarith)
      exact smooth_pair_from_charts d j (g ∘ D) x (hj x) (IsLocalDiffeomorphAt.comp (K := 𝓡 n) (P := Y) (D.isLocalDiffeomorph x) hg) hfinite
    · have nh : coreᶜ ∈ 𝓝 y := closed.isOpen_compl.mem_nhds hy
      obtain ⟨hfor, hinv⟩ := hout y hy
      constructor
      · exact hfor.congr_of_eventuallyEq (eventuallyEq_of_mem nh agrees)
      · rw [← agrees y hy] at hinv
        apply hinv.congr_of_eventuallyEq
        have hm : coreᶜ ∈ 𝓝 (d.symm (d y)) := by simpa using nh
        filter_upwards [d.symm.continuous.continuousAt hm] with z hz
        apply f.injective
        rw [← agrees (d.symm z) hz, d.apply_symm_apply, f.apply_symm_apply]
  exact ⟨{ toEquiv := d.toEquiv
           contMDiff_toFun := fun x => (both x).1
           contMDiff_invFun := fun x => by simpa using (both (d.symm x)).2 }⟩

end

section

theorem smooth_stereographic_compactification (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    ∃ h : OnePoint E ≃ₜ S,
      ∀ x : E, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z : E => h (z : OnePoint E)) x := by
  intro E S
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let pole : S := ⟨EuclideanSpace.single 0 1, by change _ ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1; simp⟩
  let e := stereographic' n pole
  have tgt : e.target = univ := stereographic'_target pole
  have emb := e.symm.isOpenEmbedding (by exact tgt)
  have ran : range e.symm = {pole}ᶜ := by
    calc
      range e.symm = e.symm '' e.target := by rw [tgt, image_univ]
      _ = e.source := e.symm_image_target_eq_source
      _ = {pole}ᶜ := stereographic'_source pole
  let h := OnePoint.equivOfIsEmbeddingOfRangeEq pole e.symm emb.toIsEmbedding ran
  have hatlas : e ∈ atlas E S := ⟨pole, rfl⟩
  have hm : e ∈ maximalAtlas (𝓡 n) ∞ S := IsManifold.subset_maximalAtlas hatlas
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) S E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hm
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hm }
  refine ⟨h, fun x => ?_⟩
  exact d.symm.isLocalDiffeomorphAt _ _ _ (show x ∈ e.target by rw [tgt]; exact mem_univ _)

end

/-- Turn an angular isotopy on unit directions into a smooth disk filling.
The map equals a linear isometry for radii up to 1/4 and the prescribed
transition for radii at least 1/2. -/
theorem fill_transition {n : ℕ} (h3 : H3) (hn : n ∈ ({6, 12, 56, 61} : Set ℕ))
    (t : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hpos : ∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x)
    (hnorm : ∀ x, ‖t x‖ = ‖x‖)
    (hsmooth : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) :
    ∃ (a : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (D : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ EuclideanSpace ℝ (Fin n)),
      (∀ x, ‖D x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ 1/4 → D x = a x) ∧
      (∀ x, 1/2 ≤ ‖x‖ → D x = t x) := by
  by_cases linear : ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u
  · obtain ⟨B, hB⟩ := linear
    exact fill_normalized_linear_twist t hpos B hB
  · obtain ⟨a, A, hA, hu, hend, hj⟩ := h3 n hn t hpos hnorm hsmooth linear
    have hnA (s : ℝ) (st : s ∈ Icc (0:ℝ) 1) (x) : ‖A s x‖ = ‖x‖ := by
      rw [positive_homogeneous_reconstruct (A s) (hA s) x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      by_cases hx : x = 0
      · simp [hx]
      · rw [hu s st _ (unit_direction hx), mul_one]
    have h0 (x) : A 0 x = a x := on_sphere_determines_cone (hA 0)
      (fun r _ x => a.map_smul r x) (fun u h => (hend u h).1) x
    have h1 (x) : A 1 x = t x := on_sphere_determines_cone (hA 1) hpos (fun u h => (hend u h).2) x
    refine ⟨a, smooth_radial_interpolation t a A h0 h1 hnA ?_⟩
    intro s st x hx
    exact ⟨jointly_smooth_of_unit_directions (fun q z => A q z) hA s (fun u h => (hj s st u h).1) hx,
      jointly_smooth_of_unit_directions (fun q z => (A q).symm z)
        (fun q => inverse_positive_homogeneous (A q) (hA q)) s (fun u h => (hj s st u h).2) hx⟩

theorem assemble_small (low : H1) (present : H2) (angular : H3)
    (n : ℕ) (hn : n ∈ SmoothTrueValues) : SmoothConjectureFor.{0} n := by
  by_cases hl : n ∈ ({1, 2, 3, 5} : Set ℕ)
  · exact low n hl
  have hh : n ∈ ({6, 12, 56, 61} : Set ℕ) := by
    simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn hl ⊢
    tauto
  intro M top haus chart manifold e
  obtain ⟨h, hj⟩ := smooth_stereographic_compactification n
  obtain ⟨f, t, hpos, hnrm, hsm, hg, hout⟩ := present n hh M e h hj
  obtain ⟨_, D, hD, _, hext⟩ := fill_transition angular hh t hpos hnrm hsm
  obtain ⟨d⟩ := glue_compact_chart h f t D hD hext hj hg hout
  exact ⟨d.symm⟩

-- The universe-transfer lemmas below follow PR 112711 and the merged R1.
open scoped unitInterval in
/-- Encode the inverse homotopy path of each point by its starting coordinate in K
and the coordinates of each point on the path in every chart centered on the path.
Paths with identical codes agree on a closed and open subset of the unit interval. -/
lemma small_of_small_homotopy_model (E K : Type) [TopologicalSpace E] [TopologicalSpace K]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (h : M ≃ₕ K) : Small.{0} M := by
  classical
  obtain ⟨H⟩ := h.left_inv
  let path (x : M) (t : I) := H (t, x)
  have cont (x : M) : Continuous (path x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  let code (x : M) : K × (I → I → E) :=
    (h x, fun s t => chartAt E (path x s) (path x t))
  refine small_of_injective (f := code) ?_
  intro x y hxy
  have hstart : h x = h y := congrArg Prod.fst hxy
  have coords (s t : I) :
      chartAt E (path x s) (path x t) = chartAt E (path y s) (path y t) :=
    congrFun (congrFun (congrArg Prod.snd hxy) s) t
  let S : Set I := {t | path x t = path y t}
  have hclosed : IsClosed S := isClosed_eq (cont x) (cont y)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    change path x s = path y s at hs
    let e := chartAt E (path x s)
    have hx : e.source ∈ 𝓝 (path x s) := e.open_source.mem_nhds (mem_chart_source _ _)
    have hy : e.source ∈ 𝓝 (path y s) := hs ▸ hx
    filter_upwards [(cont x).continuousAt hx, (cont y).continuousAt hy] with t ht hu
    apply e.injOn ht hu
    simpa only [← hs] using coords s t
  have hzero : (0 : I) ∈ S := by
    change H (0, x) = H (0, y)
    simpa using congrArg h.invFun hstart
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hzero⟩
  have hone : (1 : I) ∈ S := hall.symm ▸ Set.mem_univ _
  change H (1, x) = H (1, y) at hone
  simpa using hone

lemma transport_smooth_atlas {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (h : N ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
      Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T (a : OpenPartialHomeomorph M E) := h.transOpenPartialHomeomorph a
  have hchange (a b : OpenPartialHomeomorph M E) : (T a).symm.trans (T b) = a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change b (h (h.symm (a.symm z))) = b (a.symm z)
      rw [h.apply_symm_apply]
    · intro z
      change a (h (h.symm (b.symm z))) = a (b.symm z)
      rw [h.apply_symm_apply]
    · ext z
      change (z ∈ a.target ∧ h (h.symm (a.symm z)) ∈ b.source) ↔
        (z ∈ a.target ∧ a.symm z ∈ b.source)
      rw [h.apply_symm_apply]
  let charts : ChartedSpace E N :=
    { atlas := T '' atlas E M
      chartAt := fun x => T (chartAt E (h x))
      mem_chart_source := fun x => mem_chart_source E (h x)
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E (h x), rfl⟩ }
  have group : HasGroupoid N (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [hchange]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have smooth : IsManifold (𝓡 n) ∞ N := IsManifold.mk' _ _ _
  refine ⟨charts, smooth, ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h x)) (h (h.symm ((chartAt E (h x)).symm z)))) _
      ((chartAt E (h x)) (h x))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := h x))).2
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h (h.symm x))) (h (h.symm ((chartAt E x).symm z)))) _
      ((chartAt E x) x)
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := x))).2

-- The two universe-transfer arguments above adapt the merged smooth_for_three.R1
-- and smooth_known_cases.R1 reductions. Only the disk arguments use the small model.
theorem main : H1 → H2 → H3 → type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_known_cases := by
  intro low present fill n hn M top haus charts manifold h
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Small.{0} M := small_of_small_homotopy_model E _ M h
  let N := Shrink.{0} M
  let q : N ≃ M := (equivShrink M).symm
  let _ : TopologicalSpace N := TopologicalSpace.induced q inferInstance
  let e : N ≃ₜ M :=
    { toEquiv := q
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : M → M))) }
  let _ : T2Space N := e.isEmbedding.t2Space
  obtain ⟨chartN, smoothN, ⟨d⟩⟩ := transport_smooth_atlas (n := n) e
  obtain ⟨s⟩ := assemble_small low present fill n hn N (d.toHomeomorph.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
