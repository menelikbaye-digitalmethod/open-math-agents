import OMAStatements.S_mo_319139
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace OMA.S_mo_319139
noncomputable section

open Set Affine
open scoped InnerProductSpace

variable {n : ℕ} {S : Set (E n)}

@[simp] private theorem re_assemble (x y : E n) :
    realPart (assemble x y) = x := rfl

@[simp] private theorem im_assemble (x y : E n) :
    imagPart (assemble x y) = y := rfl

@[simp] private theorem assemble_parts (z : V n) :
    assemble (realPart z) (imagPart z) = z := by
  apply PiLp.ext
  intro i
  apply Complex.ext <;> rfl

private def complexify (T : E n →ₗ[ℝ] E n) : V n →ₗ[ℂ] V n where
  toFun z := assemble (T (realPart z)) (T (imagPart z))
  map_add' z w := by
    have hr : realPart (z + w) = realPart z + realPart w := rfl
    have hi : imagPart (z + w) = imagPart z + imagPart w := rfl
    change assemble (T (realPart (z + w))) (T (imagPart (z + w))) = _
    rw [hr, hi, map_add, map_add]
    apply PiLp.ext
    intro i
    apply Complex.ext <;> rfl
  map_smul' a z := by
    have hr : realPart (a • z) = a.re • realPart z - a.im • imagPart z := rfl
    have hi : imagPart (a • z) = a.re • imagPart z + a.im • realPart z := rfl
    change assemble (T (realPart (a • z))) (T (imagPart (a • z))) = _
    rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    apply PiLp.ext
    intro i
    apply Complex.ext
    · rfl
    · rfl

private theorem norm_sq_assemble (x y : E n) :
    ‖assemble x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x i * x i + y i * y i = (x i)^2 + (y i)^2
  ring

private def liftIsometry (g : E n ≃ₗᵢ[ℝ] E n) : V n →ₗᵢ[ℂ] V n where
  toLinearMap := complexify g.toLinearEquiv.toLinearMap
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖assemble (g (realPart z)) (g (imagPart z))‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_sq_assemble, g.norm_map, g.norm_map, ← norm_sq_assemble, assemble_parts]

@[simp] private theorem real_lift (g : E n ≃ₗᵢ[ℝ] E n) (z : V n) :
    realPart (complexAction g z) = g (realPart z) := rfl

@[simp] private theorem imag_lift (g : E n ≃ₗᵢ[ℝ] E n) (z : V n) :
    imagPart (complexAction g z) = g (imagPart z) := rfl

private theorem preserves_symm (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g) :
    Preserves S g.symm := by
  change g.symm '' S = S
  calc
    g.symm '' S = g.symm '' (g '' S) := congrArg _ hg.symm
    _ = S := by simp [Set.image_image]

private def realBlock (p : V n →ₗ[ℂ] V n) (q : V n → E n)
    (hadd : ∀ z w, q (z + w) = q z + q w)
    (hsmul : ∀ (r : ℝ) z, q ((r : ℂ) • z) = r • q z) : E n →ₗ[ℝ] E n where
  toFun x := q (p (assemble x 0))
  map_add' x y := by
    have h : assemble (x + y) 0 = assemble x 0 + assemble y 0 := by
      apply PiLp.ext
      intro i
      apply Complex.ext <;> simp [assemble]
    change q (p (assemble (x + y) 0)) = _
    rw [h, map_add, hadd]
  map_smul' r x := by
    have h : assemble (r • x) 0 = (r : ℂ) • assemble x 0 := by
      apply PiLp.ext
      intro i
      apply Complex.ext <;> simp [assemble, Complex.mul_re, Complex.mul_im]
    change q (p (assemble (r • x) 0)) = _
    rw [h, map_smul, hsmul]
    rfl

private theorem action_criterion (S : Set (E n)) :
    IrreducibleAction S ↔ 0 < n ∧ ScalarCommutant S := by
  constructor
  · rintro ⟨hn, hirr⟩
    refine ⟨hn, ?_⟩
    intro T hT
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let A : Module.End ℂ (V n) := complexify T
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A
    have hinv : ∀ g, Preserves S g → ∀ z ∈ Module.End.eigenspace A a,
        complexAction g z ∈ Module.End.eigenspace A a := by
      intro g hg z hz
      rw [Module.End.mem_eigenspace_iff] at hz ⊢
      have hcomm : A (complexAction g z) = complexAction g (A z) := by
        change assemble (T (g (realPart z))) (T (g (imagPart z))) = _
        simp only [A, complexify, LinearMap.coe_mk, AddHom.coe_mk, complexAction,
          re_assemble, im_assemble]
        congr 1 <;> exact hT g hg _
      rw [hcomm, hz]
      exact map_smul (liftIsometry g) a z
    have htop := (hirr _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
    refine ⟨a.re, fun x => ?_⟩
    have hx : assemble x 0 ∈ Module.End.eigenspace A a := by rw [htop]; trivial
    have hx' := congrArg realPart (Module.End.mem_eigenspace_iff.mp hx)
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : E n => z i) hx'
    change T x i = ((a • assemble x 0) i).re at hi
    simpa [assemble, Complex.mul_re] using hi
  · rintro ⟨hn, hscalar⟩
    refine ⟨hn, fun W hW => ?_⟩
    let p := W.starProjection.toLinearMap
    have hp (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g) (z : V n) :
        p (complexAction g z) = complexAction g (p z) := by
      let L := liftIsometry g
      change W.starProjection (L z) = L (W.starProjection z)
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact hW g hg _ (Submodule.coe_mem _)
      · intro w hw
        have he : L (complexAction g.symm w) = w := by
          change complexAction g (complexAction g.symm w) = w
          simp [complexAction]
        rw [← he, ← L.map_sub, L.inner_map_map]
        exact W.starProjection_inner_eq_zero _ _ (hW g.symm (preserves_symm g hg) _ hw)
    let Tr := realBlock p realPart (fun _ _ => rfl) (by
      intro r z
      apply PiLp.ext
      intro i
      simp [realPart, Complex.mul_re])
    let Ti := realBlock p imagPart (fun _ _ => rfl) (by
      intro r z
      apply PiLp.ext
      intro i
      simp [imagPart, Complex.mul_im])
    have hreal (g : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
        complexAction g (assemble x 0) = assemble (g x) 0 := by
      simp [complexAction]
    obtain ⟨a, ha⟩ := hscalar Tr (by
      intro g hg x
      change realPart (p (assemble (g x) 0)) = g (realPart (p (assemble x 0)))
      rw [← hreal, hp g hg, real_lift])
    obtain ⟨b, hb⟩ := hscalar Ti (by
      intro g hg x
      change imagPart (p (assemble (g x) 0)) = g (imagPart (p (assemble x 0)))
      rw [← hreal, hp g hg, imag_lift])
    let c : ℂ := ⟨a, b⟩
    have hrealScalar (x : E n) : p (assemble x 0) = c • assemble x 0 := by
      have h₁ : realPart (p (assemble x 0)) = a • x := ha x
      have h₂ : imagPart (p (assemble x 0)) = b • x := hb x
      apply PiLp.ext
      intro i
      apply Complex.ext
      · have := congrArg (fun v : E n => v i) h₁
        simpa [realPart, c, assemble, Complex.mul_re] using this
      · have := congrArg (fun v : E n => v i) h₂
        simpa [imagPart, c, assemble, Complex.mul_im] using this
    have hps (z : V n) : p z = c • z := by
      let x := assemble (realPart z) 0
      let y := assemble (imagPart z) 0
      have hz : x + Complex.I • y = z := by
        apply PiLp.ext
        intro i
        apply Complex.ext <;>
          simp [x, y, assemble, imagPart, realPart, Complex.mul_re, Complex.mul_im]
      rw [← hz, map_add, map_smul, hrealScalar, hrealScalar, smul_add,
        smul_comm Complex.I c (y : V n)]
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · obtain ⟨z, hz, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcz : c • z = z := (hps z).symm.trans (W.starProjection_eq_self_iff.mpr hz)
      have hc : c = 1 := by
        by_contra h
        have hz' : (c - 1) • z = 0 := by rw [sub_smul, hcz, one_smul, sub_self]
        exact (smul_eq_zero.mp hz').elim (sub_ne_zero.mpr h) hnz
      right
      apply top_unique
      intro w _
      apply W.starProjection_eq_self_iff.mp
      change p w = w
      rw [hps, hc, one_smul]

private def hyperplane (u : E n) (b : ℝ) : AffineSubspace ℝ (E n) :=
  (AffineSubspace.mk' b (⊥ : Submodule ℝ ℝ)).comap (innerSL ℝ u).toLinearMap.toAffineMap

@[simp] private theorem mem_hyperplane {u : E n} {b : ℝ} {x : E n} :
    x ∈ hyperplane u b ↔ ⟪u, x⟫_ℝ = b := by
  change innerSL ℝ u x ∈ AffineSubspace.mk' b (⊥ : Submodule ℝ ℝ) ↔ _
  simp [AffineSubspace.mem_mk', sub_eq_zero]

private theorem normal_multiple {F : Set (E n)} {u v : E n} {b c : ℝ}
    (hu : u ≠ 0)
    (hF : (affineSpan ℝ F : Set (E n)) = {x | ⟪u, x⟫_ℝ = b})
    (h : ∀ x ∈ F, ⟪v, x⟫_ℝ = c) : ∃ r : ℝ, v = r • u := by
  have hle : affineSpan ℝ F ≤ hyperplane v c :=
    affineSpan_le.2 (fun x hx => mem_hyperplane.mpr (h x hx))
  have heq (x : E n) (hx : ⟪u, x⟫_ℝ = b) : ⟪v, x⟫_ℝ = c := by
    apply mem_hyperplane.mp
    apply hle
    change x ∈ (affineSpan ℝ F : Set (E n))
    rw [hF]
    exact hx
  have huu : ⟪u, u⟫_ℝ ≠ 0 := fun h0 => hu (inner_self_eq_zero.mp h0)
  let r := ⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ
  let w := v - r • u
  have hw : ⟪u, w⟫_ℝ = 0 := by
    dsimp [w, r]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ huu, sub_self]
  let x := (b / ⟪u, u⟫_ℝ) • u
  have hx : ⟪u, x⟫_ℝ = b := by
    dsimp [x]
    rw [real_inner_smul_right, div_mul_cancel₀ _ huu]
  have hxw : ⟪u, x + w⟫_ℝ = b := by rw [inner_add_right, hx, hw, add_zero]
  have hv : ⟪v, w⟫_ℝ = 0 := by
    have := heq (x + w) hxw
    rw [inner_add_right, heq x hx] at this
    linarith
  have hww : ⟪w, w⟫_ℝ = 0 := by
    change ⟪v - r • u, w⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hv, hw, mul_zero, sub_zero]
  exact ⟨r, sub_eq_zero.mp (inner_self_eq_zero.mp hww)⟩

private theorem facet_properties {u : E n} {b : ℝ} (h : SupportingFacet S u b) :
    let F := {x ∈ S | ⟪u, x⟫_ℝ = b}
    IsExposed ℝ S F ∧ F.Nonempty := by
  dsimp
  have hne : ({x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hin : (b / ⟪u, u⟫_ℝ) • u ∈ (affineSpan ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)) := by
      rw [h.2.2]
      change ⟪u, (b / ⟪u, u⟫_ℝ) • u⟫_ℝ = b
      rw [real_inner_smul_right, div_mul_cancel₀ _ (fun hz => h.1 (inner_self_eq_zero.mp hz))]
    rw [he, AffineSubspace.span_empty] at hin
    exact hin
  refine ⟨fun _ => ⟨innerSL ℝ u, ?_⟩, hne⟩
  obtain ⟨z, hz, hzb⟩ := hne
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    exact ⟨hx, fun y hy => by
      change ⟪u, y⟫_ℝ ≤ ⟪u, x⟫_ℝ
      rw [hxb]
      exact h.2.1 y hy⟩
  · rintro ⟨hx, hm⟩
    exact ⟨hx, le_antisymm (h.2.1 x hx) (by
      rw [← hzb]
      exact hm z hz)⟩

private theorem facet_eq_of_subset {F G : Set (E n)}
    (hF : IsFacet S F) (hG : IsFacet S G) (hle : F ⊆ G) : F = G := by
  obtain ⟨u, b, hu, rfl⟩ := hF
  obtain ⟨v, c, hv, rfl⟩ := hG
  obtain ⟨r, hr⟩ := normal_multiple hu.1 hu.2.2
    (fun x hx => (hle hx).2)
  have hr' : r ≠ 0 := by
    rintro rfl
    exact hv.1 (hr.trans (zero_smul _ _))
  obtain ⟨x, hx, hxb⟩ := (facet_properties hu).2
  have hxc := (hle ⟨hx, hxb⟩).2
  rw [hr, real_inner_smul_left, hxb] at hxc
  apply le_antisymm hle
  rintro y ⟨hy, hyc⟩
  refine ⟨hy, mul_left_cancel₀ hr' ?_⟩
  rw [hxc, ← hyc, hr, real_inner_smul_left]

private theorem facet_move (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g)
    {u : E n} {b : ℝ} (hu : SupportingFacet S u b) :
    SupportingFacet S (g u) b ∧
      g '' {x ∈ S | ⟪u, x⟫_ℝ = b} = {x ∈ S | ⟪g u, x⟫_ℝ = b} := by
  have hslice :
      g '' {x ∈ S | ⟪u, x⟫_ℝ = b} = {x ∈ S | ⟪g u, x⟫_ℝ = b} := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    simp only [g.injective.mem_set_image, Set.mem_ofPred_eq, g.inner_map_map]
    have hmem : g x ∈ S ↔ x ∈ S := calc
      g x ∈ S ↔ g x ∈ g '' S := (congrArg (fun B : Set (E n) => g x ∈ B) hg.symm).to_iff
      _ ↔ x ∈ S := g.injective.mem_set_image
    rw [hmem]
  have hplane : g '' {x | ⟪u, x⟫_ℝ = b} = {x | ⟪g u, x⟫_ℝ = b} := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    simp [g.injective.mem_set_image, g.inner_map_map]
  refine ⟨⟨fun h => hu.1 (g.injective (h.trans g.map_zero.symm)), ?_, ?_⟩, hslice⟩
  · intro y hy
    rw [← hg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [g.inner_map_map] using hu.2.1 x hx
  · have h := AffineSubspace.map_span g.toLinearEquiv.toAffineEquiv.toAffineMap
      ({x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n))
    have h' := congrArg (fun A : AffineSubspace ℝ (E n) => (A : Set (E n))) h
    change g '' (affineSpan ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)) =
      (affineSpan ℝ (g '' {x ∈ S | ⟪u, x⟫_ℝ = b}) : Set (E n)) at h'
    rw [hu.2.2, hplane, hslice] at h'
    exact h'.symm

private theorem singleton_facet_flag {F : Set (E n)} (hS : Convex ℝ S)
    (hF : IsFacet S F) {x : E n} (hx : x ∈ F.extremePoints ℝ) :
    ∃ C, IsFlag S C ∧ {x} ∈ C ∧ F ∈ C := by
  obtain ⟨u, b, hu, rfl⟩ := hF
  let F : Set (E n) := {z ∈ S | ⟪u, z⟫_ℝ = b}
  have hFe := (facet_properties hu).1
  let a : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} :=
    ⟨{x}, convex_singleton _, isExtreme_singleton.mpr
      (hFe.isExtreme.extremePoints_subset_extremePoints hx)⟩
  let b' : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} :=
    ⟨F, hFe.convex hS, hFe.isExtreme⟩
  have hab : a ≤ b' := singleton_subset_iff.mpr (extremePoints_subset hx)
  obtain ⟨C, hC, hsub⟩ :=
    (show IsChain (· ≤ ·) ({a, b'} : Set _) from IsChain.pair hab).exists_maxChain
  refine ⟨Subtype.val '' C, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hne
    exact hC.isChain hy hz (fun h => hne (congrArg Subtype.val h))
  · intro D hD hcD hCD
    let D' : Set {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} := Subtype.val ⁻¹' D
    have hD' : IsChain (· ≤ ·) D' :=
      fun y hy z hz hn => hcD hy hz (fun h => hn (Subtype.ext h))
    have hCD' : C ⊆ D' := fun y hy => hCD (mem_image_of_mem _ hy)
    intro G hG
    let y : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} := ⟨G, hD hG⟩
    exact ⟨y, (hC.2 hD' hCD').symm ▸ hG, rfl⟩
  · exact ⟨a, hsub (by simp), rfl⟩
  · exact ⟨b', hsub (by simp), rfl⟩

private theorem flag_implies_incidence (hS : Convex ℝ S)
    (hfix : FixesOrigin S) (htr : FlagTransitive S) : VertexFacetTransitive S := by
  intro F G hF hG x hx y hy
  obtain ⟨C, hC, hxC, hFC⟩ := singleton_facet_flag hS hF hx
  obtain ⟨D, hD, hyD, hGD⟩ := singleton_facet_flag hS hG hy
  obtain ⟨a, ha, hCD⟩ := htr C D hC hD
  have ha0 := hfix a ha
  let g := a.linearIsometryEquiv
  have hag : (a : E n → E n) = g := by
    funext z
    have hz := a.toAffineEquiv.map_vadd 0 z
    simpa [g, ha0] using hz
  rw [hag] at ha hCD
  have hxD : {g x} ∈ D := by
    rw [← hCD, ← Set.image_singleton]
    exact mem_image_of_mem _ hxC
  have hgFD : g '' F ∈ D := hCD ▸ mem_image_of_mem _ hFC
  have hxy : g x = y := by
    by_contra hn
    rcases hD.2.1 hxD hyD (fun h => hn (Set.singleton_injective h)) with h | h
    · exact hn (h (Set.mem_singleton _))
    · exact hn (h (Set.mem_singleton _)).symm
  have hgF : IsFacet S (g '' F) := by
    obtain ⟨u, b, hu, rfl⟩ := hF
    obtain ⟨h, he⟩ := facet_move g ha hu
    exact ⟨_, _, h, he⟩
  refine ⟨g, ha, ?_, hxy⟩
  by_contra hn
  rcases hD.2.1 hgFD hGD hn with h | h
  · exact hn (facet_eq_of_subset hgF hG h)
  · exact hn (facet_eq_of_subset hG hgF h).symm

private theorem normals_span (hS : FullPolytope S) (hb : Bornology.IsBounded S) :
    Submodule.span ℝ {u | ∃ b, SupportingFacet S u b} = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨x, hx⟩ := hS.2.1
  have hxS := interior_subset hx
  have hline (t : ℝ) : x + t • v ∈ S := by
    rw [hS.2.2]
    intro u b hu
    have hz := (Submodule.mem_orthogonal _ _).mp hv u
      (Submodule.subset_span (show u ∈ {u | ∃ b, SupportingFacet S u b} from ⟨b, hu⟩))
    rw [inner_add_right, real_inner_smul_right, hz, mul_zero, add_zero]
    exact hu.2.1 x hxS
  by_contra hne
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let t := (|M| + ‖x‖ + 1) / ‖v‖
  have hvp := norm_pos_iff.mpr hne
  have ht : 0 ≤ t := div_nonneg (by positivity) hvp.le
  have hineq : ‖t • v‖ ≤ M + ‖x‖ := by
    calc
      ‖t • v‖ = ‖(x + t • v) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • v‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ M + ‖x‖ := add_le_add (hM _ (hline t)) le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hineq
  dsimp [t] at hineq
  rw [div_mul_cancel₀ _ hvp.ne'] at hineq
  linarith [le_abs_self M]

private theorem facet_compact_convex (hS : FullPolytope S) {u : E n} {b : ℝ}
    (hu : SupportingFacet S u b) :
    IsCompact {x ∈ S | ⟪u, x⟫_ℝ = b} ∧ Convex ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} := by
  obtain ⟨A, hA⟩ := hS.1
  have hcmp : IsCompact S := hA ▸ A.finite_toSet.isCompact_convexHull ℝ
  have hcv : Convex ℝ S := hA ▸ convex_convexHull ℝ _
  exact ⟨(facet_properties hu).1.isCompact hcmp, (facet_properties hu).1.convex hcv⟩

private theorem incidence_commutant (hS : FullPolytope S) (hb : Bornology.IsBounded S)
    (hn : 0 < n) (htr : VertexFacetTransitive S) : ScalarCommutant S := by
  intro T hT
  have hscalar (u : E n) (b : ℝ) (hu : SupportingFacet S u b) :
      ∃ r : ℝ, T u = r • u := by
    let F : Set (E n) := {x ∈ S | ⟪u, x⟫_ℝ = b}
    have hf : IsFacet S F := ⟨u, b, hu, rfl⟩
    obtain ⟨hcpt, hcv⟩ := facet_compact_convex hS hu
    obtain ⟨x, hx⟩ := hcpt.extremePoints_nonempty (facet_properties hu).2
    let c := ⟪T u, x⟫_ℝ
    have hc (y : E n) (hy : y ∈ F.extremePoints ℝ) : ⟪T u, y⟫_ℝ = c := by
      obtain ⟨g, hg, hgF, hxy⟩ := htr F F hf hf x hx y hy
      have hgu (z : E n) (hz : z ∈ F) : ⟪g u, z⟫_ℝ = b := by
        have hmove := (facet_move g hg hu).2
        rw [hgF] at hmove
        have hz' := hz
        rw [hmove] at hz'
        exact hz'.2
      obtain ⟨r, hr⟩ := normal_multiple hu.1 hu.2.2 hgu
      have hnotzero : b ≠ 0 ∨ r = 1 := by
        by_cases hbn : b = 0
        · right
          have hsneq : ∃ z ∈ S, ⟪u, z⟫_ℝ < b := by
            obtain ⟨z, hz⟩ := hS.2.1
            obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
            let d := (e / (2 * ‖u‖)) • u
            have hd : ‖d‖ = e / 2 := by
              dsimp [d]
              have hp := norm_pos_iff.mpr hu.1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e / (2 * ‖u‖))]
              field_simp
            have hz' : z + d ∈ S := hball (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
              linarith)
            refine ⟨z, interior_subset hz, ?_⟩
            have hle := hu.2.1 _ hz'
            rw [inner_add_right] at hle
            have hp : 0 < ⟪u, d⟫_ℝ := by
              dsimp [d]
              rw [real_inner_smul_right]
              exact mul_pos (div_pos he (mul_pos (by norm_num) (norm_pos_iff.mpr hu.1))) (real_inner_self_pos.mpr hu.1)
            linarith
          obtain ⟨z, hz, hzlt⟩ := hsneq
          have hrnonneg : 0 ≤ r := by
            have hle := (facet_move g hg hu).1.2.1 z hz
            rw [hr, real_inner_smul_left, hbn] at hle
            rw [hbn] at hzlt
            exact nonneg_of_mul_nonpos_left hle hzlt
          have hnorm := congrArg norm hr
          rw [g.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrnonneg] at hnorm
          exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hu.1) (by simpa using hnorm.symm)
        · exact Or.inl hbn
      have hguu : g u = u := by
        rcases hnotzero with hbn | hr1
        · have h := hgu x (extremePoints_subset hx)
          rw [hr, real_inner_smul_left, (extremePoints_subset hx).2] at h
          have hr1 : r = 1 := mul_right_cancel₀ hbn (by simpa using h)
          simp [hr, hr1]
        · simp [hr, hr1]
      rw [← hxy, ← hguu, hT g hg u, g.inner_map_map]
    have hclosed : IsClosed {z : E n | ⟪T u, z⟫_ℝ = c} :=
      isClosed_eq (innerSL ℝ (T u)).continuous continuous_const
    have hfc : F ⊆ {z : E n | ⟪T u, z⟫_ℝ = c} := by
      have hcl : closure (convexHull ℝ (F.extremePoints ℝ)) = F := closure_convexHull_extremePoints hcpt hcv
      rw [← hcl]
      apply closure_minimal _ hclosed
      have hle : affineSpan ℝ (F.extremePoints ℝ) ≤ hyperplane (T u) c :=
        affineSpan_le.2 (fun z hz => mem_hyperplane.mpr (hc z hz))
      intro z hz
      exact mem_hyperplane.mp (hle
        ((convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex) hz))
    obtain ⟨r, hr⟩ := normal_multiple hu.1 hu.2.2 (fun z hz => hfc hz)
    exact ⟨r, hr⟩
  have hspan := normals_span hS hb
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ({u : E n | ∃ b, SupportingFacet S u b}).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh, Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  obtain ⟨v, c, hv⟩ := hne
  obtain ⟨r, hr⟩ := hscalar v c hv
  refine ⟨r, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℝ {u | ∃ b, SupportingFacet S u b} := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b, hu⟩ := hu
    let F : Set (E n) := {x ∈ S | ⟪u, x⟫_ℝ = b}
    let G : Set (E n) := {x ∈ S | ⟪v, x⟫_ℝ = c}
    have hF := (facet_compact_convex hS hu).1.extremePoints_nonempty (facet_properties hu).2
    have hG := (facet_compact_convex hS hv).1.extremePoints_nonempty (facet_properties hv).2
    obtain ⟨z, hz⟩ := hG
    obtain ⟨w, hw⟩ := hF
    obtain ⟨g, hg, hgF, _⟩ :=
      htr G F ⟨v, c, hv, rfl⟩ ⟨u, b, hu, rfl⟩ z hz w hw
    have hconst (y : E n) (hy : y ∈ F) : ⟪g v, y⟫_ℝ = c := by
      have he := (facet_move g hg hv).2
      rw [hgF] at he
      have hy' := hy
      rw [he] at hy'
      exact hy'.2
    obtain ⟨a, ha⟩ := normal_multiple hu.1 hu.2.2 hconst
    have han : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hv.1 (g.injective (ha.trans g.map_zero.symm))
    have hh : a • T u = a • (r • u) := by
      calc
        a • T u = T (g v) := by rw [ha, map_smul]
        _ = g (T v) := hT g hg v
        _ = a • (r • u) := by rw [hr, map_smul, ha, smul_comm]
    exact (smul_right_injective _ han) hh
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, smul_add]
  | smul a u _ hu => rw [map_smul, hu, smul_comm a r]


private noncomputable def k : ℝ := Real.sqrt 3

private theorem k_pos : 0 < k := Real.sqrt_pos.2 (by norm_num)

private theorem k_sq : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def xyz (x y z : ℝ) : E 3 := WithLp.toLp 2 ![x, y, z]

private def corner (i : Fin 3) (b : Bool) : E 3 :=
  xyz (![2, -1, -1] i) (![0, k, -k] i) (if b then k else -k)

private def corners : Set (E 3) := range (fun a : Fin 3 × Bool => corner a.1 a.2)

private def baseWeight (i : Fin 3) (x : E 3) : ℝ :=
  ![(x 0 + 1) / 3, (2 - x 0 + k * x 1) / 6, (2 - x 0 - k * x 1) / 6] i

private def topWeight (x : E 3) : ℝ := (x 2 + k) / (2 * k)

private def prism : Set (E 3) :=
  {x | (∀ i, 0 ≤ baseWeight i x) ∧ 0 ≤ topWeight x ∧ topWeight x ≤ 1}

@[simp] private theorem coord_sum {ι : Type*} (t : Finset ι) (f : ι → E n) (i : Fin n) :
    (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i :=
  map_sum (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) i) f t

@[simp] private theorem xyz_zero (a b c : ℝ) : xyz a b c 0 = a := rfl
@[simp] private theorem xyz_one (a b c : ℝ) : xyz a b c 1 = b := rfl
@[simp] private theorem xyz_two (a b c : ℝ) : xyz a b c 2 = c := rfl

private theorem sum_baseWeight (x : E 3) : ∑ i, baseWeight i x = 1 := by
  simp [Fin.sum_univ_three, baseWeight]
  ring

private theorem baseWeight_corner (i j : Fin 3) (b : Bool) :
    baseWeight i (corner j b) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [baseWeight, corner, xyz] <;> nlinarith [k_sq]

private theorem topWeight_corner (i : Fin 3) (b : Bool) :
    topWeight (corner i b) = if b then 1 else 0 := by
  cases b
  · simp [topWeight, corner, xyz]
  · simp [topWeight, corner, xyz]
    field_simp [k_pos.ne']
    norm_num

private theorem prism_eq_hull : prism = convexHull ℝ corners := by
  apply le_antisymm
  · intro x hx
    let w (i : Fin 3 × Bool) := baseWeight i.1 x * (if i.2 then topWeight x else 1 - topWeight x)
    have h₀ (i : Fin 3 × Bool) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      exact mul_nonneg (hx.1 _) (by cases i.2 <;> simp [hx.2.1, hx.2.2])
    have h₁ : ∑ i, w i = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [w, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
      simp only [← mul_add, add_sub_cancel, mul_one, sum_baseWeight]
    have hmem := (convex_convexHull ℝ corners).sum_mem (t := Finset.univ) h₀ h₁
      (fun (i : Fin 3 × Bool) _ => subset_convexHull ℝ corners ⟨i, rfl⟩)
    have he : ∑ i : Fin 3 × Bool, w i • corner i.1 i.2 = x := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [Fintype.sum_prod_type,
        Fin.sum_univ_three, w, baseWeight, topWeight, xyz, corner]
      · field_simp [k_pos.ne']
        ring
      · field_simp [k_pos.ne']
        linear_combination 4 * x 1 * k_sq
      · field_simp [k_pos.ne']
        ring
    rwa [he] at hmem
  · apply convexHull_min
    · rintro _ ⟨⟨i, b⟩, rfl⟩
      change (∀ j, 0 ≤ baseWeight j (corner i b)) ∧
        0 ≤ topWeight (corner i b) ∧ topWeight (corner i b) ≤ 1
      simp only [baseWeight_corner, topWeight_corner]
      exact ⟨fun j => by split <;> norm_num, by cases b <;> simp⟩
    · intro x hx y hy a b ha hb hab
      have hw (i : Fin 3) : baseWeight i (a • x + b • y) =
          a * baseWeight i x + b * baseWeight i y := by
        fin_cases i <;> simp [baseWeight] <;> linear_combination -(1 / 3 : ℝ) * hab
      have ht : topWeight (a • x + b • y) =
          a * topWeight x + b * topWeight y := by
        simp [topWeight]
        field_simp [k_pos.ne']
        nlinarith [congrArg (fun q : ℝ => k * q) hab]
      change (∀ i, 0 ≤ baseWeight i (a • x + b • y)) ∧
        0 ≤ topWeight (a • x + b • y) ∧ topWeight (a • x + b • y) ≤ 1
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [hw]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · rw [ht]
        exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
      · rw [ht, ← hab]
        exact add_le_add (mul_le_of_le_one_right ha hx.2.2) (mul_le_of_le_one_right hb hy.2.2)


private theorem corner_norm (i : Fin 3) (b : Bool) : ‖corner i b‖ = Real.sqrt 7 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num)]
  fin_cases i <;> cases b <;> norm_num [corner, Fin.sum_univ_three, k_sq]

private theorem hull_extreme_eq_of_sphere {A : Set (E n)} {r : ℝ} (hr : 0 < r)
    (hA : A ⊆ Metric.sphere 0 r) : (convexHull ℝ A).extremePoints ℝ = A := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  have hs : convexHull ℝ A ⊆ Metric.closedBall 0 r :=
    convexHull_min (hA.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  intro a ha
  refine inter_extremePoints_subset_extremePoints_of_subset hs ⟨subset_convexHull ℝ A ha, ?_⟩
  exact StrictConvexSpace.sphere_subset_extremePoints_closedBall 0 hr.ne' (hA ha)

private theorem prism_vertices : prism.extremePoints ℝ = corners := by
  rw [prism_eq_hull]
  refine hull_extreme_eq_of_sphere (r := Real.sqrt 7) (Real.sqrt_pos.2 (by norm_num)) ?_
  rintro _ ⟨⟨i, b⟩, rfl⟩
  simpa [Metric.mem_sphere, dist_zero_right] using corner_norm i b

private theorem image_vertices (a : E n ≃ᵃⁱ[ℝ] E n) (A : Set (E n)) :
    a '' A.extremePoints ℝ = (a '' A).extremePoints ℝ := by
  ext x
  obtain ⟨x, rfl⟩ := a.surjective x
  have hseg (x y : E n) : a '' openSegment ℝ x y = openSegment ℝ (a x) (a y) :=
    image_openSegment _ a.toAffineEquiv.toAffineMap x y
  rw [a.injective.mem_set_image, mem_extremePoints, mem_extremePoints]
  have hmem (t : E n) : a t ∈ a '' A ↔ t ∈ A := a.injective.mem_set_image
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨(hmem _).mpr hx, ?_⟩
    intro y hy w hw h
    obtain ⟨y, rfl⟩ := a.surjective y
    obtain ⟨w, rfl⟩ := a.surjective w
    rw [← hseg, a.injective.mem_set_image] at h
    obtain ⟨hy', hw'⟩ := hx' y ((hmem _).mp hy) w ((hmem _).mp hw) h
    exact ⟨congrArg a hy', congrArg a hw'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨(hmem _).mp hx, ?_⟩
    intro y hy w hw h
    have hh := hx' (a y) ((hmem _).mpr hy) (a w) ((hmem _).mpr hw)
      (hseg y w ▸ mem_image_of_mem a h)
    exact ⟨a.injective hh.1, a.injective hh.2⟩

private theorem corner_injective : Function.Injective
    (fun a : Fin 3 × Bool => corner a.1 a.2) := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  have hij : i = j := by
    have he := congrArg (baseWeight i) h
    simp only [baseWeight_corner] at he
    by_contra hn
    simp [hn] at he
  have hbd : b = d := by
    have he := congrArg topWeight h
    cases b <;> cases d <;> simp [topWeight_corner] at he ⊢
  exact Prod.ext hij hbd

private theorem corner_sum : ∑ a : Fin 3 × Bool, corner a.1 a.2 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three,
      corner, xyz]; ring

private def cornerIndex : (Fin 3 × Bool) ≃ corners := Equiv.ofInjective _ corner_injective

private def cornerAction (a : E 3 ≃ᵃⁱ[ℝ] E 3) (ha : a '' prism = prism) :
    corners ≃ corners := a.toEquiv.subtypeEquiv (by
  intro x
  have hi : a '' corners = corners := by rw [← prism_vertices, image_vertices, ha]
  change x ∈ corners ↔ a x ∈ corners
  conv_rhs => rw [← hi]
  exact a.injective.mem_set_image.symm)

private def cornerPermutation (a : E 3 ≃ᵃⁱ[ℝ] E 3)
    (ha : a '' prism = prism) : (Fin 3 × Bool) ≃ (Fin 3 × Bool) :=
  cornerIndex.trans ((cornerAction a ha).trans cornerIndex.symm)

private theorem cornerPermutation_apply (a : E 3 ≃ᵃⁱ[ℝ] E 3)
    (ha : a '' prism = prism) (i : Fin 3 × Bool) :
    corner (cornerPermutation a ha i).1 (cornerPermutation a ha i).2 = a (corner i.1 i.2) :=
  congrArg Subtype.val (cornerIndex.apply_symm_apply (cornerAction a ha (cornerIndex i)))

private theorem prism_origin : FixesOrigin prism := by
  intro a ha
  have hsum : ∑ i : Fin 3 × Bool, a (corner i.1 i.2) = 0 := by
    simp_rw [← cornerPermutation_apply a ha]
    exact (Equiv.sum_comp (cornerPermutation a ha) (fun i => corner i.1 i.2)).trans corner_sum
  have htranslate (x : E 3) : a x = a.linearIsometryEquiv x + a 0 := by
    simpa using a.toAffineEquiv.map_vadd (0 : E 3) x
  conv_lhs at hsum => enter [2, i]; rw [htranslate]
  simp only [Finset.sum_add_distrib, ← map_sum, corner_sum,
    map_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at hsum
  have he : (6 : ℝ) • a 0 = 0 := by exact_mod_cast hsum
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

private noncomputable def moment : E 3 →ₗ[ℝ] E 3 :=
  ∑ i : Fin 3 × Bool, (innerSL ℝ (corner i.1 i.2)).toLinearMap.smulRight (corner i.1 i.2)

private theorem moment_commutes (g : E 3 ≃ₗᵢ[ℝ] E 3) (hg : Preserves prism g) (x : E 3) :
    moment (g x) = g (moment x) := by
  let a := g.toAffineIsometryEquiv
  have ha : a '' prism = prism := hg
  simp only [moment, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (cornerPermutation a ha)
    (fun i : Fin 3 × Bool => ⟪corner i.1 i.2, g x⟫_ℝ • corner i.1 i.2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [cornerPermutation_apply a ha]
  change ⟪g (corner i.1 i.2), g x⟫_ℝ • g (corner i.1 i.2) = _
  rw [g.inner_map_map]

private theorem prism_reducible : ¬ IrreducibleAction prism := by
  intro hi
  obtain ⟨r, hr⟩ := (action_criterion _).mp hi |>.2 moment moment_commutes
  have hx := congrArg (fun x : E 3 => x 0) (hr (xyz 1 0 0))
  have hz := congrArg (fun x : E 3 => x 2) (hr (xyz 0 0 1))
  simp [moment, LinearMap.smulRight_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    corner, xyz] at hx hz
  nlinarith [k_sq]


private def sideNormal (i : Fin 5) : E 3 :=
  ![xyz (-1) 0 0, xyz 1 (-k) 0, xyz 1 k 0, xyz 0 0 (-1), xyz 0 0 1] i

private def sideBound (i : Fin 5) : ℝ := ![1, 2, 2, k, k] i

private def side (i : Fin 5) : Set (E 3) :=
  {x ∈ prism | ⟪sideNormal i, x⟫_ℝ = sideBound i}

private theorem inner_xyz (a b c : ℝ) (x : E 3) :
    ⟪xyz a b c, x⟫_ℝ = a * x 0 + b * x 1 + c * x 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, xyz, mul_comm]

private theorem prism_inequalities :
    prism = {x | ∀ i, ⟪sideNormal i, x⟫_ℝ ≤ sideBound i} := by
  ext x
  simp only [prism, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    baseWeight, sideNormal, sideBound, inner_xyz, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hk := k_pos
  constructor
  · rintro ⟨⟨h0, h1, h2, _⟩, h3, h4⟩
    dsimp [topWeight] at h3 h4
    rw [le_div_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, trivial⟩
  · rintro ⟨h0, h1, h2, h3, h4, _⟩
    refine ⟨⟨by linarith, by linarith, by linarith, trivial⟩, ?_, ?_⟩
    · dsimp [topWeight]
      rw [le_div_iff₀ (by positivity)]
      linarith
    · dsimp [topWeight]
      rw [div_le_iff₀ (by positivity)]
      linarith

private def sideWitness (i : Fin 5) : E 3 :=
  ![xyz (-1) 0 0, xyz (1 / 2) (-k / 2) 0, xyz (1 / 2) (k / 2) 0,
    xyz 0 0 (-k), xyz 0 0 k] i

private theorem sideWitness_eq (i : Fin 5) :
    ⟪sideNormal i, sideWitness i⟫_ℝ = sideBound i := by
  fin_cases i
  · change ⟪xyz (-1) 0 0, xyz (-1) 0 0⟫_ℝ = 1
    rw [inner_xyz]
    norm_num
  all_goals simp [sideNormal, sideWitness, sideBound, inner_xyz] <;> nlinarith [k_sq]

private theorem sideWitness_lt (i j : Fin 5) (h : j ≠ i) :
    ⟪sideNormal j, sideWitness i⟫_ℝ < sideBound j := by
  fin_cases i <;> fin_cases j <;> simp_all [sideNormal, sideWitness, sideBound, inner_xyz] <;>
    nlinarith [k_sq, k_pos]

private theorem sideNormal_ne (i : Fin 5) : sideNormal i ≠ 0 := by
  intro h
  have he := sideWitness_eq i
  rw [h, inner_zero_left] at he
  fin_cases i <;> simp [sideBound, Ne.symm k_pos.ne'] at he

private theorem all_strict_open (J : Finset (Fin 5)) :
    IsOpen {x | ∀ i ∈ J, ⟪sideNormal i, x⟫_ℝ < sideBound i} := by
  classical
  rw [show {x | ∀ i ∈ J, ⟪sideNormal i, x⟫_ℝ < sideBound i} =
      ⋂ i ∈ J, {x | ⟪sideNormal i, x⟫_ℝ < sideBound i} by ext x; simp]
  apply isOpen_biInter_finset
  intro i _
  exact isOpen_lt (innerSL ℝ (sideNormal i)).continuous continuous_const

private theorem strict_inside (x : E 3)
    (hx : ∀ i, ⟪sideNormal i, x⟫_ℝ < sideBound i) : x ∈ interior prism := by
  have hopen : IsOpen {x | ∀ i, ⟪sideNormal i, x⟫_ℝ < sideBound i} := by
    simpa using all_strict_open Finset.univ
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hopen.mem_nhds hx)
  rw [prism_inequalities]
  exact fun _ hy i => (hy i).le

private theorem origin_interior : (0 : E 3) ∈ interior prism := by
  apply strict_inside
  intro i
  fin_cases i <;> simp [sideBound, k_pos]

private theorem side_supports (i : Fin 5) :
    SupportingFacet prism (sideNormal i) (sideBound i) := by
  classical
  have hineq : ∀ x ∈ prism, ⟪sideNormal i, x⟫_ℝ ≤ sideBound i := by
    rw [prism_inequalities]
    exact fun _ hx => hx i
  refine ⟨sideNormal_ne i, hineq, ?_⟩
  change (affineSpan ℝ (side i) : Set (E 3)) = _
  apply le_antisymm
  · intro x hx
    exact mem_hyperplane.mp (affineSpan_le.2
      (fun y hy => mem_hyperplane.mpr hy.2) hx)
  · intro x hx
    let z := sideWitness i
    have hz : z ∈ side i := by
      refine ⟨?_, sideWitness_eq i⟩
      rw [prism_inequalities]
      intro j
      by_cases h : j = i
      · subst j
        exact (sideWitness_eq i).le
      · exact (sideWitness_lt i j h).le
    let U : Set (E 3) := {w | ∀ j ∈ Finset.univ.erase i,
      ⟪sideNormal j, w⟫_ℝ < sideBound j}
    let l (t : ℝ) := t • (x - z) + z
    have hl : Continuous l := (continuous_id.smul continuous_const).add continuous_const
    have hU : IsOpen (l ⁻¹' U) := (all_strict_open _).preimage hl
    have h0 : (0 : ℝ) ∈ l ⁻¹' U := by
      intro j hj
      simpa [l, z] using sideWitness_lt i j (Finset.mem_erase.mp hj).1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    have hδ' : 0 < δ / 2 := by positivity
    have hlU : l (δ / 2) ∈ U := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ']
      linarith)
    have hleq : ⟪sideNormal i, l (δ / 2)⟫_ℝ = sideBound i := by
      change ⟪sideNormal i, x⟫_ℝ = sideBound i at hx
      simp [l, z, inner_add_right, real_inner_smul_right, inner_sub_right, hx, sideWitness_eq]
    have hls : l (δ / 2) ∈ side i := by
      refine ⟨?_, hleq⟩
      rw [prism_inequalities]
      intro j
      by_cases h : j = i
      · subst j
        exact hleq.le
      · exact (hlU j (by simp [h])).le
    have ha := (affineSpan ℝ (side i)).smul_vsub_vadd_mem (δ / 2)⁻¹
      (subset_affineSpan ℝ _ hls) (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hz)
    change (δ / 2)⁻¹ • (l (δ / 2) - z) + z ∈ affineSpan ℝ (side i) at ha
    rw [show l (δ / 2) - z = (δ / 2) • (x - z) from add_sub_cancel_right _ _,
      smul_smul, inv_mul_cancel₀ hδ'.ne', one_smul, sub_add_cancel] at ha
    exact ha

private theorem prism_full : FullPolytope prism := by
  classical
  refine ⟨⟨(finite_range (fun a : Fin 3 × Bool => corner a.1 a.2)).toFinset, ?_⟩, ⟨0, origin_interior⟩, ?_⟩
  · simpa [corners] using prism_eq_hull
  · apply le_antisymm
    · exact fun x hx _ _ hu => hu.2.1 x hx
    · intro x hx
      rw [prism_inequalities]
      exact fun i => hx _ _ (side_supports i)

private theorem prism_span : Submodule.span ℝ prism = ⊤ := by
  have ha : affineSpan ℝ prism = ⊤ := top_unique <|
    (isOpen_interior.affineSpan_eq_top ⟨0, origin_interior⟩) ▸
      affineSpan_mono ℝ (interior_subset (s := prism))
  have h := affineSpan_le_toAffineSubspace_span (k := ℝ) (s := prism)
  rw [ha] at h
  apply top_unique
  intro x _
  exact h (AffineSubspace.mem_top ℝ _ x)


private theorem strict_of_interior {u : E n} {b : ℝ}
    (hu : u ≠ 0) (hS : ∀ x ∈ S, ⟪u, x⟫_ℝ ≤ b)
    {z : E n} (hz : z ∈ interior S) : ⟪u, z⟫_ℝ < b := by
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let d := (e / (2 * ‖u‖)) • u
  have hp := norm_pos_iff.mpr hu
  have hd : ‖d‖ = e / 2 := by
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e / (2 * ‖u‖))]
    field_simp
  have hz' : z + d ∈ S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
    linarith)
  have hle := hS _ hz'
  rw [inner_add_right] at hle
  have hp' : 0 < ⟪u, d⟫_ℝ := by
    dsimp [d]
    rw [real_inner_smul_right]
    exact mul_pos (by positivity) (real_inner_self_pos.mpr hu)
  linarith

private theorem facets_prism {F : Set (E 3)} (hF : IsFacet prism F) :
    ∃ i, F = side i := by
  classical
  by_contra hn
  push Not at hn
  have hw (i : Fin 5) : ∃ z ∈ F, ⟪sideNormal i, z⟫_ℝ < sideBound i := by
    by_contra hi
    push Not at hi
    apply hn i
    refine facet_eq_of_subset hF ⟨_, _, side_supports i, rfl⟩ ?_
    intro x hx
    have hxp : x ∈ prism := by
      obtain ⟨u, b, hu, h⟩ := hF
      rw [h] at hx
      exact hx.1
    exact ⟨hxp, le_antisymm ((side_supports i).2.1 x hxp) (hi x hx)⟩
  choose z hz hlt using hw
  obtain ⟨u, b, hu, rfl⟩ := hF
  have hconv := (facet_compact_convex prism_full hu).2
  let x := (1 / 5 : ℝ) • ∑ i, z i
  have hx : x ∈ {x ∈ prism | ⟪u, x⟫_ℝ = b} := by
    have hc := hconv.centerMass_mem (t := Finset.univ) (w := fun _ : Fin 5 => (1 : ℝ))
      (fun _ _ => zero_le_one) (by simp) (fun i _ => hz i)
    simpa [Finset.centerMass, x, one_div] using hc
  have hxi (i : Fin 5) : ⟪sideNormal i, x⟫_ℝ < sideBound i := by
    have hsum : (∑ j, ⟪sideNormal i, z j⟫_ℝ) < ∑ _j : Fin 5, sideBound i :=
      Finset.sum_lt_sum (fun j _ => (side_supports i).2.1 (z j) (hz j).1)
        ⟨i, Finset.mem_univ i, hlt i⟩
    simp [x, real_inner_smul_right, inner_sum] at *
    linarith
  exact (strict_of_interior hu.1 hu.2.1 (strict_inside _ hxi)).ne hx.2

private theorem face_hull (A : Finset (E n)) (F : Set (E n)) (hc : Convex ℝ F)
    (hf : IsExtreme ℝ (convexHull ℝ (A : Set (E n))) F) :
    F = convexHull ℝ ((A : Set (E n)) ∩ F) := by
  classical
  apply le_antisymm _ (convexHull_min inter_subset_right hc)
  induction A using Finset.induction_on generalizing F with
  | empty =>
    simpa using hf.subset
  | @insert a A _ ih =>
    rw [Finset.coe_insert] at hf ⊢
    by_cases hA : (A : Set (E n)).Nonempty
    · intro x hx
      have hx' := hf.subset hx
      rw [convexHull_insert hA, convexJoin_singleton_left] at hx'
      obtain ⟨y, hy, hxy⟩ := by simpa only [mem_iUnion, exists_prop] using hx'
      have hyF (h : y ∈ F) : y ∈ convexHull ℝ (insert a (A : Set (E n)) ∩ F) := by
        have hsub : convexHull ℝ (A : Set (E n)) ⊆ convexHull ℝ (insert a (A : Set (E n))) :=
          convexHull_mono (subset_insert _ _)
        have he : IsExtreme ℝ (convexHull ℝ (A : Set (E n)))
            (convexHull ℝ (A : Set (E n)) ∩ F) :=
          ⟨inter_subset_left, fun x hx y hy z hz hseg => ⟨hx,
            hf.left_mem_of_mem_openSegment (hsub hx) (hsub hy) hz.2 hseg⟩⟩
        have hconv : Convex ℝ (convexHull ℝ (A : Set (E n)) ∩ F) :=
          (convex_convexHull ℝ _).inter hc
        have hym := ih _ hconv he ⟨hy, h⟩
        have hsub' : (A : Set (E n)) ∩ (convexHull ℝ (A : Set (E n)) ∩ F) ⊆
            insert a (A : Set (E n)) ∩ F := fun z hz => ⟨mem_insert_of_mem a hz.1, hz.2.2⟩
        exact convexHull_mono hsub' hym
      rcases (show x ∈ openSegment ℝ a y ∨ x = a ∨ x = y from by
        by_cases hxa : x = a
        · exact Or.inr (Or.inl hxa)
        by_cases hxy' : x = y
        · exact Or.inr (Or.inr hxy')
        · exact Or.inl (mem_openSegment_of_ne_left_right (Ne.symm hxa) (Ne.symm hxy') hxy)) with hseg | rfl | rfl
      · have haS := subset_convexHull ℝ (insert a (A : Set (E n))) (mem_insert a _)
        have hyS := convexHull_mono (subset_insert a _) hy
        have haF := hf.left_mem_of_mem_openSegment haS hyS hx hseg
        have hyF' := hf.right_mem_of_mem_openSegment haS hyS hx hseg
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ (insert a (A : Set (E n)) ∩ F) ⟨mem_insert _ _, haF⟩) (hyF hyF') (openSegment_subset_segment _ _ _ hseg)
      · exact subset_convexHull ℝ _ ⟨mem_insert _ _, hx⟩
      · exact hyF hx
    · have hA' := Set.not_nonempty_iff_eq_empty.mp hA
      intro x hx
      have hx' := hf.subset hx
      rw [hA', insert_empty_eq, convexHull_singleton] at hx'
      exact subset_convexHull ℝ _ ⟨by simpa [hA'] using hx', hx⟩

private theorem side_eq_hull (i : Fin 5) :
    side i = convexHull ℝ (corners ∩ side i) := by
  classical
  let A := (finite_range (fun a : Fin 3 × Bool => corner a.1 a.2)).toFinset
  have hA : (A : Set (E 3)) = corners := by simp [A, corners]
  obtain ⟨he, _⟩ := facet_properties (side_supports i)
  obtain ⟨_, hc⟩ := facet_compact_convex prism_full (side_supports i)
  have hf : IsExtreme ℝ (convexHull ℝ (A : Set (E 3))) (side i) := by
    rw [hA, ← prism_eq_hull]
    exact he.isExtreme
  simpa only [hA] using face_hull A (side i) hc hf


private def rotationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1/2, -k/2, 0; k/2, -1/2, 0; 0, 0, 1]

private def rotationLinear : E 3 →ₗ[ℝ] E 3 := Matrix.toLpLin 2 2 rotationMatrix

private theorem rotation_apply (x : E 3) :
    rotationLinear x = xyz (-x 0 / 2 - k * x 1 / 2)
      (k * x 0 / 2 - x 1 / 2) (x 2) := by
  rw [rotationLinear, Matrix.toLpLin_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, xyz, Matrix.cons_val_two] <;> ring

private def rotation : E 3 ≃ₗᵢ[ℝ] E 3 :=
  ({ toLinearMap := rotationLinear
     norm_map' := fun x => by
       apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
       rw [rotation_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
       simp [Fin.sum_univ_three]
       linear_combination (x 0 ^ 2 + x 1 ^ 2) / 4 * k_sq } :
      E 3 →ₗᵢ[ℝ] E 3).toLinearIsometryEquiv rfl

private theorem rotation_corner (i : Fin 3) (b : Bool) :
    rotation (corner i b) = corner (i + 1) b := by
  change rotationLinear (corner i b) = _
  rw [rotation_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [corner, Fin.add_def, xyz] <;> nlinarith [k_sq]

private def flip (j : Fin 3) : E 3 ≃ₗᵢ[ℝ] E 3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flip_apply (j : Fin 3) (x : E 3) (i : Fin 3) :
    flip j x i = if i = j then -x i else x i := by
  simp only [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> simp_all

private theorem flip_z_corner (i : Fin 3) (b : Bool) :
    flip 2 (corner i b) = corner i (!b) := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [flip_apply, corner, xyz, Fin.ext_iff]

private theorem hull_image (g : E n ≃ᵃⁱ[ℝ] E n) {A B : Set (E n)}
    (h : g '' A = B) : g '' convexHull ℝ A = convexHull ℝ B := by
  have he := g.toAffineEquiv.toAffineMap.image_convexHull A
  change g '' convexHull ℝ A = convexHull ℝ (g '' A) at he
  rw [he, h]

private theorem range_image_of_equiv {α : Type*} {p q : α → E n}
    (f : E n → E n) (e : α ≃ α) (h : ∀ a, f (p a) = q (e a)) :
    f '' range p = range q := by
  rw [← range_comp]
  have he : f ∘ p = q ∘ e := funext h
  rw [he, e.surjective.range_comp]

private theorem rotation_prism : Preserves prism rotation := by
  rw [Preserves, prism_eq_hull]
  apply hull_image rotation.toAffineIsometryEquiv
  apply range_image_of_equiv _ ((Equiv.addRight (1 : Fin 3)).prodCongr (Equiv.refl Bool))
  exact fun ⟨i, b⟩ => rotation_corner i b

private theorem flip_z_prism : Preserves prism (flip 2) := by
  rw [Preserves, prism_eq_hull]
  apply hull_image (flip 2).toAffineIsometryEquiv
  apply range_image_of_equiv _ ((Equiv.refl (Fin 3)).prodCongr (Equiv.swap false true))
  rintro ⟨i, b⟩
  cases b <;> simp [flip_z_corner]

private theorem rotation_power (i j : Fin 3) :
    ∃ g : E 3 ≃ₗᵢ[ℝ] E 3, g '' prism = prism ∧
      ∀ b, g (corner i b) = corner j b := by
  fin_cases i <;> fin_cases j
  all_goals first
    | solve
      | refine ⟨1, by simp, fun _ => ?_⟩
        rfl
    | solve
      | refine ⟨rotation, rotation_prism, fun b => ?_⟩
        exact rotation_corner _ b
    | refine ⟨rotation.trans rotation, ?_, fun b => ?_⟩
      · change (rotation ∘ rotation) '' prism = prism
        rw [image_comp rotation rotation prism]
        have h : rotation '' prism = prism := rotation_prism
        rw [h, h]
      · simp only [LinearIsometryEquiv.trans_apply, rotation_corner]
        rfl

private theorem prism_vertex_transitive :
    ∀ x ∈ prism.extremePoints ℝ, ∀ y ∈ prism.extremePoints ℝ,
      ∃ g : E 3 ≃ᵃⁱ[ℝ] E 3, g '' prism = prism ∧ g x = y := by
  rw [prism_vertices]
  rintro _ ⟨⟨i, b⟩, rfl⟩ _ ⟨⟨j, d⟩, rfl⟩
  obtain ⟨g, hg, hgb⟩ := rotation_power i j
  by_cases h : b = d
  · subst d
    exact ⟨g.toAffineIsometryEquiv, hg, hgb b⟩
  · refine ⟨(g.trans (flip 2)).toAffineIsometryEquiv, ?_, ?_⟩
    · change (flip 2 ∘ g) '' prism = prism
      rw [image_comp (flip 2) g prism, hg]
      exact flip_z_prism
    · change flip 2 (g (corner i b)) = corner j d
      rw [hgb, flip_z_corner]
      have he : (!b) = d := by cases b <;> cases d <;> simp_all
      exact congrArg (corner j) he

private theorem prism_nontrivial : NontrivialSymmetry prism := by
  refine ⟨flip 2, flip_z_prism, fun h => ?_⟩
  have he := congrArg (fun g : E 3 ≃ₗᵢ[ℝ] E 3 => g (corner 0 true)) h
  change flip 2 (corner 0 true) = corner 0 true at he
  rw [flip_z_corner] at he
  exact Bool.false_ne_true (congrArg Prod.snd (corner_injective he : ((0 : Fin 3), false) = (0, true)))

private theorem corner_mem_prism (i : Fin 3) (b : Bool) : corner i b ∈ prism := by
  rw [prism_eq_hull]
  exact subset_convexHull ℝ _ ⟨(i, b), rfl⟩

private theorem corner_mem_side (s : Fin 5) (i : Fin 3) (b : Bool) :
    corner i b ∈ side s ↔
    (if s.val < 3 then i.val ≠ s.val else b = decide (s.val = 4)) := by
  change corner i b ∈ prism ∧ ⟪sideNormal s, corner i b⟫_ℝ = sideBound s ↔ _
  simp only [corner_mem_prism, true_and]
  fin_cases s <;> fin_cases i <;> cases b <;>
    norm_num [sideNormal, sideBound, inner_xyz, corner, Fin.ext_iff, k_pos.ne', Ne.symm k_pos.ne'] <;>
    nlinarith [k_sq, k_pos]

private def quadIndices (i : Fin 3) : Fin 4 → Fin 3 × Bool :=
  ![![(1, true), (2, true), (2, false), (1, false)],
    ![(0, true), (2, true), (2, false), (0, false)],
    ![(0, true), (1, true), (1, false), (0, false)]] i

private theorem quad_range (s : Fin 3) :
    corners ∩ side (Fin.castLE (by decide : 3 ≤ 5) s) =
      range (fun j => corner (quadIndices s j).1 (quadIndices s j).2) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, b⟩, rfl⟩, hx⟩
    have h := (corner_mem_side (Fin.castLE (by decide : 3 ≤ 5) s) i b).mp hx
    simp only [mem_range]
    fin_cases s <;> fin_cases i <;> cases b <;>
      norm_num [Fin.castLE] at h <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨quadIndices s j, rfl⟩, ?_⟩
    apply (corner_mem_side _ _ _).mpr
    fin_cases s <;> fin_cases j <;> decide

private theorem tri_range (b : Bool) :
    corners ∩ side (if b then 4 else 3) = range (fun j => corner j b) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, d⟩, rfl⟩, hx⟩
    have h := (corner_mem_side (if b then 4 else 3) i d).mp hx
    cases b <;> cases d <;> fin_cases i <;> norm_num at h <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(i, b), rfl⟩, (corner_mem_side _ _ _).mpr ?_⟩
    cases b <;> fin_cases i <;> decide

private def circle (m : ℕ) (c u v : E 3) (j : Fin m) : E 3 :=
  c + Real.cos (2 * Real.pi * j.val / m) • u + Real.sin (2 * Real.pi * j.val / m) • v

private theorem triangle_circle (b : Bool) (i : Fin 3) :
    circle 3 (xyz 0 0 (if b then k else -k)) (xyz 2 0 0) (xyz 0 2 0) i = corner i b := by
  have h₁ : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h₂ : 2 * Real.pi * (2 : ℝ) / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) := by ring
  fin_cases i <;>
    apply PiLp.ext <;> intro j <;> fin_cases j <;>
    norm_num [circle, corner, xyz, Matrix.cons_val_two, h₁, h₂, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, k]

private theorem regular_triangle (b : Bool) : RegularPolygon (side (if b then 4 else 3)) := by
  refine ⟨3, xyz 0 0 (if b then k else -k), xyz 2 0 0, xyz 0 2 0, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun x : E 3 => x 0) h
    norm_num at hz
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_three]
  · norm_num [inner_xyz]
  · rw [side_eq_hull, tri_range]
    exact congrArg (fun f : Fin 3 → E 3 => convexHull ℝ (range f)) (funext (triangle_circle b)).symm

private def quadC (i : Fin 3) : E 3 :=
  ![xyz (-1) 0 0, xyz (1/2) (-k/2) 0, xyz (1/2) (k/2) 0] i

private def quadU (i : Fin 3) : E 3 :=
  ![xyz 0 k k, xyz (3/2) (k/2) k, xyz (3/2) (-k/2) k] i

private def quadV (i : Fin 3) : E 3 :=
  ![xyz 0 (-k) k, xyz (-3/2) (-k/2) k, xyz (-3/2) (k/2) k] i

private theorem square_circle (i : Fin 3) (j : Fin 4) :
    circle 4 (quadC i) (quadU i) (quadV i) j =
      corner (quadIndices i j).1 (quadIndices i j).2 := by
  have h₁ : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have h₂ : 2 * Real.pi * (2 : ℝ) / 4 = Real.pi := by ring
  have h₃ : 2 * Real.pi * (3 : ℝ) / 4 = 2 * Real.pi - Real.pi / 2 := by ring
  have hh : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  fin_cases i <;> fin_cases j <;>
    apply PiLp.ext <;> intro l <;> fin_cases l <;>
    norm_num [circle, quadIndices, quadC, quadU, quadV, corner, xyz, Matrix.cons_val_two,
      h₁, h₂, h₃, hh, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub] <;> ring

private theorem regular_square (i : Fin 3) :
    RegularPolygon (side (Fin.castLE (by decide : 3 ≤ 5) i)) := by
  refine ⟨4, quadC i, quadU i, quadV i, by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun x : E 3 => x 2) h
    have : k = 0 := by fin_cases i <;> simpa [quadU] using hz
    exact k_pos.ne' this
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> simp [quadU, quadV, Fin.sum_univ_three] <;> ring
  · fin_cases i <;> simp [quadU, quadV, inner_xyz] <;> nlinarith [k_sq]
  · rw [side_eq_hull, quad_range]
    exact congrArg (fun f : Fin 4 → E 3 => convexHull ℝ (range f))
      (funext (square_circle i)).symm

private theorem prism_semiregular : Semiregular prism := by
  refine ⟨prism_vertex_transitive, fun F hF => ?_⟩
  rw [if_pos rfl]
  obtain ⟨i, rfl⟩ := facets_prism hF
  fin_cases i
  · exact regular_square 0
  · exact regular_square 1
  · exact regular_square 2
  · exact regular_triangle false
  · exact regular_triangle true

private theorem prism_bounded : Bornology.IsBounded prism := by
  rw [prism_eq_hull]
  exact ((finite_range (fun a : Fin 3 × Bool => corner a.1 a.2)).isCompact_convexHull ℝ).isBounded

end

end OMA.S_mo_319139

open OMA.S_mo_319139

theorem OMA.solution : type_of% @OMA.S_mo_319139.main := by
  refine ⟨fun _ S _ _ => action_criterion S, ?_, ?_⟩
  · intro n S hn hb hfix _ _ hP
    have hc : Convex ℝ S := by
      obtain ⟨A, rfl⟩ := hP.1
      exact convex_convexHull ℝ _
    have hn' : 0 < n := by omega
    have hinc (h : VertexFacetTransitive S) : IrreducibleAction S :=
      (action_criterion S).mpr ⟨hn', incidence_commutant hP hb hn' h⟩
    exact ⟨fun h => hinc (flag_implies_incidence hc hfix h), hinc⟩
  · exact ⟨3, prism, by decide, prism_bounded, prism_origin, prism_nontrivial, prism_span,
      prism_full, prism_semiregular, prism_reducible⟩
