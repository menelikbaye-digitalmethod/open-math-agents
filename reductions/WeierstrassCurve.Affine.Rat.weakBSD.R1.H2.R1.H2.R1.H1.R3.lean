import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1
-- (analytic rank at most 1 implies that the Tate-Shafarevich group of E over Q is finite).
-- Credit: @ancientastronauttheorist
--
-- The theorem of Kolyvagin where it lives: over an imaginary quadratic Heegner field K, with
-- the descent from K to Q PROVED here.
-- Notation: for d : ℤ, E^d is the quadratic twist y² = x³ + d(b₂/4)x² + d²(b₄/2)x + d³(b₆/4).
-- Heegner condition on d: every prime p dividing 2 · num(Δ) · den(a₁) ⋯ den(a₆) is prime to d
--     and d is a square mod p³, so p splits in K = ℚ(√d).
-- H1 (choice of the Heegner field): if ord_{s=1} L(E,s) is 0 or 1 there is a Heegner d < 0 with
--     ord L(E,s) + ord L(E^d,s) = 1 at s = 1, that is ord_{s=1} L(E/K,s) = 1. Order 0:
--     Bump-Friedberg-Hoffstein 1990, Murty-Murty 1991. Order 1: Waldspurger 1985,
--     Friedberg-Hoffstein 1995 (Theorem B, prescribed local conditions).
-- H2 (Gross-Zagier 1986 and Kolyvagin 1990 over K): for a Heegner d < 0 with
--     ord_{s=1} L(E/K,s) = 1 the Heegner point has infinite order and Sha(E/K) is finite.
-- H3 (2-descent, Silverman X.4.2): Sha(E/Q)[2] is finite; word for word the step
--     WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.
-- What main proves: the restriction map Sha(E/Q) → Sha(E_K/K) exists and its kernel is killed
-- by 2. In detail:
--   1. an isomorphism of the algebraic closures of Q and of K, equivariant for the registered
--      map of absolute Galois groups, and the induced equivariant bijection on geometric points
--      (exists_theta);
--   2. the restriction map on continuous H^1, computed on inhomogeneous cocycles
--     ;
--   3. local triviality is preserved: every completion of K receives a completion of Q, and two
--      embeddings of the algebraic closure of Q differ by an element of Gal(Qbar/Q), which acts
--      trivially on cohomology (local_transfer);
--   4. the image of Gal(Kbar/K) has index 2 in Gal(Qbar/Q) (index_two), and a crossed
--      homomorphism that is principal on a subgroup of index 2 has principal double
--      (two_smul_principal);
--   5. a group that maps to a finite group with kernel inside its finite 2-torsion is finite.
-- The cocycle dictionary follows the merged proof of
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1 by @carterleffen.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L 1 + meromorphicOrderAt L₁ 1 = 1

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L 1 + meromorphicOrderAt L₁ 1 = 1 →
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Finite (WeierstrassCurve.Affine.tateShafarevich (E⁄K))

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

-- --- Part A: the quadratic field (complete)

theorem exists_quadratic_field (d : ℤ) (hd : d < 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      ∃ r : K, r ^ 2 = (d : K) :=
  have : Fact (∀ r : ℚ, r ^ 2 ≠ d + 0 * r) := ⟨fun r h ↦ (h ▸ sq_nonneg r).not_gt (by simpa)⟩
  ⟨_, _, ⟨⟩, QuadraticAlgebra.finrank_eq_two (d : ℚ) 0, .omega, by ext <;> simp [sq]⟩

-- --- Part B (worker DICT, worker RES): degree-one continuous cohomology and inhomogeneous
-- cocycles. The inhomogeneous cocycle of a cycle `z` is
-- `σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ`.

section Dict

universe u v


variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

open ConcreteCategory

-- `homologyπ 1` is onto, with kernel the image of `toCycles 0 1`.
theorem dH (C : CochainComplex (TopModuleCat k) ℕ) : Function.Surjective (C.homologyπ 1) ∧
    ∀ z, C.homologyπ 1 z = 0 → z ∈ (C.toCycles 0 1).hom.range := by
  have c := C.homologyIsCokernel 0 1 (by simp)
  have P := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  have he := congr_hom (P.comp_coconePointUniqueUpToIso_hom c .one)
  have hb := bijective_of_isIso (P.coconePointUniqueUpToIso c).hom
  exact ⟨fun x ↦ (hb.2.comp (Submodule.mkQ_surjective _) x).imp fun z ↦ (he z).symm.trans,
    fun z h ↦ (Submodule.Quotient.mk_eq_zero _).1 (hb.1 ((he z).trans (h.trans (map_zero _).symm)))⟩

-- The homogeneous cocycle in terms of the inhomogeneous one.
theorem dE {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y -
        ((homogeneousCochains X).iCycles 1 z).1 1 x :=
  sub_eq_zero.1 congr($(congr_hom (X.homogeneousCochains.iCycles_d 1 2) z).1 1 x y)

-- DICT. Every class has a cycle representative.
theorem dict_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  (dH _).1 x

-- DICT. The inhomogeneous cocycle is a crossed homomorphism.
theorem dict_mul {X : TopRep k G} (z : cocycles X 1) (σ τ : G) :
    ((homogeneousCochains X).iCycles 1 z).1 1 (σ * τ) =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ) :=
  sub_eq_iff_eq_add'.1 (by simpa [dE z σ] using (DFunLike.congr_fun (DFunLike.congr_fun
    ((X.homogeneousCochains.iCycles 1 z).2 σ) σ) (σ * τ)).symm)

-- DICT. The inhomogeneous cocycle of a multiple.
theorem dict_nsmul {X : TopRep k G} (n : ℕ) (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ =
      n • ((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  simp; rfl

-- DICT. A cycle whose class vanishes has a principal inhomogeneous cocycle.
theorem dict_principal_of_zero {X : TopRep k G} (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  obtain ⟨b, rfl⟩ := (dH _).2 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h := DFunLike.congr_fun (b.2 σ) σ
  simp at h
  exact congr($(congr_hom (X.homogeneousCochains.toCycles_i 0 1) b).1 1 σ).trans
    (congrArg (· - b.1 1) h.symm)

-- DICT. A cycle with principal inhomogeneous cocycle has vanishing class.
theorem dict_zero_of_principal {X : TopRep k G} (z : cocycles X 1) (a : X)
    (h : ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f := (X.homogeneousCochains.iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by simp [f, h]
  let b : X.homogeneousCochains.X 0 := ⟨f, fun g ↦ ContinuousMap.ext fun x ↦ by
    show X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
  have hb : X.homogeneousCochains.toCycles 0 1 b = z := by
    refine (ModuleCat.mono_iff_injective _).1 ((forget₂ _ (ModuleCat k)).map_mono
      (X.homogeneousCochains.iCycles 1)) ((congr_hom
      (X.homogeneousCochains.toCycles_i 0 1) b).trans
      (Subtype.ext (ContinuousMap.ext fun x ↦ ContinuousMap.ext fun y ↦ ?_)))
    show f y - f x = _
    exact ((dE z x y).trans (by simp [h, hf])).symm
  exact hb ▸ congr_hom (X.homogeneousCochains.toCycles_comp_homologyπ 0 1) b

-- RES. The map on cohomology induced by `φ` and a morphism of coefficients, on cocycles.
theorem dict_map {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G)
    (f : res (φ : H →* G) X ⟶ Y) (z : cocycles X 1) :
    ∃ z' : cocycles Y 1, π Y 1 z' = ContinuousCohomology.map φ f 1 (π X 1 z) ∧
      ∀ τ : H, ((homogeneousCochains Y).iCycles 1 z').1 1 τ =
        f.hom (((homogeneousCochains X).iCycles 1 z).1 1 (φ τ)) := by
  refine ⟨cocyclesMap φ f 1 z, (congr_hom (π_map φ f 1) z).symm, fun τ ↦ ?_⟩
  rw [← map_one φ]
  exact congr($(congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z).1 1 τ)

-- DICT. Restriction along `φ` with the same coefficients: the class of `z` restricts to zero
-- if and only if the inhomogeneous cocycle of `z` is principal along `φ`.
theorem dict_res_zero_iff {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0 ↔
      ∃ a : X, ∀ τ : H, ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) = X.ρ (φ τ) a - a := by
  obtain ⟨z', h, e⟩ := dict_map φ (𝟙 _) z
  rw [← h]
  exact ⟨fun h ↦ (dict_principal_of_zero z' h).imp fun a ha τ ↦ (e τ).symm.trans (ha τ),
    fun ⟨a, ha⟩ ↦ dict_zero_of_principal z' a fun τ ↦ (e τ).trans (ha τ)⟩

end Dict

-- --- Part C (workers KER2, FIN): pure algebra

-- KER2. A crossed homomorphism that is principal on a subgroup of index at most 2 has a
-- principal double.
theorem two_smul_principal {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (S : Subgroup G) (hS : ∀ a b, a ∉ S → b ∉ S → a * b ∈ S)
    (m : M) (hm : ∀ s ∈ S, c s = act s m - m) :
    ∃ a : M, ∀ g, 2 • c g = act g a - a := by
  -- given g ∉ S: off S, c minus the coboundary of m is constant
  obtain h | ⟨g, hg⟩ := forall_or_exists_not (· ∈ S)
  · exact ⟨2 • m, by grind⟩
  have h : ∀ x ∉ S, c x - act x m = c g - act g m := fun x hx ↦ by
    grind [hc g (g⁻¹ * x), hS g⁻¹ x (by simpa) hx, mul_inv_cancel_left]
  exact ⟨m + act g m - c g, fun x ↦ by grind [hc x g, hc x x, S.mul_mem_cancel_left]⟩

-- FIN. Finite target, kernel killed by 2, finite 2-torsion: finite source.
theorem finite_of_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) [Finite B]
    (hker : ∀ x, f x = 0 → 2 • x = 0) (h2 : Finite {x : A // 2 • x = 0}) : Finite A :=
  Finite.of_surjective (fun p : B × {x : A // 2 • x = 0} ↦ Function.invFun f p.1 + p.2) fun y ↦
    ⟨(f y, ⟨_, hker (y - Function.invFun f (f y)) (by simp [Function.invFun_eq ⟨y, rfl⟩])⟩),
      by simp⟩

-- --- Part D (workers THETA, IDX): field theory of the quadratic extension

-- THETA. The registered map of absolute Galois groups is restriction along an embedding of
-- algebraic closures (copied from the merged proof).
theorem theta_map_spec {K V : Type} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ := g.toAlgebra
  exact ⟨g, g.commutes, fun τ ↦ (τ.restrictScalars K).restrictNormal_commutes _⟩

-- THETA. For a number field K, the embedding of algebraic closures is an isomorphism.
theorem tq (K : Type) [Field K] [NumberField K] :
    ∃ e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K, ∀ τ x,
      e ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) τ).1 x) = τ.1 (e x) := by
  obtain ⟨g, -, h⟩ := theta_map_spec (algebraMap ℚ K)
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact ⟨.ofBijective g.toRatAlgHom
    (Algebra.IsAlgebraic.algHom_bijective₂ IsAlgClosed.lift _).2, h⟩

-- THETA. The geometric points of E over the two algebraic closures, identified equivariantly.
theorem exists_theta (E : WeierstrassCurve.Affine ℚ) (K : Type) [Field K] [NumberField K] :
    ∃ Θ : (E⁄(AlgebraicClosure ℚ)).Point →+ ((E⁄K)⁄(AlgebraicClosure K)).Point,
      Function.Bijective Θ ∧
      ∀ (τ : Field.absoluteGaloisGroup K) (P : (E⁄(AlgebraicClosure ℚ)).Point),
        Θ (Point.map (W' := E)
            (Field.absoluteGaloisGroup.map (algebraMap ℚ K) τ).toAlgHom P) =
          Point.map (W' := E⁄K) τ.toAlgHom (Θ P) := by
  obtain ⟨e, he⟩ := tq K
  -- Θ is induced by e; the curves E⁄K̄ and (E⁄K)⁄K̄ agree definitionally
  refine ⟨Point.map (W' := E) e.toAlgHom, ⟨Point.map_injective _, fun Q ↦
    ⟨_, (Point.map_map (W' := E) e.symm.toAlgHom _ Q).trans ?_⟩⟩, fun τ ↦ ?_⟩
  · rw [AlgEquiv.comp_symm]
    cases Q <;> rfl
  rintro (_ | ⟨x, y, h⟩)
  · rfl
  exact (Point.some.injEq ..).mpr ⟨he τ x, he τ y⟩

-- IDX. The image of the absolute Galois group of a quadratic field has index at most 2.
theorem index_two (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (σ₁ σ₂ : Field.absoluteGaloisGroup ℚ)
    (h₁ : σ₁ ∉ Set.range (Field.absoluteGaloisGroup.map (algebraMap ℚ K)))
    (h₂ : σ₂ ∉ Set.range (Field.absoluteGaloisGroup.map (algebraMap ℚ K))) :
    σ₁ * σ₂ ∈ Set.range (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) := by
  obtain ⟨e, he⟩ := tq K
  let ι := e.symm.toRingHom.comp (algebraMap K _)
  -- only the image fixes the embedding ι of K
  have key : ∀ σ ∉ Set.range (Field.absoluteGaloisGroup.map (algebraMap ℚ K)),
      ι ≠ σ.toRingHom.comp ι := fun σ hσ h ↦
    hσ ⟨.ofRingEquiv (f := e.symm.trans (σ.trans e)) fun k ↦
      (e.symm_apply_eq.1 (RingHom.congr_fun h k)).symm,
      AlgEquiv.ext fun x ↦
        e.injective <| (he _ x).trans (congrArg (e ∘ σ.1) (e.symm_apply_apply x))⟩
  -- otherwise ι, σ₁ ι and σ₁ σ₂ ι would be three distinct embeddings
  by_contra hC
  have := (Finset.card_eq_three.2 ⟨_, _, _, key _ h₁, key _ hC, fun h ↦
    key _ h₂ (RingHom.ext fun k ↦ σ₁.injective (RingHom.congr_fun h k)), rfl⟩).symm.trans_le
    (Finset.card_le_univ _)
  simp_all [NumberField.Embeddings.card]

-- --- Part E (workers LOCF, LOCI, LOCT): local fields

-- LOCF. Every finite completion of K receives a finite completion of Q: take v below w and
-- extend the embedding of Q, which is continuous since some m ≠ 0 in v has norm < 1.
theorem exists_ringHom_adicCompletion (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let v := w.under (𝓞 ℚ)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 v.ne_bot
  let g := (FinitePlace.embedding w).comp (algebraMap ℚ K)
  have hg (y : ℚ) (hy : v.valuation ℚ y ≤ 1) : ‖g y‖ ≤ 1 := by
    have := FinitePlace.norm_le_one K w y.num
    have := (FinitePlace.norm_eq_one_iff_notMem K w y.den).2
      (by simpa [v] using Rat.valuation_le_one_iff_den.1 hy)
    rw [← y.num_div_den]
    simp_all [g]
  refine ⟨v, ⟨(UniformSpace.Completion.extensionHom (g.comp (WithVal.equiv _).toRingHom)
    (continuous_of_tendsto_nhds_zero _ <| ((Valued.hasBasis_nhds_zero _ _).tendsto_iff
      NormedAddGroup.nhds_zero_basis_norm_lt).2 fun ε hε ↦ ?_)).comp
    (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom⟩⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
    ((FinitePlace.norm_lt_one_iff_mem K w (algebraMap _ _ m)).2 hm)
  refine ⟨Units.mk0 (Valued.v.restrict (WithVal.toVal _ ((m : ℚ) ^ k)))
    (by simp [hm0]), trivial, fun x hx ↦ ?_⟩
  calc ‖g x.ofVal‖ = ‖g (x.ofVal / (m : ℚ) ^ k)‖ * ‖g m‖ ^ k := by
        rw [← norm_pow, ← norm_mul, ← map_pow g, ← map_mul, div_mul_cancel₀ _ (by simp [hm0])]
    _ < ε := (mul_le_of_le_one_left (by positivity) (hg _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ ((Valuation.restrict_lt_iff _).1 hx).le zero_le))).trans_lt hk

-- LOCI. Every infinite completion of K receives an infinite completion of Q.
theorem exists_ringHom_completion (K : Type) [Field K] [NumberField K] (w : InfinitePlace K) :
    ∃ v : InfinitePlace ℚ, Nonempty (v.Completion →+* w.Completion) :=
  ⟨_, ⟨@LiesOver.completionMap _ _ _ _ _ (w.comap (algebraMap _ _)) w ⟨rfl⟩⟩⟩

-- LOCT helper. Two embeddings of the algebraic closure differ by a Galois element.
theorem lA {K M : Type} [Field K] [Field M] (f g : AlgebraicClosure K →+* M)
    (h : ∀ r : K, g (algebraMap K _ r) = f (algebraMap K _ r)) :
    ∃ ρ : Field.absoluteGaloisGroup K, ∀ x, g x = f (ρ.1 x) := by
  let _ := f.toAlgebra
  let _ : Algebra K M := (f.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) M := .of_algebraMap_eq' rfl
  let φ : _ →ₐ[K] M := { g with commutes' := h }
  exact ⟨φ.restrictNormal' _, fun x ↦ (φ.restrictNormal_commutes _ x).symm⟩

-- LOCT helper. If `t r = r s` and the crossed homomorphism `c` is principal at `s` (via `Q`),
-- then it is principal at `t` (via `r Q - c r`).
theorem lC {G M : Type*} [Group G] [AddCommGroup M] (f : Representation ℤ G M) (c : G → M)
    (hc : ∀ a b, c (a * b) = c a + f a (c b)) (t r s : G) (Q : M) (hQ : c s = f s Q - Q)
    (h : t * r = r * s) : c t = f t (f r Q - c r) - (f r Q - c r) := by
  rw [← sub_eq_zero, ← sub_eq_zero.2 (hc t r).symm]
  simp only [map_sub, hc, hQ, ← Module.End.mul_apply, ← map_mul, h]
  abel

-- LOCT. If the class of `z` dies in `H^1(G_V, E(Qbar))` and `V` maps to `W`, then the
-- inhomogeneous cocycle of `z` is principal along ANY map `ψ : G_W → G_Q` that is the
-- restriction along some embedding `g₁` of algebraic closures.
theorem local_transfer (E : WeierstrassCurve.Affine ℚ)
    (z : cocycles (galoisRepresentation E) 1)
    (V W : Type) [Field V] [Field W] [Algebra ℚ V] (j : V →+* W)
    (ψ : Field.absoluteGaloisGroup W → Field.absoluteGaloisGroup ℚ)
    (g₁ : AlgebraicClosure ℚ →+* AlgebraicClosure W)
    (hψ : ∀ (τ : Field.absoluteGaloisGroup W) (x : AlgebraicClosure ℚ),
      g₁ ((ψ τ).toAlgHom x) = τ.toAlgHom (g₁ x))
    (hV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ V))
      (𝟙 _) 1).hom (π (galoisRepresentation E) 1 z) = 0) :
    ∃ a : (E⁄(AlgebraicClosure ℚ)).Point, ∀ τ : Field.absoluteGaloisGroup W,
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 (ψ τ) =
        Point.map (W' := E) (ψ τ).toAlgHom a - a := by
  obtain ⟨Q, hQ⟩ := (dict_res_zero_iff _ z).1 hV
  obtain ⟨gV, -, hgV⟩ := theta_map_spec (algebraMap ℚ V)
  obtain ⟨gj, -, hgj⟩ := theta_map_spec j
  obtain ⟨ρ, hρ⟩ := lA g₁ (gj.comp gV) fun _ ↦ by simp [eq_ratCast]
  exact ⟨_, fun τ ↦ lC E.galoisRepresentation.ρ.toRepresentation _ (dict_mul z) _ ρ _ Q (hQ (.map j τ))
    (AlgEquiv.ext fun x ↦ g₁.injective <| (hψ _ _).trans <| (congrArg _ (hρ x).symm).trans <|
      ((congrArg gj (hgV _ x)).trans (hgj _ _)).symm.trans (hρ _))⟩

-- --- Part F (workers RES, MEM, KER): the restriction map on Sha

-- --- Part G: assembly (complete)

-- RES: restriction along the equivariant bijection `Θ`, computed on cocycles by `dict_map`.
-- MEM: local triviality transfers place by place (local_transfer).
-- KER: a class in the kernel is principal on the index-two image of G_K (index_two), so its
-- double dies (two_smul_principal).
theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 E _ ⟨L, hL, ho⟩
  obtain ⟨d, hd, hh, L₁, h, hs⟩ := h1 _ _ hL ho
  obtain ⟨K, _, _, hK, hr⟩ := exists_quadratic_field _ hd
  have := h2 E _ _ _ hd hh hL h hs _ hK hr
  obtain ⟨Θ, b, hΘ⟩ := exists_theta E K
  obtain ⟨g, -, hg⟩ := theta_map_spec (algebraMap ℚ K)
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let F : res φ (galoisRepresentation E) ⟶ galoisRepresentation (E⁄K) :=
    ConcreteCategory.ofHom ⟨⟨Θ.toIntLinearMap, continuous_bot⟩, fun τ ↦ by ext; exact hΘ τ _⟩
  refine finite_of_hom (((map φ F 1).hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict
    (tateShafarevich (E⁄K)) fun x ↦ ?_) (fun x h ↦ Subtype.ext ?_) (h3 E) <;>
    obtain ⟨x, hx, hy⟩ := x <;> obtain ⟨z, rfl⟩ := dict_surjective _ x <;>
    obtain ⟨z', e, q⟩ := dict_map φ F z
  · erw [← e]
    constructor <;> refine (mem_tateShafarevich ..).2 fun w ↦ ?_
    obtain ⟨v, ⟨j⟩⟩ := exists_ringHom_completion K w
    swap
    obtain ⟨v, ⟨j⟩⟩ := exists_ringHom_adicCompletion K w
    all_goals
      obtain ⟨a, ha⟩ := local_transfer E z _ _ j
        (φ ∘ Field.absoluteGaloisGroup.map (algebraMap K _))
        ((theta_map_spec _).choose.comp g)
        (fun τ x ↦ (congrArg (theta_map_spec _).choose (hg _ x)).trans
          ((theta_map_spec _).choose_spec.2 τ _)) ((mem_tateShafarevich ..).1 ‹_› v)
      exact (dict_res_zero_iff _ z').2 ⟨Θ a, fun τ ↦ by erw [q, ha τ, map_sub, hΘ]; rfl⟩
  obtain ⟨m', hm⟩ := dict_principal_of_zero z' (e.trans (Subtype.ext_iff.1 h))
  obtain ⟨m, rfl⟩ := b.2 m'
  obtain ⟨a, ha⟩ := two_smul_principal (fun σ ↦ Point.map σ.toAlgHom)
    (fun a b _ ↦ (Point.map_map b.toAlgHom a.toAlgHom _).symm) Point.map_id' _ (dict_mul z) φ.range
    (index_two K hK) m (by
      rintro _ ⟨τ, rfl⟩; exact b.1 (by erw [← q τ, hm τ, map_sub, hΘ]; rfl))
  exact (map_nsmul _ 2 z).symm.trans
    (dict_zero_of_principal _ a fun σ ↦ (dict_nsmul 2 z σ).trans (ha σ))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3
