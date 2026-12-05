import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1
-- (analytic rank at most 1 implies that the Tate-Shafarevich group of E over Q is finite).
-- Credit: @ancientastronauttheorist
--
-- The devissage behind the theorem of Kolyvagin, with the two soft ingredients PROVED here.
-- H1: finiteness of Sha(E/Q)[p] for every prime p (finiteness of the p-Selmer group,
--     Silverman, The Arithmetic of Elliptic Curves, Theorem X.4.2). Unconditional, no L-function.
-- H2: modularity (Wiles 1995, Taylor-Wiles 1995, Breuil-Conrad-Diamond-Taylor 2001), word for
--     word the step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.
-- H3: annihilation theorem of Kolyvagin, prime by prime: if f is a weight 2 cusp form with the
--     coefficients of E and L(f, s) vanishes to order at most 1 at s = 1, then for every prime p
--     a fixed power of p kills the whole p-primary part of Sha(E/Q) (Kolyvagin 1990, Euler
--     systems; with Gross-Zagier 1986 and Bump-Friedberg-Hoffstein 1990 / Murty-Murty 1991).
-- H4: vanishing theorem of Kolyvagin for large primes: under the same hypothesis Sha(E/Q)[p] = 0
--     for all primes p beyond a bound (Kolyvagin 1990; Gross 1991, Kolyvagin's work on modular
--     elliptic curves, Theorem 1.3 with Proposition 2.1, together with Serre 1972, open image).
-- What main proves:
--   1. Sha(E/Q) is a TORSION group: every class of the continuous cohomology group H^1 of the
--      compact group Gal(Qbar/Q) with values in the discrete module E(Qbar) has a cocycle with
--      finite image, and the size of the image kills the class (h1_torsion). This is the TODO of
--      the Mathlib file on the Tate-Shafarevich group of a Galois module.
--   2. The parent hypothesis speaks of an arbitrary meromorphic continuation L of the Dirichlet
--      series of E. main transfers its order at 1 to the Hecke L-function of the cusp form of H2
--      by the identity theorem for meromorphic functions (order_transfer).
--   3. Arithmetic of orders: a torsion abelian group whose p-primary parts have bounded exponent
--      and vanish for large p has finite exponent M (exists_exponent), and a group of exponent M
--      with finite p-torsion for all p is finite (finite_of_exponent).
-- The cocycle lemmas of part 1 follow the merged reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3 and the merged proof of
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1 by @carterleffen; the comparison of the Hecke
-- L-function with the Dirichlet series follows the merged reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1 by @carterleffen.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2

open ContinuousCohomology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {x : E.tateShafarevich // p • x = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x : E.tateShafarevich,
      (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x : E.tateShafarevich, p • x = 0 → x = 0

/-! ## Part 1 (worker TOR): continuous H^1 of a compact group in a discrete module is torsion -/

-- TOR. Every class of H^1(Gal(Qbar/Q), E(Qbar)) is killed by a positive integer.
-- TOR. The absolute Galois group of a perfect field is compact (stated generically: over ℚ
-- instance search would pick the wrong algebra structure on the algebraic closure).
theorem tor_compact (K : Type*) [Field K] [PerfectField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  have h1 : Algebra.IsSeparable K (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K (AlgebraicClosure K) := { to_isSeparable := h1, to_normal := inferInstance }
  exact inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))

-- TOR. In a cochain complex of topological modules, every homology class in positive degree
-- comes from a cycle.
theorem tor_homologyπ_surjective {k : Type*} [Ring k] [TopologicalSpace k]
    (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ) :
    Function.Surjective (K.homologyπ (i + 1)) := by
  let e' := CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso
    (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))
  have he' : CategoryTheory.CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
    CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (K.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))
      CategoryTheory.Limits.WalkingParallelPair.one
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x :=
    (CategoryTheory.ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← CategoryTheory.ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id,
          CategoryTheory.ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by
        rw [← CategoryTheory.ConcreteCategory.comp_apply, e'.hom_inv_id,
          CategoryTheory.ConcreteCategory.id_apply]

-- TOR. Summation over the affine orbit of a crossed homomorphism with finite image turns the
-- size of the image times the cocycle into a principal one.
theorem tor_principal_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hfin : (Set.range z).Finite) :
    ∃ a : M, ∀ g, Nat.card (Set.range z) • z g = ρ g a - a := by
  classical
  let S := Set.range z
  let : Fintype S := hfin.fintype
  refine ⟨-(∑ t : S, t.val), fun g ↦ ?_⟩
  let T (t : S) : S := ⟨z g + ρ g t.val, by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨g * h, by rw [hz, hh]⟩⟩
  have sur : Function.Surjective T := by
    rintro ⟨x, h, rfl⟩
    refine ⟨⟨z (g⁻¹ * h), Set.mem_range_self _⟩, Subtype.ext ?_⟩
    change z g + ρ g (z (g⁻¹ * h)) = z h
    rw [← hz, mul_inv_cancel_left]
  have perm : (∑ t : S, (z g + ρ g t.val)) = ∑ t : S, t.val :=
    Fintype.sum_bijective T ⟨Finite.injective_iff_surjective.mpr sur, sur⟩ _ _ (fun _ ↦ rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.card_eq_fintype_card] at perm
  rw [map_neg]
  linear_combination (norm := abel) perm

theorem tor_iCycles_inj {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) :
    Function.Injective ((TopRep.homogeneousCochains X).iCycles 1) := by
  let K := TopRep.homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : CategoryTheory.CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) =
      K.iCycles 1 :=
    CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂
      CategoryTheory.Limits.WalkingParallelPair.zero
  intro x y hxy
  apply (CategoryTheory.ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (CategoryTheory.ConcreteCategory.congr_hom he x).trans
    (hxy.trans (CategoryTheory.ConcreteCategory.congr_hom he y).symm)

theorem tor_d_one {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (F : (TopRep.homogeneousCochains X).X 1) (x y z : G) :
    (((TopRep.homogeneousCochains X).d 1 2).hom F).1 x y z =
      F.1 y z - (F.1 x z - F.1 x y) := by
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

theorem tor_boundary_of_cycle {k : Type*} [Ring k] [TopologicalSpace k]
    (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  CategoryTheory.ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem tor_homogeneous_value {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (z : ContinuousCohomology.cocycles X 1) (x y : G) :
    ((TopRep.homogeneousCochains X).iCycles 1 z).1 x y =
      (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) y -
        (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h0 := tor_boundary_of_cycle (TopRep.homogeneousCochains X) 1 z
  have heval := tor_d_one X ((TopRep.homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((TopRep.homogeneousCochains X).d 1 2).hom
      ((TopRep.homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((TopRep.homogeneousCochains X).iCycles 1 z).1 1 y -
    ((TopRep.homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem tor_representative_mul {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (z : ContinuousCohomology.cocycles X 1) (g h : G) :
    (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) (g * h) =
      (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) g +
        X.ρ g ((((TopRep.homogeneousCochains X).iCycles 1 z).1 1) h) := by
  let F := (TopRep.homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g ((((TopRep.homogeneousCochains X).iCycles 1 z).1 1) h) = _ at he
  exact (eq_add_of_sub_eq' ((tor_homogeneous_value X z g (g * h)).symm.trans he.symm))

theorem tor_killed_of_principal {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (z : ContinuousCohomology.cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) g =
      X.ρ g a - a) :
    n • ContinuousCohomology.π X 1 z = 0 := by
  let K := TopRep.homogeneousCochains X
  let f : C(G, X) := n • (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) +
    ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply tor_iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      CategoryTheory.ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by
      rw [TopRep.homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, tor_homogeneous_value X z x y, nsmul_sub]
    change (n • (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) y + a) -
      (n • (((TopRep.homogeneousCochains X).iCycles 1 z).1 1) x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact CategoryTheory.ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

-- TOR. The size of the image of a cocycle representative kills its class.
theorem tor_card_range_annihilates {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (z : ContinuousCohomology.cocycles X 1)
    (h : (Set.range ((((TopRep.homogeneousCochains X).iCycles 1 z).1 1))).Finite) :
    Nat.card (Set.range ((((TopRep.homogeneousCochains X).iCycles 1 z).1 1))) •
      ContinuousCohomology.π X 1 z = 0 := by
  obtain ⟨a, ha⟩ := tor_principal_of_finite_range
    (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom) _ (tor_representative_mul X z) h
  exact tor_killed_of_principal X z _ a ha

-- TOR. Every class of H^1(Gal(Qbar/Q), E(Qbar)) is killed by a positive integer.
theorem h1_torsion (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 E.galoisRepresentation) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let X := E.galoisRepresentation
  have : CompactSpace (Field.absoluteGaloisGroup ℚ) := tor_compact ℚ
  have : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨z, rfl⟩ := tor_homologyπ_surjective (TopRep.homogeneousCochains X) 0 x
  let f := ((TopRep.homogeneousCochains X).iCycles 1 z).1 1
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  refine ⟨Nat.card (Set.range f), ?_, tor_card_range_annihilates X z hfin⟩
  have := hfin.to_subtype
  have : Nonempty (Set.range f) := ⟨⟨f 1, Set.mem_range_self 1⟩⟩
  exact Nat.card_pos

theorem sha_torsion (E : WeierstrassCurve.Affine ℚ) (x : E.tateShafarevich) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n, hn, h⟩ := h1_torsion E x.1
  exact ⟨n, hn, Subtype.ext (by simpa using h)⟩

/-! ## Part 2 (workers HEC, MER, TAY): transfer of the order at s = 1 -/

-- HEC. The Hecke L-function of a cusp form with the coefficients of E is the Dirichlet series
-- of E on Re s > 2.
-- HEC. Hecke L-function of a width-one cusp form equals the Dirichlet series of any sequence
-- agreeing with its q-expansion coefficients for n at least 1, on Re s > 2.
theorem hec_hecke_eq_dirichlet_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← he] at h
  exact h.tsum_eq.symm

-- HEC. The Hecke L-function of a cusp form with the coefficients of E is the Dirichlet series
-- of E on Re s > 2.
theorem hecke_eq_LSeries (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = WeierstrassCurve.LSeries E s :=
  hec_hecke_eq_dirichlet_of_two_lt (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
    (fun n ↦ (E.LFunction n : ℂ)) hc hs

-- MER. Identity theorem: a meromorphic function and an entire function that agree on a right
-- half plane have the same order at 1.
theorem meromorphicOrderAt_eq_of_eq_halfPlane {L M : ℂ → ℂ} (hL : Meromorphic L)
    (hM : Differentiable ℂ M) (h : ∀ s : ℂ, 2 < s.re → L s = M s) :
    meromorphicOrderAt L 1 = meromorphicOrderAt M 1 := by
  have hM' : Meromorphic M := fun x ↦ (hM.analyticAt x).meromorphicAt
  have h3 : meromorphicOrderAt (L - M) 3 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt 2).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 (h s hs)
  have key : meromorphicOrderAt (L - M) 1 = ⊤ := not_not.1 fun hx ↦
    (hL.sub hM').exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1, hx⟩ 3 h3
  exact meromorphicOrderAt_congr
    ((meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs)

-- TAY. Order 0 or 1 of an entire function, read on its value and first derivative.
theorem ne_zero_or_deriv_ne_zero {M : ℂ → ℂ} (hM : Differentiable ℂ M)
    (h : meromorphicOrderAt M 1 = 0 ∨ meromorphicOrderAt M 1 = 1) :
    M 1 ≠ 0 ∨ deriv M 1 ≠ 0 := by
  have han : AnalyticAt ℂ M 1 := hM.analyticAt 1
  rw [han.meromorphicOrderAt_eq] at h
  rcases h with h | h
  · left
    exact han.analyticOrderAt_eq_zero.mp (ENat.map_natCast_eq_zero.mp h)
  · right
    have h1 : analyticOrderAt M 1 = ((1 : ℕ) : ℕ∞) := by
      have e : (1 : WithTop ℤ) = ((1 : ℕ) : ℕ∞).map (Nat.cast) := rfl
      rw [e, ENat.map_natCast_inj] at h
      exact h
    have hd := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp h1).2
    rwa [iteratedDeriv_one] at hd

theorem order_transfer (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (h : meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have he := meromorphicOrderAt_eq_of_eq_halfPlane hL.1 hdiff fun s hs ↦
    (hL.2 s (by linarith)).trans (hecke_eq_LSeries E N f hc hs).symm
  rw [he] at h
  exact ne_zero_or_deriv_ne_zero hdiff h

/-! ## Part 3 (workers VAL, EXP, LAY): arithmetic of orders in a torsion abelian group -/

-- VAL. The p-adic valuation of the order of a torsion element is controlled by the exponent of
-- the p-primary part.
theorem factorization_addOrderOf_le {A : Type*} [AddCommGroup A] {p k : ℕ} (hp : p.Prime)
    (hk : ∀ y : A, (∃ n : ℕ, p ^ n • y = 0) → p ^ k • y = 0) (x : A)
    (hx : 0 < addOrderOf x) : (addOrderOf x).factorization p ≤ k := by
  have hm : 0 < addOrderOf x / p ^ (addOrderOf x).factorization p :=
    Nat.ordCompl_pos p hx.ne'
  have h1 : p ^ k • ((addOrderOf x / p ^ (addOrderOf x).factorization p) • x) = 0 := by
    apply hk
    refine ⟨(addOrderOf x).factorization p, ?_⟩
    rw [smul_smul, Nat.ordProj_mul_ordCompl_eq_self, addOrderOf_nsmul_eq_zero]
  rw [smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero] at h1
  have h2 : p ^ (addOrderOf x).factorization p ∣ p ^ k :=
    Nat.dvd_of_mul_dvd_mul_right hm
      ((Nat.ordProj_mul_ordCompl_eq_self (addOrderOf x) p).dvd.trans h1)
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2

-- VAL. A prime p with no p-torsion does not divide the order of a torsion element.
theorem not_dvd_addOrderOf {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (h0 : ∀ y : A, p • y = 0 → y = 0) (x : A) (hx : 0 < addOrderOf x) :
    ¬ p ∣ addOrderOf x := by
  intro hd
  have hpos : 0 < addOrderOf x / p := Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos
  have hlt : addOrderOf x / p < addOrderOf x := Nat.div_lt_self hx hp.one_lt
  have h1 : (addOrderOf x / p) • x = 0 := by
    apply h0
    rw [smul_smul, Nat.mul_div_cancel' hd, addOrderOf_nsmul_eq_zero]
  have h2 := Nat.le_of_dvd hpos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h1)
  omega

-- EXP. Bounded exponent of every p-primary part, no p-torsion for p > B: finite exponent.
theorem exists_exponent {A : Type*} [AddCommGroup A]
    (htor : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hpow : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x : A, (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0)
    (hbig : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ x : A, p • x = 0 → x = 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : A, M • x = 0 := by
  obtain ⟨B, hB⟩ := hbig
  have hpow' : ∀ p : ℕ, ∃ k : ℕ, ¬ p.Prime ∨
      ∀ x : A, (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0 := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨k, hk⟩ := hpow p hp
      exact ⟨k, Or.inr hk⟩
    · exact ⟨0, Or.inl hp⟩
  choose k hk using hpow'
  refine ⟨∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ^ k p, ?_, ?_⟩
  · apply Finset.prod_pos
    intro p hp
    exact pow_pos (Finset.mem_filter.mp hp).2.pos _
  · intro x
    obtain ⟨n, hn, hnx⟩ := htor x
    have ho : 0 < addOrderOf x :=
      addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hnx⟩)
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    calc addOrderOf x
        = ∏ q ∈ (addOrderOf x).primeFactors, q ^ (addOrderOf x).factorization q :=
          Nat.prod_primeFactors_pow_factorization ho.ne'
      _ ∣ ∏ q ∈ (addOrderOf x).primeFactors, q ^ k q := by
          apply Finset.prod_dvd_prod_of_dvd
          intro q hq
          have hq' := Nat.prime_of_mem_primeFactors hq
          exact pow_dvd_pow q (factorization_addOrderOf_le hq' ((hk q).resolve_left (not_not.mpr hq')) x ho)
      _ ∣ ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ^ k p := by
          apply Finset.prod_dvd_prod_of_subset
          intro q hq
          have hq' := Nat.prime_of_mem_primeFactors hq
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hq'⟩
          by_contra hlt
          exact not_dvd_addOrderOf hq' (hB q hq' (by omega)) x ho
            (Nat.dvd_of_mem_primeFactors hq)

-- LAY. Finite p-torsion for all primes p gives finite n-torsion for all n > 0.
-- LAY. Each fibre of multiplication by p is empty or a translate of the p-torsion.
theorem lay_fiber_finite {A : Type*} [AddCommGroup A] {p : ℕ}
    (hK : {a : A | p • a = 0}.Finite) (z : A) : {w : A | p • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, p • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change p • (w - w₀) = 0
    rw [nsmul_sub, show p • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

-- LAY. Finite p-torsion for all primes p gives finite n-torsion for all n > 0.
theorem finite_torsion_of_prime {A : Type*} [AddCommGroup A]
    (hfin : ∀ p : ℕ, p.Prime → Finite {x : A // p • x = 0}) (n : ℕ) (hn : 0 < n) :
    Finite {x : A // n • x = 0} := by
  suffices hs : {x : A | n • x = 0}.Finite from Set.finite_coe_iff.mpr hs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hm; omega
    have hmn : m < n := by
      rw [hm]
      exact lt_mul_left hm0 hp.one_lt
    have hK : {a : A | Nat.minFac n • a = 0}.Finite := Set.finite_coe_iff.mp (hfin _ hp)
    refine ((ih m hmn hm0).preimage' (f := fun a : A ↦ Nat.minFac n • a)
      fun b _ ↦ lay_fiber_finite hK b).subset fun a ha ↦ ?_
    change m • Nat.minFac n • a = 0
    rw [smul_smul, mul_comm, ← hm]
    exact ha
  · obtain rfl : n = 1 := by omega
    exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha

theorem finite_of_exponent {A : Type*} [AddCommGroup A]
    (hfin : ∀ p : ℕ, p.Prime → Finite {x : A // p • x = 0}) {M : ℕ} (hM : 0 < M)
    (h : ∀ x : A, M • x = 0) : Finite A := by
  have := finite_torsion_of_prime hfin M hM
  exact Finite.of_injective (fun x : A ↦ (⟨x, h x⟩ : {x : A // M • x = 0}))
    fun a b hab ↦ congrArg Subtype.val hab

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 E hE hrank
  obtain ⟨L, hL, hord⟩ := hrank
  obtain ⟨N, hN, f, hc⟩ := h2 E
  have : NeZero N := ⟨hN.ne'⟩
  have han := order_transfer E N f hc L hL hord
  obtain ⟨M, hM, hkill⟩ := exists_exponent (sha_torsion E) (h3 E N f hc han) (h4 E N f hc han)
  exact finite_of_exponent (h1 E) hM hkill

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
