import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2

/-!
# Detecting dyadic division over the two-division field

For a rational elliptic curve, the Galois group of its two-division cubic
has order dividing six. A cocycle inflated from this group admits an explicit
transfer witness: sum its values over the group, with multiplicities.
Consequently at most one dyadic layer can disappear under restriction.
A single layer count over the splitting field therefore detects an obstruction
to arbitrarily deep division over the rationals.

The homogeneous degree-one cochain formulas and coboundary-to-annihilator
bridge below are from the merged rational weak BSD reduction R1.H2.R3.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2

open CategoryTheory Limits ContinuousCohomology TopRep

section Cochains

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

private theorem iCycles_inj : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  let K := homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he x).trans (hxy.trans (ConcreteCategory.congr_hom he y).symm)

private theorem d_one (F : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - (F.1 x z - F.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem boundary_of_cycle (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem homogeneous_value (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      (((homogeneousCochains X).iCycles 1 z).1 1) y - (((homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h0 := boundary_of_cycle (homogeneousCochains X) 1 z
  have heval := d_one X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((homogeneousCochains X).d 1 2).hom
      ((homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((homogeneousCochains X).iCycles 1 z).1 1 y -
    ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem representative_mul (z : cocycles X 1) (g h : G) :
    (((homogeneousCochains X).iCycles 1 z).1 1) (g * h) = (((homogeneousCochains X).iCycles 1 z).1 1) g + X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) := by
  let F := (homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) = _ at he
  exact (eq_add_of_sub_eq' ((homogeneous_value X z g (g * h)).symm.trans he.symm))

private theorem killed_of_principal (z : cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • (((homogeneousCochains X).iCycles 1 z).1 1) g = X.ρ g a - a) : n • π X 1 z = 0 := by
  let K := homogeneousCochains X
  let f : C(G, X) := n • (((homogeneousCochains X).iCycles 1 z).1 1) + ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • (((homogeneousCochains X).iCycles 1 z).1 1) g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by rw [homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, homogeneous_value X z x y, nsmul_sub]
    change (n • (((homogeneousCochains X).iCycles 1 z).1 1) y + a) - (n • (((homogeneousCochains X).iCycles 1 z).1 1) x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

end Cochains

/-- Averaging an affine orbit indexed by a finite quotient. The action
on the coefficient group itself need not factor through the quotient. -/
private theorem transfer {G Q M : Type*} [Group G] [Group Q] [Fintype Q] [AddCommGroup M]
    (q : G →* Q) (hq : Function.Surjective q) (ρ : G → M →+ M) (c : G → M) (v : Q → M)
    (hv : ∀ g h : G, v (q (g * h)) = c g + ρ g (v (q h))) :
    ∃ a : M, ∀ g, Nat.card Q • c g = ρ g a - a := by
  classical
  refine ⟨-(∑ t : Q, v t), fun g ↦ ?_⟩
  have h (t : Q) : v (q g * t) = c g + ρ g (v t) := by
    obtain ⟨h, rfl⟩ := hq t
    simpa using hv g h
  have hs : (∑ t : Q, v (q g * t)) = ∑ t : Q, v t := Equiv.sum_comp (Equiv.mulLeft (q g)) v
  simp_rw [h] at hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum,
    ← Nat.card_eq_fintype_card] at hs
  rw [map_neg]
  linear_combination (norm := abel) hs

/-- A point fixed by the kernel in the affine action gives a well-defined
orbit map on the finite quotient. Its trace is a global coboundary witness. -/
private theorem transfer_principal {R G Q : Type*} [Ring R] [TopologicalSpace R] [Group G] [Group Q] [Fintype Q]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep R G) (q : G →* Q)
    (hq : Function.Surjective q) (z : cocycles X 1) (a : X)
    (ha : ∀ g : G, q g = 1 → ((homogeneousCochains X).iCycles 1 z).1 1 g = X.ρ g a - a) :
    Nat.card Q • π X 1 z = 0 := by
  classical
  let c := ((homogeneousCochains X).iCycles 1 z).1 1
  let F (g : G) := c g - X.ρ g a
  have hF (g h : G) : F (g * h) = c g + X.ρ g (F h) := by
    dsimp only [F]
    rw [show c (g * h) = c g + X.ρ g (c h) from representative_mul X z g h, map_sub,
      show X.ρ (g*h) a = X.ρ g (X.ρ h a) by rw [map_mul]; rfl]
    abel
  have hconst {g h : G} (he : q g = q h) : F g = F h := by
    let k := h⁻¹ * g
    have hk : q k = 1 := by simp [k, he]
    have hkF : F k = -a := by change c k - X.ρ k a = -a; rw [show c k = _ from ha k hk]; abel
    have hh : h * k = g := by simp [k]
    rw [← hh, hF, hkF, map_neg]
    simp only [F, sub_eq_add_neg]
  let v (t : Q) := F (Function.surjInv hq t)
  have hv (g : G) : v (q g) = F g := hconst (Function.rightInverse_surjInv hq _)
  obtain ⟨b, hb⟩ := transfer q hq (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom)
    (fun g ↦ c g) v (fun g h ↦ by rw [hv, hv]; exact hF g h)
  exact killed_of_principal X z _ b hb

private theorem cubic_card_dvd (E : WeierstrassCurve.Affine ℚ) :
    Nat.card E.twoTorsionPolynomial.toPoly.Gal ∣ 6 := by
  classical
  let p := E.twoTorsionPolynomial.toPoly
  let K := AlgebraicClosure ℚ
  letI : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hd : p.natDegree = 3 := Cubic.natDegree_of_a_ne_zero (P := E.twoTorsionPolynomial) (by norm_num [WeierstrassCurve.twoTorsionPolynomial])
  have hc : Nat.card (p.rootSet K) ≤ 3 := hd ▸ p.ncard_rootSet_le K
  have hinj := Subgroup.card_dvd_of_injective (Polynomial.Gal.galActionHom p K)
    (Polynomial.Gal.galActionHom_injective p K)
  rw [Nat.card_perm] at hinj
  exact hinj.trans (Nat.factorial_dvd_factorial hc)

/-- A missing divisor in one layer bounds every element killed by the next
power of two. Doubling an element of full order would exhibit a cyclic
subgroup of the prohibited size in that layer. -/
private theorem lower_layer {B : Type*} [AddCommGroup B] (n : ℕ)
    (hn : ¬ 2 ^ n ∣ Nat.card {b : B // 2 ^ n • b = 0}) {y : B}
    (hy : 2 ^ (n+1) • y = 0) : 2 ^ n • y = 0 := by
  by_contra h
  have horder : addOrderOf y = 2 ^ (n+1) := by
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by positivity) hy ?_
    intro p hp hdiv
    have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
    simpa [he, pow_succ] using h
  let K := (nsmulAddMonoidHom (α := B) (2 ^ n)).ker
  let b : K := ⟨(2 : ℕ) • y, by change (2^n : ℕ) • (2 : ℕ) • y = 0; rwa [← mul_smul, ← pow_succ]⟩
  have h2 : (2 : ℕ) ∣ addOrderOf y := by simp [horder, pow_succ]
  have hb : addOrderOf b = 2 ^ n := by
    rw [← addOrderOf_injective K.subtype Subtype.val_injective b]
    change addOrderOf ((2 : ℕ) • y) = _
    simp [addOrderOf_nsmul_of_dvd (by decide : 2 ≠ 0) h2, horder, pow_succ]
  apply hn
  change 2 ^ n ∣ Nat.card K
  simpa only [hb] using addOrderOf_dvd_natCard b

/-- One layer lost to a kernel of exponent dividing six is harmless. -/
private theorem descend {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hker : ∀ a, f a = 0 → (6 : ℕ) • a = 0) (n : ℕ)
    (hn : ¬ 2 ^ n ∣ Nat.card {b : B // 2 ^ n • b = 0}) :
    ¬ ∃ x : A, x ≠ 0 ∧ 2 • x = 0 ∧ ∀ j : ℕ, ∃ y, 2 ^ j • y = x := by
  rintro ⟨x, hx, hx2, roots⟩
  obtain ⟨y, hy⟩ := roots (n+1)
  have top : (2^(n+1) : ℕ) • ((2 : ℕ) • f y) = 0 := by
    rw [smul_comm (2^(n+1) : ℕ) (2 : ℕ), ← map_nsmul, hy, ← map_nsmul, hx2, map_zero]
  have mid := lower_layer n hn top
  rw [← mul_smul, ← pow_succ] at mid
  have low := lower_layer n hn mid
  have killed := hker (2^n • y) (by rwa [map_nsmul])
  have hthree : (3 : ℕ) • x = 0 := by
    rw [← hy, pow_succ', mul_smul, ← mul_smul]
    exact killed
  rw [show 3 = (2+1 : ℕ) by decide, add_smul, hx2, zero_add, one_smul] at hthree
  exact hx hthree

/-- Restriction on the locally trivial classes, with the degree-one inflation
description of its kernel. Both groups use the registered Sha definition. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let p := E.twoTorsionPolynomial.toPoly
    letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ _
    letI : Fact ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ f : E.tateShafarevich →+ (E.baseChange p.SplittingField).toAffine.tateShafarevich,
      ∀ x, f x = 0 → ∃ (z : cocycles E.galoisRepresentation 1) (a : E.galoisRepresentation),
        π E.galoisRepresentation 1 z = x.val ∧
        ∀ g : Field.absoluteGaloisGroup ℚ, Polynomial.Gal.restrict p (AlgebraicClosure ℚ) g = 1 →
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g = E.galoisRepresentation.ρ g a - a

/-- A single dyadic layer-count obstruction for the base change on which the
two-division cubic splits. The level may depend on the curve. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {y : (E.baseChange K).toAffine.tateShafarevich // 2 ^ n • y = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2.H2 := by
  intro hres hcount E hE
  obtain ⟨f, hf⟩ := hres E
  obtain ⟨n, hn⟩ := hcount E
  refine descend f (fun x hx ↦ ?_) n hn
  obtain ⟨z, a, hz, ha⟩ := hf x hx
  let p := E.twoTorsionPolynomial.toPoly
  let X := E.galoisRepresentation
  letI : Fact ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
  let q : Field.absoluteGaloisGroup ℚ →* p.Gal := Polynomial.Gal.restrict p (AlgebraicClosure ℚ)
  classical
  letI : Fintype q.range := Fintype.ofFinite _
  have hkill := transfer_principal X q.rangeRestrict q.rangeRestrict_surjective z a
    (fun g hg ↦ ha g (congrArg Subtype.val hg))
  obtain ⟨k, hk⟩ := q.range.card_subgroup_dvd_card.trans (cubic_card_dvd E)
  apply Subtype.ext
  change (6 : ℕ) • x.val = 0
  rw [← hz, hk, mul_comm, mul_smul, hkill, smul_zero]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2
