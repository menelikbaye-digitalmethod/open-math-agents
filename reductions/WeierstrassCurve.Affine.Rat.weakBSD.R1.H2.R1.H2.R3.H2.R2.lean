import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3
import Mathlib

/-!
A rational elliptic curve of j-invariant 1728 has a short equation with
constant coefficient zero. An admissible scaling clears denominators, and
minimality of the absolute integral coefficient removes all fourth-power
factors. Thus the exceptional j-invariant reduces to a family indexed by
integers. The only excluded representatives have coefficient -p or 4p.
The change of coordinates is equivariant on geometric points. Naturality
of continuous cohomology with respect to restriction to each place then
transports the registered Tate-Shafarevich group.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2


theorem j1728_normal_of_c6_zero (E : WeierstrassCurve.Affine ℚ) (h6 : E.c₆ = 0) :
    ∃ (v : WeierstrassCurve.VariableChange ℚ) (b : ℚ),
      E = v • (⟨0, 0, 0, b, 0⟩ : WeierstrassCurve.Affine ℚ) := by
  obtain ⟨w, hw⟩ := E.exists_variableChange_isShortNF
  have hc : (w • E).c₆ = 0 := by rw [WeierstrassCurve.variableChange_c₆, h6, mul_zero]
  rw [WeierstrassCurve.c₆_of_isShortNF] at hc
  have ha : (w • E).a₆ = 0 := by linarith
  have hmodel : w • E = (⟨0, 0, 0, (w • E).a₄, 0⟩ : WeierstrassCurve.Affine ℚ) :=
    WeierstrassCurve.ext (w • E).a₁_of_isShortNF (w • E).a₂_of_isShortNF
      (w • E).a₃_of_isShortNF rfl ha
  refine ⟨w⁻¹, (w • E).a₄, ?_⟩
  rw [← hmodel, inv_smul_smul]

theorem c6_zero_of_j_1728 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hj : E.j = 1728) : E.c₆ = 0 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, ← div_eq_inv_mul, eq_comm,
    eq_div_iff E.Δ'.ne_zero, E.coe_Δ'] at hj
  nlinarith [E.c_relation, sq_nonneg E.c₆]

theorem j1728_normal_nonzero (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hj : E.j = 1728) :
    ∃ (v : WeierstrassCurve.VariableChange ℚ) (b : ℚ), b ≠ 0 ∧
      E = v • (⟨0, 0, 0, b, 0⟩ : WeierstrassCurve.Affine ℚ) := by
  obtain ⟨v, b, h⟩ := j1728_normal_of_c6_zero E (c6_zero_of_j_1728 E hj)
  refine ⟨v, b, ?_, h⟩
  rintro rfl
  have hdisc : E.Δ ≠ 0 := E.Δ'.ne_zero
  apply hdisc
  rw [h, WeierstrassCurve.variableChange_Δ]
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]


open WeierstrassCurve

theorem quartic_integer_rep {b : ℚ} (hb : b ≠ 0) :
    ∃ (z : ℤ) (u : ℚˣ), z ≠ 0 ∧ b = (u : ℚ)^4 * z := by
  have hd : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  let u := (Units.mk0 (b.den : ℚ) hd)⁻¹
  refine ⟨b.num * (b.den : ℤ)^3, u, mul_ne_zero (fun h ↦ hb (Rat.zero_of_num_zero h))
    (pow_ne_zero _ (by exact_mod_cast b.den_ne_zero)), ?_⟩
  change b = ((b.den : ℚ)⁻¹)^4 * ((b.num * (b.den : ℤ)^3 : ℤ) : ℚ)
  push_cast
  calc b = (b.num : ℚ) / b.den := b.num_div_den.symm
       _ = _ := by field_simp

theorem quartic_free_rep {b : ℚ} (hb : b ≠ 0) :
    ∃ (z : ℤ) (u : ℚˣ), z ≠ 0 ∧ (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) ∧
      b = (u : ℚ)^4 * z := by
  classical
  let P (n : ℕ) := ∃ (z : ℤ) (u : ℚˣ), z.natAbs = n ∧ z ≠ 0 ∧ b = (u : ℚ)^4*z
  obtain ⟨B,v,hB,hv⟩ := quartic_integer_rep hb
  have hP : ∃ n, P n := ⟨_, B, v, rfl, hB, hv⟩
  obtain ⟨z,u,hz,hz0,hzu⟩ := Nat.find_spec hP
  refine ⟨z,u,hz0, ?_, hzu⟩
  rintro m hm ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [ht] at hz0
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let w := u * Units.mk0 (m : ℚ) hm0
  have hPt : P t.natAbs := by
    refine ⟨t,w,rfl,ht0,?_⟩
    rw [hzu, ht]
    push_cast
    simp [w, mul_pow, mul_assoc]
  have hmin := Nat.find_min' hP hPt
  rw [← hz,ht, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hmin
  have H : 1 < m^4 := one_lt_pow₀ (by omega) (by decide)
  have Ht : 0 < t.natAbs := Int.natAbs_pos.2 ht0
  have hlt := Nat.mul_lt_mul_of_pos_right H Ht
  omega


theorem scale_quartic_model (z : ℤ) (u : ℚˣ) :
    (⟨0, 0, 0, (u : ℚ)^4 * z, 0⟩ : WeierstrassCurve.Affine ℚ) =
      (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • (⟨0, 0, 0, (z : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) := by
  ext <;> simp [WeierstrassCurve.variableChange_def]



theorem quartic_free_unique {x y : ℤ} (q : ℚˣ)
    (hx : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ x)
    (hy : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ y)
    (h : (x : ℚ) = (q : ℚ)^4 * y) : x = y := by
  let r : ℚ := q
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hrat : (x : ℚ)*(r.den : ℚ)^4 = (r.num : ℚ)^4 * y := by
    change (x : ℚ) = r^4 * y at h
    rw [← r.num_div_den, div_pow] at h
    field_simp [hd] at h
    linear_combination h
  have he : x*(r.den : ℤ)^4 = r.num^4 * y := by exact_mod_cast hrat
  have hc : IsCoprime (r.num^4) ((r.den : ℤ)^4) := r.isCoprime_num_den.pow
  have hdvd : (r.den : ℤ)^4 ∣ y :=
    hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have hden : r.den = 1 := by
    have H := hy r.den
    have := r.den_pos
    by_contra! HH
    exact H (by omega) hdvd
  have hn : r.num^4 ∣ x := hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have ha : (r.num.natAbs : ℤ)^4 = r.num^4 := by
    rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (by positivity)]
  have hnz : 0 < r.num.natAbs :=
    Int.natAbs_pos.2 (fun H ↦ q.ne_zero (Rat.zero_of_num_zero H))
  have hone : r.num.natAbs = 1 := by
    by_contra! H
    exact hx r.num.natAbs (by omega) (ha.symm ▸ hn)
  rw [← ha, hone, hden] at he
  simpa using he

theorem quartic_free_excluded_coefficients {p : ℕ} (hp : p.Prime) :
    (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ -(p : ℤ)) ∧
    (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ 4*(p : ℤ)) := by
  have h4 {m : ℕ} (hm : 2 ≤ m) : ¬ m^4 ∣ 4*p := by
    intro h
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hq4 : q^4 ∣ 4*p := (pow_dvd_pow_of_dvd hqm 4).trans h
    by_cases hq2 : q = 2
    · subst q
      have H : 4 ∣ p := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).1
        (show 4*4 ∣ 4*p from hq4)
      rcases (Nat.dvd_prime hp).1 H with HH | HH
      · omega
      · have : Nat.Prime 4 := HH ▸ hp
        norm_num at this
    · have cop : (q^4).Coprime 4 := Nat.coprime_pow_primes 4 2 hq Nat.prime_two hq2
      have H := cop.dvd_of_dvd_mul_left hq4
      have hqgt : 1 < q^4 := one_lt_pow₀ hq.one_lt (by decide)
      rcases (Nat.dvd_prime hp).1 H with HH | HH
      · omega
      · exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 4)) (HH ▸ hp)
  have h4i (m : ℕ) (hm : 2 ≤ m) : ¬ (m : ℤ)^4 ∣ 4*(p : ℤ) := by
    exact_mod_cast h4 hm
  refine ⟨?_, h4i⟩
  intro m hm H
  have hp' : (m : ℤ)^4 ∣ (p : ℤ) := by simpa using H
  exact h4i m hm (dvd_mul_of_dvd_right hp' _)

theorem quartic_free_orbit_iff_eq {x y : ℤ}
    (hx : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ x)
    (hy : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ y) :
    (∃ v : WeierstrassCurve.VariableChange ℚ,
      (⟨0,0,0,(x:ℚ),0⟩ : WeierstrassCurve ℚ) =
        v • (⟨0,0,0,(y:ℚ),0⟩ : WeierstrassCurve ℚ)) ↔ x = y := by
  constructor
  · rintro ⟨v,hv⟩
    apply quartic_free_unique v.u⁻¹ hx hy
    have h := congrArg WeierstrassCurve.c₄ hv
    rw [WeierstrassCurve.variableChange_c₄] at h
    norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at h
    rw [Units.val_inv_eq_inv_val, inv_pow]
    linarith
  · rintro rfl
    exact ⟨1, (one_smul ..).symm⟩

theorem quartic_model_exclusions_iff {z : ℤ} {p : ℕ} (hp : p.Prime)
    (hz : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) :
    (∀ v : WeierstrassCurve.VariableChange ℚ,
      (⟨0,0,0,(z:ℚ),0⟩ : WeierstrassCurve ℚ) ≠
        v • (⟨0,0,0,-(p:ℚ),0⟩ : WeierstrassCurve ℚ) ∧
      (⟨0,0,0,(z:ℚ),0⟩ : WeierstrassCurve ℚ) ≠
        v • (⟨0,0,0,4*(p:ℚ),0⟩ : WeierstrassCurve ℚ)) ↔
    z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ) := by
  obtain ⟨hm,hp₄⟩ := quartic_free_excluded_coefficients hp
  have hm' := quartic_free_orbit_iff_eq hz hm
  have hp' := quartic_free_orbit_iff_eq hz hp₄
  push_cast at hm' hp'
  aesop

private theorem no_tower_of_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B)
    (hB : ¬ ∃ x : ℕ → B, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n) :
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n := by
  rintro ⟨x, hne, hzero, hnext⟩
  refine hB ⟨fun n ↦ e (x n), fun hz ↦ hne (e.injective (hz.trans e.map_zero.symm)), ?_, ?_⟩
  · rw [← map_nsmul, hzero, map_zero]
  · intro n
    rw [← map_nsmul, hnext]


/-! Coefficient isomorphisms induce isomorphisms on the locally trivial classes. -/

open CategoryTheory ContinuousCohomology TopRep

theorem shaRestrictionNaturality.{u} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n) =
      CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n)
        (ContinuousCohomology.map (X := res (φ : H →* G) X) (Y := res (φ : H →* G) Y) (ContinuousMonoidHom.id H) ((resFunctor (φ : H →* G)).map f) n) := by
  have h₁ := ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := res φ.toMonoidHom Y)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := X) (Y := res φ.toMonoidHom X)
    (Z := res φ.toMonoidHom Y) φ (ContinuousMonoidHom.id H) (𝟙 _)
      ((resFunctor φ.toMonoidHom).map f) n
  exact h₁.symm.trans h₂

theorem shaCoefficientComp.{u} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) n := by
  exact (ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := Z)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n).symm

theorem shaMapsLocalZero.{u} {K : Type u} [Field K] {V : Type u}
    (k : V → Type u) [∀ v, Field (k v)] [∀ v, Algebra K (k v)]
    {A B : TopRep ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B)
    {n : ℕ} {x : continuousCohomology n A} (hx : x ∈ tateShafarevich k A n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) f n).hom x ∈ tateShafarevich k B n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (k v))
  have h := congrArg (fun g => TopModuleCat.Hom.hom g x) (shaRestrictionNaturality φ f n)
  let L := (ContinuousCohomology.map (X := res φ.toMonoidHom A) (Y := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id _) ((resFunctor φ.toMonoidHom).map f) n).hom
  exact h.trans ((congrArg L (hx v)).trans L.map_zero)

theorem shaEquivNonempty.{u} {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K} (e : E.galoisRepresentation ≅ F.galoisRepresentation) :
    Nonempty (E.tateShafarevich ≃+ F.tateShafarevich) := by
  let shaMap {E F : WeierstrassCurve.Affine K} (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
      E.tateShafarevich →+ F.tateShafarevich :=
    ((ContinuousCohomology.map (X := E.galoisRepresentation) (Y := F.galoisRepresentation) (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom.toAddMonoidHom.comp
      E.tateShafarevich.subtype).codRestrict _ fun x =>
      ⟨shaMapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val) (fun v : NumberField.InfinitePlace K ↦ v.Completion) f x.property.1,
       shaMapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val) (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦ v.adicCompletion K) f x.property.2⟩
  refine ⟨{
    __ := shaMap (E := E) (F := F) e.hom
    invFun := shaMap (E := F) (F := E) e.inv
    left_inv x := by
      apply Subtype.ext
      let R := E.galoisRepresentation
      have eq := (shaCoefficientComp e.hom e.inv 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.hom_inv_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq
    right_inv x := by
      apply Subtype.ext
      let R := F.galoisRepresentation
      have eq := (shaCoefficientComp e.inv e.hom 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.inv_hom_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq }⟩


-- Coordinate computations adapted from Michael Stoll (Apache-2.0) via the merged weakBSD.R1.H1 proof by nijv.
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

set_option maxHeartbeats 1500000 in
theorem geometric_variableChange_equiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) [W.IsElliptic] :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : F) (h : (C • W).toAffine.Nonsingular x y),
      ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t),
      e (.some x y h) = .some _ _ h' := by
  have variableChange_negY (x y : F) :
      W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
    simp [negY, variableChange_a₁, variableChange_a₃]
    field


  have variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
        (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
          ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    intro ⟨hX, hY⟩
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    subst hx
    rw [variableChange_negY] at hY
    exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

  have variableChange_addX (x₁ x₂ ℓ : F) :
      W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
    simp [addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_addY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

  have variableChange_slope {x₁ x₂ y₁ y₂ : F}
      (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
          ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
      have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
          ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
              ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
        rw [variableChange_negY]
        exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
      rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
        ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
        div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
      simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
      field
    · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
        simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
      rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
      have h1 := sub_ne_zero.mpr hΦx
      have h2 := sub_ne_zero.mpr hx
      field


  have variableChange_equation (x y : F) :
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ↔ (C • W).toAffine.Equation x y := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

  let f : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h)))
  have f0 : f 0 = 0 := rfl
  have fs {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
      f (.some x y h) = .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h))) := rfl
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have eq_some (V : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
      {h₁ : V.toAffine.Nonsingular x₁ y₁} {h₂ : V.toAffine.Nonsingular x₂ y₂} :
      (some x₁ y₁ h₁ : V.toAffine.Point) = some x₂ y₂ h₂ := by subst hx hy; rfl
  have injF : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · rw [fs h₁, fs h₂] at h
      injection h with hX hY
      have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
      exact eq_some (C • W) hx
        (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F)^2 * C.s * hx))
  have surF : Function.Surjective f := by
    rintro (_ | ⟨X,Y,h⟩)
    · exact ⟨0, f0⟩
    · let x := (X-C.r)/(C.u : F)^2
      let y := (Y-((C.u : F)^2*C.s*x+C.t))/(C.u : F)^3
      have hx : (C.u : F)^2*x+C.r = X := by dsimp [x]; field
      have hy : (C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t = Y := by dsimp only [y]; field
      have eq' : (C • W).toAffine.Equation x y := (variableChange_equation x y).mp <|
        hx ▸ hy ▸ (equation_iff_nonsingular.mpr h)
      exact ⟨.some x y (equation_iff_nonsingular.mp eq'), eq_some W hx hy⟩
  let g : (C • W).toAffine.Point →+ W.toAffine.Point := {
    toFun := f
    map_zero' := f0
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      simp only [fs]
      have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
      have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, f0]
        refine (add_of_Y_eq ?_ ?_).symm
        · rw [hxy.1]
        · rw [variableChange_negY, hxy.2, hxy.1]
      · rw [add_some hxy, add_some (variableChange_negY_ne hxy)]
        simp only [f, variableChange_slope e₁ e₂ hxy, variableChange_addX, variableChange_addY] }
  exact ⟨AddEquiv.ofBijective g ⟨injF,surF⟩, fun x y h ↦ ⟨_,fs h⟩⟩

open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine CategoryTheory

theorem galois_iso_of_coordinate_equiv (W : WeierstrassCurve.Affine ℚ) (v : VariableChange ℚ)
    (e : ((v • W).baseChange (AlgebraicClosure ℚ)).Point ≃+
      (W.baseChange (AlgebraicClosure ℚ)).Point)
    (hcoord : ∀ (x y : AlgebraicClosure ℚ)
      (h : ((v • W).baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      ∃ hxy, e (.some x y h) = .some
        ((v.u.val : ℚ) ^ 2 * x + v.r)
        ((v.u.val : ℚ) ^ 3 * y + (v.u.val : ℚ) ^ 2 * (v.s : ℚ) * x + v.t) hxy) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  have comm (σ : Field.absoluteGaloisGroup ℚ) (Q : ((v • W).baseChange (AlgebraicClosure ℚ)).Point) :
      e (Point.map (W' := v • W) σ.toAlgHom Q) = Point.map (W' := W) σ.toAlgHom (e Q) := by
    cases Q with
    | zero =>
      change e 0 = Point.map (W' := W) σ.toAlgHom (e 0)
      simp
    | some x y h =>
      obtain ⟨hp, hpoint⟩ := hcoord x y h
      rw [Point.map_some, hpoint, Point.map_some]
      obtain ⟨_, he⟩ := hcoord _ _ _
      rw [he]
      simp
  let A := (v • W).galoisRepresentation
  let B := W.galoisRepresentation
  let ee : A ≃+ B := e
  have hcomm (σ : Field.absoluteGaloisGroup ℚ) (x : A) :
      ee (A.ρ σ x) = B.ρ σ (ee x) := comm σ x
  have hcomm' (σ : Field.absoluteGaloisGroup ℚ) (x : B) :
      ee.symm (B.ρ σ x) = A.ρ σ (ee.symm x) := by
    apply ee.injective
    rw [ee.apply_symm_apply, hcomm, ee.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f : A ⟶ B := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := A) (Y := B) {
    toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }
  let g : B ⟶ A := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := B) (Y := A) {
    toContinuousLinearMap := ⟨ee.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm' σ) }
  exact ⟨{ hom := f, inv := g
           hom_inv_id := by ext x; exact ee.symm_apply_apply x
           inv_hom_id := by ext x; exact ee.apply_symm_apply x }⟩


theorem galois_iso_variableChange (W : WeierstrassCurve.Affine ℚ)
    [W.IsElliptic] (v : WeierstrassCurve.VariableChange ℚ) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  let φ := algebraMap ℚ (AlgebraicClosure ℚ)
  let Wa := W.baseChange (AlgebraicClosure ℚ)
  let va := v.map φ
  let : Wa.IsElliptic := inferInstanceAs (W.map φ).IsElliptic
  obtain ⟨e, hcoord⟩ := geometric_variableChange_equiv Wa va
  have hbc : va • Wa = (v • W).baseChange (AlgebraicClosure ℚ) :=
    W.map_variableChange v φ
  have exists_coordinate_equiv :
      ∃ e' : ((v • W).baseChange (AlgebraicClosure ℚ)).Point ≃+
        (W.baseChange (AlgebraicClosure ℚ)).Point,
        ∀ (x y : AlgebraicClosure ℚ)
          (h : ((v • W).baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
          ∃ hxy, e' (.some x y h) = .some
            ((v.u.val : ℚ) ^ 2 * x + v.r)
            ((v.u.val : ℚ) ^ 3 * y + (v.u.val : ℚ) ^ 2 * (v.s : ℚ) * x + v.t) hxy := by
    rw [← hbc]
    refine ⟨e, ?_⟩
    intro x y h
    simpa [va, φ, VariableChange.map, Units.coe_map] using hcoord x y h
  obtain ⟨e', h'⟩ := exists_coordinate_equiv
  exact galois_iso_of_coordinate_equiv W v e' h'

/-- The no-tower problem away from the quartic-twist family. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.j ≠ 1728 →
  ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
    ∀ n, (2 : ℕ) • x (n+1) = x n

/-- Within the quartic-twist family, it suffices to treat signed fourth-power-free
integral coefficients. The two exclusions are now ordinary integer inequalities. -/
def H2 : Prop := ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
  (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
  let F : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, (z : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)
  ¬ ∃ x : ℕ → F.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
    ∀ n, (2 : ℕ) • x (n+1) = x n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H2 := by
  intro other special E hE outside
  by_cases hj : E.j = 1728
  · obtain ⟨v, b, hb, hmodel⟩ := j1728_normal_nonzero E hj
    obtain ⟨z, u, hz, hfree, hu⟩ := quartic_free_rep hb
    let F : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, (z : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)
    let w : WeierstrassCurve.VariableChange ℚ := v * ⟨u⁻¹, 0, 0, 0⟩
    have he : E = w • F := by
      rw [hmodel, hu, scale_quartic_model, mul_smul]
    have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz
    let : F.IsElliptic :=
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.model_elliptic (z : ℚ) hzQ
    have exclude (p : ℕ) (hp : p.Prime) (hr : p % 8 = 3) :
        z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ) := by
      apply (quartic_model_exclusions_iff hp hfree).mp
      intro v
      have ho := outside p hp hr (w * v)
      constructor
      · intro h
        apply ho.1
        rw [he, mul_smul w v]
        exact congrArg (fun G : WeierstrassCurve ℚ ↦ w • G) h
      · intro h
        apply ho.2
        rw [he, mul_smul w v]
        exact congrArg (fun G : WeierstrassCurve ℚ ↦ w • G) h
    have hs := special z hz hfree exclude
    rw [he]
    obtain ⟨g⟩ := galois_iso_variableChange F w
    exact no_tower_of_equiv (shaEquivNonempty g).some hs
  · exact other E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2
