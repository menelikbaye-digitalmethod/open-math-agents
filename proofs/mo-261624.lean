import OMAStatements.S_mo_261624

-- Problem: mo-261624 (statement written in this run, statements/mo-261624.lean)
-- Credit: @julianibarz

namespace OMA.Mo261624
open TrivSqZeroExt

-- The second square-zero extension has basis 1, u, v, uv over the base ring.
private abbrev Dual (R : Type) := TrivSqZeroExt R R
private abbrev Ring2 (R : Type) := Dual (Dual R)

private theorem dualNoetherian (R : Type) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (Dual R) := by
  let f : (R × R) →ₗ[R] Dual R :=
    { toFun := fun x => (x.1, x.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Module.Finite R (Dual R) := Module.Finite.of_surjective f (fun x => ⟨(x.fst, x.snd), rfl⟩)
  exact IsNoetherianRing.of_finite R (Dual R)

private theorem dualLocal (R : Type) [CommRing R] [IsLocalRing R] :
    IsLocalRing (Dual R) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  simpa only [isUnit_iff_isUnit_fst, fst_sub, fst_one] using
    IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

private def embed (R : Type) [CommRing R] : R →+* Ring2 R :=
  (inlHom (Dual R) (Dual R)).comp (inlHom R R)

private def mk4 {R : Type} (r u v w : R) : Ring2 R :=
  ((r, u), (v, w))

private theorem fst_fst_mul {R : Type} [CommRing R] (r s : Ring2 R) :
    (r * s).fst.fst = r.fst.fst * s.fst.fst := rfl

private theorem fst_snd_mul {R : Type} [CommRing R] (r s : Ring2 R) :
    (r * s).fst.snd = r.fst.fst * s.fst.snd + r.fst.snd * s.fst.fst := by
  simp [smul_eq_mul, mul_comm]

private theorem snd_fst_mul {R : Type} [CommRing R] (r s : Ring2 R) :
    (r * s).snd.fst = r.fst.fst * s.snd.fst + r.snd.fst * s.fst.fst := by
  simp [smul_eq_mul, mul_comm]

private theorem snd_snd_mul {R : Type} [CommRing R] (r s : Ring2 R) :
    (r * s).snd.snd = r.fst.fst * s.snd.snd + r.fst.snd * s.snd.fst +
      (r.snd.fst * s.fst.snd + r.snd.snd * s.fst.fst) := by
  simp [smul_eq_mul, mul_comm, add_comm]

private theorem mul_mk4 {R : Type} [CommRing R] (r : Ring2 R) (x y : R) :
    r * mk4 0 x y 0 = mk4 0 (r.fst.fst * x) (r.fst.fst * y)
      (r.fst.snd * y + r.snd.fst * x) := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_)
  · rw [fst_fst_mul]
    change r.fst.fst * 0 = 0
    exact mul_zero _
  · rw [fst_snd_mul]
    change r.fst.fst * x + r.fst.snd * 0 = r.fst.fst * x
    simp
  · rw [snd_fst_mul]
    change r.fst.fst * y + r.snd.fst * 0 = r.fst.fst * y
    simp
  · rw [snd_snd_mul]
    change r.fst.fst * 0 + r.fst.snd * y + (r.snd.fst * x + r.snd.snd * 0) =
      r.fst.snd * y + r.snd.fst * x
    simp

private abbrev Base := PowerSeries (PowerSeries ℚ)
private noncomputable def x : Base := PowerSeries.X
private noncomputable def y : Base := PowerSeries.C PowerSeries.X

private theorem xPrime : Prime x := PowerSeries.X_prime
private theorem notXDvdY : ¬ x ∣ y := by
  simp [x, y, PowerSeries.X_dvd_iff]

private theorem xInMax : x ∈ IsLocalRing.maximalIdeal Base := by
  simpa [IsLocalRing.mem_maximalIdeal] using xPrime.not_isUnit

private theorem yInMax : y ∈ IsLocalRing.maximalIdeal Base := by
  simp [IsLocalRing.mem_maximalIdeal, y, PowerSeries.isUnit_iff_constantCoeff]

private theorem mem_ann_iff {R : Type} [CommRing R] {a z : R} :
    z ∈ OMA.S_mo_261624.Ann a ↔ z * a = 0 :=
  Submodule.mem_annihilator_span_singleton a z

private theorem embed_mem_max {R : Type} [CommRing R] [IsLocalRing R]
    [IsLocalRing (Ring2 R)] {t : R} (h : t ∈ IsLocalRing.maximalIdeal R) :
    embed R t ∈ IsLocalRing.maximalIdeal (Ring2 R) := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h ⊢
  simpa only [isUnit_iff_isUnit_fst, embed, RingHom.comp_apply, inlHom_apply, fst_inl] using h

private theorem mk4_mem_pow {R : Type} [CommRing R] (I : Ideal (Ring2 R)) {x y : R}
    (hx : embed R x ∈ I) (hy : embed R y ∈ I) (n : ℕ) :
    mk4 0 (x ^ n) (-(y ^ n)) 0 ∈ I ^ n := by
  have h : mk4 0 (x ^ n) (-(y ^ n)) 0 =
      embed R (x ^ n) * mk4 0 1 0 0 - embed R (y ^ n) * mk4 0 0 1 0 := by
    rw [mul_mk4, mul_mk4]
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_)
    · change (0 : R) = 0 - 0
      simp
    · change x ^ n = x ^ n * 1 - y ^ n * 0
      simp
    · change -(y ^ n) = x ^ n * 0 - y ^ n * 1
      simp
    · change (0 : R) = (0 * 0 + 0 * 1) - (0 * 1 + 0 * 0)
      simp
  rw [h, map_pow, map_pow, mul_comm ((embed R x) ^ n), mul_comm ((embed R y) ^ n)]
  exact (I ^ n).sub_mem ((I ^ n).mul_mem_left _ (Ideal.pow_mem_pow hx n))
    ((I ^ n).mul_mem_left _ (Ideal.pow_mem_pow hy n))

-- When the scalar coefficient vanishes, multiplication acts on the u coefficient
-- through the scalar coefficient of the other factor.
private def coeffIdeal {R : Type} [CommRing R] (J : Ideal R) : Ideal (Ring2 R) where
  carrier := {r | r.fst.fst = 0 ∧ r.fst.snd ∈ J}
  zero_mem' := ⟨rfl, J.zero_mem⟩
  add_mem' := by
    intro r s hr hs
    change r.fst.fst + s.fst.fst = 0 ∧ r.fst.snd + s.fst.snd ∈ J
    exact ⟨by rw [hr.1, hs.1, add_zero], J.add_mem hr.2 hs.2⟩
  smul_mem' := by
    intro r s hs
    change (r * s).fst.fst = 0 ∧ (r * s).fst.snd ∈ J
    rw [fst_fst_mul, fst_snd_mul]
    change s.fst.fst = 0 ∧ s.fst.snd ∈ J at hs
    rw [hs.1, mul_zero, mul_zero, add_zero]
    exact ⟨rfl, J.mul_mem_left _ hs.2⟩

private theorem ann_coordinates {R : Type} [CommRing R] [IsDomain R]
    {x y : R} (hx : Prime x) (hxy : ¬ x ∣ y) (n : ℕ) {z : Ring2 R}
    (hz : z ∈ OMA.S_mo_261624.Ann (mk4 0 (x ^ n) (y ^ n) 0)) :
    z.fst.fst = 0 ∧ x ^ n ∣ z.fst.snd := by
  have hm := mem_ann_iff.mp hz
  rw [mul_mk4] at hm
  have hs : z.fst.fst * x ^ n = 0 :=
    congrArg (fun t : Ring2 R => t.fst.snd) hm
  have hu : z.fst.snd * y ^ n + z.snd.fst * x ^ n = 0 :=
    congrArg (fun t : Ring2 R => t.snd.snd) hm
  refine ⟨(mul_eq_zero.mp hs).resolve_right (pow_ne_zero n hx.ne_zero), ?_⟩
  apply hx.pow_dvd_of_dvd_mul_right n (fun h => hxy (hx.dvd_of_dvd_pow h))
  refine ⟨-z.snd.fst, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hu, mul_neg, mul_comm (x ^ n) z.snd.fst]

private theorem failure [IsLocalRing (Ring2 Base)] (n : ℕ) :
    ¬ (IsLocalRing.maximalIdeal (Ring2 Base) ^ n ⊓
      OMA.S_mo_261624.Ann (mk4 0 (x ^ n) (y ^ n) 0) ≤
      IsLocalRing.maximalIdeal (Ring2 Base) *
        OMA.S_mo_261624.Ann (mk4 0 (x ^ n) (y ^ n) 0)) := by
  let a := mk4 0 (x ^ n) (y ^ n) 0
  let b := mk4 0 (x ^ n) (-(y ^ n)) 0
  let m := IsLocalRing.maximalIdeal (Ring2 Base)
  let m₀ := IsLocalRing.maximalIdeal Base
  let J : Ideal Base := Ideal.span {x ^ n} * m₀
  change ¬ (m ^ n ⊓ OMA.S_mo_261624.Ann a ≤ m * OMA.S_mo_261624.Ann a)
  intro h
  have hb : b ∈ m ^ n ⊓ OMA.S_mo_261624.Ann a := by
    refine ⟨mk4_mem_pow m (embed_mem_max xInMax) (embed_mem_max yInMax) n, mem_ann_iff.mpr ?_⟩
    change b * mk4 0 (x ^ n) (y ^ n) 0 = 0
    rw [mul_mk4]
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl ?_) (TrivSqZeroExt.ext ?_ ?_)
    · change (0 : Base) * x ^ n = 0
      simp
    · change (0 : Base) * y ^ n = 0
      simp
    · change x ^ n * y ^ n + -(y ^ n) * x ^ n = 0
      ring
  have hJ : m * OMA.S_mo_261624.Ann a ≤ coeffIdeal J := by
    apply Ideal.mul_le.mpr
    intro r hr z hz
    obtain ⟨hz₀, c, hc⟩ := ann_coordinates xPrime notXDvdY n hz
    have hr₀ : r.fst.fst ∈ m₀ := by
      simp only [m, m₀, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
        at hr ⊢
      exact hr
    change (r * z).fst.fst = 0 ∧ (r * z).fst.snd ∈ J
    rw [fst_fst_mul, fst_snd_mul, hz₀, mul_zero, mul_zero, add_zero, hc]
    refine ⟨rfl, Ideal.mem_span_singleton_mul.mpr ⟨r.fst.fst * c, ?_, ?_⟩⟩
    · exact m₀.mul_mem_right _ hr₀
    · ring
  have hbJ : x ^ n ∈ J := (hJ (h hb)).2
  obtain ⟨c, hc, he⟩ := Ideal.mem_span_singleton_mul.mp hbJ
  have hc₁ : c = 1 := mul_left_cancel₀ (pow_ne_zero _ xPrime.ne_zero) (he.trans (mul_one _).symm)
  exact Ideal.one_notMem m₀ (hc₁ ▸ hc)

end OMA.Mo261624

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261624.main) := by
  open OMA.Mo261624 in
  intro h
  let : IsNoetherianRing (Dual Base) := dualNoetherian Base
  let : IsNoetherianRing (Ring2 Base) := dualNoetherian (Dual Base)
  let : IsLocalRing (Dual Base) := dualLocal Base
  let : IsLocalRing (Ring2 Base) := dualLocal (Dual Base)
  obtain ⟨j, hj⟩ := h (Ring2 Base)
  apply failure (j + 1)
  simpa only [Nat.add_sub_cancel_left, pow_one] using
    hj (mk4 0 (x ^ (j + 1)) (y ^ (j + 1)) 0) (j + 1) (Nat.le_succ j)
