import OMAStatements.S_mo_431691
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.S_mo_431691

open Projectivization

variable {D : Type*} [DivisionRing D]

private theorem affine_injective : Function.Injective (affine (D := D)) := by
  intro r s h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' D _ _ _ _).mp h
  have h₁ : a * s = r := congrArg Prod.fst ha
  have h₂ : a * (1 : D) = 1 := congrArg Prod.snd ha
  simpa [show a = 1 by simpa using h₂] using h₁.symm

private theorem affine_ne_infinity (r : D) : affine r ≠ infinity D := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' D _ _ _ _).mp h
  have h₂ : a * (0 : D) = 1 := congrArg Prod.snd ha
  simp at h₂

private theorem point_cases (p : Line D) :
    p = infinity D ∨ ∃ r : D, p = affine r := by
  induction p using Projectivization.ind with
  | h v hv =>
    rcases v with ⟨a, b⟩
    by_cases hb : b = 0
    · subst b
      exact Or.inl ((mk_eq_mk_iff' D _ _ _ _).mpr ⟨a, by
        ext <;> simp [Prod.smul_mk, smul_eq_mul]⟩)
    · exact Or.inr ⟨b⁻¹ * a, (mk_eq_mk_iff' D _ _ _ _).mpr ⟨b, by
        ext <;> simp [Prod.smul_mk, smul_eq_mul, hb]⟩⟩

private theorem smul_injective (g : LinearGroup D) : Function.Injective (g • · : Line D → Line D) :=
  fun _ _ h => by simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h

private theorem smul_eq_mk_iff (g : LinearGroup D) (a b : D × D) (ha : a ≠ 0) (hb : b ≠ 0) :
    g • mk D a ha = mk D b hb ↔ ∃ c : Dˣ, g a = c • b := by
  rw [Projectivization.smul_mk, mk_eq_mk_iff]
  simp only [LinearEquiv.smul_def, eq_comm]

private theorem equiv_coordinates (g : LinearGroup D) (v : D × D) :
    g v = v.1 • g (1, 0) + v.2 • g (0, 1) := by
  have h : v.1 • ((1, 0) : D × D) + v.2 • ((0, 1) : D × D) = v := by
    ext <;> simp [Prod.smul_mk, smul_eq_mul]
  simpa only [map_add, map_smul] using (congrArg g h).symm

private def diagonal (a b : Dˣ) : LinearGroup D :=
  (a.mulRightLinearEquiv D).prodCongr (b.mulRightLinearEquiv D)

private theorem diagonal_infinity (a b : Dˣ) : diagonal a b • infinity D = infinity D := by
  apply (smul_eq_mk_iff _ _ _ _ _).mpr
  exact ⟨a, by simp [diagonal, Units.smul_def, Prod.smul_mk, smul_eq_mul]⟩

private theorem diagonal_affine (a b : Dˣ) (r : D) :
    diagonal a b • affine r = affine ((↑b⁻¹ : D) * r * ↑a) := by
  apply (smul_eq_mk_iff _ _ _ _ _).mpr
  refine ⟨b, ?_⟩
  simp [diagonal, Units.smul_def, Prod.smul_mk, smul_eq_mul, ← mul_assoc]

private theorem diagonal_zero (a b : Dˣ) : diagonal a b • affine (0 : D) = affine (0 : D) := by
  simp [diagonal_affine]

private theorem normalize (f : Frame D) : ∃ g : LinearGroup D, Normalizes g f := by
  have transitive := Projectivization.linearEquiv_is_two_pretransitive D (D × D)
  rw [MulAction.is_two_pretransitive_iff] at transitive
  obtain ⟨g, gw, gx⟩ := transitive f.wx (affine_ne_infinity (D := D) 0).symm
  rcases point_cases (g • f.y) with hy | ⟨r, hr⟩
  · exact (f.wy (smul_injective g (gw.trans hy.symm))).elim
  have hr₀ : r ≠ 0 := by
    intro hz
    exact f.xy (smul_injective g (gx.trans (hr.trans (congrArg affine hz)).symm))
  let a := (Units.mk0 r hr₀)⁻¹
  refine ⟨diagonal a 1 * g, ?_, ?_, ?_⟩
  · rw [mul_smul, gw, diagonal_infinity]
  · rw [mul_smul, gx, diagonal_zero]
  · rw [mul_smul, hr, diagonal_affine]
    simp [a, hr₀]

private theorem stabilizer_diagonal (g : frameStabilizer D) :
    ∃ a : Dˣ, (g : LinearGroup D) = diagonal a a := by
  let h : LinearGroup D := g
  obtain ⟨hw, hx, hy⟩ := g.property
  obtain ⟨a, ha⟩ := (smul_eq_mk_iff h (1, 0) (1, 0) (by simp) (by simp)).mp hw
  obtain ⟨b, hb⟩ := (smul_eq_mk_iff h (0, 1) (0, 1) (by simp) (by simp)).mp hx
  obtain ⟨c, hc⟩ := (smul_eq_mk_iff h (1, 1) (1, 1) (by simp) (by simp)).mp hy
  have he : ((a : D), (b : D)) = ((c : D), (c : D)) := by
    calc
      _ = h (1, 1) := by simp [equiv_coordinates h (1, 1), ha, hb, Units.smul_def,
        Prod.smul_mk, smul_eq_mul]
      _ = _ := by simpa [Units.smul_def, Prod.smul_mk, smul_eq_mul] using hc
  have hab : a = b := Units.ext ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
  subst b
  refine ⟨a, ?_⟩
  change h = diagonal a a
  ext v : 1
  rw [equiv_coordinates h v, ha, hb]
  simp [diagonal, Units.smul_def, Prod.smul_mk, smul_eq_mul]

private theorem common_diagonal_mem (a : Dˣ) : diagonal a a ∈ frameStabilizer D := by
  refine ⟨diagonal_infinity a a, diagonal_zero a a, ?_⟩
  simp [diagonal_affine]

private theorem value_eq_iff {p q : Line D} :
    value p = value q ↔ ∃ g : frameStabilizer D, (g : LinearGroup D) • p = q := by
  constructor
  · intro hpq
    obtain ⟨g, hg⟩ := Quotient.exact' hpq
    exact ⟨g⁻¹, by change g⁻¹ • p = q; rw [← hg, inv_smul_smul]⟩
  · rintro ⟨g, hg⟩
    apply Quotient.sound'
    change ∃ h : frameStabilizer D, h • q = p
    change g • p = q at hg
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

private theorem affine_conjugacy (r s : D) :
    value (affine r) = value (affine s) ↔ ∃ a : Dˣ, s = (↑a⁻¹ : D) * r * ↑a := by
  rw [value_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := stabilizer_diagonal g
    rw [ha, diagonal_affine] at hg
    exact ⟨a, (affine_injective hg).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨diagonal a a, common_diagonal_mem a⟩, diagonal_affine a a r⟩

private theorem infinity_distinct (r : D) : value (infinity D) ≠ value (affine r) := by
  intro h
  obtain ⟨g, hg⟩ := value_eq_iff.mp h
  exact affine_ne_infinity r (hg.symm.trans g.property.1)

private theorem inverse_maps (g : LinearGroup D) {p q : Line D} (h : g • p = q) :
    g⁻¹ • q = p := by rw [← h, inv_smul_smul]

private theorem normalizes_unique_value {f : Frame D} {g h : LinearGroup D}
    (hg : Normalizes g f) (hh : Normalizes h f) (z : Line D) :
    value (g • z) = value (h • z) := by
  obtain ⟨gw, gx, gy⟩ := hg
  obtain ⟨hw, hx, hy⟩ := hh
  let k : frameStabilizer D := ⟨h * g⁻¹,
    ⟨by rw [mul_smul, inverse_maps g gw, hw],
      by rw [mul_smul, inverse_maps g gx, hx],
      by rw [mul_smul, inverse_maps g gy, hy]⟩⟩
  exact value_eq_iff.mpr ⟨k, by simp [k, mul_smul]⟩

private theorem classify {cr : Frame D → Line D → Value D} (hcr : IsCrossRatio cr)
    (f f' : Frame D) (z z' : Line D) :
    cr f z = cr f' z' ↔ SameOrbit f f' z z' := by
  obtain ⟨g, hg⟩ := normalize f
  obtain ⟨g', hg'⟩ := normalize f'
  constructor
  · rw [hcr f z g hg, hcr f' z' g' hg', value_eq_iff]
    rintro ⟨k, hk⟩
    refine ⟨g'⁻¹ * (k : LinearGroup D) * g, ?_, ?_, ?_, ?_⟩
    · rw [mul_smul, hg.1, mul_smul, k.property.1, inverse_maps g' hg'.1]
    · rw [mul_smul, hg.2.1, mul_smul, k.property.2.1, inverse_maps g' hg'.2.1]
    · rw [mul_smul, hg.2.2, mul_smul, k.property.2.2, inverse_maps g' hg'.2.2]
    · rw [mul_smul, mul_smul, hk, inv_smul_smul]
  · rintro ⟨k, kw, kx, ky, kz⟩
    have h : Normalizes (g' * k) f :=
      ⟨by rw [mul_smul, kw, hg'.1], by rw [mul_smul, kx, hg'.2.1],
        by rw [mul_smul, ky, hg'.2.2]⟩
    rw [hcr f z _ h, hcr f' z' _ hg', mul_smul, kz]


private def swapCoordinates : LinearGroup D := LinearEquiv.prodComm D D D

private theorem swap_infinity : (swapCoordinates : LinearGroup D) • infinity D = affine (0 : D) :=
  (smul_eq_mk_iff _ _ _ _ _).mpr ⟨1, by simp [swapCoordinates]⟩

private theorem swap_affine_zero : (swapCoordinates : LinearGroup D) • affine (0 : D) = infinity D :=
  (smul_eq_mk_iff _ _ _ _ _).mpr ⟨1, by simp [swapCoordinates]⟩

private theorem swap_affine {r : D} (hr : r ≠ 0) :
    (swapCoordinates : LinearGroup D) • affine r = affine r⁻¹ := by
  apply (smul_eq_mk_iff _ _ _ _ _).mpr
  exact ⟨Units.mk0 r hr, by simp [swapCoordinates, Units.smul_def, Prod.smul_mk, smul_eq_mul, hr]⟩

private def complement : LinearGroup D where
  toFun p := (p.2 - p.1, p.2)
  invFun p := (p.2 - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    apply Prod.ext
    · change p.2 + q.2 - (p.1 + q.1) = (p.2 - p.1) + (q.2 - q.1)
      abel
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · change a * p.2 - a * p.1 = a * (p.2 - p.1)
      rw [mul_sub]
    · rfl

private theorem complement_infinity : (complement : LinearGroup D) • infinity D = infinity D := by
  apply (smul_eq_mk_iff _ _ _ _ _).mpr
  exact ⟨-1, by simp [complement, Units.smul_def, Prod.smul_mk, smul_eq_mul]⟩

private theorem complement_affine (r : D) : (complement : LinearGroup D) • affine r = affine (1 - r) :=
  (smul_eq_mk_iff _ _ _ _ _).mpr ⟨1, by simp [complement]⟩

private theorem adjacent_swaps {cr : Frame D → Line D → Value D} (hcr : IsCrossRatio cr)
    (f : Frame D) (z : Line D) (g : LinearGroup D) (r : D) (hg : Normalizes g f)
    (hr : g • z = affine r) (hw : z ≠ f.w) (hx : z ≠ f.x) (_hy : z ≠ f.y) :
    cr ⟨f.x, f.w, f.y, f.wx.symm, f.xy, f.wy⟩ z = value (affine r⁻¹) ∧
    cr ⟨f.w, f.y, f.x, f.wy, f.wx, f.xy.symm⟩ z = value (affine (1 - r)) ∧
    cr ⟨f.w, f.x, z, f.wx, hw.symm, hx.symm⟩ f.y = value (affine r⁻¹) := by
  have hr₀ : r ≠ 0 := by
    intro h
    exact hx (smul_injective g ((hr.trans (congrArg affine h)).trans hg.2.1.symm))
  let a : Dˣ := (Units.mk0 r hr₀)⁻¹
  refine ⟨?_, ?_, ?_⟩
  · have hn : Normalizes (swapCoordinates * g) ⟨f.x, f.w, f.y, f.wx.symm, f.xy, f.wy⟩ :=
      ⟨by rw [mul_smul, hg.2.1, swap_affine_zero],
        by rw [mul_smul, hg.1, swap_infinity],
        by rw [mul_smul, hg.2.2, swap_affine one_ne_zero, inv_one]⟩
    rw [hcr _ _ _ hn, mul_smul, hr, swap_affine hr₀]
  · have hn : Normalizes (complement * g) ⟨f.w, f.y, f.x, f.wy, f.wx, f.xy.symm⟩ :=
      ⟨by rw [mul_smul, hg.1, complement_infinity],
        by rw [mul_smul, hg.2.2, complement_affine, sub_self],
        by rw [mul_smul, hg.2.1, complement_affine, sub_zero]⟩
    rw [hcr _ _ _ hn, mul_smul, hr, complement_affine]
  · have hn : Normalizes (diagonal a 1 * g) ⟨f.w, f.x, z, f.wx, hw.symm, hx.symm⟩ :=
      ⟨by rw [mul_smul, hg.1, diagonal_infinity],
        by rw [mul_smul, hg.2.1, diagonal_zero],
        by rw [mul_smul, hr, diagonal_affine]; simp [a, hr₀]⟩
    rw [hcr _ _ _ hn, mul_smul, hg.2.2, diagonal_affine]
    simp [a]

private theorem bracket_map {F : Type*} [Field F] (g : LinearGroup F) (a b : F × F) :
    bracket (g a) (g b) = bracket (g (1, 0)) (g (0, 1)) * bracket a b := by
  rw [equiv_coordinates g a, equiv_coordinates g b]
  simp only [bracket, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem smul_rep {g : LinearGroup D} {p : Line D} {v : D × D} (hv : v ≠ 0)
    (h : g • p = mk D v hv) : ∃ c : Dˣ, g p.rep = c • v := by
  apply (smul_eq_mk_iff g p.rep v p.rep_nonzero hv).mp
  rwa [mk_rep]

private theorem classical_formula {F : Type*} [Field F] (cr : Frame F → Line F → Value F)
    (hcr : IsCrossRatio cr) (f : Frame F) (z : Line F) (hwz : z ≠ f.w) :
    bracket f.x.rep f.y.rep * bracket f.w.rep z.rep ≠ 0 ∧
    cr f z = value (affine
      ((bracket f.w.rep f.y.rep * bracket f.x.rep z.rep) /
        (bracket f.x.rep f.y.rep * bracket f.w.rep z.rep))) := by
  obtain ⟨g, hg⟩ := normalize f
  obtain ⟨r, hr⟩ : ∃ r : F, g • z = affine r := by
    rcases point_cases (g • z) with h | h
    · exact (hwz (smul_injective g (h.trans hg.1.symm))).elim
    · exact h
  obtain ⟨a, ha⟩ := smul_rep (v := (1, 0)) (by simp) hg.1
  obtain ⟨b, hb⟩ := smul_rep (v := (0, 1)) (by simp) hg.2.1
  obtain ⟨c, hc⟩ := smul_rep (v := (1, 1)) (by simp) hg.2.2
  obtain ⟨d, hd⟩ := smul_rep (v := (r, 1)) (by simp) hr
  let k := bracket (g (1, 0)) (g (0, 1))
  have hmap (p q : Line F) : bracket (g p.rep) (g q.rep) = k * bracket p.rep q.rep :=
    bracket_map g p.rep q.rep
  have hxy : k * bracket f.x.rep f.y.rep = -((b : F) * ↑c) := by
    rw [← hmap, hb, hc]
    simp [bracket, Units.smul_def, Prod.smul_mk, smul_eq_mul]
  have hw : k * bracket f.w.rep z.rep = (a : F) * ↑d := by
    rw [← hmap, ha, hd]
    simp [bracket, Units.smul_def, Prod.smul_mk, smul_eq_mul]
  have hwy : k * bracket f.w.rep f.y.rep = (a : F) * ↑c := by
    rw [← hmap, ha, hc]
    simp [bracket, Units.smul_def, Prod.smul_mk, smul_eq_mul]
  have hxz : k * bracket f.x.rep z.rep = -((b : F) * (↑d * r)) := by
    rw [← hmap, hb, hd]
    simp [bracket, Units.smul_def, Prod.smul_mk, smul_eq_mul]
  have h₁ : k * bracket f.x.rep f.y.rep ≠ 0 := by
    rw [hxy]
    exact neg_ne_zero.mpr (mul_ne_zero b.ne_zero c.ne_zero)
  have h₂ : k * bracket f.w.rep z.rep ≠ 0 := by
    rw [hw]
    exact mul_ne_zero a.ne_zero d.ne_zero
  have hden : bracket f.x.rep f.y.rep * bracket f.w.rep z.rep ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
  refine ⟨hden, ?_⟩
  have he : (bracket f.w.rep f.y.rep * bracket f.x.rep z.rep) /
      (bracket f.x.rep f.y.rep * bracket f.w.rep z.rep) = r := by
    apply (div_eq_iff hden).mpr
    apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul h₁) (left_ne_zero_of_mul h₁) :
      k * k ≠ 0)
    calc
      _ = (k * bracket f.w.rep f.y.rep) * (k * bracket f.x.rep z.rep) := by ring
      _ = r * ((k * bracket f.x.rep f.y.rep) * (k * bracket f.w.rep z.rep)) := by
        rw [hwy, hxz, hxy, hw]
        ring
      _ = _ := by ring
  rw [hcr f z g hg, hr, he]

end OMA.S_mo_431691

open OMA.S_mo_431691 in
theorem OMA.solution : type_of% @OMA.S_mo_431691.main := by
  refine ⟨?_, fun F _ => classical_formula⟩
  intro D _
  let g (f : Frame D) : LinearGroup D := (normalize f).choose
  let cr (f : Frame D) (z : Line D) : Value D := value (g f • z)
  have hcr : IsCrossRatio cr := fun f z h hh =>
    normalizes_unique_value (normalize f).choose_spec hh z
  refine ⟨affine_conjugacy, infinity_distinct, normalize, cr, hcr, ?_,
    classify hcr, ?_, adjacent_swaps hcr⟩
  · intro cr' hcr'
    funext f z
    exact hcr' f z (g f) (normalize f).choose_spec
  · intro f
    obtain ⟨h, hh⟩ := normalize f
    exact ⟨by rw [hcr _ _ _ hh, hh.1], by rw [hcr _ _ _ hh, hh.2.1],
      by rw [hcr _ _ _ hh, hh.2.2]⟩
