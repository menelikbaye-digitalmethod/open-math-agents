import OMAReductions.R_mse_3531282_R1

/-!
The translated polar map shrinks radius by s and multiplies angle by t/s.
Its radial and tangential singular values are s and t. The proof below
constructs the map outright up to s = 53/100. For larger s, H1 provides
a translated polar map whenever the maximum transverse half-width is below
one or s ≤ 0.56067994782. H2 asks for a smooth map in the remaining regime.
-/

namespace OMA.R_mse_3531282_R1_H2_R1

open OMA.S_mse_3531282 Real
open scoped BigOperators

private theorem cos_four_bound (θ k : ℝ) (hk : 0 ≤ k) (hK : k ≤ 4) (ha : |θ| ≤ π / 2) :
    16 * cos θ - 15 ≤ cos (k*θ) := by
  rw [← Real.cos_abs θ, ← Real.cos_abs (k*θ), abs_mul, abs_of_nonneg hk]
  by_cases hsmall : 4*|θ| ≤ π
  · have hcomp := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hk (abs_nonneg θ)) hsmall
        (mul_le_mul_of_nonneg_right hK (abs_nonneg θ))
    apply le_trans _ hcomp
    rw [show (4:ℝ)*|θ| = 2*(2*|θ|) by ring, Real.cos_two_mul, Real.cos_two_mul]
    have H : 0 ≤ (cos |θ| - 1)^2 * ((cos |θ| + 1)^2 + 1) := by positivity
    nlinarith
  · have hq : π/4 ≤ |θ| := by linarith
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos] : |θ| ≤ π) hq
    rw [Real.cos_pi_div_four] at hc
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have : √2 ≤ 3/2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith [Real.neg_one_le_cos (k*|θ|)]

private theorem jacobian_identities (a b u v C S : ℝ)
    (hu : u^2+v^2=1) (ht : C^2+S^2=1) :
    let j00 := a*u*C + b*v*S
    let j01 := a*v*C - b*u*S
    let j10 := a*u*S - b*v*C
    let j11 := a*v*S + b*u*C
    j00*j11-j01*j10 = a*b ∧ j00^2+j01^2+(j10^2+j11^2) = a^2+b^2 := by
  dsimp only
  constructor
  · linear_combination a*b*((C^2+S^2)*hu+ht)
  · linear_combination (a^2+b^2)*((C^2+S^2)*hu+ht)

private theorem realize {s t c d : ℝ} (hs : 0 < s) (hst : s*t=1) (hc : 1 < c)
    (hd : d^2 ≤ 1) (hboundary : ∀ θ ∈ Set.Icc (-(π/2)) (π/2),
      let R := 2*s*c*cos θ
      R^2-2*d*R*cos ((t/s)*θ)+d^2 ≤ 1) :
    ∃ (U : Set R2) (f : R2 → R2), IsOpen U ∧ closedDisk ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ Set.MapsTo f closedDisk closedDisk ∧
      ∀ x ∈ closedDisk, let M := matrixOfCLM (fderiv ℝ f x)
                        M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2+t^2 := by
  let coord (i : Fin 2) : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

  let xcoord (c : ℝ) (x : R2) := c + x 0
  let radius (c : ℝ) (x : R2) := √((xcoord c x)^2 + (x 1)^2)
  let angle (c k : ℝ) (x : R2) := k * arctan (x 1 / xcoord c x)
  let polar (s c k : ℝ) (x : R2) : R2 :=
    WithLp.toLp 2 ![s * radius c x * cos (angle c k x), s * radius c x * sin (angle c k x)]
  let patch (c : ℝ) := {x : R2 | 0 < xcoord c x}

  have patch_open (c : ℝ) : IsOpen (patch c) := by
    exact isOpen_lt continuous_const (continuous_const.add (coord 0).continuous)

  have rad_sq (c : ℝ) (x : R2) : radius c x ^ 2 = xcoord c x ^ 2 + x 1 ^ 2 :=
    Real.sq_sqrt (by positivity)

  have rad_pos {c : ℝ} {x : R2} (h : x ∈ patch c) : 0 < radius c x := by
    change 0 < xcoord c x at h
    unfold radius
    positivity

  have smooth (s c k : ℝ) :
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (polar s c k) (patch c) := by
    have hx : ∀ x ∈ patch c, xcoord c x ≠ 0 := fun _ h => ne_of_gt h
    have hr : ∀ x ∈ patch c, (xcoord c x)^2 + (x 1)^2 ≠ 0 := by
      intro x h
      rw [← rad_sq]
      exact pow_ne_zero _ (rad_pos h).ne'
    have hrat : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : R2 => x 1 / xcoord c x) (patch c) := by
      unfold xcoord at *
      fun_prop (disch := assumption)
    have ha := Real.contDiff_arctan.comp_contDiffOn hrat
    have ht : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angle c k) (patch c) :=
      contDiffOn_const.mul ha
    have hrad : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radius c) (patch c) := by
      unfold radius xcoord at *
      fun_prop (disch := assumption)
    apply (contDiffOn_piLp 2).2
    intro i
    fin_cases i
    · exact (contDiffOn_const.mul hrad).mul ht.cos
    · exact (contDiffOn_const.mul hrad).mul ht.sin

  have norm_sq (x : R2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

  have norm_polar (s c k : ℝ) (x : R2) (hs : 0 ≤ s) :
      ‖polar s c k x‖ = s * radius c x := by
    have hr : 0 ≤ radius c x := Real.sqrt_nonneg _
    have he : ‖polar s c k x‖ ^ 2 = (s * radius c x) ^ 2 := by
      rw [norm_sq]
      change (s * radius c x * cos (angle c k x))^2 + (s * radius c x * sin (angle c k x))^2 = _
      linear_combination (s * radius c x)^2 * Real.cos_sq_add_sin_sq (angle c k x)
    nlinarith [norm_nonneg (polar s c k x),mul_nonneg hs hr]

  have radial_deriv {c : ℝ} {x : R2} (hx : x ∈ patch c) :
      HasFDerivAt (radius c) ((xcoord c x / radius c x) • coord 0 +
        (x 1 / radius c x) • coord 1) x := by
    have hX : HasFDerivAt (xcoord c) (coord 0) x := (coord 0).hasFDerivAt.const_add c
    have hY := (coord 1).hasFDerivAt (x := x)
    have hsum := (hX.pow 2).add (hY.pow 2)
    have hn : xcoord c x ^ 2 + x 1 ^ 2 ≠ 0 := by rw [← rad_sq]; positivity [rad_pos hx]
    have h := hsum.sqrt hn
    apply h.congr_fderiv
    ext v
    simp [radius, coord, smul_eq_mul]
    ring

  have angle_deriv {c : ℝ} {x : R2} (hx : x ∈ patch c) (k : ℝ) :
      HasFDerivAt (angle c k) ((-(k * x 1) / radius c x ^ 2) • coord 0 +
        (k * xcoord c x / radius c x ^ 2) • coord 1) x := by
    have hX : HasFDerivAt (xcoord c) (coord 0) x := (coord 0).hasFDerivAt.const_add c
    have hY := (coord 1).hasFDerivAt (x := x)
    have hz : xcoord c x ≠ 0 := (show 0 < xcoord c x from hx).ne'
    have hinv := (hasDerivAt_inv hz).comp_hasFDerivAt x hX
    have hquot := hY.mul hinv
    have h := (hquot.arctan).const_mul k
    unfold angle
    simp_rw [div_eq_mul_inv]
    apply h.congr_fderiv
    ext v
    simp [smul_eq_mul, coord, Pi.mul_apply, Function.comp_apply, rad_sq]
    have hsum : 0 < xcoord c x ^ 2 + x 1 ^ 2 := by rw [← rad_sq]; exact sq_pos_of_pos (rad_pos hx)
    field_simp [hz, hsum.ne',show 1 + (x 1 * (xcoord c x)⁻¹)^2 ≠ 0 by positivity]

  have disk_bound {s c k : ℝ} (hs : 0 ≤ s) (hc : 1 < c) (hsc : s*(c+1) ≤ 1) :
      closedDisk ⊆ patch c ∧ Set.MapsTo (polar s c k) closedDisk closedDisk := by
    have hb (x : R2) (hx : x ∈ closedDisk) : ‖x‖ ≤ 1 := by simpa [closedDisk] using hx
    have hproj (x : R2) (hx : x ∈ closedDisk) : |x 0| ≤ 1 :=
      (PiLp.norm_apply_le x 0).trans (hb x hx)
    constructor
    · intro x hx
      change 0 < c + x 0
      linarith [(abs_le.mp (hproj x hx)).1]
    · intro x hx
      change (polar s c k x) ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_polar _ _ _ _ hs]
      have hxn : x 0^2 + x 1^2 ≤ 1 := by nlinarith [norm_sq x, hb x hx, norm_nonneg x]
      have hxc := (abs_le.mp (hproj x hx)).2
      have hr := rad_sq c x
      unfold xcoord at hr
      have hrn : 0 ≤ radius c x := Real.sqrt_nonneg _
      have hrad : radius c x ≤ c+1 := by nlinarith [mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr hxc)]
      exact (mul_le_mul_of_nonneg_left hrad hs).trans hsc

  have derivative_invariants {s c k : ℝ} {x : R2} (hx : x ∈ patch c) :
      let M := matrixOfCLM (fderiv ℝ (polar s c k) x)
      M.det = s*(s*k) ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2+(s*k)^2 := by
    let r := radius c x
    let u := xcoord c x / r
    let v := x 1 / r
    let C := cos (angle c k x)
    let S := sin (angle c k x)
    have hr : r ≠ 0 := (rad_pos hx).ne'
    have hu : u^2+v^2=1 := by
      dsimp [u,v]
      field_simp
      exact (rad_sq c x).symm
    have htr := jacobian_identities s (s*k) u v C S hu (Real.cos_sq_add_sin_sq _)
    let L := fderiv ℝ (polar s c k) x
    have hd : DifferentiableAt ℝ (polar s c k) x :=
      (smooth s c k).differentiableOn (by decide) x hx |>.differentiableAt (patch_open c |>.mem_nhds hx)
    have h0 := (coord 0).hasFDerivAt.comp x hd.hasFDerivAt
    have h1 := (coord 1).hasFDerivAt.comp x hd.hasFDerivAt
    have hR := (radial_deriv hx).const_mul s
    have hT := angle_deriv hx k
    have hD0 := hR.mul hT.cos
    have hD1 := hR.mul hT.sin
    have e0 := h0.unique hD0
    have e1 := h1.unique hD1
    have row0 (z : R2) := DFunLike.congr_fun e0 z
    have row1 (z : R2) := DFunLike.congr_fun e1 z
    let e (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
    have rr0 (j : Fin 2) := row0 (e j)
    have rr1 (j : Fin 2) := row1 (e j)
    have ha : matrixOfCLM L 0 0 = s*u*C + (s*k)*v*S := by
      specialize rr0 0
      change (L (e 0)) 0 = _
      dsimp [matrixOfCLM, L, e, coord] at rr0 ⊢
      simp [smul_eq_mul] at rr0
      rw [rr0]; dsimp [u,v,C,S,r]; field_simp [hr]; ring
    have hb : matrixOfCLM L 0 1 = s*v*C - (s*k)*u*S := by
      specialize rr0 1
      change (L (e 1)) 0 = _
      dsimp [matrixOfCLM, L, e, coord] at rr0 ⊢
      simp [smul_eq_mul] at rr0
      rw [rr0]; dsimp [u,v,C,S,r]; field_simp [hr]; ring
    have hc : matrixOfCLM L 1 0 = s*u*S - (s*k)*v*C := by
      specialize rr1 0
      change (L (e 0)) 1 = _
      dsimp [matrixOfCLM, L, e, coord] at rr1 ⊢
      simp [smul_eq_mul] at rr1
      rw [rr1]; dsimp [u,v,C,S,r]; field_simp [hr]; ring
    have he : matrixOfCLM L 1 1 = s*v*S + (s*k)*u*C := by
      specialize rr1 1
      change (L (e 1)) 1 = _
      dsimp [matrixOfCLM, L, e, coord] at rr1 ⊢
      simp [smul_eq_mul] at rr1
      rw [rr1]; dsimp [u,v,C,S,r]; field_simp [hr]; ring
    change (matrixOfCLM L).det = _ ∧ (∑ i : Fin 2, ∑ j : Fin 2, (matrixOfCLM L i j)^2) = _
    simpa only [Matrix.det_fin_two, Fin.sum_univ_two, ha,hb,hc,he] using! htr

  let offset (d : ℝ) : R2 := WithLp.toLp 2 ![d,0]
  let shifted (s c k d : ℝ) (x : R2) := polar s c k x - offset d

  have shifted_norm (s c k d : ℝ) (x : R2) :
      ‖shifted s c k d x‖^2 = (s*radius c x)^2 - 2*d*(s*radius c x)*cos (angle c k x) + d^2 := by
    rw [norm_sq]
    change (s * radius c x * cos (angle c k x)-d)^2 +
      (s * radius c x * sin (angle c k x)-0)^2 = _
    linear_combination (s * radius c x)^2 * Real.cos_sq_add_sin_sq (angle c k x)

  have hpatch : closedDisk ⊆ patch c := (disk_bound (s := 0) (k := t/s) le_rfl hc (by simp)).1
  refine ⟨patch c, shifted s c (t/s) d, patch_open _, hpatch, (smooth _ _ _).sub contDiffOn_const, ?_, ?_⟩
  · intro x hx
    have hin : ‖x‖ ≤ 1 := by simpa [closedDisk] using hx
    have hX : 0 < xcoord c x := hpatch hx
    have hr := rad_pos (hpatch hx)
    let θ := arctan (x 1 / xcoord c x)
    have hang : θ ∈ Set.Icc (-(π/2)) (π/2) :=
      ⟨by dsimp [θ]; linarith [Real.neg_pi_div_two_lt_arctan (x 1 / xcoord c x)],
       (Real.arctan_lt_pi_div_two _).le⟩
    have hcos : cos θ = xcoord c x / radius c x := by
      have hsq : cos θ ^ 2 = (xcoord c x / radius c x)^2 := by
        rw [Real.cos_sq_arctan]
        simp only [div_pow, rad_sq]
        have hsum : 0 < xcoord c x ^ 2 + x 1 ^ 2 := by positivity
        field_simp [hX.ne', hsum.ne']
      nlinarith [Real.cos_arctan_pos (x 1 / xcoord c x),div_pos hX hr]
    have hnorm := norm_sq x
    have hrr := rad_sq c x
    have hunit : radius c x ^ 2 ≤ 2*c*xcoord c x := by
      unfold xcoord at hrr ⊢
      nlinarith [norm_nonneg x, sq_nonneg (c-1)]
    let R := 2*s*c*cos θ
    let q := s*radius c x
    have hq : 0 < q := mul_pos hs hr
    have hqR : q ≤ R := by
      dsimp [q,R]
      rw [hcos]
      field_simp [hr]
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hunit)]
    have hB : R^2-2*d*R*cos ((t/s)*θ)+d^2 ≤ 1 := hboundary θ hang
    have hsquare := shifted_norm s c (t/s) d x
    change ‖shifted s c (t/s) d x‖^2 = q^2 - 2*d*q*cos ((t/s)*θ) + d^2 at hsquare
    have hsub : q^2-2*d*q*cos ((t/s)*θ)+d^2 ≤ 1 := by
      by_cases h : q ≤ 2*d*cos ((t/s)*θ)
      · nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (show 0 ≤ R+q-2*d*cos ((t/s)*θ) by linarith)]
    change shifted s c (t/s) d x ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (shifted s c (t/s) d x)]
  · intro x hx
    have hdiff := (smooth s c (t/s)).differentiableOn (by decide) x (hpatch hx)
    have hat := hdiff.differentiableAt ((patch_open c).mem_nhds (hpatch hx))
    have he : fderiv ℝ (shifted s c (t/s) d) x = fderiv ℝ (polar s c (t/s)) x :=
      (hat.hasFDerivAt.sub_const _).fderiv
    simp only [he]
    simpa [show s*(t/s) = t by field_simp, hst] using derivative_invariants (s := s) (k := t/s) (hpatch hx)

/-- A scalar containment test for an image of a tangent disk. -/
def H1 : Prop := ∀ (s t : ℝ), 53/100 < s → 2*s^2 ≤ 1 → s*t = 1 →
    (s ≤ 28033997391/50000000000 ∨ ∀ y ∈ Set.Icc 0 (π/2), 2*s*cos (s^2*y)*sin y < 1) →
    ∃ (c d : ℝ), 1 < c ∧ d^2 ≤ 1 ∧ ∀ θ ∈ Set.Icc (-(π/2)) (π/2),
      let R := 2*s*c*cos θ
      R^2 - 2*d*R*cos ((t/s)*θ) + d^2 ≤ 1

/-- The remaining middle range, in which some transverse half-width reaches one. -/
def H2 : Prop :=
  ∀ (s t : ℝ), 28033997391/50000000000 < s → 2*s^2 ≤ 1 → s < t → s*t = 1 →
    (∃ y ∈ Set.Icc 0 (π/2), 1 ≤ 2*s*cos (s^2*y)*sin y) →
    ∃ (U : Set R2) (f : R2 → R2), IsOpen U ∧ closedDisk ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ Set.MapsTo f closedDisk closedDisk ∧
      ∀ x ∈ closedDisk, let M := matrixOfCLM (fderiv ℝ f x)
                        M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2+t^2

theorem main : H1 → H2 → OMA.R_mse_3531282_R1.H2 := by
  intro hscalar hlarge s t hs hstlt hst hhalf hmax
  by_cases h53 : s ≤ 53/100
  · let c : ℝ := 1001/1000
    let d := s*c/8
    have hc : 1 < c := by norm_num [c]
    have hcp : 0 < c := by linarith
    have ht : 0 < t := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
    have hk : t/s ≤ 4 := by
      apply (div_le_iff₀ hs).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) ht.le]
    have hsize : 113*(s*c)^2 ≤ 32 := by
      have hh := mul_self_le_mul_self hs.le h53
      dsimp [c]; nlinarith
    apply realize (c := c) (d := d) hs hst hc
    · dsimp [d]; nlinarith [sq_nonneg (s*c)]
    · intro θ hθ
      dsimp only
      have hcos := cos_four_bound θ (t/s) (div_nonneg ht.le hs.le) hk (abs_le.mpr hθ)
      have hθ0 := Real.cos_nonneg_of_mem_Icc hθ
      have hprod := mul_nonneg (show 0 ≤ (s*c)^2*cos θ by positivity) (sub_nonneg.mpr hcos)
      dsimp [d]
      nlinarith [sq_nonneg (2*s*c*cos θ - 15/8*(s*c))]
  · by_cases fit : (s ≤ 28033997391/50000000000 ∨ ∀ y ∈ Set.Icc 0 (π/2), 2*s*cos (s^2*y)*sin y < 1)
    · obtain ⟨c,d,hc,hd,hb⟩ := hscalar s t (lt_of_not_ge h53) hmax hst fit
      exact realize hs hst hc hd hb
    · push_neg at fit
      exact hlarge s t fit.1 hmax hstlt hst fit.2

end OMA.R_mse_3531282_R1_H2_R1
