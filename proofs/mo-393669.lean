import OMAStatements.S_mo_393669
import Mathlib

namespace OMA.P393669

open OMA.S_mo_393669 EuclideanGeometry

/-- Map `Pl = EuclideanSpace ℝ (Fin 2)` to `ℂ` sending `c` to `0` and scaling by `R⁻¹`. -/
noncomputable def phi (c : Pl) (R : ℝ) (p : Pl) : ℂ :=
  ⟨(p 0 - c 0) / R, (p 1 - c 1) / R⟩

/-- Inverse of `phi c R`. -/
noncomputable def psi (c : Pl) (R : ℝ) (z : ℂ) : Pl :=
  WithLp.toLp 2 ![c 0 + R * z.re, c 1 + R * z.im]

private lemma psi_phi (c : Pl) {R : ℝ} (hR : R ≠ 0) (p : Pl) :
    psi c R (phi c R p) = p := by
  ext i
  fin_cases i <;> simp [phi, psi, mul_div_cancel₀ _ hR]

private lemma phi_psi (c : Pl) {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    phi c R (psi c R z) = z := by
  apply Complex.ext <;> simp [phi, psi, mul_div_cancel_left₀ _ hR]

private lemma phi_injective (c : Pl) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (phi c R) :=
  Function.LeftInverse.injective (psi_phi c hR)

private lemma phi_c (c : Pl) (R : ℝ) : phi c R c = 0 := by
  apply Complex.ext <;> simp [phi]

private lemma phi_lineMap (c : Pl) (R : ℝ) (p q : Pl) (t : ℝ) :
    phi c R (AffineMap.lineMap p q t) =
      phi c R p + (t : ℂ) * (phi c R q - phi c R p) := by
  apply Complex.ext <;>
    simp [phi, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply] <;>
    ring

private lemma dist_sq_pl (p q : Pl) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma normSq_phi_sub (c : Pl) (R : ℝ) (p q : Pl) :
    Complex.normSq (phi c R p - phi c R q) = dist p q ^ 2 / R ^ 2 := by
  rw [dist_sq_pl]
  simp [phi, Complex.normSq_apply]
  ring

private lemma mul_star_phi_sub (c : Pl) (R : ℝ) (p q : Pl) :
    (phi c R p - phi c R q) * star (phi c R p - phi c R q) =
      ((dist p q ^ 2 / R ^ 2 : ℝ) : ℂ) := by
  rw [← normSq_phi_sub c R p q, Complex.star_def, Complex.mul_conj]

private lemma phi_inversion (c : Pl) {R : ℝ} (hR : 0 < R) {p : Pl} (hp : p ≠ c) :
    phi c R (inversion c R p) = (star (phi c R p))⁻¹ := by
  have hR0 : R ≠ 0 := hR.ne'
  have hd : dist p c ≠ 0 := dist_ne_zero.mpr hp
  have hns : Complex.normSq (phi c R p) = dist p c ^ 2 / R ^ 2 := by
    simpa [phi_c] using normSq_phi_sub c R p c
  have hns_pos : Complex.normSq (phi c R p) ≠ 0 := by
    rw [hns]
    positivity
  have hstar_ne : star (phi c R p) ≠ 0 := by
    intro h
    have h0 : phi c R p = 0 := by simpa using congrArg star h
    rw [h0, Complex.normSq_zero] at hns_pos
    exact hns_pos rfl
  apply eq_inv_of_mul_eq_one_left
  have hinv_re : (phi c R (inversion c R p)).re =
      (phi c R p).re / Complex.normSq (phi c R p) := by
    rw [hns]
    simp only [phi, inversion, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hinv_im : (phi c R (inversion c R p)).im =
      (phi c R p).im / Complex.normSq (phi c R p) := by
    rw [hns]
    simp only [phi, inversion, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, hinv_re, hinv_im, mul_neg, sub_neg_eq_add]
    have hns_def : Complex.normSq (phi c R p) = (phi c R p).re ^ 2 + (phi c R p).im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    field_simp [hns_pos]
    rw [hns_def]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im, hinv_re, hinv_im]
    ring

private lemma inversion_eq_self_of_dist (c : Pl) {R : ℝ} (hR : 0 < R) {p : Pl}
    (hp : dist p c = R) : inversion c R p = p := by
  simp [inversion, hp, div_self hR.ne']

private lemma mem_line_iff_exists_lineMap (p q x : Pl) :
    x ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, AffineMap.lineMap p q t = x := by
  constructor
  · intro hx
    have hv : x -ᵥ p ∈ (line[ℝ, p, q]).direction :=
      AffineSubspace.vsub_mem_direction hx (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv
    obtain ⟨t, ht⟩ := hv
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, ht, vsub_vadd]
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.smul_mem _ t (Submodule.subset_span rfl)

private lemma mem_line_iff_complex (c : Pl) {R : ℝ} (hR : R ≠ 0)
    {p q : Pl} (hpq : p ≠ q) (x : Pl) :
    x ∈ line[ℝ, p, q] ↔
      (star (phi c R p) - star (phi c R q)) * phi c R x -
        (phi c R p - phi c R q) * star (phi c R x) +
        (phi c R p * star (phi c R q) - star (phi c R p) * phi c R q) = 0 := by
  set P := phi c R p
  set Q := phi c R q
  set X := phi c R x
  have hPQ : P ≠ Q := fun h => hpq (phi_injective c hR h)
  rw [mem_line_iff_exists_lineMap]
  constructor
  · rintro ⟨t, rfl⟩
    have hX : X = P + (t : ℂ) * (Q - P) := phi_lineMap c R p q t
    have hXs : star X = star P + (t : ℂ) * (star Q - star P) := by
      rw [hX, star_add, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hXs, hX]
    ring
  · intro h
    have h1 : (star P - star Q) * (X - P) = (P - Q) * (star X - star P) := by
      linear_combination h
    have hPQ' : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
    set u : ℂ := (X - P) / (Q - P)
    have hustar : star u = u := by
      have hQP_s : star Q - star P ≠ 0 := by
        intro hz
        apply hPQ'
        have := congrArg star hz
        simpa [star_sub] using this
      rw [show u = (X - P) / (Q - P) from rfl, star_div₀, star_sub, star_sub]
      rw [div_eq_div_iff hQP_s hPQ']
      linear_combination h1
    have him : u.im = 0 := by
      rw [Complex.star_def, Complex.conj_eq_iff_im] at hustar
      exact hustar
    refine ⟨u.re, ?_⟩
    apply phi_injective c hR
    rw [phi_lineMap]
    have hu_eq : (u.re : ℂ) = u := by
      apply Complex.ext <;> simp [him]
    rw [hu_eq]
    dsimp [u]
    rw [div_mul_cancel₀ _ hPQ']
    ring

private lemma mem_line_unit_chord (c : Pl) {R : ℝ} (hR : 0 < R)
    {p q : Pl} (hp : dist p c = R) (hq : dist q c = R) (hpq : p ≠ q) (x : Pl) :
    x ∈ line[ℝ, p, q] ↔
      phi c R x + phi c R p * phi c R q * star (phi c R x) = phi c R p + phi c R q := by
  have hR0 : R ≠ 0 := hR.ne'
  set P := phi c R p
  set Q := phi c R q
  set X := phi c R x
  have hP1 : P * star P = 1 := by
    have := mul_star_phi_sub c R p c
    rw [phi_c, sub_zero, hp, div_self (pow_ne_zero 2 hR0)] at this
    simpa using this
  have hQ1 : Q * star Q = 1 := by
    have := mul_star_phi_sub c R q c
    rw [phi_c, sub_zero, hq, div_self (pow_ne_zero 2 hR0)] at this
    simpa using this
  have hP0 : P ≠ 0 := left_ne_zero_of_mul_eq_one hP1
  have hQ0 : Q ≠ 0 := left_ne_zero_of_mul_eq_one hQ1
  have hPQ : P ≠ Q := fun h => hpq (phi_injective c hR0 h)
  have hPQ0 : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  rw [mem_line_iff_complex c hR0 hpq x]
  have hkey :
      P * Q * ((star P - star Q) * X - (P - Q) * star X + (P * star Q - star P * Q)) =
        -(P - Q) * (X + P * Q * star X - (P + Q)) := by
    linear_combination (Q * X - Q ^ 2) * hP1 + (-P * X + P ^ 2) * hQ1
  constructor
  · intro h
    have h0 : -(P - Q) * (X + P * Q * star X - (P + Q)) = 0 := by
      rw [← hkey, h, mul_zero]
    have h1 : X + P * Q * star X - (P + Q) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hPQ0)
    exact sub_eq_zero.mp h1
  · intro h
    have h0 : P * Q * ((star P - star Q) * X - (P - Q) * star X +
        (P * star Q - star P * Q)) = 0 := by
      rw [hkey, h, sub_self, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hP0 hQ0)

private lemma W_ne_c {c o O : Pl} {R r s : ℝ} (hR : 0 < R)
    {v : Pl} (hv : dist v o = r) (hc : dist c o = r) (hvc : v ≠ c)
    (hinv : inversion c R '' Metric.sphere o r = Metric.sphere O s) : False := by
  have hr_nonneg : 0 ≤ r := hc ▸ dist_nonneg
  have hr_pos : 0 < r := by
    rcases hr_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, dist_eq_zero] at hv hc
      exact hvc (hv.trans hc.symm)
    · exact hpos
  let M : ℝ := |s| + dist O c + 1
  have hM : 0 < M := by positivity
  let t : ℝ := R ^ 2 / (2 * r * M)
  have ht : 0 < t := by positivity
  let d : ℝ := 1 + t ^ 2
  have hd_pos : 0 < d := by positivity
  let cs : ℝ := (1 - t ^ 2) / d
  let sn : ℝ := (2 * t) / d
  have hcs_sn : cs ^ 2 + sn ^ 2 = 1 := by
    dsimp [cs, sn, d]
    field_simp
    ring
  let ux : ℝ := c 0 - o 0
  let uy : ℝ := c 1 - o 1
  have hu_sq : ux ^ 2 + uy ^ 2 = r ^ 2 := by
    have := dist_sq_pl c o
    rw [hc] at this
    exact this.symm
  let p : Pl := WithLp.toLp 2 ![o 0 + (cs * ux - sn * uy), o 1 + (sn * ux + cs * uy)]
  have hp_sphere : p ∈ Metric.sphere o r := by
    rw [Metric.mem_sphere]
    have hsq : dist p o ^ 2 = r ^ 2 := by
      rw [dist_sq_pl]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
      calc (cs * ux - sn * uy) ^ 2 + (sn * ux + cs * uy) ^ 2
          = (cs ^ 2 + sn ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
        _ = 1 * r ^ 2 := by rw [hcs_sn, hu_sq]
        _ = r ^ 2 := one_mul _
    nlinarith [dist_nonneg (x := p) (y := o)]
  have hpc_sq : dist p c ^ 2 = (4 * t ^ 2 / d) * r ^ 2 := by
    rw [dist_sq_pl]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : o 0 + (cs * ux - sn * uy) - c 0 = (cs - 1) * ux - sn * uy := by
      dsimp [ux, uy]; ring
    have h2 : o 1 + (sn * ux + cs * uy) - c 1 = sn * ux + (cs - 1) * uy := by
      dsimp [ux, uy]; ring
    rw [h1, h2]
    have h3 : (cs - 1) ^ 2 + sn ^ 2 = 4 * t ^ 2 / d := by
      dsimp [cs, sn, d]
      field_simp
      ring
    calc ((cs - 1) * ux - sn * uy) ^ 2 + (sn * ux + (cs - 1) * uy) ^ 2
        = ((cs - 1) ^ 2 + sn ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
      _ = (4 * t ^ 2 / d) * r ^ 2 := by rw [h3, hu_sq]
  have hpc_pos : 0 < dist p c := by
    have : 0 < dist p c ^ 2 := by
      rw [hpc_sq]
      positivity
    nlinarith [dist_nonneg (x := p) (y := c)]
  have hpc_lt : dist p c < R ^ 2 / M := by
    have hsq_lt : dist p c ^ 2 < (R ^ 2 / M) ^ 2 := by
      rw [hpc_sq]
      have h2tr : 2 * t * r = R ^ 2 / M := by
        dsimp [t]
        field_simp
      have hd_gt : 1 < d := by dsimp [d]; nlinarith
      have h4 : 4 * t ^ 2 * r ^ 2 = (R ^ 2 / M) ^ 2 := by
        rw [← h2tr]; ring
      calc (4 * t ^ 2 / d) * r ^ 2
          = (4 * t ^ 2 * r ^ 2) / d := by ring
        _ < (4 * t ^ 2 * r ^ 2) / 1 := by
            apply div_lt_div_of_pos_left (by positivity) zero_lt_one hd_gt
        _ = (R ^ 2 / M) ^ 2 := by rw [div_one, h4]
    nlinarith [dist_nonneg (x := p) (y := c), div_pos (pow_pos hR 2) hM]
  have hinv_mem : inversion c R p ∈ Metric.sphere O s := by
    rw [← hinv]
    exact Set.mem_image_of_mem _ hp_sphere
  have hinv_dist_O : dist (inversion c R p) O = s := Metric.mem_sphere.mp hinv_mem
  have hinv_dist_c : dist (inversion c R p) c = R ^ 2 / dist p c := by
    rw [EuclideanGeometry.dist_inversion_center]
  have hgt : M < dist (inversion c R p) c := by
    rw [hinv_dist_c, lt_div_iff₀ hpc_pos]
    have := mul_lt_mul_of_pos_left hpc_lt hM
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  have hle : dist (inversion c R p) c ≤ s + dist O c := by
    calc dist (inversion c R p) c
        ≤ dist (inversion c R p) O + dist O c := dist_triangle _ _ _
      _ = s + dist O c := by rw [hinv_dist_O]
  have : s ≤ |s| := le_abs_self s
  dsimp [M] at hgt
  linarith

private lemma parallel_of_complex_det_zero (c : Pl) {R : ℝ} (hR : R ≠ 0)
    {p₁ q₁ p₂ q₂ : Pl} (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂)
    (hdet : (star (phi c R p₁) - star (phi c R q₁)) * (-(phi c R p₂ - phi c R q₂)) -
      (star (phi c R p₂) - star (phi c R q₂)) * (-(phi c R p₁ - phi c R q₁)) = 0) :
    (line[ℝ, p₁, q₁]).Parallel (line[ℝ, p₂, q₂]) := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · have hPQ1 : phi c R p₁ - phi c R q₁ ≠ 0 :=
      sub_ne_zero.mpr (fun h => h1 (phi_injective c hR h))
    have hPQ2 : phi c R p₂ - phi c R q₂ ≠ 0 :=
      sub_ne_zero.mpr (fun h => h2 (phi_injective c hR h))
    set u : ℂ := (phi c R p₂ - phi c R q₂) / (phi c R p₁ - phi c R q₁)
    have hu_ne : u ≠ 0 := div_ne_zero hPQ2 hPQ1
    have hustar : star u = u := by
      have hPQ1s : star (phi c R p₁) - star (phi c R q₁) ≠ 0 := by
        intro hz
        apply hPQ1
        have := congrArg star hz
        simpa [star_sub] using this
      rw [show u = (phi c R p₂ - phi c R q₂) / (phi c R p₁ - phi c R q₁) from rfl,
        star_div₀, star_sub, star_sub, div_eq_div_iff hPQ1s hPQ1]
      linear_combination hdet
    have him : u.im = 0 := by
      rw [Complex.star_def, Complex.conj_eq_iff_im] at hustar
      exact hustar
    have hure_ne : u.re ≠ 0 := by
      intro h0
      apply hu_ne
      apply Complex.ext <;> simp [h0, him]
    have hvec : q₂ - p₂ = u.re • (q₁ - p₁) := by
      have hceq : phi c R p₂ - phi c R q₂ = (u.re : ℂ) * (phi c R p₁ - phi c R q₁) := by
        have hu_eq : (u.re : ℂ) = u := by apply Complex.ext <;> simp [him]
        rw [hu_eq]
        dsimp [u]
        rw [div_mul_cancel₀ _ hPQ1]
      ext i
      fin_cases i
      · have hre := congrArg Complex.re hceq
        simp only [phi, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre
        have hre' : (p₂ 0 - q₂ 0) / R = u.re * ((p₁ 0 - q₁ 0) / R) := by
          linear_combination hre
        have hre'' : p₂ 0 - q₂ 0 = u.re * (p₁ 0 - q₁ 0) := by
          have := congrArg (· * R) hre'
          field_simp [hR] at this
          linarith
        change q₂ 0 - p₂ 0 = u.re * (q₁ 0 - p₁ 0)
        linear_combination -hre''
      · have him' := congrArg Complex.im hceq
        simp only [phi, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at him'
        have him'' : (p₂ 1 - q₂ 1) / R = u.re * ((p₁ 1 - q₁ 1) / R) := by
          linear_combination him'
        have him''' : p₂ 1 - q₂ 1 = u.re * (p₁ 1 - q₁ 1) := by
          have := congrArg (· * R) him''
          field_simp [hR] at this
          linarith
        change q₂ 1 - p₂ 1 = u.re * (q₁ 1 - p₁ 1)
        linear_combination -him'''
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev]
    simp only [vsub_eq_sub, hvec]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 u.re hure_ne) (q₁ - p₁)).symm
  · have hne1 : line[ℝ, p₁, q₁] ≠ ⊥ := by
      intro h
      have hp := left_mem_affineSpan_pair ℝ p₁ q₁
      simp [h, AffineSubspace.notMem_bot] at hp
    have hne2 : line[ℝ, p₂, q₂] ≠ ⊥ := by
      intro h
      have hp := left_mem_affineSpan_pair ℝ p₂ q₂
      simp [h, AffineSubspace.notMem_bot] at hp
    simp [hne1, hne2]

private lemma det3_vanishes (z0 z1 z2 z3 z4 z5 : ℂ) :
    let N0 := -z5 * z0 * (z1 - z4)
    let N1 := -z0 * z1 * (z2 - z5)
    let N2 := -z1 * z2 * (z3 - z0)
    let N3 := -z2 * z3 * (z4 - z1)
    let N4 := -z3 * z4 * (z5 - z2)
    let N5 := -z4 * z5 * (z0 - z3)
    let Nb0 := -(z1 - z4)
    let Nb1 := -(z2 - z5)
    let Nb2 := -(z3 - z0)
    let Nb3 := -(z4 - z1)
    let Nb4 := -(z5 - z2)
    let Nb5 := -(z0 - z3)
    let D0 := z0 * z4 - z1 * z5
    let D1 := z1 * z5 - z2 * z0
    let D2 := z2 * z0 - z3 * z1
    let D3 := z3 * z1 - z4 * z2
    let D4 := z4 * z2 - z5 * z3
    let D5 := z5 * z3 - z0 * z4
    let a0 := Nb0 * D3 - Nb3 * D0
    let b0 := -(N0 * D3 - N3 * D0)
    let c0 := N0 * Nb3 - Nb0 * N3
    let a1 := Nb1 * D4 - Nb4 * D1
    let b1 := -(N1 * D4 - N4 * D1)
    let c1 := N1 * Nb4 - Nb1 * N4
    let a2 := Nb2 * D5 - Nb5 * D2
    let b2 := -(N2 * D5 - N5 * D2)
    let c2 := N2 * Nb5 - Nb2 * N5
    a0 * (b1 * c2 - b2 * c1) - b0 * (a1 * c2 - a2 * c1) + c0 * (a1 * b2 - a2 * b1) = 0 := by
  dsimp only
  ring

private lemma det3_frac {N0 N1 N2 N3 N4 N5 Nb0 Nb1 Nb2 Nb3 Nb4 Nb5 D0 D1 D2 D3 D4 D5 : ℂ}
    (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0)
    (hD3 : D3 ≠ 0) (hD4 : D4 ≠ 0) (hD5 : D5 ≠ 0)
    (h :
      let a0 := Nb0 * D3 - Nb3 * D0
      let b0 := -(N0 * D3 - N3 * D0)
      let c0 := N0 * Nb3 - Nb0 * N3
      let a1 := Nb1 * D4 - Nb4 * D1
      let b1 := -(N1 * D4 - N4 * D1)
      let c1 := N1 * Nb4 - Nb1 * N4
      let a2 := Nb2 * D5 - Nb5 * D2
      let b2 := -(N2 * D5 - N5 * D2)
      let c2 := N2 * Nb5 - Nb2 * N5
      a0 * (b1 * c2 - b2 * c1) - b0 * (a1 * c2 - a2 * c1) + c0 * (a1 * b2 - a2 * b1) = 0) :
    let A0 := Nb0 / D0 - Nb3 / D3
    let B0 := -(N0 / D0 - N3 / D3)
    let C0 := (N0 / D0) * (Nb3 / D3) - (Nb0 / D0) * (N3 / D3)
    let A1 := Nb1 / D1 - Nb4 / D4
    let B1 := -(N1 / D1 - N4 / D4)
    let C1 := (N1 / D1) * (Nb4 / D4) - (Nb1 / D1) * (N4 / D4)
    let A2 := Nb2 / D2 - Nb5 / D5
    let B2 := -(N2 / D2 - N5 / D5)
    let C2 := (N2 / D2) * (Nb5 / D5) - (Nb2 / D2) * (N5 / D5)
    A0 * (B1 * C2 - B2 * C1) - B0 * (A1 * C2 - A2 * C1) + C0 * (A1 * B2 - A2 * B1) = 0 := by
  dsimp only at h ⊢
  field_simp [hD0, hD1, hD2, hD3, hD4, hD5]
  linear_combination h

private lemma solve_two_lines {A₀ B₀ C₀ A₁ B₁ C₁ A₂ B₂ C₂ : ℂ}
    (hsA₀ : star A₀ = -B₀) (hsC₀ : star C₀ = -C₀)
    (hsA₁ : star A₁ = -B₁) (hsC₁ : star C₁ = -C₁)
    (hΔ : A₀ * B₁ - A₁ * B₀ ≠ 0)
    (hdet : A₀ * (B₁ * C₂ - B₂ * C₁) - B₀ * (A₁ * C₂ - A₂ * C₁) +
      C₀ * (A₁ * B₂ - A₂ * B₁) = 0) :
    ∃ x : ℂ,
      A₀ * x + B₀ * star x + C₀ = 0 ∧
      A₁ * x + B₁ * star x + C₁ = 0 ∧
      A₂ * x + B₂ * star x + C₂ = 0 := by
  set Δ := A₀ * B₁ - A₁ * B₀
  have hsB₀ : star B₀ = -A₀ := by
    have := congrArg star hsA₀
    rw [star_star, star_neg] at this
    linear_combination this
  have hsB₁ : star B₁ = -A₁ := by
    have := congrArg star hsA₁
    rw [star_star, star_neg] at this
    linear_combination this
  have hsΔ : star Δ = -Δ := by
    dsimp only [Δ]
    rw [star_sub, star_mul, star_mul, hsB₁, hsA₀, hsB₀, hsA₁]
    ring
  let x : ℂ := (B₀ * C₁ - B₁ * C₀) / Δ
  have hsx : star x = (A₁ * C₀ - A₀ * C₁) / Δ := by
    dsimp only [x]
    rw [star_div₀, star_sub, star_mul, star_mul, hsC₁, hsB₀, hsC₀, hsB₁, hsΔ]
    field_simp [hΔ]
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [show x = (B₀ * C₁ - B₁ * C₀) / Δ from rfl, hsx]
    field_simp [hΔ]
    dsimp only [Δ]; ring
  · rw [show x = (B₀ * C₁ - B₁ * C₀) / Δ from rfl, hsx]
    field_simp [hΔ]
    dsimp only [Δ]; ring
  · rw [show x = (B₀ * C₁ - B₁ * C₀) / Δ from rfl, hsx]
    field_simp [hΔ]
    dsimp only [Δ]
    linear_combination hdet

end OMA.P393669

open OMA.S_mo_393669 EuclideanGeometry OMA.P393669 in
theorem OMA.solution : type_of% @OMA.S_mo_393669.main := by
  intro L V W O c R hdim hLne hV hW hR hdist hAff hCirc hO03 hO14 hO25
  have hR0 : R ≠ 0 := hR.ne'
  -- Step 1: Identify each line L k with line[ℝ, V (k - 1), V k] and prove distinctness of vertices.
  have hV_ne_prev : ∀ k : Fin 6, V (k - 1) ≠ V k := fun k => by
    have hinj := (hAff k).injective
    intro heq
    have h01 : (0 : Fin 3) = 1 := hinj (by simpa using heq)
    exact absurd h01 (by decide)
  have hL_eq : ∀ k : Fin 6, L k = line[ℝ, V (k - 1), V k] := fun k => by
    have hm1 : V (k - 1) ∈ L k := by
      have := (hV (k - 1)).2
      rwa [sub_add_cancel] at this
    have hm2 : V k ∈ L k := (hV k).1
    have hle : line[ℝ, V (k - 1), V k] ≤ L k := by
      rw [affineSpan_le]
      rintro p (rfl | rfl)
      · exact hm1
      · exact hm2
    have hfin : Module.finrank ℝ (line[ℝ, V (k - 1), V k]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair_rev,
        finrank_span_singleton (vsub_ne_zero.mpr (hV_ne_prev k).symm)]
    have hdir : (line[ℝ, V (k - 1), V k]).direction = (L k).direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hfin.trans (hdim k).symm)
    refine (le_antisymm hle ?_).symm
    intro p hp
    have hv : p -ᵥ V (k - 1) ∈ (L k).direction :=
      AffineSubspace.vsub_mem_direction hp hm1
    rw [← hdir] at hv
    have := AffineSubspace.vadd_mem_of_mem_direction hv
      (left_mem_affineSpan_pair ℝ (V (k - 1)) (V k))
    rwa [vsub_vadd] at this
  have hV_ne_prev2 : ∀ k : Fin 6, V (k - 2) ≠ V k := fun k heq => by
    have hkm1 : k - 1 ≠ k := by fin_cases k <;> decide
    apply hLne (k - 1) k hkm1
    rw [hL_eq (k - 1), hL_eq k]
    have hsub : k - 1 - 1 = k - 2 := by fin_cases k <;> decide
    rw [hsub, heq, Set.pair_comm]
  -- Step 2: Complex coordinates on the unit circle.
  let z : Fin 6 → ℂ := fun k => phi c R (V k)
  let wW : Fin 6 → ℂ := fun k => phi c R (W k)
  let oO : Fin 6 → ℂ := fun k => phi c R (O k)
  have hz_unit : ∀ k : Fin 6, z k * star (z k) = 1 := fun k => by
    have := mul_star_phi_sub c R (V k) c
    rw [phi_c, sub_zero, hdist k, div_self (pow_ne_zero 2 hR0)] at this
    simpa [z] using this
  have hz_ne0 : ∀ k : Fin 6, z k ≠ 0 := fun k => left_ne_zero_of_mul_eq_one (hz_unit k)
  have hz_star : ∀ k : Fin 6, star (z k) = (z k)⁻¹ := fun k =>
    eq_inv_of_mul_eq_one_right (hz_unit k)
  have hz_ne_prev : ∀ k : Fin 6, z (k - 1) ≠ z k := fun k h =>
    hV_ne_prev k (phi_injective c hR0 h)
  have hz_ne_prev2 : ∀ k : Fin 6, z (k - 2) ≠ z k := fun k h =>
    hV_ne_prev2 k (phi_injective c hR0 h)
  -- Step 3: Exact formula for oO k and star (oO k).
  let D : Fin 6 → ℂ := fun k => z k * z (k - 2) - z (k + 1) * z (k - 1)
  have hO_formula : ∀ k : Fin 6,
      D k ≠ 0 ∧
      oO k = (-z (k - 1) * z k * (z (k + 1) - z (k - 2))) / D k ∧
      star (oO k) = (-(z (k + 1) - z (k - 2))) / D k := by
    intro k
    set a := z (k - 2)
    set b := z (k - 1)
    set c' := z k
    set d := z (k + 1)
    have ha0 : a ≠ 0 := hz_ne0 (k - 2)
    have hb0 : b ≠ 0 := hz_ne0 (k - 1)
    have hc0 : c' ≠ 0 := hz_ne0 k
    have hd0 : d ≠ 0 := hz_ne0 (k + 1)
    have hca : c' ≠ a := (hz_ne_prev2 k).symm
    have hcb : c' ≠ b := (hz_ne_prev k).symm
    have hdb : d ≠ b := by
      have := hz_ne_prev2 (k + 1)
      have hidx : k + 1 - 2 = k - 1 := by fin_cases k <;> decide
      rw [hidx] at this
      exact this.symm
    have hsub1 : k - 1 - 1 = k - 2 := by fin_cases k <;> decide
    have hsub2 : k + 1 - 1 = k := by fin_cases k <;> decide
    -- W k lies on L (k - 1) and L (k + 1)
    have hW1 : wW k + a * b * star (wW k) = a + b := by
      have hm : W k ∈ line[ℝ, V (k - 2), V (k - 1)] := by
        have := (hW k).1
        rwa [hL_eq (k - 1), hsub1] at this
      have hne : V (k - 2) ≠ V (k - 1) := by
        simpa [hsub1] using hV_ne_prev (k - 1)
      exact (mem_line_unit_chord c hR (hdist (k - 2)) (hdist (k - 1)) hne (W k)).mp hm
    have hW2 : wW k + c' * d * star (wW k) = c' + d := by
      have hm : W k ∈ line[ℝ, V k, V (k + 1)] := by
        have := (hW k).2
        rwa [hL_eq (k + 1), hsub2] at this
      have hne : V k ≠ V (k + 1) := by
        simpa [hsub2] using hV_ne_prev (k + 1)
      exact (mem_line_unit_chord c hR (hdist k) (hdist (k + 1)) hne (W k)).mp hm
    have hab_ne_cd : a * b - c' * d ≠ 0 := by
      intro h0
      have hprod : a * b = c' * d := sub_eq_zero.mp h0
      have hsum : a + b = c' + d := by
        rw [← hW1, ← hW2, hprod]
      have hkne : k - 1 ≠ k + 1 := by fin_cases k <;> decide
      apply hLne (k - 1) (k + 1) hkne
      rw [hL_eq (k - 1), hL_eq (k + 1), hsub1, hsub2]
      ext p
      have hne1 : V (k - 2) ≠ V (k - 1) := by simpa [hsub1] using hV_ne_prev (k - 1)
      have hne2 : V k ≠ V (k + 1) := by simpa [hsub2] using hV_ne_prev (k + 1)
      rw [mem_line_unit_chord c hR (hdist (k - 2)) (hdist (k - 1)) hne1 p,
        mem_line_unit_chord c hR (hdist k) (hdist (k + 1)) hne2 p]
      change phi c R p + a * b * star (phi c R p) = a + b ↔
        phi c R p + c' * d * star (phi c R p) = c' + d
      rw [hprod, hsum]
    -- W k ≠ c from the circumcircle inversion hypothesis
    obtain ⟨o, r, hr1, hr2, hr3, s, hinv⟩ := hCirc k
    have hW_ne_c : W k ≠ c := by
      intro heq
      have hVW : V k ≠ W k := by
        have hinj := (hAff k).injective
        intro h
        have h12 : (1 : Fin 3) = 2 := hinj (by simpa using h)
        exact absurd h12 (by decide)
      rw [heq] at hr3 hVW
      exact W_ne_c hR hr2 hr3 hVW hinv
    have hwW_ne0 : wW k ≠ 0 := fun h =>
      hW_ne_c (phi_injective c hR0 (by simpa [wW, phi_c] using h))
    have hswW_ne0 : star (wW k) ≠ 0 := by
      intro h
      apply hwW_ne0
      simpa using congrArg star h
    -- Closed forms for wW k and star (wW k)
    set X := a + b - c' - d
    set Y := a * b * (c' + d) - c' * d * (a + b)
    set Z := a * b - c' * d
    have hswW_eq : star (wW k) = X / Z := by
      rw [eq_div_iff hab_ne_cd]
      linear_combination hW1 - hW2
    have hwW_eq : wW k = Y / Z := by
      rw [eq_div_iff hab_ne_cd]
      linear_combination a * b * hW2 - c' * d * hW1
    have hX0 : X ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hswW_eq
      exact hswW_ne0 hswW_eq
    have hY0 : Y ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hwW_eq
      exact hwW_ne0 hwW_eq
    -- Distances from O k to V (k - 1), V k, and inversion c R (W k) are all s
    have hd1 : dist (V (k - 1)) (O k) = s := by
      have hm : inversion c R (V (k - 1)) ∈ Metric.sphere (O k) s := by
        rw [← hinv]
        exact Set.mem_image_of_mem _ (Metric.mem_sphere.mpr hr1)
      rw [inversion_eq_self_of_dist c hR (hdist (k - 1))] at hm
      exact Metric.mem_sphere.mp hm
    have hd2 : dist (V k) (O k) = s := by
      have hm : inversion c R (V k) ∈ Metric.sphere (O k) s := by
        rw [← hinv]
        exact Set.mem_image_of_mem _ (Metric.mem_sphere.mpr hr2)
      rw [inversion_eq_self_of_dist c hR (hdist k)] at hm
      exact Metric.mem_sphere.mp hm
    have hd3 : dist (inversion c R (W k)) (O k) = s := by
      have hm : inversion c R (W k) ∈ Metric.sphere (O k) s := by
        rw [← hinv]
        exact Set.mem_image_of_mem _ (Metric.mem_sphere.mpr hr3)
      exact Metric.mem_sphere.mp hm
    set w := (star (wW k))⁻¹
    have hw_phi : phi c R (inversion c R (W k)) = w := phi_inversion c hR hW_ne_c
    have hsw : star w = (wW k)⁻¹ := by
      change star ((star (wW k))⁻¹) = (wW k)⁻¹
      rw [star_inv₀, star_star]
    have hw_eq : w = Z / X := by
      change (star (wW k))⁻¹ = Z / X
      rw [hswW_eq, inv_div]
    have hsw_eq : star w = Z / Y := by
      rw [hsw, hwW_eq, inv_div]
    -- Complex normSq equalities
    have hnorm12 : (oO k - b) * star (oO k - b) = (oO k - c') * star (oO k - c') := by
      have e1 := mul_star_phi_sub c R (O k) (V (k - 1))
      have e2 := mul_star_phi_sub c R (O k) (V k)
      rw [dist_comm, hd1] at e1
      rw [dist_comm, hd2] at e2
      exact e1.trans e2.symm
    have hnorm13 : (oO k - b) * star (oO k - b) = (oO k - w) * star (oO k - w) := by
      have e1 := mul_star_phi_sub c R (O k) (V (k - 1))
      have e3 := mul_star_phi_sub c R (O k) (inversion c R (W k))
      rw [dist_comm, hd1] at e1
      rw [dist_comm, hd3, hw_phi] at e3
      exact e1.trans e3.symm
    have hstar_b : star b = b⁻¹ := hz_star (k - 1)
    have hstar_c : star c' = c'⁻¹ := hz_star k
    have hstar_oO : star (oO k) = oO k / (b * c') := by
      rw [star_sub, star_sub, hstar_b, hstar_c] at hnorm12
      have hlin : (b - c') * (b * c' * star (oO k) - oO k) = 0 := by
        have h' := congrArg (· * (b * c')) hnorm12
        field_simp [hb0, hc0] at h'
        linear_combination -h'
      have h0 : b * c' * star (oO k) - oO k = 0 :=
        (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hcb.symm)
      rw [eq_div_iff (mul_ne_zero hb0 hc0), mul_comm]
      exact sub_eq_zero.mp h0
    have hlin_oO : oO k * (c' * a - d * b) = -b * c' * (d - a) := by
      rw [star_sub, star_sub, hstar_b, hstar_oO, hsw_eq, hw_eq] at hnorm13
      have hcleared :
          (c' - a) * (c' - b) * (d - b) * (oO k * (c' * a - d * b) + b * c' * (d - a)) = 0 := by
        have h' := congrArg (· * (b * c' * X * Y)) hnorm13
        field_simp [hb0, hc0, hX0, hY0] at h'
        dsimp [X, Y, Z] at h' ⊢
        linear_combination -h'
      have hfac : (c' - a) * (c' - b) * (d - b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb))
          (sub_ne_zero.mpr hdb)
      have h0 : oO k * (c' * a - d * b) + b * c' * (d - a) = 0 :=
        (mul_eq_zero.mp hcleared).resolve_left hfac
      linear_combination h0
    have hDk_ne0 : D k ≠ 0 := by
      intro hD0
      have hca_db : c' * a - d * b = 0 := hD0
      rw [hca_db, mul_zero] at hlin_oO
      have hda : d - a = 0 := by
        have h1 : (-b * c') * (d - a) = 0 := hlin_oO.symm
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (neg_ne_zero.mpr hb0) hc0)
      have hda' : d = a := sub_eq_zero.mp hda
      rw [hda'] at hca_db
      have h2 : a * (c' - b) = 0 := by linear_combination hca_db
      exact mul_ne_zero ha0 (sub_ne_zero.mpr hcb) h2
    have hoO_eq : oO k = (-b * c' * (d - a)) / D k := by
      rw [eq_div_iff hDk_ne0]
      exact hlin_oO
    have hsoO_eq : star (oO k) = (-(d - a)) / D k := by
      rw [hstar_oO, hoO_eq]
      field_simp [hb0, hc0, hDk_ne0]
    exact ⟨hDk_ne0, hoO_eq, hsoO_eq⟩
  -- Step 4: Concurrency or parallelism via 3x3 determinant vanishing.
  let A : Fin 6 → ℂ := fun k => star (oO k) - star (oO (k + 3))
  let B : Fin 6 → ℂ := fun k => -(oO k - oO (k + 3))
  let C : Fin 6 → ℂ := fun k => oO k * star (oO (k + 3)) - star (oO k) * oO (k + 3)
  have hdet0 :
      A 0 * (B 1 * C 2 - B 2 * C 1) - B 0 * (A 1 * C 2 - A 2 * C 1) +
        C 0 * (A 1 * B 2 - A 2 * B 1) = 0 := by
    obtain ⟨hD0, ho0, hso0⟩ := hO_formula 0
    obtain ⟨hD1, ho1, hso1⟩ := hO_formula 1
    obtain ⟨hD2, ho2, hso2⟩ := hO_formula 2
    obtain ⟨hD3, ho3, hso3⟩ := hO_formula 3
    obtain ⟨hD4, ho4, hso4⟩ := hO_formula 4
    obtain ⟨hD5, ho5, hso5⟩ := hO_formula 5
    have hfin :
        (0 : Fin 6) - 1 = 5 ∧ (0 : Fin 6) - 2 = 4 ∧ (0 : Fin 6) + 1 = 1 ∧
        (1 : Fin 6) - 1 = 0 ∧ (1 : Fin 6) - 2 = 5 ∧ (1 : Fin 6) + 1 = 2 ∧
        (2 : Fin 6) - 1 = 1 ∧ (2 : Fin 6) - 2 = 0 ∧ (2 : Fin 6) + 1 = 3 ∧
        (3 : Fin 6) - 1 = 2 ∧ (3 : Fin 6) - 2 = 1 ∧ (3 : Fin 6) + 1 = 4 ∧
        (4 : Fin 6) - 1 = 3 ∧ (4 : Fin 6) - 2 = 2 ∧ (4 : Fin 6) + 1 = 5 ∧
        (5 : Fin 6) - 1 = 4 ∧ (5 : Fin 6) - 2 = 3 ∧ (5 : Fin 6) + 1 = 0 := by decide
    simp only [D, hfin] at hD0 hD1 hD2 hD3 hD4 hD5 ho0 ho1 ho2 ho3 ho4 ho5
    simp only [D, hfin] at hso0 hso1 hso2 hso3 hso4 hso5
    have hvan := det3_frac hD0 hD1 hD2 hD3 hD4 hD5
      (det3_vanishes (z 0) (z 1) (z 2) (z 3) (z 4) (z 5))
    dsimp only [A, B, C]
    change (star (oO 0) - star (oO 3)) *
        ((-(oO 1 - oO 4)) * (oO 2 * star (oO 5) - star (oO 2) * oO 5) -
          (-(oO 2 - oO 5)) * (oO 1 * star (oO 4) - star (oO 1) * oO 4)) -
      (-(oO 0 - oO 3)) *
        ((star (oO 1) - star (oO 4)) * (oO 2 * star (oO 5) - star (oO 2) * oO 5) -
          (star (oO 2) - star (oO 5)) * (oO 1 * star (oO 4) - star (oO 1) * oO 4)) +
      (oO 0 * star (oO 3) - star (oO 0) * oO 3) *
        ((star (oO 1) - star (oO 4)) * (-(oO 2 - oO 5)) -
          (star (oO 2) - star (oO 5)) * (-(oO 1 - oO 4))) = 0
    rw [hso0, hso1, hso2, hso3, hso4, hso5, ho0, ho1, ho2, ho3, ho4, ho5]
    exact hvan
  have hsA : ∀ k : Fin 6, star (A k) = -B k := fun k => by
    simp only [A, B, star_sub, star_star, neg_neg]
  have hsC : ∀ k : Fin 6, star (C k) = -C k := fun k => by
    simp only [C, star_sub, star_mul, star_star]
    ring
  have hadd0 : (0 : Fin 6) + 3 = 3 := by decide
  have hadd1 : (1 : Fin 6) + 3 = 4 := by decide
  have hadd2 : (2 : Fin 6) + 3 = 5 := by decide
  by_cases h01 : A 0 * B 1 - A 1 * B 0 = 0
  · by_cases h02 : A 0 * B 2 - A 2 * B 0 = 0
    · right
      exact ⟨parallel_of_complex_det_zero c hR0 hO03 hO14 h01,
        parallel_of_complex_det_zero c hR0 hO03 hO25 h02⟩
    · left
      have hdet' :
          A 0 * (B 2 * C 1 - B 1 * C 2) - B 0 * (A 2 * C 1 - A 1 * C 2) +
            C 0 * (A 2 * B 1 - A 1 * B 2) = 0 := by
        linear_combination -hdet0
      obtain ⟨x, hx0, hx2, hx1⟩ :=
        solve_two_lines (hsA 0) (hsC 0) (hsA 2) (hsC 2) h02 hdet'
      refine ⟨psi c R x, ?_, ?_, ?_⟩
      · rw [mem_line_iff_complex c hR0 hO03, phi_psi c hR0]
        simp only [A, B, C, oO, hadd0] at hx0
        linear_combination hx0
      · rw [mem_line_iff_complex c hR0 hO14, phi_psi c hR0]
        simp only [A, B, C, oO, hadd1] at hx1
        linear_combination hx1
      · rw [mem_line_iff_complex c hR0 hO25, phi_psi c hR0]
        simp only [A, B, C, oO, hadd2] at hx2
        linear_combination hx2
  · left
    obtain ⟨x, hx0, hx1, hx2⟩ :=
      solve_two_lines (hsA 0) (hsC 0) (hsA 1) (hsC 1) h01 hdet0
    refine ⟨psi c R x, ?_, ?_, ?_⟩
    · rw [mem_line_iff_complex c hR0 hO03, phi_psi c hR0]
      simp only [A, B, C, oO, hadd0] at hx0
      linear_combination hx0
    · rw [mem_line_iff_complex c hR0 hO14, phi_psi c hR0]
      simp only [A, B, C, oO, hadd1] at hx1
      linear_combination hx1
    · rw [mem_line_iff_complex c hR0 hO25, phi_psi c hR0]
      simp only [A, B, C, oO, hadd2] at hx2
      linear_combination hx2
