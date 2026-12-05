import OMAStatements.S_mo_503649

namespace OMA.P_mo_503649

private noncomputable def pEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * pEval cs x

private noncomputable def pDeriv : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _ :: cs, x => pEval cs x + x * pDeriv cs x

private lemma hasDerivAt_pEval (a : List ℝ) (x : ℝ) :
    HasDerivAt (pEval a) (pDeriv a x) x := by
  induction a with
  | nil => simpa [pEval, pDeriv] using hasDerivAt_const x 0
  | cons c cs ih =>
    refine ((hasDerivAt_id x).mul ih |>.const_add c).congr_deriv ?_
    simp [pDeriv]

private lemma rpow_split {y e : ℝ} (hy : 0 < y) :
    y ^ e = y ^ (e - 1) * y := by
  conv_lhs => rw [show e = (e - 1) + 1 by ring, Real.rpow_add hy, Real.rpow_one]

private lemma hasDerivAt_shift_rpow (j e x : ℝ) (hx : 0 < x + j) :
    HasDerivAt (fun t => (t + j) ^ e) (e * (x + j) ^ (e - 1)) x := by
  simpa using ((hasDerivAt_id x).add_const j).rpow_const (Or.inl hx.ne')

private lemma hasDerivAt_rpow_poly_div {j e x : ℝ} (a d : List ℝ)
    (hj : 0 < x + j) (hd : pEval d x ≠ 0) :
    HasDerivAt (fun t => (t + j) ^ e * (pEval a t / pEval d t))
      (((x + j) ^ (e - 1) / (pEval d x) ^ 2) *
        ((pDeriv a x * pEval d x - pEval a x * pDeriv d x) * (x + j) +
          e * pEval a x * pEval d x)) x := by
  have h1 := (hasDerivAt_shift_rpow j e x hj).mul ((hasDerivAt_pEval a x).div (hasDerivAt_pEval d x) hd)
  refine h1.congr_deriv ?_
  dsimp
  have hs : (x + j) ^ e = (x + j) ^ (e - 1) * (x + j) := rpow_split hj
  rw [hs]
  field_simp
  ring

private lemma hasDerivAt_rpow2_poly_div {j k e x : ℝ} (a d : List ℝ)
    (hj : 0 < x + j) (hk : 0 < x + k) (hd : pEval d x ≠ 0) :
    HasDerivAt (fun t => (t + j) ^ e * (t + k) ^ e * (pEval a t / pEval d t))
      (((x + j) ^ (e - 1) * (x + k) ^ (e - 1) / (pEval d x) ^ 2) *
        ((pDeriv a x * pEval d x - pEval a x * pDeriv d x) * (x + j) * (x + k) +
          e * pEval a x * pEval d x * ((x + k) + (x + j)))) x := by
  have h12 := (hasDerivAt_shift_rpow j e x hj).mul (hasDerivAt_shift_rpow k e x hk)
  have h := h12.mul ((hasDerivAt_pEval a x).div (hasDerivAt_pEval d x) hd)
  refine h.congr_deriv ?_
  dsimp
  have hsj : (x + j) ^ e = (x + j) ^ (e - 1) * (x + j) := rpow_split hj
  have hsk : (x + k) ^ e = (x + k) ^ (e - 1) * (x + k) := rpow_split hk
  rw [hsj, hsk]
  field_simp
  ring

private lemma rolle_step {n : ℕ} {g G W : ℝ → ℝ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (hpos : ∀ i, 0 < t i) (hg : ∀ i, g (t i) = 0)
    (hd : ∀ x > 0, HasDerivAt g (W x * G x) x) (hW : ∀ x > 0, W x ≠ 0) :
    ∃ t' : Fin n → ℝ, StrictMono t' ∧ (∀ i, 0 < t' i) ∧ (∀ i, G (t' i) = 0) := by
  have hstep : ∀ i : Fin n, ∃ y ∈ Set.Ioo (t i.castSucc) (t i.succ), G y = 0 := by
    intro i
    have hab : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn g (Set.Icc (t i.castSucc) (t i.succ)) := fun y hy =>
      (hd y (lt_of_lt_of_le (hpos i.castSucc) hy.1)).continuousAt.continuousWithinAt
    have hfa : g (t i.castSucc) = g (t i.succ) := by rw [hg, hg]
    obtain ⟨y, hy, hderiv⟩ := exists_deriv_eq_zero hab hcont hfa
    have hy_pos : 0 < y := (hpos i.castSucc).trans hy.1
    rw [(hd y hy_pos).deriv] at hderiv
    exact ⟨y, hy, (mul_eq_zero.mp hderiv).resolve_left (hW y hy_pos)⟩
  choose t' ht_mem ht_zero using hstep
  refine ⟨t', ?_, fun i => (hpos i.castSucc).trans (ht_mem i).1, ht_zero⟩
  intro i j hij
  exact (ht_mem i).2.trans_le ((ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (ht_mem j).1).le

private noncomputable def c11 : List ℝ := [7, 2]
private noncomputable def c12 : List ℝ := [26, 18, 3]
private noncomputable def c13 : List ℝ := [50, 70, 30, 4]
private noncomputable def c20 (u : ℝ) : List ℝ := [7 * u + 6, 2 * u + 2]
private noncomputable def c21 (u : ℝ) : List ℝ := [130 * u + 108, 142 * u + 126, 51 * u + 48, 6 * u + 6]
private noncomputable def c22 (u : ℝ) : List ℝ :=
  [550 * u + 420, 1370 * u + 1130, 1320 * u + 1152, 614 * u + 562, 138 * u + 132, 12 * u + 12]
private noncomputable def c30 (u : ℝ) : List ℝ :=
  [910 * u ^ 3 + 2094 * u ^ 2 + 1628 * u + 432,
   1254 * u ^ 3 + 3118 * u ^ 2 + 2588 * u + 720,
   641 * u ^ 3 + 1707 * u ^ 2 + 1510 * u + 444,
   144 * u ^ 3 + 408 * u ^ 2 + 384 * u + 120,
   12 * u ^ 3 + 36 * u ^ 2 + 36 * u + 12]
private noncomputable def c31 (u : ℝ) : List ℝ :=
  [11550 * u ^ 3 + 24150 * u ^ 2 + 17220 * u + 4320,
   39770 * u ^ 3 + 89350 * u ^ 2 + 67716 * u + 17568,
   57320 * u ^ 3 + 136770 * u ^ 2 + 109354 * u + 29496,
   44774 * u ^ 3 + 112602 * u ^ 2 + 94504 * u + 26544,
   20458 * u ^ 3 + 53968 * u ^ 2 + 47398 * u + 13872,
   5468 * u ^ 3 + 15084 * u ^ 2 + 13840 * u + 4224,
   792 * u ^ 3 + 2280 * u ^ 2 + 2184 * u + 696,
   48 * u ^ 3 + 144 * u ^ 2 + 144 * u + 48]
private noncomputable def P40 (u x : ℝ) : ℝ :=
  576 * x ^ 11 * u ^ 7 + 4032 * x ^ 11 * u ^ 6 + 12096 * x ^ 11 * u ^ 5 + 20160 * x ^ 11 * u ^ 4 +
  20160 * x ^ 11 * u ^ 3 + 12096 * x ^ 11 * u ^ 2 + 4032 * x ^ 11 * u + 576 * x ^ 11 +
  16416 * x ^ 10 * u ^ 7 + 111744 * x ^ 10 * u ^ 6 + 325728 * x ^ 10 * u ^ 5 +
  527040 * x ^ 10 * u ^ 4 + 511200 * x ^ 10 * u ^ 3 + 297216 * x ^ 10 * u ^ 2 +
  95904 * x ^ 10 * u + 13248 * x ^ 10 + 210432 * x ^ 9 * u ^ 7 + 1390944 * x ^ 9 * u ^ 6 +
  3934752 * x ^ 9 * u ^ 5 + 6174720 * x ^ 9 * u ^ 4 + 5805120 * x ^ 9 * u ^ 3 +
  3269472 * x ^ 9 * u ^ 2 + 1021344 * x ^ 9 * u + 136512 * x ^ 9 + 1600752 * x ^ 8 * u ^ 7 +
  10257528 * x ^ 8 * u ^ 6 + 28119696 * x ^ 8 * u ^ 5 + 42749712 * x ^ 8 * u ^ 4 +
  38926128 * x ^ 8 * u ^ 3 + 21229944 * x ^ 8 * u ^ 2 + 6421776 * x ^ 8 * u + 831168 * x ^ 8 +
  8025076 * x ^ 7 * u ^ 7 + 49755892 * x ^ 7 * u ^ 6 + 131964316 * x ^ 7 * u ^ 5 +
  194108692 * x ^ 7 * u ^ 4 + 171042448 * x ^ 7 * u ^ 3 + 90306568 * x ^ 7 * u ^ 2 +
  26458800 * x ^ 7 * u + 3319488 * x ^ 7 + 27826466 * x ^ 6 * u ^ 7 + 166545922 * x ^ 6 * u ^ 6 +
  426534746 * x ^ 6 * u ^ 5 + 606143806 * x ^ 6 * u ^ 4 + 516412700 * x ^ 6 * u ^ 3 +
  263884264 * x ^ 6 * u ^ 2 + 74922192 * x ^ 6 * u + 9122112 * x ^ 6 + 68061666 * x ^ 5 * u ^ 7 +
  392169490 * x ^ 5 * u ^ 6 + 967656154 * x ^ 5 * u ^ 5 + 1326346206 * x ^ 5 * u ^ 4 +
  1091537252 * x ^ 5 * u ^ 3 + 539765168 * x ^ 5 * u ^ 2 + 148609344 * x ^ 5 * u +
  17583552 * x ^ 5 + 117370976 * x ^ 4 * u ^ 7 + 648938072 * x ^ 4 * u ^ 6 +
  1538562100 * x ^ 4 * u ^ 5 + 2030271804 * x ^ 4 * u ^ 4 + 1612523352 * x ^ 4 * u ^ 3 +
  771747352 * x ^ 4 * u ^ 2 + 206251152 * x ^ 4 * u + 23750208 * x ^ 4 + 139779390 * x ^ 3 * u ^ 7 +
  738632158 * x ^ 3 * u ^ 6 + 1677317126 * x ^ 3 * u ^ 5 + 2126421506 * x ^ 3 * u ^ 4 +
  1628703748 * x ^ 3 * u ^ 3 + 754844760 * x ^ 3 * u ^ 2 + 196107408 * x ^ 3 * u +
  22007808 * x ^ 3 + 109436330 * x ^ 2 * u ^ 7 + 550005310 * x ^ 2 * u ^ 6 +
  1191658782 * x ^ 2 * u ^ 5 + 1448051118 * x ^ 2 * u ^ 4 + 1069167724 * x ^ 2 * u ^ 3 +
  480498536 * x ^ 2 * u ^ 2 + 121609968 * x ^ 2 * u + 13312512 * x ^ 2 + 50674400 * x * u ^ 7 +
  240757380 * x * u ^ 6 + 495358680 * x * u ^ 5 + 575576924 * x * u ^ 4 +
  409836568 * x * u ^ 3 + 179092048 * x * u ^ 2 + 44293152 * x * u + 4727808 * x +
  10510500 * u ^ 7 + 46848200 * u ^ 6 + 91009180 * u ^ 5 + 100889320 * u ^ 4 +
  69422864 * u ^ 3 + 29651040 * u ^ 2 + 7197696 * u + 746496

private lemma p20_pos {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < pEval (c20 u) x := by
  simp only [c20, pEval]; positivity

private lemma p30_pos {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < pEval (c30 u) x := by
  simp only [c30, pEval]; positivity

private lemma p40_pos {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < P40 u x := by
  simp only [P40]; positivity

theorem main_proof :
    ∀ (r : ℝ), 1 < r →
      ∀ (x : Fin 5 → ℝ), StrictMono x → (∀ i, 0 < x i) →
        (Matrix.of fun i j : Fin 5 => OMA.S_mo_503649.basis r j (x i)).det ≠ 0 := by
  intro r hr x hx hxpos hdet
  set M := Matrix.of fun i j : Fin 5 => OMA.S_mo_503649.basis r j (x i)
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set u : ℝ := r - 1
  have hu : 0 < u := sub_pos.mpr hr
  let g0 : ℝ → ℝ := fun t => c 0 + c 1 * (t + 4) ^ r + c 2 * ((t + 4) ^ r * (t + 3) ^ r) +
    c 3 * ((t + 4) ^ r * (t + 3) ^ r * (t + 2) ^ r) +
    c 4 * ((t + 4) ^ r * (t + 3) ^ r * (t + 2) ^ r * (t + 1) ^ r)
  let g1 : ℝ → ℝ := fun t => c 1 + c 2 * ((t + 3) ^ u * pEval c11 t) +
    c 3 * ((t + 3) ^ u * (t + 2) ^ u * pEval c12 t) +
    c 4 * ((t + 3) ^ u * (t + 2) ^ u * (t + 1) ^ u * pEval c13 t)
  let g2 : ℝ → ℝ := fun t => c 2 * pEval (c20 u) t +
    c 3 * ((t + 2) ^ (u - 1) * pEval (c21 u) t) +
    c 4 * ((t + 2) ^ (u - 1) * (t + 1) ^ (u - 1) * pEval (c22 u) t)
  let g3 : ℝ → ℝ := fun t => c 3 * pEval (c30 u) t +
    c 4 * ((t + 1) ^ (u - 2) * pEval (c31 u) t)
  let g4 : ℝ → ℝ := fun t => c 4 * P40 u t
  have hg0 : ∀ i, g0 (x i) = 0 := by
    intro i
    have hi := congr_fun hMc i
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
      OMA.S_mo_503649.basis, Pi.zero_apply] at hi
    dsimp [g0]; linarith
  have hd0 : ∀ t > 0, HasDerivAt g0 (r * (t + 4) ^ u * g1 t) t := by
    intro t ht
    have h4 := hasDerivAt_shift_rpow 4 r t (by linarith)
    have h3 := hasDerivAt_shift_rpow 3 r t (by linarith)
    have h2 := hasDerivAt_shift_rpow 2 r t (by linarith)
    have h1 := hasDerivAt_shift_rpow 1 r t (by linarith)
    have d0 := hasDerivAt_const t (c 0)
    have d1 := (hasDerivAt_const t (c 1)).mul h4
    have d2 := (hasDerivAt_const t (c 2)).mul (h4.mul h3)
    have d3 := (hasDerivAt_const t (c 3)).mul ((h4.mul h3).mul h2)
    have d4 := (hasDerivAt_const t (c 4)).mul (((h4.mul h3).mul h2).mul h1)
    refine ((((d0.add d1).add d2).add d3).add d4).congr_deriv ?_
    have hs4 : (t + 4) ^ r = (t + 4) ^ u * (t + 4) := by
      simpa [u] using rpow_split (e := r) (by linarith)
    have hs3 : (t + 3) ^ r = (t + 3) ^ u * (t + 3) := by
      simpa [u] using rpow_split (e := r) (by linarith)
    have hs2 : (t + 2) ^ r = (t + 2) ^ u * (t + 2) := by
      simpa [u] using rpow_split (e := r) (by linarith)
    have hs1 : (t + 1) ^ r = (t + 1) ^ u * (t + 1) := by
      simpa [u] using rpow_split (e := r) (by linarith)
    dsimp [g1, c11, c12, c13, pEval]
    conv_lhs => rw [hs4, hs3, hs2, hs1]
    rw [show r - 1 = u from rfl]
    ring
  obtain ⟨x1, hx1, hx1_pos, hg1⟩ := rolle_step hx hxpos hg0 hd0 (fun t ht => by positivity)
  have hd1 : ∀ t > 0, HasDerivAt g1 ((t + 3) ^ (u - 1) * g2 t) t := by
    intro t ht
    have d1 := hasDerivAt_const t (c 1)
    have h3 := hasDerivAt_shift_rpow 3 u t (by linarith)
    have h2 := hasDerivAt_shift_rpow 2 u t (by linarith)
    have h1 := hasDerivAt_shift_rpow 1 u t (by linarith)
    have d2 := (hasDerivAt_const t (c 2)).mul (h3.mul (hasDerivAt_pEval c11 t))
    have d3 := (hasDerivAt_const t (c 3)).mul ((h3.mul h2).mul (hasDerivAt_pEval c12 t))
    have d4 := (hasDerivAt_const t (c 4)).mul (((h3.mul h2).mul h1).mul (hasDerivAt_pEval c13 t))
    refine (((d1.add d2).add d3).add d4).congr_deriv ?_
    have hs3 : (t + 3) ^ u = (t + 3) ^ (u - 1) * (t + 3) := rpow_split (by linarith)
    have hs2 : (t + 2) ^ u = (t + 2) ^ (u - 1) * (t + 2) := rpow_split (by linarith)
    have hs1 : (t + 1) ^ u = (t + 1) ^ (u - 1) * (t + 1) := rpow_split (by linarith)
    dsimp [g2, c11, c12, c13, c20, c21, c22, pEval, pDeriv]
    conv_lhs => rw [hs3, hs2, hs1]
    ring
  obtain ⟨x2, hx2, hx2_pos, hg2⟩ := rolle_step hx1 hx1_pos hg1 hd1 (fun t ht => by positivity)
  let h2 : ℝ → ℝ := fun t => g2 t / pEval (c20 u) t
  have hh2 : ∀ i, h2 (x2 i) = 0 := fun i => by simp [h2, hg2 i]
  have hdh2 : ∀ t > 0, HasDerivAt h2 (((t + 2) ^ (u - 2) / (pEval (c20 u) t) ^ 2) * g3 t) t := by
    intro t ht
    have hd20 : pEval (c20 u) t ≠ 0 := (p20_pos hu ht).ne'
    have heq : ∀ s, pEval (c20 u) s ≠ 0 → h2 s = c 2 +
        c 3 * ((s + 2) ^ (u - 1) * (pEval (c21 u) s / pEval (c20 u) s)) +
        c 4 * ((s + 2) ^ (u - 1) * (s + 1) ^ (u - 1) * (pEval (c22 u) s / pEval (c20 u) s)) := by
      intro s hs
      dsimp [h2, g2]
      field_simp
    have d21 := hasDerivAt_rpow_poly_div (j := 2) (e := u - 1) (c21 u) (c20 u) (by linarith) hd20
    have d22 := hasDerivAt_rpow2_poly_div (j := 2) (k := 1) (e := u - 1) (c22 u) (c20 u)
      (by linarith) (by linarith) hd20
    have dsum := ((hasDerivAt_const t (c 2)).add ((hasDerivAt_const t (c 3)).mul d21)).add
      ((hasDerivAt_const t (c 4)).mul d22)
    have hcongr : (fun s => c 2 + c 3 * ((s + 2) ^ (u - 1) * (pEval (c21 u) s / pEval (c20 u) s)) +
          c 4 * ((s + 2) ^ (u - 1) * (s + 1) ^ (u - 1) * (pEval (c22 u) s / pEval (c20 u) s))) =ᶠ[nhds t]
        h2 := by
      filter_upwards [(hasDerivAt_pEval (c20 u) t).continuousAt.eventually_ne hd20] with s hs
      exact (heq s hs).symm
    refine (dsum.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    rw [show (u - 1 - 1 : ℝ) = u - 2 by ring]
    field_simp
    simp only [g3, c20, c21, c22, c30, c31, pEval, pDeriv]
    ring
  obtain ⟨x3, hx3, hx3_pos, hg3⟩ := rolle_step hx2 hx2_pos hh2 hdh2
    (fun t ht => div_ne_zero (by positivity) (pow_ne_zero 2 (p20_pos hu ht).ne'))
  let h3 : ℝ → ℝ := fun t => g3 t / pEval (c30 u) t
  have hh3 : ∀ i, h3 (x3 i) = 0 := fun i => by simp [h3, hg3 i]
  have hdh3 : ∀ t > 0, HasDerivAt h3 (((t + 1) ^ (u - 3) / (pEval (c30 u) t) ^ 2) * g4 t) t := by
    intro t ht
    have hd30 : pEval (c30 u) t ≠ 0 := (p30_pos hu ht).ne'
    have heq : ∀ s, pEval (c30 u) s ≠ 0 →
        h3 s = c 3 + c 4 * ((s + 1) ^ (u - 2) * (pEval (c31 u) s / pEval (c30 u) s)) := by
      intro s hs
      dsimp [h3, g3]
      field_simp
    have d31 := hasDerivAt_rpow_poly_div (j := 1) (e := u - 2) (c31 u) (c30 u) (by linarith) hd30
    have dsum := (hasDerivAt_const t (c 3)).add ((hasDerivAt_const t (c 4)).mul d31)
    have hcongr : (fun s => c 3 + c 4 * ((s + 1) ^ (u - 2) * (pEval (c31 u) s / pEval (c30 u) s))) =ᶠ[nhds t]
        h3 := by
      filter_upwards [(hasDerivAt_pEval (c30 u) t).continuousAt.eventually_ne hd30] with s hs
      exact (heq s hs).symm
    refine (dsum.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    rw [show (u - 2 - 1 : ℝ) = u - 3 by ring]
    field_simp
    simp only [g4, c30, c31, P40, pEval, pDeriv]
    ring
  obtain ⟨x4, _, hx4_pos, hg4⟩ := rolle_step hx3 hx3_pos hh3 hdh3
    (fun t ht => div_ne_zero (by positivity) (pow_ne_zero 2 (p30_pos hu ht).ne'))
  have hc4 : c 4 = 0 :=
    (mul_eq_zero.mp (hg4 0)).resolve_right (p40_pos hu (hx4_pos 0)).ne'
  have hc3 : c 3 = 0 := by
    have h := hg3 0
    dsimp [g3] at h
    rw [hc4, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (p30_pos hu (hx3_pos 0)).ne'
  have hc2 : c 2 = 0 := by
    have h := hg2 0
    dsimp [g2] at h
    rw [hc3, hc4, zero_mul, zero_mul, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (p20_pos hu (hx2_pos 0)).ne'
  have hc1 : c 1 = 0 := by
    have h := hg1 0
    dsimp [g1] at h
    simpa [hc2, hc3, hc4] using h
  have hc0 : c 0 = 0 := by
    have h := hg0 0
    dsimp [g0] at h
    simpa [hc1, hc2, hc3, hc4] using h
  apply hc_ne
  ext i
  fin_cases i <;> assumption

end OMA.P_mo_503649

theorem OMA.solution : type_of% @OMA.S_mo_503649.main := OMA.P_mo_503649.main_proof
