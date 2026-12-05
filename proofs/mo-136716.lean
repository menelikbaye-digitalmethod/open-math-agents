import OMAStatements.S_mo_136716

open scoped BigOperators ComplexConjugate

noncomputable section

private def t2 (x : ℝ) : ℝ := 2*x^2-1
private def t3 (x : ℝ) : ℝ := 4*x^3-3*x
private def t4 (x : ℝ) : ℝ := 8*x^4-8*x^2+1
private def t5 (x : ℝ) : ℝ := 16*x^5-20*x^3+5*x

private def pairP (x : ℝ) : ℝ :=
  129/100 - (827/1000)*x - (761/5000)*t2 x - (23/400)*t3 x -
    (259/10000)*t4 x - (21/2000)*t5 x

private def headP (x : ℝ) : ℝ :=
  1323/1000 - (759/1000)*x + (761/5000)*(-610/1000)*t2 x +
    (23/400)*(-232/1000)*t3 x + (259/10000)*(55/1000)*t4 x +
    (21/2000)*(236/1000)*t5 x

-- On each subinterval [l, r], the scaled gap is expressed in the basis
-- (d - l)^k * (r - d)^(10 - k), with nonnegative integer coefficients.
-- The identities are checked by ring.
private theorem pair_poly_bound (d : ℝ) (h0 : 0 ≤ d) (h2 : d ≤ 2) :
    0 ≤ pairP (1 - d ^ 2 / 2) - d := by
  by_cases hcut1 : d ≤ (1 / 2)
  · have hR : 0 ≤ (1 / 2) - d := sub_nonneg.mpr hcut1
    let p : ℝ :=
      4442112 * ((1 / 2) - d) ^ 10 +
      34181120 * d ^ 1 * ((1 / 2) - d) ^ 9 +
      114468352 * d ^ 2 * ((1 / 2) - d) ^ 8 +
      218279936 * d ^ 3 * ((1 / 2) - d) ^ 7 +
      260230528 * d ^ 4 * ((1 / 2) - d) ^ 6 +
      200323328 * d ^ 5 * ((1 / 2) - d) ^ 5 +
      99250592 * d ^ 6 * ((1 / 2) - d) ^ 4 +
      30648960 * d ^ 7 * ((1 / 2) - d) ^ 3 +
      5603532 * d ^ 8 * ((1 / 2) - d) ^ 2 +
      607384 * d ^ 9 * ((1 / 2) - d) ^ 1 +
      45717 * d ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 20000 * (pairP (1 - d ^ 2 / 2) - d) = p := by
      unfold pairP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  by_cases hcut2 : d ≤ 1
  · have hL : 0 ≤ d - (1 / 2) := sub_nonneg.mpr (le_of_not_ge hcut1)
    have hR : 0 ≤ 1 - d := sub_nonneg.mpr hcut2
    let p : ℝ :=
      45717 * (1 - d) ^ 10 +
      306956 * (d - (1 / 2)) ^ 1 * (1 - d) ^ 9 +
      2899680 * (d - (1 / 2)) ^ 2 * (1 - d) ^ 8 +
      15432576 * (d - (1 / 2)) ^ 3 * (1 - d) ^ 7 +
      43207808 * (d - (1 / 2)) ^ 4 * (1 - d) ^ 6 +
      70729216 * (d - (1 / 2)) ^ 5 * (1 - d) ^ 5 +
      71744000 * (d - (1 / 2)) ^ 6 * (1 - d) ^ 4 +
      45754368 * (d - (1 / 2)) ^ 7 * (1 - d) ^ 3 +
      17859840 * (d - (1 / 2)) ^ 8 * (1 - d) ^ 2 +
      3898368 * (d - (1 / 2)) ^ 9 * (1 - d) ^ 1 +
      364544 * (d - (1 / 2)) ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 20000 * (pairP (1 - d ^ 2 / 2) - d) = p := by
      unfold pairP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  by_cases hcut3 : d ≤ (3 / 2)
  · have hL : 0 ≤ d - 1 := sub_nonneg.mpr (le_of_not_ge hcut2)
    have hR : 0 ≤ (3 / 2) - d := sub_nonneg.mpr hcut3
    let p : ℝ :=
      364544 * ((3 / 2) - d) ^ 10 +
      3392512 * (d - 1) ^ 1 * ((3 / 2) - d) ^ 9 +
      13307136 * (d - 1) ^ 2 * ((3 / 2) - d) ^ 8 +
      28600320 * (d - 1) ^ 3 * ((3 / 2) - d) ^ 7 +
      36649472 * (d - 1) ^ 4 * ((3 / 2) - d) ^ 6 +
      28613120 * (d - 1) ^ 5 * ((3 / 2) - d) ^ 5 +
      13604992 * (d - 1) ^ 6 * ((3 / 2) - d) ^ 4 +
      4257920 * (d - 1) ^ 7 * ((3 / 2) - d) ^ 3 +
      1279456 * (d - 1) ^ 8 * ((3 / 2) - d) ^ 2 +
      406132 * (d - 1) ^ 9 * ((3 / 2) - d) ^ 1 +
      64509 * (d - 1) ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 20000 * (pairP (1 - d ^ 2 / 2) - d) = p := by
      unfold pairP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  by_cases hcut4 : d ≤ (7 / 4)
  · have hL : 0 ≤ d - (3 / 2) := sub_nonneg.mpr (le_of_not_ge hcut3)
    have hR : 0 ≤ (7 / 4) - d := sub_nonneg.mpr hcut4
    let p : ℝ :=
      66057216 * ((7 / 4) - d) ^ 10 +
      782918656 * (d - (3 / 2)) ^ 1 * ((7 / 4) - d) ^ 9 +
      4208649472 * (d - (3 / 2)) ^ 2 * ((7 / 4) - d) ^ 8 +
      13295541248 * (d - (3 / 2)) ^ 3 * ((7 / 4) - d) ^ 7 +
      27059347072 * (d - (3 / 2)) ^ 4 * ((7 / 4) - d) ^ 6 +
      36843432320 * (d - (3 / 2)) ^ 5 * ((7 / 4) - d) ^ 5 +
      33850255136 * (d - (3 / 2)) ^ 6 * ((7 / 4) - d) ^ 4 +
      20657480640 * (d - (3 / 2)) ^ 7 * ((7 / 4) - d) ^ 3 +
      7991855268 * (d - (3 / 2)) ^ 8 * ((7 / 4) - d) ^ 2 +
      1765927588 * (d - (3 / 2)) ^ 9 * ((7 / 4) - d) ^ 1 +
      169136393 * (d - (3 / 2)) ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 20000 * (pairP (1 - d ^ 2 / 2) - d) = p := by
      unfold pairP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  have hL : 0 ≤ d - (7 / 4) := sub_nonneg.mpr (le_of_not_ge hcut4)
  have hR : 0 ≤ 2 - d := sub_nonneg.mpr h2
  let p : ℝ :=
    169136393 * (2 - d) ^ 10 +
    1616800272 * (d - (7 / 4)) ^ 1 * (2 - d) ^ 9 +
    6649709424 * (d - (7 / 4)) ^ 2 * (2 - d) ^ 8 +
    15289568256 * (d - (7 / 4)) ^ 3 * (2 - d) ^ 7 +
    21328257536 * (d - (7 / 4)) ^ 4 * (2 - d) ^ 6 +
    18288271360 * (d - (7 / 4)) ^ 5 * (2 - d) ^ 5 +
    9396740096 * (d - (7 / 4)) ^ 6 * (2 - d) ^ 4 +
    3006529536 * (d - (7 / 4)) ^ 7 * (2 - d) ^ 3 +
    1080950784 * (d - (7 / 4)) ^ 8 * (2 - d) ^ 2 +
    568328192 * (d - (7 / 4)) ^ 9 * (2 - d) ^ 1 +
    144703488 * (d - (7 / 4)) ^ 10
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have he : 20000 * (pairP (1 - d ^ 2 / 2) - d) = p := by
    unfold pairP t2 t3 t4 t5 p
    ring
  rw [← he] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

private theorem head_poly_bound (d : ℝ) (h0 : 0 ≤ d) (h2 : d ≤ 2) :
    0 ≤ headP (1 - d ^ 2 / 2) - d := by
  by_cases hcut1 : d ≤ 1
  · have hR : 0 ≤ 1 - d := sub_nonneg.mpr hcut1
    let p : ℝ :=
      1846882 * (1 - d) ^ 10 +
      14468820 * d ^ 1 * (1 - d) ^ 9 +
      49441062 * d ^ 2 * (1 - d) ^ 8 +
      96276816 * d ^ 3 * (1 - d) ^ 7 +
      117082652 * d ^ 4 * (1 - d) ^ 6 +
      91725192 * d ^ 5 * (1 - d) ^ 5 +
      46256928 * d ^ 6 * (1 - d) ^ 4 +
      14684704 * d ^ 7 * (1 - d) ^ 3 +
      2808323 * d ^ 8 * (1 - d) ^ 2 +
      300422 * d ^ 9 * (1 - d) ^ 1 +
      15151 * d ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 4000000 * (headP (1 - d ^ 2 / 2) - d) = p := by
      unfold headP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  by_cases hcut2 : d ≤ (3 / 2)
  · have hL : 0 ≤ d - 1 := sub_nonneg.mpr (le_of_not_ge hcut1)
    have hR : 0 ≤ (3 / 2) - d := sub_nonneg.mpr hcut2
    let p : ℝ :=
      3878656 * ((3 / 2) - d) ^ 10 +
      19725824 * (d - 1) ^ 1 * ((3 / 2) - d) ^ 9 +
      53317376 * (d - 1) ^ 2 * ((3 / 2) - d) ^ 8 +
      142961920 * (d - 1) ^ 3 * ((3 / 2) - d) ^ 7 +
      350991264 * (d - 1) ^ 4 * ((3 / 2) - d) ^ 6 +
      586836288 * (d - 1) ^ 5 * ((3 / 2) - d) ^ 5 +
      612727904 * (d - 1) ^ 6 * ((3 / 2) - d) ^ 4 +
      392598480 * (d - 1) ^ 7 * ((3 / 2) - d) ^ 3 +
      149655261 * (d - 1) ^ 8 * ((3 / 2) - d) ^ 2 +
      31227774 * (d - 1) ^ 9 * ((3 / 2) - d) ^ 1 +
      2778586 * (d - 1) ^ 10
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have he : 1000000 * (headP (1 - d ^ 2 / 2) - d) = p := by
      unfold headP t2 t3 t4 t5 p
      ring
    rw [← he] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  have hL : 0 ≤ d - (3 / 2) := sub_nonneg.mpr (le_of_not_ge hcut2)
  have hR : 0 ≤ 2 - d := sub_nonneg.mpr h2
  let p : ℝ :=
    2778586 * (2 - d) ^ 10 +
    24343946 * (d - (3 / 2)) ^ 1 * (2 - d) ^ 9 +
    87700809 * (d - (3 / 2)) ^ 2 * (2 - d) ^ 8 +
    172528800 * (d - (3 / 2)) ^ 3 * (2 - d) ^ 7 +
    228723248 * (d - (3 / 2)) ^ 4 * (2 - d) ^ 6 +
    284508288 * (d - (3 / 2)) ^ 5 * (2 - d) ^ 5 +
    366431616 * (d - (3 / 2)) ^ 6 * (2 - d) ^ 4 +
    353628160 * (d - (3 / 2)) ^ 7 * (2 - d) ^ 3 +
    194907392 * (d - (3 / 2)) ^ 8 * (2 - d) ^ 2 +
    47012864 * (d - (3 / 2)) ^ 9 * (2 - d) ^ 1 +
    1479168 * (d - (3 / 2)) ^ 10
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have he : 1000000 * (headP (1 - d ^ 2 / 2) - d) = p := by
    unfold headP t2 t3 t4 t5 p
    ring
  rw [← he] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)


private theorem chord_re (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u * conj v).re = 1 - ‖u - v‖ ^ 2 / 2 := by
  have h := Complex.normSq_sub u v
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, hu, hv] at h
  linarith

private theorem chord_le (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ≤ 2 := by
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    _ = 2 := by rw [hu, hv]; norm_num

private theorem cheb_re (z : ℂ) (hz : ‖z‖ = 1) :
    t2 z.re = (z ^ 2).re ∧ t3 z.re = (z ^ 3).re ∧
      t4 z.re = (z ^ 4).re ∧ t5 z.re = (z ^ 5).re := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, one_pow, ← sq, ← sq] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [t2, t3, t4, t5, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
  · linear_combination -h
  · linear_combination (-3*z.re)*h
  · linear_combination (-7*z.re^2+z.im^2+1)*h
  · linear_combination (-15*z.re^3+5*z.re*z.im^2+5*z.re)*h

private theorem pair_bound (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ≤
      129/100 - (827/1000)*(u*conj v).re - (761/5000)*((u*conj v)^2).re -
        (23/400)*((u*conj v)^3).re - (259/10000)*((u*conj v)^4).re -
        (21/2000)*((u*conj v)^5).re := by
  have h := sub_nonneg.mp (pair_poly_bound _ (norm_nonneg _) (chord_le u v hu hv))
  rw [← chord_re u v hu hv, pairP] at h
  have hnorm : ‖u * conj v‖ = 1 := by simp [hu, hv]
  obtain ⟨h2, h3, h4, h5⟩ := cheb_re _ hnorm
  simpa only [h2, h3, h4, h5] using h

private theorem head_bound (u : ℂ) (hu : ‖u‖ = 1) :
    ‖u - 1‖ ≤ 1323/1000 - (759/1000)*u.re + (761/5000)*(-610/1000)*(u^2).re +
      (23/400)*(-232/1000)*(u^3).re + (259/10000)*(55/1000)*(u^4).re +
      (21/2000)*(236/1000)*(u^5).re := by
  have hx : u.re = 1 - ‖u - 1‖ ^ 2 / 2 := by simpa using chord_re u 1 hu norm_one
  have h := sub_nonneg.mp (head_poly_bound _ (norm_nonneg _) (chord_le u 1 hu norm_one))
  rw [← hx, headP] at h
  obtain ⟨h2, h3, h4, h5⟩ := cheb_re u hu
  simpa only [h2, h3, h4, h5] using h

-- The two-point harmonic average is the squared modulus of the corresponding moment.
private theorem pair_moment {ι : Type*} [Fintype ι] (w : ι → ℂ) (k : ℕ) :
    (𝔼 i, 𝔼 j, ((w i * conj (w j)) ^ k).re) =
      (𝔼 i, (w i ^ k).re) ^ 2 + (𝔼 i, (w i ^ k).im) ^ 2 := by
  simp only [mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, Finset.expect_add_distrib, ← Fintype.expect_mul_expect, pow_two]

private theorem circle_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hs : ∑ i, w i = 0) :
    (𝔼 i, ‖w i - 1‖) + (𝔼 i, 𝔼 j, ‖w i - w j‖) / 2 ≤ 2 := by
  have hRe : (𝔼 i, (w i).re) = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, ← Complex.re_sum, hs, Complex.zero_re, zero_div]
  have hIm : (𝔼 i, (w i).im) = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, ← Complex.im_sum, hs, Complex.zero_im, zero_div]
  have hHead : (𝔼 i, ‖w i - 1‖) ≤ _ :=
    Finset.expect_le_expect (fun i _ => head_bound (w i) (hw i))
  have hPair : (𝔼 i, 𝔼 j, ‖w i - w j‖) ≤ _ :=
    Finset.expect_le_expect (fun i _ =>
      Finset.expect_le_expect (fun j _ => pair_bound (w i) (w j) (hw i) (hw j)))
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const, hRe, mul_zero, sub_zero] at hHead
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const,
    pair_moment] at hPair
  have hFirst : (𝔼 i, 𝔼 j, (w i * conj (w j)).re) = 0 := by
    simpa only [pow_one, hRe, hIm, zero_pow (by decide : 2 ≠ 0), add_zero] using pair_moment w 1
  rw [hFirst, mul_zero, sub_zero] at hPair
  -- Complete the squares in the real moments; the imaginary moments only decrease the bound.
  have re_square (k : ℕ) (a : ℝ) : 0 ≤ ((𝔼 i, (w i ^ k).re) - a) ^ 2 := sq_nonneg _
  have im_square (k : ℕ) : 0 ≤ (𝔼 i, (w i ^ k).im) ^ 2 := sq_nonneg _
  nlinarith only [hHead, hPair, re_square 2 (-610/1000), re_square 3 (-232/1000),
    re_square 4 (55/1000), re_square 5 (236/1000),
    im_square 2, im_square 3, im_square 4, im_square 5]

theorem OMA.solution : type_of% @OMA.S_mo_136716.main := by
  intro n z hz hs
  let w (i : Fin (n + 1)) := z i * conj (z 0)
  have hw (i : Fin (n + 1)) : ‖w i‖ = 1 := by simp [w, hz]
  have hws : ∑ i, w i = 0 := by simp [w, ← Finset.sum_mul, hs]
  have hw0 : w 0 = 1 := by
    change z 0 * conj (z 0) = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  have hdist (i j : Fin (n + 1)) : ‖w i - w j‖ = ‖z i - z j‖ := by
    simp [w, ← sub_mul, hz]
  have h := circle_bound w hw hws
  simp_rw [← hw0, hdist, norm_sub_rev _ (z 0)] at h
  let f (i j : Fin (n + 1)) := if i < j then ‖z i - z j‖ else 0
  have hsplit (i j : Fin (n + 1)) : f i j + f j i = ‖z i - z j‖ := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f, hij, hij.asymm]
    · simp [f]
    · simp [f, hji, hji.asymm, norm_sub_rev]
  have hsum : (∑ i, ∑ j, ‖z i - z j‖) = 2 * (∑ i, ∑ j, f i j) := by
    simp_rw [← hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => f j i), two_mul]
  simp_rw [Fintype.expect_eq_sum_div_card] at h
  rw [← Finset.sum_div, div_div, div_div, hsum] at h
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  change _ + (∑ i, ∑ j, f i j) / ((n : ℝ) + 1)^2 ≤ _
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  convert h using 1
  field_simp
