import OMAStatements.S_oeis_a272678

open Set Filter Topology

namespace OMA.S_oeis_a272678

private def Hit (m j : ℕ) : Prop :=
  ∃ r : ℕ, m * 10 ^ j ≤ r ^ 2 ∧ r ^ 2 < (m + 1) * 10 ^ j

private theorem hit_below_even (m j H : ℕ) (hm : 0 < m) (hbase : 10 ^ j = 2 * H)
    (hsize : m * 10 ^ j ≤ H ^ 2) : Hit m j := by
  let r := (m * 10 ^ j - 1).sqrt
  have hpos : 0 < m * 10 ^ j := by positivity
  have hlo : r ^ 2 < m * 10 ^ j := by
    have h := Nat.sqrt_le' (m * 10 ^ j - 1)
    dsimp [r]
    omega
  have hup : m * 10 ^ j ≤ (r + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (m * 10 ^ j - 1)
    change m * 10 ^ j - 1 < (r + 1) ^ 2 at h
    omega
  have hr : r < H := Nat.sqrt_lt'.mpr (by omega)
  refine ⟨r + 1, hup, ?_⟩
  rw [Nat.add_mul, one_mul]
  have hgap : 2 * r + 1 < 10 ^ j := by omega
  nlinarith only [hlo, hgap]

private theorem hit_scale (m j l : ℕ) (h : Hit m j) : Hit m (j + 2 * l) := by
  obtain ⟨r, h₁, h₂⟩ := h
  refine ⟨r * 10 ^ l, ?_, ?_⟩
  all_goals rw [mul_pow, pow_add, mul_comm 2 l, pow_mul, ← mul_assoc]
  · exact Nat.mul_le_mul_right _ h₁
  · exact Nat.mul_lt_mul_of_pos_right h₂ (by positivity)

private theorem not_hit_between (m j R : ℕ)
    (hl : (R - 1) ^ 2 < m * 10 ^ j) (hu : (m + 1) * 10 ^ j ≤ R ^ 2) : ¬ Hit m j := by
  rintro ⟨r, h₁, h₂⟩
  have hr : r < R := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (h₂.trans_le hu)
  have hsq : r ^ 2 ≤ (R - 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact (h₁.trans hsq).not_gt hl

private theorem digit_length_extension {m s j : ℕ} (hm : 0 < m)
    (h₁ : m * 10 ^ j ≤ s) (h₂ : s < (m + 1) * 10 ^ j) :
    (Nat.digits 10 s).length = (Nat.digits 10 m).length + j := by
  let L := (Nat.digits 10 m).length
  have hL : 0 < L := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr (by simpa using (show 1 ≤ m by omega))
  have hpow : 10 ^ (L - 1) ≤ m := by
    have h := Nat.base_pow_length_digits_le 10 m (by decide) hm.ne'
    change 10 ^ L ≤ 10 * m at h
    rw [show L = (L - 1) + 1 by omega, pow_succ, mul_comm] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hlo : 10 ^ ((L + j) - 1) ≤ s := by
    rw [show L + j - 1 = L - 1 + j by omega, pow_add]
    exact (Nat.mul_le_mul_right _ hpow).trans h₁
  have hup : s < 10 ^ (L + j) := by
    rw [pow_add]
    exact h₂.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_base_pow_length_digits (b := 10) (m := m) (by decide))))
  have hsl₁ := (Nat.digits_length_le_iff (by decide : 1 < 10) s).mpr hup
  have hsl₂ := (Nat.lt_digits_length_iff (by decide : 1 < 10) s).mpr hlo
  omega

private theorem extra_zero : extraDigits 0 = 0 := by
  have hz : smallestSquare 0 ≤ 0 := by
    unfold smallestSquare
    exact Nat.sInf_le ⟨⟨0, by simp⟩, 0, by simp, by simp⟩
  simp [extraDigits, Nat.le_zero.mp hz]

private theorem extra_of_hit {m J : ℕ} (hm : 0 < m) (hJ : Hit m J) :
    ∃ j ≤ J, extraDigits m = j ∧ Hit m j := by
  obtain ⟨r, hlo, hhi⟩ := hJ
  let S := {s : ℕ | IsSquare s ∧ ∃ j : ℕ, m * 10 ^ j ≤ s ∧ s < (m + 1) * 10 ^ j}
  have hr : r ^ 2 ∈ S := ⟨⟨r, by rw [pow_two]⟩, J, hlo, hhi⟩
  have hmin : smallestSquare m ∈ S := Nat.sInf_mem ⟨_, hr⟩
  have hle : smallestSquare m ≤ r ^ 2 := Nat.sInf_le hr
  obtain ⟨⟨u, hu⟩, j, h₁, h₂⟩ := hmin
  have hJ' : j ≤ J := by
    by_contra! hj
    have hp : 10 ^ (J + 1) ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) hj
    have hm₁ : m + 1 ≤ m * 10 := by omega
    have h := calc
      (m + 1) * 10 ^ J ≤ (m * 10) * 10 ^ J := Nat.mul_le_mul_right _ hm₁
      _ = m * 10 ^ (J + 1) := by rw [pow_succ]; ring
      _ ≤ m * 10 ^ j := Nat.mul_le_mul_left _ hp
    exact (hle.trans_lt hhi).not_ge (h.trans h₁)
  refine ⟨j, hJ', ?_, ⟨u, ?_, ?_⟩⟩
  · unfold extraDigits
    rw [digit_length_extension hm h₁ h₂]
    omega
  · simpa only [hu, pow_two] using h₁
  · simpa only [hu, pow_two] using h₂

private theorem extra_from_two_misses {m N : ℕ} (hm : 0 < m)
    (hy : Hit m (N + 3)) (h₁ : ¬ Hit m (N + 2)) (h₂ : ¬ Hit m (N + 1)) :
    extraDigits m = N + 3 := by
  obtain ⟨j, hj, heq, hHit⟩ := extra_of_hit hm hy
  rw [heq]
  by_contra hneq
  have hle : j ≤ N + 2 := by omega
  let b := N + 2 - j
  have hdiv := Nat.mod_add_div b 2
  by_cases hEven : b % 2 = 0
  · have he : j + 2 * (b / 2) = N + 2 := by dsimp [b] at *; omega
    exact h₁ (he ▸ hit_scale m j (b / 2) hHit)
  · have he : j + 2 * (b / 2) = N + 1 := by dsimp [b] at *; omega
    exact h₂ (he ▸ hit_scale m j (b / 2) hHit)

/-- An irrational's successive doubles cannot all lie within `1/3` of integers. -/
private theorem doubling_away {x : ℝ} (hx : Irrational x) :
    ∃ k : ℕ, ∀ z : ℤ, 1 / 3 < |2 ^ k * x - (z : ℝ)| := by
  by_contra! h
  let y (k : ℕ) := (2 : ℝ) ^ k * x
  let e (k : ℕ) := |y k - (round (y k) : ℝ)|
  have hirr (k : ℕ) : Irrational (y k) := by
    have hh := hx.natCast_mul (m := 2 ^ k) (by positivity)
    simpa [y] using hh
  have hs (k : ℕ) : e k < 1 / 3 := by
    obtain ⟨z, hz⟩ := h k
    have hl : e k ≤ 1 / 3 := (round_le (y k) z).trans hz
    have hn : e k ≠ 1 / 3 := by
      intro heq
      change |y k - (round (y k) : ℝ)| = 1 / 3 at heq
      rcases le_total 0 (y k - (round (y k) : ℝ)) with hsign | hsign
      · rw [abs_of_nonneg hsign] at heq
        have hh := ((hirr k).sub_intCast (round (y k))).ne_rat (1 / 3)
        exact hh (by norm_num; exact heq)
      · rw [abs_of_nonpos hsign] at heq
        have hh := ((hirr k).sub_intCast (round (y k))).ne_rat (-(1 / 3))
        exact hh (by norm_num; linarith)
    exact hl.lt_of_ne hn
  have hstep (k : ℕ) : e (k + 1) = 2 * e k := by
    have hy : y (k + 1) = 2 * y k := by simp [y, pow_succ]; ring
    let z := round (y (k + 1)) - 2 * round (y k)
    have hz : |(z : ℝ)| ≤ e (k + 1) + 2 * e k := calc
      |(z : ℝ)| = |-(y (k + 1) - (round (y (k + 1)) : ℝ)) +
          2 * (y k - (round (y k) : ℝ))| := by congr 1; push_cast [z]; rw [hy]; ring
      _ ≤ e (k + 1) + 2 * e k := by
        simpa only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), e] using
          abs_add_le (-(y (k + 1) - (round (y (k + 1)) : ℝ)))
            (2 * (y k - (round (y k) : ℝ)))
    have hz' : |(z : ℝ)| < 1 := hz.trans_lt (by linarith [hs k, hs (k + 1)])
    have hz0 : z = 0 := by
      rw [abs_lt] at hz'
      have hlo : (-1 : ℤ) < z := by exact_mod_cast hz'.1
      have hhi : z < 1 := by exact_mod_cast hz'.2
      omega
    have hrz : round (y (k + 1)) = 2 * round (y k) := sub_eq_zero.mp hz0
    have hrz' : (round (y (k + 1)) : ℝ) = 2 * (round (y k) : ℝ) := by exact_mod_cast hrz
    change |y (k + 1) - (round (y (k + 1)) : ℝ)| = _
    rw [hrz', hy, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hform (k : ℕ) : e k = (2 : ℝ) ^ k * e 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hstep, ih, pow_succ]; ring
  have hpos : 0 < e 0 := abs_pos.mpr (sub_ne_zero.mpr ((hirr 0).ne_int _))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / 3) / e 0) (by norm_num : (1 : ℝ) < 2)
  have hlarge := (div_lt_iff₀ hpos).mp hk
  rw [← hform] at hlarge
  exact (hs k).not_gt hlarge

private theorem choose_dyadic (ε : ℝ) :
    ∃ u : ℕ, 2 ≤ u ∧ 4 / ε < (2 : ℝ) ^ u ∧
      ∀ z : ℤ, 1 / 3 < |(2 : ℝ) ^ u / Real.sqrt 10 - (z : ℝ)| := by
  obtain ⟨v, hv⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
  have hx : Irrational ((2 : ℝ) ^ (v + 2) / Real.sqrt 10) := by
    have hs : Irrational (Real.sqrt 10) := by norm_num
    have hi := hs.natCast_div (m := 2 ^ (v + 2)) (by positivity)
    simpa using hi
  obtain ⟨k, hk⟩ := doubling_away hx
  refine ⟨v + 2 + k, by omega, hv.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
  intro z
  convert hk z using 1
  rw [pow_add, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ k)]

/-- Two square roots in buckets separated by `D+1` would have an integer
separation within `1/3` of `D / √10`. The error bound is uniform in both roots. -/
private theorem separated_buckets {D U M : ℝ} (hD : 4 ≤ D)
    (hU : 100 * (D + 2) ^ 2 ≤ U)
    (hM : M * U = (U * (Real.sqrt 10 * (D + 1) / D) / 2) ^ 2)
    (hAway : ∀ z : ℤ, 1 / 3 < |D / Real.sqrt 10 - (z : ℝ)|)
    (p q : ℕ) (hp₁ : (M - 1) * U ≤ (p : ℝ) ^ 2) (hp₂ : (p : ℝ) ^ 2 < M * U)
    (hq₁ : (M + D) * U ≤ (q : ℝ) ^ 2) (hq₂ : (q : ℝ) ^ 2 < (M + D + 1) * U) :
    False := by
  let L : ℝ := Real.sqrt 10 * (D + 1) / D
  let A : ℝ := U * L / 2
  let B : ℝ := D + 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hs : (31 : ℝ) / 10 < Real.sqrt 10 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    have hn := Real.sqrt_nonneg 10
    nlinarith
  have hL : (31 : ℝ) / 10 < L := by
    have h := (lt_div_iff₀ (by linarith : 0 < D)).2
      (show Real.sqrt 10 * D < Real.sqrt 10 * (D + 1) by
        nlinarith only [hs])
    exact hs.trans h
  have hA : U ≤ A := by
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ L by linarith) hUpos.le
    dsimp [A]
    linarith
  have hAp : 0 ≤ A := hUpos.le.trans hA
  have hA2 : M * U = A ^ 2 := hM
  have close (v : ℝ) (hv : 0 ≤ v) (hv' : |v ^ 2 - A ^ 2| ≤ B * U) : |v - A| ≤ B := by
    have hb := mul_le_mul_of_nonneg_left (show U ≤ v + A by linarith) (abs_nonneg (v - A))
    have he : |v - A| * (v + A) = |v ^ 2 - A ^ 2| := by
      rw [← abs_of_nonneg (add_nonneg hv hAp), ← abs_mul]
      congr 1
      ring
    rw [he] at hb
    exact (mul_le_mul_iff_left₀ hUpos).mp (hb.trans hv')
  have hpc : |(p : ℝ) - A| ≤ B := by
    apply close _ (by positivity)
    rw [abs_le, ← hA2]
    have hh : U ≤ B * U := by dsimp [B]; nlinarith only [mul_nonneg (show 0 ≤ D + 1 by linarith) hUpos.le]
    constructor <;> nlinarith only [hp₁, hp₂, hh]
  have hqc : |(q : ℝ) - A| ≤ B := by
    apply close _ (by positivity)
    rw [abs_le, ← hA2]
    have hh := mul_nonneg (show 0 ≤ D * 2 + 2 by linarith) hUpos.le
    dsimp [B]
    constructor <;> nlinarith only [hq₁, hq₂, hh, hUpos]
  have hsumErr : |(q : ℝ) + (p : ℝ) - U * L| ≤ 2 * B := by
    have h := (abs_add_le ((q : ℝ) - A) ((p : ℝ) - A)).trans (add_le_add hqc hpc)
    have he : (q : ℝ) + (p : ℝ) - U * L = ((q : ℝ) - A) + ((p : ℝ) - A) := by
      dsimp [A]
      ring
    rw [he]
    linarith
  have hBU : 2 * B ≤ U := by
    change 100 * B ^ 2 ≤ U at hU
    nlinarith only [hU, mul_nonneg hB.le (show 0 ≤ 100 * B - 2 by dsimp [B]; linarith)]
  have hsum : U ≤ (q : ℝ) + (p : ℝ) := by
    have h := (abs_le.mp hsumErr).1
    have hUL := mul_le_mul_of_nonneg_left (show 2 ≤ L by linarith) hUpos.le
    nlinarith only [h, hUL, hBU]
  have hdiff : |(q : ℝ) ^ 2 - (p : ℝ) ^ 2 - (D + 1) * U| ≤ U := by
    rw [abs_le]
    constructor <;> nlinarith only [hp₁, hp₂, hq₁, hq₂]
  have hpq : (p : ℝ) ≤ (q : ℝ) := by
    have hq' : (p : ℝ) ^ 2 < (q : ℝ) ^ 2 := by
      nlinarith only [hp₂, hq₁, mul_nonneg (show 0 ≤ D by linarith) hUpos.le]
    exact ((pow_lt_pow_iff_left₀ p.cast_nonneg q.cast_nonneg (by decide)).mp hq').le
  let J : ℝ := (q : ℝ) - (p : ℝ)
  have hJ : 0 ≤ J := sub_nonneg.mpr hpq
  have hJB : J ≤ B := by
    apply (mul_le_mul_iff_left₀ hUpos).mp
    calc
      J * U ≤ J * (q + p : ℝ) := mul_le_mul_of_nonneg_left hsum hJ
      _ = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by dsimp [J]; ring
      _ ≤ B * U := by dsimp [B]; nlinarith only [hq₂, hp₁]
  have herror : |J * L - (D + 1)| * U ≤ U + 2 * B ^ 2 := by
    have heq : (J * L - (D + 1)) * U =
        ((q : ℝ) ^ 2 - (p : ℝ) ^ 2 - (D + 1) * U) - J * ((q : ℝ) + (p : ℝ) - U * L) := by
      dsimp [J]
      ring
    rw [← show |(J * L - (D + 1)) * U| = |J * L - (D + 1)| * U by
      rw [abs_mul, abs_of_nonneg hUpos.le], heq]
    let X := (q : ℝ) ^ 2 - (p : ℝ) ^ 2 - (D + 1) * U
    let Y := J * ((q : ℝ) + (p : ℝ) - U * L)
    have ht : |X - Y| ≤ |X| + |Y| := by
      simpa using (abs_sub_le X (0 : ℝ) Y)
    refine ht.trans (add_le_add hdiff ?_)
    change |J * ((q : ℝ) + (p : ℝ) - U * L)| ≤ 2 * B ^ 2
    rw [abs_mul, abs_of_nonneg hJ]
    calc
      J * |(q : ℝ) + (p : ℝ) - U * L| ≤ B * (2 * B) :=
        mul_le_mul hJB hsumErr (abs_nonneg _) hB.le
      _ = 2 * B ^ 2 := by ring
  have herror' : |J * L - (D + 1)| ≤ 51 / 50 := by
    apply (mul_le_mul_iff_left₀ hUpos).mp
    change 100 * B ^ 2 ≤ U at hU
    linarith only [herror, hU]
  have hcenter : (D / Real.sqrt 10) * L = D + 1 := by
    dsimp [L]
    field_simp [ne_of_gt (show 0 < D by linarith), ne_of_gt (show 0 < Real.sqrt 10 by linarith)]
  have heq : |J * L - (D + 1)| = |D / Real.sqrt 10 - J| * L := by
    rw [← hcenter, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ L by linarith), abs_sub_comm J]
  have hfar : 1 / 3 < |D / Real.sqrt 10 - J| := by
    simpa [J] using hAway ((q : ℤ) - (p : ℤ))
  have hbad := mul_lt_mul_of_pos_right hfar (show 0 < L by linarith)
  rw [heq] at herror'
  linarith only [hbad, herror', hL]

private theorem two_candidates {D k N : ℕ} (hD : 4 ≤ D) (hk : D ≤ k)
    (hT : 10 ^ (N + 2) = 4 * D ^ 2 * k) (hU : 100 * (D + 2) ^ 2 ≤ 10 ^ (N + 1))
    (hAway : ∀ z : ℤ, 1 / 3 < |(D : ℝ) / Real.sqrt 10 - (z : ℝ)|) :
    ∃ m : ℕ, m ≤ (D + 1) ^ 2 * k + D ∧ extraDigits m = N + 3 := by
  let M := (D + 1) ^ 2 * k
  let R := 2 * D * (D + 1) * k
  let T : ℕ := 10 ^ (N + 2)
  let U : ℕ := 10 ^ (N + 1)
  have hTU : T = 10 * U := by dsimp [T, U]; rw [pow_succ, mul_comm]
  change T = 4 * D ^ 2 * k at hT
  change 100 * (D + 2) ^ 2 ≤ U at hU
  have hDp : 0 < D := by omega
  have hkp : 0 < k := by omega
  have hM : 1 < M := by
    dsimp [M]
    have hpow : 1 < (D + 1) ^ 2 := by nlinarith only [hD]
    have hmul := Nat.mul_le_mul_left ((D + 1)^2) (show 1 ≤ k by omega)
    rw [mul_one] at hmul
    exact hpow.trans_le hmul
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = M * T := by rw [hT]; dsimp [R, M]; ring
  have hRlin : 2 * R = T + 4 * D * k := by rw [hT]; dsimp [R]; ring
  have hRT : 2 * R * D = T * (D + 1) := by rw [hT]; dsimp [R]; ring
  have hbig : D ^ 2 + 2 < 4 * D * k := by
    have hh := Nat.mul_le_mul_left D hk
    rw [← pow_two] at hh
    have hd : 4 ≤ D ^ 2 := by nlinarith only [hD]
    nlinarith only [hh, hd]
  have hmiss1 : ¬ Hit (M - 1) (N + 2) := by
    have hsub : M - 1 + 1 = M := by omega
    refine not_hit_between _ _ R ?_ (by change (M - 1 + 1) * T ≤ R ^ 2; rw [hsub, hR2])
    change (R - 1) ^ 2 < (M - 1) * T
    have he : (R - 1) ^ 2 + 2 * R = R ^ 2 + 1 := by
      have hj : R - 1 + 1 = R := by omega
      nlinarith only [congrArg (fun r : ℕ => r ^ 2) hj, hj]
    have he' : (M - 1) * T + T = M * T := calc
      _ = (M - 1 + 1) * T := by rw [add_mul, one_mul]
      _ = _ := by rw [hsub]
    nlinarith only [he, he', hR2, hRlin, hbig]
  have hR2' : (R + D) ^ 2 = (M + D + 1) * T + D ^ 2 := by
    nlinarith only [hR2, hRT]
  have hmiss2 : ¬ Hit (M + D) (N + 2) := by
    refine not_hit_between _ _ (R + D) ?_ (by change (M + D + 1) * T ≤ _; rw [hR2']; omega)
    change (R + D - 1) ^ 2 < (M + D) * T
    have he : (R + D - 1) ^ 2 + 2 * (R + D) = (R + D) ^ 2 + 1 := by
      have hj : R + D - 1 + 1 = R + D := by omega
      nlinarith only [congrArg (fun r : ℕ => r ^ 2) hj, hj]
    nlinarith only [he, hR2', hRlin, hbig]
  have hforbidden (h₁ : Hit (M - 1) (N + 1)) (h₂ : Hit (M + D) (N + 1)) : False := by
    obtain ⟨p, hp₁, hp₂⟩ := h₁
    obtain ⟨q, hq₁, hq₂⟩ := h₂
    have hUpos : 0 < (U : ℝ) := by norm_cast; dsimp [U]; positivity
    have hDr : 0 < (D : ℝ) := by exact_mod_cast hDp
    have hUT : (U : ℝ) * 10 = 4 * (D : ℝ) ^ 2 * (k : ℝ) := by
      have h : U * 10 = 4 * D ^ 2 * k := by rw [mul_comm U, ← hTU, hT]
      exact_mod_cast h
    have hMr : (M : ℝ) = ((D : ℝ) + 1) ^ 2 * (k : ℝ) := by dsimp [M]; push_cast; ring
    have hgeom : (M : ℝ) * (U : ℝ) =
        ((U : ℝ) * (Real.sqrt 10 * ((D : ℝ) + 1) / D) / 2) ^ 2 := by
      have heq : (U : ℝ) * (Real.sqrt 10 * ((D : ℝ) + 1) / D) / 2 =
          ((U : ℝ) * Real.sqrt 10 * ((D : ℝ) + 1)) / ((D : ℝ) * 2) := by
        field_simp
      rw [heq, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), hMr]
      apply (eq_div_iff (by positivity : ((D : ℝ) * 2) ^ 2 ≠ 0)).mpr
      linear_combination -((D : ℝ) + 1) ^ 2 * (U : ℝ) * hUT
    have hs1 : M - 1 + 1 = M := by omega
    change (M - 1) * U ≤ p ^ 2 at hp₁
    change p ^ 2 < (M - 1 + 1) * U at hp₂
    rw [hs1] at hp₂
    apply separated_buckets (D := (D : ℝ)) (U := U) (M := M) (by exact_mod_cast hD)
      (by exact_mod_cast hU) hgeom hAway p q
    · have hr : (((M - 1 : ℕ) : ℝ) * (U : ℝ)) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hp₁
      simpa only [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one] using hr
    · exact_mod_cast hp₂
    · exact_mod_cast hq₁
    · exact_mod_cast hq₂
  have hMd : M + D ≤ T := by
    have hd₁ : (D + 1) ^ 2 ≤ 3 * D ^ 2 := by nlinarith only [hD]
    have hd₂ : D ≤ D ^ 2 * k := by
      have h₁ := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
      have h₂ := Nat.mul_le_mul_left (D ^ 2) (show 1 ≤ k by omega)
      nlinarith only [h₁, h₂]
    have hh := Nat.mul_le_mul_right k hd₁
    dsimp [M] at *
    nlinarith only [hT, hh, hd₂]
  have hnext (m : ℕ) (hm : 0 < m) (hmT : m ≤ T) : Hit m (N + 3) := by
    have hscale : 10 ^ (N + 3) = 2 * (5 * T) := by dsimp [T]; rw [pow_succ]; ring
    apply hit_below_even m (N + 3) (5 * T) hm hscale
    rw [hscale]
    nlinarith only [Nat.mul_le_mul_right T hmT]
  by_cases hcase : Hit (M - 1) (N + 1)
  · refine ⟨M + D, le_rfl, extra_from_two_misses (by omega) (hnext _ (by omega) hMd) hmiss2 ?_⟩
    exact hforbidden hcase
  · refine ⟨M - 1, by omega, extra_from_two_misses (by omega) (hnext _ (by omega) (by omega)) hmiss1 hcase⟩

private theorem a_bound {D k N : ℕ} (hD : 4 ≤ D) (hk : D ≤ k)
    (hT : 10 ^ (N + 2) = 4 * D ^ 2 * k) (hU : 100 * (D + 2) ^ 2 ≤ 10 ^ (N + 1))
    (hAway : ∀ z : ℤ, 1 / 3 < |(D : ℝ) / Real.sqrt 10 - (z : ℝ)|) :
    D ^ 2 * k ≤ a (N + 3) ∧ a (N + 3) ≤ (D + 1) ^ 2 * k + D := by
  obtain ⟨m, hm, h⟩ := two_candidates hD hk hT hU hAway
  let S := {m : ℕ | extraDigits m = N + 3}
  have he : a (N + 3) = sInf S := rfl
  have hx : a (N + 3) ∈ S := by rw [he]; exact Nat.sInf_mem ⟨m, h⟩
  refine ⟨?_, (Nat.sInf_le (show m ∈ S from h)).trans hm⟩
  by_contra! hxlt
  let x := a (N + 3)
  have hxval : extraDigits x = N + 3 := hx
  have hxpos : 0 < x := by
    by_contra hzero
    have hz : x = 0 := by omega
    rw [hz, extra_zero] at hxval
    omega
  let H := 2 * D ^ 2 * k
  have hb : 10 ^ (N + 2) = 2 * H := by rw [hT]; dsimp [H]; ring
  have hxsize : x * 10 ^ (N + 2) ≤ H ^ 2 := calc
    x * 10 ^ (N + 2) ≤ (D ^ 2 * k) * 10 ^ (N + 2) :=
      Nat.mul_le_mul_right _ (by exact hxlt.le)
    _ = H ^ 2 := by rw [hT]; dsimp [H]; ring
  obtain ⟨j, hj, hjx, -⟩ := extra_of_hit hxpos (hit_below_even x (N + 2) H hxpos hb hxsize)
  omega

end OMA.S_oeis_a272678

open OMA.S_oeis_a272678 in
/-- The first missed decimal buckets near the transition scale give an upper
bound matching the elementary lower bound, up to an arbitrarily small factor. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a272678.main := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨u, hu, hue, hAppro⟩ := choose_dyadic ε
  let D : ℕ := 2 ^ u
  have hD : 4 ≤ D := by
    change 2 ^ 2 ≤ 2 ^ u
    exact Nat.pow_le_pow_right (by decide) hu
  have hDr : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hDε : 4 / ε < (D : ℝ) := by exact_mod_cast hue
  have hAway : ∀ z : ℤ, 1 / 3 < |(D : ℝ) / Real.sqrt 10 - (z : ℝ)| := by
    intro z
    simpa [D, Nat.cast_pow] using hAppro z
  have hExp : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10 : ℕ))
  have hGrow : ∀ᶠ n : ℕ in atTop, max (100 * (D + 2) ^ 2) (4 * D ^ 2 * D) ≤ 10 ^ n :=
    hExp.eventually_ge_atTop _
  obtain ⟨B, hB⟩ := eventually_atTop.mp hGrow
  refine ⟨max B (2 * u) + 3, fun n hn => ?_⟩
  let N := n - 3
  have hnN : n = N + 3 := by dsimp [N]; omega
  have hbig : max (100 * (D + 2) ^ 2) (4 * D ^ 2 * D) ≤ 10 ^ (N + 1) :=
    hB _ (by dsimp [N]; omega)
  have hU := (le_max_left _ _).trans hbig
  have hTbig : 4 * D ^ 2 * D ≤ 10 ^ (N + 2) :=
    (le_max_right _ _).trans (hbig.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbase : 4 * D ^ 2 = 2 ^ (2 * u + 2) := by
    dsimp [D]
    rw [pow_add, mul_comm 2 u, pow_mul]
    ring
  have hdvd : 4 * D ^ 2 ∣ 10 ^ (N + 2) := by
    rw [hbase]
    exact pow_dvd_pow_of_dvd_of_le (by decide : (2 : ℕ) ∣ 10) (by dsimp [N]; omega)
  obtain ⟨k, hk⟩ := hdvd
  have hkD : D ≤ k := (Nat.le_of_mul_le_mul_left (hk ▸ hTbig)) (by positivity)
  obtain ⟨hlo, hhi⟩ := a_bound hD hkD hk hU hAway
  have hden : (25 : ℝ) * (10 : ℝ) ^ ((n : ℤ) - 3) = (D : ℝ) ^ 2 * (k : ℝ) := by
    have he : (n : ℤ) - 3 = (N : ℤ) := by omega
    rw [he, zpow_natCast]
    have hkr : (10 : ℝ) ^ (N + 2) = 4 * (D : ℝ) ^ 2 * (k : ℝ) := by exact_mod_cast hk
    rw [pow_add, show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] at hkr
    linarith only [hkr]
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hDr' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDenPos : 0 < (D : ℝ) ^ 2 * (k : ℝ) := by positivity
  have hlow : 1 ≤ (a n : ℝ) / ((D : ℝ) ^ 2 * (k : ℝ)) := by
    apply (le_div_iff₀ hDenPos).mpr
    rw [one_mul, hnN]
    exact_mod_cast hlo
  have hupper : (a n : ℝ) / ((D : ℝ) ^ 2 * (k : ℝ)) ≤ 1 + 4 / (D : ℝ) := by
    apply (div_le_iff₀ hDenPos).mpr
    have hhir : (a n : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (k : ℝ) + (D : ℝ) := by
      rw [hnN]
      exact_mod_cast hhi
    apply hhir.trans
    have hd1 := mul_le_mul_of_nonneg_right hDr' (show 0 ≤ (k : ℝ) by positivity)
    have hd2 := mul_le_mul_of_nonneg_left hkr hDr.le
    calc
      ((D : ℝ) + 1) ^ 2 * (k : ℝ) + (D : ℝ) ≤ (D : ℝ) ^ 2 * (k : ℝ) + 4 * D * k := by
        nlinarith only [hd1, hd2]
      _ = (1 + 4 / (D : ℝ)) * ((D : ℝ) ^ 2 * (k : ℝ)) := by field_simp
  rw [Real.dist_eq, hden, abs_of_nonneg (sub_nonneg.mpr hlow)]
  have hlt : 4 / (D : ℝ) < ε := by
    have hm := (div_lt_iff₀ hε).mp hDε
    apply (div_lt_iff₀ hDr).mpr
    simpa only [mul_comm] using hm
  linarith only [hupper, hlt]
