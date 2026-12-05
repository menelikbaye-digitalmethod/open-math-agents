import OMAReductions.R_oeis_a282459_R1

/-!
Reduction oeis-a282459.R1.H1.R1 of step oeis-a282459.R1.H1 (15 | N, N = 0 or 3 mod 7).

We bootstrap divisibility of N = 2n + 1 by primitive-root primes p in {11, 13, 19, 29, 37}
via finite modular-coverage kernel checks:
- Stage 1 (107 <= N <= 1035, 15 | N): covered by primes [7, 11, 13, 17] and k <= 9; thus
  N > 1035 > 2^10 + 11, forcing 11 | N (hence 165 | N).
- Stage 2 (1035 < N <= 4109, 165 | N): covered by [7, 13, 19] and k <= 10; thus
  N > 4109 = 2^12 + 13, forcing 13 | N (hence 2145 | N).
- Stage 3 (4109 < N <= 262163, 2145 | N): covered by [7, 17, 19, 23, 29] and k <= 12; thus
  N > 262163 = 2^18 + 19, forcing 19 | N (hence 40755 | N).
- Stage 4 (262163 < N <= 2^28 + 29 = 268435485, 40755 | N, N = 0 or 3 mod 7): covered with k <= 17
  and 15 primes <= 127; thus N > 2^28 + 29, forcing 29 | N (hence 1181895 | N).
- Stage 5 (2^28 + 29 < N <= 2^36 + 37 = 68719476773, 1181895 | N, N = 0 or 3 mod 7): covered
  with k <= 27 and 19 primes <= 103; thus N > 2^36 + 37 (n > 34359738386), forcing 37 | N
  (hence 43730115 | N).

The remaining tail n > 34359738386 is split by N mod 7 into H1 (N = 0 mod 306110805) and
H2 (N = 0 mod 43730115 and N = 3 mod 7).
-/

namespace OMA.R_oeis_a282459_R1_H1_R1

private def Goal (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
    ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

private def pow2ModsAux (p cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let nxt := (2 * cur) % p
    nxt :: pow2ModsAux p nxt m

private def pow2Mods (p maxk : ℕ) : List ℕ :=
  pow2ModsAux p 1 maxk

private lemma mem_pow2ModsAux {p cur m r : ℕ} (j : ℕ)
    (hcur : cur % p = (2 ^ j) % p) (hr : r ∈ pow2ModsAux p cur m) :
    ∃ k : ℕ, j + 1 ≤ k ∧ k ≤ j + m ∧ r = (2 ^ k) % p := by
  induction m generalizing cur j with
  | zero => simp [pow2ModsAux] at hr
  | succ m ih =>
    dsimp only [pow2ModsAux] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨j + 1, le_refl _, by omega, ?_⟩
      rw [pow_succ', Nat.mul_mod, hcur, ← Nat.mul_mod]
    · have hnxt : ((2 * cur) % p) % p = (2 ^ (j + 1)) % p := by
        rw [Nat.mod_mod, pow_succ', Nat.mul_mod, hcur, ← Nat.mul_mod]
      obtain ⟨k, hk1, hk2, hreq⟩ := ih (j + 1) hnxt hr
      exact ⟨k, by omega, by omega, hreq⟩

private lemma mem_pow2Mods {p maxk r : ℕ} (hr : r ∈ pow2Mods p maxk) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ maxk ∧ r = (2 ^ k) % p := by
  simpa using mem_pow2ModsAux 0 (by simp) hr

private def checkPrimRoot (p : ℕ) : Bool :=
  (List.range (p - 1)).all fun i => (pow2Mods p (p - 1)).contains (i + 1)

private lemma prim_of_checkPrimRoot {p : ℕ} (hc : checkPrimRoot p = true) :
    ∀ r : ℕ, 0 < r → r < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (2 ^ k) % p = r := by
  intro r hr0 hrp
  have hmem : r - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
  have hcont := List.all_eq_true.mp hc (r - 1) hmem
  have hrsub : r - 1 + 1 = r := by omega
  rw [hrsub, List.contains_iff_mem] at hcont
  obtain ⟨k, hk1, hk2, hreq⟩ := mem_pow2Mods hcont
  exact ⟨k, by omega, by omega, hreq.symm⟩

private lemma dvd_of_pow2_covers {n p : ℕ} (hp : 2 ≤ p)
    (hN : 2 ^ (p - 1) + p < 2 * n + 1)
    (hng : ¬ Goal n)
    (hc : checkPrimRoot p = true) :
    p ∣ 2 * n + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hmod
  have h0 : 0 < (2 * n + 1) % p := Nat.pos_of_ne_zero hmod
  have hlt : (2 * n + 1) % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨k, hk0, hkp, hkmod⟩ := prim_of_checkPrimRoot hc ((2 * n + 1) % p) h0 hlt
  have hpow : 2 ^ k ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hng (OMA.R_oeis_a282459_R1.wit hk0 hp (by omega) hkmod.symm)

private def checkRangeExact (step off lo len maxk : ℕ) (ps : List ℕ) : Bool :=
  (List.range len).all fun i =>
    let N := step * (lo + i) + off
    ps.any fun p =>
      (List.range maxk).any fun j =>
        let k := j + 1
        decide (2 ≤ p) && decide (2 ^ k + p < N) && (N % p == (2 ^ k) % p)

private lemma checkRangeExact_sound {step off lo len maxk n q : ℕ} {ps : List ℕ}
    (hc : checkRangeExact step off lo len maxk ps = true)
    (hN : 2 * n + 1 = step * q + off) (hlo : lo ≤ q) (hhi : q < lo + len) :
    Goal n := by
  have hi : q - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp hc (q - lo) hi
  have hqeq : lo + (q - lo) = q := by omega
  dsimp only at hall
  rw [hqeq, ← hN] at hall
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp hall
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  obtain ⟨⟨hp2, hlt⟩, hmod⟩ := hj
  exact OMA.R_oeis_a282459_R1.wit (Nat.succ_pos j) hp2 hlt hmod

private def checkRangeFast (step off lo len maxk : ℕ) (ps : List ℕ) : Bool :=
  let tables := ps.map fun p => (p, pow2Mods p maxk)
  (List.range len).all fun i =>
    let N := step * (lo + i) + off
    tables.any fun entry => entry.2.contains (N % entry.1)

private lemma checkRangeFast_sound {step off lo len maxk lb n q : ℕ} {ps : List ℕ}
    (hc : checkRangeFast step off lo len maxk ps = true)
    (hbd : ps.all (fun p => decide (2 ≤ p) && decide (2 ^ maxk + p < lb)) = true)
    (hlb : lb ≤ 2 * n + 1)
    (hN : 2 * n + 1 = step * q + off) (hlo : lo ≤ q) (hhi : q < lo + len) :
    Goal n := by
  have hi : q - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp hc (q - lo) hi
  have hqeq : lo + (q - lo) = q := by omega
  dsimp only at hall
  rw [hqeq, ← hN] at hall
  obtain ⟨entry, hentry, hcont⟩ := List.any_eq_true.mp hall
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hentry
  dsimp only at hcont
  rw [List.contains_iff_mem] at hcont
  obtain ⟨k, hk1, hk2, hmod⟩ := mem_pow2Mods hcont
  have hp_bd := List.all_eq_true.mp hbd p hp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_bd
  obtain ⟨hp2, hplt⟩ := hp_bd
  have hpow : 2 ^ k ≤ 2 ^ maxk := Nat.pow_le_pow_right (by decide) hk2
  exact OMA.R_oeis_a282459_R1.wit hk1 hp2 (by omega) hmod

private lemma ap_of_dvd_mod2 {M step n : ℕ} (hM : M ∣ 2 * n + 1)
    (hodd : M % 2 = 1) (hstep : step = 2 * M) :
    ∃ q : ℕ, 2 * n + 1 = step * q + M := by
  obtain ⟨t, ht⟩ := hM
  have ht_odd : t % 2 = 1 := by
    have h1 : (M * t) % 2 = 1 := by rw [← ht]; omega
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at h1
    exact h1
  refine ⟨t / 2, ?_⟩
  have hdiv : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  rw [hstep]
  conv_lhs => rw [ht, hdiv, ht_odd]
  ring

private lemma ap_of_dvd_mod7 {M t0 r7 step off n : ℕ} (hM : M ∣ 2 * n + 1)
    (hr7 : (2 * n + 1) % 7 = r7)
    (hstep : step = 14 * M) (hoff : off = M * t0)
    (hc : (List.range 14).all (fun k =>
      !(((M * k) % 2 == 1) && ((M * k) % 7 == r7)) || (k == t0)) = true) :
    ∃ q : ℕ, 2 * n + 1 = step * q + off := by
  obtain ⟨t, ht⟩ := hM
  have hk2 : (M * (t % 14)) % 2 = 1 := by
    have h1 : (M * t) % 2 = 1 := by rw [← ht]; omega
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd t (by decide : 2 ∣ 14), ← Nat.mul_mod]
    exact h1
  have hk7 : (M * (t % 14)) % 7 = r7 := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd t (by decide : 7 ∣ 14), ← Nat.mul_mod, ← ht, hr7]
  have hall := List.all_eq_true.mp hc (t % 14) (List.mem_range.mpr (Nat.mod_lt t (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq, ne_eq, hk2, hk7, not_true_eq_false, false_or] at hall
  refine ⟨t / 14, ?_⟩
  have hdiv : t = 14 * (t / 14) + t % 14 := (Nat.div_add_mod t 14).symm
  rw [hstep, hoff]
  conv_lhs => rw [ht, hdiv, hall]
  ring

private lemma q_bounds_pos {N step off k len q : ℕ}
    (hN : N = step * q + off) (hmin : step * k + off < N)
    (hmax : N < step * (k + 1 + len) + off) :
    k + 1 ≤ q ∧ q < k + 1 + len := by
  rw [hN] at hmin hmax
  exact ⟨Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hmin)),
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hmax)⟩

private lemma q_bounds_zero {N step off len q : ℕ}
    (hN : N = step * q + off) (hmax : N < step * len + off) :
    0 ≤ q ∧ q < 0 + len := by
  rw [hN] at hmax
  exact ⟨Nat.zero_le q, by simpa using Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hmax)⟩

private lemma prim11_ok : checkPrimRoot 11 = true := by decide +kernel
private lemma prim13_ok : checkPrimRoot 13 = true := by decide +kernel
private lemma prim19_ok : checkPrimRoot 19 = true := by decide +kernel
private lemma prim29_ok : checkPrimRoot 29 = true := by decide +kernel
private lemma prim37_ok : checkPrimRoot 37 = true := by decide +kernel

private lemma stage4_bd_ok :
    ([17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 89, 127].all
      (fun p => decide (2 ≤ p) && decide (2 ^ 17 + p < 262164))) = true := by decide +kernel

private lemma stage5_bd_ok :
    ([37, 41, 47, 53, 59, 61, 67, 17, 23, 43, 71, 79, 83, 97, 101, 103, 73, 89, 31].all
      (fun p => decide (2 ≤ p) && decide (2 ^ 27 + p < 268435486))) = true := by decide +kernel

private lemma ap40755_r0_ok :
    ((List.range 14).all (fun k =>
      !(((40755 * k) % 2 == 1) && ((40755 * k) % 7 == 0)) || (k == 7))) = true := by decide +kernel

private lemma ap40755_r3_ok :
    ((List.range 14).all (fun k =>
      !(((40755 * k) % 2 == 1) && ((40755 * k) % 7 == 3)) || (k == 3))) = true := by decide +kernel

private lemma ap1181895_r0_ok :
    ((List.range 14).all (fun k =>
      !(((1181895 * k) % 2 == 1) && ((1181895 * k) % 7 == 0)) || (k == 7))) = true := by decide +kernel

private lemma ap1181895_r3_ok :
    ((List.range 14).all (fun k =>
      !(((1181895 * k) % 2 == 1) && ((1181895 * k) % 7 == 3)) || (k == 3))) = true := by decide +kernel

private lemma stage1_ok :
    checkRangeExact 30 15 4 31 9 [7, 11, 13, 17] = true := by decide +kernel

private lemma stage2_ok :
    checkRangeExact 330 165 3 9 10 [7, 13, 19] = true := by decide +kernel

private lemma stage3_ok :
    checkRangeExact 4290 2145 1 60 12 [7, 17, 19, 23, 29] = true := by decide +kernel

private lemma stage4_r0_ok :
    checkRangeFast 570570 285285 0 470 17
      [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 89, 127] = true := by decide +kernel

private lemma stage4_r3_ok :
    checkRangeFast 570570 122265 1 470 17
      [17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 89, 127] = true := by decide +kernel

private lemma stage5_r0_ok :
    checkRangeFast 16546530 8273265 16 4137 27
      [37, 41, 47, 53, 59, 61, 67, 17, 23, 43, 71, 79, 83, 97, 101, 103, 73, 89, 31] = true := by
  decide +kernel

private lemma stage5_r3_ok :
    checkRangeFast 16546530 3545685 17 4136 27
      [37, 41, 47, 53, 59, 61, 67, 17, 23, 43, 71, 79, 83, 97, 101, 103, 73, 89, 31] = true := by
  decide +kernel

/-- Remaining case with 7 | 2n + 1 (so 306110805 | 2n + 1) and 2n + 1 > 2^36 + 37. -/
def H1 : Prop :=
  ∀ n : ℕ, 34359738386 < n → (2 * n + 1) % 306110805 = 0 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

/-- Remaining case with 2n + 1 = 3 (mod 7), 43730115 | 2n + 1, and 2n + 1 > 2^36 + 37. -/
def H2 : Prop :=
  ∀ n : ℕ, 34359738386 < n → (2 * n + 1) % 43730115 = 0 → (2 * n + 1) % 7 = 3 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a282459_R1.H1 := by
  intro h1 h2 n hn h15 h7 h11 h13 h17 h19
  clear h11 h13 h17 h19
  by_cases hg : Goal n
  · exact hg
  have hdvd15 : 15 ∣ 2 * n + 1 := Nat.dvd_of_mod_eq_zero h15
  obtain ⟨q1, hq1⟩ := ap_of_dvd_mod2 (step := 30) hdvd15 (by norm_num) (by norm_num)
  have hN1035 : 1035 < 2 * n + 1 := by
    by_contra hle
    have hN105 : 105 < 2 * n + 1 := Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hn (by norm_num : 0 < 2))
    have hbd := q_bounds_pos (k := 3) (len := 31) hq1
      (Nat.lt_of_le_of_lt (by norm_num) hN105)
      (Nat.lt_of_le_of_lt (Nat.not_lt.mp hle) (by norm_num))
    exact hg (checkRangeExact_sound stage1_ok hq1 hbd.1 hbd.2)
  have hdvd11 : 11 ∣ 2 * n + 1 :=
    dvd_of_pow2_covers (by norm_num) ((by norm_num : 1035 = 2 ^ (11 - 1) + 11) ▸ hN1035) hg prim11_ok
  have hdvd165 : 165 ∣ 2 * n + 1 :=
    (by norm_num : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd hdvd15 hdvd11
  obtain ⟨q2, hq2⟩ := ap_of_dvd_mod2 (step := 330) hdvd165 (by norm_num) (by norm_num)
  have hN4109 : 4109 < 2 * n + 1 := by
    by_contra hle
    have hbd := q_bounds_pos (k := 2) (len := 9) hq2
      (Nat.lt_of_le_of_lt (by norm_num) hN1035)
      (Nat.lt_of_le_of_lt (Nat.not_lt.mp hle) (by norm_num))
    exact hg (checkRangeExact_sound stage2_ok hq2 hbd.1 hbd.2)
  have hdvd13 : 13 ∣ 2 * n + 1 :=
    dvd_of_pow2_covers (by norm_num) ((by norm_num : 4109 = 2 ^ (13 - 1) + 13) ▸ hN4109) hg prim13_ok
  have hdvd2145 : 2145 ∣ 2 * n + 1 :=
    (by norm_num : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd hdvd165 hdvd13
  obtain ⟨q3, hq3⟩ := ap_of_dvd_mod2 (step := 4290) hdvd2145 (by norm_num) (by norm_num)
  have hN262163 : 262163 < 2 * n + 1 := by
    by_contra hle
    have hbd := q_bounds_pos (k := 0) (len := 60) hq3
      (Nat.lt_of_le_of_lt (by norm_num) hN4109)
      (Nat.lt_of_le_of_lt (Nat.not_lt.mp hle) (by norm_num))
    exact hg (checkRangeExact_sound stage3_ok hq3 hbd.1 hbd.2)
  have hdvd19 : 19 ∣ 2 * n + 1 :=
    dvd_of_pow2_covers (by norm_num) ((by norm_num : 262163 = 2 ^ (19 - 1) + 19) ▸ hN262163) hg prim19_ok
  have hdvd40755 : 40755 ∣ 2 * n + 1 :=
    (by norm_num : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd hdvd2145 hdvd19
  have hN28 : 268435485 < 2 * n + 1 := by
    by_contra hle
    have hmin : 262164 ≤ 2 * n + 1 := hN262163
    have hmax : 2 * n + 1 ≤ 268435485 := Nat.not_lt.mp hle
    rcases h7 with hr7 | hr7
    · obtain ⟨q4, hq4⟩ := ap_of_dvd_mod7 (t0 := 7) (step := 570570) (off := 285285)
        hdvd40755 hr7 (by norm_num) (by norm_num) ap40755_r0_ok
      have hbd := q_bounds_zero (len := 470) hq4 (Nat.lt_of_le_of_lt hmax (by norm_num))
      exact hg (checkRangeFast_sound stage4_r0_ok stage4_bd_ok hmin hq4 hbd.1 hbd.2)
    · obtain ⟨q4, hq4⟩ := ap_of_dvd_mod7 (t0 := 3) (step := 570570) (off := 122265)
        hdvd40755 hr7 (by norm_num) (by norm_num) ap40755_r3_ok
      have hbd := q_bounds_pos (k := 0) (len := 470) hq4
        (Nat.lt_of_le_of_lt (by norm_num) hN262163) (Nat.lt_of_le_of_lt hmax (by norm_num))
      exact hg (checkRangeFast_sound stage4_r3_ok stage4_bd_ok hmin hq4 hbd.1 hbd.2)
  have hdvd29 : 29 ∣ 2 * n + 1 :=
    dvd_of_pow2_covers (by norm_num) ((by norm_num : 268435485 = 2 ^ (29 - 1) + 29) ▸ hN28) hg prim29_ok
  have hdvd1181895 : 1181895 ∣ 2 * n + 1 :=
    (by norm_num : Nat.Coprime 40755 29).mul_dvd_of_dvd_of_dvd hdvd40755 hdvd29
  have hN36 : 68719476773 < 2 * n + 1 := by
    by_contra hle
    have hmin : 268435486 ≤ 2 * n + 1 := hN28
    have hmax : 2 * n + 1 ≤ 68719476773 := Nat.not_lt.mp hle
    rcases h7 with hr7 | hr7
    · obtain ⟨q5, hq5⟩ := ap_of_dvd_mod7 (t0 := 7) (step := 16546530) (off := 8273265)
        hdvd1181895 hr7 (by norm_num) (by norm_num) ap1181895_r0_ok
      have hbd := q_bounds_pos (k := 15) (len := 4137) hq5
        (Nat.lt_of_le_of_lt (by norm_num) hN28) (Nat.lt_of_le_of_lt hmax (by norm_num))
      exact hg (checkRangeFast_sound stage5_r0_ok stage5_bd_ok hmin hq5 hbd.1 hbd.2)
    · obtain ⟨q5, hq5⟩ := ap_of_dvd_mod7 (t0 := 3) (step := 16546530) (off := 3545685)
        hdvd1181895 hr7 (by norm_num) (by norm_num) ap1181895_r3_ok
      have hbd := q_bounds_pos (k := 16) (len := 4136) hq5
        (Nat.lt_of_le_of_lt (by norm_num) hN28) (Nat.lt_of_le_of_lt hmax (by norm_num))
      exact hg (checkRangeFast_sound stage5_r3_ok stage5_bd_ok hmin hq5 hbd.1 hbd.2)
  have hdvd37 : 37 ∣ 2 * n + 1 :=
    dvd_of_pow2_covers (by norm_num) ((by norm_num : 68719476773 = 2 ^ (37 - 1) + 37) ▸ hN36) hg prim37_ok
  have hdvd43730115 : 43730115 ∣ 2 * n + 1 :=
    (by norm_num : Nat.Coprime 1181895 37).mul_dvd_of_dvd_of_dvd hdvd1181895 hdvd37
  have hn_gt : 34359738386 < n := by
    have hN36' : 2 * 34359738386 + 1 < 2 * n + 1 :=
      (by norm_num : 68719476773 = 2 * 34359738386 + 1) ▸ hN36
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hN36')
  rcases h7 with hr7 | hr7
  · have hdvd7 : 7 ∣ 2 * n + 1 := Nat.dvd_of_mod_eq_zero hr7
    have hdvd306 : 306110805 ∣ 2 * n + 1 :=
      (by norm_num : Nat.Coprime 43730115 7).mul_dvd_of_dvd_of_dvd hdvd43730115 hdvd7
    exact h1 n hn_gt (Nat.mod_eq_zero_of_dvd hdvd306)
  · exact h2 n hn_gt (Nat.mod_eq_zero_of_dvd hdvd43730115) hr7

end OMA.R_oeis_a282459_R1_H1_R1
