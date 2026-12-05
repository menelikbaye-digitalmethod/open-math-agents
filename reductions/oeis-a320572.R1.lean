import OMAStatements.S_oeis_a320572

/-!
# Reducing the first occurrence of all nonzero digits in powers

Credit: @kelanok

The source is Robert Israel's conjecture in https://oeis.org/A320572.
For normalized bases, suffix certificates settle the entire last-digit-8 class,
all but one residue class ending in 4, and all odd multiples of 625. In the
exceptional class ending in 4 only digit 5 remains. Removing decimal trailing
zeros also gives the exact value on every twice-power-of-ten base.

The irrational-rotation argument adapts `proofs/mse-3371305.lean`
(https://github.com/lefttosolve2/open-math-agents/pull/14775) via
`reductions/oeis-a391120.R1.lean`
(https://github.com/lefttosolve2/open-math-agents/pull/114398).
-/
namespace OMA.R_oeis_a320572_R1
open Real Set OMA.S_oeis_a320572

/-- For bases outside the three settled families, it suffices to cover the digits by power 14. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → ¬ 10 ∣ n → n % 10 ≠ 4 → n % 10 ≠ 8 →
  ¬ 625 ∣ n → Covers n 14

/-- This is the only digit still needed for the exceptional bases ending in 4. -/
def H2 : Prop := ∀ n : ℕ, n % 250000 = 140624 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 5 ∈ Nat.digits 10 (n ^ k)

section


private theorem irrational_log {u : ℕ} (hu : 1 < u) (h10 : ¬ 10 ∣ u) :
    Irrational (logb 10 u) := by
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hc : 0 < logb (10 : ℝ) u := logb_pos (by norm_num) (by exact_mod_cast hu)
  have hcast : (q.num : ℝ) / (q.den : ℝ) = logb 10 u := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den q)
    simpa [hq] using h
  have he := (div_eq_iff hd.ne').mp hcast
  have ha : 0 < q.num := by exact_mod_cast (he ▸ mul_pos hc hd)
  have hn : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg ha.le
  have hp : (10 : ℝ) ^ q.num.toNat = (u : ℝ) ^ q.den := by
    rw [← rpow_natCast, hn, he, rpow_mul_natCast (by norm_num : 0 ≤ (10 : ℝ)),
      rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < u by omega))]
  have hp' : (10 : ℕ) ^ q.num.toNat = u ^ q.den := by exact_mod_cast hp
  have hdiv : 10 ∣ u ^ q.den := hp' ▸ dvd_pow_self 10 (by omega)
  have htwo := (by decide : Nat.Prime 2).dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans hdiv)
  have hfive := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans hdiv)
  exact h10 (by omega)

private theorem digits_div (m j : ℕ) :
    Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : m = 0
    · simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h]
      rfl

private theorem leading (u n : ℕ) (hu : 1 < u) (hirr : Irrational (logb 10 u)) (hn : 0 < n) :
    ∃ k j : ℕ, u ^ k / 10 ^ j = n := by
  let c := logb 10 u
  let Q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hc : 0 < c := logb_pos (by norm_num) (by exact_mod_cast hu)
  have hdZ : DenseRange (fun k : ℤ => k • Q c) := by
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa [c] using hirr)
  have hdN : DenseRange (fun k : ℕ => Q ((k : ℝ) * c)) := by
    simpa only [Q, ← nsmul_eq_mul, AddCircle.coe_nsmul] using
      denseRange_zsmul_iff_nsmul.mp hdZ
  let a := logb 10 n
  let b := logb 10 (n + 1 : ℕ)
  have hnh : (0 : ℝ) < n := by exact_mod_cast hn
  have hab : a < b := logb_lt_logb (by norm_num) hnh (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨m, hm⟩ := exists_nat_gt (b / c)
  have hb : b < (m : ℝ) * c := (div_lt_iff₀ hc).mp hm
  let I := Ioo (a - (m : ℝ) * c) (b - (m : ℝ) * c)
  have hopen : IsOpen (Q '' I) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hin : (Q '' I).Nonempty := (nonempty_Ioo.mpr (sub_lt_sub_right hab _)).image _
  obtain ⟨_, ⟨x, hx, hqx⟩, ⟨k, hqk⟩⟩ := hdN.inter_open_nonempty _ hopen hin
  have heq : Q ((k : ℝ) * c - x) = 0 := by
    change ((↑((k : ℝ) * c - x)) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub]
    change Q ((k : ℝ) * c) - Q x = 0
    change Q ((k : ℝ) * c) = _ at hqk
    rw [hqk, hqx, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp heq
  have hzR : (z : ℝ) = (k : ℝ) * c - x := by
    simpa only [zsmul_eq_mul, mul_one] using hz
  have hlo : a < x + (m : ℝ) * c := by linarith [hx.1]
  have hhi : x + (m : ℝ) * c < b := by linarith [hx.2]
  have hzpos : 0 < (z : ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg k) hc.le]
  have hzN : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hzpos.le)
  let N := m + k
  have hs : (N : ℝ) * c = (x + (m : ℝ) * c) + (z.toNat : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, hzN, hzR]
    ring
  have hpow : (u : ℝ) ^ N = (10 : ℝ) ^ (x + (m : ℝ) * c) * (10 : ℝ) ^ z.toNat := by
    rw [← rpow_natCast (10 : ℝ) z.toNat, ← rpow_add (by norm_num : 0 < (10 : ℝ)), ← hs]
    dsimp [c]
    rw [← logb_pow, rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (pow_pos (show 0 < u by omega) N))]
  have h₁ : (n : ℝ) < (10 : ℝ) ^ (x + (m : ℝ) * c) := by
    rw [← rpow_logb (by norm_num : 0 < (10 : ℝ)) (by norm_num) hnh]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hlo
  have h₂ : (10 : ℝ) ^ (x + (m : ℝ) * c) < (n + 1 : ℕ) := by
    rw [← rpow_logb (by norm_num : 0 < (10 : ℝ)) (by norm_num)
      (show (0 : ℝ) < (n + 1 : ℕ) by positivity)]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hhi
  refine ⟨N, z.toNat, Nat.div_eq_of_lt_le ?_ ?_⟩
  · exact_mod_cast ((mul_lt_mul_of_pos_right h₁ (show (0 : ℝ) < 10 ^ z.toNat by positivity)).le.trans_eq hpow.symm)
  · exact_mod_cast (hpow.trans_lt (mul_lt_mul_of_pos_right h₂ (show (0 : ℝ) < 10 ^ z.toNat by positivity)))


private lemma covers_shift (n j m : ℕ) (hn : 0 < n) : Covers (10 ^ j * n) m ↔ Covers n m := by
  unfold Covers
  have same (d k : ℕ) (hd : 1 ≤ d) : d ∈ Nat.digits 10 ((10 ^ j * n) ^ k) ↔
      d ∈ Nat.digits 10 (n ^ k) := by
    rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (pow_pos hn k)]
    simp [show d ≠ 0 by omega]
  constructor <;> intro h d h1 h9 <;> obtain ⟨k, hk, hm, hh⟩ := h d h1 h9
  · exact ⟨k, hk, hm, (same d k h1).1 hh⟩
  · exact ⟨k, hk, hm, (same d k h1).2 hh⟩

lemma trailing_zeros (n j : ℕ) (hn : 0 < n) : a (10 ^ j * n) = a n := by
  classical
  have e (m : ℕ) : (1 ≤ m ∧ Covers (10 ^ j * n) m) ↔ (1 ≤ m ∧ Covers n m) :=
    and_congr_right fun _ => covers_shift n j m hn
  have ex := exists_congr e
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ Covers n m
  · have h' := ex.2 h
    unfold a; rw [dif_pos h', dif_pos h]
    exact le_antisymm (Nat.find_min' h' ((e _).2 (Nat.find_spec h)))
      (Nat.find_min' h ((e _).1 (Nat.find_spec h')))
  · unfold a; rw [dif_neg h, dif_neg (fun h' => h (ex.1 h'))]

private lemma a_one : a 1 = 0 := by
  classical
  unfold a; apply dif_neg
  rintro ⟨m, _, h⟩
  obtain ⟨k, _, _, hk⟩ := h 2 (by decide) (by decide)
  rw [one_pow] at hk
  exact (by decide : 2 ∉ Nat.digits 10 1) hk

/-- A single power starting with 123456789 certifies that the sequence is defined. -/
private lemma eventually_covers {n : ℕ} (hn : 1 < n) (h10 : ¬ 10 ∣ n) :
    ∃ m : ℕ, 1 ≤ m ∧ Covers n m := by
  obtain ⟨k, j, h⟩ := leading n 123456789 hn (irrational_log hn h10) (by decide)
  have hk : 1 ≤ k := by
    by_contra! h0
    obtain rfl : k = 0 := by omega
    rw [pow_zero] at h
    have := Nat.div_le_self 1 (10 ^ j)
    omega
  refine ⟨k, hk, fun d hd1 hd9 => ⟨k, hk, le_rfl, List.mem_of_mem_drop (i := j) ?_⟩⟩
  rw [← digits_div, h]
  interval_cases d <;> decide

lemma zero_iff (n : ℕ) (hn : 0 < n) : a n = 0 ↔ ∃ j : ℕ, n = 10 ^ j := by
  constructor
  · intro h
    obtain ⟨j, m, h10, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 10 (by decide)
    have hp : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at h10)
    rw [hm, trailing_zeros m j hp] at h
    have hm1 : m = 1 := by
      by_contra h1
      have ex := eventually_covers (show 1 < m by omega) h10
      classical
      unfold a at h; rw [dif_pos ex] at h
      exact (by have := (Nat.find_spec ex).1; omega)
    exact ⟨j, by simpa [hm1] using hm⟩
  · rintro ⟨j, rfl⟩
    simpa using (trailing_zeros 1 j (by decide)).trans a_one

private lemma a_two : a 2 = 15 := by
  classical
  have mask : ∀ d : Fin 9, ∃ i : Fin 15, (d.val + 1) ∈ Nat.digits 10 (2 ^ (i.val + 1)) := by decide
  have cover : Covers 2 15 := by
    intro d h1 h9
    obtain ⟨i, hi⟩ := mask ⟨d-1, by omega⟩
    exact ⟨i+1, by omega, by omega, by simpa [Nat.sub_add_cancel h1] using hi⟩
  have ex : ∃ m : ℕ, 1 ≤ m ∧ Covers 2 m := ⟨15, by decide, cover⟩
  have no7 : ∀ i : Fin 15, 7 ∉ Nat.digits 10 (2 ^ i.val) := by decide
  have small := Nat.find_min' ex (show 1 ≤ 15 ∧ Covers 2 15 from ⟨by decide, cover⟩)
  have large : 15 ≤ Nat.find ex := by
    by_contra! h
    obtain ⟨i, _, hi, hd⟩ := (Nat.find_spec ex).2 7 (by decide) (by decide)
    exact no7 ⟨i, by omega⟩ hd
  unfold a; rw [dif_pos ex]; omega

lemma twice_power (j : ℕ) : a (2 * 10 ^ j) = 15 := by
  rw [mul_comm, trailing_zeros 2 j (by decide), a_two]

private lemma digit_at {m i d : ℕ} (hd : 0 < d) (h : (m / 10 ^ i) % 10 = d) :
    d ∈ Nat.digits 10 m := by
  apply List.mem_of_mem_drop (i := i)
  rw [← digits_div]
  have hn : m / 10 ^ i ≠ 0 := by intro he; simp [he] at h; omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hn, h]
  simp

private abbrev Seen (n d : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ d ∈ Nat.digits 10 (n ^ k)

/-- A successful node covers its residue class. Otherwise all its one-digit extensions must pass. -/
private def tree (b : ℕ) (hit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, j, r => hit j r
  | fuel+1, j, r => hit j r || (List.range b).all (fun t =>
      tree b hit fuel (j+1) (r + b^(j+1)*t))

private lemma tree_sound {b n : ℕ} (hb : 0 < b) {hit : ℕ → ℕ → Bool} {P : Prop}
    (local_ok : ∀ j r, n % b^(j+1) = r → hit j r = true → P) :
    ∀ fuel j r, n % b^(j+1) = r → tree b hit fuel j r = true → P := by
  intro fuel; induction fuel with
  | zero => exact fun j r hr h => local_ok j r hr h
  | succ fuel ih =>
    intro j r hr h
    have hh := Bool.or_eq_true_iff.mp h
    rcases hh with leaf | branches
    · exact local_ok j r hr leaf
    · let t := (n / b^(j+1)) % b
      apply ih (j+1) (r + b^(j+1)*t)
      · rw [pow_succ b (j+1), Nat.mod_mul, hr]
      · exact List.all_eq_true.1 branches t (List.mem_range.2 (Nat.mod_lt _ hb))

private def lastDigit (x j : ℕ) : ℕ := (x % (10^(j+1))) / 10^j

private lemma digit_of_suffix {v x j d : ℕ} (hd : 0 < d) (he : v ≡ x [MOD 10^(j+1)])
    (h : lastDigit x j = d) : d ∈ Nat.digits 10 v := by
  apply digit_at hd (i := j)
  change x % 10^(j+1) / 10^j = d at h
  rw [← he, pow_succ, Nat.mod_mul_right_div_self] at h
  exact h

/-- Decimal certificates can stop at the exceptional class only for digit 5. -/
private def decimalHit (d j r : ℕ) : Bool :=
  (List.range 14).any (fun i => lastDigit (r^(i+1)) j == d) ||
    decide (d = 5 ∧ 250000 ∣ 10^(j+1) ∧ r % 250000 = 140624)

private lemma decimal_local {n j r d : ℕ} (hd : 0 < d) (hr : n % 10^(j+1) = r)
    (h : decimalHit d j r = true) : Seen n d ∨ (d = 5 ∧ n % 250000 = 140624) := by
  have hn : n ≡ r [MOD 10^(j+1)] := hr ▸ (Nat.mod_modEq ..).symm
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨i, hi, e⟩ := List.any_eq_true.mp h
    have hb := List.mem_range.mp hi
    exact Or.inl ⟨i+1, by omega, by omega, digit_of_suffix hd (hn.pow (i+1)) (beq_iff_eq.1 e)⟩
  · obtain ⟨he, hv, hrem⟩ := of_decide_eq_true h
    exact Or.inr ⟨he, Eq.trans (hn.of_dvd hv) hrem⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma decimal_certificates : ∀ d : Fin 9,
    tree 10 (decimalHit (d+1)) 5 0 4 = true ∧ tree 10 (decimalHit (d+1)) 4 0 8 = true := by
  decide +kernel

lemma ending_four_or_eight {n d : ℕ} (hn : n % 10 = 4 ∨ n % 10 = 8) (h1 : 1 ≤ d)
    (h9 : d ≤ 9) : Seen n d ∨ (d = 5 ∧ n % 250000 = 140624) := by
  have cert := decimal_certificates ⟨d-1, by omega⟩
  change tree 10 (decimalHit (d-1+1)) 5 0 4 = true ∧ _ at cert
  simp only [Nat.sub_add_cancel h1] at cert
  rcases hn with h | h
  · exact tree_sound (by decide : 0 < 10) (fun _ _ => decimal_local h1) 5 0 4 (by simpa using h) cert.1
  · exact tree_sound (by decide : 0 < 10) (fun _ _ => decimal_local h1) 4 0 8 (by simpa using h) cert.2

/-- Write the base as 625·u. The first j+1 digits of its kth power depend only
on u modulo 2^(j+1) whenever j+1 ≤ 4k, because 5^(j+1) already divides 625^k. -/
private def dyadicHit (d j r : ℕ) : Bool := (List.range 14).any fun i =>
  decide (j+1 ≤ 4*(i+1)) && (lastDigit ((625*r)^(i+1)) j == d)

private lemma dyadic_local {u j r d : ℕ} (hd : 0 < d) (hr : u % 2^(j+1) = r)
    (h : dyadicHit d j r = true) : Seen (625*u) d := by
  obtain ⟨i, hi, ei⟩ := List.any_eq_true.mp h
  obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp ei
  have hk := List.mem_range.mp hi
  have hu : u ≡ r [MOD 2^(j+1)] := hr ▸ (Nat.mod_modEq ..).symm
  have hdvd : 5^(j+1) ∣ 625^(i+1) := by
    change 5^(j+1) ∣ (5^4)^(i+1)
    rw [← pow_mul]
    exact Nat.pow_dvd_pow 5 (of_decide_eq_true hs)
  have hm := ((hu.pow (i+1)).mul_left' (625^(i+1))).of_dvd
    (Nat.mul_dvd_mul_right hdvd (2^(j+1)))
  rw [← mul_pow] at hm
  change 625^(i+1)*u^(i+1) ≡ 625^(i+1)*r^(i+1) [MOD 10^(j+1)] at hm
  rw [← mul_pow, ← mul_pow] at hm
  exact ⟨i+1, by omega, by omega, digit_of_suffix hd hm (beq_iff_eq.1 he)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma dyadic_certificate : ∀ d : Fin 9, tree 2 (dyadicHit (d+1)) 32 0 1 = true := by
  decide +kernel

lemma odd_multiple_625 (u : ℕ) (hu : u % 2 = 1) : Covers (625*u) 14 := by
  intro d hd1 hd9
  have cert := dyadic_certificate ⟨d-1, by omega⟩
  change tree 2 (dyadicHit (d-1+1)) 32 0 1 = true at cert
  rw [Nat.sub_add_cancel hd1] at cert
  exact tree_sound (by decide : 0 < 2) (fun _ _ => dyadic_local hd1) 32 0 1 (by simpa using hu) cert

lemma ending_eight (n : ℕ) (hn : n % 10 = 8) : Covers n 14 := by
  intro d h1 h9
  rcases ending_four_or_eight (Or.inr hn) h1 h9 with good | ⟨_, h⟩
  · exact good
  · omega

private lemma normalized {m : ℕ} (h1 : H1) (h2 : H2) (hm : 2 < m) (h10 : ¬ 10 ∣ m) :
    Covers m 14 := by
  by_cases h4 : m % 10 = 4
  · intro d hd1 hd9
    rcases ending_four_or_eight (Or.inl h4) hd1 hd9 with good | ⟨rfl, hrem⟩
    · exact good
    · exact h2 m hrem
  by_cases h8 : m % 10 = 8
  · exact ending_eight m h8
  by_cases h625 : 625 ∣ m
  · obtain ⟨u, rfl⟩ := h625
    exact odd_multiple_625 u (by omega)
  exact h1 m hm h10 h4 h8 h625

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320572.main := by
  intro h1 h2 n hn
  obtain ⟨j, m, h10, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 10 (by decide)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at h10)
  by_cases h : m = 2
  · have he : n = 2 * 10^j := by rw [hm, h, mul_comm]
    have ha : a n = 15 := he ▸ twice_power j
    exact ⟨ha.le, ⟨fun _ => ⟨j, he⟩, fun _ => ha⟩⟩
  · have low : a n ≤ 14 := by
      rw [hm, trailing_zeros m j hmpos]
      by_cases ho : m = 1
      · rw [ho, a_one]; decide
      · have hc := normalized h1 h2 (show 2 < m by omega) h10
        have ex : ∃ k : ℕ, 1 ≤ k ∧ Covers m k := ⟨14, by decide, hc⟩
        classical
        unfold a; rw [dif_pos ex]; exact Nat.find_min' ex ⟨by decide, hc⟩
    refine ⟨by omega, ⟨fun he => by omega, ?_⟩⟩
    rintro ⟨k, rfl⟩; exact twice_power k

end OMA.R_oeis_a320572_R1
