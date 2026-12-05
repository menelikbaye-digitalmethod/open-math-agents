import OMAStatements.S_oeis_a350085

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hdvd : p ∣ n
    · obtain ⟨n', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hn'1 : 1 ≤ n' := by nlinarith
      have hn'_lt : n' < p * n' := by nlinarith
      obtain ⟨e', m, heq, hndvd⟩ := ih n' hn'_lt hn'1
      exact ⟨e' + 1, m, by rw [heq, pow_succ']; ring, hndvd⟩
    · exact ⟨0, n, by simp, hdvd⟩

private lemma pow_mod2_of_odd {x n : ℕ} (hx : x % 2 = 1) : x ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma isTotient_one : OMA.S_oeis_a350085.IsTotient 1 :=
  ⟨1, by decide⟩

private lemma isTotient_two : OMA.S_oeis_a350085.IsTotient 2 :=
  ⟨3, by decide⟩

private lemma odd_ge_three_isNontotient {m : ℕ} (hm3 : 3 ≤ m) (hodd : m % 2 = 1) :
    OMA.S_oeis_a350085.IsNontotient m := by
  refine ⟨by omega, ?_⟩
  rintro ⟨x, hx⟩
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x by omega) with rfl | rfl | rfl | hgt2
  · simp at hx; omega
  · simp at hx; omega
  · have h2 : Nat.totient 2 = 1 := by decide
    omega
  · have hev : Even (Nat.totient x) := Nat.totient_even hgt2
    rw [hx, Nat.even_iff] at hev
    omega

private lemma infinite_nontotients :
    (Set.ofPred OMA.S_oeis_a350085.IsNontotient).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨2 * N + 3, ?_, by omega⟩
  exact odd_ge_three_isNontotient (by omega) (by omega)

private lemma even_lt_14_isTotient {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < 14) (hev : m % 2 = 0) :
    OMA.S_oeis_a350085.IsTotient m := by
  rcases (show m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨13, by decide⟩

private lemma three_le_of_isNontotient {m : ℕ} (hm : OMA.S_oeis_a350085.IsNontotient m) :
    3 ≤ m := by
  obtain ⟨hm1, hnt⟩ := hm
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hge3
  · exact False.elim (hnt isTotient_one)
  · exact False.elim (hnt isTotient_two)
  · exact hge3

private lemma sInf_witness_iff (m : ℕ) :
    sInf {k : ℕ | 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k)} ≠ 0 ↔
    ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k) := by
  set S : Set ℕ :=
    {k : ℕ | 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k)}
  constructor
  · intro hne0
    have hnonempty : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Nat.sInf_empty] at hne0
      exact hne0 rfl
    obtain ⟨k, hk⟩ := hnonempty
    exact ⟨k, hk⟩
  · intro hex
    have hmem : sInf S ∈ S := Nat.sInf_mem hex
    have hgt1 : 1 < sInf S := hmem.1
    omega

private lemma main_iff_forall_nontotient :
    type_of% @OMA.S_oeis_a350085.main ↔
    (∀ m : ℕ, OMA.S_oeis_a350085.IsNontotient m →
      ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
        ¬ OMA.S_oeis_a350085.IsTotient (m * k)) := by
  constructor
  · intro hmain m hm
    classical
    set idx := Nat.count OMA.S_oeis_a350085.IsNontotient m
    have hnth : OMA.S_oeis_a350085.A007617 (idx + 1) = m := by
      unfold OMA.S_oeis_a350085.A007617
      simp only [Nat.add_sub_cancel]
      exact Nat.nth_count hm
    have hne0 := hmain (idx + 1) (by omega)
    unfold OMA.S_oeis_a350085.a at hne0
    rw [hnth] at hne0
    exact (sInf_witness_iff m).mp hne0
  · intro hall n hn1
    have hmem : OMA.S_oeis_a350085.IsNontotient (OMA.S_oeis_a350085.A007617 n) := by
      unfold OMA.S_oeis_a350085.A007617
      exact Nat.nth_mem_of_infinite infinite_nontotients (n - 1)
    unfold OMA.S_oeis_a350085.a
    exact (sInf_witness_iff (OMA.S_oeis_a350085.A007617 n)).mpr (hall _ hmem)

private lemma totient_eq_two_mul_odd {m x : ℕ} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (hx_tot : Nat.totient x = 2 * m) :
    ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 1 ≤ e ∧ 2 * m = r ^ (e - 1) * (r - 1) := by
  have hx1 : 1 ≤ x := by
    rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hpos
    · simp at hx_tot; omega
    · omega
  obtain ⟨a, y, hxy, hndvd2⟩ := extract_prime_pow Nat.prime_two x hx1
  have hy1 : 1 ≤ y := by
    rcases y with _ | y'
    · simp at hxy; omega
    · omega
  have hy_odd : y % 2 = 1 := by omega
  have hcop2 : (2 ^ a).Coprime y :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).pow_left a
  have htot_split : Nat.totient x = Nat.totient (2 ^ a) * Nat.totient y := by
    rw [hxy, Nat.totient_mul hcop2]
  have ha_le1 : a = 0 ∨ a = 1 := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | ha3
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have ht4 : Nat.totient (2 ^ 2) = 2 := by decide
      rw [ht4] at htot_split
      have htot_y : Nat.totient y = m := by omega
      exact (odd_ge_three_isNontotient hm3 hm_odd).2 ⟨y, htot_y⟩
    · exfalso
      have ht2a : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp
      have h4_dvd_pow : 4 ∣ 2 ^ (a - 1) := ⟨2 ^ (a - 3), by
        have heq_a : a - 1 = 2 + (a - 3) := by omega
        rw [heq_a, pow_add]
        ring⟩
      have h4_dvd_tot : 4 ∣ 2 * m := by
        rw [← hx_tot, htot_split, ht2a]
        exact dvd_mul_of_dvd_left h4_dvd_pow _
      obtain ⟨q, hq⟩ := h4_dvd_tot
      omega
  have htot_2a : Nat.totient (2 ^ a) = 1 := by
    rcases ha_le1 with rfl | rfl <;> decide
  have hy_tot : Nat.totient y = 2 * m := by
    rw [htot_2a, one_mul] at htot_split
    omega
  have hy_gt1 : 1 < y := by
    rcases eq_or_lt_of_le hy1 with rfl | hgt1
    · simp at hy_tot; omega
    · exact hgt1
  set r := y.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ y := Nat.minFac_dvd y
  have hr_odd : r % 2 = 1 := by
    obtain ⟨u, hu⟩ := hr_dvd
    by_contra hev
    have hr0 : r % 2 = 0 := by omega
    rw [hu, Nat.mul_mod, hr0, zero_mul] at hy_odd
    omega
  obtain ⟨e, z, hyrz, hndvd_r⟩ := extract_prime_pow hr y hy1
  have he1 : 1 ≤ e := by
    rcases e with _ | e'
    · simp at hyrz; exact False.elim (hndvd_r (hyrz ▸ hr_dvd))
    · omega
  have hz1 : 1 ≤ z := by
    rcases z with _ | z'
    · simp at hyrz; omega
    · omega
  have hz_odd : z % 2 = 1 := by
    by_contra hev
    have hz0 : z % 2 = 0 := by omega
    rw [hyrz, Nat.mul_mod, hz0, mul_zero] at hy_odd
    omega
  have hcop_rz : (r ^ e).Coprime z := (hr.coprime_iff_not_dvd.mpr hndvd_r).pow_left e
  have hy_split : 2 * m = (r ^ (e - 1) * (r - 1)) * Nat.totient z := by
    rw [← hy_tot, hyrz, Nat.totient_mul hcop_rz, Nat.totient_prime_pow hr he1]
  have hz_eq1 : z = 1 := by
    by_contra hzne1
    have hz_gt2 : 2 < z := by omega
    have htz_ev : Even (Nat.totient z) := Nat.totient_even hz_gt2
    obtain ⟨uz, huz⟩ := htz_ev
    have hr1_ev : 2 ∣ r - 1 := ⟨(r - 1) / 2, by omega⟩
    obtain ⟨ur, hur⟩ := hr1_ev
    have h4 : 4 ∣ 2 * m := ⟨r ^ (e - 1) * ur * uz, by
      rw [hy_split, hur, huz]
      ring⟩
    obtain ⟨q, hq⟩ := h4
    omega
  rw [hz_eq1, Nat.totient_one, mul_one] at hy_split
  have hr_mod4 : r % 4 = 3 := by
    rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with hm1 | hm3_r
    · exfalso
      have h4_r1 : 4 ∣ r - 1 := ⟨(r - 1) / 4, by omega⟩
      obtain ⟨w, hw⟩ := h4_r1
      have h4 : 4 ∣ 2 * m := ⟨r ^ (e - 1) * w, by rw [hy_split, hw]; ring⟩
      obtain ⟨q, hq⟩ := h4
      omega
    · exact hm3_r
  exact ⟨r, e, hr, hr_mod4, he1, hy_split⟩

private lemma witness_two_of_odd_generic {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (hgen : ∀ r e : ℕ, r.Prime → r % 4 = 3 → 1 ≤ e → 2 * m ≠ r ^ (e - 1) * (r - 1)) :
    ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k) := by
  refine ⟨2, by omega, isTotient_two, ?_⟩
  rintro ⟨x, hx⟩
  rw [mul_comm] at hx
  obtain ⟨r, e, hr, hr4, he1, heq⟩ := totient_eq_two_mul_odd hm3 hm_odd hx
  exact hgen r e hr hr4 he1 heq

private lemma main_from_hyps
    (h1 : ∀ r e : ℕ, r.Prime → r % 4 = 3 → 1 ≤ e →
      3 ≤ (r ^ (e - 1) * (r - 1)) / 2 →
      ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
        ¬ OMA.S_oeis_a350085.IsTotient (((r ^ (e - 1) * (r - 1)) / 2) * k))
    (h2 : ∀ m : ℕ, 14 ≤ m → m % 2 = 0 → ¬ OMA.S_oeis_a350085.IsTotient m →
      ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
        ¬ OMA.S_oeis_a350085.IsTotient (m * k)) :
    type_of% @OMA.S_oeis_a350085.main := by
  rw [main_iff_forall_nontotient]
  intro m hm
  have hm3 : 3 ≤ m := three_le_of_isNontotient hm
  rcases (show m % 2 = 1 ∨ m % 2 = 0 by omega) with hm_odd | hm_ev
  · by_cases hex : ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 1 ≤ e ∧ 2 * m = r ^ (e - 1) * (r - 1)
    · obtain ⟨r, e, hr, hr4, he1, heq⟩ := hex
      have hm_div : (r ^ (e - 1) * (r - 1)) / 2 = m := by omega
      have hres := h1 r e hr hr4 he1 (by omega)
      rwa [hm_div] at hres
    · exact witness_two_of_odd_generic hm3 hm_odd
        (fun r e hr hr4 he1 heq => hex ⟨r, e, hr, hr4, he1, heq⟩)
  · by_cases hm14 : 14 ≤ m
    · exact h2 m hm14 hm_ev hm.2
    · exact False.elim (hm.2 (even_lt_14_isTotient hm.1 (by omega) hm_ev))

namespace OMA.R_oeis_a350085_R1

/-- Existence of a totient multiplier k > 1 producing a nontotient for the exceptional odd family m = (r^(e-1) * (r - 1)) / 2 ≥ 3 with r ≡ 3 (mod 4) prime (where k = 2 fails). -/
def H1 : Prop :=
  ∀ r e : ℕ, r.Prime → r % 4 = 3 → 1 ≤ e →
    3 ≤ (r ^ (e - 1) * (r - 1)) / 2 →
    ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (((r ^ (e - 1) * (r - 1)) / 2) * k)

/-- Existence of a totient multiplier k > 1 producing a nontotient for even nontotients m ≥ 14 (Song's A350086 Conjecture 1). -/
def H2 : Prop :=
  ∀ m : ℕ, 14 ≤ m → m % 2 = 0 → ¬ OMA.S_oeis_a350085.IsTotient m →
    ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350085.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a350085.main) :
    H1 ∧ H2 := by
  have hall := main_iff_forall_nontotient.mp hmain
  refine ⟨?_, ?_⟩
  · intro r e hr hr4 he1 hm3
    set m := (r ^ (e - 1) * (r - 1)) / 2
    have hr_odd : r % 2 = 1 := by omega
    have hpow_odd : r ^ (e - 1) % 2 = 1 := pow_mod2_of_odd hr_odd
    have hr1_half_odd : ((r - 1) / 2) % 2 = 1 := by omega
    have hm_eq : m = r ^ (e - 1) * ((r - 1) / 2) := by
      unfold m
      have hr1_eq : r - 1 = 2 * ((r - 1) / 2) := by omega
      conv_lhs => rw [hr1_eq]
      rw [show r ^ (e - 1) * (2 * ((r - 1) / 2)) =
        2 * (r ^ (e - 1) * ((r - 1) / 2)) by ring,
        Nat.mul_div_right _ (by omega)]
    have hm_odd : m % 2 = 1 := by
      rw [hm_eq, Nat.mul_mod, hpow_odd, hr1_half_odd]
    exact hall m (odd_ge_three_isNontotient hm3 hm_odd)
  · intro m hm14 _ hnt
    exact hall m ⟨by omega, hnt⟩

end OMA.R_oeis_a350085_R1
