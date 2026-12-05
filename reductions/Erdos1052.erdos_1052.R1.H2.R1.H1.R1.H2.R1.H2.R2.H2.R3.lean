import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-!
Reduce the fixed supplier problem for 5^4 to q = 11, 23, 29, 47, 59.
The general supplier bound 758 is due to @CataP97 (SupplierBound.lean,
2d0b6a2ab0aed5c55f495b83130f217c9a33f18c), building on the Graham path
weights and 5-adic estimates of @MatriX- in PR 39114. We retain that proof here
because the sibling theorem does not belong to the imported reduction chain.
The refined weights spend one factor of 5 in the seed. The Aurifeuillean
factorization for odd index divisors adapts @Progren's argument for 5^2.

For each residual problem the only possible prime divisors of the exponent
up to 79 are 2 and 3. The power of 3 dividing the exponent is bounded as well.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3

namespace FiveFourSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
private theorem weight_table_exists : Nonempty { f : ℕ → ℚ // ∀ q : ℕ, f q =
    if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1) } :=
  ⟨⟨fun q =>
    if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1), fun _ => rfl⟩⟩

variable (weights : { f : ℕ → ℚ // ∀ q : ℕ, f q =
    if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1) })


private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    weights.1 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [weights.2, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]
set_option maxHeartbeats 2000000 in

theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ weights.1 p ∧ weights.1 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weights.2]
  · rw [beta_default weights h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < weights.1 p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds weights hp).1
set_option maxHeartbeats 4000000 in

theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 759 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * weights.1 p ≤ weights.1 c := by
  have hB := (beta_bounds weights hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 759) (by norm_num) (hlarge hd) hB (by norm_num [weights.2])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : weights.1 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default weights
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplier, after weights.1, beta_bounds weights, beta_pos weights.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ weights.1 q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds weights hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    weights.1 q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc weights.1 199 ≤ (251/250 : ℚ)^2 := by norm_num [weights.2]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc weights.1 499 ≤ (251/250 : ℚ)^2 := by norm_num [weights.2]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : weights.1 q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds weights hq.two_le).2
    calc weights.1 q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ weights.1 q ∧ weights.1 q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, weights.1 q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, weights.1 q ≤ weights.1 79 * weights.1 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, weights.1 q ≤ ∏ q ∈ insert 79 U, weights.1 q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos weights (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 weights (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ weights.1 79 := (beta_pos weights (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ weights.1 19 := (beta_pos weights (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ weights.1 19 := by norm_num [weights.2]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ weights.1 q ∧ weights.1 q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos weights hqP.1.two_le).le, beta_smooth625 weights hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (weights.1 79) (weights.1 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 weights V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, weights.1 q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 weights U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ weights.1 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)
set_option maxHeartbeats 4000000 in

theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 758 := by
  obtain ⟨weights⟩ := weight_table_exists
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 759 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      weights.1 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * weights.1 p ≤ weights.1 c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [weights.2]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [weights.2]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge weights (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E weights.1
    (fun p hp => beta_bounds weights (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound weights.1 M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [weights.2])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 weights hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, weights.1 q ≤
      ((weights.1 3 * weights.1 7 * weights.1 31 * weights.1 127) * (2048 / 2047)) *
      (weights.1 79 * weights.1 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weights.1]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [weights.2])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, weights.1 q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos weights (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  norm_num [weights.2] at htotal

theorem supplier_of_unitaryPerfect_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hq : q.Prime) (hqd : q ∣ n) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1) :
    q ≤ 758 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, hq5⟩
  exact supplier_le hP h5 E ha hqP hq3

end FiveFourSupplier

namespace FiveFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- An odd prime divisor of x^(2^k) + 1 has an element of exact order 2^(k+1). -/
theorem order_lower {p x k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ x ^ (2 ^ k) + 1) : 2^(k+1) ≤ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hm : (x : ZMod p)^(2^k) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  have hx : (x : ZMod p) ≠ 0 := by
    intro h
    simp [h, zero_pow (show 2^k ≠ 0 by positivity)] at hm
  have hnot : (x : ZMod p)^(2^k) ≠ 1 := by
    rw [hm]
    intro h
    apply h2
    linear_combination (-1 : ZMod p) * h
  have hnext : (x : ZMod p)^(2^(k+1)) = 1 := by rw [pow_succ, pow_mul, hm]; norm_num
  have ho : orderOf (x : ZMod p) = 2^(k+1) := orderOf_eq_prime_pow hnot hnext
  rw [← ho]
  exact Nat.le_of_dvd (by have := hp.two_le; omega) (ZMod.orderOf_dvd_card_sub_one hx)

lemma double_step {a d : ℕ} (hd : d ∣ a) (hr : a % (d*2) ≠ d) : d*2 ∣ a := by
  obtain ⟨b, rfl⟩ := hd
  rw [Nat.mul_mod_mul_left] at hr
  have hb : b % 2 = 0 := by
    by_contra! hn
    have hb1 : b%2=1 := by omega
    simp [hb1] at hr
  exact Nat.mul_dvd_mul_left d (Nat.dvd_of_mod_eq_zero hb)

/- In this reduction a divisible by four would force a simple supplier far above 758. -/
set_option maxHeartbeats 1500000 in
theorem two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (ha0 : 0 < padicValNat 2 n) (ha : Even (padicValNat 2 n))
    (hex : ∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → 3 ∣ p+1 → p ≤ 758) :
    padicValNat 2 n % 4 = 2 := by
  let a := padicValNat 2 n
  change a%4=2
  by_contra hbad
  have h512 : 512 ∣ a := by
    have h4 : 4 ∣ a := by obtain ⟨v,hv⟩ := ha; change a = v+v at hv; omega
    have h8 : 8 ∣ a := double_step (d:=4) h4 (hex 2 (by decide))
    have h16 : 16 ∣ a := double_step (d:=8) h8 (hex 3 (by decide))
    have h32 : 32 ∣ a := double_step (d:=16) h16 (hex 4 (by decide))
    have h64 : 64 ∣ a := double_step (d:=32) h32 (hex 5 (by decide))
    have h128 : 128 ∣ a := double_step (d:=64) h64 (hex 6 (by decide))
    have h256 : 256 ∣ a := double_step (d:=128) h128 (hex 7 (by decide))
    have h512 : 512 ∣ a := double_step (d:=256) h256 (hex 8 (by decide))
    exact h512
  obtain ⟨t, ht⟩ := h512
  have hm3 : (2^a+1)%3=2 := by
    obtain ⟨b, hbe⟩ := ha
    change a=b+b at hbe
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
    have hh := h4.pow b
    rw [one_pow] at hh
    have hpow : 2^a = 4^b := by rw [hbe, ← two_mul, pow_mul]; norm_num
    change 2^a+1 ≡ 2 [MOD 3]
    simpa only [hpow] using hh.add_right 1
  obtain ⟨p,hp,hpdiv,hp3⟩ := exists_prime_mod3 _ hm3
  have h4pow : (2^a+1) % 5 = 2 := by
    have h16 : (16:ℕ) ≡ 1 [MOD 5] := by decide
    have hh := h16.pow (128*t)
    rw [one_pow] at hh
    have hpow : 2^a = 16^(128*t) := by rw [ht, show 512*t=4*(128*t) by ring, pow_mul]; norm_num
    change 2^a+1 ≡ 2 [MOD 5]
    simpa only [hpow] using hh.add_right 1
  have hp5 : p ≠ 5 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpdiv; omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hx : 0 < a := ha0
    have hd : 2 ∣ 2^a := dvd_pow_self _ hx.ne'
    have : 2 ∣ 1 := (Nat.dvd_add_right hd).mp hpdiv
    omega
  obtain ⟨hn5,hs⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by norm_num,hn5,h.2.ne'⟩) (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  have hpn : p ∣ n := by
    have hdiv := ((hpdiv.mul_right (1+5^4)).mul_right (∏ x ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ)), (x+1)))
    change p ∣ (2^(padicValNat 2 n)+1) * (1+5^4) * _ at hdiv
    rw [E] at hdiv
    have hr : p ∣ (2 ^ (padicValNat 2 n + 1) * 5 ^ 4) ∨ p ∣ ∏ x ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ)), x := hp.dvd_mul.mp hdiv
    rcases hr with h25 | hrest
    · rcases hp.dvd_mul.mp h25 with htwo|hfive
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow htwo))).elim
      · exact (hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow hfive))).elim
    · obtain ⟨v,hv,hdv⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hrest
      have hpv := (Nat.prime_dvd_prime_iff_eq hp (hP _ hv).1).mp hdv
      exact hpv ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1)
  have hle := hb p hp hpn hp2 hp5 (by omega)
  have hlarge : 2^(9+1) ≤ p-1 := by
    apply order_lower (x:=2^t) hp hp2
    change p ∣ (2^t)^512+1
    rw [←pow_mul, Nat.mul_comm t 512, ←ht]
    exact hpdiv
  norm_num at hlarge
  omega
end FiveFixed

namespace FiveFourSupplierSharpened
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
private theorem weight_table_exists : Nonempty { f : ℕ → ℚ // ∀ q : ℕ, f q =
    if q = 3 then 4 / 3 * (303 / 301) else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1) } :=
  ⟨⟨fun q =>
    if q = 3 then 4 / 3 * (303 / 301) else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1), fun _ => rfl⟩⟩

variable (weights : { f : ℕ → ℚ // ∀ q : ℕ, f q =
    if q = 3 then 4 / 3 * (303 / 301) else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1) })


private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    weights.1 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [weights.2, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]
set_option maxHeartbeats 2000000 in

theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ weights.1 p ∧ weights.1 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weights.2]
  · rw [beta_default weights h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < weights.1 p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds weights hp).1
set_option maxHeartbeats 4000000 in

theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 302 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * weights.1 p ≤ weights.1 c := by
  have hB := (beta_bounds weights hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 302) (by norm_num) (hlarge hd) hB (by norm_num [weights.2])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [weights.2])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [weights.2]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : weights.1 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default weights
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplierSharpened, after weights.1, beta_bounds weights, beta_pos weights.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ weights.1 q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds weights hq.two_le).1]

private theorem five_source {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ : ∃ k, a = 2*(2*k+1) := ⟨a/4, by omega⟩
  rw [hk,pow_mul]
  change 2^2+1 ∣ (2^2)^(2*k+1)+1
  simpa only [one_pow] using (show Odd (2*k+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=2^2) (y:=1)

private theorem tightened_budget {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hT : T ⊆ P) : ¬5^4 ∣ ∏ p ∈ T, (p+1) := by
  intro hc
  have hfull : 5^4 ∣ ∏ p ∈ P, (p+1) :=
    hc.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have hdiv : 5^4*5 ∣ 2^(m+1)*5^4*∏ p ∈ P,p := by
    rw [← E, mul_comm (5^4) 5]
    exact Nat.mul_dvd_mul ((five_source hmod).mul_right _) hfull
  rw [show 2^(m+1)*5^4*∏ p ∈ P,p = 5^4*(2^(m+1)*∏ p ∈ P,p) by ring] at hdiv
  have hrest : 5 ∣ 2^(m+1)*∏ p ∈ P,p := Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv
  have hprime : Nat.Prime 5 := by norm_num
  rcases hprime.dvd_mul.mp hrest with htwo | hp
  · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow htwo)
    omega
  · obtain ⟨p,hp,hdivp⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hp
    exact h5 ((Nat.prime_dvd_prime_iff_eq hprime (hP p hp).1).mp hdivp ▸ hp)

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 3 := by
  have hb := tightened_budget hP hP5 E hmod hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    weights.1 q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc weights.1 199 ≤ (251/250 : ℚ)^2 := by norm_num [weights.2]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc weights.1 499 ≤ (251/250 : ℚ)^2 := by norm_num [weights.2]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : weights.1 q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds weights hq.two_le).2
    calc weights.1 q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ weights.1 q ∧ weights.1 q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, weights.1 q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, weights.1 q ≤ weights.1 79 * weights.1 19 * (251/250 : ℚ)^1 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, weights.1 q ≤ ∏ q ∈ insert 79 U, weights.1 q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos weights (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 weights (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hmod hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 2 := by omega
  have hp79 : (0 : ℚ) ≤ weights.1 79 := (beta_pos weights (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ weights.1 19 := (beta_pos weights (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ weights.1 19 := by norm_num [weights.2]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ weights.1 q ∧ weights.1 q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos weights hqP.1.two_le).le, beta_smooth625 weights hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (weights.1 79) (weights.1 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 1 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 weights V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, weights.1 q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 weights U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^2 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^1 := by ring
      _ ≤ weights.1 19 * (251/250)^1 := mul_le_mul_of_nonneg_right halpha19 (by positivity)
set_option maxHeartbeats 4000000 in

theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 301 := by
  obtain ⟨weights⟩ := weight_table_exists
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 302 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      weights.1 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * weights.1 p ≤ weights.1 c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [weights.2]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [weights.2]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge weights (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E weights.1
    (fun p hp => beta_bounds weights (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound weights.1 M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [weights.2])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 weights hP h5 E hmod hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, weights.1 q ≤
      ((weights.1 3 * weights.1 7 * weights.1 31 * weights.1 127) * (2048 / 2047)) *
      (weights.1 79 * weights.1 19 * (251/250)^1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weights.1]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos weights (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [weights.2])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, weights.1 q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos weights (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  norm_num [weights.2] at htotal

theorem supplier_of_unitaryPerfect_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n) (hmod : padicValNat 2 n % 4 = 2)
    (hq : q.Prime) (hqd : q ∣ n) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1) :
    q ≤ 301 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, hq5⟩
  exact supplier_le hP h5 E ha hmod hqP hq3
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in

private theorem prod_custom {w : ℕ → ℚ} (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ w q ∧ w q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, w q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in

private theorem custom_budget {w : ℕ → ℚ} (hwpos : ∀ q : ℕ, q.Prime → 1 ≤ w q)
    (hwle : ∀ q : ℕ, q ≠ 3 → w q ≤ weights.1 q) (h19bound : (251/250 : ℚ) ≤ w 19) {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, w q ≤ w 79 * w 19 * (251/250 : ℚ)^1 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, w q ≤ ∏ q ∈ insert 79 U, w q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (by have := hwpos q (hP q (hLP hq)).1; linarith))
      (fun q hq _ => hwpos q (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hmod hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 2 := by omega
  have hp79 : (0 : ℚ) ≤ w 79 := by have := hwpos 79 (by norm_num); linarith
  have hp19 : (0 : ℚ) ≤ w 19 := by linarith
  have halpha19 := h19bound
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ w q ∧ w q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    have hq3 : q ≠ 3 := fun e => hnm q hqL (e ▸ ⟨2,by decide⟩)
    exact ⟨by have := hwpos q hqP.1; linarith, (hwle q hq3).trans (beta_smooth625 weights hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1)⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (w 79) (w 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 1 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_custom V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, w q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_custom U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^2 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^1 := by ring
      _ ≤ w 19 * (251/250)^1 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- If r supplies 3, then another prime divisor of r+1 has no retained parent.
The path map selects 3 at r and unique supply excludes every other parent. -/
private theorem constrained_cut {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) (hrP : r ∈ P) (hr3 : 3 ∣ r+1)
    (hr35 : 35 ≤ r)
    (b7 b19 br : ℚ)
    (h7 : b7 = weights.1 7 ∨ (b7 = 8/7 ∧ 7 ∣ r+1))
    (h19 : b19 = weights.1 19 ∨ (b19 = 20/19 ∧ (19 ∣ r+1 ∨ 19 ∉ P)))
    (hbrlo : 1 + 1/(r:ℚ) ≤ br) (hbrhi : br ≤ ((r:ℚ)+1)/((r:ℚ)-1)) (hbrsmall : (4/3:ℚ)*br ≤ 2)
    (hbrstep : br = ((r:ℚ)+1)/((r:ℚ)-1) ∨
      ∀ p ∈ P, r ∣ p+1 → (1 + 1/(r:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) ≤ br)
    (hnum : (1 + 1/(2:ℚ)^20)*(626/625)*
      (((4/3*br*b7*weights.1 31*weights.1 127)*(2048/2047))*(weights.1 79*b19*(251/250))) < 2) : False := by
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hrne : r ≠ 79 ∧ r ≠ 157 ∧ r ≠ 313 ∧ r ≠ 31 ∧ r ≠ 127 := by omega
  obtain ⟨hr79,hr157,hr313,hr31,hr127⟩ := hrne
  have hrOld : weights.1 r = ((r:ℚ)+1)/((r:ℚ)-1) := by
    apply beta_default weights
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> omega
  let w (p : ℕ) : ℚ := if p=3 then 4/3*br else if p=r then br else if p=7 then b7 else if p=19 then b19 else weights.1 p
  have hw3 : w 3 = 4/3*br := by simp [w]
  have hw7 : w 7 = b7 := by simp [w,show (7:ℕ) ≠ r by omega]
  have hw19 : w 19 = b19 := by simp [w,show (19:ℕ) ≠ r by omega]
  have hwr : w r = br := by simp [w,show r ≠ 3 by omega]
  have hw79 : w 79 = weights.1 79 := by simp [w,Ne.symm hr79]
  have hw157 : w 157 = weights.1 157 := by simp [w,Ne.symm hr157]
  have hw313 : w 313 = weights.1 313 := by simp [w,Ne.symm hr313]
  have hw31 : w 31 = weights.1 31 := by simp [w,Ne.symm hr31]
  have hw127 : w 127 = weights.1 127 := by simp [w,Ne.symm hr127]
  have h7b : 8/7 ≤ b7 ∧ b7 ≤ weights.1 7 := by rcases h7 with rfl|⟨rfl,_⟩ <;> norm_num [weights.2]
  have h19b : 20/19 ≤ b19 ∧ b19 ≤ weights.1 19 := by rcases h19 with rfl|⟨rfl,_⟩ <;> norm_num [weights.2]
  have hwle (p : ℕ) (h3 : p ≠ 3) : w p ≤ weights.1 p := by
    by_cases hr : p=r
    · subst p; rwa [hwr,hrOld]
    by_cases he : p=7
    · subst p; exact hw7 ▸ h7b.2
    by_cases he' : p=19
    · subst p; exact hw19 ▸ h19b.2
    simp [w,h3,hr,he,he']
  have hb1 : 1 ≤ br := by
    have hnonneg : (0:ℚ) ≤ 1/(r:ℚ) := by positivity
    linarith only [hnonneg,hbrlo]
  have hwb (p : ℕ) (hp : 2 ≤ p) :
      1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases hp3 : p=3
    · subst p; rw [hw3]
      norm_num
      constructor <;> linarith only [hb1,hbrsmall]
    refine ⟨?_,(hwle p hp3).trans (beta_bounds weights hp).2⟩
    by_cases hr : p=r
    · subst p; rwa [hwr]
    by_cases he : p=7
    · subst p; rw [hw7]; norm_num; exact h7b.1
    by_cases he' : p=19
    · subst p; rw [hw19]; norm_num; exact h19b.1
    simpa [w,hp3,hr,he,he'] using (beta_bounds weights hp).1
  have hwge (p : ℕ) (hp : p.Prime) : 1 ≤ w p := by
    have h := (hwb p hp.two_le).1
    have : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
    linarith
  have hs : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ x, x.Prime → x ≠ 2 → x ∉ ({5}:Finset ℕ) → x ∣ p+1 → c ≤ x) →
      w c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*w p ≤ w c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1
    have hcp := (hP c hc).1
    have hc2 := (hP c hc).2
    have heq (x : ℕ) (hx : x.Prime) (hx2 : x ≠ 2) (hx5 : x ∉ ({5}:Finset ℕ))
        (hxp : x ∣ p+1) (hxr : x ∣ r+1) := S3 x hx hx2 hx5 p hp r hrP hxp hxr
    by_cases hc3 : c=3
    · subst c
      have hpr := heq 3 (by decide) (by decide) (by decide) hd hr3
      subst p; rw [hw3,hwr]; norm_num
    have hp3 : p ≠ 3 := by
      rintro rfl
      have := hcp.dvd_of_dvd_pow (show c ∣ 2^2 by exact hd)
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp this)
    by_cases hcr : c=r
    · subst c
      rcases hbrstep with deflt|step
      · exact (hne (hwr.trans deflt)).elim
      · rw [hwr]; exact (mul_le_mul_of_nonneg_left (hwb p hpp.two_le).2 (by positivity)).trans (step p hp hd)
    by_cases hc79 : c=79
    · subst c
      have he := S3 79 (by decide) (by decide) (by decide) p hp 157 h157 hd (by decide)
      subst p; rw [hw79,hw157]; norm_num [weights.2]
    by_cases hc157 : c=157
    · subst c
      have he := S3 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide)
      subst p; rw [hw157,hw313]; norm_num [weights.2]
    by_cases hc313 : c=313
    · subst c; exact (S8 313 (by norm_num) (by decide) (by decide) (by norm_num) p hp hd).elim
    have hdef : w c = weights.1 c := by
      by_cases hc7 : c=7
      · subst c; rw [hw7]
        rcases h7 with eq|⟨_,hdiv⟩
        · exact eq
        · have he := heq 7 (by decide) (by decide) (by decide) hd hdiv
          have := hmin 3 (by decide) (by decide) (by decide) (he ▸ hr3); omega
      by_cases hc19 : c=19
      · subst c; rw [hw19]
        rcases h19 with eq|⟨_,hdiv|habs⟩
        · exact eq
        · have he := heq 19 (by decide) (by decide) (by decide) hd hdiv
          have := hmin 3 (by decide) (by decide) (by decide) (he ▸ hr3); omega
        · exact (habs hc).elim
      simp [w,hc3,hcr,hc7,hc19]
    rw [hdef]
    have hmin3 := hmin 3 (by decide) (by decide) (by decide)
    have hc5 : c ≠ 5 := fun he => h5 (he ▸ hc)
    have hcl : 5 ≤ c := by
      have := hcp.two_le
      by_contra! hlt; interval_cases c <;> first | contradiction | norm_num at hcp
    have hh := beta_edge weights hpp (hP p hp).2 (fun he => h5 (he ▸ hp)) hmin3
      (fun ha => by have := hmin3 ha; omega) hcp hc2 hd hc79 hc157 hc313
    exact (mul_le_mul_of_nonneg_left (hwle p hp3) (by positivity)).trans hh
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK54 (by norm_num) E w (fun p hp => hwb p (hP p hp).1.two_le) hs
  let M := L.filter (fun q => ∃ k : ℕ, q+1 = 2^k)
  let Z := L.filter (fun q => ¬∃ k : ℕ, q+1 = 2^k)
  have hm := mersenne_bound w M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨lt_of_lt_of_le (by decide : (0:ℚ)<1) (hwge q (hP q (hLP (Finset.mem_filter.mp hq).1)).1),
      (hwb q (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩)
    ⟨hwge 3 (by decide),hwge 7 (by decide),hwge 31 (by decide),hwge 127 (by decide)⟩
  have hz := custom_budget weights hwge hwle (show (251/250:ℚ) ≤ w 19 by rw [hw19]; linarith [h19b.1])
    hP h5 E hmod ((Finset.filter_subset _ _).trans hLP : Z ⊆ P) h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L,w q ≤ ((w 3*w 7*w 31*w 127)*(2048/2047))*(w 79*w 19*(251/250)^1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q+1=2^k) w]
    have hn3 : 0 ≤ w 3 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 3 (by decide))
    have hn7 : 0 ≤ w 7 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 7 (by decide))
    have hn31 : 0 ≤ w 31 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 31 (by decide))
    have hn127 : 0 ≤ w 127 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 127 (by norm_num))
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (by have := hwge q (hP q (hLP (Finset.mem_filter.mp hq).1)).1; linarith))
      (by positivity)
  have hpower : (2:ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by decide) ha
  have htime : 1 + 1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hmain' : (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(626/625)*∏ q ∈ L,w q := by norm_num at hmain ⊢; exact hmain
  have htotal := hmain'.trans (mul_le_mul (mul_le_mul_of_nonneg_right htime (by norm_num : (0:ℚ) ≤ 626/625))
    hprod (Finset.prod_nonneg fun q hq => (by have := hwge q (hP q (hLP hq)).1; linarith)) (by positivity))
  rw [hw3,hw7,hw19,hw79,hw31,hw127,pow_one] at htotal
  exact (not_lt_of_ge htotal) hnum
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma initial_candidates {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) (hrP : r ∈ P) (hr3 : 3 ∣ r+1) :
    r ∈ ({11,23,29,41,47,59,83,113,149,167,191,227,239} : Finset ℕ) := by
  have hle := supplier_le hP h5 E ha hmod hrP hr3
  obtain ⟨S1,-,S3,-,-,S6,-,-⟩ := facts hP hK54 E
  have hsqr (c : ℕ) (hp : c.Prime) (h2 : c ≠ 2) (hn5 : c ∉ ({5}:Finset ℕ)) :=
    S6 c hp h2 hn5 r hrP
  have hbad (c : ℕ) (hp : c.Prime) (h2 : c ≠ 2) (hn5 : c ∉ ({5} : Finset ℕ))
      (h3 : 3 ∣ c+1) : ¬c ∣ r+1 := by
    intro hd
    have hcP := S1 c hp h2 hn5 r hrP hd
    have hcr := S3 3 (by decide) (by decide) (by decide) c hcP r hrP h3 hr3
    subst c
    have hone : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hd
    have hgt := hp.one_lt
    have hh := Nat.dvd_one.mp hone
    omega
  have h43 : ¬43 ∣ r+1 := by
    intro hd
    have h43P := S1 43 (by norm_num) (by decide) (by decide) r hrP hd
    have h11P := S1 11 (by norm_num) (by decide) (by decide) 43 h43P (by decide)
    have heq := S3 3 (by decide) (by decide) (by decide) 11 h11P r hrP (by decide) hr3
    omega
  have table : ∀ x : Fin 302, x.val.Prime → x.val ≠ 2 → x.val ≠ 5 → 3 ∣ x.val+1 →
    ¬ 9 ∣ x.val+1 → ¬ 49 ∣ x.val+1 →
    ¬ 11 ∣ x.val+1 → ¬ 17 ∣ x.val+1 → ¬ 23 ∣ x.val+1 →
    ¬ 29 ∣ x.val+1 → ¬ 47 ∣ x.val+1 → ¬ 43 ∣ x.val+1 →
    x.val ∈ ({11,23,29,41,47,59,83,113,149,167,191,227,239}:Finset ℕ) := by decide
  refine table ⟨r,by omega⟩ (hP r hrP).1 (hP r hrP).2 (fun he => h5 (he ▸ hrP)) hr3
    (hsqr 3 (by decide) (by decide) (by decide)) (hsqr 7 (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ h43
  all_goals apply hbad <;> decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in

private theorem no19_for_149 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : a % 4 = 2) (h149 : 149 ∈ P) : 19 ∉ P := by
  intro h19
  obtain ⟨S1, _, _, _, _, _, S7, _⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have h79 := S1 79 (by decide) (by decide) (by decide) 157 h157 (by decide)
  have hT : ({19,79,149} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff,h19,h79,h149]
  apply tightened_budget hP h5 E hmod hT
  decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in

theorem five_supplier_profile {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) (hrP : r ∈ P) (hr3 : 3 ∣ r+1) :
    r ∈ ({11,23,29,47,59}:Finset ℕ) := by
  obtain ⟨weights⟩ := weight_table_exists
  have ht := initial_candidates hP h5 E ha hmod hrP hr3
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (decide; done) | skip
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (8/7) (weights.1 19) (42/40)
      (Or.inr ⟨rfl,by decide⟩) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (8/7) (weights.1 19) (84/82)
      (Or.inr ⟨rfl,by decide⟩) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (weights.1 7) (20/19) (114/112)
      (Or.inl rfl) (Or.inr ⟨rfl,Or.inl (by decide)⟩) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (weights.1 7) (20/19) (150/148)
      (Or.inl rfl) (Or.inr ⟨rfl,Or.inr (no19_for_149 hP h5 E hmod hrP)⟩) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (8/7) (weights.1 19) (168/166)
      (Or.inr ⟨rfl,by decide⟩) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (weights.1 7) (weights.1 19) ((1+1/191)*(1528/1526))
      (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · right; intro p hp hd
      have hb : 1527 ≤ p := by
        obtain ⟨k,hk⟩ := hd
        by_contra! hsmall
        have hkbound : k ≤ 7 := by omega
        have hform : p = 191*k-1 := by omega
        have hpp := (hP p hp).1
        rw [hform] at hpp
        interval_cases k <;> norm_num at hpp
      have hB := B_anti (a:=1527) (b:=p) (by decide) hb
      have hmt : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 1528/1526 := by norm_num at hB ⊢; exact hB
      exact mul_le_mul_of_nonneg_left hmt (by norm_num : (0:ℚ) ≤ 1+1/191)
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (weights.1 7) (20/19) (228/226)
      (Or.inl rfl) (Or.inr ⟨rfl,Or.inl (by decide)⟩) (by norm_num) (by norm_num) (by norm_num)
    · left; norm_num
    · norm_num [weights.2]
  · exfalso
    apply constrained_cut weights hP h5 E ha hmod hrP hr3 (by decide) (weights.1 7) (weights.1 19) ((1+1/239)*(956/954))
      (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · right; intro p hp hd
      have hb : 955 ≤ p := by
        obtain ⟨k,hk⟩ := hd
        by_contra! hsmall
        have hkbound : k ≤ 3 := by omega
        have hform : p = 239*k-1 := by omega
        have hpp := (hP p hp).1
        rw [hform] at hpp
        interval_cases k <;> norm_num at hpp
      have hB := B_anti (a:=955) (b:=p) (by decide) hb
      have hmt : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 956/954 := by norm_num at hB ⊢; exact hB
      exact mul_le_mul_of_nonneg_left hmt (by norm_num : (0:ℚ) ≤ 1+1/239)
    · norm_num [weights.2]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in

theorem supplier_profile_of_unitaryPerfect {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hmod : padicValNat 2 n % 4 = 2) (hq : q.Prime) (hqd : q ∣ n)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q+1) :
    q ∈ ({11,23,29,47,59}:Finset ℕ) := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ)) := by
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨⟨hq2,Nat.mem_primeFactors.mpr ⟨hq,hqd,h.2.ne'⟩⟩,hq5⟩
  exact five_supplier_profile hP h5 E ha hmod hqP hq3

end FiveFourSupplierSharpened

namespace SmallFiveSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul mod_four_of_dvd_one_add_pow_even)

lemma source_seed_of_class {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hs : 3 ∣ q+1) (hd : q ∣ n)
    (hm : padicValNat 2 n % 4 = 2) (qclass : q%4=3 ∨ q=29) :
    ∀ p, p.Prime → p ∣ 2^(padicValNat 2 n)+1 → p%3 = 2 → p = 5 := by
  let a := padicValNat 2 n
  change a % 4 = 2 at hm
  change ∀ p, p.Prime → p ∣ 2^a+1 → p%3=2 → p=5
  obtain ⟨hP,_,E⟩ := setup h single
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5}:Finset ℕ))
  have qP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2,
    Nat.mem_primeFactors.mpr ⟨hq,hd,h.2.ne'⟩⟩,by simpa using hq5⟩
  obtain ⟨_,seed,unique,_⟩ := facts hP (hK5 _) E
  have absent : ¬ q ∣ 2^a+1 := by
    intro hdiv
    have hq4 := mod_four_of_dvd_one_add_pow_even hq hq2
      (show Even a from ⟨a/2,by omega⟩) (show q ∣ 1+2^a by rwa [add_comm])
    have hq29 : q=29 := by omega
    rw [hq29] at hdiv
    have h28 : 2^28 ≡ 1 [MOD 29] := by decide
    have hp : 2^a ≡ 2^(a%28) [MOD 29] := by
      conv_lhs => rw [← Nat.mod_add_div a 28, pow_add, pow_mul]
      simpa using (h28.pow (a/28)).mul_left (2^(a%28))
    have h0 : (2^(a%28)+1)%29=0 := calc
      _ = (2^a+1)%29 := (hp.add_right 1).symm
      _ = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have ht : ∀ i : Fin 28, (2^i.val+1)%29=0 → i.val=14 := by decide
    have hi : a%28=14 := ht ⟨a%28,Nat.mod_lt _ (by decide)⟩ h0
    have h7 : 7 ∣ a := by omega
    have hindex : 1+2^(2*7) ∣ 2^a+1 := by
      rw [Nat.add_comm (2^a)]
      exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four h7 (by decide) hm)
    have P113 := seed 113 (by decide) (by decide) (by decide)
      ((by decide : 113 ∣ 1+2^(2*7)).trans hindex)
    have hq113 := unique 3 Nat.prime_three (by decide) (by decide) q qP 113 P113 hs (by decide)
    omega
  intro p hp hpdiv hp3
  by_contra hp5
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  have pP := seed p hp hp2 (fun he => hp5 (Finset.mem_singleton.mp he)) hpdiv
  have heq := unique 3 Nat.prime_three (by decide) (by decide) p pP q qP (by omega) hs
  exact absent (heq ▸ hpdiv)

lemma odd_index_mod_eight {a : ℕ} (hm : a%4=2)
    (seed : ∀ p, p.Prime → p ∣ 2^a+1 → p%3=2 → p=5) {d : ℕ}
    (hda : d ∣ a) (ho : d%2=1) : d%8=1 ∨ d%8=3 := by
  by_contra hgood
  have h8 : d%8=5 ∨ d%8=7 := by omega
  have hdiv : 2^(2*d)+1 ∣ 2^a+1 := by
    rw [Nat.add_comm (2^_), Nat.add_comm (2^a)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hda ho hm)
  have two3 (i : ℕ) : 2^i%3 = if i%2=0 then 1 else 2 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; split_ifs at ih ⊢ <;> omega
  have two5 (i : ℕ) : 2^i%5 = match i%4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with hi|hi|hi|hi <;>
        simp [hi,Nat.add_mod]
  set k := d/2
  have hdk : d=2*k+1 := by omega
  set L := 2^(2*k+1)+1-2^(k+1)
  set M := 2^(2*k+1)+1+2^(k+1)
  have hle : 2^(k+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLM : L*M=2^(2*d)+1 := by
    dsimp [L,M]
    rw [hdk]
    zify [show 2^(k+1) ≤ 2^(2*k+1)+1 by omega]
    have hsquare : ((2:ℤ)^(k+1))^2=2*(2:ℤ)^(2*k+1) := by
      rw [←pow_mul,←pow_succ']; congr 1; omega
    have hdouble : (2:ℤ)^(2*(2*k+1))=((2:ℤ)^(2*k+1))^2 := by rw [mul_comm,pow_mul]
    linarith [hsquare,hdouble]
  have hm3d : 2^(2*k+1)%3=2 := by rw [two3]; simp
  have hbad (x : ℕ) (hx : x ∣ 2^(2*d)+1) (hx3 : x%3=2) (hx5 : ¬5 ∣ x) : False := by
    obtain ⟨p,hp,hpx,hp3⟩ := exists_prime_mod3 x hx3
    exact hx5 (seed p hp (hpx.trans (hx.trans hdiv)) hp3 ▸ hpx)
  rcases h8 with h8 | h8
  · have h3k : 2^(k+1)%3=2 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=2 := by rw [two5, show (2*k+1)%4=1 by omega]; rfl
    have h5k : 2^(k+1)%5=3 := by rw [two5, show (k+1)%4=3 by omega]; rfl
    apply hbad M (hLM ▸ dvd_mul_left M L) <;> omega
  · have h3k : 2^(k+1)%3=1 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=3 := by rw [two5, show (2*k+1)%4=3 by omega]; rfl
    have h5k : 2^(k+1)%5=1 := by rw [two5, show (k+1)%4=0 by omega]; rfl
    apply hbad L (hLM ▸ dvd_mul_right L M) <;> omega


lemma exponent_residues_of_source {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hs : 3 ∣ q+1) (hd : q ∣ n)
    (hm : padicValNat 2 n % 4 = 2) (qclass : q%4=3 ∨ q=29) :
    ((padicValNat 2 n)%16=2 ∨ (padicValNat 2 n)%16=6) ∧
      ∀ d, d ∣ padicValNat 2 n → d%2=1 → d%8=1 ∨ d%8=3 := by
  have seed := source_seed_of_class h single hq hq2 hq5 hs hd hm qclass
  have H (d : ℕ) (hd : d ∣ padicValNat 2 n) (ho : d%2=1) := odd_index_mod_eight hm seed hd ho
  refine ⟨?_, H⟩
  let a := padicValNat 2 n
  change a%4=2 at hm
  change a%16=2 ∨ a%16=6
  have half := H (a/2) (show a/2 ∣ a from ⟨2,by omega⟩) (by omega)
  omega

end SmallFiveSources

namespace SmallFiveSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

lemma forced_by_index {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hs : 3 ∣ q+1) (hd : q ∣ n)
    (h4 : padicValNat 2 n % 4 = 2) :
    (5 ∣ padicValNat 2 n → q = 41) ∧ (9 ∣ padicValNat 2 n → q = 11) := by
  obtain ⟨hP,_,E⟩ := setup h single
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5}:Finset ℕ))
  have qP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2,
    Nat.mem_primeFactors.mpr ⟨hq,hd,h.2.ne'⟩⟩,by simpa using hq5⟩
  obtain ⟨src,seed,unique,_⟩ := facts hP (hK5 _) E
  have index (d : ℕ) (hda : d ∣ padicValNat 2 n) (ho : d%2=1) :
      1+2^(2*d) ∣ 2^(padicValNat 2 n)+1 := by
    rw [Nat.add_comm (2^_)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hda ho h4)
  constructor
  · intro h5
    have h41 := seed 41 (by decide) (by decide) (by decide)
      ((by decide : 41 ∣ 1+2^(2*5)).trans (index 5 h5 (by decide)))
    exact unique 3 Nat.prime_three (by decide) (by decide) q qP 41 h41 hs (by decide)
  · intro h9
    have h109 := seed 109 (by decide) (by decide) (by decide)
      ((by decide : 109 ∣ 1+2^(2*9)).trans (index 9 h9 (by decide)))
    have h11 := src 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
    exact unique 3 Nat.prime_three (by decide) (by decide) q qP 11 h11 hs (by decide)

end SmallFiveSources

namespace FixedExponentIndices
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54 kill_v5 mod_of_dvd_two_mod_four)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : padicValNat 2 n % 4 = 2)
    (seed5 : ∀ p : ℕ, p.Prime → p ∣ 2^(padicValNat 2 n)+1 → p%3=2 → p=5)
    (oddIndex : ∀ d : ℕ, d ∣ padicValNat 2 n → d%2=1 → d%8=1 ∨ d%8=3) :
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p ≤ 79 → p=2 ∨ p=3) ∧
    ¬ 27 ∣ padicValNat 2 n := by
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  obtain ⟨hP,h5,E⟩ := setup h single
  rw [he] at E
  obtain ⟨child, seed, _, disjoint, _, _, core, _⟩ := facts hP hK54 E
  have index (d : ℕ) (hd : d∣a) (ho : d%2=1) : 1+2^(2*d) ∣ 2^a+1 := by
    rw [Nat.add_comm (2^_)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd ho hm)
  have blocked (d C : ℕ) (hd : d∣a) (ho : d%2=1) (hc : C ∣ 1+2^(2*d))
      (hthree : C%3=2) (hfive : ¬ 5 ∣ C) : False := by
    obtain ⟨p,hp,hpc,h3⟩ := exists_prime_mod3 C hthree
    exact hfive (seed5 p hp (hpc.trans (hc.trans (index d hd ho))) h3 ▸ hpc)
  have noEleven : ¬ 11 ∣ a := by
    intro hd
    have hseed := index 11 hd (by decide)
    have h397 : 397 ∈ P := seed 397 (by decide) (by decide) (by decide)
      ((by decide : 397 ∣ 1+2^(2*11)).trans hseed)
    have h2113 : 2113 ∈ P := seed 2113 (by norm_num) (by decide) (by decide)
      ((by decide : 2113 ∣ 1+2^(2*11)).trans hseed)
    have h199 := child 199 (by decide) (by decide) (by decide) 397 h397 (by decide)
    have h151 := child 151 (by decide) (by decide) (by decide) 2113 h2113 (by decide)
    have h19 := child 19 (by decide) (by decide) (by decide) 151 h151 (by decide)
    have h313 := core 313 (by decide) (by decide) (by decide) (by decide)
    have h157 := child 157 (by decide) (by decide) (by decide) 313 h313 (by decide)
    have h79 := child 79 (by decide) (by decide) (by decide) 157 h157 (by decide)
    apply kill_v5 hP h5 E hseed (F:={19,79,199})
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h19 ⟨h79,h199⟩
    · decide
  have noNineteen : ¬ 19 ∣ a := by
    intro hd
    have hseed := index 19 hd (by decide)
    have h229 := (by decide : 229 ∣ 1+2^(2*19)).trans hseed
    have h457 := seed 457 (by decide) (by decide) (by decide)
      ((by decide : 457 ∣ 1+2^(2*19)).trans hseed)
    exact disjoint 229 (by decide) (by decide) (by decide) h229 457 h457 (by decide)
  constructor
  · intro p hp hd hle
    by_contra! hb
    have ho : p%2=1 := hp.eq_two_or_odd.resolve_left hb.1
    have h8 := oddIndex p hd ho
    have table : ∀ j : Fin 80, j.val.Prime → j.val ≠ 3 →
        (j.val%8=1 ∨ j.val%8=3) →
        j.val ∈ ({11,17,19,41,43,59,67,73} : Finset ℕ) := by decide
    have ht := table ⟨p, by omega⟩ hp hb.2 h8
    change p ∈ ({11,17,19,41,43,59,67,73}:Finset ℕ) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact noEleven hd
    · exact blocked 17 137 hd (by decide) (by decide) (by decide) (by decide)
    · exact noNineteen hd
    · exact blocked 41 10169 hd (by decide) (by decide) (by decide) (by decide)
    · exact blocked 43 173 hd (by decide) (by decide) (by decide) (by decide)
    · exact blocked 59 1181 hd (by decide) (by decide) (by decide) (by decide)
    · exact blocked 67 269 hd (by decide) (by decide) (by decide) (by decide)
    · exact blocked 73 293 hd (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hseed := index 27 hd (by decide)
    have h279073 := seed 279073 (by norm_num) (by decide) (by decide)
      ((by decide : 279073 ∣ 1+2^(2*27)).trans hseed)
    have h139537 := child 139537 (by norm_num) (by decide) (by decide) 279073 h279073 (by decide)
    have h9967 := child 9967 (by norm_num) (by decide) (by decide) 139537 h139537 (by decide)
    have h89 := child 89 (by decide) (by decide) (by decide) 9967 h9967 (by decide)
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.kill_sq hP E hseed
      (F:={89}) (Finset.singleton_subset_iff.mpr h89) (c:=3) (by decide) (by decide) (by decide)
      (by decide)

end FixedExponentIndices

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 27 ∣ a → 11 ∣ n → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 9 ∣ a → 23 ∣ n → a ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 9 ∣ a → 47 ∣ n → a ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 9 ∣ a → (29 ∣ n ∨ 59 ∣ n) → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A11,b11⟩ ⟨A23,b23⟩ ⟨A47,b47⟩ ⟨A5,b5⟩ q hq hq2 hq5 hq3
  refine ⟨max (max A11 A23) (max A47 A5), ?_⟩
  intro n h single he haEven ha128 hex hd
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  have hb (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hp3 : 3 ∣ p+1) := FiveFourSupplier.supplier_of_unitaryPerfect_le h single he ha20 hp hpn hp2 hp5 hp3
  have hm := FiveFixed.two_mod_four h single he (by omega) haEven hex hb
  have small := FiveFourSupplierSharpened.supplier_profile_of_unitaryPerfect
    h single he ha20 hm hq hd hq2 hq5 hq3
  simp only [Finset.mem_insert, Finset.mem_singleton] at small
  have hclass : q%4=3 ∨ q=29 := by rcases small with rfl|rfl|rfl|rfl|rfl <;> decide
  have hseed := SmallFiveSources.source_seed_of_class h single hq hq2 hq5 hq3 hd hm hclass
  have hodd (d : ℕ) (hda : d ∣ padicValNat 2 n) (ho : d%2=1) :=
    SmallFiveSources.odd_index_mod_eight hm hseed hda ho
  obtain ⟨hprime,h27⟩ := FixedExponentIndices.sieve h single he hm hseed hodd
  have h9 := (SmallFiveSources.forced_by_index h single hq hq2 hq5 hq3 hd hm).2
  rcases small with rfl|rfl|rfl|rfl|rfl
  · exact (b11 n h single he ha128 hm hodd hprime h27 hd).trans
      ((le_max_left A11 A23).trans (le_max_left _ _))
  · exact (b23 n h single he ha128 hm hodd hprime (fun e => by have := h9 e; omega) hd).trans
      ((le_max_right A11 A23).trans (le_max_left _ _))
  · exact (b5 n h single he ha128 hm hodd hprime (fun e => by have := h9 e; omega) (Or.inl hd)).trans
      ((le_max_right A47 A5).trans (le_max_right _ _))
  · exact (b47 n h single he ha128 hm hodd hprime (fun e => by have := h9 e; omega) hd).trans
      ((le_max_left A47 A5).trans (le_max_right _ _))
  · exact (b5 n h single he ha128 hm hodd hprime (fun e => by have := h9 e; omega) (Or.inr hd)).trans
      ((le_max_right A47 A5).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3
