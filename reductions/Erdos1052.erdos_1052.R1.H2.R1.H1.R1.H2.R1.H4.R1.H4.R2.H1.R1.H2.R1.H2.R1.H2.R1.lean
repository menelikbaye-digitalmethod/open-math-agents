import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1

/-!
Eliminates 11 of the 13 surviving repeated odd primes z in the H2 branch
(where 127 | n and the unique ordinary supplier q of 127 divides 1 + z ^ e):
z in {11, 13, 19, 23, 41, 71, 79, 83, 97, 139, 157} are ruled out
unconditionally via master_gen with dead-end 127 supplier q, exact z-leaf
peeling, and universal least-parent child filters.

For the only two surviving primes, forces deep prime chains:
- H1 (z = 53): forces 211, 421, 3391, excludes (6781 and 8191), and forces
  either (6781, not 8191, 13567) or (8191, not 6781, 16381 or 13567).
- H2 (z = 17): forces 271 and partitions into three disjoint branches:
  (541, 577, not 1087, not 2311), (541, not 577), and (not 541, 577).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @NlkIas9

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti one_add_le_B mersenne_bound two_pow_of_no_odd_prime
   two_pow_mul_pow_of_odd_primes_eq prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
  (one_le_prod_rat prod_subset_one_le prod_range_two_pow one_le_div_sub_one
   B_eq_half_ratio zleaf_box_bound zleaf_fixed_j_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1
  (kk_le lower_kill setup5 far_step kill_7_13_31)

-- Section 1. Generic helpers and shared core abundancy runners.

private lemma eq_of_mul_eq {p a b rhs : ℕ} (hp : p = rhs) (h : a * b = rhs) : a * b = p :=
  h.trans hp.symm

private lemma comp_not_prime {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp ⟨b, h.symm⟩ with rfl | heq
  · exact Nat.lt_irrefl 1 ha
  · have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (Nat.zero_lt_of_lt ha)
    omega

private lemma ne_three_of_odd_prime_dvd_succ {p c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) : p ≠ 3 := by
  rintro rfl
  have h4 : c ∣ 2 ^ 2 := hd
  exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h4))

private lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h1 : ¬ 3 ∣ p) (h2 : ¬ 3 ∣ p + 1) :
    p % 3 = 1 := by
  omega

private lemma tail_ratio_nonneg {k j z : ℕ} (hz : 7 ≤ z) (hj : 1 ≤ j) :
    (0 : ℚ) ≤ ((2 : ℚ) ^ k * (z : ℚ) ^ j) / ((2 : ℚ) ^ k * (z : ℚ) ^ j - 2) := by
  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
  have h2 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
    have : 7 ≤ z ^ j := le_trans hz (Nat.le_self_pow (by omega) z)
    exact_mod_cast this
  exact div_nonneg (by nlinarith) (by nlinarith)

private lemma ne_of_not_dvd127 {q p : ℕ} (hq127 : 127 ∣ q + 1) (hp : (p + 1) % 127 ≠ 0) :
    p ≠ q := by
  rintro rfl; exact hp (Nat.mod_eq_zero_of_dvd hq127)

private lemma one_add_inv_anti {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    1 + 1 / (b : ℚ) ≤ 1 + 1 / (a : ℚ) := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith [one_div_le_one_div_of_le haq habq]

private lemma ge_24_of_six_u {a u : ℕ} (hu : 1 < u) (hau : a = 6 * u)
    (hup : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) :
    24 ≤ a := by
  have hmf := Nat.minFac_prime (by omega : u ≠ 1)
  have hmd := Nat.minFac_dvd u
  have hge := (hup u.minFac hmf hmd).1
  have hle := Nat.le_of_dvd (by omega : 0 < u) hmd
  omega

private lemma ge_8_of_rep {n z : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hz2 : z ^ 2 ∣ n)
    (he : n.factorization z % 8 = 0) : 8 ≤ n.factorization z := by
  have h2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn).mp hz2
  omega

private def lookupQ : List (ℕ × ℚ) → ℕ → ℚ
  | [], p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  | (k, v) :: rest, p => if p == k then v else lookupQ rest p

private lemma lookupQ_mem_or_default : ∀ (tbl : List (ℕ × ℚ)) (c : ℕ),
    lookupQ tbl c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
    ∃ v, (c, v) ∈ tbl ∧ lookupQ tbl c = v
  | [], _, h => (h rfl).elim
  | (k, v) :: rest, c, h => by
    simp only [lookupQ] at h ⊢
    by_cases hck : (c == k) = true
    · rw [if_pos hck] at h ⊢
      have heq : c = k := beq_iff_eq.mp hck
      exact ⟨v, by simp [heq], rfl⟩
    · rw [if_neg hck] at h ⊢
      obtain ⟨w, hm, hw⟩ := lookupQ_mem_or_default rest c h
      exact ⟨w, List.mem_cons_of_mem _ hm, hw⟩

private lemma lookupQ_bounds : ∀ (tbl : List (ℕ × ℚ)) {P : Finset ℕ},
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (∀ kv ∈ tbl, kv.1 ∈ P →
      1 + 1 / (kv.1 : ℚ) ≤ kv.2 ∧ kv.2 ≤ ((kv.1 : ℚ) + 1) / ((kv.1 : ℚ) - 1)) →
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ lookupQ tbl p ∧ lookupQ tbl p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)
  | [], _, hP, _, p, hp => ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  | (k, v) :: rest, P, hP, htbl, p, hp => by
    simp only [lookupQ]
    by_cases hpk : (p == k) = true
    · rw [if_pos hpk]
      have heq : p = k := beq_iff_eq.mp hpk
      subst heq
      exact htbl (p, v) (List.mem_cons_self ..) hp
    · rw [if_neg hpk]
      exact lookupQ_bounds rest hP (fun kv hkv => htbl kv (List.mem_cons_of_mem _ hkv)) p hp

private def betaWithQ (q : ℕ) (tbl : List (ℕ × ℚ)) (p : ℕ) : ℚ :=
  if p = q then 1 + 1 / (q : ℚ) else lookupQ tbl p

private def stdTbl (extra : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  (3, (8 / 5 : ℚ)) :: (5, (6 / 5 : ℚ)) :: (7, (16 / 13 : ℚ)) ::
  (13, (14 / 13 : ℚ)) :: (31, (1 : ℚ)) :: (127, (40192 / 39877 : ℚ)) :: extra

private lemma betaWithQ_bounds {q : ℕ} (tbl : List (ℕ × ℚ)) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (htbl : ∀ kv ∈ tbl, kv.1 ∈ P →
      1 + 1 / (kv.1 : ℚ) ≤ kv.2 ∧ kv.2 ≤ ((kv.1 : ℚ) + 1) / ((kv.1 : ℚ) - 1)) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ betaWithQ q tbl p ∧
      betaWithQ q tbl p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  intro p hp
  unfold betaWithQ
  by_cases hpq : p = q
  · rw [if_pos hpq]; subst hpq; exact ⟨le_rfl, one_add_le_B (hP p hp).1.two_le⟩
  · rw [if_neg hpq]; exact lookupQ_bounds tbl hP htbl p hp

private lemma lower_cutoff {m e z M : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P)
    (hnum : (2 : ℚ) ≤ (1 + 1 / (M : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)))
    {r : ℕ} (hr : r ∈ P) (hrS : r ∉ S) : M < r := by
  by_contra hle
  have hrM : r ≤ M := by omega
  have hpos : (0 : ℚ) < r := by exact_mod_cast (hP r hr).1.pos
  have hle' : (r : ℚ) ≤ M := by exact_mod_cast hrM
  have hinv : 1 + 1 / (M : ℚ) ≤ 1 + 1 / (r : ℚ) := by
    linarith [one_div_le_one_div_of_le hpos hle']
  have hS0 : (0 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by
      have : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := div_nonneg zero_le_one this
      linarith
  refine lower_kill hP hz E (S := insert r S) (Finset.insert_subset hr hS) ?_
  rw [Finset.prod_insert hrS]
  exact hnum.trans (mul_le_mul_of_nonneg_right hinv hS0)

private lemma child_m_decomp {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hp3 : p % 3 = 1) (hc3 : c % 3 = 1) (hd : c ∣ p + 1) :
    ∃ m : ℕ, p + 1 = 2 * c * m ∧ 1 ≤ m ∧ m % 3 = 1 := by
  have heven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 c :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h =>
      hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc).mp h).symm
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd heven hd
  refine ⟨m, hm, ?_, ?_⟩
  · by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  · have hmod : (2 * c * m) % 3 = 2 := by rw [← hm]; omega
    have hcm : (2 * c * m) % 3 = ((2 * c % 3) * (m % 3)) % 3 := Nat.mul_mod (2 * c) m 3
    have h2c : (2 * c) % 3 = 2 := by omega
    rw [hcm, h2c] at hmod
    omega

private lemma child_m_pow_form {p c z m N : ℕ} (hcN : N < c)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hpm : p + 1 = 2 * c * m)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') :
    ∃ a b : ℕ, m = 2 ^ a * z ^ b := by
  refine two_pow_mul_pow_of_odd_primes_eq (by omega) fun r hr hr2 hrm => ?_
  by_contra hrz
  have hrd : r ∣ p + 1 := hrm.trans ⟨2 * c, by rw [hpm]; ring⟩
  have hcr := hmin r hr hr2 (by simp [hrz]) hrd
  have hrmle := Nat.le_of_dvd (by omega) hrm
  omega

private lemma pow_cases_16 {m z a b : ℕ} (hz11 : 11 ≤ z) (hm : m = 2 ^ a * z ^ b)
    (hm16 : m ≤ 16) (hm3 : m % 3 = 1) :
    m = 1 ∨ m = 4 ∨ m = 16 ∨ (m = z ∧ z ≤ 16 ∧ z % 3 = 1) := by
  have hb : b < 2 := by
    by_contra h
    have h1 : 11 ^ 2 ≤ z ^ b :=
      (Nat.pow_le_pow_left hz11 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h3 : z ^ b ≤ 2 ^ a * z ^ b := Nat.le_mul_of_pos_left _ h2
    omega
  interval_cases b
  · rw [pow_zero, mul_one] at hm
    have ha : a < 5 := by
      by_contra h
      have : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases a <;> omega
  · rw [pow_one] at hm
    have ha : a = 0 := by
      by_contra h
      have : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ a))
      nlinarith
    subst ha; rw [pow_zero, one_mul] at hm
    right; right; right; exact ⟨hm, hm ▸ hm16, hm ▸ hm3⟩

private lemma pow_cases_64 {m z a b : ℕ} (hz11 : 11 ≤ z) (hm : m = 2 ^ a * z ^ b)
    (hm64 : m ≤ 64) (hm3 : m % 3 = 1) :
    m = 1 ∨ m = 4 ∨ m = 16 ∨ m = 64 ∨
      (m = z ∧ z ≤ 64 ∧ z % 3 = 1) ∨
      (m = 2 * z ∧ 2 * z ≤ 64 ∧ (2 * z) % 3 = 1) ∨
      (m = 4 * z ∧ 4 * z ≤ 64 ∧ (4 * z) % 3 = 1) := by
  have hb : b < 2 := by
    by_contra h
    have h1 : 11 ^ 2 ≤ z ^ b :=
      (Nat.pow_le_pow_left hz11 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h3 : z ^ b ≤ 2 ^ a * z ^ b := Nat.le_mul_of_pos_left _ h2
    omega
  interval_cases b
  · rw [pow_zero, mul_one] at hm
    have ha : a < 7 := by
      by_contra h
      have : 2 ^ 7 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases a <;> omega
  · rw [pow_one] at hm
    have ha : a < 3 := by
      by_contra h
      have : 8 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ a))
      nlinarith
    interval_cases a
    · rw [pow_zero, one_mul] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, hm ▸ hm64, hm ▸ hm3⟩))))
    · rw [pow_one] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, hm ▸ hm64, hm ▸ hm3⟩)))))
    · have h4 : 2 ^ 2 = 4 := rfl
      rw [h4] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, hm ▸ hm64, hm ▸ hm3⟩)))))

private lemma step_N16 {c z p : ℕ} {β : ℕ → ℚ} {bc : ℚ}
    (hz11 : 11 ≤ z) (hc : c.Prime) (hc2 : c ≠ 2) (hc17 : 17 ≤ c) (hc3 : c % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hβp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htail : (1 + 1 / (c : ℚ)) * ((((38 * c - 1 : ℕ) : ℚ) + 1) / (((38 * c - 1 : ℕ) : ℚ) - 1)) ≤ bc)
    (hsmall : ∀ m, (m = 1 ∨ m = 4 ∨ m = 16 ∨ (m = z ∧ z ≤ 16 ∧ z % 3 = 1)) →
      p = 2 * c * m - 1 → (1 + 1 / (c : ℚ)) * β p ≤ bc) :
    (1 + 1 / (c : ℚ)) * β p ≤ bc := by
  obtain ⟨m, hpm, hm1, hm3⟩ := child_m_decomp hp hp2 hc hc2 hp3 hc3 hd
  by_cases hm16 : m ≤ 16
  · obtain ⟨a, b, hab⟩ := child_m_pow_form (by omega) hm1 hm16 hpm hmin
    exact hsmall m (pow_cases_16 hz11 hab hm16 hm3) (by omega)
  · have hm19 : 19 ≤ m := by omega
    have hple1 : 38 * c ≤ p + 1 := by rw [hpm]; nlinarith
    have hple : 38 * c - 1 ≤ p := by omega
    exact far_step (by omega) hple hβp htail

private lemma step_N64 {c z p : ℕ} {β : ℕ → ℚ} {bc : ℚ}
    (hz11 : 11 ≤ z) (hc : c.Prime) (hc2 : c ≠ 2) (hc65 : 65 ≤ c) (hc3 : c % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hβp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htail : (1 + 1 / (c : ℚ)) * ((((134 * c - 1 : ℕ) : ℚ) + 1) / (((134 * c - 1 : ℕ) : ℚ) - 1)) ≤ bc)
    (hsmall : ∀ m, (m = 1 ∨ m = 4 ∨ m = 16 ∨ m = 64 ∨
        (m = z ∧ z ≤ 64 ∧ z % 3 = 1) ∨
        (m = 2 * z ∧ 2 * z ≤ 64 ∧ (2 * z) % 3 = 1) ∨
        (m = 4 * z ∧ 4 * z ≤ 64 ∧ (4 * z) % 3 = 1)) →
      p = 2 * c * m - 1 → (1 + 1 / (c : ℚ)) * β p ≤ bc) :
    (1 + 1 / (c : ℚ)) * β p ≤ bc := by
  obtain ⟨m, hpm, hm1, hm3⟩ := child_m_decomp hp hp2 hc hc2 hp3 hc3 hd
  by_cases hm64 : m ≤ 64
  · obtain ⟨a, b, hab⟩ := child_m_pow_form (by omega) hm1 hm64 hpm hmin
    exact hsmall m (pow_cases_64 hz11 hab hm64 hm3) (by omega)
  · have hm67 : 67 ≤ m := by omega
    have hple1 : 134 * c ≤ p + 1 := by rw [hpm]; nlinarith
    have hple : 134 * c - 1 ≤ p := by omega
    exact far_step (by omega) hple hβp htail

private lemma mersenne_lt_131071 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlt : q < 131071) : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hklt : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hqe : q = 2 ^ k - 1 := by omega
  subst hqe
  interval_cases k
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (comp_not_prime (a := 3) (b := 5) (by decide) (by decide) rfl hq).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact (comp_not_prime (a := 7) (b := 9) (by decide) (by decide) rfl hq).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact (comp_not_prime (a := 3) (b := 85) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 7) (b := 73) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 3) (b := 341) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 23) (b := 89) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 3) (b := 1365) (by decide) (by decide) rfl hq).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact (comp_not_prime (a := 3) (b := 5461) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 7) (b := 4681) (by decide) (by decide) rfl hq).elim
  · exact (comp_not_prime (a := 3) (b := 21845) (by decide) (by decide) rfl hq).elim

private lemma mersenne_peel8191 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact mersenne_lt_131071 (hLp q hqL) hk hlt
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    set S := L.filter (fun q => ¬ q < 131071)
    let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - 17
    have hkey : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ 17 := by
      intro q hq
      obtain ⟨hqL, hge⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have hk17 : 17 ≤ k := by
        by_contra hlt
        have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hv2 : padicValNat 2 (q + 1) = k := by rw [hk, padicValNat.prime_pow]
      simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk17, hk]
    let f : ℕ → ℚ := fun a =>
      ((2 : ℚ) ^ a * (65536 : ℚ)) / ((2 : ℚ) ^ a * (65536 : ℚ) - 1)
    have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
      refine Finset.prod_le_prod (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1) fun q hq => ?_
      refine (hLβ q (Finset.mem_filter.mp hq).1).2.trans (le_of_eq ?_)
      have hqeq := hkey q hq
      set X : ℕ := 2 ^ (key q) * 65536
      have hq2X : q + 1 = 2 * X := by
        rw [hqeq]; simp only [X]; ring
      have hX2 : 2 ≤ X := by
        have h1' : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
        simp only [X]; omega
      rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
    have hinj : Set.InjOn key S := by
      intro q1 hq1 q2 hq2 heq
      have h1' := hkey q1 hq1; have h2' := hkey q2 hq2; rw [heq] at h1'; omega
    set K : ℕ := S.sup key + 1
    have himg : S.image key ⊆ Finset.range K := by
      intro a ha; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
    have hf1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
      intro a _; refine one_le_div_sub_one ?_
      have h2a : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
      linarith
    have h1' : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
    have h2' : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
      prod_subset_one_le himg (fun a ha => zero_le_one.trans (hf1 a (himg ha))) hf1
    have h3' := prod_range_two_pow K (65536 : ℚ) (by norm_num)
    have h4' : (65536 : ℚ) / (65536 - 2) = 32768 / 32767 := by norm_num
    rw [h4'] at h3'
    exact hle_f.trans (h1'.le.trans (h2'.trans h3'))
  rw [← hsplit]
  refine mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1) ?_
  have ha : (0 : ℚ) ≤ β 3 := zero_le_one.trans h1.1
  have hb : (0 : ℚ) ≤ β 7 := zero_le_one.trans h1.2.1
  have hc : (0 : ℚ) ≤ β 31 := zero_le_one.trans h1.2.2.1
  have hd : (0 : ℚ) ≤ β 127 := zero_le_one.trans h1.2.2.2.1
  have he : (0 : ℚ) ≤ β 8191 := zero_le_one.trans h1.2.2.2.2
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd) he

private lemma zleaf_hv_pair {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) {S : Finset ℕ}
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat z (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * z ^ padicValNat z (q + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact z.Prime := ⟨hz⟩
  intro q hq
  obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
  have hv2 : padicValNat 2 (q + 1) = k := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
        omega), add_zero]
  have hvz : padicValNat z (q + 1) = j := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
        omega), zero_add, padicValNat.prime_pow]
  exact ⟨hv2 ▸ hk, hvz ▸ hj, by rwa [hv2, hvz]⟩

private lemma zleaf_j_split {z j0 kj : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hj0 : 1 ≤ j0)
    (S Sj : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ1 : ∀ q ∈ Sj, 1 ≤ β q)
    (hv : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ padicValNat z (q + 1) = j0 ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * z ^ j0)
    (hsub : ∀ q ∈ S, padicValNat 2 (q + 1) ≤ kj → q ∈ Sj) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ Sj, β q) * (((2 : ℚ) ^ kj * (z : ℚ) ^ j0) / ((2 : ℚ) ^ kj * (z : ℚ) ^ j0 - 2)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 2 (q + 1) ≤ kj)]
  have h1 : ∏ q ∈ S.filter (fun q => padicValNat 2 (q + 1) ≤ kj), β q ≤ ∏ q ∈ Sj, β q :=
    prod_subset_one_le (fun q hq => by
        obtain ⟨hqS, hle⟩ := Finset.mem_filter.mp hq; exact hsub q hqS hle)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1) hβ1
  have h2 : ∏ q ∈ S.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ kj), β q ≤
      ((2 : ℚ) ^ kj * (z : ℚ) ^ j0) / ((2 : ℚ) ^ kj * (z : ℚ) ^ j0 - 2) := by
    have := zleaf_fixed_j_bound (z := z) (k0 := kj + 1) (j := j0) hz hz7 (by omega) hj0
      (S.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ kj)) β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨hqS, hgt⟩ := Finset.mem_filter.mp hq
        exact ⟨padicValNat 2 (q + 1), by omega, (hv q hqS).2.2⟩)
    simpa only [Nat.add_sub_cancel] using this
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q hq))

private lemma zleaf_peel_2 {z k1 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (S S1 : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ1 : ∀ q ∈ S1, 1 ≤ β q)
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hsub1 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k1 → q + 1 = 2 ^ k * z → q ∈ S1) :
    ∏ q ∈ S, β q ≤ ((∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2))) *
      (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)) := by
  have hv := zleaf_hv_pair hz hz7 hform
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1)]
  have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1), β q ≤
      (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) := by
    have := zleaf_j_split hz hz7 (j0 := 1) (kj := k1) (by norm_num)
      (S.filter (fun q => padicValNat z (q + 1) = 1)) S1 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1) hβ1
      (fun q hq => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj1, by rwa [hj1] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj1, pow_one] at hkj
        exact hsub1 q hqS _ hk1 hkle hkj)
    simpa only [pow_one] using this
  have h2 : ∏ q ∈ S.filter (fun q => ¬ padicValNat z (q + 1) = 1), β q ≤
      ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    have := zleaf_box_bound (z := z) (k0 := 1) (j0 := 2) hz hz7 (by norm_num) (by norm_num)
      (S.filter (fun q => ¬ padicValNat z (q + 1) = 1)) β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨hqS, hjne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, hj1, hkj⟩ := hv q hqS
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa only [Nat.sub_self, pow_zero, one_mul] using this
  have h1nn : (0 : ℚ) ≤ (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q hq))
      (by simpa only [pow_one] using tail_ratio_nonneg (k := k1) (j := 1) hz7 (by norm_num))
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1) h1nn

private lemma zleaf_peel_3 {z k1 k2 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (S S1 S2 : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ1 : ∀ q ∈ S1, 1 ≤ β q) (hβ2 : ∀ q ∈ S2, 1 ≤ β q)
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hsub1 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k1 → q + 1 = 2 ^ k * z → q ∈ S1)
    (hsub2 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k2 → q + 1 = 2 ^ k * z ^ 2 → q ∈ S2) :
    ∏ q ∈ S, β q ≤
      (((∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2))) *
       ((∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)))) *
      (((z : ℚ) ^ 3) / ((z : ℚ) ^ 3 - 3)) := by
  have hv := zleaf_hv_pair hz hz7 hform
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1)]
  set T := S.filter (fun q => ¬ padicValNat z (q + 1) = 1)
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => padicValNat z (q + 1) = 2)]
  have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1), β q ≤
      (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) := by
    have := zleaf_j_split hz hz7 (j0 := 1) (kj := k1) (by norm_num)
      (S.filter (fun q => padicValNat z (q + 1) = 1)) S1 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1) hβ1
      (fun q hq => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj1, by rwa [hj1] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj1, pow_one] at hkj
        exact hsub1 q hqS _ hk1 hkle hkj)
    simpa only [pow_one] using this
  have h2 : ∏ q ∈ T.filter (fun q => padicValNat z (q + 1) = 2), β q ≤
      (∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)) := by
    exact zleaf_j_split hz hz7 (j0 := 2) (kj := k2) (by norm_num)
      (T.filter (fun q => padicValNat z (q + 1) = 2)) S2 β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hβ2
      (fun q hq => by
        obtain ⟨hqT, hj2⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp hqT).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj2, by rwa [hj2] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqT, hj2⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp hqT).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj2] at hkj
        exact hsub2 q hqS _ hk1 hkle hkj)
  have h3 : ∏ q ∈ T.filter (fun q => ¬ padicValNat z (q + 1) = 2), β q ≤
      ((z : ℚ) ^ 3) / ((z : ℚ) ^ 3 - 3) := by
    have := zleaf_box_bound (z := z) (k0 := 1) (j0 := 3) hz hz7 (by norm_num) (by norm_num)
      (T.filter (fun q => ¬ padicValNat z (q + 1) = 2)) β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        obtain ⟨hqT, hjne2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqS, hjne1⟩ := Finset.mem_filter.mp hqT
        obtain ⟨hk1, hj1, hkj⟩ := hv q hqS
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa only [Nat.sub_self, pow_zero, one_mul] using this
  have h1nn : (0 : ℚ) ≤ (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q hq))
      (by simpa only [pow_one] using tail_ratio_nonneg (k := k1) (j := 1) hz7 (by norm_num))
  have h2nn : (0 : ℚ) ≤ (∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ2 q hq))
      (tail_ratio_nonneg (k := k2) (j := 2) hz7 (by norm_num))
  have hp2 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => padicValNat z (q + 1) = 2), β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have hp3 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ padicValNat z (q + 1) = 2), β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have h23 := mul_le_mul h2 h3 hp3 h2nn
  have h123 := mul_le_mul h1 h23 (mul_nonneg hp2 hp3) h1nn
  linarith [h123]

private lemma zleaf_peel_4 {z k1 k2 k3 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (S S1 S2 S3 : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ1 : ∀ q ∈ S1, 1 ≤ β q) (hβ2 : ∀ q ∈ S2, 1 ≤ β q) (hβ3 : ∀ q ∈ S3, 1 ≤ β q)
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hsub1 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k1 → q + 1 = 2 ^ k * z → q ∈ S1)
    (hsub2 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k2 → q + 1 = 2 ^ k * z ^ 2 → q ∈ S2)
    (hsub3 : ∀ q ∈ S, ∀ k, 1 ≤ k → k ≤ k3 → q + 1 = 2 ^ k * z ^ 3 → q ∈ S3) :
    ∏ q ∈ S, β q ≤
      ((((∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2))) *
        ((∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)))) *
       ((∏ q ∈ S3, β q) * (((2 : ℚ) ^ k3 * (z : ℚ) ^ 3) / ((2 : ℚ) ^ k3 * (z : ℚ) ^ 3 - 2)))) *
      (((z : ℚ) ^ 4) / ((z : ℚ) ^ 4 - 3)) := by
  have hv := zleaf_hv_pair hz hz7 hform
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1)]
  set T1 := S.filter (fun q => ¬ padicValNat z (q + 1) = 1)
  rw [← Finset.prod_filter_mul_prod_filter_not T1 (fun q => padicValNat z (q + 1) = 2)]
  set T2 := T1.filter (fun q => ¬ padicValNat z (q + 1) = 2)
  rw [← Finset.prod_filter_mul_prod_filter_not T2 (fun q => padicValNat z (q + 1) = 3)]
  have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1), β q ≤
      (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) := by
    have := zleaf_j_split hz hz7 (j0 := 1) (kj := k1) (by norm_num)
      (S.filter (fun q => padicValNat z (q + 1) = 1)) S1 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1) hβ1
      (fun q hq => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj1, by rwa [hj1] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqS, hj1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj1, pow_one] at hkj
        exact hsub1 q hqS _ hk1 hkle hkj)
    simpa only [pow_one] using this
  have h2 : ∏ q ∈ T1.filter (fun q => padicValNat z (q + 1) = 2), β q ≤
      (∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)) := by
    exact zleaf_j_split hz hz7 (j0 := 2) (kj := k2) (by norm_num)
      (T1.filter (fun q => padicValNat z (q + 1) = 2)) S2 β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hβ2
      (fun q hq => by
        obtain ⟨hqT, hj2⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp hqT).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj2, by rwa [hj2] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqT, hj2⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp hqT).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj2] at hkj
        exact hsub2 q hqS _ hk1 hkle hkj)
  have h3 : ∏ q ∈ T2.filter (fun q => padicValNat z (q + 1) = 3), β q ≤
      (∏ q ∈ S3, β q) * (((2 : ℚ) ^ k3 * (z : ℚ) ^ 3) / ((2 : ℚ) ^ k3 * (z : ℚ) ^ 3 - 2)) := by
    exact zleaf_j_split hz hz7 (j0 := 3) (kj := k3) (by norm_num)
      (T2.filter (fun q => padicValNat z (q + 1) = 3)) S3 β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) hβ3
      (fun q hq => by
        obtain ⟨hqT2, hj3⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hqT2).1).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        exact ⟨hk1, hj3, by rwa [hj3] at hkj⟩)
      (fun q hq hkle => by
        obtain ⟨hqT2, hj3⟩ := Finset.mem_filter.mp hq
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hqT2).1).1
        obtain ⟨hk1, _, hkj⟩ := hv q hqS
        rw [hj3] at hkj
        exact hsub3 q hqS _ hk1 hkle hkj)
  have h4 : ∏ q ∈ T2.filter (fun q => ¬ padicValNat z (q + 1) = 3), β q ≤
      ((z : ℚ) ^ 4) / ((z : ℚ) ^ 4 - 3) := by
    have := zleaf_box_bound (z := z) (k0 := 1) (j0 := 4) hz hz7 (by norm_num) (by norm_num)
      (T2.filter (fun q => ¬ padicValNat z (q + 1) = 3)) β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (fun q hq => by
        obtain ⟨hqT2, hjne3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqT1, hjne2⟩ := Finset.mem_filter.mp hqT2
        obtain ⟨hqS, hjne1⟩ := Finset.mem_filter.mp hqT1
        obtain ⟨hk1, hj1, hkj⟩ := hv q hqS
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa only [Nat.sub_self, pow_zero, one_mul] using this
  have h1nn : (0 : ℚ) ≤ (∏ q ∈ S1, β q) * (((2 : ℚ) ^ k1 * (z : ℚ)) / ((2 : ℚ) ^ k1 * (z : ℚ) - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q hq))
      (by simpa only [pow_one] using tail_ratio_nonneg (k := k1) (j := 1) hz7 (by norm_num))
  have h2nn : (0 : ℚ) ≤ (∏ q ∈ S2, β q) * (((2 : ℚ) ^ k2 * (z : ℚ) ^ 2) / ((2 : ℚ) ^ k2 * (z : ℚ) ^ 2 - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ2 q hq))
      (tail_ratio_nonneg (k := k2) (j := 2) hz7 (by norm_num))
  have h3nn : (0 : ℚ) ≤ (∏ q ∈ S3, β q) * (((2 : ℚ) ^ k3 * (z : ℚ) ^ 3) / ((2 : ℚ) ^ k3 * (z : ℚ) ^ 3 - 2)) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ3 q hq))
      (tail_ratio_nonneg (k := k3) (j := 3) hz7 (by norm_num))
  have hp2 : (0 : ℚ) ≤ ∏ q ∈ T1.filter (fun q => padicValNat z (q + 1) = 2), β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have hp3 : (0 : ℚ) ≤ ∏ q ∈ T2.filter (fun q => padicValNat z (q + 1) = 3), β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
  have hp4 : (0 : ℚ) ≤ ∏ q ∈ T2.filter (fun q => ¬ padicValNat z (q + 1) = 3), β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
  have h34 := mul_le_mul h3 h4 hp4 h3nn
  have h234 := mul_le_mul h2 h34 (mul_nonneg hp3 hp4) h2nn
  have h1234 := mul_le_mul h1 h234 (mul_nonneg hp2 (mul_nonneg hp3 hp4)) h1nn
  linarith [h1234]

private lemma split_leaves_z {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) {L : Finset ℕ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ)) :
    (∀ q ∈ L.filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k) ∧
    (∀ q ∈ L.filter (fun q => z ∣ q + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) := by
  constructor
  · intro q hq
    obtain ⟨hqL, hnz⟩ := Finset.mem_filter.mp hq
    exact two_pow_of_no_odd_prime fun c hc hc2 hcd =>
      hnz (Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd) ▸ hcd)
  · intro q hq
    obtain ⟨hqL, hdz⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this; rw [pow_zero, one_mul] at hkj
      have hodd : Odd q := (hLp q hqL).1.odd_of_ne_two (hLp q hqL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj0
      have : j = 0 := by omega
      subst this; rw [pow_zero, mul_one] at hkj
      rw [hkj] at hdz
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hdz)
      omega

private lemma close_bound {a e z : ℕ} {Lm Sz : Finset ℕ} {β : ℕ → ℚ} {Rm Rz : ℚ}
    (hz10 : 10 ≤ z) (ha : 24 ≤ a) (he : 8 ≤ e)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
      ((∏ q ∈ Lm, β q) * (∏ q ∈ Sz, β q)))
    (hLm0 : 0 ≤ ∏ q ∈ Lm, β q) (hLm : ∏ q ∈ Lm, β q ≤ Rm)
    (hSz0 : 0 ≤ ∏ q ∈ Sz, β q) (hSz : ∏ q ∈ Sz, β q ≤ Rz)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * ((100000001 : ℚ) / 100000000) * (Rm * Rz) < 2) :
    False := by
  have h2a : (1 : ℚ) / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 24 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ (100000001 : ℚ) / 100000000 := by
    have h1 := kk_le (a := 10) (b := 8) (by norm_num) hz10 he
    refine h1.trans (le_of_eq ?_)
    norm_num
  have hKK0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2a0 : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 24 := by norm_num
  have hprod : (∏ q ∈ Lm, β q) * (∏ q ∈ Sz, β q) ≤ Rm * Rz :=
    mul_le_mul hLm hSz hSz0 (hLm0.trans hLm)
  have hpref : (1 + 1 / (2 : ℚ) ^ a) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * ((100000001 : ℚ) / 100000000) :=
    mul_le_mul (by linarith) hKK hKK0 h2a0
  have hpref0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 24) * ((100000001 : ℚ) / 100000000) := by norm_num
  have htot := mul_le_mul hpref hprod (mul_nonneg hLm0 hSz0) hpref0
  linarith

private structure CoreCtx (n z q : ℕ) where
  P : Finset ℕ
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ)
  E : (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z * ∏ p ∈ P, p
  mem : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P
  dvd_n : ∀ {p : ℕ}, p ∈ P → p ∣ n
  h3 : 3 ∈ P
  h5 : 5 ∈ P
  h7 : 7 ∈ P
  h13 : 13 ∈ P
  h127 : 127 ∈ P
  hqP : q ∈ P
  hno5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  honly3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5
  hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  honly7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13
  hno31 : 31 ∉ P
  hnoq : ∀ p ∈ P, ¬ q ∣ p + 1
  honly127 : ∀ p ∈ P, 127 ∣ p + 1 → p = q
  hmod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1
  ha24 : 24 ≤ padicValNat 2 n
  he8 : 8 ≤ n.factorization z

private noncomputable def build_core {n z q u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hz13 : z ≠ 13) (hz127 : z ≠ 127)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 8 = 0) (ha : padicValNat 2 n % 4 = 2)
    (h7 : 7 ∣ n) (h13 : 13 ∣ n) (h127 : 127 ∣ n)
    (hu : 1 < u) (hau : padicValNat 2 n = 6 * u)
    (hup : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3))
    (hn13 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬ 13 ∣ p + 1)
    (hq : q.Prime) (hqz : q ≠ z) (hqn : q ∣ n) (hq127 : 127 ∣ q + 1)
    (hqrep : q ∣ 1 + z ^ n.factorization z) :
    CoreCtx n z q := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  set P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have mem : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P := fun p hp hp2 hpz hdn =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hdn, hn.2.ne'⟩⟩,
      by simpa using hpz⟩
  have dvd_n : ∀ {p : ℕ}, p ∈ P → p ∣ n := fun hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have ne_z : ∀ {p : ℕ}, p ∈ P → p ≠ z := fun hp => by simpa using (Finset.mem_filter.mp hp).2
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow hz (e := n.factorization z)
  obtain ⟨h3, h5, hno5, honly3⟩ := setup5 hP hz (by omega) E ha
  obtain ⟨_, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  have h7P := mem 7 (by norm_num) (by decide) (by omega) h7
  have h13P := mem 13 (by norm_num) (by decide) (Ne.symm hz13) h13
  have h127P := mem 127 (by norm_num) (by decide) (Ne.symm hz127) h127
  have hq2 : q ≠ 2 := by rintro rfl; exact absurd hq127 (by decide)
  have hqP := mem q hq hq2 hqz hqn
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp =>
    hn13 p (hP p hp).1 (hP p hp).2 (ne_z hp) (dvd_n hp)
  have honly7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    F3 7 (by norm_num) (by decide) (by simp; omega) p hp 13 h13P hd (by decide)
  have hno31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7P h13P h31
  have hnoq : ∀ p ∈ P, ¬ q ∣ p + 1 :=
    F8 q hq hq2 (by simp [hqz]) hqrep
  have honly127 : ∀ p ∈ P, 127 ∣ p + 1 → p = q := fun p hp hd =>
    F3 127 (by norm_num) (by decide) (by simp [Ne.symm hz127]) p hp q hqP hd hq127
  have hmod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_eq_one_of_not_dvd
      (fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm)
      (fun hd => hp5 (honly3 p hp hd))
  have hzsq : z ^ 2 ∣ n := ((uniq z).mpr rfl).2.2
  exact ⟨P, hP, hK, E, mem, dvd_n, h3, h5, h7P, h13P, h127P, hqP, hno5, honly3, hno13, honly7,
    hno31, hnoq, honly127, hmod3, ge_24_of_six_u hu hau hup, ge_8_of_rep hn.2.ne' hz hzsq he⟩

-- Shared runner: proves standard {3, 5, 7, 13, 31, 127} hB/h4 + master_gen + Mersenne bound ONCE!
private lemma run_kill_std {n z q : ℕ} (ctx : CoreCtx n z q) (hz : z.Prime) (hz11 : 11 ≤ z)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (extra : List (ℕ × ℚ))
    (hB_extra : ∀ kv ∈ extra, kv.1 ∈ ctx.P →
      1 + 1 / (kv.1 : ℚ) ≤ kv.2 ∧ kv.2 ≤ ((kv.1 : ℚ) + 1) / ((kv.1 : ℚ) - 1))
    (h4_extra : ∀ p ∈ ctx.P, ∀ c ∈ ctx.P, ∀ v, (c, v) ∈ extra → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      (∀ x ∈ ctx.P, betaWithQ q (stdTbl extra) x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
      (1 + 1 / (c : ℚ)) * betaWithQ q (stdTbl extra) p ≤ v)
    {Rm Rz : ℚ}
    (hRm : ∀ Lm : Finset ℕ, Lm ⊆ ctx.P → (∀ x ∈ Lm, ∃ k, x + 1 = 2 ^ k) →
      (∀ x ∈ Lm, 0 < betaWithQ q (stdTbl extra) x ∧
        betaWithQ q (stdTbl extra) x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
      ∏ x ∈ Lm, betaWithQ q (stdTbl extra) x ≤ Rm)
    (hRz : ∀ Sz : Finset ℕ, Sz ⊆ ctx.P → (∀ x ∈ Sz, z ∣ x + 1) →
      (∀ x ∈ Sz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      (∀ x ∈ Sz, 0 ≤ betaWithQ q (stdTbl extra) x ∧
        betaWithQ q (stdTbl extra) x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
      ∏ x ∈ Sz, betaWithQ q (stdTbl extra) x ≤ Rz)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * ((100000001 : ℚ) / 100000000) * (Rm * Rz) < 2) : False := by
  let β := betaWithQ q (stdTbl extra)
  have hB : ∀ p ∈ ctx.P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    betaWithQ_bounds (stdTbl extra) ctx.hP fun kv hkv hkvP => by
      simp only [stdTbl, List.mem_cons] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact (ctx.hno31 hkvP).elim
      · norm_num
      · exact hB_extra kv hrest hkvP
  have h4 : ∀ p ∈ ctx.P, ∀ c ∈ ctx.P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    by_cases hcq : c = q
    · subst hcq; exact (ctx.hnoq p hp hd).elim
    · have hne' : lookupQ (stdTbl extra) c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
        simpa only [β, betaWithQ, if_neg hcq] using hne
      obtain ⟨v, hmem, hval⟩ := lookupQ_mem_or_default (stdTbl extra) c hne'
      have hβc : β c = v := by simp only [β, betaWithQ, if_neg hcq, hval]
      rw [hβc]
      simp only [stdTbl, List.mem_cons] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hrest
      · have hp5 := ctx.honly3 p hp hd; subst hp5
        have hβ5 : β 5 = (6 / 5 : ℚ) := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβ5]; norm_num
      · exact (ctx.hno5 p hp hd).elim
      · have hp13 := ctx.honly7 p hp hd; subst hp13
        have hβ13 : β 13 = (14 / 13 : ℚ) := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβ13]; norm_num
      · exact (ctx.hno13 p hp hd).elim
      · exact (ctx.hno31 hc).elim
      · have hpq := ctx.honly127 p hp hd; subst hpq
        have hβq : β p = 1 + 1 / (p : ℚ) := by unfold β betaWithQ; rw [if_pos rfl]
        rw [hβq]
        exact (mul_le_mul_of_nonneg_left (one_add_inv_anti (by norm_num : 0 < 39877) hq39877) (by norm_num)).trans (by norm_num)
      · exact h4_extra p hp c hc v hrest hd hmin (fun x hx => (hB x hx).2)
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen ctx.hP ctx.hK (pow_pos hz.pos _) ctx.E β hB h4
  obtain ⟨hLm_form, hSz_form⟩ := split_leaves_z hz (by omega) (fun x hx => ctx.hP x (hLP hx)) hleaf
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => ¬ z ∣ x + 1)] at hmain
  simp only [not_not] at hmain
  set Lm := L.filter (fun x => ¬ z ∣ x + 1)
  set Sz := L.filter (fun x => z ∣ x + 1)
  have hβ_pos : ∀ x ∈ L, 0 < β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    ⟨lt_of_lt_of_le (by have : (0 : ℚ) ≤ 1 / (x : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _); linarith)
       (hB x (hLP hx)).1, (hB x (hLP hx)).2⟩
  have hLm_bd := hRm Lm ((Finset.filter_subset _ _).trans hLP) hLm_form
    (fun x hx => hβ_pos x (Finset.mem_filter.mp hx).1)
  have hSz_bd := hRz Sz ((Finset.filter_subset _ _).trans hLP)
    (fun x hx => (Finset.mem_filter.mp hx).2) hSz_form
    (fun x hx => ⟨(hβ_pos x (Finset.mem_filter.mp hx).1).1.le, (hβ_pos x (Finset.mem_filter.mp hx).1).2⟩)
  exact close_bound (by omega) ctx.ha24 ctx.he8 hmain
    (Finset.prod_nonneg fun x hx => (hβ_pos x (Finset.mem_filter.mp hx).1).1.le) hLm_bd
    (Finset.prod_nonneg fun x hx => (hβ_pos x (Finset.mem_filter.mp hx).1).1.le) hSz_bd
    hnum

private lemma mersenne_std {n z q : ℕ} (ctx : CoreCtx n z q) (hq127 : 127 ∣ q + 1)
    (extra : List (ℕ × ℚ)) (Lm : Finset ℕ) (hLmP : Lm ⊆ ctx.P)
    (hLm_form : ∀ x ∈ Lm, ∃ k, x + 1 = 2 ^ k)
    (hLβ : ∀ x ∈ Lm, 0 < betaWithQ q (stdTbl extra) x ∧
      betaWithQ q (stdTbl extra) x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ Lm, betaWithQ q (stdTbl extra) x ≤
      ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047) := by
  let β := betaWithQ q (stdTbl extra)
  have h3 : β 3 = 8 / 5 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h7 : β 7 = 16 / 13 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h31 : β 31 = 1 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h127 : β 127 = 40192 / 39877 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hb := mersenne_bound β Lm (fun x hx => (ctx.hP x (hLmP hx)).1) hLm_form hLβ
    ⟨by rw [h3]; norm_num, by rw [h7]; norm_num, h31 ▸ le_rfl, by rw [h127]; norm_num⟩
  rwa [h3, h7, h31, h127] at hb

private lemma mersenne_std_8191 {n z q : ℕ} (ctx : CoreCtx n z q) (hq127 : 127 ∣ q + 1)
    (extra : List (ℕ × ℚ)) {v8191 : ℚ}
    (h8191 : betaWithQ q (stdTbl extra) 8191 = v8191) (hv8191 : 1 ≤ v8191)
    (Lm : Finset ℕ) (hLmP : Lm ⊆ ctx.P)
    (hLm_form : ∀ x ∈ Lm, ∃ k, x + 1 = 2 ^ k)
    (hLβ : ∀ x ∈ Lm, 0 < betaWithQ q (stdTbl extra) x ∧
      betaWithQ q (stdTbl extra) x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ Lm, betaWithQ q (stdTbl extra) x ≤
      ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * v8191) * (32768 / 32767) := by
  let β := betaWithQ q (stdTbl extra)
  have h8191' : β 8191 = v8191 := h8191
  have h3 : β 3 = 8 / 5 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h7 : β 7 = 16 / 13 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h31 : β 31 = 1 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have h127 : β 127 = 40192 / 39877 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hb := mersenne_peel8191 β Lm (fun x hx => (ctx.hP x (hLmP hx)).1) hLm_form
    (fun x hx => ⟨(hLβ x hx).1.le, (hLβ x hx).2⟩)
    ⟨by rw [h3]; norm_num, by rw [h7]; norm_num, h31 ▸ le_rfl, by rw [h127]; norm_num, h8191' ▸ hv8191⟩
  rwa [h3, h7, h31, h127, h8191'] at hb

-- Section 2. Unconditional elimination of z = 13 (where 13 is repeated, so 13 not in P).

private lemma z13_j1_sub {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 13) :
    q ∈ ({103, 1663} : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 5) (b := 5) (by decide) (by decide) (by omega) hq).elim
  · omega
  · have : q = 103 := by omega
    simp [this]
  · omega
  · exact (comp_not_prime (a := 5) (b := 83) (by decide) (by decide) (by omega) hq).elim
  · omega
  · have : q = 1663 := by omega
    simp [this]
  · omega
  · exact (comp_not_prime (a := 5) (b := 1331) (by decide) (by decide) (by omega) hq).elim
  · omega

private lemma z13_j2_sub {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 6) (heq : q + 1 = 2 ^ k * 13 ^ 2) :
    q ∈ ({337, 5407} : Finset ℕ) := by
  interval_cases k
  · have : q = 337 := by omega
    simp [this]
  · omega
  · exact (comp_not_prime (a := 7) (b := 193) (by decide) (by decide) (by omega) hq).elim
  · omega
  · have : q = 5407 := by omega
    simp [this]
  · omega

private lemma z13_child7_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hp13 : p ≠ 13)
    (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({13} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 181 ∨ p = 223 ∨ 307 ≤ p := by
  obtain ⟨m, hpm, hm1, hm3⟩ := child_m_decomp hp hp2 (by norm_num) (by decide) hp3 (by decide) hd
  by_cases hm22 : 22 ≤ m
  · right; right; nlinarith
  · have hm_cases : m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10 ∨ m = 13 ∨ m = 16 ∨ m = 19 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact (comp_not_prime (a := 5) (b := 11) (by decide) (by decide) (by omega) hp).elim
    · exact (hsq ⟨2, by omega⟩).elim
    · have := hmin 5 (by norm_num) (by decide) (by decide) ⟨28, by omega⟩; omega
    · left; omega
    · right; left; omega
    · exact (comp_not_prime (a := 5) (b := 53) (by decide) (by decide) (by omega) hp).elim

private lemma kill_z13 {n q u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (he : n.factorization 13 % 8 = 0) (ha : padicValNat 2 n % 4 = 2)
    (hu : 1 < u) (hau : padicValNat 2 n = 6 * u)
    (hup : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3))
    (hq : q.Prime) (hq13 : q ≠ 13) (hqn : q ∣ n) (hq127 : 127 ∣ q + 1) (hq1777 : 1777 ≤ q)
    (hqrep : q ∣ 1 + 13 ^ n.factorization 13) : False := by
  have hz : Nat.Prime 13 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  set P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({13} : Finset ℕ))
  have mem : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 13 → p ∣ n → p ∈ P := fun p hp hp2 hpz hdn =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hdn, hn.2.ne'⟩⟩,
      by simpa using hpz⟩
  have ne_z : ∀ {p : ℕ}, p ∈ P → p ≠ 13 := fun hp => by simpa using (Finset.mem_filter.mp hp).2
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow hz (e := n.factorization 13)
  obtain ⟨h3, h5, hno5, honly3⟩ := setup5 hP hz (by decide) E ha
  obtain ⟨_, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  have hq2 : q ≠ 2 := by rintro rfl; exact absurd hq127 (by decide)
  have hqP := mem q hq hq2 hq13 hqn
  have hnoq : ∀ p ∈ P, ¬ q ∣ p + 1 := F8 q hq hq2 (by simp [hq13]) hqrep
  have honly127 : ∀ p ∈ P, 127 ∣ p + 1 → p = q := fun p hp hd =>
    F3 127 (by norm_num) (by decide) (by decide) p hp q hqP hd hq127
  have hmod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_eq_one_of_not_dvd
      (fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm)
      (fun hd => hp5 (honly3 p hp hd))
  let tbl : List (ℕ × ℚ) :=
    [(3, 8 / 5), (5, 6 / 5), (7, (8 / 7) * ((182 / 181) * (1448 / 1446))),
     (31, (32 / 31) * ((62 / 61) * (488 / 486))), (61, (62 / 61) * (488 / 486)),
     (103, (104 / 103) * (824 / 822)), (127, (128 / 127) * (1778 / 1777)),
     (181, (182 / 181) * (1448 / 1446)), (223, (224 / 223) * (1784 / 1782))]
  let β := betaWithQ q tbl
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    betaWithQ_bounds tbl hP fun kv hkv _ => by
      simp only [tbl, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({13} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    by_cases hcq : c = q
    · subst hcq; exact (hnoq p hp hd).elim
    · have hne' : lookupQ tbl c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
        simpa only [β, betaWithQ, if_neg hcq] using hne
      obtain ⟨v, hmem, hval⟩ := lookupQ_mem_or_default tbl c hne'
      have hβc : β c = v := by simp only [β, betaWithQ, if_neg hcq, hval]
      rw [hβc]
      have hp_ne3 : p ≠ 3 := ne_three_of_odd_prime_dvd_succ (hP c hc).1 (hP c hc).2 hd
      simp only [tbl, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hp5 := honly3 p hp hd; subst hp5
        have hβ5 : β 5 = 6 / 5 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβ5]; norm_num
      · exact (hno5 p hp hd).elim
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        have hsq7 := F6 7 (by norm_num) (by decide) (by decide) p hp
        rcases z13_child7_ge (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) (ne_z hp) hd hsq7 hmin with rfl | rfl | hge
        · have hβ181 : β 181 = (182 / 181) * (1448 / 1446) := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
          rw [hβ181]; norm_num
        · have hβ223 : β 223 = (224 / 223) * (1784 / 1782) := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
          rw [hβ223]; norm_num
        · exact far_step (by decide) hge (hB p hp).2 (by norm_num)
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        refine step_N16 (c := 31) (z := 13) (β := β) (by norm_num) (hP 31 hc).1 (hP 31 hc).2 (by norm_num) (by norm_num)
          (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) hd hmin (hB p hp).2 (by norm_num) ?_
        rintro m (rfl | rfl | rfl | ⟨rfl, _, _⟩) hpm
        · have hpv : p = 61 := hpm.trans (by norm_num)
          subst hpv
          have hβ61 : β 61 = (62 / 61) * (488 / 486) := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
          rw [hβ61]; norm_num
        · exact (comp_not_prime (a := 13) (b := 19) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 991 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 991 hp).2 (by norm_num)
        · exact (comp_not_prime (a := 5) (b := 161) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        refine step_N16 (c := 61) (z := 13) (β := β) (by norm_num) (hP 61 hc).1 (hP 61 hc).2 (by norm_num) (by norm_num)
          (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) hd hmin (hB p hp).2 (by norm_num) ?_
        rintro m (rfl | rfl | rfl | ⟨rfl, _, _⟩) hpm
        · exact (comp_not_prime (a := 11) (b := 11) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 487 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 487 hp).2 (by norm_num)
        · have hpv : p = 1951 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 1951 hp).2 (by norm_num)
        · exact (comp_not_prime (a := 5) (b := 317) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        refine step_N16 (c := 103) (z := 13) (β := β) (by norm_num) (hP 103 hc).1 (hP 103 hc).2 (by norm_num) (by norm_num)
          (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) hd hmin (hB p hp).2 (by norm_num) ?_
        rintro m (rfl | rfl | rfl | ⟨rfl, _, _⟩) hpm
        · exact (comp_not_prime (a := 5) (b := 41) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 823 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 823 hp).2 (by norm_num)
        · exact (comp_not_prime (a := 5) (b := 659) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 2677 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 2677 hp).2 (by norm_num)
      · have hpq := honly127 p hp hd; subst hpq
        have hβq : β p = 1 + 1 / (p : ℚ) := by unfold β betaWithQ; rw [if_pos rfl]
        rw [hβq]
        have := one_add_inv_anti (by norm_num : 0 < 1777) hq1777
        have h127nn : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ) := by norm_num
        exact (mul_le_mul_of_nonneg_left this h127nn).trans (by norm_num)
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        refine step_N16 (c := 181) (z := 13) (β := β) (by norm_num) (hP 181 hc).1 (hP 181 hc).2 (by norm_num) (by norm_num)
          (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) hd hmin (hB p hp).2 (by norm_num) ?_
        rintro m (rfl | rfl | rfl | ⟨rfl, _, _⟩) hpm
        · exact (comp_not_prime (a := 19) (b := 19) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 1447 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 1447 hp).2 (by norm_num)
        · have hpv : p = 5791 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 5791 hp).2 (by norm_num)
        · exact (comp_not_prime (a := 5) (b := 941) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
      · have hp5 : p ≠ 5 := by rintro rfl; exact absurd hd (by decide)
        refine step_N16 (c := 223) (z := 13) (β := β) (by norm_num) (hP 223 hc).1 (hP 223 hc).2 (by norm_num) (by norm_num)
          (hP p hp).1 (hP p hp).2 (hmod3 p hp hp_ne3 hp5) hd hmin (hB p hp).2 (by norm_num) ?_
        rintro m (rfl | rfl | rfl | ⟨rfl, _, _⟩) hpm
        · exact (comp_not_prime (a := 5) (b := 89) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · have hpv : p = 1783 := hpm.trans (by norm_num)
          subst hpv; exact far_step (by norm_num) le_rfl (hB 1783 hp).2 (by norm_num)
        · exact (comp_not_prime (a := 5) (b := 1427) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
        · exact (comp_not_prime (a := 11) (b := 527) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (hP p hp).1).elim
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E β hB h4
  obtain ⟨hLm_form, hSz_form⟩ := split_leaves_z hz (by decide) (fun x hx => hP x (hLP hx)) hleaf
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => ¬ 13 ∣ x + 1)] at hmain
  simp only [not_not] at hmain
  set Lm := L.filter (fun x => ¬ 13 ∣ x + 1)
  set Sz := L.filter (fun x => 13 ∣ x + 1)
  have hβ_pos : ∀ x ∈ L, 0 < β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    ⟨lt_of_lt_of_le (by have : (0 : ℚ) ≤ 1 / (x : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _); linarith)
       (hB x (hLP hx)).1, (hB x (hLP hx)).2⟩
  have hβ3 : β 3 = 8 / 5 := by unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ7 : β 7 = (8 / 7) * ((182 / 181) * (1448 / 1446)) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ31 : β 31 = (32 / 31) * ((62 / 61) * (488 / 486)) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ127 : β 127 = (128 / 127) * (1778 / 1777) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ103 : β 103 = (104 / 103) * (824 / 822) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ1663 : β 1663 = (1664 / 1662 : ℚ) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((1663 : ℕ) : ℚ) + 1) / (((1663 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ337 : β 337 = (338 / 336 : ℚ) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((337 : ℕ) : ℚ) + 1) / (((337 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ5407 : β 5407 = (5408 / 5406 : ℚ) := by
    unfold β betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((5407 : ℕ) : ℚ) + 1) / (((5407 : ℕ) : ℚ) - 1) = _; norm_num
  have hLm_bd := mersenne_bound β Lm (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
    hLm_form (fun x hx => hβ_pos x (Finset.mem_filter.mp hx).1)
    ⟨by rw [hβ3]; norm_num, by rw [hβ7]; norm_num, by rw [hβ31]; norm_num, by rw [hβ127]; norm_num⟩
  rw [hβ3, hβ7, hβ31, hβ127] at hLm_bd
  have hSz_bd := zleaf_peel_3 (z := 13) (k1 := 10) (k2 := 6) hz (by decide) Sz
    ({103, 1663} : Finset ℕ) ({337, 5407} : Finset ℕ) β
    (fun x hx => ⟨(hβ_pos x (Finset.mem_filter.mp hx).1).1.le, (hβ_pos x (Finset.mem_filter.mp hx).1).2⟩)
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; rw [hβ103]; norm_num; rw [hβ1663]; norm_num)
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; rw [hβ337]; norm_num; rw [hβ5407]; norm_num)
    hSz_form
    (fun x hx k hk1 hkle heq => by
      have hxP := hLP (Finset.mem_filter.mp hx).1
      have hxz : 13 ∣ x + 1 := (Finset.mem_filter.mp hx).2
      exact z13_j1_sub (hP x hxP).1 (hmod3 x hxP (by rintro rfl; exact absurd hxz (by decide)) (by rintro rfl; exact absurd hxz (by decide))) hk1 hkle heq)
    (fun x hx k hk1 hkle heq => by
      have hxP := hLP (Finset.mem_filter.mp hx).1
      have hxz : 13 ∣ x + 1 := (Finset.mem_filter.mp hx).2
      exact z13_j2_sub (hP x hxP).1 (hmod3 x hxP (by rintro rfl; exact absurd hxz (by decide)) (by rintro rfl; exact absurd hxz (by decide))) hk1 hkle heq)
  rw [Finset.prod_insert (by norm_num), Finset.prod_singleton,
      Finset.prod_insert (by norm_num), Finset.prod_singleton,
      hβ103, hβ1663, hβ337, hβ5407] at hSz_bd
  have hzsq : 13 ^ 2 ∣ n := ((uniq 13).mpr rfl).2.2
  exact close_bound (by norm_num) (ge_24_of_six_u hu hau hup) (ge_8_of_rep hn.2.ne' hz hzsq he) hmain
    (Finset.prod_nonneg fun x hx => (hβ_pos x (Finset.mem_filter.mp hx).1).1.le) hLm_bd
    (Finset.prod_nonneg fun x hx => (hβ_pos x (Finset.mem_filter.mp hx).1).1.le) hSz_bd
    (by norm_num)


-- Section 3. Eliminations for z in {11, 19, 23, 41, 71, 79, 83, 97, 139, 157} and forcings for z = 53, 17.

private lemma kill_z11_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 12) (heq : q + 1 = 2 ^ k * 11)
    (hgt : 130 < q)  :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · omega
  · omega
  · omega
  · exact (comp_not_prime (a := 5) (b := 35) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 19) (b := 37) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 5) (b := 563) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 1609) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 5) (b := 9011) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma kill_z11_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 6) (heq : q + 1 = 2 ^ k * 11 ^ 2)
    (_hgt : 130 < q)  :
    q ∈ ({241, 967} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 241 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 967 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 553) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z11_j3 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 11 ^ 3)
    (_hgt : 130 < q)  :
    q ∈ ({5323} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 5323 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 4259) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma kill_z11 {n q : ℕ} (ctx : CoreCtx n 11 q) (hz : Nat.Prime 11)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q)   : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127} : Finset ℕ) → 130 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(241, (2299 / 2289 : ℚ)), (967, (18392 / 18363 : ℚ)), (1933, (18373 / 18363 : ℚ))]
  have hβ_241 : betaWithQ q (stdTbl extra) 241 = (2299 / 2289 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_967 : betaWithQ q (stdTbl extra) 967 = (18392 / 18363 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_5323 : betaWithQ q (stdTbl extra) 5323 = (2662 / 2661 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((5323 : ℕ) : ℚ) + 1) / (((5323 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((((1 : ℚ) * (((2 : ℚ) ^ 12 * (11 : ℚ)) / ((2 : ℚ) ^ 12 * (11 : ℚ) - 2))) * (((2299 / 2289 : ℚ) * (18392 / 18363 : ℚ)) * (((2 : ℚ) ^ 6 * (11 : ℚ) ^ 2) / ((2 : ℚ) ^ 6 * (11 : ℚ) ^ 2 - 2)))) * ((2662 / 2661 : ℚ) * (((2 : ℚ) ^ 4 * (11 : ℚ) ^ 3) / ((2 : ℚ) ^ 4 * (11 : ℚ) ^ 3 - 2)))) * (((11 : ℚ) ^ 4) / ((11 : ℚ) ^ 4 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 241) (z := 11) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 241 hc).1 (ctx.hP 241 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 13) (b := 37) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 41) (b := 47) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 11) (b := 701) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hz3 (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 967) (z := 11) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 967 hc).1 (ctx.hP 967 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 1933 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 1933 = (18373 / 18363 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 5) (b := 1547) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 11) (b := 2813) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hz3 (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 1933) (z := 11) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 1933 hc).1 (ctx.hP 1933 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 773) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 2209) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 12371) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hz3 (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 130 < x := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
      · exact hcut x hxP hS
    have hbd := zleaf_peel_4 (z := 11) (k1 := 12) (k2 := 6) (k3 := 4) hz (by norm_num) Sz (∅ : Finset ℕ) ({241, 967} : Finset ℕ) ({5323} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_241]; norm_num
        · rw [hβ_967]; norm_num
      )
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_5323]; norm_num) hSz_form
      (fun x hx k hk1 hkle heq => kill_z11_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z11_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z11_j3 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_empty, Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_singleton, hβ_241, hβ_967, hβ_5323] at hbd
    exact hbd
  · norm_num

private lemma kill_z19_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 14) (heq : q + 1 = 2 ^ k * 19)
    (hgt : 942 < q ∨ q = 151)  :
    q ∈ ({151} : Finset ℕ) := by
  interval_cases k
  · omega
  · omega
  · have hqeq : q = 151 := by omega
    simp [hqeq]
  · omega
  · omega
  · omega
  · exact (comp_not_prime (a := 11) (b := 221) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 71) (b := 137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 167) (b := 233) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 317) (b := 491) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z19_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 19 ^ 2)
    (_hgt : 942 < q ∨ q = 151)  :
    q ∈ ({2887, 11551, 184831} : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 7) (b := 103) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 2887 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 11551 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 6601) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 184831 := by omega
    simp [hqeq]
  · omega
private lemma kill_z19_j3 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 6) (heq : q + 1 = 2 ^ k * 19 ^ 3)
    (_hgt : 942 < q ∨ q = 151)  :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 11) (b := 1247) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 37) (b := 1483) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 17) (b := 12911) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z19 {n q : ℕ} (ctx : CoreCtx n 19 q) (hz : Nat.Prime 19)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf151 : 151 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 151} : Finset ℕ) → 942 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 151} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf151
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(151, (92416 / 91779 : ℚ)), (2887, (438976 / 438819 : ℚ)), (4831, (91808 / 91779 : ℚ)), (5737, (54511 / 54501 : ℚ)), (8191, (155648 / 155619 : ℚ)), (9661, (91789 / 91779 : ℚ)), (11551, (54872 / 54867 : ℚ)), (16381, (155629 / 155619 : ℚ)), (92383, (438824 / 438819 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (155648 / 155619 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_151 : betaWithQ q (stdTbl extra) 151 = (92416 / 91779 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_2887 : betaWithQ q (stdTbl extra) 2887 = (438976 / 438819 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_11551 : betaWithQ q (stdTbl extra) 11551 = (54872 / 54867 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_184831 : betaWithQ q (stdTbl extra) 184831 = (92416 / 92415 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((184831 : ℕ) : ℚ) + 1) / (((184831 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (155648 / 155619 : ℚ)) * (32768 / 32767)) (Rz := (((((92416 / 91779 : ℚ) * (((2 : ℚ) ^ 14 * (19 : ℚ)) / ((2 : ℚ) ^ 14 * (19 : ℚ) - 2))) * (((438976 / 438819 : ℚ) * ((54872 / 54867 : ℚ) * (92416 / 92415 : ℚ))) * (((2 : ℚ) ^ 10 * (19 : ℚ) ^ 2) / ((2 : ℚ) ^ 10 * (19 : ℚ) ^ 2 - 2)))) * ((1 : ℚ) * (((2 : ℚ) ^ 6 * (19 : ℚ) ^ 3) / ((2 : ℚ) ^ 6 * (19 : ℚ) ^ 3 - 2)))) * (((19 : ℚ) ^ 4) / ((19 : ℚ) ^ 4 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 151) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 151 hc).1 (ctx.hP 151 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 7) (b := 43) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 17) (b := 71) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 4831 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 4831 = (91808 / 91779 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 2761) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 5737 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 5737 = (54511 / 54501 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 2887) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 2887 hc).1 (ctx.hP 2887 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 23) (b := 251) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 4619) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 92383 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 92383 = (438824 / 438819 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 5) (b := 73907) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 21941) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 4831) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 4831 hc).1 (ctx.hP 4831 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 9661 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 9661 = (91789 / 91779 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 5521) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 154591 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 154591 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 5737) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 5737 hc).1 (ctx.hP 5737 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 7) (b := 1639) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 9179) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 17) (b := 10799) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 8191) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 8191 hc).1 (ctx.hP 8191 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 16381 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 16381 = (155629 / 155619 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 9361) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 262111 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 262111 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 9661) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 9661 hc).1 (ctx.hP 9661 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 139) (b := 139) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 11041) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 173) (b := 1787) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 11551) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 11551 hc).1 (ctx.hP 11551 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 13) (b := 1777) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 13201) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 17) (b := 21743) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 16381) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 16381 hc).1 (ctx.hP 16381 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 181) (b := 181) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 18721) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 27589) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 92383) (z := 19) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 92383 hc).1 (ctx.hP 92383 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 36953) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 13) (b := 56851) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 591251) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 (by norm_num)
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 942 < x ∨ x = 151 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 151} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_4 (z := 19) (k1 := 14) (k2 := 10) (k3 := 6) hz (by norm_num) Sz ({151} : Finset ℕ) ({2887, 11551, 184831} : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_151]; norm_num)
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hβ_2887]; norm_num
        · rw [hβ_11551]; norm_num
        · rw [hβ_184831]; norm_num
      )
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => kill_z19_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z19_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z19_j3 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_singleton, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_empty, hβ_151, hβ_2887, hβ_11551, hβ_184831] at hbd
    exact hbd
  · norm_num

private lemma kill_z23_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 23)
    (_hgt : 201 < q ∨ q = 367)  :
    q ∈ ({367, 1471} : Finset ℕ) := by
  interval_cases k
  · omega
  · exact (comp_not_prime (a := 7) (b := 13) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 367 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 1471 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 841) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 11) (b := 2141) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma kill_z23_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 23 ^ 2)
    (_hgt : 201 < q ∨ q = 367)  :
    q ∈ ({4231} : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 7) (b := 151) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 4231 := by omega
    simp [hqeq]
  · omega
private lemma kill_z23 {n q : ℕ} (ctx : CoreCtx n 23 q) (hz : Nat.Prime 23)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf367 : 367 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 367} : Finset ℕ) → 201 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 367} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf367
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(367, (6992 / 6963 : ℚ)), (733, (6973 / 6963 : ℚ))]
  have hβ_367 : betaWithQ q (stdTbl extra) 367 = (6992 / 6963 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_1471 : betaWithQ q (stdTbl extra) 1471 = (736 / 735 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((1471 : ℕ) : ℚ) + 1) / (((1471 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_4231 : betaWithQ q (stdTbl extra) 4231 = (2116 / 2115 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((4231 : ℕ) : ℚ) + 1) / (((4231 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((((6992 / 6963 : ℚ) * (736 / 735 : ℚ)) * (((2 : ℚ) ^ 10 * (23 : ℚ)) / ((2 : ℚ) ^ 10 * (23 : ℚ) - 2))) * ((2116 / 2115 : ℚ) * (((2 : ℚ) ^ 4 * (23 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (23 : ℚ) ^ 2 - 2)))) * (((23 : ℚ) ^ 3) / ((23 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 367) (z := 23) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 367 hc).1 (ctx.hP 367 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 733 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 733 = (6973 / 6963 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 5) (b := 587) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 11743 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 11743 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 733) (z := 23) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 733 hc).1 (ctx.hP 733 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 293) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 11) (b := 533) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 4691) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 201 < x ∨ x = 367 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 367} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 23) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({367, 1471} : Finset ℕ) ({4231} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_367]; norm_num
        · rw [hβ_1471]; norm_num
      )
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_4231]; norm_num) hSz_form
      (fun x hx k hk1 hkle heq => kill_z23_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z23_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_singleton, hβ_367, hβ_1471, hβ_4231] at hbd
    exact hbd
  · norm_num

private lemma kill_z41_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 12) (heq : q + 1 = 2 ^ k * 41)
    (_hgt : 646 < q ∨ q = 163)  :
    q ∈ ({163, 41983} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 163 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 131) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 43) (b := 61) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 5) (b := 2099) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 41983 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 33587) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma kill_z41_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 6) (heq : q + 1 = 2 ^ k * 41 ^ 2)
    (_hgt : 646 < q ∨ q = 163)  :
    q ∈ ({3361, 53791} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 3361 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 1921) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 53791 := by omega
    simp [hqeq]
  · omega
private lemma kill_z41 {n q : ℕ} (ctx : CoreCtx n 41 q) (hz : Nat.Prime 41)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf163 : 163 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 163} : Finset ℕ) → 646 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 163} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf163
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(163, (6232 / 6189 : ℚ)), (1303, (6194 / 6189 : ℚ)), (3361, (31939 / 31929 : ℚ)), (8191, (155648 / 155619 : ℚ)), (16381, (155629 / 155619 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (155648 / 155619 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_163 : betaWithQ q (stdTbl extra) 163 = (6232 / 6189 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_41983 : betaWithQ q (stdTbl extra) 41983 = (20992 / 20991 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((41983 : ℕ) : ℚ) + 1) / (((41983 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_3361 : betaWithQ q (stdTbl extra) 3361 = (31939 / 31929 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_53791 : betaWithQ q (stdTbl extra) 53791 = (26896 / 26895 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((53791 : ℕ) : ℚ) + 1) / (((53791 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (155648 / 155619 : ℚ)) * (32768 / 32767)) (Rz := (((((6232 / 6189 : ℚ) * (20992 / 20991 : ℚ)) * (((2 : ℚ) ^ 12 * (41 : ℚ)) / ((2 : ℚ) ^ 12 * (41 : ℚ) - 2))) * (((31939 / 31929 : ℚ) * (26896 / 26895 : ℚ)) * (((2 : ℚ) ^ 6 * (41 : ℚ) ^ 2) / ((2 : ℚ) ^ 6 * (41 : ℚ) ^ 2 - 2)))) * (((41 : ℚ) ^ 3) / ((41 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 163) (z := 41) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 163 hc).1 (ctx.hP 163 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 65) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 1303 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 1303 = (6194 / 6189 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 5) (b := 1043) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 1303) (z := 41) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 1303 hc).1 (ctx.hP 1303 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 521) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 1489) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 8339) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 3361) (z := 41) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 3361 hc).1 (ctx.hP 3361 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 11) (b := 611) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 3841) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 131) (b := 821) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 8191) (z := 41) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 8191 hc).1 (ctx.hP 8191 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 16381 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 16381 = (155629 / 155619 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 9361) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 262111 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 262111 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 16381) (z := 41) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 16381 hc).1 (ctx.hP 16381 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 181) (b := 181) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 18721) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 27589) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 (by norm_num)
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 646 < x ∨ x = 163 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 163} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 41) (k1 := 12) (k2 := 6) hz (by norm_num) Sz ({163, 41983} : Finset ℕ) ({3361, 53791} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_163]; norm_num
        · rw [hβ_41983]; norm_num
      )
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_3361]; norm_num
        · rw [hβ_53791]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => kill_z41_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z41_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_163, hβ_3361, hβ_41983, hβ_53791] at hbd
    exact hbd
  · norm_num

private lemma kill_z71_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 71)
    (_hgt : 241 < q ∨ q = 283)  :
    q ∈ ({283} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 283 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 227) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 649) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 5) (b := 3635) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 23) (b := 3161) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma kill_z71 {n q : ℕ} (ctx : CoreCtx n 71 q) (hz : Nat.Prime 71)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf283 : 283 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 283} : Finset ℕ) → 241 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 283} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf283
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(283, (1349 / 1344 : ℚ))]
  have hβ_283 : betaWithQ q (stdTbl extra) 283 = (1349 / 1344 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((1349 / 1344 : ℚ) * (((2 : ℚ) ^ 10 * (71 : ℚ)) / ((2 : ℚ) ^ 10 * (71 : ℚ) - 2))) * (((71 : ℚ) ^ 2) / ((71 : ℚ) ^ 2 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 283) (z := 71) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 283 hc).1 (ctx.hP 283 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 113) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 31) (b := 73) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 1811) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 241 < x ∨ x = 283 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 283} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_2 (z := 71) (k1 := 10) hz (by norm_num) Sz ({283} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_283]; norm_num) hSz_form
      (fun x hx k hk1 hkle heq => kill_z71_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_singleton, hβ_283] at hbd
    exact hbd
  · norm_num

private lemma kill_z79_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 79)
    (hgt : 761 < q ∨ q = 157)  :
    q ∈ ({157, 10111} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 157 := by omega
    simp [hqeq]
  · omega
  · omega
  · omega
  · exact (comp_not_prime (a := 7) (b := 361) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 10111 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 11) (b := 3677) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z79_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 79 ^ 2)
    (_hgt : 761 < q ∨ q = 157)  :
    q ∈ ({49927} : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 7) (b := 1783) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 49927 := by omega
    simp [hqeq]
  · omega
private lemma kill_z79 {n q : ℕ} (ctx : CoreCtx n 79 q) (hz : Nat.Prime 79)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf157 : 157 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 157} : Finset ℕ) → 761 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 157} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf157
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  have hgtP : ∀ p ∈ ctx.P, 128 ≤ p → 761 < p ∨ p = 157 := fun p hp h128 => by
    by_cases hS : p ∈ ({3, 5, 7, 13, 127, 157} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h128 (by decide)
      · exact absurd h128 (by decide)
      · exact absurd h128 (by decide)
      · exact absurd h128 (by decide)
      · exact absurd h128 (by decide)
      · right; simp
    · exact Or.inl (hcut p hp hS)
  let extra : List (ℕ × ℚ) := [(157, (2528 / 2511 : ℚ))]
  have hβ_157 : betaWithQ q (stdTbl extra) 157 = (2528 / 2511 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_10111 : betaWithQ q (stdTbl extra) 10111 = (5056 / 5055 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((10111 : ℕ) : ℚ) + 1) / (((10111 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_49927 : betaWithQ q (stdTbl extra) 49927 = (24964 / 24963 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((49927 : ℕ) : ℚ) + 1) / (((49927 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((((2528 / 2511 : ℚ) * (5056 / 5055 : ℚ)) * (((2 : ℚ) ^ 10 * (79 : ℚ)) / ((2 : ℚ) ^ 10 * (79 : ℚ) - 2))) * ((24964 / 24963 : ℚ) * (((2 : ℚ) ^ 4 * (79 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (79 : ℚ) ^ 2 - 2)))) * (((79 : ℚ) ^ 3) / ((79 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 157) (z := 79) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 157 hc).1 (ctx.hP 157 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 313 := hpm.trans (by norm_num)
        have hgt := hgtP p hp (by rw [hpv]; norm_num)
        rw [hpv] at hgt; exact absurd hgt (by norm_num)
      · exact (comp_not_prime (a := 5) (b := 251) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 5023 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 5023 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 761 < x ∨ x = 157 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 157} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 79) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({157, 10111} : Finset ℕ) ({49927} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_157]; norm_num
        · rw [hβ_10111]; norm_num
      )
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_49927]; norm_num) hSz_form
      (fun x hx k hk1 hkle heq => kill_z79_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z79_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_singleton, hβ_157, hβ_10111, hβ_49927] at hbd
    exact hbd
  · norm_num

private lemma kill_z83_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 83)
    (_hgt : 214 < q ∨ q = 331)  :
    q ∈ ({331, 1327, 21247, 84991} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 331 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 1327 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 47) (b := 113) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 21247 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 84991 := by omega
    simp [hqeq]
private lemma kill_z83_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 83 ^ 2)
    (_hgt : 214 < q ∨ q = 331)  :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 23) (b := 599) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 7873) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z83 {n q : ℕ} (ctx : CoreCtx n 83 q) (hz : Nat.Prime 83)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf331 : 331 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 331} : Finset ℕ) → 214 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 331} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf331
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(1327, (21248 / 21231 : ℚ))]
  have hβ_331 : betaWithQ q (stdTbl extra) 331 = (166 / 165 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((331 : ℕ) : ℚ) + 1) / (((331 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_1327 : betaWithQ q (stdTbl extra) 1327 = (21248 / 21231 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_21247 : betaWithQ q (stdTbl extra) 21247 = (10624 / 10623 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((21247 : ℕ) : ℚ) + 1) / (((21247 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_84991 : betaWithQ q (stdTbl extra) 84991 = (42496 / 42495 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((84991 : ℕ) : ℚ) + 1) / (((84991 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((((166 / 165 : ℚ) * ((21248 / 21231 : ℚ) * ((10624 / 10623 : ℚ) * (42496 / 42495 : ℚ)))) * (((2 : ℚ) ^ 10 * (83 : ℚ)) / ((2 : ℚ) ^ 10 * (83 : ℚ) - 2))) * ((1 : ℚ) * (((2 : ℚ) ^ 4 * (83 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (83 : ℚ) ^ 2 - 2)))) * (((83 : ℚ) ^ 3) / ((83 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 1327) (z := 83) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 1327 hc).1 (ctx.hP 1327 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 7) (b := 379) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 2123) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 42463 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 42463 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 214 < x ∨ x = 331 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 331} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 83) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({331, 1327, 21247, 84991} : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hβ_331]; norm_num
        · rw [hβ_1327]; norm_num
        · rw [hβ_21247]; norm_num
        · rw [hβ_84991]; norm_num
      )
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => kill_z83_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
      (fun x hx k hk1 hkle heq => kill_z83_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_empty, hβ_331, hβ_1327, hβ_21247, hβ_84991] at hbd
    exact hbd
  · norm_num

private lemma kill_z97_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 97)
    (_hgt : 400 < q ∨ q = 193)  :
    q ∈ ({193, 49663} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 193 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 155) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 29) (b := 107) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 5) (b := 2483) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 49663 := by omega
    simp [hqeq]
  · omega
private lemma kill_z97 {n q : ℕ} (ctx : CoreCtx n 97 q) (hz : Nat.Prime 97)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf193 : 193 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 193} : Finset ℕ) → 400 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 193} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf193
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(193, (776 / 771 : ℚ))]
  have hβ_193 : betaWithQ q (stdTbl extra) 193 = (776 / 771 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_49663 : betaWithQ q (stdTbl extra) 49663 = (24832 / 24831 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((49663 : ℕ) : ℚ) + 1) / (((49663 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := ((((776 / 771 : ℚ) * (24832 / 24831 : ℚ)) * (((2 : ℚ) ^ 10 * (97 : ℚ)) / ((2 : ℚ) ^ 10 * (97 : ℚ) - 2))) * (((97 : ℚ) ^ 2) / ((97 : ℚ) ^ 2 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 193) (z := 97) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 193 hc).1 (ctx.hP 193 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 5) (b := 77) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 1543 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 1543 hp) (by norm_num)
      · exact (comp_not_prime (a := 5) (b := 1235) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 400 < x ∨ x = 193 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 193} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_2 (z := 97) (k1 := 10) hz (by norm_num) Sz ({193, 49663} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_193]; norm_num
        · rw [hβ_49663]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => kill_z97_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_193, hβ_49663] at hbd
    exact hbd
  · norm_num

private lemma kill_z139_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 139)
    (_hgt : 245 < q ∨ q = 277)  :
    q ∈ ({277, 4447, 17791, 71167} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 277 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 11) (b := 101) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 4447 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 17791 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 71167 := by omega
    simp [hqeq]
  · omega
private lemma kill_z139 {n q : ℕ} (ctx : CoreCtx n 139 q) (hz : Nat.Prime 139)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf277 : 277 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 277} : Finset ℕ) → 245 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 277} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf277
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(277, (4448 / 4431 : ℚ))]
  have hβ_277 : betaWithQ q (stdTbl extra) 277 = (4448 / 4431 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_4447 : betaWithQ q (stdTbl extra) 4447 = (2224 / 2223 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((4447 : ℕ) : ℚ) + 1) / (((4447 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_17791 : betaWithQ q (stdTbl extra) 17791 = (8896 / 8895 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((17791 : ℕ) : ℚ) + 1) / (((17791 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_71167 : betaWithQ q (stdTbl extra) 71167 = (35584 / 35583 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((71167 : ℕ) : ℚ) + 1) / (((71167 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := ((((4448 / 4431 : ℚ) * ((2224 / 2223 : ℚ) * ((8896 / 8895 : ℚ) * (35584 / 35583 : ℚ)))) * (((2 : ℚ) ^ 10 * (139 : ℚ)) / ((2 : ℚ) ^ 10 * (139 : ℚ) - 2))) * (((139 : ℚ) ^ 2) / ((139 : ℚ) ^ 2 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 277) (z := 139) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 277 hc).1 (ctx.hP 277 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 7) (b := 79) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 443) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 8863 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 8863 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 245 < x ∨ x = 277 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 277} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_2 (z := 139) (k1 := 10) hz (by norm_num) Sz ({277, 4447, 17791, 71167} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hβ_277]; norm_num
        · rw [hβ_4447]; norm_num
        · rw [hβ_17791]; norm_num
        · rw [hβ_71167]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => kill_z139_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_277, hβ_4447, hβ_17791, hβ_71167] at hbd
    exact hbd
  · norm_num

private lemma kill_z157_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 8) (heq : q + 1 = 2 ^ k * 157)
    (_hgt : 233 < q ∨ q = 313 ∨ q = 5023)  :
    q ∈ ({313, 5023} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 313 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 251) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 5023 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 5) (b := 4019) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma kill_z157 {n q : ℕ} (ctx : CoreCtx n 157 q) (hz : Nat.Prime 157)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf313 : 313 ∈ ctx.P) (hf5023 : 5023 ∈ ctx.P)  : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 313, 5023} : Finset ℕ) → 233 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 313, 5023} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf313
        · exact hf5023
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := []
  have hβ_313 : betaWithQ q (stdTbl extra) 313 = (157 / 156 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((313 : ℕ) : ℚ) + 1) / (((313 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_5023 : betaWithQ q (stdTbl extra) 5023 = (2512 / 2511 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((5023 : ℕ) : ℚ) + 1) / (((5023 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := ((((157 / 156 : ℚ) * (2512 / 2511 : ℚ)) * (((2 : ℚ) ^ 8 * (157 : ℚ)) / ((2 : ℚ) ^ 8 * (157 : ℚ) - 2))) * (((157 : ℚ) ^ 2) / ((157 : ℚ) ^ 2 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv _; simp [extra] at hkv
  · intro _ _ _ _ _ hmem _ _ _; simp [extra] at hmem
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 233 < x ∨ x = 313 ∨ x = 5023 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 313, 5023} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_2 (z := 157) (k1 := 8) hz (by norm_num) Sz ({313, 5023} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_313]; norm_num
        · rw [hβ_5023]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => kill_z157_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) )
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_313, hβ_5023] at hbd
    exact hbd
  · norm_num

private lemma z53_force_421_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 53)
    (_hgt : 340 < q ∨ q = 211) (_hne421 : q ≠ 421) :
    q ∈ ({211, 3391, 13567} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 211 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 121) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 3391 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 13567 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 7753) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_force_421 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf211 : 211 ∈ ctx.P) (he421 : 421 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 211} : Finset ℕ) → 340 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 211} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf211
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(211, (1007 / 1002 : ℚ))]
  have hβ_211 : betaWithQ q (stdTbl extra) 211 = (1007 / 1002 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_3391 : betaWithQ q (stdTbl extra) 3391 = (1696 / 1695 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((3391 : ℕ) : ℚ) + 1) / (((3391 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_13567 : betaWithQ q (stdTbl extra) 13567 = (6784 / 6783 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((13567 : ℕ) : ℚ) + 1) / (((13567 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := ((((1007 / 1002 : ℚ) * ((1696 / 1695 : ℚ) * (6784 / 6783 : ℚ))) * (((2 : ℚ) ^ 10 * (53 : ℚ)) / ((2 : ℚ) ^ 10 * (53 : ℚ) - 2))) * (((53 : ℚ) ^ 2) / ((53 : ℚ) ^ 2 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 211) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 211 hc).1 (ctx.hP 211 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 421 := hpm.trans (by norm_num)
        subst hpv; exact (he421 hp).elim
      · exact (comp_not_prime (a := 7) (b := 241) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 43) (b := 157) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 340 < x ∨ x = 211 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 211} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_2 (z := 53) (k1 := 10) hz (by norm_num) Sz ({211, 3391, 13567} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hβ_211]; norm_num
        · rw [hβ_3391]; norm_num
        · rw [hβ_13567]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => z53_force_421_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he421 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_211, hβ_3391, hβ_13567] at hbd
    exact hbd
  · norm_num

private lemma z53_force_3391_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 53)
    (_hgt : 1783 < q ∨ q = 211 ∨ q = 421) (hne3391 : q ≠ 3391) :
    q ∈ ({211, 13567} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 211 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 121) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (hne3391 (by omega)).elim
  · omega
  · have hqeq : q = 13567 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 7753) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_force_3391_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 53 ^ 2)
    (_hgt : 1783 < q ∨ q = 211 ∨ q = 421) (_hne3391 : q ≠ 3391) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 41) (b := 137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 23) (b := 977) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma z53_force_3391 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf211 : 211 ∈ ctx.P) (hf421 : 421 ∈ ctx.P) (he3391 : 3391 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 211, 421} : Finset ℕ) → 1783 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 211, 421} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf211
        · exact hf421
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(211, (4028 / 3999 : ℚ)), (421, (4009 / 3999 : ℚ)), (8191, (155648 / 155619 : ℚ)), (13567, (64448 / 64443 : ℚ)), (16381, (155629 / 155619 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (155648 / 155619 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_211 : betaWithQ q (stdTbl extra) 211 = (4028 / 3999 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_13567 : betaWithQ q (stdTbl extra) 13567 = (64448 / 64443 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (155648 / 155619 : ℚ)) * (32768 / 32767)) (Rz := (((((4028 / 3999 : ℚ) * (64448 / 64443 : ℚ)) * (((2 : ℚ) ^ 10 * (53 : ℚ)) / ((2 : ℚ) ^ 10 * (53 : ℚ) - 2))) * ((1 : ℚ) * (((2 : ℚ) ^ 4 * (53 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (53 : ℚ) ^ 2 - 2)))) * (((53 : ℚ) ^ 3) / ((53 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 211) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 211 hc).1 (ctx.hP 211 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 421 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 421 = (4009 / 3999 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 241) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 43) (b := 157) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 421) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 421 hc).1 (ctx.hP 421 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 29) (b := 29) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 481) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 709) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 8191) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 8191 hc).1 (ctx.hP 8191 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 16381 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 16381 = (155629 / 155619 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 9361) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 262111 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 262111 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 13567) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 13567 hc).1 (ctx.hP 13567 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 43) (b := 631) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 21707) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 191) (b := 2273) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 16381) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 16381 hc).1 (ctx.hP 16381 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 181) (b := 181) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 18721) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 27589) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 (by norm_num)
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 1783 < x ∨ x = 211 ∨ x = 421 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 211, 421} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 53) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({211, 13567} : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_211]; norm_num
        · rw [hβ_13567]; norm_num
      )
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => z53_force_3391_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he3391 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_force_3391_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he3391 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_empty, hβ_211, hβ_13567] at hbd
    exact hbd
  · norm_num

private lemma z53_force_6781_or_8191_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 14) (heq : q + 1 = 2 ^ k * 53)
    (_hgt : 3765 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391) (_hne6781 : q ≠ 6781) (_hne8191 : q ≠ 8191) :
    q ∈ ({211, 3391, 13567} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 211 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 121) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 3391 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 13567 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 7753) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 13) (b := 16699) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 11) (b := 78941) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_force_6781_or_8191_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 8) (heq : q + 1 = 2 ^ k * 53 ^ 2)
    (_hgt : 3765 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391) (_hne6781 : q ≠ 6781) (_hne8191 : q ≠ 8191) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 41) (b := 137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 23) (b := 977) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 12841) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 167) (b := 2153) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma z53_force_6781_or_8191_j3 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 53 ^ 3)
    (_hgt : 3765 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391) (_hne6781 : q ≠ 6781) (_hne8191 : q ≠ 8191) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · omega
  · exact (comp_not_prime (a := 11) (b := 54137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 29) (b := 82139) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_force_6781_or_8191 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf211 : 211 ∈ ctx.P) (hf421 : 421 ∈ ctx.P) (hf3391 : 3391 ∈ ctx.P) (he6781 : 6781 ∉ ctx.P) (he8191 : 8191 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 211, 421, 3391} : Finset ℕ) → 3765 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 211, 421, 3391} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf211
        · exact hf421
        · exact hf3391
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(8191, (1 : ℚ)), (211, (27136 / 26943 : ℚ)), (421, (27008 / 26943 : ℚ)), (3391, (13568 / 13563 : ℚ)), (13567, (64448 / 64443 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (1 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_211 : betaWithQ q (stdTbl extra) 211 = (27136 / 26943 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_3391 : betaWithQ q (stdTbl extra) 3391 = (13568 / 13563 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_13567 : betaWithQ q (stdTbl extra) 13567 = (64448 / 64443 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (1 : ℚ)) * (32768 / 32767)) (Rz := ((((((27136 / 26943 : ℚ) * ((13568 / 13563 : ℚ) * (64448 / 64443 : ℚ))) * (((2 : ℚ) ^ 14 * (53 : ℚ)) / ((2 : ℚ) ^ 14 * (53 : ℚ) - 2))) * ((1 : ℚ) * (((2 : ℚ) ^ 8 * (53 : ℚ) ^ 2) / ((2 : ℚ) ^ 8 * (53 : ℚ) ^ 2 - 2)))) * ((1 : ℚ) * (((2 : ℚ) ^ 4 * (53 : ℚ) ^ 3) / ((2 : ℚ) ^ 4 * (53 : ℚ) ^ 3 - 2)))) * (((53 : ℚ) ^ 4) / ((53 : ℚ) ^ 4 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · exact (he8191 hkvP).elim
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (he8191 hc).elim
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 211) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 211 hc).1 (ctx.hP 211 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 421 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 421 = (27008 / 26943 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 241) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 43) (b := 157) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 421) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 421 hc).1 (ctx.hP 421 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 29) (b := 29) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 481) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 709) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 53887 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 53887 hp) (by norm_num)
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 3391) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 3391 hc).1 (ctx.hP 3391 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 6781 := hpm.trans (by norm_num)
        subst hpv; exact (he6781 hp).elim
      · have hpv : p = 27127 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 27127 hp) (by norm_num)
      · exact (comp_not_prime (a := 13) (b := 8347) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 13567) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 13567 hc).1 (ctx.hP 13567 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 43) (b := 631) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 21707) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 191) (b := 2273) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 le_rfl
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 3765 < x ∨ x = 211 ∨ x = 421 ∨ x = 3391 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 211, 421, 3391} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
        · right; simp
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_4 (z := 53) (k1 := 14) (k2 := 8) (k3 := 4) hz (by norm_num) Sz ({211, 3391, 13567} : Finset ℕ) (∅ : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hβ_211]; norm_num
        · rw [hβ_3391]; norm_num
        · rw [hβ_13567]; norm_num
      )
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => z53_force_6781_or_8191_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he8191 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_force_6781_or_8191_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he8191 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_force_6781_or_8191_j3 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he8191 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_empty, hβ_211, hβ_3391, hβ_13567] at hbd
    exact hbd
  · norm_num

private lemma z53_no8191_force_13567_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 14) (heq : q + 1 = 2 ^ k * 53)
    (_hgt : 8468 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 6781) (_hne8191 : q ≠ 8191) (hne13567 : q ≠ 13567) :
    q ∈ ({211, 3391} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 211 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 121) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 3391 := by omega
    simp [hqeq]
  · omega
  · exact (hne13567 (by omega)).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 7753) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 13) (b := 16699) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 11) (b := 78941) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_no8191_force_13567_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 8) (heq : q + 1 = 2 ^ k * 53 ^ 2)
    (_hgt : 8468 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 6781) (_hne8191 : q ≠ 8191) (_hne13567 : q ≠ 13567) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 41) (b := 137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 23) (b := 977) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 12841) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 167) (b := 2153) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
private lemma z53_no8191_force_13567_j3 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 53 ^ 3)
    (_hgt : 8468 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 6781) (_hne8191 : q ≠ 8191) (_hne13567 : q ≠ 13567) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · omega
  · exact (comp_not_prime (a := 11) (b := 54137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 29) (b := 82139) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_no8191_force_13567 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf211 : 211 ∈ ctx.P) (hf421 : 421 ∈ ctx.P) (hf3391 : 3391 ∈ ctx.P) (hf6781 : 6781 ∈ ctx.P) (he8191 : 8191 ∉ ctx.P) (he13567 : 13567 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 211, 421, 3391, 6781} : Finset ℕ) → 8468 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 211, 421, 3391, 6781} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf211
        · exact hf421
        · exact hf3391
        · exact hf6781
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(8191, (1 : ℚ)), (211, (27136 / 26943 : ℚ)), (421, (27008 / 26943 : ℚ)), (3391, (108544 / 108495 : ℚ)), (6781, (108512 / 108495 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (1 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_211 : betaWithQ q (stdTbl extra) 211 = (27136 / 26943 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_3391 : betaWithQ q (stdTbl extra) 3391 = (108544 / 108495 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (1 : ℚ)) * (32768 / 32767)) (Rz := ((((((27136 / 26943 : ℚ) * (108544 / 108495 : ℚ)) * (((2 : ℚ) ^ 14 * (53 : ℚ)) / ((2 : ℚ) ^ 14 * (53 : ℚ) - 2))) * ((1 : ℚ) * (((2 : ℚ) ^ 8 * (53 : ℚ) ^ 2) / ((2 : ℚ) ^ 8 * (53 : ℚ) ^ 2 - 2)))) * ((1 : ℚ) * (((2 : ℚ) ^ 4 * (53 : ℚ) ^ 3) / ((2 : ℚ) ^ 4 * (53 : ℚ) ^ 3 - 2)))) * (((53 : ℚ) ^ 4) / ((53 : ℚ) ^ 4 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · exact (he8191 hkvP).elim
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (he8191 hc).elim
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 211) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 211 hc).1 (ctx.hP 211 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 421 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 421 = (27008 / 26943 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 241) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 43) (b := 157) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 421) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 421 hc).1 (ctx.hP 421 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 29) (b := 29) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 481) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 709) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 53887 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 53887 hp) (by norm_num)
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 3391) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 3391 hc).1 (ctx.hP 3391 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 6781 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 6781 = (108512 / 108495 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · have hpv : p = 27127 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 27127 hp) (by norm_num)
      · exact (comp_not_prime (a := 13) (b := 8347) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 6781) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 6781 hc).1 (ctx.hP 6781 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 71) (b := 191) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 17) (b := 3191) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 216991 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 216991 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 le_rfl
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 8468 < x ∨ x = 211 ∨ x = 421 ∨ x = 3391 ∨ x = 6781 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 6781} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
        · right; simp
        · right; simp
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_4 (z := 53) (k1 := 14) (k2 := 8) (k3 := 4) hz (by norm_num) Sz ({211, 3391} : Finset ℕ) (∅ : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_211]; norm_num
        · rw [hβ_3391]; norm_num
      )
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => z53_no8191_force_13567_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he8191 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_no8191_force_13567_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he8191 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_no8191_force_13567_j3 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he8191 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_empty, hβ_211, hβ_3391] at hbd
    exact hbd
  · norm_num

private lemma z53_8191_force_16381_or_13567_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 14) (heq : q + 1 = 2 ^ k * 53)
    (_hgt : 6970 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 8191) (_hne6781 : q ≠ 6781) (_hne16381 : q ≠ 16381) (hne13567 : q ≠ 13567) :
    q ∈ ({211, 3391} : Finset ℕ) := by
  interval_cases k
  · omega
  · have hqeq : q = 211 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 7) (b := 121) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 3391 := by omega
    simp [hqeq]
  · omega
  · exact (hne13567 (by omega)).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 7753) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 13) (b := 16699) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 11) (b := 78941) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_8191_force_16381_or_13567_j2 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 53 ^ 2)
    (_hgt : 6970 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 8191) (_hne6781 : q ≠ 6781) (_hne16381 : q ≠ 16381) (_hne13567 : q ≠ 13567) :
    q ∈ ({1438207} : Finset ℕ) := by
  interval_cases k
  · exact (comp_not_prime (a := 41) (b := 137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 23) (b := 977) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 12841) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 167) (b := 2153) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · have hqeq : q = 1438207 := by omega
    simp [hqeq]
  · omega
private lemma z53_8191_force_16381_or_13567_j3 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 6) (heq : q + 1 = 2 ^ k * 53 ^ 3)
    (_hgt : 6970 < q ∨ q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 8191) (_hne6781 : q ≠ 6781) (_hne16381 : q ≠ 16381) (_hne13567 : q ≠ 13567) :
    q ∈ (∅ : Finset ℕ) := by
  interval_cases k
  · omega
  · exact (comp_not_prime (a := 11) (b := 54137) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 29) (b := 82139) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 7) (b := 1361161) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z53_8191_force_16381_or_13567 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf211 : 211 ∈ ctx.P) (hf421 : 421 ∈ ctx.P) (hf3391 : 3391 ∈ ctx.P) (hf8191 : 8191 ∈ ctx.P) (he6781 : 6781 ∉ ctx.P) (he16381 : 16381 ∉ ctx.P) (he13567 : 13567 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 211, 421, 3391, 8191} : Finset ℕ) → 6970 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 211, 421, 3391, 8191} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf211
        · exact hf421
        · exact hf3391
        · exact hf8191
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(211, (27136 / 26943 : ℚ)), (421, (27008 / 26943 : ℚ)), (3391, (454528 / 454377 : ℚ)), (8191, (131072 / 131055 : ℚ)), (27127, (454394 / 454377 : ℚ))]
  have hβ_8191 : betaWithQ q (stdTbl extra) 8191 = (131072 / 131055 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_211 : betaWithQ q (stdTbl extra) 211 = (27136 / 26943 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_3391 : betaWithQ q (stdTbl extra) 3391 = (454528 / 454377 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_1438207 : betaWithQ q (stdTbl extra) 1438207 = (719104 / 719103 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((1438207 : ℕ) : ℚ) + 1) / (((1438207 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877) * (131072 / 131055 : ℚ)) * (32768 / 32767)) (Rz := ((((((27136 / 26943 : ℚ) * (454528 / 454377 : ℚ)) * (((2 : ℚ) ^ 14 * (53 : ℚ)) / ((2 : ℚ) ^ 14 * (53 : ℚ) - 2))) * ((719104 / 719103 : ℚ) * (((2 : ℚ) ^ 10 * (53 : ℚ) ^ 2) / ((2 : ℚ) ^ 10 * (53 : ℚ) ^ 2 - 2)))) * ((1 : ℚ) * (((2 : ℚ) ^ 6 * (53 : ℚ) ^ 3) / ((2 : ℚ) ^ 6 * (53 : ℚ) ^ 3 - 2)))) * (((53 : ℚ) ^ 4) / ((53 : ℚ) ^ 4 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 211) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 211 hc).1 (ctx.hP 211 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 421 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 421 = (27008 / 26943 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 7) (b := 241) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 43) (b := 157) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 421) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 421 hc).1 (ctx.hP 421 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 29) (b := 29) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 481) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 19) (b := 709) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 53887 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 53887 hp) (by norm_num)
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 3391) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 3391 hc).1 (ctx.hP 3391 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 6781 := hpm.trans (by norm_num)
        subst hpv; exact (he6781 hp).elim
      · have hpv : p = 27127 := hpm.trans (by norm_num)
        subst hpv
        have hβp' : betaWithQ q (stdTbl extra) 27127 = (454394 / 454377 : ℚ) := by unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
        rw [hβp']; norm_num
      · exact (comp_not_prime (a := 13) (b := 8347) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 8191) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 8191 hc).1 (ctx.hP 8191 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 16381 := hpm.trans (by norm_num)
        subst hpv; exact (he16381 hp).elim
      · exact (comp_not_prime (a := 7) (b := 9361) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · have hpv : p = 262111 := hpm.trans (by norm_num)
        subst hpv
        exact far_step (by norm_num) le_rfl (hBle 262111 hp) (by norm_num)
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N64 (c := 27127) (z := 53) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 27127 hc).1 (ctx.hP 27127 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩ | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 227) (b := 239) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 43403) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 124009) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 694451) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hz3 (by norm_num)
      · exact absurd hzle (by norm_num)
      · exact absurd hzle (by norm_num)
  · exact mersenne_std_8191 ctx hq127 extra hβ_8191 (by norm_num)
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 6970 < x ∨ x = 211 ∨ x = 421 ∨ x = 3391 ∨ x = 8191 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 8191} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
        · right; simp
        · right; simp
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_4 (z := 53) (k1 := 14) (k2 := 10) (k3 := 6) hz (by norm_num) Sz ({211, 3391} : Finset ℕ) ({1438207} : Finset ℕ) (∅ : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_211]; norm_num
        · rw [hβ_3391]; norm_num
      )
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_1438207]; norm_num)
      (fun x hx => absurd hx (Finset.notMem_empty x)) hSz_form
      (fun x hx k hk1 hkle heq => z53_8191_force_16381_or_13567_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he16381 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_8191_force_16381_or_13567_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he16381 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z53_8191_force_16381_or_13567_j3 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he6781 (heq' ▸ hSzP hx)) (fun heq' => he16381 (heq' ▸ hSzP hx)) (fun heq' => he13567 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty, hβ_211, hβ_3391, hβ_1438207] at hbd
    exact hbd
  · norm_num

private lemma z17_force_271_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 17)
    (hgt : 168 < q ∨ q = 577) (hne271 : q ≠ 271) :
    q ∈ ({1087} : Finset ℕ) := by
  interval_cases k
  · omega
  · omega
  · omega
  · exact (hne271 (by omega)).elim
  · omega
  · have hqeq : q = 1087 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 19) (b := 229) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 13) (b := 1339) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z17_force_271_j2 {q k : ℕ} (_hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 17 ^ 2)
    (_hgt : 168 < q ∨ q = 577) (_hne271 : q ≠ 271) :
    q ∈ ({577, 2311} : Finset ℕ) := by
  interval_cases k
  · have hqeq : q = 577 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 2311 := by omega
    simp [hqeq]
  · omega
private lemma z17_force_271 {n q : ℕ} (ctx : CoreCtx n 17 q) (hz : Nat.Prime 17)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf577 : 577 ∈ ctx.P) (he271 : 271 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 577} : Finset ℕ) → 168 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 577} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf577
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(1087, (5168 / 5163 : ℚ))]
  have hβ_1087 : betaWithQ q (stdTbl extra) 1087 = (5168 / 5163 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_577 : betaWithQ q (stdTbl extra) 577 = (289 / 288 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((577 : ℕ) : ℚ) + 1) / (((577 : ℕ) : ℚ) - 1) = _; norm_num
  have hβ_2311 : betaWithQ q (stdTbl extra) 2311 = (1156 / 1155 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((2311 : ℕ) : ℚ) + 1) / (((2311 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := ((((5168 / 5163 : ℚ) * (((2 : ℚ) ^ 10 * (17 : ℚ)) / ((2 : ℚ) ^ 10 * (17 : ℚ) - 2))) * (((289 / 288 : ℚ) * (1156 / 1155 : ℚ)) * (((2 : ℚ) ^ 4 * (17 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (17 : ℚ) ^ 2 - 2)))) * (((17 : ℚ) ^ 3) / ((17 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 1087) (z := 17) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 1087 hc).1 (ctx.hP 1087 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 41) (b := 53) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 1739) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 4969) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 168 < x ∨ x = 577 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 577} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 17) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({1087} : Finset ℕ) ({577, 2311} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_1087]; norm_num)
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_577]; norm_num
        · rw [hβ_2311]; norm_num
      ) hSz_form
      (fun x hx k hk1 hkle heq => z17_force_271_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he271 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z17_force_271_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he271 (heq' ▸ hSzP hx)))
    rw [Finset.prod_singleton, Finset.prod_insert (by norm_num), Finset.prod_singleton, hβ_577, hβ_1087, hβ_2311] at hbd
    exact hbd
  · norm_num

private lemma z17_force_541_or_577_j1 {q k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 10) (heq : q + 1 = 2 ^ k * 17)
    (hgt : 250 < q ∨ q = 271) (_hne541 : q ≠ 541) (_hne577 : q ≠ 577) :
    q ∈ ({271, 1087} : Finset ℕ) := by
  interval_cases k
  · omega
  · omega
  · omega
  · have hqeq : q = 271 := by omega
    simp [hqeq]
  · omega
  · have hqeq : q = 1087 := by omega
    simp [hqeq]
  · omega
  · exact (comp_not_prime (a := 19) (b := 229) (by norm_num) (by norm_num) (by omega) hq).elim
  · omega
  · exact (comp_not_prime (a := 13) (b := 1339) (by norm_num) (by norm_num) (by omega) hq).elim
private lemma z17_force_541_or_577_j2 {q k : ℕ} (_hq : q.Prime) (hq3 : q % 3 = 1)
    (hk1 : 1 ≤ k) (hkle : k ≤ 4) (heq : q + 1 = 2 ^ k * 17 ^ 2)
    (_hgt : 250 < q ∨ q = 271) (_hne541 : q ≠ 541) (hne577 : q ≠ 577) :
    q ∈ ({2311} : Finset ℕ) := by
  interval_cases k
  · exact (hne577 (by omega)).elim
  · omega
  · have hqeq : q = 2311 := by omega
    simp [hqeq]
  · omega
private lemma z17_force_541_or_577 {n q : ℕ} (ctx : CoreCtx n 17 q) (hz : Nat.Prime 17)
    (hq127 : 127 ∣ q + 1) (hq39877 : 39877 ≤ q) (hf271 : 271 ∈ ctx.P) (he541 : 541 ∉ ctx.P) (he577 : 577 ∉ ctx.P) : False := by
  have hcut : ∀ r ∈ ctx.P, r ∉ ({3, 5, 7, 13, 127, 271} : Finset ℕ) → 250 < r := fun r hr hrS =>
    lower_cutoff ctx.hP hz ctx.E (S := ({3, 5, 7, 13, 127, 271} : Finset ℕ))
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ctx.h3
        · exact ctx.h5
        · exact ctx.h7
        · exact ctx.h13
        · exact ctx.h127
        · exact hf271
      ) (by rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num) hr hrS
  let extra : List (ℕ × ℚ) := [(271, (1292 / 1287 : ℚ)), (1087, (5168 / 5163 : ℚ))]
  have hβ_271 : betaWithQ q (stdTbl extra) 271 = (1292 / 1287 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_1087 : betaWithQ q (stdTbl extra) 1087 = (5168 / 5163 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; rfl
  have hβ_2311 : betaWithQ q (stdTbl extra) 2311 = (1156 / 1155 : ℚ) := by
    unfold betaWithQ; rw [if_neg (ne_of_not_dvd127 hq127 (by norm_num))]; change (((2311 : ℕ) : ℚ) + 1) / (((2311 : ℕ) : ℚ) - 1) = _; norm_num
  refine run_kill_std (Rm := ((8 / 5 : ℚ) * (16 / 13) * 1 * (40192 / 39877)) * (2048 / 2047)) (Rz := (((((1292 / 1287 : ℚ) * (5168 / 5163 : ℚ)) * (((2 : ℚ) ^ 10 * (17 : ℚ)) / ((2 : ℚ) ^ 10 * (17 : ℚ) - 2))) * ((1156 / 1155 : ℚ) * (((2 : ℚ) ^ 4 * (17 : ℚ) ^ 2) / ((2 : ℚ) ^ 4 * (17 : ℚ) ^ 2 - 2)))) * (((17 : ℚ) ^ 3) / ((17 : ℚ) ^ 3 - 3)))) ctx hz (by norm_num) hq127 hq39877 extra ?_ ?_ ?_ ?_ ?_
  · intro kv hkv hkvP
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · norm_num
    · norm_num
  · intro p hp c hc v hmem hd hmin hBle
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 271) (z := 17) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 271 hc).1 (ctx.hP 271 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · have hpv : p = 541 := hpm.trans (by norm_num)
        subst hpv; exact (he541 hp).elim
      · exact (comp_not_prime (a := 11) (b := 197) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 13) (b := 667) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
    · have hp3 : p % 3 = 1 := ctx.hmod3 p hp (by rintro rfl; exact absurd hd (by norm_num)) (by rintro rfl; exact absurd hd (by norm_num))
      refine step_N16 (c := 1087) (z := 17) (β := betaWithQ q (stdTbl extra)) (by norm_num) (ctx.hP 1087 hc).1 (ctx.hP 1087 hc).2 (by norm_num) (by norm_num)
        (ctx.hP p hp).1 (ctx.hP p hp).2 hp3 hd hmin (hBle p hp) (by norm_num) ?_
      rintro m (rfl | rfl | rfl | ⟨rfl, hzle, hz3⟩) hpm
      · exact (comp_not_prime (a := 41) (b := 53) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 5) (b := 1739) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact (comp_not_prime (a := 7) (b := 4969) (by norm_num) (by norm_num) (eq_of_mul_eq hpm (by norm_num)) (ctx.hP p hp).1).elim
      · exact absurd hzle (by norm_num)
  · exact mersenne_std ctx hq127 extra
  · intro Sz hSzP hSzz hSz_form hSzβ
    have hgtZ : ∀ x ∈ Sz, 250 < x ∨ x = 271 := fun x hx => by
      have hxP := hSzP hx; have hxz := hSzz x hx
      by_cases hS : x ∈ ({3, 5, 7, 13, 127, 271} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · exact absurd hxz (by decide)
        · right; simp
      · exact Or.inl (hcut x hxP hS)
    have hbd := zleaf_peel_3 (z := 17) (k1 := 10) (k2 := 4) hz (by norm_num) Sz ({271, 1087} : Finset ℕ) ({2311} : Finset ℕ) (betaWithQ q (stdTbl extra)) hSzβ
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [hβ_271]; norm_num
        · rw [hβ_1087]; norm_num
      )
      (fun x hx => by rw [Finset.mem_singleton.mp hx, hβ_2311]; norm_num) hSz_form
      (fun x hx k hk1 hkle heq => z17_force_541_or_577_j1 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he541 (heq' ▸ hSzP hx)) (fun heq' => he577 (heq' ▸ hSzP hx)))
      (fun x hx k hk1 hkle heq => z17_force_541_or_577_j2 (ctx.hP x (hSzP hx)).1 (ctx.hmod3 x (hSzP hx) (by rintro rfl; exact absurd (hSzz 3 hx) (by decide)) (by rintro rfl; exact absurd (hSzz 5 hx) (by decide))) hk1 hkle heq (hgtZ x hx) (fun heq' => he541 (heq' ▸ hSzP hx)) (fun heq' => he577 (heq' ▸ hSzP hx)))
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Finset.prod_singleton, hβ_271, hβ_1087, hβ_2311] at hbd
    exact hbd
  · norm_num


-- Section 4. Auxiliary lower_kill exclusions for z = 53 and z = 17.

private lemma z53_not_6781_and_8191 {n q : ℕ} (ctx : CoreCtx n 53 q) (hz : Nat.Prime 53)
    (h211 : 211 ∈ ctx.P) (h421 : 421 ∈ ctx.P) (h3391 : 3391 ∈ ctx.P)
    (h6781 : 6781 ∈ ctx.P) (h8191 : 8191 ∈ ctx.P) : False :=
  lower_kill ctx.hP hz ctx.E (S := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 8191})
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctx.h3
      · exact ctx.h5
      · exact ctx.h7
      · exact ctx.h13
      · exact ctx.h127
      · exact h211
      · exact h421
      · exact h3391
      · exact h6781
      · exact h8191)
    (by
      rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_singleton]
      norm_num)

private lemma z17_541_577_not_1087 {n q : ℕ} (ctx : CoreCtx n 17 q) (hz : Nat.Prime 17)
    (h271 : 271 ∈ ctx.P) (h541 : 541 ∈ ctx.P) (h577 : 577 ∈ ctx.P) (h1087 : 1087 ∈ ctx.P) : False :=
  lower_kill ctx.hP hz ctx.E (S := {3, 5, 7, 13, 127, 271, 541, 577, 1087})
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctx.h3
      · exact ctx.h5
      · exact ctx.h7
      · exact ctx.h13
      · exact ctx.h127
      · exact h271
      · exact h541
      · exact h577
      · exact h1087)
    (by
      rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_singleton]
      norm_num)

private lemma z17_541_577_not_2311 {n q : ℕ} (ctx : CoreCtx n 17 q) (hz : Nat.Prime 17)
    (h271 : 271 ∈ ctx.P) (h541 : 541 ∈ ctx.P) (h577 : 577 ∈ ctx.P) (h2311 : 2311 ∈ ctx.P) : False :=
  lower_kill ctx.hP hz ctx.E (S := {3, 5, 7, 13, 127, 271, 541, 577, 2311})
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctx.h3
      · exact ctx.h5
      · exact ctx.h7
      · exact ctx.h13
      · exact ctx.h127
      · exact h271
      · exact h541
      · exact h577
      · exact h2311)
    (by
      rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_singleton]
      norm_num)

-- Section 5. Surviving reduced subgoals H1 (z = 53) and H2 (z = 17), and main reduction theorem.

/-- Remaining repeated-prime-seed branch for z = 53 with forced prime chain. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n →
    211 ∣ n → 421 ∣ n → 3391 ∣ n →
    ((6781 ∣ n ∧ ¬ 8191 ∣ n ∧ 13567 ∣ n) ∨ (8191 ∣ n ∧ ¬ 6781 ∣ n ∧ (16381 ∣ n ∨ 13567 ∣ n))) →
    ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 53 → p ∣ n → ¬ 13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 53 → q ∣ n → 127 ∣ q + 1 → 39877 ≤ q → q % 3 = 1 →
    q % 16 = 1 → q ∣ 1 + 53 ^ n.factorization 53 → padicValNat 2 n ≤ A

/-- Remaining repeated-prime-seed branch for z = 17 with forced prime chain. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n →
    271 ∣ n →
    ((541 ∣ n ∧ 577 ∣ n ∧ ¬ 1087 ∣ n ∧ ¬ 2311 ∣ n) ∨
     (541 ∣ n ∧ ¬ 577 ∣ n) ∨
     (¬ 541 ∣ n ∧ 577 ∣ n)) →
    ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → ¬ 13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 17 → q ∣ n → 127 ∣ q + 1 → 39877 ≤ q → q % 3 = 1 →
    q % 16 = 1 → q ∣ 1 + 17 ^ n.factorization 17 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau hup hn13
    q hq hqz hqn hq127 hq1777 hq3 hq16 hq39877 hqrep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzlist
  rcases hzlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- z = 11
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    exact (kill_z11 ctx hz hq127 (hq39877 (by decide))).elim
  · -- z = 13
    exact (kill_z13 hn uniq he ha hu hau hup hq hqz hqn hq127 hq1777 hqrep).elim
  · -- z = 17
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    have hq39 := hq39877 (by decide)
    have hcl1 : 271 ∣ n ∨ 577 ∣ n := by
      obtain ⟨p, hp, hpn⟩ := clauses [271, 577] (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl hpn
      · exact Or.inr hpn
    have h271P : 271 ∈ ctx.P := by
      by_contra hn271
      have h577n : 577 ∣ n := hcl1.resolve_left (fun h => hn271 (ctx.mem 271 (by norm_num) (by decide) (by decide) h))
      exact z17_force_271 ctx hz hq127 hq39 (ctx.mem 577 (by norm_num) (by decide) (by decide) h577n) hn271
    have hbranch : (541 ∣ n ∧ 577 ∣ n ∧ ¬ 1087 ∣ n ∧ ¬ 2311 ∣ n) ∨
        (541 ∣ n ∧ ¬ 577 ∣ n) ∨
        (¬ 541 ∣ n ∧ 577 ∣ n) := by
      by_cases h541n : 541 ∣ n
      · have h541P := ctx.mem 541 (by norm_num) (by decide) (by decide) h541n
        by_cases h577n : 577 ∣ n
        · have h577P := ctx.mem 577 (by norm_num) (by decide) (by decide) h577n
          refine Or.inl ⟨h541n, h577n, ?_, ?_⟩
          · intro h1087n
            exact z17_541_577_not_1087 ctx hz h271P h541P h577P (ctx.mem 1087 (by norm_num) (by decide) (by decide) h1087n)
          · intro h2311n
            exact z17_541_577_not_2311 ctx hz h271P h541P h577P (ctx.mem 2311 (by norm_num) (by decide) (by decide) h2311n)
        · exact Or.inr (Or.inl ⟨h541n, h577n⟩)
      · have hn541P : 541 ∉ ctx.P := fun h => h541n (ctx.dvd_n h)
        have h577P : 577 ∈ ctx.P := by
          by_contra hn577; exact z17_force_541_or_577 ctx hz hq127 hq39 h271P hn541P hn577
        exact Or.inr (Or.inr ⟨h541n, ctx.dvd_n h577P⟩)
    exact (hA2 n hn uniq he ha h20 (h28 (by decide)) h3 h5 h7 h13 h127 (ctx.dvd_n h271P) hbranch
      u hu hau hup (hn13 (by decide)) q hq hqz hqn hq127 hq39 hq3 hq16 hqrep).trans (le_max_right _ _)
  · -- z = 19
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [151] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z19 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 151 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 23
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [367] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z23 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 367 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 41
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [163] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z41 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 163 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 53
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    have hq39 := hq39877 (by decide)
    obtain ⟨p, hp, h211n⟩ := clauses [211] (by decide)
    rw [List.mem_singleton.mp hp] at h211n
    have h211P := ctx.mem 211 (by norm_num) (by decide) (by decide) h211n
    have h421P : 421 ∈ ctx.P := by
      by_contra hn421; exact z53_force_421 ctx hz hq127 hq39 h211P hn421
    have h3391P : 3391 ∈ ctx.P := by
      by_contra hn3391; exact z53_force_3391 ctx hz hq127 hq39 h211P h421P hn3391
    have hbranch : (6781 ∣ n ∧ ¬ 8191 ∣ n ∧ 13567 ∣ n) ∨
        (8191 ∣ n ∧ ¬ 6781 ∣ n ∧ (16381 ∣ n ∨ 13567 ∣ n)) := by
      by_cases h8191n : 8191 ∣ n
      · have h8191P := ctx.mem 8191 (by norm_num) (by decide) (by decide) h8191n
        have hn6781n : ¬ 6781 ∣ n := fun h6781n =>
          z53_not_6781_and_8191 ctx hz h211P h421P h3391P
            (ctx.mem 6781 (by norm_num) (by decide) (by decide) h6781n) h8191P
        have hn6781P : 6781 ∉ ctx.P := fun h => hn6781n (ctx.dvd_n h)
        have h16381or : 16381 ∣ n ∨ 13567 ∣ n := by
          by_contra hnone
          push Not at hnone
          exact z53_8191_force_16381_or_13567 ctx hz hq127 hq39 h211P h421P h3391P h8191P hn6781P
            (fun h => hnone.1 (ctx.dvd_n h)) (fun h => hnone.2 (ctx.dvd_n h))
        exact Or.inr ⟨h8191n, hn6781n, h16381or⟩
      · have hn8191P : 8191 ∉ ctx.P := fun h => h8191n (ctx.dvd_n h)
        have h6781P : 6781 ∈ ctx.P := by
          by_contra hn6781; exact z53_force_6781_or_8191 ctx hz hq127 hq39 h211P h421P h3391P hn6781 hn8191P
        have h13567P : 13567 ∈ ctx.P := by
          by_contra hn13567
          exact z53_no8191_force_13567 ctx hz hq127 hq39 h211P h421P h3391P h6781P hn8191P hn13567
        exact Or.inl ⟨ctx.dvd_n h6781P, h8191n, ctx.dvd_n h13567P⟩
    exact (hA1 n hn uniq he ha h20 (h28 (by decide)) h3 h5 h7 h13 h127
      h211n (ctx.dvd_n h421P) (ctx.dvd_n h3391P) hbranch
      u hu hau hup (hn13 (by decide)) q hq hqz hqn hq127 hq39 hq3 hq16 hqrep).trans (le_max_left _ _)
  · -- z = 71
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [283] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z71 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 283 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 79
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [157] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z79 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 157 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 83
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [331] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z83 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 331 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 97
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [193] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z97 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 193 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 139
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p, hp, hpn⟩ := clauses [277] (by decide)
    rw [List.mem_singleton.mp hp] at hpn
    exact (kill_z139 ctx hz hq127 (hq39877 (by decide)) (ctx.mem 277 (by norm_num) (by decide) (by decide) hpn)).elim
  · -- z = 157
    have ctx := build_core hn hz (by decide) (by decide) (by decide) uniq he ha h7 h13 h127
      hu hau hup (hn13 (by decide)) hq hqz hqn hq127 hqrep
    obtain ⟨p1, hp1, h313n⟩ := clauses [313] (by decide)
    rw [List.mem_singleton.mp hp1] at h313n
    obtain ⟨p2, hp2, h5023n⟩ := clauses [5023] (by decide)
    rw [List.mem_singleton.mp hp2] at h5023n
    exact (kill_z157 ctx hz hq127 (hq39877 (by decide))
      (ctx.mem 313 (by norm_num) (by decide) (by decide) h313n)
      (ctx.mem 5023 (by norm_num) (by decide) (by decide) h5023n)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1
