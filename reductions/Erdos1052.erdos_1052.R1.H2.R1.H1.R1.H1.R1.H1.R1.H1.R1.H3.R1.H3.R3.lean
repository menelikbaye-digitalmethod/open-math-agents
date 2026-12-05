import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3
-- Strengthens and splits H3 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- (z = 3 is the only repeated odd prime, e(3) = 5, a = padicValNat 2 n satisfies 2^33 | a).
--
-- Proved unconditionally in main:
-- 1. Kernel chain from 1 + 3^5 = 4 * 61 forces {31, 61} | n.
-- 2. Fermat-level divisor F_k = 2^(2^k) + 1 (k = v_2(a) >= 33) | 2^a + 1 satisfies F_k = 2 mod 3, forcing
--    a closed simple prime q_F | F_k with 3 | q_F + 1 and 2^34 + 1 <= q_F, consuming 1 of the
--    5 factors of 3 and leaving remaining 3-valuation budget <= 4 outside {31, 61, q_F}.
-- 3. Using t-weighted parent-tree bounds (t = 27 / 26, active 3-leaves <= 52 are {5, 11, 17, 23, 47}):
--    * 5 | n unconditionally (<= 1.8642 < 2).
--    * 7 | n unconditionally (<= 1.9074 < 2).
--    * 11 | n or 13 | n (<= 1.9223 < 2), 11 | n or 19 | n (<= 1.9133 < 2),
--      and 13 | n or 19 | n (<= 1.9338 < 2), so at least two of {11, 13, 19} divide n.
-- Splits cleanly into 3 disjoint cases: (11 | n ∧ 13 | n), (11 | n ∧ ¬ 13 | n ∧ 19 | n),
-- and (¬ 11 | n ∧ 13 | n ∧ 19 | n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child two_mul_le B_step B_anti
  B_nonneg mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3 two_pow_add_one_dvd_of_odd_mul)

-- H1: {5, 7, 11, 13, 31, 61} | n with Fermat-level prime q_F >= 2^34 + 1, 3 | q_F + 1, q_F | 2^a + 1.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- H2: {5, 7, 11, 19, 31, 61} | n and not 13 | n, with Fermat-level prime q_F.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 13 ∣ n →
    (∀ p ∈ ({5, 7, 11, 19, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- H3: {5, 7, 13, 19, 31, 61} | n and not 11 | n, with Fermat-level prime q_F.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 11 ∣ n →
    (∀ p ∈ ({5, 7, 13, 19, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. Weighted parent-tree machinery.

theorem path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL

theorem master_gen_t {m K K' r : ℕ} {N P : Finset ℕ} {t : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (ht : 1 ≤ t) (hrem : ∑ p ∈ P, padicValNat 3 (p + 1) ≤ r)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  let α : ℕ → ℚ := fun p => (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1)
  have hαpos : ∀ p ∈ P, 0 < α p := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    exact div_pos (by positivity) (pow_pos htpos _)
  have hpath := path_bound_w g α β P.card P rfl hαpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) =
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
      · rw [hsp]
        have htp : (1 : ℚ) ≤ t ^ padicValNat 3 (p + 1) := one_le_pow₀ ht
        have hbp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
          (hB p hp).2.trans (div_le_self (B_nonneg (hP p hp).1.one_lt.le) htp)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        have hstep := (mul_le_mul_of_nonneg_left hbp h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
        have hd0 : (0 : ℚ) < t ^ padicValNat 3 (g p + 1) := pow_pos htpos _
        show ((1 + 1 / ((g p : ℕ) : ℚ)) / t ^ padicValNat 3 (g p + 1)) * β p ≤
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hstep hd0.le
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hprod_t : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) * ∏ p ∈ P, α p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hne : t ^ padicValNat 3 (p + 1) ≠ 0 := (pow_pos htpos _).ne'
    simp only [α]
    field_simp
  have htr : t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) ≤ t ^ r := pow_le_pow_right₀ ht hrem
  have hαprod0 : 0 ≤ ∏ p ∈ P, α p := Finset.prod_nonneg fun p hp => (hαpos p hp).le
  have hmain_prod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
    rw [hprod_t]
    exact mul_le_mul htr hpath hαprod0 (pow_nonneg htpos.le _)
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q) :=
        mul_le_mul_of_nonneg_left hmain_prod hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
        ring

-- Section 2. Helpers, Fermat-level prime existence, and forced closed set for e = 5.

theorem strip_subset {m K K' : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (2 ^ m + 1) * (K' * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (K * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem hK_strip3 {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 * ∏ p ∈ F, p → c ∈ insert 3 F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with h3 | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
    subst heq
    exact Finset.mem_insert_self 3 F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    subst heq
    exact Finset.mem_insert_of_mem hpF

theorem v3_eq {m k r : ℕ} (hr : ¬ 3 ∣ r) (heq : m = 3 ^ k * r) : padicValNat 3 m = k := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero 3)
  rw [heq, padicValNat.mul (by positivity) hr0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hr, add_zero]

theorem one_le_v3_of_dvd {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) : 1 ≤ padicValNat 3 m := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact one_le_padicValNat_of_dvd hm.ne' h3

theorem far_step_t {c N p vc vp : ℕ} {t wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (ht : 1 ≤ t) (hvp : vp ≤ padicValNat 3 (p + 1))
    (hwp : wp ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1))
    (hbc : ((1 + 1 / (c : ℚ)) / t ^ vc) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) / t ^ vp) ≤ bc) :
    ((1 + 1 / (c : ℚ)) / t ^ vc) * wp ≤ bc := by
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have h1 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) / t ^ vp := by
    have hnum := B_anti hN hNp
    have hden : t ^ vp ≤ t ^ padicValNat 3 (p + 1) := pow_le_pow_right₀ ht hvp
    have hB0 : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := B_nonneg (by omega)
    exact (div_le_div_of_nonneg_left hB0 (pow_pos htpos _) hden).trans
      (div_le_div_of_nonneg_right hnum (pow_pos htpos _).le)
  have hcoef : (0 : ℚ) ≤ (1 + 1 / (c : ℚ)) / t ^ vc :=
    div_nonneg (by positivity) (pow_pos htpos _).le
  exact (mul_le_mul_of_nonneg_left (hwp.trans h1) hcoef).trans hbc

theorem prod_le_active {S A : Finset ℕ} {β : ℕ → ℚ}
    (hpos : ∀ q ∈ S, 0 ≤ β q)
    (hout : ∀ q ∈ S, q ∉ A → β q ≤ 1)
    (hge1 : ∀ q ∈ A, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ ∏ q ∈ A, β q := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ∈ A) β]
  have h1 : ∏ q ∈ S.filter (fun q => q ∉ A), β q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => hout q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  have h2 : ∏ q ∈ S.filter (fun q => q ∈ A), β q ≤ ∏ q ∈ A, β q := by
    have hsub : S.filter (fun q => q ∈ A) ⊆ A := fun q hq => (Finset.mem_filter.mp hq).2
    rw [← Finset.prod_sdiff hsub]
    have hsdiff : 1 ≤ ∏ q ∈ A \ S.filter (fun q => q ∈ A), β q :=
      Finset.one_le_prod fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1
    have h0 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
      Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
    nlinarith
  have h3 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  nlinarith

theorem leaf3_lt_53 {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hlt : q < 53) :
    q ∈ ({5, 11, 17, 23, 47} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega) honly
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have h3o : Odd (3 ^ j) := Odd.pow (by decide)
    rw [hk0, pow_zero, one_mul] at hkj
    rw [← hkj] at h3o
    rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    rw [hkj] at h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  have hk6 : k < 6 := by
    by_contra hge
    have h2 : 64 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hj4 : j < 4 := by
    by_contra hge
    have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h3p : 81 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ j))
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hqp hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | (decide; done) | (norm_num at hqp; done) | omega

theorem leaf3_tail_le_one {q d : ℕ} (hd : 1 ≤ d) (hqd : 2 * d + 1 ≤ q) (h3 : 3 ∣ q + 1) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1) ≤ 1 := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht1 : (1 : ℚ) ≤ ((d : ℚ) + 1) / (d : ℚ) := by
    rw [le_div_iff₀ hdq]; linarith
  have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) h3
  have htpow : ((d : ℚ) + 1) / (d : ℚ) ≤ (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ ht1 hv1
  have hB : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (((2 * d + 1 : ℕ) : ℚ) + 1) / (((2 * d + 1 : ℕ) : ℚ) - 1) :=
    B_anti (by omega) hqd
  have hB_eq : (((2 * d + 1 : ℕ) : ℚ) + 1) / (((2 * d + 1 : ℕ) : ℚ) - 1) = ((d : ℚ) + 1) / (d : ℚ) := by
    push_cast; field_simp; ring
  rw [hB_eq] at hB
  have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := B_nonneg (by omega)
  have htpos : (0 : ℚ) < ((d : ℚ) + 1) / (d : ℚ) := lt_of_lt_of_le (by norm_num) ht1
  calc (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) ^ padicValNat 3 (q + 1)
      ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) / (((d : ℚ) + 1) / (d : ℚ)) :=
        div_le_div_of_nonneg_left hB0 htpos htpow
    _ ≤ (((d : ℚ) + 1) / (d : ℚ)) / (((d : ℚ) + 1) / (d : ℚ)) :=
        div_le_div_of_nonneg_right hB htpos.le
    _ = 1 := div_self htpos.ne'

/-- Every natural number `M ≡ 2 mod 3` has a prime divisor `q ≡ 2 mod 3`. -/
theorem exists_prime_dvd_mod3_two : ∀ M : ℕ, M % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hM2 : 2 ≤ M := by omega
    by_cases hp : M.Prime
    · exact ⟨M, hp, dvd_refl M, hM⟩
    · obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 hM2 hp
      obtain ⟨b, rfl⟩ := ha
      have hb1 : 1 < b := by nlinarith
      have hbM : b < a * b := by nlinarith
      have hmul : (a % 3 * (b % 3)) % 3 = 2 := by rw [← Nat.mul_mod]; exact hM
      have ha3 : a % 3 = 2 ∨ b % 3 = 2 := by
        have htab : ∀ x y : Fin 3, (x.val * y.val) % 3 = 2 → x.val = 2 ∨ y.val = 2 := by decide
        exact htab ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ hmul
      rcases ha3 with ha2 | hb2
      · obtain ⟨q, hqp, hqa, hq2⟩ := ih a haM ha2
        exact ⟨q, hqp, hqa.trans (dvd_mul_right a b), hq2⟩
      · obtain ⟨q, hqp, hqb, hq2⟩ := ih b hbM hb2
        exact ⟨q, hqp, hqb.trans (dvd_mul_left b a), hq2⟩

/-- For `k ≥ 1`, any odd prime divisor `q` of `2^(2^k) + 1` satisfies `2^(k+1) + 1 ≤ q`. -/
theorem fermat_prime_ge {k q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ (2 ^ k) + 1) :
    2 ^ (k + 1) + 1 ≤ q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2)
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne0
  have hu_pow : u ^ (2 ^ k) = -1 := by
    apply Units.ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    have h0 : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have hneg1_ne1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h20 : (2 : ZMod q) = 0 := by linear_combination -hv
    exact h2ne0 h20
  have hu_pow2 : u ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hu_pow]; norm_num
  have hdvd_ord : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hu_pow2
  obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hj_eq : j = k + 1 := by
    by_contra hne
    have hjk : j ≤ k := by omega
    have hdvd_k : orderOf u ∣ 2 ^ k := by rw [hj]; exact pow_dvd_pow 2 hjk
    have h1 : u ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k
    rw [hu_pow] at h1
    exact hneg1_ne1 h1
  have hord : orderOf u = 2 ^ (k + 1) := by rw [hj, hj_eq]
  have hcard : 2 ^ (k + 1) ∣ Fintype.card (ZMod q)ˣ := hord ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hcard
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hle : 2 ^ (k + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hcard
  omega

/-- For `k ≥ 1`, `2^(2^k) + 1` has a prime divisor `q` with `3 ∣ q + 1` and `2^(k+1) + 1 ≤ q`. -/
theorem exists_fermat_prime_mod3 {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ^ (k + 1) + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ (2 ^ k) + 1 := by
  have hmod : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
    have heven : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [heven, pow_mul]
    have h4 : (2 ^ 2) ^ (2 ^ (k - 1)) % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Nat.add_mod, h4]
  obtain ⟨q, hqp, hqd, hq3⟩ := exists_prime_dvd_mod3_two (2 ^ (2 ^ k) + 1) hmod
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have hodd : (2 ^ (2 ^ k) + 1) % 2 = 1 := by
      have hpos : 0 < 2 ^ k := by positivity
      have h2d : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 hpos.ne'
      obtain ⟨t, ht⟩ := h2d; omega
    have hev : (2 ^ (2 ^ k) + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hqd
    omega
  refine ⟨q, hqp, hq2, fermat_prime_ge hqp hq2 hqd, Nat.dvd_of_mod_eq_zero (by omega), hqd⟩

/-- Forced closed set `{31, 61, q_F}` for `z = 3, e = 5, m % 2^(k+1) = 2^k` (`k ≥ 20`). -/
theorem forced_e5 {m k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hk : 20 ≤ k) (hmk : m % 2 ^ (k + 1) = 2 ^ k) :
    ∃ qF : ℕ, qF.Prime ∧ 2 ^ (k + 1) + 1 ≤ qF ∧ 3 ∣ qF + 1 ∧ qF ∣ 2 ^ m + 1 ∧
      let F : Finset ℕ := {31, 61, qF}
      F ⊆ P ∧
        (∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1) ∧
        (∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 4) ∧
        ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ) ≤
          (244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨F1, F2, F3, F4, -, -, F7, F8⟩ := facts hP hK E
  have h61 : 61 ∈ P := F7 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h61cl : ∀ p ∈ P, ¬ 61 ∣ p + 1 := F8 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h31 : 31 ∈ P := F1 31 (by norm_num) (by norm_num) (by decide) 61 h61 (by norm_num)
  have h31u : ∀ p ∈ P, 31 ∣ p + 1 → p = 61 := fun p hp hd =>
    F3 31 (by norm_num) (by norm_num) (by decide) p hp 61 h61 hd (by norm_num)
  have hFk_dvd : 2 ^ (2 ^ k) + 1 ∣ 2 ^ m + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ, mul_comm]]
    exact hmk
  obtain ⟨qF, hqFp, hqF2, hqFge, hqF3, hqFd0⟩ := exists_fermat_prime_mod3 (by omega : 1 ≤ k)
  have hqFd : qF ∣ 2 ^ m + 1 := hqFd0.trans hFk_dvd
  have hqFbig : 2097153 ≤ qF := by
    have hpow : 2 ^ 21 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow; omega
  have hqFne3 : qF ≠ 3 := by omega
  have hqFP : qF ∈ P := F2 qF hqFp hqF2 (by simp [hqFne3]) hqFd
  have hqFcl : ∀ p ∈ P, ¬ qF ∣ p + 1 := F4 qF hqFp hqF2 (by simp [hqFne3]) hqFd
  refine ⟨qF, hqFp, hqFge, hqF3, hqFd, ?_⟩
  dsimp only
  set F : Finset ℕ := {31, 61, qF}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨hFP, ?_, ?_, ?_⟩
  · intro q hq c hc hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc hqF
    rcases hc with rfl | rfl | rfl
    · exact hqF (by simp [h31u q hqP hd])
    · exact h61cl q hqP hd
    · exact hqFcl q hqP hd
  · by_contra hgt
    have h3F : 3 ∣ ∏ p ∈ F, (p + 1) :=
      hqF3.trans (Finset.dvd_prod_of_mem (fun p => p + 1) (by simp [F]))
    have h3PF : 3 ^ (∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣ ∏ p ∈ P \ F, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    have hmul : 3 ^ (1 + ∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← Finset.prod_sdiff hFP, pow_add, pow_one, mul_comm]
      exact mul_dvd_mul h3PF h3F
    have h6 : 3 ^ 6 ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) :=
      ((pow_dvd_pow 3 (by omega : 6 ≤ 1 + ∑ p ∈ P \ F, padicValNat 3 (p + 1))).trans hmul).mul_left _
    exact budget_kernel3 hP h3P E (Finset.Subset.refl P) h6
  · have h31_61 : (31 : ℕ) ≠ 61 := by norm_num
    have h31_q : (31 : ℕ) ≠ qF := by omega
    have h61_q : (61 : ℕ) ≠ qF := by omega
    have hnum : (1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) = 244 * 32 * 62 * (qF + 1) := by
      have hp1 : ∏ p ∈ F, (p + 1) = (31 + 1) * ((61 + 1) * (qF + 1)) := by
        simp [F, h31_61, h31_q, h61_q]
      rw [hp1]; ring
    have hden : 3 ^ 5 * ∏ p ∈ F, p = 243 * 31 * 61 * qF := by
      have hp2 : ∏ p ∈ F, p = 31 * (61 * qF) := by
        simp [F, h31_61, h31_q, h61_q]
      rw [hp2]; ring
    rw [hnum, hden]
    have hq_rat : ((qF : ℚ) + 1) / (qF : ℚ) ≤ 2097154 / 2097153 := by
      have hq0 : (0 : ℚ) < qF := by exact_mod_cast (by omega : 0 < qF)
      have hqle : (2097153 : ℚ) ≤ qF := by exact_mod_cast hqFbig
      rw [div_le_div_iff₀ hq0 (by norm_num)]
      linarith
    have hsplit : ((244 * 32 * 62 * (qF + 1) : ℕ) : ℚ) / ((243 * 31 * 61 * qF : ℕ) : ℚ) =
        (244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (((qF : ℚ) + 1) / (qF : ℚ)) := by
      push_cast; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hq_rat (by norm_num)

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 2 ^ 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

-- Section 3. Kept-parent lemmas for e = 5 (t = 27 / 26).

theorem nx5_e5 {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1) : p = 19 ∨ 29 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx5_no19_e5 {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) (hd : 5 ∣ p + 1) :
    p = 29 ∨ p = 59 ∨ 79 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx7_e5 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) : p = 13 ∨ 41 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx7_no13_e5 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1) :
    p = 41 ∨ 83 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 12 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx11_e5 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 43 ∨ 131 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 12 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide))

theorem nx13_e5 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx17_e5 {p : ℕ} (hp : p.Prime) (hd : 17 ∣ p + 1) : 67 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 4 := by omega
  obtain rfl : p = 17 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx19_e5 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) : p = 37 ∨ 113 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx23_e5 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 137 ∨ 367 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide))

theorem nx37_e5 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) : p = 73 ∨ 221 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx43_e5 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1) : 257 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 43 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx73_e5 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) : 145 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 2 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx137_e5 {p : ℕ} (hp : p.Prime) (hd : 137 ∣ p + 1) : 547 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 4 := by omega
  obtain rfl : p = 137 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

-- Section 4. Unified e = 5 tree-bound killer parameterized by exclusion flags.

/-- Unified `t = 27 / 26` bound on `P \ F` (`F = {31, 61, qF}`, `rem_v3 ≤ 4`),
simultaneously proving `5 ∈ P`, `7 ∈ P`, and that at least two of `{11, 13, 19}` lie in `P`. -/
theorem e5_forced_primes {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hm20 : 2 ^ 20 ≤ m)
    (hFP : F ⊆ P) (h31F : 31 ∈ F) (h5F : 5 ∉ F) (h7F : 7 ∉ F) (h11F : 11 ∉ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hrem : ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 4)
    (hKK : ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) :
    5 ∈ P ∧ 7 ∈ P ∧ ((11 ∈ P ∧ 13 ∈ P) ∨ (11 ∈ P ∧ 19 ∈ P) ∨ (13 ∈ P ∧ 19 ∈ P)) := by
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let t : ℚ := 27 / 26
  have hv5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv7 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv11 : padicValNat 3 12 = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv13 : padicValNat 3 14 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv17 : padicValNat 3 18 = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv19 : padicValNat 3 20 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv37 : padicValNat 3 38 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv73 : padicValNat 3 74 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv137 : padicValNat 3 138 = 1 := v3_eq (r := 46) (by decide) (by norm_num)
  classical
  -- Helper: run master_gen_t with explicit weights for {5, 7, 11, 17, 23} and optional exclusion of 5, 7, 11, 13, 19.
  have run_kill : ∀ (no5 no7 no11 no13 no19 : Prop),
      (no5 → 5 ∉ P) → (no7 → 7 ∉ P) → (no11 → 11 ∉ P) → (no13 → 13 ∉ P) → (no19 → 19 ∉ P) →
      ∀ (w5 w7 w11 : ℚ),
      (¬ no5 → w5 = if no19 then (6 / 5 / t) * (30 / 28 / t)
         else (6 / 5 / t) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (146 / 144))))) →
      (no5 → w5 = 1) →
      (¬ no7 → w7 = if no13 then (8 / 7) * (84 / 82)
         else (8 / 7) * ((14 / 13) * (104 / 102))) →
      (no7 → w7 = 1) →
      (¬ no11 → w11 = (12 / 11 / t) * ((44 / 43) * (258 / 256))) →
      (no11 → w11 = 1) →
      (1 + 1 / (2 : ℚ) ^ 20) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153) * t ^ 4) *
        ((w7 * ((64 / 63) * (2048 / 2047))) *
          (w5 * (w11 * (((18 / 17 / t ^ 2) * (68 / 66)) *
            (((24 / 23 / t) * (368 / 366)) * (48 / 46 / t)))))) < 2 →
      False := by
    intro no5 no7 no11 no13 no19 hno5 hno7 hno11 hno13 hno19 w5 w7 w11 hw5 hw5_1 hw7 hw7_1 hw11 hw11_1 hnum
    classical
    let b73 : ℚ := (74 / 73) * (146 / 144)
    let b37 : ℚ := (38 / 37) * b73
    let b19 : ℚ := (20 / 19) * b37
    let b5 : ℚ := if no19 then (6 / 5 / t) * (30 / 28 / t) else (6 / 5 / t) * b19
    let b13 : ℚ := (14 / 13) * (104 / 102)
    let b7 : ℚ := if no13 then (8 / 7) * (84 / 82) else (8 / 7) * b13
    let b43 : ℚ := (44 / 43) * (258 / 256)
    let b11 : ℚ := (12 / 11 / t) * b43
    let b17 : ℚ := (18 / 17 / t ^ 2) * (68 / 66)
    let b137 : ℚ := (138 / 137 / t) * (548 / 546)
    let b23 : ℚ := (24 / 23 / t) * (368 / 366)
    let β : ℕ → ℚ := fun x =>
      if x = 5 then b5
      else if x = 19 then b19
      else if x = 37 then b37
      else if x = 73 then b73
      else if x = 7 then b7
      else if x = 13 then b13
      else if x = 11 then b11
      else if x = 43 then b43
      else if x = 17 then b17
      else if x = 23 then b23
      else if x = 137 then b137
      else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
    have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
        β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
      intro p hp
      by_cases e5 : p = 5
      · subst e5; simp only [β, if_pos rfl, show 5 + 1 = 6 by norm_num, hv5]
        by_cases h19c : no19 <;> simp only [b5, if_pos, if_neg, h19c] <;> norm_num [b19, b37, b73, t]
      by_cases e19 : p = 19; · subst e19; simp only [β, if_neg e5, if_pos rfl, show 19 + 1 = 20 by norm_num, hv19]; norm_num [b19, b37, b73, t]
      by_cases e37 : p = 37; · subst e37; simp only [β, if_neg e5, if_neg e19, if_pos rfl, show 37 + 1 = 38 by norm_num, hv37]; norm_num [b37, b73, t]
      by_cases e73 : p = 73; · subst e73; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_pos rfl, show 73 + 1 = 74 by norm_num, hv73]; norm_num [b73, t]
      by_cases e7 : p = 7
      · subst e7; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_pos rfl, show 7 + 1 = 8 by norm_num, hv7]
        by_cases h13c : no13 <;> simp only [b7, if_pos, if_neg, h13c] <;> norm_num [b13, t]
      by_cases e13 : p = 13; · subst e13; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_pos rfl, show 13 + 1 = 14 by norm_num, hv13]; norm_num [b13, t]
      by_cases e11 : p = 11; · subst e11; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_pos rfl, show 11 + 1 = 12 by norm_num, hv11]; norm_num [b11, b43, t]
      by_cases e43 : p = 43; · subst e43; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e11, if_pos rfl, show 43 + 1 = 44 by norm_num, hv43]; norm_num [b43, t]
      by_cases e17 : p = 17; · subst e17; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e11, if_neg e43, if_pos rfl, show 17 + 1 = 18 by norm_num, hv17]; norm_num [b17, t]
      by_cases e23 : p = 23; · subst e23; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e11, if_neg e43, if_neg e17, if_pos rfl, show 23 + 1 = 24 by norm_num, hv23]; norm_num [b23, t]
      by_cases e137 : p = 137; · subst e137; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e11, if_neg e43, if_neg e17, if_neg e23, if_pos rfl, show 137 + 1 = 138 by norm_num, hv137]; norm_num [b137, t]
      simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13,
        if_neg e11, if_neg e43, if_neg e17, if_neg e23, if_neg e137]
      refine ⟨div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num [t]) _), le_refl _⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
      have h0 : (0 : ℚ) < p := by linarith
      have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      rw [one_add_div h0.ne', div_le_div_iff₀ h0 h1]
      nlinarith
    have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
        β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
        ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
      intro p hp c hc hd hmin hne
      have hpp := (hP' p hp).1
      have hwp := (hBd p hp).2
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hcases : c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 7 ∨ c = 13 ∨
          c = 11 ∨ c = 43 ∨ c = 17 ∨ c = 23 ∨ c = 137 := by
        by_contra hcon; push Not at hcon
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hcon
        exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
          if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11])
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show 5 + 1 = 6 by norm_num, hv5, show β 5 = b5 by simp [β]]
        by_cases h19c : no19
        · rw [show b5 = (6 / 5 / t) * (30 / 28 / t) by simp [b5, h19c]]
          rcases nx5_no19_e5 hpp (fun he => hno19 h19c (he ▸ hpP)) hd with rfl | rfl | hfar
          · exact far_step_t (c := 5) (N := 29) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
              (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [t])
          · exact far_step_t (c := 5) (N := 59) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
              (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [t])
          · exact far_step_t (c := 5) (N := 79) (vc := 1) (vp := 0) (by norm_num) hfar
              (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
        · rw [show b5 = (6 / 5 / t) * b19 by simp [b5, h19c]]
          rcases nx5_e5 hpp hd with rfl | hfar
          · rw [show β 19 = b19 by simp [β]]; norm_num [b19, b37, b73, t]
          · exact far_step_t (c := 5) (N := 29) (vc := 1) (vp := 0) (by norm_num) hfar
              (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b19, b37, b73, t])
      · rw [show 19 + 1 = 20 by norm_num, hv19, show β 19 = b19 by simp [β]]
        rcases nx19_e5 hpp hd with rfl | hfar
        · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73, t]
        · exact far_step_t (c := 19) (N := 113) (vc := 0) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b19, b37, b73, t])
      · rw [show 37 + 1 = 38 by norm_num, hv37, show β 37 = b37 by simp [β]]
        rcases nx37_e5 hpp hd with rfl | hfar
        · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73, t]
        · exact far_step_t (c := 37) (N := 221) (vc := 0) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b37, b73, t])
      · rw [show 73 + 1 = 74 by norm_num, hv73, show β 73 = b73 by simp [β]]
        exact far_step_t (c := 73) (N := 145) (vc := 0) (vp := 0) (by norm_num) (nx73_e5 hpp hd)
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b73, t])
      · rw [show 7 + 1 = 8 by norm_num, hv7, show β 7 = b7 by simp [β]]
        by_cases h13c : no13
        · rw [show b7 = (8 / 7) * (84 / 82) by simp [b7, h13c]]
          rcases nx7_no13_e5 hpp (fun he => hno13 h13c (he ▸ hpP)) hd with rfl | hfar
          · exact far_step_t (c := 7) (N := 41) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
              (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [t])
          · exact far_step_t (c := 7) (N := 83) (vc := 0) (vp := 0) (by norm_num) hfar
              (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
        · rw [show b7 = (8 / 7) * b13 by simp [b7, h13c]]
          rcases nx7_e5 hpp hd with rfl | hfar
          · rw [show β 13 = b13 by simp [β]]; norm_num [b13, t]
          · exact far_step_t (c := 7) (N := 41) (vc := 0) (vp := 0) (by norm_num) hfar
              (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b13, t])
      · rw [show 13 + 1 = 14 by norm_num, hv13, show β 13 = b13 by simp [β]]
        exact far_step_t (c := 13) (N := 103) (vc := 0) (vp := 0) (by norm_num) (nx13_e5 hpp hd)
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b13, t])
      · rw [show 11 + 1 = 12 by norm_num, hv11, show β 11 = b11 by simp [β]]
        have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
          have := hmin 5 Nat.prime_five (by norm_num) (by simp [h5F]) h5d; omega
        rcases nx11_e5 hpp hd h5n' with rfl | hfar
        · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43, t]
        · exact far_step_t (c := 11) (N := 131) (vc := 1) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b11, b43, t])
      · rw [show 43 + 1 = 44 by norm_num, hv43, show β 43 = b43 by simp [β]]
        exact far_step_t (c := 43) (N := 257) (vc := 0) (vp := 0) (by norm_num) (nx43_e5 hpp hd)
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b43, t])
      · rw [show 17 + 1 = 18 by norm_num, hv17, show β 17 = b17 by simp [β]]
        exact far_step_t (c := 17) (N := 67) (vc := 2) (vp := 0) (by norm_num) (nx17_e5 hpp hd)
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b17, t])
      · rw [show 23 + 1 = 24 by norm_num, hv23, show β 23 = b23 by simp [β]]
        have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
          have := hmin 5 Nat.prime_five (by norm_num) (by simp [h5F]) h5d; omega
        rcases nx23_e5 hpp hd h5n' with rfl | hfar
        · rw [show β 137 = b137 by simp [β]]; norm_num [b23, b137, t]
        · exact far_step_t (c := 23) (N := 367) (vc := 1) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b23, t])
      · rw [show 137 + 1 = 138 by norm_num, hv137, show β 137 = b137 by simp [β]]
        exact far_step_t (c := 137) (N := 547) (vc := 1) (vp := 0) (by norm_num) (nx137_e5 hpp hd)
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b137, t])
    obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
      (t := t) (by norm_num [t]) hrem β hBd h4β
    have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
      intro q hq c hc h2 hd
      rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
      · rfl
      · exact absurd hd (hFcl q (hLP' hq) c hcF)
    have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
      lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
    have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ w7 * ((64 / 63) * (2048 / 2047)) := by
      let β' : ℕ → ℚ := fun x =>
        if x = 3 ∨ x = 31 then 1
        else if x = 7 then w7
        else β x
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxL := (Finset.mem_filter.mp hx).1
        have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
        have hx31 : x ≠ 31 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (he ▸ h31F)
        by_cases hx7 : x = 7
        · subst hx7
          have hn7 : ¬ no7 := fun h => hno7 h (Finset.mem_sdiff.mp (hLP' hxL)).1
          have hw7_eq : w7 = b7 := by rw [hw7 hn7]
          simp [β', β, hw7_eq]
        · simp [β', hx3, hx31, hx7]
      rw [hEq]
      have hw7_bd : 0 < w7 ∧ w7 ≤ ((7 : ℚ) + 1) / (7 - 1) := by
        by_cases h7c : no7
        · rw [hw7_1 h7c]; norm_num
        · rw [hw7 h7c]; by_cases h13c : no13 <;> simp only [if_pos, if_neg, h13c] <;> norm_num [b13]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
        (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
          have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
          have hx31 : x ≠ 31 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (he ▸ h31F)
          by_cases hx7 : x = 7
          · subst hx7; simp only [β', if_neg (by decide : ¬ (7 = 3 ∨ 7 = 31)), if_pos rfl]; exact hw7_bd
          · have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
            simp only [β', if_neg (show ¬ (x = 3 ∨ x = 31) by rintro (rfl | rfl) <;> contradiction), if_neg hx7]
            exact ⟨hpos x hxL, by simpa [hv0] using (hBd x (hLP' hxL)).2⟩)
        (by
          have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
          simp only [β', β, if_pos, if_neg, show 127 + 1 = 128 by norm_num, hv127]
          refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
          by_cases h7c : no7
          · rw [hw7_1 h7c]; norm_num
          · rw [hw7 h7c]; by_cases h13c : no13 <;> simp only [if_pos, if_neg, h13c] <;> norm_num [b13])
      have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      have hβ'127 : β' 127 = 64 / 63 := by
        simp only [β', β, show 127 + 1 = 128 by norm_num, hv127]; norm_num
      have hβ'3 : β' 3 = 1 := by simp [β']
      have hβ'31 : β' 31 = 1 := by simp [β']
      have hβ'7 : β' 7 = w7 := by simp [β']
      rw [hβ'3, hβ'7, hβ'31, hβ'127] at h
      linarith
    set A : Finset ℕ := {5, 11, 17, 23, 47}
    let βZ : ℕ → ℚ := fun x =>
      if x = 5 then w5
      else if x = 11 then w11
      else β x
    have hZ_eq : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), βZ x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxL := (Finset.mem_filter.mp hx).1
      by_cases hx5 : x = 5
      · subst hx5
        have hn5 : ¬ no5 := fun h => hno5 h (Finset.mem_sdiff.mp (hLP' hxL)).1
        have hw5_eq : w5 = b5 := by rw [hw5 hn5]
        simp [βZ, β, hw5_eq]
      by_cases hx11 : x = 11
      · subst hx11
        have hn11 : ¬ no11 := fun h => hno11 h (Finset.mem_sdiff.mp (hLP' hxL)).1
        have hw11_eq : w11 = b11 := by rw [hw11 hn11]
        simp [βZ, β, hw11_eq]
      simp [βZ, hx5, hx11]
    have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤
        w5 * (w11 * (b17 * (b23 * (48 / 46 / t)))) := by
      rw [hZ_eq]
      have hleA : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), βZ x ≤ ∏ x ∈ A, βZ x := by
        refine prod_le_active ?_ ?_ ?_
        · intro q hq
          have hqL := (Finset.mem_filter.mp hq).1
          have heq' : βZ q = β q := by
            by_cases hq5 : q = 5
            · subst hq5; have hn5 : ¬ no5 := fun h => hno5 h (Finset.mem_sdiff.mp (hLP' hqL)).1
              have hw5_eq : w5 = b5 := by rw [hw5 hn5]
              simp [βZ, β, hw5_eq]
            by_cases hq11 : q = 11
            · subst hq11; have hn11 : ¬ no11 := fun h => hno11 h (Finset.mem_sdiff.mp (hLP' hqL)).1
              have hw11_eq : w11 = b11 := by rw [hw11 hn11]
              simp [βZ, β, hw11_eq]
            simp [βZ, hq5, hq11]
          rw [heq']; exact (hpos q hqL).le
        · intro q hq hqA
          obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
          have hq5 : q ≠ 5 := fun he => hqA (by simp [A, he])
          have hq11 : q ≠ 11 := fun he => hqA (by simp [A, he])
          simp only [βZ, if_neg hq5, if_neg hq11]
          have hge : 53 ≤ q := by
            by_contra hlt
            exact hqA (leaf3_lt_53 (hP' q (hLP' hqL)).1 (hP' q (hLP' hqL)).2 h3q (hleaf3 q hqL) (by omega))
          exact (hBd q (hLP' hqL)).2.trans (by
            simpa [t, show ((26 : ℚ) + 1) / 26 = 27 / 26 by norm_num] using
              leaf3_tail_le_one (d := 26) (by norm_num) hge h3q)
        · intro q hqA
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl | rfl | rfl | rfl
          · rw [show βZ 5 = w5 by simp [βZ]]
            by_cases h5c : no5
            · rw [hw5_1 h5c]
            · rw [hw5 h5c]; by_cases h19c : no19 <;> simp only [if_pos, if_neg, h19c] <;> norm_num [t]
          · rw [show βZ 11 = w11 by simp [βZ]]
            by_cases h11c : no11
            · rw [hw11_1 h11c]
            · rw [hw11 h11c]; norm_num [t]
          · simp only [βZ, β]; norm_num [b17, t]
          · simp only [βZ, β]; norm_num [b23, t]
          · simp only [βZ, β, show 47 + 1 = 48 by norm_num, hv47]; norm_num [t]
      have hexp : ∏ x ∈ A, βZ x = w5 * (w11 * (b17 * (b23 * (48 / 46 / t)))) := by
        have h1 : ∏ x ∈ A, βZ x = βZ 5 * (βZ 11 * (βZ 17 * (βZ 23 * βZ 47))) := by simp [A]
        rw [h1]
        simp only [βZ, β, show 47 + 1 = 48 by norm_num, hv47]
        norm_num [t]
      exact hleA.trans (le_of_eq hexp)
    have hX : ∏ x ∈ L, β x ≤ (w7 * ((64 / 63) * (2048 / 2047))) *
        (w5 * (w11 * (b17 * (b23 * (48 / 46 / t))))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
      have hw7_0 : 0 ≤ w7 * ((64 / 63) * (2048 / 2047)) := by
        by_cases h7c : no7
        · rw [hw7_1 h7c]; norm_num
        · rw [hw7 h7c]; by_cases h13c : no13 <;> simp only [if_pos, if_neg, h13c] <;> norm_num
      exact mul_le_mul hM hZ
        (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hw7_0
    have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
        ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) * t ^ 4 * ∏ q ∈ L, β q := by
      have hprod_nonneg : 0 ≤ t ^ 4 * ∏ q ∈ L, β q :=
        mul_nonneg (by norm_num [t]) (Finset.prod_nonneg fun x hx => (hpos x hx).le)
      have hmul1 : (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
          ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
          (1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) :=
        mul_le_mul_of_nonneg_left hKK (by positivity)
      calc (2 : ℚ)
          ≤ (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
        _ = ((1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ))) * (t ^ 4 * ∏ q ∈ L, β q) := by ring
        _ ≤ ((1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153))) *
              (t ^ 4 * ∏ q ∈ L, β q) := mul_le_mul_of_nonneg_right hmul1 hprod_nonneg
        _ = (1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) *
              t ^ 4 * ∏ q ∈ L, β q := by ring
    have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
        ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153) * t ^ 4) *
        ((w7 * ((64 / 63) * (2048 / 2047))) * (w5 * (w11 * (b17 * (b23 * (48 / 46 / t)))))) := by
      have h1 := hmain1.trans (mul_le_mul_of_nonneg_left hX (by norm_num [t]; positivity))
      exact h1.trans (le_of_eq (by ring))
    have hR0 : 0 ≤ (w7 * ((64 / 63) * (2048 / 2047))) *
        (w5 * (w11 * (b17 * (b23 * (48 / 46 / t))))) := by
      have hw7_0 : 0 ≤ w7 := by
        by_cases h7c : no7
        · rw [hw7_1 h7c]; norm_num
        · rw [hw7 h7c]; by_cases h13c : no13 <;> simp only [if_pos, if_neg, h13c] <;> norm_num
      have hw5_0 : 0 ≤ w5 := by
        by_cases h5c : no5
        · rw [hw5_1 h5c]; norm_num
        · rw [hw5 h5c]; by_cases h19c : no19 <;> simp only [if_pos, if_neg, h19c] <;> norm_num [t]
      have hw11_0 : 0 ≤ w11 := by
        by_cases h11c : no11
        · rw [hw11_1 h11c]; norm_num
        · rw [hw11 h11c]; norm_num [t]
      have hb_0 : 0 ≤ b17 * (b23 * (48 / 46 / t)) := by norm_num [b17, b23, t]
      positivity
    exact close_20 hm20 hmain2 (by norm_num [t]) hR0 hnum
  have h5P : 5 ∈ P := by
    by_contra h5n
    exact run_kill True False False False False (fun _ => h5n) False.elim False.elim False.elim False.elim
      1 ((8 / 7) * ((14 / 13) * (104 / 102))) ((12 / 11 / t) * ((44 / 43) * (258 / 256)))
      (fun h => absurd trivial h) (fun _ => rfl) (fun _ => by simp) False.elim
      (fun _ => rfl) False.elim (by norm_num [t])
  have h7P : 7 ∈ P := by
    by_contra h7n
    exact run_kill False True False False False False.elim (fun _ => h7n) False.elim False.elim False.elim
      ((6 / 5 / t) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (146 / 144))))) 1
      ((12 / 11 / t) * ((44 / 43) * (258 / 256)))
      (fun _ => by simp) False.elim (fun h => absurd trivial h) (fun _ => rfl)
      (fun _ => rfl) False.elim (by norm_num [t])
  have h11_13 : 11 ∈ P ∨ 13 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h11n, h13n⟩ := h
    exact run_kill False False True True False False.elim False.elim (fun _ => h11n) (fun _ => h13n) False.elim
      ((6 / 5 / t) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (146 / 144)))))
      ((8 / 7) * (84 / 82)) 1
      (fun _ => by simp) False.elim (fun _ => by simp) False.elim
      (fun h => absurd trivial h) (fun _ => rfl) (by norm_num [t])
  have h11_19 : 11 ∈ P ∨ 19 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h11n, h19n⟩ := h
    exact run_kill False False True False True False.elim False.elim (fun _ => h11n) False.elim (fun _ => h19n)
      ((6 / 5 / t) * (30 / 28 / t))
      ((8 / 7) * ((14 / 13) * (104 / 102))) 1
      (fun _ => by simp) False.elim (fun _ => by simp) False.elim
      (fun h => absurd trivial h) (fun _ => rfl) (by norm_num [t])
  have h13_19 : 13 ∈ P ∨ 19 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h13n, h19n⟩ := h
    exact run_kill False False False True True False.elim False.elim False.elim (fun _ => h13n) (fun _ => h19n)
      ((6 / 5 / t) * (30 / 28 / t))
      ((8 / 7) * (84 / 82))
      ((12 / 11 / t) * ((44 / 43) * (258 / 256)))
      (fun _ => by simp) False.elim (fun _ => by simp) False.elim
      (fun _ => rfl) False.elim (by norm_num [t])
  refine ⟨h5P, h7P, ?_⟩
  rcases h11_13 with h11P | h13P
  · by_cases h13P : 13 ∈ P
    · exact Or.inl ⟨h11P, h13P⟩
    · exact Or.inr (Or.inl ⟨h11P, h13_19.resolve_left h13P⟩)
  · by_cases h11P : 11 ∈ P
    · exact Or.inl ⟨h11P, h13P⟩
    · exact Or.inr (Or.inr ⟨h13P, h11_19.resolve_left h11P⟩)

-- Section 5. The step.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hiff he hd33 => ?_⟩
  by_cases hm0 : padicValNat 2 n = 0
  · rw [hm0]; exact Nat.zero_le _
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  rw [he, hfa] at E
  obtain ⟨k, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hk33 : 33 ≤ k := by
    have hcop : Nat.Coprime (2 ^ 33) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by rcases hu with ⟨v, rfl⟩; omega)).pow_left 33
    have hd2k : 2 ^ 33 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right (hmu ▸ hd33)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd2k
  have hmod : padicValNat 2 n % 2 ^ (k + 1) = 2 ^ k := by
    obtain ⟨v, rfl⟩ := hu
    rw [hmu, pow_succ, Nat.mul_mod_mul_left]
    simp
  have hm20 : 2 ^ 20 ≤ padicValNat 2 n := by
    have hle : 2 ^ 33 ≤ padicValNat 2 n := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd33
    have hpow : 2 ^ 20 ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  obtain ⟨qF, hqFp, hqFge0, hqF3, hqFd, hFP, hFcl, hrem, hKK⟩ :=
    forced_e5 hP h3P E (k := k) (by omega) hmod
  have hqFge : 2 ^ 34 + 1 ≤ qF := by
    have hpow : 2 ^ 34 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set F : Finset ℕ := {31, 61, qF}
  have hqFbig : 2097153 ≤ qF := by norm_num at hqFge; omega
  have h5F : 5 ∉ F := by simp [F]; omega
  have h7F : 7 ∉ F := by simp [F]; omega
  have h11F : 11 ∉ F := by simp [F]; omega
  obtain ⟨h5P, h7P, hpair⟩ := e5_forced_primes hP h3P E hm20 hFP (by simp [F]) h5F h7F h11F hFcl hrem hKK
  have hmem_dvd : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h31P : 31 ∈ P := hFP (by simp [F])
  have h61P : 61 ∈ P := hFP (by simp [F])
  have hqFP : qF ∈ P := hFP (by simp [F])
  have hqFex : ∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n :=
    ⟨qF, hqFp, hqFge, hqF3, hqFd, hmem_dvd qF hqFP⟩
  by_cases h11n : 11 ∣ n
  · by_cases h13n : 13 ∣ n
    · have hdiv : ∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem_dvd 5 h5P
        · exact hmem_dvd 7 h7P
        · exact h11n
        · exact h13n
        · exact hmem_dvd 31 h31P
        · exact hmem_dvd 61 h61P
      exact (h1 n h hiff he hd33 hdiv hqFex).trans (le_max_left _ _)
    · have h19P : 19 ∈ P := by
        rcases hpair with ⟨_, h13P⟩ | ⟨_, h19P⟩ | ⟨h13P, _⟩
        · exact absurd (hmem_dvd 13 h13P) h13n
        · exact h19P
        · exact absurd (hmem_dvd 13 h13P) h13n
      have hdiv : ∀ p ∈ ({5, 7, 11, 19, 31, 61} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem_dvd 5 h5P
        · exact hmem_dvd 7 h7P
        · exact h11n
        · exact hmem_dvd 19 h19P
        · exact hmem_dvd 31 h31P
        · exact hmem_dvd 61 h61P
      exact (h2 n h hiff he hd33 h13n hdiv hqFex).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h13_19 : 13 ∈ P ∧ 19 ∈ P := by
      rcases hpair with ⟨h11P, _⟩ | ⟨h11P, _⟩ | hok
      · exact absurd (hmem_dvd 11 h11P) h11n
      · exact absurd (hmem_dvd 11 h11P) h11n
      · exact hok
    have hdiv : ∀ p ∈ ({5, 7, 13, 19, 31, 61} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_dvd 5 h5P
      · exact hmem_dvd 7 h7P
      · exact hmem_dvd 13 h13_19.1
      · exact hmem_dvd 19 h13_19.2
      · exact hmem_dvd 31 h31P
      · exact hmem_dvd 61 h61P
    exact (h3 n h hiff he hd33 h11n hdiv hqFex).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3
