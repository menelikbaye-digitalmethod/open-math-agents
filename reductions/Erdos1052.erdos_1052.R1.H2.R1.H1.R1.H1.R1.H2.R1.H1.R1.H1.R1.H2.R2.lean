import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2
-- Strengthens and splits H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- (z = 3 is the only repeated odd prime, e(3) = 11, a = padicValNat 2 n odd, a >= 262,
-- none of 3, 5, 7, 11, 13 divides a, prime sieve up to 991).
--
-- Proved unconditionally in main:
-- 1. Every prime divisor q of a satisfies 409 <= q (hence 409 <= a).
-- 2. The 6 kernel-chain primes {7, 17, 67, 83, 331, 661} all divide n and form a closed
--    subset of exact base ratio 8192 / 6561, leaving a remaining 3-valuation budget <= 7.
-- 3. Using a t-weighted parent-tree bound (master_gen_t):
--    * 5 | n unconditionally (t = 101/100, unsharpened bound <= 1.9566 < 2).
--    * 11 | n unconditionally (t = 111/110, sharpened bound <= 1.9599 < 2).
--    * 19 | n or 23 | n unconditionally (t = 111/110, sharpened bound <= 1.9705 < 2).
-- 4. Applying odd_ledger with {5, 11, 17, 83} (and {5, 11, 17, 23, 83} when 23 | n)
--    tightens the number of prime divisors p = 2 mod 3 of a from <= 7 to <= 5 (H1) and <= 4 (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child two_mul_le B_step B_anti
  B_nonneg mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 (odd_ledger)

-- H1: 19 | n, with forced simple primes {5, 7, 11, 17, 19, 67, 83, 331, 661},
-- every prime divisor of a >= 409, and at most 5 primes p = 2 mod 3 dividing a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    409 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 5) →
    (∀ d ∈ ({269, 271, 311, 313, 347, 353, 383, 401, 431, 439, 443, 457, 461, 463, 467, 479, 487, 491, 499, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709, 719, 727, 733, 743, 757, 761, 769, 773, 787, 797, 809, 821, 823, 829, 839, 857, 859, 877, 881, 887, 907, 919, 929, 941, 947, 967, 971, 991} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n → ¬ 13 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 19, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

-- H2: not 19 | n and 23 | n, with forced simple primes {5, 7, 11, 17, 23, 67, 83, 331, 661},
-- every prime divisor of a >= 409, and at most 4 primes p = 2 mod 3 dividing a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    409 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (∀ d ∈ ({269, 271, 311, 313, 347, 353, 383, 401, 431, 439, 443, 457, 461, 463, 467, 479, 487, 491, 499, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709, 719, 727, 733, 743, 757, 761, 769, 773, 787, 797, 809, 821, 823, 829, 839, 857, 859, 877, 881, 887, 907, 919, 929, 941, 947, 967, 971, 991} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n → ¬ 13 ∣ padicValNat 2 n →
    ¬ 19 ∣ n →
    (∀ p ∈ ({5, 7, 11, 17, 23, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. Weighted parent-tree machinery (t-weighted master_gen).

/-- Weighted path-compression bound for an arbitrary positive base weight `α`. -/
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

/-- `t`-weighted `master_gen` with penalty `t ^ padicValNat 3 (p + 1)` at every prime `p ∈ P`. -/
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

-- Section 2. Helper lemmas for stripping subsets, valuations, and numeric bounds.

theorem strip_subset {m K K' : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (2 ^ m + 1) * (K' * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (K * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem hK_strip3 {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 * ∏ p ∈ F, p → c ∈ insert 3 F := by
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

theorem close_262 {m : ℕ} {KK R : ℚ} (hm : 262 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 30) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 30) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

/-- Product of `β` over `S` is at most the product over `A` whenever `β q ≤ 1` outside `A`
and `1 ≤ β q` on `A`. -/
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

/-- Every `3`-leaf prime `q < 221` (with `q ≠ 17`) lies in `{5, 11, 23, 47, 53, 71, 107, 191}`. -/
theorem leaf3_lt_221 {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hq17 : q ≠ 17) (hlt : q < 221) :
    q ∈ ({5, 11, 23, 47, 53, 71, 107, 191} : Finset ℕ) := by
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
  have hk8 : k < 8 := by
    by_contra hge
    have h2 : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hj5 : j < 5 := by
    by_contra hge
    have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h3p : 243 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ j))
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hqp hq17 hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | (decide; done) | (norm_num at hqp; done) | (norm_num at hq17; done) | omega

/-- For `t = (d + 1) / d`, every `3`-leaf `q ≥ 2 * d + 1` has `B(q) / t ^ v3(q+1) ≤ 1`. -/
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

-- Section 3. Forced kernel set for e = 11 and remaining 3-valuation budget <= 7.

theorem forced_e11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) :
    let F : Finset ℕ := {7, 17, 67, 83, 331, 661}
    F ⊆ P ∧
      (∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1) ∧
      (∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 7) ∧
      ((((1 + 3 ^ 11) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 11 * ∏ p ∈ F, p : ℕ) : ℚ) = 8192 / 6561) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨F1, -, F3, -, -, -, F7, F8⟩ := facts hP hK E
  have h67 : 67 ∈ P := F7 67 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h67cl : ∀ p ∈ P, ¬ 67 ∣ p + 1 := F8 67 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h661 : 661 ∈ P := F7 661 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h661cl : ∀ p ∈ P, ¬ 661 ∣ p + 1 := F8 661 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h17 : 17 ∈ P := F1 17 (by norm_num) (by norm_num) (by decide) 67 h67 (by norm_num)
  have h17u : ∀ p ∈ P, 17 ∣ p + 1 → p = 67 := fun p hp hd =>
    F3 17 (by norm_num) (by norm_num) (by decide) p hp 67 h67 hd (by norm_num)
  have h331 : 331 ∈ P := F1 331 (by norm_num) (by norm_num) (by decide) 661 h661 (by norm_num)
  have h331u : ∀ p ∈ P, 331 ∣ p + 1 → p = 661 := fun p hp hd =>
    F3 331 (by norm_num) (by norm_num) (by decide) p hp 661 h661 hd (by norm_num)
  have h83 : 83 ∈ P := F1 83 (by norm_num) (by norm_num) (by decide) 331 h331 (by norm_num)
  have h83u : ∀ p ∈ P, 83 ∣ p + 1 → p = 331 := fun p hp hd =>
    F3 83 (by norm_num) (by norm_num) (by decide) p hp 331 h331 hd (by norm_num)
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 83 h83 (by norm_num)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 83 := fun p hp hd =>
    F3 7 (by norm_num) (by norm_num) (by decide) p hp 83 h83 hd (by norm_num)
  dsimp only
  set F : Finset ℕ := {7, 17, 67, 83, 331, 661}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hFP, ?_, ?_, ?_⟩
  · intro q hq c hc hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc hqF
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hqF (by simp [h7u q hqP hd])
    · exact hqF (by simp [h17u q hqP hd])
    · exact h67cl q hqP hd
    · exact hqF (by simp [h83u q hqP hd])
    · exact hqF (by simp [h331u q hqP hd])
    · exact h661cl q hqP hd
  · by_contra hgt
    have h3m : 3 ∣ 2 ^ m + 1 := by
      have hmod : (2 ^ m + 1) % 3 = 0 := by
        have : 2 ^ m % 3 = 2 := by
          obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
          rw [pow_succ, pow_mul]
          have h4 : (2 ^ 2) ^ k % 3 = 1 := by
            rw [Nat.pow_mod]; norm_num
          rw [Nat.mul_mod, h4]
        omega
      exact Nat.dvd_of_mod_eq_zero hmod
    have h3F : 3 ^ 3 ∣ ∏ p ∈ F, (p + 1) := by decide
    have h3PF : 3 ^ (∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣ ∏ p ∈ P \ F, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    have hmul : 3 ^ (1 + 3 + ∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣
        (2 ^ m + 1) * ∏ p ∈ P, (p + 1) := by
      rw [← Finset.prod_sdiff hFP, pow_add, pow_add, pow_one]
      have h12 : 3 * (3 ^ (∑ p ∈ P \ F, padicValNat 3 (p + 1)) * 3 ^ 3) ∣
          (2 ^ m + 1) * ((∏ p ∈ P \ F, (p + 1)) * ∏ p ∈ F, (p + 1)) :=
        mul_dvd_mul h3m (mul_dvd_mul h3PF h3F)
      have heq1 : 3 * 3 ^ 3 * 3 ^ ∑ p ∈ P \ F, padicValNat 3 (p + 1) =
          3 * (3 ^ (∑ p ∈ P \ F, padicValNat 3 (p + 1)) * 3 ^ 3) := by ring
      rw [heq1]
      exact h12
    have h12 : 3 ^ 12 ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) :=
      (pow_dvd_pow 3 (by omega : 12 ≤ 1 + 3 + ∑ p ∈ P \ F, padicValNat 3 (p + 1))).trans hmul
    exact budget_kernel3 hP h3P E (Finset.Subset.refl P) h12
  · have hnum : (1 + 3 ^ 11) * ∏ p ∈ F, (p + 1) = 177148 * (8 * 18 * 68 * 84 * 332 * 662) := by decide
    have hden : 3 ^ 11 * ∏ p ∈ F, p = 177147 * (7 * 17 * 67 * 83 * 331 * 661) := by decide
    rw [hnum, hden]; norm_num

-- Section 4. Unconditional proof that 5 ∈ P (zero sharpening, t = 101 / 100).

theorem five_mem_e11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (h262 : 262 ≤ m) : 5 ∈ P := by
  by_contra h5n
  obtain ⟨hFP, hFcl, hrem, hKK⟩ := forced_e11 hP h3P E hm
  set F : Finset ℕ := {7, 17, 67, 83, 331, 661}
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 3 ^ 11 * ∏ p ∈ F, p := by decide
  let t : ℚ := 101 / 100
  let β : ℕ → ℚ := fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    refine ⟨div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num [t]) _), le_refl _⟩
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
    have h0 : (0 : ℚ) < p := by linarith
    have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    rw [one_add_div h0.ne', div_le_div_iff₀ h0 h1]
    nlinarith
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd (fun _ _ _ _ _ _ hne => absurd rfl hne)
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    have hmem := hLleaf q hq c hc h2 hd
    rcases Finset.mem_insert.mp hmem with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => by
    have hp := (hP' x (hLP' hx)).1.one_lt
    have h1 : (0 : ℚ) < (x : ℚ) - 1 := by
      have : (2 : ℚ) ≤ x := by exact_mod_cast (hP' x (hLP' hx)).1.two_le
      linarith
    exact div_pos (div_pos (by positivity) h1) (pow_pos (by norm_num [t]) _)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (16 / 15 * (64 / 63)) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
      have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
      have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
      have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
      simp [β, β', hx3, hx7, hv0]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
        have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
        have hx2 : (2 : ℚ) ≤ x := by exact_mod_cast (hP' x (hLP' hxL)).1.two_le
        simp only [β', if_neg (show ¬ (x = 3 ∨ x = 7) by tauto)]
        exact ⟨div_pos (by linarith) (by linarith), le_refl _⟩)
      (by simp [β']; norm_num)
    simpa [β', show ((31 : ℚ) + 1) / (31 - 1) = 16 / 15 by norm_num,
      show ((127 : ℚ) + 1) / (127 - 1) = 64 / 63 by norm_num] using h
  set A : Finset ℕ := {11, 23, 47, 53, 71, 191}
  have hv11 : padicValNat 3 12 = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv53 : padicValNat 3 54 = 3 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv71 : padicValNat 3 72 = 2 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv107 : padicValNat 3 108 = 3 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv191 : padicValNat 3 192 = 1 := v3_eq (r := 64) (by decide) (by norm_num)
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ ∏ x ∈ A, β x := by
    refine prod_le_active (fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) ?_ ?_
    · intro q hq hqA
      obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
      by_cases hge : 201 ≤ q
      · simpa [β, t, show ((100 : ℚ) + 1) / 100 = 101 / 100 by norm_num] using
          leaf3_tail_le_one (d := 100) (by norm_num) hge h3q
      · have hq17 : q ≠ 17 := fun he => (Finset.mem_sdiff.mp (hLP' hqL)).2 (by simp [F, he])
        have hq5 : q ≠ 5 := fun he => h5n (he ▸ (Finset.mem_sdiff.mp (hLP' hqL)).1)
        have hmem := leaf3_lt_221 (hP' q (hLP' hqL)).1 (hP' q (hLP' hqL)).2 h3q (hleaf3 q hqL)
          hq17 (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hq5
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · simp only [β, t, show 107 + 1 = 108 by norm_num, hv107]; norm_num
        · exact absurd (by simp [A]) hqA
    · intro q hqA
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hqA
      rcases hqA with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [β, t, show 11 + 1 = 12 by norm_num, hv11]; norm_num
      · simp only [β, t, show 23 + 1 = 24 by norm_num, hv23]; norm_num
      · simp only [β, t, show 47 + 1 = 48 by norm_num, hv47]; norm_num
      · simp only [β, t, show 53 + 1 = 54 by norm_num, hv53]; norm_num
      · simp only [β, t, show 71 + 1 = 72 by norm_num, hv71]; norm_num
      · simp only [β, t, show 191 + 1 = 192 by norm_num, hv191]; norm_num
  have hA_val : ∏ x ∈ A, β x =
      (12 / 10 / t) * ((24 / 22 / t) * ((48 / 46 / t) * ((54 / 52 / t ^ 3) *
      ((72 / 70 / t ^ 2) * (192 / 190 / t))))) := by
    have hexp : ∏ x ∈ A, β x = β 11 * (β 23 * (β 47 * (β 53 * (β 71 * β 191)))) := by simp [A]
    rw [hexp]
    simp only [β, show 11 + 1 = 12 by norm_num, hv11, show 23 + 1 = 24 by norm_num, hv23,
      show 47 + 1 = 48 by norm_num, hv47, show 53 + 1 = 54 by norm_num, hv53,
      show 71 + 1 = 72 by norm_num, hv71, show 191 + 1 = 192 by norm_num, hv191]
    norm_num [t]
  have hX : ∏ x ∈ L, β x ≤ ((16 / 15 * (64 / 63)) * (2048 / 2047)) * ∏ x ∈ A, β x := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) (by norm_num)
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((8192 / 6561) * t ^ 7) *
      (((16 / 15 * (64 / 63)) * (2048 / 2047)) * ∏ x ∈ A, β x) := by
    rw [hKK] at hmain
    have h1 := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact h1.trans (le_of_eq (by ring))
  rw [hA_val] at hmain'
  exact close_262 h262 hmain' (by norm_num [t]) (by norm_num [t]) (by norm_num [t])

-- Section 5. Kept-parent lemmas for 11 ∈ P and 19 ∈ P ∨ 23 ∈ P.

theorem nx5_a {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1) : p = 19 ∨ 29 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 6 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx5_no19 {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) (hd : 5 ∣ p + 1) :
    p = 29 ∨ p = 59 ∨ 79 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx11_e11 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 43 ∨ 131 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 12 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide))

theorem nx19_e11 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) : p = 37 ∨ 113 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 6 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx23_e11 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 137 ∨ 367 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 16 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide))

theorem nx29_e11 {p : ℕ} (hp : p.Prime) (hd : 29 ∣ p + 1) : p = 173 ∨ p = 347 ∨ 463 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 16 := by omega
  obtain rfl : p = 29 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx31_e11 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) : p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx37_e11 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) : p = 73 ∨ 443 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 12 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx43_e11 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1) : 257 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 6 := by omega
  obtain rfl : p = 43 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx47_e11 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1) : p = 281 ∨ p = 563 ∨ 751 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 16 := by omega
  obtain rfl : p = 47 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx53_e11 {p : ℕ} (hp : p.Prime) (hd : 53 ∣ p + 1) : 211 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 53 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx61_e11 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx71_e11 {p : ℕ} (hp : p.Prime) (hd : 71 ∣ p + 1) : 283 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 71 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx73_e11 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) : 1021 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 14 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx127_e11 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 6 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx137_e11 {p : ℕ} (hp : p.Prime) (hd : 137 ∣ p + 1) : 547 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 137 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx191_e11 {p : ℕ} (hp : p.Prime) (hd : 191 ∣ p + 1) : 763 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 191 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

-- Section 6. Unconditional proof that 11 ∈ P (t = 111 / 110).

theorem eleven_mem_e11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (h262 : 262 ≤ m) : 11 ∈ P := by
  by_contra h11n
  obtain ⟨hFP, hFcl, hrem, hKK⟩ := forced_e11 hP h3P E hm
  set F : Finset ℕ := {7, 17, 67, 83, 331, 661}
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 3 ^ 11 * ∏ p ∈ F, p := by decide
  let t : ℚ := 111 / 110
  let b73 : ℚ := (74 / 73) * (1022 / 1020)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b5 : ℚ := (6 / 5 / t) * b19
  let b137 : ℚ := (138 / 137 / t) * (548 / 546)
  let b23 : ℚ := (24 / 23 / t) * (368 / 366)
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b47 : ℚ := (48 / 47 / t) * (752 / 750)
  let b53 : ℚ := (54 / 53 / t ^ 3) * (212 / 210)
  let b71 : ℚ := (72 / 71 / t ^ 2) * (284 / 282)
  let b127 : ℚ := (128 / 127) * (762 / 760)
  let b191 : ℚ := (192 / 191 / t) * (764 / 762)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5
    else if x = 19 then b19
    else if x = 37 then b37
    else if x = 73 then b73
    else if x = 23 then b23
    else if x = 137 then b137
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 47 then b47
    else if x = 53 then b53
    else if x = 71 then b71
    else if x = 127 then b127
    else if x = 191 then b191
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hv5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv19 : padicValNat 3 20 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv37 : padicValNat 3 38 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv73 : padicValNat 3 74 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv137 : padicValNat 3 138 = 1 := v3_eq (r := 46) (by decide) (by norm_num)
  have hv31 : padicValNat 3 32 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv61 : padicValNat 3 62 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv53 : padicValNat 3 54 = 3 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv71 : padicValNat 3 72 = 2 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv107 : padicValNat 3 108 = 3 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv191 : padicValNat 3 192 = 1 := v3_eq (r := 64) (by decide) (by norm_num)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e5 : p = 5; · subst e5; simp only [β, if_pos rfl, show 5 + 1 = 6 by norm_num, hv5]; norm_num [b5, b19, b37, b73, t]
    by_cases e19 : p = 19; · subst e19; simp only [β, if_neg e5, if_pos rfl, show 19 + 1 = 20 by norm_num, hv19]; norm_num [b19, b37, b73, t]
    by_cases e37 : p = 37; · subst e37; simp only [β, if_neg e5, if_neg e19, if_pos rfl, show 37 + 1 = 38 by norm_num, hv37]; norm_num [b37, b73, t]
    by_cases e73 : p = 73; · subst e73; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_pos rfl, show 73 + 1 = 74 by norm_num, hv73]; norm_num [b73, t]
    by_cases e23 : p = 23; · subst e23; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_pos rfl, show 23 + 1 = 24 by norm_num, hv23]; norm_num [b23, t]
    by_cases e137 : p = 137; · subst e137; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_pos rfl, show 137 + 1 = 138 by norm_num, hv137]; norm_num [b137, t]
    by_cases e31 : p = 31; · subst e31; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_pos rfl, show 31 + 1 = 32 by norm_num, hv31]; norm_num [b31, b61, t]
    by_cases e61 : p = 61; · subst e61; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_pos rfl, show 61 + 1 = 62 by norm_num, hv61]; norm_num [b61, t]
    by_cases e47 : p = 47; · subst e47; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_neg e61, if_pos rfl, show 47 + 1 = 48 by norm_num, hv47]; norm_num [b47, t]
    by_cases e53 : p = 53; · subst e53; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_neg e61, if_neg e47, if_pos rfl, show 53 + 1 = 54 by norm_num, hv53]; norm_num [b53, t]
    by_cases e71 : p = 71; · subst e71; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_pos rfl, show 71 + 1 = 72 by norm_num, hv71]; norm_num [b71, t]
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_neg e71, if_pos rfl, show 127 + 1 = 128 by norm_num, hv127]; norm_num [b127, t]
    by_cases e191 : p = 191; · subst e191; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_neg e71, if_neg e127, if_pos rfl, show 191 + 1 = 192 by norm_num, hv191]; norm_num [b191, t]
    simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e23, if_neg e137,
      if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_neg e71, if_neg e127, if_neg e191]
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
    have hcases : c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 23 ∨ c = 137 ∨
        c = 31 ∨ c = 61 ∨ c = 47 ∨ c = 53 ∨ c = 71 ∨ c = 127 ∨ c = 191 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
        if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 5 + 1 = 6 by norm_num, hv5]; simp only [β, if_pos rfl]
      rcases nx5_a hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (19 : ℕ) ≠ 5), if_pos rfl]; norm_num [b5, b19, b37, b73, t]
      · exact far_step_t (c := 5) (N := 29) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b5, b19, b37, b73, t])
    · rw [show 19 + 1 = 20 by norm_num, hv19]
      simp only [β, if_neg (by norm_num : (19 : ℕ) ≠ 5), if_pos rfl]
      rcases nx19_e11 hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (37 : ℕ) ≠ 5), if_neg (by norm_num : (37 : ℕ) ≠ 19), if_pos rfl]
        norm_num [b19, b37, b73, t]
      · exact far_step_t (c := 19) (N := 113) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b19, b37, b73, t])
    · rw [show 37 + 1 = 38 by norm_num, hv37]
      simp only [β, if_neg (by norm_num : (37 : ℕ) ≠ 5), if_neg (by norm_num : (37 : ℕ) ≠ 19), if_pos rfl]
      rcases nx37_e11 hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (73 : ℕ) ≠ 5), if_neg (by norm_num : (73 : ℕ) ≠ 19),
          if_neg (by norm_num : (73 : ℕ) ≠ 37), if_pos rfl]
        norm_num [b37, b73, t]
      · exact far_step_t (c := 37) (N := 443) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b37, b73, t])
    · rw [show 73 + 1 = 74 by norm_num, hv73]
      simp only [β, if_neg (by norm_num : (73 : ℕ) ≠ 5), if_neg (by norm_num : (73 : ℕ) ≠ 19),
        if_neg (by norm_num : (73 : ℕ) ≠ 37), if_pos rfl]
      exact far_step_t (c := 73) (N := 1021) (vc := 0) (vp := 0) (by norm_num) (nx73_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b73, t])
    · rw [show 23 + 1 = 24 by norm_num, hv23]
      simp only [β, if_neg (by norm_num : (23 : ℕ) ≠ 5), if_neg (by norm_num : (23 : ℕ) ≠ 19),
        if_neg (by norm_num : (23 : ℕ) ≠ 37), if_neg (by norm_num : (23 : ℕ) ≠ 73), if_pos rfl]
      have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp [F]) h5d; omega
      rcases nx23_e11 hpp hd h5n' with rfl | hfar
      · simp only [if_neg (by norm_num : (137 : ℕ) ≠ 5), if_neg (by norm_num : (137 : ℕ) ≠ 19),
          if_neg (by norm_num : (137 : ℕ) ≠ 37), if_neg (by norm_num : (137 : ℕ) ≠ 73),
          if_neg (by norm_num : (137 : ℕ) ≠ 23), if_pos rfl]
        norm_num [b23, b137, t]
      · exact far_step_t (c := 23) (N := 367) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b23, t])
    · rw [show 137 + 1 = 138 by norm_num, hv137]
      simp only [β, if_neg (by norm_num : (137 : ℕ) ≠ 5), if_neg (by norm_num : (137 : ℕ) ≠ 19),
        if_neg (by norm_num : (137 : ℕ) ≠ 37), if_neg (by norm_num : (137 : ℕ) ≠ 73),
        if_neg (by norm_num : (137 : ℕ) ≠ 23), if_pos rfl]
      exact far_step_t (c := 137) (N := 547) (vc := 1) (vp := 0) (by norm_num) (nx137_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b137, t])
    · rw [show 31 + 1 = 32 by norm_num, hv31]
      simp only [β, if_neg (by norm_num : (31 : ℕ) ≠ 5), if_neg (by norm_num : (31 : ℕ) ≠ 19),
        if_neg (by norm_num : (31 : ℕ) ≠ 37), if_neg (by norm_num : (31 : ℕ) ≠ 73),
        if_neg (by norm_num : (31 : ℕ) ≠ 23), if_neg (by norm_num : (31 : ℕ) ≠ 137), if_pos rfl]
      rcases nx31_e11 hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (61 : ℕ) ≠ 5), if_neg (by norm_num : (61 : ℕ) ≠ 19),
          if_neg (by norm_num : (61 : ℕ) ≠ 37), if_neg (by norm_num : (61 : ℕ) ≠ 73),
          if_neg (by norm_num : (61 : ℕ) ≠ 23), if_neg (by norm_num : (61 : ℕ) ≠ 137),
          if_neg (by norm_num : (61 : ℕ) ≠ 31), if_pos rfl]
        norm_num [b31, b61, t]
      · exact far_step_t (c := 31) (N := 433) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b31, b61, t])
    · rw [show 61 + 1 = 62 by norm_num, hv61]
      simp only [β, if_neg (by norm_num : (61 : ℕ) ≠ 5), if_neg (by norm_num : (61 : ℕ) ≠ 19),
        if_neg (by norm_num : (61 : ℕ) ≠ 37), if_neg (by norm_num : (61 : ℕ) ≠ 73),
        if_neg (by norm_num : (61 : ℕ) ≠ 23), if_neg (by norm_num : (61 : ℕ) ≠ 137),
        if_neg (by norm_num : (61 : ℕ) ≠ 31), if_pos rfl]
      exact far_step_t (c := 61) (N := 487) (vc := 0) (vp := 0) (by norm_num) (nx61_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b61, t])
    · rw [show 47 + 1 = 48 by norm_num, hv47]
      simp only [β, if_neg (by norm_num : (47 : ℕ) ≠ 5), if_neg (by norm_num : (47 : ℕ) ≠ 19),
        if_neg (by norm_num : (47 : ℕ) ≠ 37), if_neg (by norm_num : (47 : ℕ) ≠ 73),
        if_neg (by norm_num : (47 : ℕ) ≠ 23), if_neg (by norm_num : (47 : ℕ) ≠ 137),
        if_neg (by norm_num : (47 : ℕ) ≠ 31), if_neg (by norm_num : (47 : ℕ) ≠ 61), if_pos rfl]
      rcases nx47_e11 hpp hd with rfl | rfl | hfar
      · exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b47, t])
    · rw [show 53 + 1 = 54 by norm_num, hv53]
      simp only [β, if_neg (by norm_num : (53 : ℕ) ≠ 5), if_neg (by norm_num : (53 : ℕ) ≠ 19),
        if_neg (by norm_num : (53 : ℕ) ≠ 37), if_neg (by norm_num : (53 : ℕ) ≠ 73),
        if_neg (by norm_num : (53 : ℕ) ≠ 23), if_neg (by norm_num : (53 : ℕ) ≠ 137),
        if_neg (by norm_num : (53 : ℕ) ≠ 31), if_neg (by norm_num : (53 : ℕ) ≠ 61),
        if_neg (by norm_num : (53 : ℕ) ≠ 47), if_pos rfl]
      exact far_step_t (c := 53) (N := 211) (vc := 3) (vp := 0) (by norm_num) (nx53_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b53, t])
    · rw [show 71 + 1 = 72 by norm_num, hv71]
      simp only [β, if_neg (by norm_num : (71 : ℕ) ≠ 5), if_neg (by norm_num : (71 : ℕ) ≠ 19),
        if_neg (by norm_num : (71 : ℕ) ≠ 37), if_neg (by norm_num : (71 : ℕ) ≠ 73),
        if_neg (by norm_num : (71 : ℕ) ≠ 23), if_neg (by norm_num : (71 : ℕ) ≠ 137),
        if_neg (by norm_num : (71 : ℕ) ≠ 31), if_neg (by norm_num : (71 : ℕ) ≠ 61),
        if_neg (by norm_num : (71 : ℕ) ≠ 47), if_neg (by norm_num : (71 : ℕ) ≠ 53), if_pos rfl]
      exact far_step_t (c := 71) (N := 283) (vc := 2) (vp := 0) (by norm_num) (nx71_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b71, t])
    · rw [show 127 + 1 = 128 by norm_num, hv127]
      simp only [β, if_neg (by norm_num : (127 : ℕ) ≠ 5), if_neg (by norm_num : (127 : ℕ) ≠ 19),
        if_neg (by norm_num : (127 : ℕ) ≠ 37), if_neg (by norm_num : (127 : ℕ) ≠ 73),
        if_neg (by norm_num : (127 : ℕ) ≠ 23), if_neg (by norm_num : (127 : ℕ) ≠ 137),
        if_neg (by norm_num : (127 : ℕ) ≠ 31), if_neg (by norm_num : (127 : ℕ) ≠ 61),
        if_neg (by norm_num : (127 : ℕ) ≠ 47), if_neg (by norm_num : (127 : ℕ) ≠ 53),
        if_neg (by norm_num : (127 : ℕ) ≠ 71), if_pos rfl]
      exact far_step_t (c := 127) (N := 761) (vc := 0) (vp := 0) (by norm_num) (nx127_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b127, t])
    · rw [show 191 + 1 = 192 by norm_num, hv191]
      simp only [β, if_neg (by norm_num : (191 : ℕ) ≠ 5), if_neg (by norm_num : (191 : ℕ) ≠ 19),
        if_neg (by norm_num : (191 : ℕ) ≠ 37), if_neg (by norm_num : (191 : ℕ) ≠ 73),
        if_neg (by norm_num : (191 : ℕ) ≠ 23), if_neg (by norm_num : (191 : ℕ) ≠ 137),
        if_neg (by norm_num : (191 : ℕ) ≠ 31), if_neg (by norm_num : (191 : ℕ) ≠ 61),
        if_neg (by norm_num : (191 : ℕ) ≠ 47), if_neg (by norm_num : (191 : ℕ) ≠ 53),
        if_neg (by norm_num : (191 : ℕ) ≠ 71), if_neg (by norm_num : (191 : ℕ) ≠ 127), if_pos rfl]
      exact far_step_t (c := 191) (N := 763) (vc := 1) (vp := 0) (by norm_num) (nx191_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b191, t])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (b31 * b127) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxL := (Finset.mem_filter.mp hx).1
      have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
      have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
      simp [β', hx3, hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
        have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
        simp only [β', if_neg (show ¬ (x = 3 ∨ x = 7) by tauto)]
        exact ⟨hpos x hxL, by simpa [hv0] using (hBd x (hLP' hxL)).2⟩)
      (by simp [β', β, b31, b61, b127]; norm_num)
    simpa [β', β] using h
  set A : Finset ℕ := {5, 23, 47, 53, 71}
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ ∏ x ∈ A, β x := by
    refine prod_le_active (fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) ?_ ?_
    · intro q hq hqA
      obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
      by_cases hge : 221 ≤ q
      · exact (hBd q (hLP' hqL)).2.trans (by
          simpa [t, show ((110 : ℚ) + 1) / 110 = 111 / 110 by norm_num] using
            leaf3_tail_le_one (d := 110) (by norm_num) hge h3q)
      · have hq17 : q ≠ 17 := fun he => (Finset.mem_sdiff.mp (hLP' hqL)).2 (by simp [F, he])
        have hq11 : q ≠ 11 := fun he => h11n (he ▸ (Finset.mem_sdiff.mp (hLP' hqL)).1)
        have hmem := leaf3_lt_221 (hP' q (hLP' hqL)).1 (hP' q (hLP' hqL)).2 h3q (hleaf3 q hqL)
          hq17 (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [A]) hqA
        · exact absurd rfl hq11
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact (hBd 107 (hLP' hqL)).2.trans (by rw [show 107 + 1 = 108 by norm_num, hv107]; norm_num [t])
        · simp only [β]; norm_num [b191, t]
    · intro q hqA
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hqA
      rcases hqA with rfl | rfl | rfl | rfl | rfl <;>
        simp only [β] <;> norm_num [b5, b19, b37, b73, b23, b47, b53, b71, t]
  have hA_val : ∏ x ∈ A, β x = b5 * (b23 * (b47 * (b53 * b71))) := by
    have hexp : ∏ x ∈ A, β x = β 5 * (β 23 * (β 47 * (β 53 * β 71))) := by simp [A]
    rw [hexp]; simp [β]
  have hX : ∏ x ∈ L, β x ≤ ((b31 * b127) * (2048 / 2047)) * (b5 * (b23 * (b47 * (b53 * b71)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm, ← hA_val]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [b31, b61, b127])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((8192 / 6561) * t ^ 7) *
      (((b31 * b127) * (2048 / 2047)) * (b5 * (b23 * (b47 * (b53 * b71))))) := by
    rw [hKK] at hmain
    have h1 := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact h1.trans (le_of_eq (by ring))
  exact close_262 h262 hmain' (by norm_num [t])
    (by norm_num [b5, b19, b37, b73, b23, b31, b61, b47, b53, b71, b127, t])
    (by norm_num [b5, b19, b37, b73, b23, b31, b61, b47, b53, b71, b127, t])

-- Section 7. Unconditional proof that 19 ∈ P ∨ 23 ∈ P (t = 111 / 110).

theorem nineteen_or_twentythree_mem_e11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (h262 : 262 ≤ m) : 19 ∈ P ∨ 23 ∈ P := by
  by_contra hnor
  push Not at hnor
  obtain ⟨h19n, h23n⟩ := hnor
  obtain ⟨hFP, hFcl, hrem, hKK⟩ := forced_e11 hP h3P E hm
  set F : Finset ℕ := {7, 17, 67, 83, 331, 661}
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 3 ^ 11 * ∏ p ∈ F, p := by decide
  let t : ℚ := 111 / 110
  let b29 : ℚ := (30 / 29 / t) * (464 / 462)
  let b5 : ℚ := (6 / 5 / t) * b29
  let b43 : ℚ := (44 / 43) * (258 / 256)
  let b11 : ℚ := (12 / 11 / t) * b43
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b47 : ℚ := (48 / 47 / t) * (752 / 750)
  let b53 : ℚ := (54 / 53 / t ^ 3) * (212 / 210)
  let b71 : ℚ := (72 / 71 / t ^ 2) * (284 / 282)
  let b127 : ℚ := (128 / 127) * (762 / 760)
  let b191 : ℚ := (192 / 191 / t) * (764 / 762)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5
    else if x = 29 then b29
    else if x = 11 then b11
    else if x = 43 then b43
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 47 then b47
    else if x = 53 then b53
    else if x = 71 then b71
    else if x = 127 then b127
    else if x = 191 then b191
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hv5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv29 : padicValNat 3 30 = 1 := v3_eq (r := 10) (by decide) (by norm_num)
  have hv11 : padicValNat 3 12 = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv31 : padicValNat 3 32 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv61 : padicValNat 3 62 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv53 : padicValNat 3 54 = 3 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv71 : padicValNat 3 72 = 2 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv107 : padicValNat 3 108 = 3 := v3_eq (r := 4) (by decide) (by norm_num)
  have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv191 : padicValNat 3 192 = 1 := v3_eq (r := 64) (by decide) (by norm_num)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e5 : p = 5; · subst e5; simp only [β, if_pos rfl, show 5 + 1 = 6 by norm_num, hv5]; norm_num [b5, b29, t]
    by_cases e29 : p = 29; · subst e29; simp only [β, if_neg e5, if_pos rfl, show 29 + 1 = 30 by norm_num, hv29]; norm_num [b29, t]
    by_cases e11 : p = 11; · subst e11; simp only [β, if_neg e5, if_neg e29, if_pos rfl, show 11 + 1 = 12 by norm_num, hv11]; norm_num [b11, b43, t]
    by_cases e43 : p = 43; · subst e43; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_pos rfl, show 43 + 1 = 44 by norm_num, hv43]; norm_num [b43, t]
    by_cases e31 : p = 31; · subst e31; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_pos rfl, show 31 + 1 = 32 by norm_num, hv31]; norm_num [b31, b61, t]
    by_cases e61 : p = 61; · subst e61; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_pos rfl, show 61 + 1 = 62 by norm_num, hv61]; norm_num [b61, t]
    by_cases e47 : p = 47; · subst e47; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61, if_pos rfl, show 47 + 1 = 48 by norm_num, hv47]; norm_num [b47, t]
    by_cases e53 : p = 53; · subst e53; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61, if_neg e47, if_pos rfl, show 53 + 1 = 54 by norm_num, hv53]; norm_num [b53, t]
    by_cases e71 : p = 71; · subst e71; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_pos rfl, show 71 + 1 = 72 by norm_num, hv71]; norm_num [b71, t]
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_neg e71, if_pos rfl, show 127 + 1 = 128 by norm_num, hv127]; norm_num [b127, t]
    by_cases e191 : p = 191; · subst e191; simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61, if_neg e47, if_neg e53, if_neg e71, if_neg e127, if_pos rfl, show 191 + 1 = 192 by norm_num, hv191]; norm_num [b191, t]
    simp only [β, if_neg e5, if_neg e29, if_neg e11, if_neg e43, if_neg e31, if_neg e61,
      if_neg e47, if_neg e53, if_neg e71, if_neg e127, if_neg e191]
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
    have hcases : c = 5 ∨ c = 29 ∨ c = 11 ∨ c = 43 ∨ c = 31 ∨ c = 61 ∨
        c = 47 ∨ c = 53 ∨ c = 71 ∨ c = 127 ∨ c = 191 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
        if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 5 + 1 = 6 by norm_num, hv5]; simp only [β, if_pos rfl]
      rcases nx5_no19 hpp (fun he => h19n (he ▸ hpP)) hd with rfl | rfl | hfar
      · simp only [if_neg (by norm_num : (29 : ℕ) ≠ 5), if_pos rfl]; norm_num [b5, b29, t]
      · exact far_step_t (c := 5) (N := 59) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b5, b29, t])
      · exact far_step_t (c := 5) (N := 79) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b5, b29, t])
    · rw [show 29 + 1 = 30 by norm_num, hv29]
      simp only [β, if_neg (by norm_num : (29 : ℕ) ≠ 5), if_pos rfl]
      rcases nx29_e11 hpp hd with rfl | rfl | hfar
      · exact far_step_t (c := 29) (N := 173) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b29, t])
      · exact far_step_t (c := 29) (N := 347) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b29, t])
      · exact far_step_t (c := 29) (N := 463) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b29, t])
    · rw [show 11 + 1 = 12 by norm_num, hv11]
      simp only [β, if_neg (by norm_num : (11 : ℕ) ≠ 5), if_neg (by norm_num : (11 : ℕ) ≠ 29), if_pos rfl]
      have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp [F]) h5d; omega
      rcases nx11_e11 hpp hd h5n' with rfl | hfar
      · simp only [if_neg (by norm_num : (43 : ℕ) ≠ 5), if_neg (by norm_num : (43 : ℕ) ≠ 29),
          if_neg (by norm_num : (43 : ℕ) ≠ 11), if_pos rfl]
        norm_num [b11, b43, t]
      · exact far_step_t (c := 11) (N := 131) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b11, b43, t])
    · rw [show 43 + 1 = 44 by norm_num, hv43]
      simp only [β, if_neg (by norm_num : (43 : ℕ) ≠ 5), if_neg (by norm_num : (43 : ℕ) ≠ 29),
        if_neg (by norm_num : (43 : ℕ) ≠ 11), if_pos rfl]
      exact far_step_t (c := 43) (N := 257) (vc := 0) (vp := 0) (by norm_num) (nx43_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b43, t])
    · rw [show 31 + 1 = 32 by norm_num, hv31]
      simp only [β, if_neg (by norm_num : (31 : ℕ) ≠ 5), if_neg (by norm_num : (31 : ℕ) ≠ 29),
        if_neg (by norm_num : (31 : ℕ) ≠ 11), if_neg (by norm_num : (31 : ℕ) ≠ 43), if_pos rfl]
      rcases nx31_e11 hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (61 : ℕ) ≠ 5), if_neg (by norm_num : (61 : ℕ) ≠ 29),
          if_neg (by norm_num : (61 : ℕ) ≠ 11), if_neg (by norm_num : (61 : ℕ) ≠ 43),
          if_neg (by norm_num : (61 : ℕ) ≠ 31), if_pos rfl]
        norm_num [b31, b61, t]
      · exact far_step_t (c := 31) (N := 433) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b31, b61, t])
    · rw [show 61 + 1 = 62 by norm_num, hv61]
      simp only [β, if_neg (by norm_num : (61 : ℕ) ≠ 5), if_neg (by norm_num : (61 : ℕ) ≠ 29),
        if_neg (by norm_num : (61 : ℕ) ≠ 11), if_neg (by norm_num : (61 : ℕ) ≠ 43),
        if_neg (by norm_num : (61 : ℕ) ≠ 31), if_pos rfl]
      exact far_step_t (c := 61) (N := 487) (vc := 0) (vp := 0) (by norm_num) (nx61_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b61, t])
    · rw [show 47 + 1 = 48 by norm_num, hv47]
      simp only [β, if_neg (by norm_num : (47 : ℕ) ≠ 5), if_neg (by norm_num : (47 : ℕ) ≠ 29),
        if_neg (by norm_num : (47 : ℕ) ≠ 11), if_neg (by norm_num : (47 : ℕ) ≠ 43),
        if_neg (by norm_num : (47 : ℕ) ≠ 31), if_neg (by norm_num : (47 : ℕ) ≠ 61), if_pos rfl]
      rcases nx47_e11 hpp hd with rfl | rfl | hfar
      · exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b47, t])
    · rw [show 53 + 1 = 54 by norm_num, hv53]
      simp only [β, if_neg (by norm_num : (53 : ℕ) ≠ 5), if_neg (by norm_num : (53 : ℕ) ≠ 29),
        if_neg (by norm_num : (53 : ℕ) ≠ 11), if_neg (by norm_num : (53 : ℕ) ≠ 43),
        if_neg (by norm_num : (53 : ℕ) ≠ 31), if_neg (by norm_num : (53 : ℕ) ≠ 61),
        if_neg (by norm_num : (53 : ℕ) ≠ 47), if_pos rfl]
      exact far_step_t (c := 53) (N := 211) (vc := 3) (vp := 0) (by norm_num) (nx53_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b53, t])
    · rw [show 71 + 1 = 72 by norm_num, hv71]
      simp only [β, if_neg (by norm_num : (71 : ℕ) ≠ 5), if_neg (by norm_num : (71 : ℕ) ≠ 29),
        if_neg (by norm_num : (71 : ℕ) ≠ 11), if_neg (by norm_num : (71 : ℕ) ≠ 43),
        if_neg (by norm_num : (71 : ℕ) ≠ 31), if_neg (by norm_num : (71 : ℕ) ≠ 61),
        if_neg (by norm_num : (71 : ℕ) ≠ 47), if_neg (by norm_num : (71 : ℕ) ≠ 53), if_pos rfl]
      exact far_step_t (c := 71) (N := 283) (vc := 2) (vp := 0) (by norm_num) (nx71_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b71, t])
    · rw [show 127 + 1 = 128 by norm_num, hv127]
      simp only [β, if_neg (by norm_num : (127 : ℕ) ≠ 5), if_neg (by norm_num : (127 : ℕ) ≠ 29),
        if_neg (by norm_num : (127 : ℕ) ≠ 11), if_neg (by norm_num : (127 : ℕ) ≠ 43),
        if_neg (by norm_num : (127 : ℕ) ≠ 31), if_neg (by norm_num : (127 : ℕ) ≠ 61),
        if_neg (by norm_num : (127 : ℕ) ≠ 47), if_neg (by norm_num : (127 : ℕ) ≠ 53),
        if_neg (by norm_num : (127 : ℕ) ≠ 71), if_pos rfl]
      exact far_step_t (c := 127) (N := 761) (vc := 0) (vp := 0) (by norm_num) (nx127_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b127, t])
    · rw [show 191 + 1 = 192 by norm_num, hv191]
      simp only [β, if_neg (by norm_num : (191 : ℕ) ≠ 5), if_neg (by norm_num : (191 : ℕ) ≠ 29),
        if_neg (by norm_num : (191 : ℕ) ≠ 11), if_neg (by norm_num : (191 : ℕ) ≠ 43),
        if_neg (by norm_num : (191 : ℕ) ≠ 31), if_neg (by norm_num : (191 : ℕ) ≠ 61),
        if_neg (by norm_num : (191 : ℕ) ≠ 47), if_neg (by norm_num : (191 : ℕ) ≠ 53),
        if_neg (by norm_num : (191 : ℕ) ≠ 71), if_neg (by norm_num : (191 : ℕ) ≠ 127), if_pos rfl]
      exact far_step_t (c := 191) (N := 763) (vc := 1) (vp := 0) (by norm_num) (nx191_e11 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b191, t])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (b31 * b127) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxL := (Finset.mem_filter.mp hx).1
      have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
      have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
      simp [β', hx3, hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
        have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
        simp only [β', if_neg (show ¬ (x = 3 ∨ x = 7) by tauto)]
        exact ⟨hpos x hxL, by simpa [hv0] using (hBd x (hLP' hxL)).2⟩)
      (by simp [β', β, b31, b61, b127]; norm_num)
    simpa [β', β] using h
  set A : Finset ℕ := {5, 11, 47, 53, 71}
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ ∏ x ∈ A, β x := by
    refine prod_le_active (fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) ?_ ?_
    · intro q hq hqA
      obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
      by_cases hge : 221 ≤ q
      · exact (hBd q (hLP' hqL)).2.trans (by
          simpa [t, show ((110 : ℚ) + 1) / 110 = 111 / 110 by norm_num] using
            leaf3_tail_le_one (d := 110) (by norm_num) hge h3q)
      · have hq17 : q ≠ 17 := fun he => (Finset.mem_sdiff.mp (hLP' hqL)).2 (by simp [F, he])
        have hq23 : q ≠ 23 := fun he => h23n (he ▸ (Finset.mem_sdiff.mp (hLP' hqL)).1)
        have hmem := leaf3_lt_221 (hP' q (hLP' hqL)).1 (hP' q (hLP' hqL)).2 h3q (hleaf3 q hqL)
          hq17 (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd rfl hq23
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact absurd (by simp [A]) hqA
        · exact (hBd 107 (hLP' hqL)).2.trans (by rw [show 107 + 1 = 108 by norm_num, hv107]; norm_num [t])
        · simp only [β]; norm_num [b191, t]
    · intro q hqA
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hqA
      rcases hqA with rfl | rfl | rfl | rfl | rfl <;>
        simp only [β] <;> norm_num [b5, b29, b11, b43, b47, b53, b71, t]
  have hA_val : ∏ x ∈ A, β x = b5 * (b11 * (b47 * (b53 * b71))) := by
    have hexp : ∏ x ∈ A, β x = β 5 * (β 11 * (β 47 * (β 53 * β 71))) := by simp [A]
    rw [hexp]; simp [β]
  have hX : ∏ x ∈ L, β x ≤ ((b31 * b127) * (2048 / 2047)) * (b5 * (b11 * (b47 * (b53 * b71)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm, ← hA_val]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [b31, b61, b127])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((8192 / 6561) * t ^ 7) *
      (((b31 * b127) * (2048 / 2047)) * (b5 * (b11 * (b47 * (b53 * b71))))) := by
    rw [hKK] at hmain
    have h1 := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact h1.trans (le_of_eq (by ring))
  exact close_262 h262 hmain' (by norm_num [t])
    (by norm_num [b5, b29, b11, b43, b31, b61, b47, b53, b71, b127, t])
    (by norm_num [b5, b29, b11, b43, b31, b61, b47, b53, b71, b127, t])

-- Section 8. Modular non-divisibility and prime-factor lower bound 409.

theorem not_five_dvd_two_pow_add_one {m : ℕ} (hm : m % 2 = 1) : ¬ 5 ∣ 2 ^ m + 1 := by
  intro hd
  have h0 : ((2 ^ m + 1 : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hper : (2 : ZMod 5) ^ m = (2 : ZMod 5) ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
    have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [h4, one_pow, one_mul]
  rw [hper] at h0
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hmod with h1 | h1 <;> rw [h1] at h0 <;> exact absurd h0 (by decide)

theorem not_eleven_dvd_two_pow_add_one {m : ℕ} (h5 : ¬ 5 ∣ m) : ¬ 11 ∣ 2 ^ m + 1 := by
  intro hd
  have h0 : ((2 ^ m + 1 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hper : (2 : ZMod 11) ^ m = (2 : ZMod 11) ^ (m % 10) := by
    conv_lhs => rw [← Nat.div_add_mod m 10, pow_add, pow_mul]
    have h10 : (2 : ZMod 11) ^ 10 = 1 := by decide
    rw [h10, one_pow, one_mul]
  rw [hper] at h0
  have hlt : m % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : m % 10
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h5 (Nat.dvd_of_mod_eq_zero (by omega))
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

theorem not_twentythree_dvd_two_pow_add_one (m : ℕ) : ¬ 23 ∣ 2 ^ m + 1 := by
  intro hd
  have h0 : ((2 ^ m + 1 : ℕ) : ZMod 23) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hper : (2 : ZMod 23) ^ m = (2 : ZMod 23) ^ (m % 11) := by
    conv_lhs => rw [← Nat.div_add_mod m 11, pow_add, pow_mul]
    have h11 : (2 : ZMod 23) ^ 11 = 1 := by decide
    rw [h11, one_pow, one_mul]
  rw [hper] at h0
  have hlt : m % 11 < 11 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : m % 11 <;> exact absurd h0 (by decide)

theorem mod_two_mul_of_odd_dvd {a d : ℕ} (ha : a % 2 = 1) (hd : d ∣ a) : a % (2 * d) = d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [Nat.mul_mod, h0] at ha; simp at ha
    · exact h1
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
  have heq : d * (2 * t + 1) = d + (2 * d) * t := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hd0 : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; simp at ha
  omega

-- Section 9. The step.

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he ha hlow hs1 hcnt hns n3 n5 n7 n11 n13 => ?_⟩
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
  -- 1. Every prime divisor q of a satisfies 409 <= q (and hence 409 <= a).
  have hq409 : ∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q := by
    intro q hqp hqa
    by_contra hlt
    have hmod := mod_two_mul_of_odd_dvd ha hqa
    by_cases h400 : q ≤ 400
    · by_cases hex : q ∈ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hex
        rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hqp (by norm_num)
        · omega
        · exact n3 hqa
        · exact n5 hqa
        · exact n7 hqa
        · exact absurd hqp (by norm_num)
        · exact absurd hqp (by norm_num)
        · exact n11 hqa
        · exact n13 hqa
        · exact hns 269 (Finset.mem_insert_self _ _) hmod
        · exact hns 271 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hmod
        · exact hns 311 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hmod
        · exact hns 313 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) hmod
        · exact hns 347 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))) hmod
        · exact hns 353 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))) hmod
        · exact hns 383 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))) hmod
      · exact hs1 q hqp.one_lt.le h400 hex hmod
    · have h401 : q = 401 := by
        have hlo : 401 ≤ q := by omega
        have hhi : q ≤ 408 := by omega
        interval_cases q <;> first | rfl | (norm_num at hqp)
      subst h401
      exact hns 401 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))) hmod
  have ha409 : 409 ≤ padicValNat 2 n := by
    obtain ⟨q, hqp, hqa⟩ := Nat.exists_prime_and_dvd (by omega : padicValNat 2 n ≠ 1)
    exact (hq409 q hqp hqa).trans (Nat.le_of_dvd (by omega) hqa)
  -- 2. Forced simple primes: {7, 17, 67, 83, 331, 661}, 5, 11, and (19 ∨ 23).
  obtain ⟨hFP, -, -, -⟩ := forced_e11 hP h3P E ha
  have h5P : 5 ∈ P := five_mem_e11 hP h3P E ha hlow
  have h11P : 11 ∈ P := eleven_mem_e11 hP h3P E ha hlow
  have h19_23 : 19 ∈ P ∨ 23 ∈ P := nineteen_or_twentythree_mem_e11 hP h3P E ha hlow
  have hmem_dvd : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, -, S4, -, -, -, -⟩ := facts hP hK E
  have h17nd : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    S4 17 (by norm_num) (by norm_num) (by decide) hd 67 (hFP (by decide)) (by norm_num)
  have h83nd : ¬ 83 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    S4 83 (by norm_num) (by norm_num) (by decide) hd 331 (hFP (by decide)) (by norm_num)
  have h5nd : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := not_five_dvd_two_pow_add_one ha
  have h11nd : ¬ 11 ∣ 2 ^ padicValNat 2 n + 1 := not_eleven_dvd_two_pow_add_one n5
  have h23nd : ¬ 23 ∣ 2 ^ padicValNat 2 n + 1 := not_twentythree_dvd_two_pow_add_one _
  have hT : ∀ p ∈ (padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2),
      p.Prime ∧ p % 3 = 2 ∧ p ∣ padicValNat 2 n := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
  -- 3. Tighten 3-budget via odd_ledger and split on 19 | n vs not 19 | n (23 | n).
  by_cases h19n : 19 ∣ n
  · have hcnt5 : ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 5 := by
      have h := odd_ledger (j := 5) (T := (padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2))
        (X := {5, 11, 17, 83}) hP h3P E ha hT
        (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h5P
          · exact h11P
          · exact hFP (by decide)
          · exact hFP (by decide))
        (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h5nd
          · exact h11nd
          · exact h17nd
          · exact h83nd)
        (by decide)
      omega
    have hdiv : ∀ p ∈ ({5, 7, 11, 17, 19, 67, 83, 331, 661} : Finset ℕ), p ∣ n := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_dvd 5 h5P
      · exact hmem_dvd 7 (hFP (by decide))
      · exact hmem_dvd 11 h11P
      · exact hmem_dvd 17 (hFP (by decide))
      · exact h19n
      · exact hmem_dvd 67 (hFP (by decide))
      · exact hmem_dvd 83 (hFP (by decide))
      · exact hmem_dvd 331 (hFP (by decide))
      · exact hmem_dvd 661 (hFP (by decide))
    exact (h1 n h hiff he ha ha409 hq409 hs1 hcnt5 hns n3 n5 n7 n11 n13 hdiv).trans (le_max_left _ _)
  · have h23P : 23 ∈ P := h19_23.resolve_left (fun h19P => h19n (hmem_dvd 19 h19P))
    have hcnt4 : ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 := by
      have h := odd_ledger (j := 6) (T := (padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2))
        (X := {5, 11, 17, 23, 83}) hP h3P E ha hT
        (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact h5P
          · exact h11P
          · exact hFP (by decide)
          · exact h23P
          · exact hFP (by decide))
        (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact h5nd
          · exact h11nd
          · exact h17nd
          · exact h23nd
          · exact h83nd)
        (by decide)
      omega
    have hdiv : ∀ p ∈ ({5, 7, 11, 17, 23, 67, 83, 331, 661} : Finset ℕ), p ∣ n := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_dvd 5 h5P
      · exact hmem_dvd 7 (hFP (by decide))
      · exact hmem_dvd 11 h11P
      · exact hmem_dvd 17 (hFP (by decide))
      · exact hmem_dvd 23 h23P
      · exact hmem_dvd 67 (hFP (by decide))
      · exact hmem_dvd 83 (hFP (by decide))
      · exact hmem_dvd 331 (hFP (by decide))
      · exact hmem_dvd 661 (hFP (by decide))
    exact (h2 n h hiff he ha ha409 hq409 hs1 hcnt4 hns n3 n5 n7 n11 n13 h19n hdiv).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2
