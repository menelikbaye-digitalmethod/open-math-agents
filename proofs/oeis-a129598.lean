import OMAStatements.S_oeis_a129598
import Mathlib

/-!
Proof of Conjecture 2 of OEIS A129598: for `n > 1`, `n * gpf(n)` divides A050399(n), the least
`k ≥ 1` with `gcd (φ k) k = n`.

Write `g k = gcd (φ k) k`. For a prime `q`, `v_q (φ k) = (v_q k - 1) + Σ_{s ∣ k prime} v_q (s - 1)`,
so `v_q (g k) = v_q k` when some prime `s ∣ k` has `q ∣ s - 1` (`q` is witnessed), and
`v_q k - 1` otherwise.

Let `k` be least with `g k = n` and `p = gpf(n)`. If `p^(v_p n + 1) ∤ k`, then `p` is witnessed:
the set `W` of primes `w ∣ k` with `p ∣ w - 1` is nonempty. Such `w` exceed `p`, so they do not
divide `n` and occur in `k` to the first power. Drop `W`: let `P'` be the other prime factors of
`k`, `B'` those not witnessed inside `P'`, and `k' = n * ∏ B'`. Then `g k' = n`, and
`k' * ∏ W ∣ k * ∏ R`, where `R` are the primes that lost all their witnesses. Each `r ∈ R`
divides some `w - 1`, so `∏ R ≤ ∏ (w - 1) < ∏ W`, hence `k' < k`, contradicting minimality.
-/

namespace OMA.A129598Proof

open OMA.S_oeis_a129598
open Classical

/-- `q` is witnessed in `S`: some member `s` has `q ∣ s - 1`. -/
def wit (S : Finset ℕ) (q : ℕ) : Prop := ∃ s ∈ S, q ∣ s - 1

theorem fact_totient (k : ℕ) (hk : k ≠ 0) (q : ℕ) :
    (Nat.totient k).factorization q =
      (k.factorization q - 1) + ∑ s ∈ k.primeFactors, (s - 1).factorization q := by
  rw [Nat.totient_eq_prod_factorization hk, Finsupp.prod, Nat.support_factorization]
  rw [Nat.factorization_prod]
  · rw [Finsupp.finsetSum_apply]
    have : ∀ s ∈ k.primeFactors, (s ^ (k.factorization s - 1) * (s - 1)).factorization q
        = (if s = q then k.factorization s - 1 else 0) + (s - 1).factorization q := by
      intro s hs
      have hp := Nat.prime_of_mem_primeFactors hs
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by have := hp.two_le; omega)]
      rw [Finsupp.add_apply, Nat.factorization_pow, hp.factorization]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have : k.factorization q = 0 := Finsupp.notMem_support_iff.1 (by
        rwa [Nat.support_factorization])
      simp [this]
  · intro s hs
    have hp := Nat.prime_of_mem_primeFactors hs
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by have := hp.two_le; omega)

theorem sum_pos_iff (k q : ℕ) (hq : q.Prime) :
    0 < ∑ s ∈ k.primeFactors, (s - 1).factorization q ↔ wit k.primeFactors q := by
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    have hp := Nat.prime_of_mem_primeFactors hs
    exact (hq.dvd_iff_one_le_factorization (by have := hp.two_le; omega)).2 h
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    have hp := Nat.prime_of_mem_primeFactors hs
    exact (hq.dvd_iff_one_le_factorization (by have := hp.two_le; omega)).1 h

/-- Valuation of `gcd (φ k) k`. -/
theorem fact_g (k : ℕ) (hk : k ≠ 0) (q : ℕ) (hq : q.Prime) :
    (Nat.gcd (Nat.totient k) k).factorization q =
      if wit k.primeFactors q then k.factorization q else k.factorization q - 1 := by
  rw [Nat.factorization_gcd (by simpa [Nat.totient_eq_zero] using hk) hk, Finsupp.inf_apply,
    fact_totient k hk]
  have := sum_pos_iff k q hq
  split_ifs with h
  · have := this.2 h; omega
  · have : ¬ 0 < _ := fun h' => h (this.1 h'); omega

/-- Valuations of a product of distinct primes. -/
theorem fact_prod (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime) (q : ℕ) :
    (∏ s ∈ S, s).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun s hs => (hS s hs).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun s hs => by rw [(hS s hs).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q (fun _ => 1)

theorem prod_ne_zero (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime) : (∏ s ∈ S, s) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun s hs => (hS s hs).ne_zero)

/-- `A111089 n` is the largest prime factor of `n` when `n > 1`. -/
theorem gpf_spec (n : ℕ) (hn : 1 < n) :
    (A111089 n).Prime ∧ A111089 n ∣ n ∧ ∀ q, q.Prime → q ∣ n → q ≤ A111089 n := by
  have hne : (2 * n).primeFactors.Nonempty :=
    ⟨2, Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 n, by omega⟩⟩
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
  have hle : ∀ q, q.Prime → q ∣ n → q ≤ A111089 n := fun q hq hqn =>
    Finset.le_sup (f := id)
      (Nat.mem_primeFactors.2 ⟨hq, dvd_mul_of_dvd_right hqn 2, by omega⟩)
  have hA : A111089 n = p := hpe
  rw [Nat.mem_primeFactors] at hp
  refine ⟨hA ▸ hp.1, ?_, hle⟩
  rw [hA]
  rcases (Nat.Prime.dvd_mul hp.1).1 hp.2.1 with h2 | h2
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 h2
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have := hle _ hm (Nat.minFac_dvd n)
    have := hm.two_le
    have hm2 : n.minFac = 2 := by omega
    rw [hp2, ← hm2]; exact Nat.minFac_dvd n
  · exact h2

theorem main (n : ℕ) (hn : 1 < n) : a n ∣ A050399 n := by
  obtain ⟨hpp, hpn, hple⟩ := gpf_spec n hn
  set p := A111089 n with hpdef
  unfold a A050399
  set S := {k : ℕ | 0 < k ∧ A009195 k = n} with hS
  rcases Set.eq_empty_or_nonempty S with he | hne
  · rw [he, Nat.sInf_empty]; exact dvd_zero _
  have hkS := Nat.sInf_mem hne
  set k := sInf S with hkdef
  have hmin : ∀ m ∈ S, k ≤ m := fun m hm => Nat.sInf_le hm
  obtain ⟨hk0, hg⟩ := hkS
  have hk : k ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hnk : n ∣ k := hg ▸ Nat.gcd_dvd_right _ _
  set P := k.primeFactors with hP
  have hv : ∀ q, q.Prime → n.factorization q =
      if wit P q then k.factorization q else k.factorization q - 1 := by
    intro q hq; rw [← fact_g k hk q hq]; unfold A009195 at hg; rw [hg]
  have hnle : ∀ q, q.Prime → n.factorization q ≤ k.factorization q := by
    intro q hq; rw [hv q hq]; split_ifs <;> omega
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hn0 hpp.ne_zero) hk, Finsupp.le_def]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  rw [Nat.factorization_mul hn0 hpp.ne_zero, Finsupp.add_apply, hpp.factorization,
    Finsupp.single_apply]
  by_cases hqp : p = q
  swap
  · simp only [hqp, if_false]; have := hnle q hq; omega
  subst hqp
  simp only [if_true]
  by_contra hlt
  have hpk : p ∣ k := hpn.trans hnk
  have hkp : 1 ≤ k.factorization p := (hpp.dvd_iff_one_le_factorization hk).1 hpk
  have hwp : wit P p := by
    by_contra hw
    have := hv p hpp
    rw [if_neg hw] at this
    omega
  -- the construction
  set W := P.filter (fun r => p ∣ r - 1) with hW
  set P' := P.filter (fun r => ¬ p ∣ r - 1) with hP'
  set B' := P'.filter (fun r => ¬ wit P' r) with hB'
  set R := P'.filter (fun r => wit P r ∧ ¬ wit P' r) with hR
  have hPprime : ∀ s ∈ P, s.Prime := fun s hs => Nat.prime_of_mem_primeFactors hs
  have hWprime : ∀ s ∈ W, s.Prime := fun s hs => hPprime s (Finset.mem_filter.1 hs).1
  have hB'prime : ∀ s ∈ B', s.Prime :=
    fun s hs => hPprime s (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1
  have hRprime : ∀ s ∈ R, s.Prime :=
    fun s hs => hPprime s (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1
  have hwitmono : ∀ r, wit P' r → wit P r := by
    rintro r ⟨s, hs, h⟩; exact ⟨s, (Finset.mem_filter.1 hs).1, h⟩
  -- primes of `n` lie in `P'`
  have f1 : ∀ r, r.Prime → n.factorization r ≠ 0 → r ∈ P' := by
    intro r hr hnr
    have hrn : r ∣ n := Nat.dvd_of_factorization_pos hnr
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hr, hrn.trans hnk, hk⟩, ?_⟩
    intro hd
    have := Nat.le_of_dvd (by have := hr.two_le; omega) hd
    have := hple r hr hrn
    have := hr.two_le
    omega
  -- primes of `k` not dividing `n` are unwitnessed and simple
  have f2 : ∀ r ∈ P, n.factorization r = 0 → ¬ wit P r ∧ k.factorization r = 1 := by
    intro r hrP hnr
    have hr := hPprime r hrP
    have h1 : 1 ≤ k.factorization r :=
      (hr.dvd_iff_one_le_factorization hk).1 (Nat.dvd_of_mem_primeFactors hrP)
    have := hv r hr
    split_ifs at this with hw
    · omega
    · exact ⟨hw, by omega⟩
  have f3 : ∀ w ∈ W, n.factorization w = 0 := by
    intro w hwW
    by_contra hnw
    have := f1 w (hWprime w hwW) hnw
    exact (Finset.mem_filter.1 this).2 (Finset.mem_filter.1 hwW).2
  set k' := n * ∏ r ∈ B', r with hk'
  have hB0 := prod_ne_zero B' hB'prime
  have hk'0 : k' ≠ 0 := mul_ne_zero hn0 hB0
  have hk'fact : ∀ q, k'.factorization q = n.factorization q + if q ∈ B' then 1 else 0 := by
    intro q
    rw [hk', Nat.factorization_mul hn0 hB0, Finsupp.add_apply, fact_prod B' hB'prime]
  have hPk' : k'.primeFactors = P' := by
    ext r
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hk'fact]
    constructor
    · intro h
      by_cases hnr : n.factorization r = 0
      · rw [hnr] at h
        split_ifs at h with hb
        · exact (Finset.mem_filter.1 hb).1
        · simp at h
      · have hr : r.Prime := by
          by_contra hr; exact hnr (Nat.factorization_eq_zero_of_not_prime _ hr)
        exact f1 r hr hnr
    · intro hr
      by_cases hnr : n.factorization r = 0
      · have hrP := (Finset.mem_filter.1 hr).1
        have := (f2 r hrP hnr).1
        have hb : r ∈ B' := Finset.mem_filter.2 ⟨hr, fun h => this (hwitmono r h)⟩
        simp [hb]
      · omega
  have hgk' : Nat.gcd (Nat.totient k') k' = n := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_right _ (by omega)).ne' hn0
    intro q
    by_cases hq : q.Prime
    swap
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    rw [fact_g k' hk'0 q hq, hPk', hk'fact]
    by_cases hqP' : q ∈ P'
    · by_cases hw : wit P' q
      · have : q ∉ B' := fun h => (Finset.mem_filter.1 h).2 hw
        simp [hw, this]
      · have : q ∈ B' := Finset.mem_filter.2 ⟨hqP', hw⟩
        simp [hw, this]
    · have hnq : n.factorization q = 0 := by
        by_contra h; exact hqP' (f1 q hq h)
      have : q ∉ B' := fun h => hqP' (Finset.mem_filter.1 h).1
      simp only [this, if_false, hnq]
      split_ifs <;> rfl
  -- `k' < k`
  have hW0 := prod_ne_zero W hWprime
  have hR0 := prod_ne_zero R hRprime
  have hdiv1 : k' * ∏ w ∈ W, w ∣ k * ∏ r ∈ R, r := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hk'0 hW0) (mul_ne_zero hk hR0),
      Finsupp.le_def]
    intro q
    rw [Nat.factorization_mul hk'0 hW0, Nat.factorization_mul hk hR0, Finsupp.add_apply,
      Finsupp.add_apply, hk'fact, fact_prod W hWprime, fact_prod R hRprime]
    by_cases hq : q.Prime
    swap
    · have h1 : q ∉ B' := fun h => hq (hB'prime q h)
      have h2 : q ∉ W := fun h => hq (hWprime q h)
      simp [Nat.factorization_eq_zero_of_not_prime _ hq, h1, h2]
    by_cases hqW : q ∈ W
    · have hqP := (Finset.mem_filter.1 hqW).1
      have hnq := f3 q hqW
      have := (f2 q hqP hnq).2
      have h1 : q ∉ B' := fun h =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 (Finset.mem_filter.1 hqW).2
      simp only [h1, hqW, if_false, if_true]
      omega
    · simp only [hqW, if_false]
      have := hv q hq
      by_cases hqB : q ∈ B'
      · have hqP' := (Finset.mem_filter.1 hqB).1
        have hw' := (Finset.mem_filter.1 hqB).2
        have hqP := (Finset.mem_filter.1 hqP').1
        have h1 : 1 ≤ k.factorization q :=
          (hq.dvd_iff_one_le_factorization hk).1 (Nat.dvd_of_mem_primeFactors hqP)
        by_cases hw : wit P q
        · have : q ∈ R := Finset.mem_filter.2 ⟨hqP', hw, hw'⟩
          simp only [hqB, this, if_true]
          rw [if_pos hw] at *
          omega
        · have : q ∉ R := fun h => hw (Finset.mem_filter.1 h).2.1
          simp only [hqB, this, if_true, if_false]
          rw [if_neg hw] at *
          omega
      · simp only [hqB, if_false]
        have := hnle q hq
        omega
  have hdiv2 : ∏ r ∈ R, r ∣ ∏ w ∈ W, (w - 1) := by
    apply Finset.prod_primes_dvd
    · intro r hr; exact (hRprime r hr).prime
    · intro r hr
      obtain ⟨hrP', hw, hw'⟩ := Finset.mem_filter.1 hr
      obtain ⟨s, hs, hrs⟩ := hw
      have hsW : s ∈ W := by
        refine Finset.mem_filter.2 ⟨hs, ?_⟩
        by_contra hps
        exact hw' ⟨s, Finset.mem_filter.2 ⟨hs, hps⟩, hrs⟩
      exact hrs.trans (Finset.dvd_prod_of_mem (fun w => w - 1) hsW)
  have hWne : W.Nonempty := by
    obtain ⟨s, hs, h⟩ := hwp
    exact ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩
  have hlt3 : ∏ w ∈ W, (w - 1) < ∏ w ∈ W, w := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro w hw; have := (hWprime w hw).two_le; omega
    · intro w hw; have := (hWprime w hw).two_le; omega
    · exact hWne
  have hpos3 : 0 < ∏ w ∈ W, (w - 1) :=
    Finset.prod_pos (fun w hw => by have := (hWprime w hw).two_le; omega)
  have hle1 := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hR0)) hdiv1
  have hle2 := Nat.le_of_dvd hpos3 hdiv2
  have hlt4 : k' * ∏ w ∈ W, w < k * ∏ w ∈ W, w :=
    lt_of_le_of_lt hle1 (lt_of_le_of_lt (Nat.mul_le_mul_left k hle2)
      (Nat.mul_lt_mul_of_pos_left hlt3 (by omega)))
  have hk'lt : k' < k := Nat.lt_of_mul_lt_mul_right hlt4
  have hk'S : k' ∈ S := ⟨Nat.pos_of_ne_zero hk'0, hgk'⟩
  have := hmin k' hk'S
  omega

end OMA.A129598Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a129598.main := by
  intro n hn
  exact OMA.A129598Proof.main n hn
