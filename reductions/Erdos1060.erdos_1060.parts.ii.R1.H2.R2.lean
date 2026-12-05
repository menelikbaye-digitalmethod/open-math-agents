import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1
import Mathlib

/-!
# Separating powerful and squarefree factors in fibers of k σ(k)

Write a root as a times b, where a contains the full prime powers of exponent
at least two and b consists of the remaining primes. Holding F(a) fixed
also fixes F(b) = n / F(a), and thus b itself: F is injective on squarefree
inputs (Noppakaew and Pongsriiam, *Product of Some Polynomials and Arithmetic
Functions*, J. Integer Sequences 26 (2023), Theorem 12, a = b = 1).
The proof below includes this injectivity and the canonical decomposition.

The two remaining counts concern compatible factorizations of the target
and the multiplicity within a fiber on powerful inputs, respectively.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2
open ArithmeticFunction Finset Filter

private theorem peel_dvd {p : ℕ} (hp : p.Prime) (hlarge : 3 < p)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ q ≤ p) :
    p ∣ ∏ q ∈ s, q * (q + 1) ↔ p ∈ s := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    obtain ⟨hqpr, hle⟩ := hs q hq
    by_contra hn
    have hlt : q < p := lt_of_le_of_ne hle (by rintro rfl; exact hn hq)
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact (not_le.mpr hlt) (Nat.le_of_dvd hqpr.pos hd)
    · have heq : p = q+1 := by have := Nat.le_of_dvd (Nat.succ_pos q) hd; omega
      have hpodd := hp.eq_two_or_odd
      have hqodd := hqpr.eq_two_or_odd
      omega
  · intro h
    exact ⟨p, h, dvd_mul_right _ _⟩

private theorem peel_sets (n : ℕ) (s t : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≤ n) (ht : ∀ q ∈ t, q.Prime ∧ q ≤ n)
    (he : (∏ q ∈ s, q*(q+1)) = ∏ q ∈ t, q*(q+1)) : s = t := by
  induction n generalizing s t with
  | zero =>
    have empty (u : Finset ℕ) (hu : ∀ q ∈ u, q.Prime ∧ q ≤ 0) : u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q h
      have := (hu q h).1.two_le
      have := (hu q h).2
      omega
    rw [empty s hs, empty t ht]
  | succ n ih =>
    by_cases small : n+1 ≤ 3
    · have sub (u : Finset ℕ) (hu : ∀ q ∈ u, q.Prime ∧ q ≤ n+1) :
          u ∈ ({2,3} : Finset ℕ).powerset := by
        apply Finset.mem_powerset.mpr
        intro q h
        have := (hu q h).1.two_le
        have := (hu q h).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have cert : ∀ u ∈ ({2,3} : Finset ℕ).powerset,
          ∀ v ∈ ({2,3} : Finset ℕ).powerset,
          (∏ q ∈ u, q*(q+1)) = (∏ q ∈ v, q*(q+1)) → u = v := by decide
      exact cert s (sub s hs) t (sub t ht) he
    · have hm : n+1 ∈ s ↔ n+1 ∈ t := by
        by_cases pp : (n+1).Prime
        · rw [← peel_dvd pp (by omega) s hs, ← peel_dvd pp (by omega) t ht, he]
        · exact ⟨fun h => (pp (hs _ h).1).elim, fun h => (pp (ht _ h).1).elim⟩
      have bound (u : Finset ℕ) (hu : ∀ q ∈ u, q.Prime ∧ q ≤ n+1) :
          ∀ q ∈ u.erase (n+1), q.Prime ∧ q ≤ n := by
        intro q h
        obtain ⟨hne, hq⟩ := Finset.mem_erase.mp h
        obtain ⟨hp, hle⟩ := hu _ hq
        exact ⟨hp, by omega⟩
      by_cases mem : n+1 ∈ s
      · have mem' := hm.mp mem
        have he' := he
        rw [← Finset.mul_prod_erase s _ mem, ← Finset.mul_prod_erase t _ mem'] at he'
        have pos : 0 < (n+1)*(n+1+1) := by positivity
        have eq := ih _ _ (bound s hs) (bound t ht) (Nat.eq_of_mul_eq_mul_left pos he')
        simpa [mem, mem'] using congrArg (insert (n+1)) eq
      · have mem' := mt hm.mpr mem
        simpa [mem, mem'] using ih _ _ (bound s hs) (bound t ht) (by simpa [mem, mem'] using he)

theorem sigma_mul_inj_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (he : a * sigma 1 a = b * sigma 1 b) : a = b := by
  have repr {m : ℕ} (hm : Squarefree m) :
      m * sigma 1 m = ∏ q ∈ m.primeFactors, q*(q+1) := by
    rw [Finset.prod_mul_distrib, Nat.prod_primeFactors_of_squarefree hm,
      ← isMultiplicative_sigma.prod_primeFactors hm]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hq))
  have bd {m : ℕ} (hm : m ≤ max a b) : ∀ q ∈ m.primeFactors, q.Prime ∧ q ≤ max a b := by
    intro q h
    exact ⟨Nat.prime_of_mem_primeFactors h, (Nat.le_of_mem_primeFactors h).trans hm⟩
  rw [repr ha, repr hb] at he
  have eq := peel_sets _ _ _ (bd (le_max_left a b)) (bd (le_max_right a b)) he
  rw [← Nat.prod_primeFactors_of_squarefree ha, ← Nat.prod_primeFactors_of_squarefree hb, eq]

private theorem factorization_restricted_product {k p : ℕ} {t : Finset ℕ}
    (ht : t ⊆ k.primeFactors) :
    (∏ q ∈ t, q ^ k.factorization q).factorization p =
      if p ∈ t then k.factorization p else 0 := by
  classical
  rw [Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hq)).ne_zero)]
  have hzero : ∀ q ∈ t, q ≠ p → (q ^ k.factorization q).factorization p = 0 := by
    intro q hq hqp
    rw [(Nat.prime_of_mem_primeFactors (ht hq)).factorization_pow]
    exact Finsupp.single_eq_of_ne hqp.symm
  split_ifs with hp
  · rw [Finset.sum_eq_single_of_mem p hp hzero]
    exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (ht hp))
  · exact Finset.sum_eq_zero fun q hq => hzero q hq (fun h => hp (h ▸ hq))

/-- The prime powers of exponent at least two form a coprime factor of a nonzero natural
number. The complementary factor is squarefree. -/
theorem canonical_decomposition {k : ℕ} (hk : k ≠ 0) :
    let c := ∏ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p),
      p ^ k.factorization p
    let s := k / c
    c * s = k ∧ Nat.Coprime c s ∧ Squarefree s ∧
      (∀ p : ℕ, p.Prime → p ∣ c → p ^ 2 ∣ c) := by
  dsimp only
  let T := k.primeFactors.filter (fun p => 2 ≤ k.factorization p)
  let U := k.primeFactors.filter (fun p => ¬ 2 ≤ k.factorization p)
  let c := ∏ p ∈ T, p ^ k.factorization p
  let u := ∏ p ∈ U, p ^ k.factorization p
  change c * (k / c) = k ∧ Nat.Coprime c (k / c) ∧ Squarefree (k / c) ∧
    (∀ p : ℕ, p.Prime → p ∣ c → p ^ 2 ∣ c)
  have hcu : c * u = k :=
    (Finset.prod_filter_mul_prod_filter_not k.primeFactors
      (fun p => 2 ≤ k.factorization p) (fun p => p ^ k.factorization p)).trans
      (Nat.prod_primeFactors_pow_factorization hk).symm
  have hne : c * u ≠ 0 := hcu ▸ hk
  have hc : c ≠ 0 := left_ne_zero_of_mul hne
  have hu : u ≠ 0 := right_ne_zero_of_mul hne
  have hquot : k / c = u := by
    rw [← hcu, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc)]
  have hcf (p : ℕ) : c.factorization p = if p ∈ T then k.factorization p else 0 :=
    factorization_restricted_product (Finset.filter_subset _ _)
  have huf (p : ℕ) : u.factorization p = if p ∈ U then k.factorization p else 0 :=
    factorization_restricted_product (Finset.filter_subset _ _)
  have hcMem {p : ℕ} (hp : p.Prime) (hpc : p ∣ c) : p ∈ T := by
    have hpos := (hp.dvd_iff_one_le_factorization hc).mp hpc
    by_contra hn
    simp [hcf p, hn] at hpos
  rw [hquot]
  refine ⟨hcu, Nat.coprime_of_dvd ?_, Nat.squarefree_of_factorization_le_one hu ?_, ?_⟩
  · intro p hp hpc hpu
    have hle := (Finset.mem_filter.mp (hcMem hp hpc)).2
    have hnot : p ∉ U := fun h => (Finset.mem_filter.mp h).2 hle
    have hpos := (hp.dvd_iff_one_le_factorization hu).mp hpu
    simp [huf p, hnot] at hpos
  · intro p
    rw [huf p]
    split_ifs with hp
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
    · exact Nat.zero_le _
  · intro p hp hpc
    have hpT := hcMem hp hpc
    rw [hp.pow_dvd_iff_le_factorization hc, hcf p, if_pos hpT]
    exact (Finset.mem_filter.mp hpT).2

/-- Number of distinct compatible factors t of the target. -/
def H1 : Prop :=
  let F := fun k : ℕ => k * sigma 1 k
  ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
    (((n.divisors.filter fun t =>
      ∃ c ∈ t.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ F c = t ∧
        ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ F b = n/t).card : ℕ) : ℝ)
      ≤ (Real.log n)^a

/-- Multiplicity on powerful inputs for positive targets t dividing n. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ n.divisors,
    (((t.divisors.filter fun c =>
        (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ c * sigma 1 c = t).card : ℕ) : ℝ)
      ≤ (Real.log n)^b

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb, eventually_ge_atTop 1] with n hA hB hn
  let F := fun k : ℕ => k * sigma 1 k
  let S := n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ F k = n
  let T := fun t : ℕ => t.divisors.filter fun c =>
    (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ F c = t
  let U := n.divisors.filter fun t =>
    ∃ c ∈ t.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ F c = t ∧
      ∃ s ∈ (n/t).divisors, Squarefree s ∧ c.Coprime s ∧ F s = n/t
  let core := fun k : ℕ => ∏ p ∈ k.primeFactors.filter (fun q => 2 ≤ k.factorization q), p ^ k.factorization p
  change (U.card : ℝ) ≤ (Real.log n)^a at hA
  change ∀ t ∈ n.divisors, ((T t).card : ℝ) ≤ (Real.log n)^b at hB
  have part (k : ℕ) (hk : k ∈ S) :
      F (core k) ∈ U ∧ core k ∈ T (F (core k)) ∧ Squarefree (k/core k) ∧
      F (k/core k) = n/F (core k) ∧ core k * (k/core k) = k := by
    have hFk : F k = n := (mem_filter.mp hk).2.2
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [F] at hFk
      omega
    obtain ⟨hcs, hcop, hsf, hpow⟩ := canonical_decomposition hk0
    change core k * (k/core k) = k at hcs
    let c := core k
    let s := k/c
    have hc : c ≠ 0 := fun e => hk0 (by rw [← hcs]; change c*s = 0; rw [e, zero_mul])
    have hs : s ≠ 0 := fun e => hk0 (by rw [← hcs]; change c*s = 0; rw [e, mul_zero])
    have hne (m : ℕ) (hm : m ≠ 0) : F m ≠ 0 := Nat.mul_ne_zero hm (sigma_pos 1 m hm).ne'
    have hprod : F c * F s = n := by
      calc
        F c * F s = F (c*s) := by
          dsimp only [F]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
          ring
        _ = n := hcs ▸ hFk
    have hdiv : F s = n / F c := by
      rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (hne c hc))]
    have hcF : c ∈ (F c).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right c _, hne c hc⟩
    have hpow' : ∀ p ∈ c.primeFactors, p^2 ∣ c :=
      fun p hp => hpow p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hsF : s ∈ (n / F c).divisors := by
      rw [← hdiv]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right s _, hne s hs⟩
    have htarget : F c ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨⟨F s, hprod.symm⟩, by omega⟩
    exact ⟨mem_filter.mpr ⟨htarget, c, hcF, hpow', rfl, s, hsF, hsf, hcop, hdiv⟩,
      mem_filter.mpr ⟨hcF, hpow', rfl⟩, hsf, hdiv, hcs⟩
  let key (k : ℕ) : Σ _ : ℕ, ℕ := ⟨F (core k), core k⟩
  have hcount : S.card ≤ (U.sigma T).card := by
    apply card_le_card_of_injOn key
    · intro k hk
      exact mem_sigma.mpr ⟨(part k hk).1, (part k hk).2.1⟩
    · intro i hi j hj he
      have hc : core i = core j := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) he
      obtain ⟨_, _, hsi, hFi, ei⟩ := part i hi
      obtain ⟨_, _, hsj, hFj, ej⟩ := part j hj
      have heq : F (i/core i) = F (j/core j) := by rw [hFi, hFj, hc]
      have hs := sigma_mul_inj_of_squarefree hsi hsj heq
      exact ei.symm.trans ((congrArg₂ Nat.mul hc hs).trans ej)
  change (S.card : ℝ) ≤ _
  calc
    (S.card : ℝ) ≤ (U.sigma T).card := by exact_mod_cast hcount
    _ = ∑ t ∈ U, ((T t).card : ℝ) := by simp [Finset.card_sigma]
    _ ≤ ∑ _t ∈ U, (Real.log n)^b :=
      sum_le_sum fun t ht => hB t (mem_filter.mp ht).1
    _ = (U.card : ℝ) * (Real.log n)^b := by simp
    _ ≤ (Real.log n)^a * (Real.log n)^b :=
      mul_le_mul_of_nonneg_right hA (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _)
    _ = (Real.log n)^(a+b) := (pow_add _ _ _).symm

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2

