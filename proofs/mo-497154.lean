import OMAStatements.S_mo_497154
import Mathlib

open OMA.S_mo_497154

namespace OMA.P_mo_497154

-- 1. Relate (pp n).primeFactors and (sqf n).primeFactors to n.primeFactors
private lemma pp_primeFactors (n : ℕ) :
    (pp n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  unfold pp
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp hdvd
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqp
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp'
    subst heq
    exact Finset.mem_filter.mp hpS
  · rintro ⟨hq_mem, h2⟩
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    refine ⟨hq, ?_, ?_⟩
    · have hmem : q ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p) :=
        Finset.mem_filter.mpr ⟨hq_mem, h2⟩
      have hdvd1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
      exact dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ hmem)
    · rw [Finset.prod_ne_zero_iff]
      intro p hpS
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      exact pow_ne_zero _ hp_prime.ne_zero

private lemma sqf_primeFactors (n : ℕ) :
    (sqf n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = 1) := by
  unfold sqf
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp hdvd
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
    subst heq
    exact Finset.mem_filter.mp hpS
  · rintro ⟨hq_mem, h1⟩
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    refine ⟨hq, ?_, ?_⟩
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq_mem, h1⟩)
    · rw [Finset.prod_ne_zero_iff]
      intro p hpS
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).ne_zero

private lemma card_pp_add_card_sqf (n : ℕ) :
    (pp n).primeFactors.card + (sqf n).primeFactors.card = n.primeFactors.card := by
  rw [pp_primeFactors, sqf_primeFactors]
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hp
    have hpos : 0 < n.factorization p := by
      rw [Nat.mem_primeFactors] at hp
      exact Nat.Prime.factorization_pos_of_dvd hp.1 hp.2.2 hp.2.1
    by_cases h2 : 2 ≤ n.factorization p
    · exact Or.inl ⟨hp, h2⟩
    · exact Or.inr ⟨hp, by omega⟩

-- 2. Elementary telescoping bound: ∑_{k=2}^{N} 1/k^2 ≤ 1
private lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N < 1
    · have : N = 0 := by omega
      subst this; simp
    · have hle : ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤
          ∑ k ∈ Finset.Icc 2 (N + 1), ((1 : ℝ) / (k - 1 : ℝ) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < k := by positivity
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne']
        have hnum : 1 * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        gcongr
        nlinarith
      -- Telescoping sum = 1 - 1 / (N + 1) ≤ 1
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Icc 2 M, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ihM =>
          have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihM]
          push_cast
          ring
      have h1 := htele (N + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith

-- 3. Count of multiples of d in Icc 1 x is x / d
private lemma card_multiples_Icc (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hbij : ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = (Finset.Icc 1 (x / d)).card := by
    refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left k hd]
      refine ⟨?_, Nat.le_div_iff_mul_le hd |>.mpr (by rw [mul_comm]; exact h2)⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_filter] at hn₁ hn₂
      obtain ⟨k₁, rfl⟩ := hn₁.2
      obtain ⟨k₂, rfl⟩ := hn₂.2
      rw [Nat.mul_div_cancel_left k₁ hd, Nat.mul_div_cancel_left k₂ hd] at h
      rw [h]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      have := (Nat.le_div_iff_mul_le hd).mp hk.2
      linarith
  rw [hbij]; simp

-- 4. Markov bound on powerful prime factors: ∑_{n=1}^x ω(pp n) ≤ x
private lemma sum_card_pp_le (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ)) ≤ (x : ℝ) := by
  -- For n ∈ Icc 1 x, (pp n).primeFactors ⊆ (Icc 2 x).filter (fun p => p ^ 2 ∣ n)
  have hle1 : ∀ n ∈ Finset.Icc 1 x,
      (pp n).primeFactors.card ≤ ((Finset.Icc 2 x).filter (fun p => p ^ 2 ∣ n)).card := by
    intro n hn
    rw [pp_primeFactors]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp hn ⊢
    obtain ⟨⟨hp_prime, hpn, hn0⟩, h2⟩ := hp
    have hpdvd : p ^ 2 ∣ n := by
      have : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      exact dvd_trans (Nat.pow_dvd_pow p h2) this
    have hple : p ≤ x := le_trans (Nat.le_of_dvd (by omega) hpn) hn.2
    exact ⟨⟨hp_prime.two_le, hple⟩, hpdvd⟩
  calc (∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 x, (((Finset.Icc 2 x).filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
        refine Finset.sum_le_sum fun n hn => by exact_mod_cast hle1 n hn
    _ = ∑ n ∈ Finset.Icc 1 x, ∑ p ∈ Finset.Icc 2 x, (if p ^ 2 ∣ n then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n _ => by simp [Finset.sum_boole]
    _ = ∑ p ∈ Finset.Icc 2 x, ∑ n ∈ Finset.Icc 1 x, (if p ^ 2 ∣ n then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ p ∈ Finset.Icc 2 x, ((x / p ^ 2 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp2 : 0 < p ^ 2 := by have := (Finset.mem_Icc.mp hp).1; positivity
        simp only [Finset.sum_boole, card_multiples_Icc x (p ^ 2) hp2]
    _ ≤ ∑ p ∈ Finset.Icc 2 x, (x : ℝ) * (1 / ((p : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by have := (Finset.mem_Icc.mp hp).1; positivity
        rw [mul_one_div, le_div_iff₀ hp_pos]
        have hmul : (x / p ^ 2) * p ^ 2 ≤ x := Nat.div_mul_le_self x (p ^ 2)
        exact_mod_cast hmul
    _ = (x : ℝ) * ∑ p ∈ Finset.Icc 2 x, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (x : ℝ) * 1 := by
        gcongr; exact sum_inv_sq_le_one x
    _ = (x : ℝ) := mul_one _

-- 5. Divergent prime reciprocal sum: for any B : ℝ, ∃ finite set S of primes with B ≤ ∑ p ∈ S, 1/p
private lemma exists_finset_primes_sum_ge (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  by_contra hall
  push_neg at hall
  have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
    apply summable_of_sum_le (c := max B 0)
    · intro p; positivity
    · intro F
      let S : Finset ℕ := F.image (fun p : Nat.Primes => (p : ℕ))
      have hS_prime : ∀ p ∈ S, p.Prime := by
        intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        exact q.2
      have heq : ∑ p ∈ F, (1 : ℝ) / (p : ℕ) = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
      rw [heq]
      exact le_trans (le_of_lt (hall S hS_prime)) (le_max_left B 0)
  exact Nat.Primes.not_summable_one_div hsum

-- 6. Chebyshev/Turán bound for a fixed finite set of primes S
private lemma chebyshev_omega_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (M : ℕ) (hT : 2 * (M : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ))
    (hTpos : 0 < ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) (x : ℕ) :
    (((Finset.Icc 1 x).filter (fun n => n.primeFactors.card < M)).card : ℝ) *
        ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) / 2) ^ 2 ≤
      (x : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
        2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * (S.card : ℝ) := by
  set T : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  let f : ℕ → ℝ := fun n => ∑ p ∈ S, (if p ∣ n then (1 : ℝ) else 0)
  -- For n ∈ Icc 1 x with n.primeFactors.card < M, f n ≤ n.primeFactors.card < M ≤ T/2
  have hf_le : ∀ n ∈ Finset.Icc 1 x, f n ≤ (n.primeFactors.card : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hcard : f n = ((S.filter (fun p => p ∣ n)).card : ℝ) := by
      simp [f, Finset.sum_boole]
    rw [hcard]
    have hsub : S.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hS p hp.1, hp.2, hn0⟩
    exact_mod_cast Finset.card_le_card hsub
  -- Step A: Lower bound ∑_{n=1}^x (f n - T)^2 by filter card * (T/2)^2
  have hlow : (((Finset.Icc 1 x).filter (fun n => n.primeFactors.card < M)).card : ℝ) * (T / 2) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 x, (f n - T) ^ 2 := by
    calc (((Finset.Icc 1 x).filter (fun n => n.primeFactors.card < M)).card : ℝ) * (T / 2) ^ 2
        = ∑ _n ∈ (Finset.Icc 1 x).filter (fun n => n.primeFactors.card < M), (T / 2) ^ 2 := by
          simp
      _ ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n.primeFactors.card < M), (f n - T) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_filter] at hn
          have h1 : f n ≤ (n.primeFactors.card : ℝ) := hf_le n hn.1
          have h2 : (n.primeFactors.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hn.2
          have h3 : T / 2 ≤ T - f n := by linarith
          nlinarith
      _ ≤ ∑ n ∈ Finset.Icc 1 x, (f n - T) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  -- Step B: First moment ∑ f n ≥ x * T - S.card
  have hfirst : (x : ℝ) * T - (S.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, f n := by
    have hswap : ∑ n ∈ Finset.Icc 1 x, f n = ∑ p ∈ S, ((x / p : ℕ) : ℝ) := by
      simp only [f]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.sum_boole, card_multiples_Icc x p (hS p hp).pos]
    rw [hswap]
    have hterm : ∀ p ∈ S, (x : ℝ) * (1 / (p : ℝ)) - 1 ≤ ((x / p : ℕ) : ℝ) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hp_pos]
      have hlt : x < (x / p + 1) * p := by
        have := Nat.div_add_mod x p
        have := Nat.mod_lt x (hS p hp).pos
        nlinarith
      have hle : (x : ℝ) ≤ ((x / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast le_of_lt hlt
      push_cast at hle
      linarith
    calc (x : ℝ) * T - (S.card : ℝ)
        = ∑ p ∈ S, ((x : ℝ) * (1 / (p : ℝ)) - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [T]
      _ ≤ ∑ p ∈ S, ((x / p : ℕ) : ℝ) := Finset.sum_le_sum hterm
  -- Step C: Second moment ∑ (f n)^2 ≤ x * T + x * T^2
  have hsecond : ∑ n ∈ Finset.Icc 1 x, (f n) ^ 2 ≤ (x : ℝ) * T + (x : ℝ) * T ^ 2 := by
    have hexpand : ∀ n : ℕ, (f n) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      intro n
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap2 : ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 x, ∑ q ∈ S, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
        ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Finset.Icc 1 x, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap2]
    have hbound_pq : ∀ p ∈ S, ∀ q ∈ S,
        ∑ n ∈ Finset.Icc 1 x, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
          (if p = q then (x : ℝ) * (1 / (p : ℝ)) else (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        simp only [and_self, ↓reduceIte, Finset.sum_boole, card_multiples_Icc x p (hS p hp).pos]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
        rw [mul_one_div, le_div_iff₀ hp_pos]
        exact_mod_cast Nat.div_mul_le_self x p
      · simp only [if_neg hpq]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
        have hiff : ∀ n : ℕ, (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n := fun n =>
          ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
           fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
        simp_rw [hiff]
        have hpq_pos : 0 < p * q := Nat.mul_pos (hS p hp).pos (hS q hq).pos
        simp only [Finset.sum_boole, card_multiples_Icc x (p * q) hpq_pos]
        have hpq_r : (0 : ℝ) < (p : ℝ) * (q : ℝ) := by exact_mod_cast hpq_pos
        have hmul : (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) = (x : ℝ) / ((p : ℝ) * (q : ℝ)) := by ring
        rw [hmul, le_div_iff₀ hpq_r]
        exact_mod_cast Nat.div_mul_le_self x (p * q)
    calc ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Finset.Icc 1 x, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ S, ∑ q ∈ S,
            (if p = q then (x : ℝ) * (1 / (p : ℝ)) else (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hbound_pq p hp q hq
      _ ≤ ∑ p ∈ S, ∑ q ∈ S,
            ((if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) + (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
          split_ifs
          · have : (0 : ℝ) ≤ (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) := by positivity
            linarith
          · linarith
      _ = (∑ p ∈ S, ∑ q ∈ S, if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) +
          (∑ p ∈ S, ∑ q ∈ S, (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (x : ℝ) * T + (x : ℝ) * T ^ 2 := by
          have h1 : ∑ p ∈ S, ∑ q ∈ S, (if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) = (x : ℝ) * T := by
            have : ∀ p ∈ S, ∑ q ∈ S, (if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) = (x : ℝ) * (1 / (p : ℝ)) := by
              intro p hp; simp [hp]
            rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
          have h2 : ∑ p ∈ S, ∑ q ∈ S, (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) = (x : ℝ) * T ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
            rw [← Finset.mul_sum]
            ring
          rw [h1, h2]
  -- Combine Steps A, B, C!
  have hexp : ∑ n ∈ Finset.Icc 1 x, (f n - T) ^ 2 =
      (∑ n ∈ Finset.Icc 1 x, (f n) ^ 2) - 2 * T * (∑ n ∈ Finset.Icc 1 x, f n) + (x : ℝ) * T ^ 2 := by
    have hcongr : ∀ n ∈ Finset.Icc 1 x, (f n - T) ^ 2 = (f n) ^ 2 - 2 * T * f n + T ^ 2 := by
      intro n _; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Nat.card_Icc]
  have hvar : ∑ n ∈ Finset.Icc 1 x, (f n - T) ^ 2 ≤ (x : ℝ) * T + 2 * T * (S.card : ℝ) := by
    rw [hexp]
    nlinarith
  exact le_trans hlow hvar

-- 7. Main theorem!
theorem main_proof :
    Filter.Tendsto (fun x : ℕ => (cnt x : ℝ) / x) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose K with 1 / K < ε / 3
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ (1 : ℝ) / (K : ℝ) < ε / 3 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
    refine ⟨max K 1, le_max_right _ _, ?_⟩
    have hKpos : (0 : ℝ) < (max K 1 : ℕ) := by positivity
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]
    have hle : (K : ℝ) ≤ (max K 1 : ℕ) := by exact_mod_cast le_max_left K 1
    have hlt : 3 / ε < (max K 1 : ℕ) := lt_of_lt_of_le hK hle
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  -- Choose finite set of primes S with T = ∑ 1/p ≥ max (4 * K) (12 / ε)
  obtain ⟨S, hS_prime, hS_sum⟩ := exists_finset_primes_sum_ge (max (4 * (K : ℝ)) (12 / ε))
  set T : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hT_4K : 4 * (K : ℝ) ≤ T := le_trans (le_max_left _ _) hS_sum
  have hT_eps : 12 / ε ≤ T := le_trans (le_max_right _ _) hS_sum
  have hT_pos : 0 < T := by
    have : 0 < 12 / ε := by positivity
    linarith
  have h4divT : 4 / T ≤ ε / 3 := by
    rw [div_le_div_iff₀ hT_pos (by norm_num : (0 : ℝ) < 3)]
    have := (div_le_iff₀ hε).mp hT_eps
    linarith
  -- Choose N₀ so that (1 + 8 * S.card / T) / x < ε / 3 for all x ≥ N₀
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * (1 + 8 * (S.card : ℝ) / T) / ε)
  refine ⟨max N₀ 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  -- cnt x ≤ x - 1 ≤ x
  have hcnt_le : cnt x ≤ x := by
    unfold cnt
    calc ((Finset.Icc 2 x).filter _).card ≤ (Finset.Icc 2 x).card := Finset.card_filter_le _ _
      _ = x - 1 := by simp
      _ ≤ x := by omega
  have hcnt_le_r : (cnt x : ℝ) / (x : ℝ) ≤ 1 := by
    rw [div_le_one hx_pos]; exact_mod_cast hcnt_le
  -- Bound the bad set: (Icc 1 x) \ ((Icc 2 x).filter good) ⊆ {1} ∪ {A(n) ≥ K} ∪ {ω(n) < 2*K}
  let good (n : ℕ) : Prop := (pp n).primeFactors.card < (sqf n).primeFactors.card
  let bad1 := (Finset.Icc 1 x).filter (fun n => K ≤ (pp n).primeFactors.card)
  let bad2 := (Finset.Icc 1 x).filter (fun n => n.primeFactors.card < 2 * K)
  have hcover : (Finset.Icc 1 x).card ≤ cnt x + 1 + bad1.card + bad2.card := by
    have hsub : Finset.Icc 1 x ⊆
        ((Finset.Icc 2 x).filter good) ∪ ({1} ∪ (bad1 ∪ bad2)) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_Icc,
        bad1, bad2, good] at hn ⊢
      by_cases hn1 : n = 1
      · exact Or.inr (Or.inl hn1)
      · by_cases hg : (pp n).primeFactors.card < (sqf n).primeFactors.card
        · exact Or.inl ⟨⟨by omega, hn.2⟩, hg⟩
        · by_cases hK_le : K ≤ (pp n).primeFactors.card
          · exact Or.inr (Or.inr (Or.inl ⟨hn, hK_le⟩))
          · right; right; right
            refine ⟨hn, ?_⟩
            have htot := card_pp_add_card_sqf n
            omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Finset.Icc 2 x).filter good) ({1} ∪ (bad1 ∪ bad2))
    have h3 := Finset.card_union_le ({1} : Finset ℕ) (bad1 ∪ bad2)
    have h4 := Finset.card_union_le bad1 bad2
    simp only [Finset.card_singleton] at h3
    change (Finset.Icc 1 x).card ≤ _ at h1
    have hcnt_def : ((Finset.Icc 2 x).filter good).card = cnt x := rfl
    omega
  have hx_card : (Finset.Icc 1 x).card = x := by simp [Nat.card_Icc]
  rw [hx_card] at hcover
  -- Markov bound on bad1: bad1.card * K ≤ x
  have hbad1 : (bad1.card : ℝ) ≤ (x : ℝ) / (K : ℝ) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    rw [le_div_iff₀ hKpos]
    calc (bad1.card : ℝ) * (K : ℝ)
        = ∑ _n ∈ bad1, (K : ℝ) := by simp
      _ ≤ ∑ n ∈ bad1, ((pp n).primeFactors.card : ℝ) := by
          refine Finset.sum_le_sum fun n hn => by exact_mod_cast (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (x : ℝ) := sum_card_pp_le x
  -- Chebyshev bound on bad2
  have hbad2_raw := chebyshev_omega_bound S hS_prime (2 * K) (by push_cast; linarith) hT_pos x
  have hbad2 : (bad2.card : ℝ) ≤ (x : ℝ) * (4 / T) + 8 * (S.card : ℝ) / T := by
    have hT2 : 0 < (T / 2) ^ 2 := by positivity
    have hdiv : (bad2.card : ℝ) ≤ ((x : ℝ) * T + 2 * T * (S.card : ℝ)) / (T / 2) ^ 2 :=
      (le_div_iff₀ hT2).mpr hbad2_raw
    have heq : ((x : ℝ) * T + 2 * T * (S.card : ℝ)) / (T / 2) ^ 2 =
        (x : ℝ) * (4 / T) + 8 * (S.card : ℝ) / T := by
      field_simp [hT_pos.ne']
      ring
    linarith
  -- Put everything together!
  have hdiff : 1 - (cnt x : ℝ) / (x : ℝ) ≤
      (1 : ℝ) / (K : ℝ) + 4 / T + (1 + 8 * (S.card : ℝ) / T) / (x : ℝ) := by
    have hcov_r : (x : ℝ) ≤ (cnt x : ℝ) + 1 + (bad1.card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast hcover
    have hsub_le : (x : ℝ) - (cnt x : ℝ) ≤
        (x : ℝ) / (K : ℝ) + (x : ℝ) * (4 / T) + (1 + 8 * (S.card : ℝ) / T) := by linarith
    have h1 : 1 - (cnt x : ℝ) / (x : ℝ) = ((x : ℝ) - (cnt x : ℝ)) / (x : ℝ) := by
      field_simp [hx_pos.ne']
    rw [h1]
    have h2 : ((x : ℝ) / (K : ℝ) + (x : ℝ) * (4 / T) + (1 + 8 * (S.card : ℝ) / T)) / (x : ℝ) =
        (1 : ℝ) / (K : ℝ) + 4 / T + (1 + 8 * (S.card : ℝ) / T) / (x : ℝ) := by
      field_simp [hx_pos.ne']
    rw [← h2]
    exact div_le_div_of_nonneg_right hsub_le hx_pos.le
  have htail : (1 + 8 * (S.card : ℝ) / T) / (x : ℝ) < ε / 3 := by
    have hx_gt : 3 * (1 + 8 * (S.card : ℝ) / T) / ε < (x : ℝ) := by
      have hle : (N₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 2) hx
      linarith
    rw [div_lt_div_iff₀ hx_pos (by norm_num : (0 : ℝ) < 3)]
    have := (div_lt_iff₀ hε).mp hx_gt
    linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

end OMA.P_mo_497154

theorem OMA.solution : type_of% @OMA.S_mo_497154.main :=
  OMA.P_mo_497154.main_proof
