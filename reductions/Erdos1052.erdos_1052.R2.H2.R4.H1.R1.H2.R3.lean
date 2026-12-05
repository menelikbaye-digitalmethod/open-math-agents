import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1
import Mathlib

/-!
Lucas-congruence, shift-tree self-avoidance, and 3-adic obstruction reduction for
squarefree composite Fermat numbers in Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2:

1. H1 packages two unconditional arithmetic-tree inputs:
   - Lucas strengthening: for k >= 2, every prime factor q | 2^(2^k) + 1 satisfies
     2^(k + 2) | q - 1.
   - Universal 3-adic shift-tree obstruction: every odd prime p with p % 3 = 2 or
     Even ((p + 1).factorization 2) contributes at least one factor of 3 to T p.
2. From H1, discarding the finitely many indices k < max 5 B forces every prime factor
   q | F_k = 2^(2^k) + 1 to satisfy q > B (so B.factorization q = 0), q % 8 = 1, and
   h_q := (q + 1) / 2 odd with 2^(k + 1) | h_q - 1.
3. Because x = F_k is squarefree and composite, T x = prod_{q | x} (2 * q * T h_q).
   This yields:
   - self-avoidance: (T h_q).factorization r = 0 for all q, r in x.primeFactors;
   - per-factor 2-adic dominance: 2^(1 + (T h_q).factorization 2) <= A * q for each q | x;
   - aggregate odd-prime budget: sum_{q | x} (T h_q).factorization r <= 1 + B.factorization r;
   - aggregate 3-adic obstruction bound across all half-successors h_q;
   - odd parity of #{q in x.primeFactors | q % 3 = 2} from F_k % 3 = 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3

/-- Unconditional Lucas divisibility for Fermat prime factors and universal 3-adic
shift-tree obstruction for odd primes with p % 3 = 2 or even 2-adic valuation of p + 1. -/
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) →
    (∀ k : ℕ, 2 ≤ k → ∀ q ∈ (2 ^ (2 ^ k : ℕ) + 1).primeFactors, 2 ^ (k + 2) ∣ q - 1) ∧
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p →
      (p % 3 = 2 ∨ Even ((p + 1).factorization 2)) → 1 ≤ (T p).factorization 3)

/-- Lucas-enriched, shift-tree-constrained finiteness of squarefree composite Fermat numbers
with self-avoiding half-successors, per-factor 2-adic bounds, and 3-adic obstruction counts. -/
def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) →
    ∀ A B : ℕ, {k : ℕ | 5 ≤ k ∧
      let x := 2 ^ (2 ^ k : ℕ) + 1
      Squarefree x ∧ 2 ≤ x.primeFactors.card ∧
      (∀ q ∈ x.primeFactors, 2 ^ (k + 2) ∣ q - 1 ∧ B.factorization q = 0 ∧
        Odd ((q + 1) / 2) ∧ 2 ^ (k + 1) ∣ (q + 1) / 2 - 1 ∧
        2 ^ (1 + (T ((q + 1) / 2)).factorization 2) ≤ A * q) ∧
      Odd (x.primeFactors.filter fun q => q % 3 = 2).card ∧
      (∀ q ∈ x.primeFactors, ∀ r ∈ x.primeFactors,
        (T ((q + 1) / 2)).factorization r = 0) ∧
      (∀ r, Nat.Prime r → r ≠ 2 →
        (∑ q ∈ x.primeFactors, (T ((q + 1) / 2)).factorization r) ≤ 1 + B.factorization r) ∧
      (∑ q ∈ x.primeFactors,
        (((q + 1) / 2).primeFactors.filter
          fun p => p % 3 = 2 ∨ Even ((p + 1).factorization 2)).card) ≤
        1 + B.factorization 3 ∧
      2 ^ (T x).factorization 2 ≤ A * x ∧
      (∀ r, Nat.Prime r → r ≠ 2 →
        (T x).factorization r ≤ 1 + B.factorization r)}.Finite

theorem half_succ_eq {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
    1 + p = 2 * ((1 + p) / 2) := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem T_ne_zero (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n : ℕ, n ≠ 0 → T n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, map_one]
      exact one_ne_zero
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      rw [map_mul]
      refine mul_ne_zero ?_ (ih m hmlt hm0)
      by_cases hp2 : p = 2
      · rw [hp2, hT2]
        exact two_ne_zero
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        rw [hTp p hp hp3, half_succ_eq hp hp3, map_mul, hT2]
        have hh_pos : (1 + p) / 2 ≠ 0 := by omega
        have hh_lt : (1 + p) / 2 < p * m := by
          have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hm0)
          omega
        exact mul_ne_zero (by omega) (mul_ne_zero two_ne_zero (ih _ hh_lt hh_pos))

theorem le_two_pow_v2_T (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (T n).factorization 2 := by
  have hTnz := T_ne_zero T hT2 hTp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, map_one]
      simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨m, rfl⟩ := hpn
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : p * m ≠ 0))
      have hmlt : m < p * m := lt_mul_of_one_lt_left hm1 hp.one_lt
      rw [map_mul, Nat.factorization_mul (hTnz p hp.ne_zero) (hTnz m (by omega)),
        Finsupp.add_apply, pow_add]
      refine Nat.mul_le_mul ?_ (ih m hmlt hm1)
      by_cases hp2 : p = 2
      · rw [hp2, hT2, Nat.Prime.factorization_self Nat.prime_two]
        norm_num
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        rw [hTp p hp hp3, half_succ_eq hp hp3, map_mul, hT2]
        have hh1 : 1 ≤ (1 + p) / 2 := by omega
        have hh_lt : (1 + p) / 2 < p * m := by
          have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
          omega
        have hih := ih _ hh_lt hh1
        have h2nz : (2 : ℕ) * T ((1 + p) / 2) ≠ 0 :=
          mul_ne_zero two_ne_zero (hTnz _ (by omega))
        rw [Nat.factorization_mul hp.ne_zero h2nz, Finsupp.add_apply,
          Nat.factorization_mul two_ne_zero (hTnz _ (by omega)), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_add, pow_one]
        have h1le : 1 ≤ 2 ^ p.factorization 2 := Nat.one_le_two_pow
        have hstep : 1 + p ≤ 2 * 2 ^ (T ((1 + p) / 2)).factorization 2 := by
          have heq := half_succ_eq hp hp3
          omega
        nlinarith

theorem fermat_mod_three {k : ℕ} (hk : 1 ≤ k) : (2 ^ (2 ^ k : ℕ) + 1) % 3 = 2 := by
  have heven : Even (2 ^ k : ℕ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  obtain ⟨t, ht⟩ := heven
  have hpow : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  rw [ht, ← two_mul, Nat.add_mod, hpow t]

theorem odd_filter_mod_three_of_squarefree {x : ℕ} (hsq : Squarefree x)
    (hx3 : x % 3 = 2) :
    Odd (x.primeFactors.filter fun q => q % 3 = 2).card := by
  have hx0 : x ≠ 0 := by omega
  have hprod : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsq
  have hmod : ∀ S : Finset ℕ, (∀ q ∈ S, q % 3 = 1 ∨ q % 3 = 2) →
      (∏ q ∈ S, q) % 3 = if Even (S.filter fun q => q % 3 = 2).card then 1 else 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s has ih =>
      intro hall
      have hs : ∀ q ∈ s, q % 3 = 1 ∨ q % 3 = 2 :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have ha := hall a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert has, Nat.mul_mod, ih hs]
      rcases ha with ha1 | ha2
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            s.filter (fun q => q % 3 = 2) := by
          rw [Finset.filter_insert, if_neg (by omega)]
        rw [hfilt, ha1]
        split_ifs <;> decide
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            insert a (s.filter (fun q => q % 3 = 2)) := by
          rw [Finset.filter_insert, if_pos ha2]
        have ha_not : a ∉ s.filter (fun q => q % 3 = 2) := fun h =>
          has (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.card_insert_of_notMem ha_not, ha2]
        by_cases he : Even (s.filter fun q => q % 3 = 2).card
        · have hne : ¬ Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact not_not.mpr he
          rw [if_pos he, if_neg hne]
        · have he1 : Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact he
          rw [if_neg he, if_pos he1]
  have hall : ∀ q ∈ x.primeFactors, q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq
    have hq3 : q ≠ 3 := by
      rintro rfl
      have h3x : 3 ∣ x := Nat.dvd_of_mem_primeFactors hq
      omega
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hndvd : ¬ 3 ∣ q := fun hd =>
      hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp hd).symm
    omega
  have hres := hmod x.primeFactors hall
  rw [hprod, hx3] at hres
  by_contra hnot
  have hev : Even (x.primeFactors.filter fun q => q % 3 = 2).card :=
    Nat.not_odd_iff_even.mp hnot
  rw [if_pos hev] at hres
  omega

theorem two_le_card_primeFactors_of_squarefree_not_prime {x : ℕ}
    (hsq : Squarefree x) (hnp : ¬ x.Prime) (hx2 : 2 ≤ x) :
    2 ≤ x.primeFactors.card := by
  by_contra hlt
  have hle1 : x.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp : x.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ x.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)

theorem prod_T_factors_eq (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {x : ℕ} (hsq : Squarefree x) (hx_odd : Odd x) :
    T x = ∏ q ∈ x.primeFactors, (2 * q * T ((q + 1) / 2)) := by
  have hprod : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod, map_prod]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hx_odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  rw [hTp q hqp hq3, half_succ_eq hqp hq3, map_mul, hT2, add_comm 1 q]
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H2 := by
  intro hH1 hH2 T hT2 hTp A B
  have hTnz := T_ne_zero T hT2 hTp
  have hdom := le_two_pow_v2_T T hT2 hTp
  obtain ⟨hLucas, hObs3⟩ := hH1 T hT2 hTp
  have hfin2 := hH2 T hT2 hTp A B
  let M := max 5 B
  refine (hfin2.union (Set.finite_lt_nat M)).subset ?_
  intro k hk
  by_cases hkm : k < M
  · exact Or.inr hkm
  · left
    have hk5 : 5 ≤ k := le_trans (le_max_left 5 B) (not_lt.mp hkm)
    have hkB : B ≤ k := le_trans (le_max_right 5 B) (not_lt.mp hkm)
    rcases hk with ⟨hnp, hsq, h2bound, hrbound⟩
    set x := 2 ^ (2 ^ k : ℕ) + 1
    have hx_odd : Odd x := by
      refine ⟨2 ^ (2 ^ k - 1 : ℕ), ?_⟩
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (2 ^ k : ℕ) = 2 * 2 ^ (2 ^ k - 1 : ℕ) := by
        conv_lhs => rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, pow_succ']
      dsimp only [x]
      omega
    have hx2 : 2 ≤ x := by
      have : 1 ≤ 2 ^ (2 ^ k : ℕ) := Nat.one_le_two_pow
      dsimp only [x]
      omega
    have hcard2 : 2 ≤ x.primeFactors.card :=
      two_le_card_primeFactors_of_squarefree_not_prime hsq hnp hx2
    have hTx_eq : T x = ∏ q ∈ x.primeFactors, (2 * q * T ((q + 1) / 2)) :=
      prod_T_factors_eq T hT2 hTp hsq hx_odd
    have hterm_nz : ∀ q ∈ x.primeFactors, 2 * q * T ((q + 1) / 2) ≠ 0 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact mul_ne_zero (mul_ne_zero two_ne_zero hqp.ne_zero) (hTnz _ (by have := hqp.two_le; omega))
    have hv_sum : ∀ r : ℕ, (T x).factorization r =
        ∑ q ∈ x.primeFactors,
          ((2 : ℕ).factorization r + q.factorization r + (T ((q + 1) / 2)).factorization r) := by
      intro r
      rw [hTx_eq, Nat.factorization_prod hterm_nz, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 : 3 ≤ q := by
        have hq2 : q ≠ 2 := fun h => hx_odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have := hqp.two_le
        omega
      have hTh_nz : T ((q + 1) / 2) ≠ 0 := hTnz _ (by omega)
      rw [Nat.factorization_mul (mul_ne_zero two_ne_zero hqp.ne_zero) hTh_nz,
        Finsupp.add_apply, Nat.factorization_mul two_ne_zero hqp.ne_zero, Finsupp.add_apply]
    have hBfac_zero : ∀ q ∈ x.primeFactors, B.factorization q = 0 := by
      intro q hq
      have hdvd := hLucas k (by omega) q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqgt1 : 1 < q := hqp.one_lt
      have hpow_le : 2 ^ (k + 2) ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
      have hlt : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
      have hBq : B < q := by omega
      by_cases hB0 : B = 0
      · simp [hB0]
      · exact Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hB0) hBq)
    have hq_props : ∀ q ∈ x.primeFactors,
        2 ^ (k + 2) ∣ q - 1 ∧ B.factorization q = 0 ∧
        Odd ((q + 1) / 2) ∧ 2 ^ (k + 1) ∣ (q + 1) / 2 - 1 ∧
        2 ^ (1 + (T ((q + 1) / 2)).factorization 2) ≤ A * q := by
      intro q hq
      have hdvd := hLucas k (by omega) q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqgt1 : 1 < q := hqp.one_lt
      obtain ⟨m, hm⟩ := hdvd
      have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      have hq_eq : q = 1 + 2 * (2 ^ (k + 1) * m) := by
        have hm2 : q - 1 = 2 * (2 ^ (k + 1) * m) := by rw [hm, hpow2, mul_assoc]
        omega
      have hhalf_eq : (q + 1) / 2 = 1 + 2 ^ (k + 1) * m := by omega
      have hhalf_odd : Odd ((q + 1) / 2) := by
        have h2d : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2d
        exact ⟨t * m, by rw [hhalf_eq, ht]; ring⟩
      have hhalf_dvd : 2 ^ (k + 1) ∣ (q + 1) / 2 - 1 := ⟨m, by omega⟩
      have h2q : 2 ^ (1 + (T ((q + 1) / 2)).factorization 2) ≤ A * q := by
        have hTx_v2 : (T x).factorization 2 =
            ∑ p ∈ x.primeFactors, (1 + (T ((p + 1) / 2)).factorization 2) := by
          rw [hv_sum 2]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := fun h => hx_odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
          have hp_fac2 : p.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun h =>
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h).symm
          rw [Nat.Prime.factorization_self Nat.prime_two, hp_fac2, add_zero]
        have hprod_ge : x / q ≤ ∏ p ∈ x.primeFactors.erase q,
            2 ^ (1 + (T ((p + 1) / 2)).factorization 2) := by
          have hprod_x : ∏ p ∈ x.primeFactors, p = x := Nat.prod_primeFactors_of_squarefree hsq
          have hxq_eq : ∏ p ∈ x.primeFactors.erase q, p = x / q := by
            have hmul := Finset.mul_prod_erase x.primeFactors (fun p => p) hq
            rw [hprod_x] at hmul
            exact Nat.eq_div_of_mul_eq_right hqp.ne_zero hmul
          rw [← hxq_eq]
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have hp2 : p ≠ 2 := fun h =>
            hx_odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
          have hp3 : 3 ≤ p := by have := hpp.two_le; omega
          have hdom_h := hdom ((p + 1) / 2) (by omega)
          rw [pow_add, pow_one]
          have hheq := half_succ_eq hpp hp3
          omega
        have hsplit_pow : 2 ^ (T x).factorization 2 =
            2 ^ (1 + (T ((q + 1) / 2)).factorization 2) *
              ∏ p ∈ x.primeFactors.erase q, 2 ^ (1 + (T ((p + 1) / 2)).factorization 2) := by
          rw [hTx_v2, ← Finset.add_sum_erase _ _ hq, pow_add, Finset.prod_pow_eq_pow_sum]
        have hqx_dvd : q ∣ x := Nat.dvd_of_mem_primeFactors hq
        have hxq_pos : 0 < x / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqx_dvd) hqp.pos
        have hmul_le : 2 ^ (1 + (T ((q + 1) / 2)).factorization 2) * (x / q) ≤ (A * q) * (x / q) := by
          calc
            2 ^ (1 + (T ((q + 1) / 2)).factorization 2) * (x / q)
                ≤ 2 ^ (1 + (T ((q + 1) / 2)).factorization 2) *
                    ∏ p ∈ x.primeFactors.erase q, 2 ^ (1 + (T ((p + 1) / 2)).factorization 2) :=
                  Nat.mul_le_mul_left _ hprod_ge
            _ = 2 ^ (T x).factorization 2 := hsplit_pow.symm
            _ ≤ A * x := h2bound
            _ = (A * q) * (x / q) := by rw [mul_assoc, Nat.mul_div_cancel' hqx_dvd]
        exact Nat.le_of_mul_le_mul_right hmul_le hxq_pos
      exact ⟨⟨m, hm⟩, hBfac_zero q hq, hhalf_odd, hhalf_dvd, h2q⟩
    have hself_avoid : ∀ q ∈ x.primeFactors, ∀ r ∈ x.primeFactors,
        (T ((q + 1) / 2)).factorization r = 0 := by
      intro q hq r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr2 : r ≠ 2 := fun h => hx_odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hr)
      have hrb := hrbound r hrp hr2
      rw [hBfac_zero r hr, add_zero] at hrb
      have hsum_eq := hv_sum r
      have hr_in_sum : 1 + (T ((q + 1) / 2)).factorization r ≤ (T x).factorization r := by
        rw [hsum_eq]
        by_cases hqr : q = r
        · subst hqr
          have hsingle := Finset.single_le_sum
            (f := fun p => (2 : ℕ).factorization q + p.factorization q + (T ((p + 1) / 2)).factorization q)
            (fun _ _ => Nat.zero_le _) hq
          rw [Nat.Prime.factorization_self hrp] at hsingle
          omega
        · have hpair := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({r, q} : Finset ℕ)) (t := x.primeFactors)
            (f := fun p => (2 : ℕ).factorization r + p.factorization r + (T ((p + 1) / 2)).factorization r)
            (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hqr), Nat.Prime.factorization_self hrp] at hpair
          omega
      omega
    have hagg_r : ∀ r, Nat.Prime r → r ≠ 2 →
        (∑ q ∈ x.primeFactors, (T ((q + 1) / 2)).factorization r) ≤ 1 + B.factorization r := by
      intro r hrp hr2
      calc
        ∑ q ∈ x.primeFactors, (T ((q + 1) / 2)).factorization r
            ≤ ∑ q ∈ x.primeFactors,
                ((2 : ℕ).factorization r + q.factorization r + (T ((q + 1) / 2)).factorization r) :=
              Finset.sum_le_sum fun _ _ => by omega
        _ = (T x).factorization r := (hv_sum r).symm
        _ ≤ 1 + B.factorization r := hrbound r hrp hr2
    have hagg_3 : (∑ q ∈ x.primeFactors,
        (((q + 1) / 2).primeFactors.filter
          fun p => p % 3 = 2 ∨ Even ((p + 1).factorization 2)).card) ≤
        1 + B.factorization 3 := by
      refine le_trans ?_ (hagg_r 3 (by decide) (by decide))
      refine Finset.sum_le_sum fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqodd := (hq_props q hq).2.2.1
      set h := (q + 1) / 2
      have hh0 : h ≠ 0 := by have := hqp.two_le; omega
      set S := h.primeFactors.filter (fun p => p % 3 = 2 ∨ Even ((p + 1).factorization 2))
      have hdvd_h : (∏ p ∈ S, p) ∣ h :=
        Finset.prod_primes_dvd h
          (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      have hTdvd : T (∏ p ∈ S, p) ∣ T h := map_dvd T hdvd_h
      have hS_nz : ∀ p ∈ S, T p ≠ 0 := fun p hp =>
        hTnz p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
      have hTprod_le : (∏ p ∈ S, T p).factorization 3 ≤ (T h).factorization 3 := by
        rw [← map_prod]
        exact (Nat.factorization_le_iff_dvd
          (hTnz _ (Finset.prod_ne_zero_iff.mpr fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero))
          (hTnz h hh0)).mpr hTdvd 3
      calc
        S.card = ∑ _p ∈ S, 1 := by simp
        _ ≤ ∑ p ∈ S, (T p).factorization 3 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpm := Finset.mem_filter.mp hp
            have hpp := Nat.prime_of_mem_primeFactors hpm.1
            have hp2 : p ≠ 2 := fun heq => hqodd.not_two_dvd_nat (heq ▸ Nat.dvd_of_mem_primeFactors hpm.1)
            have hp3 : 3 ≤ p := by have := hpp.two_le; omega
            exact hObs3 p hpp hp3 hpm.2
        _ = (∏ p ∈ S, T p).factorization 3 := by
            rw [Nat.factorization_prod hS_nz, Finsupp.finsetSum_apply]
        _ ≤ (T h).factorization 3 := hTprod_le
    refine ⟨hk5, hsq, hcard2, hq_props, ?_, hself_avoid, hagg_r, hagg_3, h2bound, hrbound⟩
    exact odd_filter_mod_three_of_squarefree hsq (fermat_mod_three (by omega))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3
