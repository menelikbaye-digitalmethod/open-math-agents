import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Parity-resolved 2-adic conservation decomposition for Erdos 1052 R1.H2

Reduction of `Erdos1052.erdos_1052.R1.H2` (uniform bound on `padicValNat 2 n` over all
unitary perfect numbers `n` whose odd part is not squarefree).

Credit: @Narden91.

For any unitary perfect number `n`, we prove unconditionally from the unitary divisor-sum
product identity `prod_{p in n.primeFactors} (1 + p ^ n.factorization p) = 2 * n`:
1. Subbarao-Warren Theorem 1: `n` is even (`1 <= n.factorization 2`), so `2 ^ a + 1` is odd
   and contributes `0` to the 2-adic valuation of the left-hand side.
2. Exact 2-adic Lifting-the-Exponent parity law for odd prime powers `q ^ k` (`q` odd):
   - If `Even k`, then `q ^ k = 1 (mod 4)`, so `1 + q ^ k = 2 (mod 4)` and
     `(1 + q ^ k).factorization 2 = 1` identically (independent of `q` and `k`).
   - If `Odd k`, then `1 + q ^ k = (1 + q) * g` for an odd integer `g`, so
     `(1 + q ^ k).factorization 2 = (1 + q).factorization 2` (independent of `k`).
3. Partitioning the odd prime factors `n.primeFactors.erase 2` into three pairwise-disjoint
   sets — simple odd primes `S` (`v_p(n) = 1`), even-exponent repeated odd primes `R_even`
   (`2 <= v_q(n)`, `Even (v_q(n))`), and odd-exponent repeated odd primes `R_odd`
   (`2 <= v_q(n)`, `Odd (v_q(n))`, forcing `3 <= v_q(n)`) — gives the exact conservation law:
     `padicValNat 2 n + 1 =
        (sum_{p in S} (1 + p).factorization 2) + R_even.card
        + (sum_{q in R_odd} (1 + q).factorization 2)`.

This reduces the target cleanly and without redundancy to three independent bounds:
- `H1`: uniform bound on the total 2-adic weight of simple odd primes `sum_{p in S} v_2(1 + p)`.
- `H2`: uniform bound on the count `R_even.card` of even-exponent repeated odd primes.
- `H3`: uniform bound on the total 2-adic weight `sum_{q in R_odd} v_2(1 + q)` of odd-exponent
  repeated odd primes (`3 <= v_q(n)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

private lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

private lemma two_val_one_add_pow_even {q k : ℕ} (hq : Odd q) (hk : Even k) :
    (1 + q ^ k).factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨t, rfl⟩ := hq
  have hpow_mod4 : ∀ j : ℕ, ((2 * t + 1) ^ (j + j)) % 4 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hsq : ((2 * t + 1) * (2 * t + 1)) % 4 = 1 := by
        have h : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
        rw [h]
        omega
      have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
      rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]
  have hmod : (1 + (2 * t + 1) ^ (m + m)) % 4 = 2 := by
    have h1 := hpow_mod4 m
    omega
  have h2dvd : 2 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have h4ndvd : ¬ 4 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have hne : 1 + (2 * t + 1) ^ (m + m) ≠ 0 := by positivity
  have h1le : 1 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne).mp h2dvd
  have hlt2 : ¬ 2 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 := by
    intro h2
    have hd4 : 2 ^ 2 ∣ 1 + (2 * t + 1) ^ (m + m) := by
      rw [← Nat.factorization_le_iff_dvd (by norm_num : (2 : ℕ) ^ 2 ≠ 0) hne]
      intro r
      rw [Nat.prime_two.factorization_pow, Finsupp.single_apply]
      split_ifs with hr
      · subst hr; exact h2
      · exact Nat.zero_le _
    exact h4ndvd (by simpa using hd4)
  omega

private lemma one_add_pow_odd_factor {q m : ℕ} (hq : Odd q) :
    ∃ g : ℕ, Odd g ∧ 1 + q ^ (2 * m + 1) = (1 + q) * g := by
  have hq1 : 1 ≤ q := by obtain ⟨t, rfl⟩ := hq; omega
  induction m with
  | zero =>
    refine ⟨1, odd_one, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨g, hg_odd, hg_eq⟩ := ih
    have hg1 : 1 ≤ g := by obtain ⟨u, rfl⟩ := hg_odd; omega
    have hle : q - 1 ≤ q ^ 2 * g := by
      have h1 : q ≤ q ^ 2 := by nlinarith
      have h2 : q ^ 2 ≤ q ^ 2 * g := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨q ^ 2 * g - (q - 1), ?_, ?_⟩
    · have hq2_odd : Odd (q ^ 2) := hq.pow
      have hprod_odd : Odd (q ^ 2 * g) := hq2_odd.mul hg_odd
      obtain ⟨a, ha⟩ := hprod_odd
      obtain ⟨t, ht⟩ := hq
      refine ⟨a - t, ?_⟩
      omega
    · have hpow : q ^ (2 * (m + 1) + 1) = q ^ 2 * q ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
      rw [hpow]
      zify [hle, hq1]
      have hgZ : (1 : ℤ) + (q : ℤ) ^ (2 * m + 1) = (1 + (q : ℤ)) * (g : ℤ) := by
        exact_mod_cast hg_eq
      linear_combination (q : ℤ) ^ 2 * hgZ

private lemma two_val_one_add_pow_odd {q k : ℕ} (hq : Odd q) (hk : Odd k) :
    (1 + q ^ k).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨g, hg_odd, hg_eq⟩ := one_add_pow_odd_factor (m := m) hq
  have hg_ne : g ≠ 0 := by obtain ⟨u, rfl⟩ := hg_odd; omega
  have h2_ndvd_g : ¬ 2 ∣ g := by
    intro hd
    obtain ⟨u, rfl⟩ := hg_odd
    obtain ⟨v, hv⟩ := hd
    omega
  rw [hg_eq, Nat.factorization_mul (by positivity : 1 + q ≠ 0) hg_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2_ndvd_g, add_zero]

private lemma even_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hprod_ne : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity) 2]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hq_pf : q ∈ n.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton] at hbal
  rw [← hn_eq] at hbal
  omega

private lemma two_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    padicValNat 2 n + 1 =
      (∑ p ∈ S, (1 + p).factorization 2) + R_even.card +
        (∑ q ∈ R_odd, (1 + q).factorization 2) := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R_even := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let R_odd := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  let T := n.primeFactors.erase 2
  have hpos : 0 < n := hn.2
  have hf2_pos : 1 ≤ n.factorization 2 := even_of_isUnitaryPerfect hn
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hfac2 : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two, add_comm]
  have h2_ndvd_seed : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left h2pow).mpr hd)
  have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_pf,
      Nat.factorization_mul (by positivity)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2_ndvd_seed, zero_add,
      factorization_prod_apply T (fun p => 1 + p ^ n.factorization p) (fun _ _ => by positivity) 2]
  have hT_eq : T = S ∪ (R_even ∪ R_odd) := by
    ext p
    simp only [T, S, R_even, R_odd, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpf⟩
      have hv_pos : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hpos.ne'
          (Nat.dvd_of_mem_primeFactors hpf)
      by_cases hv1 : n.factorization p = 1
      · exact Or.inl ⟨hpf, hp2, hv1⟩
      · rcases Nat.even_or_odd (n.factorization p) with hev | hodd
        · exact Or.inr (Or.inl ⟨hpf, hp2, by omega, hev⟩)
        · exact Or.inr (Or.inr ⟨hpf, hp2, by omega, hodd⟩)
    · rintro (⟨hpf, hp2, -⟩ | ⟨hpf, hp2, -, -⟩ | ⟨hpf, hp2, -, -⟩) <;> exact ⟨hp2, hpf⟩
  have hdisj1 : Disjoint S (R_even ∪ R_odd) := by
    refine Finset.disjoint_left.mpr fun p hpS hpR => ?_
    have h1 := (Finset.mem_filter.mp hpS).2.2
    rcases Finset.mem_union.mp hpR with hE | hO
    · have := (Finset.mem_filter.mp hE).2.2.1; omega
    · have := (Finset.mem_filter.mp hO).2.2.1; omega
  have hdisj2 : Disjoint R_even R_odd := by
    refine Finset.disjoint_left.mpr fun p hE hO => ?_
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hO).2.2.2)
      (Finset.mem_filter.mp hE).2.2.2
  have hsum_S : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hsum_Re : ∑ q ∈ R_even, (1 + q ^ n.factorization q).factorization 2 = R_even.card := by
    calc
      ∑ q ∈ R_even, (1 + q ^ n.factorization q).factorization 2 = ∑ _q ∈ R_even, 1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨hq_pf, hq2, -, hq_ev⟩ := Finset.mem_filter.mp hq
        exact two_val_one_add_pow_even
          ((Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2) hq_ev
      _ = R_even.card := by simp
  have hsum_Ro : ∑ q ∈ R_odd, (1 + q ^ n.factorization q).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq_pf, hq2, -, hq_odd⟩ := Finset.mem_filter.mp hq
    exact two_val_one_add_pow_odd
      ((Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2) hq_odd
  have htot := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [hlhs_val, hfac2, hT_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
    hsum_S, hsum_Re, hsum_Ro] at htot
  change padicValNat 2 n + 1 =
    (∑ p ∈ S, (1 + p).factorization 2) + R_even.card +
      (∑ q ∈ R_odd, (1 + q).factorization 2)
  omega

/-- Uniform bound on the total 2-adic weight contributed by simple odd primes (`v_p(n) = 1`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p).factorization 2) ≤ A₁

/-- Uniform bound on the number of even-exponent repeated odd primes (`2 ≤ v_q(n)`, `Even (v_q(n))`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).card ≤ A₂

/-- Uniform bound on the total 2-adic weight contributed by odd-exponent repeated odd primes
(`3 ≤ v_q(n)`, `Odd (v_q(n))`). -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∑ q ∈ n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q)),
      (1 + q).factorization 2) ≤ A₃

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨A₁ + A₂ + A₃, fun n hn hnsq => ?_⟩
  have hcons := two_adic_conservation hn
  have hb1 := hA₁ n hn hnsq
  have hb2 := hA₂ n hn hnsq
  have hb3 := hA₃ n hn hnsq
  dsimp only at hcons
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4
