import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
# Even-exponent versus odd-exponent parity factorization of the repeated odd core

Reduction of `Erdos1052.erdos_1052.R2.H1` (uniform bound on the repeated odd core
`c = ∏ p ∈ R, p ^ n.factorization p` over unitary perfect numbers with `4 ≤ S.card`).

Credit: @Narden91.

We decompose the repeated odd prime set `R = {p ∈ n.primeFactors | p ≠ 2 ∧ n.factorization p ≠ 1}`
into its even-exponent part `R_even` (`2 ≤ v_p(n)`, `Even (v_p(n))`) and odd-exponent part
`R_odd` (`2 ≤ v_p(n)`, `Odd (v_p(n))`, hence `3 ≤ v_p(n)`), factoring `c = c_even * c_odd`.
Unconditionally proved inside `main`:
1. Exact 2-adic Lifting-the-Exponent parity law for odd prime powers:
   - For `p ∈ R_even`: `(1 + p ^ n.factorization p).factorization 2 = 1`, so
     `(∏ p ∈ R_even, (1 + p ^ n.factorization p)).factorization 2 = R_even.card` and
     `IsSquare c_even`.
   - For `p ∈ R_odd`: `1 + p ∣ 1 + p ^ n.factorization p` with odd cofactor, so
     `(∏ p ∈ R_odd, (1 + p)) ∣ ∏ p ∈ R_odd, (1 + p ^ n.factorization p)` and
     `(∏ p ∈ R_odd, (1 + p ^ n.factorization p)).factorization 2 = ∑ p ∈ R_odd, (1 + p).factorization 2`.
2. Exact 2-adic conservation law:
   `n.factorization 2 + 1 = (∑ p ∈ S, (1 + p).factorization 2) + R_even.card +
     (∑ p ∈ R_odd, (1 + p).factorization 2)`,
   which forces `4 ≤ n.factorization 2` whenever `R_even.Nonempty` or `R_odd.Nonempty`.
3. Trivial elimination of `R_even = ∅` (`c_even = 1`) and `R_odd = ∅` (`c_odd = 1`).

This splits the repeated odd core bound cleanly and without false-hypothesis risk into:
- `H1`: uniform bound on the square even-exponent core `c_even` (with `R_even.Nonempty`,
  `4 ≤ n.factorization 2`, `IsSquare c_even`, and exact 2-adic valuation `R_even.card`).
- `H2`: uniform bound on the cube-or-higher odd-exponent core `c_odd` (with `R_odd.Nonempty`,
  `4 ≤ n.factorization 2`, `∏_{p ∈ R_odd} (1 + p) ∣ σ*(c_odd)`, and exact 2-adic valuation
  `∑_{p ∈ R_odd} (1 + p).factorization 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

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
    · have hprod_odd : Odd (q ^ 2 * g) := hq.pow.mul hg_odd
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
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

private lemma parity_core_structure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    (∏ p ∈ R, p ^ n.factorization p) =
      (∏ q ∈ R_even, q ^ n.factorization q) * (∏ q ∈ R_odd, q ^ n.factorization q) ∧
    IsSquare (∏ q ∈ R_even, q ^ n.factorization q) ∧
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card ∧
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ∧
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 ∧
    n.factorization 2 + 1 =
      (∑ p ∈ S, (1 + p).factorization 2) + R_even.card +
        (∑ q ∈ R_odd, (1 + q).factorization 2) ∧
    S.card + R_even.card + R_odd.card ≤ n.factorization 2 + 1 := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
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
  have hR_eq : R = R_even ∪ R_odd := by
    ext q
    simp only [R, R_even, R_odd, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hq_pf, hq2, hq1⟩
      have hv_pos : 1 ≤ n.factorization q :=
        (Nat.prime_of_mem_primeFactors hq_pf).factorization_pos_of_dvd hpos.ne'
          (Nat.dvd_of_mem_primeFactors hq_pf)
      rcases Nat.even_or_odd (n.factorization q) with hev | hodd
      · exact Or.inl ⟨hq_pf, hq2, by omega, hev⟩
      · exact Or.inr ⟨hq_pf, hq2, by omega, hodd⟩
    · rintro (⟨hq_pf, hq2, h2le, -⟩ | ⟨hq_pf, hq2, h2le, -⟩) <;> exact ⟨hq_pf, hq2, by omega⟩
  have hdisj_eo : Disjoint R_even R_odd := by
    refine Finset.disjoint_left.mpr fun q hE hO => ?_
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hO).2.2.2)
      (Finset.mem_filter.mp hE).2.2.2
  have hT_eq : T = S ∪ (R_even ∪ R_odd) := by
    rw [← hR_eq]
    ext p
    simp only [T, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_SR : Disjoint S (R_even ∪ R_odd) := by
    rw [← hR_eq]
    refine Finset.disjoint_left.mpr fun p hpS hpR => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hprod_split : (∏ p ∈ R, p ^ n.factorization p) =
      (∏ q ∈ R_even, q ^ n.factorization q) * (∏ q ∈ R_odd, q ^ n.factorization q) := by
    rw [hR_eq, Finset.prod_union hdisj_eo]
  have hsq_even : IsSquare (∏ q ∈ R_even, q ^ n.factorization q) := by
    refine ⟨∏ q ∈ R_even, q ^ (n.factorization q / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hev := (Finset.mem_filter.mp hq).2.2.2
    obtain ⟨m, hm⟩ := hev
    have hhalf : n.factorization q / 2 = m := by omega
    rw [hhalf, hm, pow_add]
  have hv_even : (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card := by
    rw [factorization_prod_apply R_even (fun q => 1 + q ^ n.factorization q)
      (fun _ _ => by positivity) 2]
    calc
      ∑ q ∈ R_even, (1 + q ^ n.factorization q).factorization 2 = ∑ _q ∈ R_even, 1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨hq_pf, hq2, -, hq_ev⟩ := Finset.mem_filter.mp hq
        exact two_val_one_add_pow_even
          ((Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2) hq_ev
      _ = R_even.card := by simp
  have hdvd_odd : (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    obtain ⟨hq_pf, hq2, -, hq_odd⟩ := Finset.mem_filter.mp hq
    obtain ⟨m, hm⟩ := hq_odd
    obtain ⟨g, -, hg⟩ := one_add_pow_odd_factor (m := m)
      ((Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2)
    rw [hm]
    exact ⟨g, hg⟩
  have hv_odd : (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 := by
    rw [factorization_prod_apply R_odd (fun q => 1 + q ^ n.factorization q)
      (fun _ _ => by positivity) 2]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq_pf, hq2, -, hq_odd⟩ := Finset.mem_filter.mp hq
    exact two_val_one_add_pow_odd
      ((Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2) hq_odd
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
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
  have hfac2 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hsum_S : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hsum_Re : ∑ q ∈ R_even, (1 + q ^ n.factorization q).factorization 2 = R_even.card := by
    rw [← factorization_prod_apply R_even (fun q => 1 + q ^ n.factorization q)
      (fun _ _ => by positivity) 2, hv_even]
  have hsum_Ro : ∑ q ∈ R_odd, (1 + q ^ n.factorization q).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 := by
    rw [← factorization_prod_apply R_odd (fun q => 1 + q ^ n.factorization q)
      (fun _ _ => by positivity) 2, hv_odd]
  have hcons : n.factorization 2 + 1 =
      (∑ p ∈ S, (1 + p).factorization 2) + R_even.card +
        (∑ q ∈ R_odd, (1 + q).factorization 2) := by
    have h := congrArg (fun m : ℕ => m.factorization 2) hbal
    rw [hlhs_val, hfac2, hT_eq, Finset.sum_union hdisj_SR, Finset.sum_union hdisj_eo,
      hsum_S, hsum_Re, hsum_Ro] at h
    omega
  have hS_ge : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc
      S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp_pf, hp2, -⟩ := Finset.mem_filter.mp hp
        have hodd := (Nat.prime_of_mem_primeFactors hp_pf).odd_of_ne_two hp2
        have heven : 2 ∣ 1 + p := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hRo_ge : R_odd.card ≤ ∑ q ∈ R_odd, (1 + q).factorization 2 := by
    calc
      R_odd.card = ∑ _q ∈ R_odd, 1 := by simp
      _ ≤ ∑ q ∈ R_odd, (1 + q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq_pf, hq2, -, -⟩ := Finset.mem_filter.mp hq
        have hodd := (Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2
        have heven : 2 ∣ 1 + q := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  refine ⟨hprod_split, hsq_even, hv_even, hdvd_odd, hv_odd, hcons, ?_⟩
  change S.card + R_even.card + R_odd.card ≤ n.factorization 2 + 1
  omega

/-- Uniform bound on the even-exponent (square) repeated odd core `c_even`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → R_even.Nonempty → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    c_even ≤ B₁

/-- Uniform bound on the odd-exponent (cube-or-higher) repeated odd core `c_odd`. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → R_odd.Nonempty → 4 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    c_odd ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H1 := by
  intro h1 h2
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  refine ⟨max 1 B₁ * max 1 B₂, fun n hn hS4 => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let R_even := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let R_odd := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  let c_even := ∏ q ∈ R_even, q ^ n.factorization q
  let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
  change 4 ≤ S.card at hS4
  change (∏ p ∈ R, p ^ n.factorization p) ≤ max 1 B₁ * max 1 B₂
  obtain ⟨hsplit, hsq_even, hv_even, hdvd_odd, hv_odd, -, hbud⟩ := parity_core_structure hn
  change (∏ p ∈ R, p ^ n.factorization p) = c_even * c_odd at hsplit
  change S.card + R_even.card + R_odd.card ≤ n.factorization 2 + 1 at hbud
  rw [hsplit]
  have hbe : c_even ≤ max 1 B₁ := by
    by_cases hne : R_even.Nonempty
    · have hcard : 1 ≤ R_even.card := Finset.card_pos.mpr hne
      have ha4 : 4 ≤ n.factorization 2 := by omega
      exact (hB₁ n hn hS4 hne ha4 hsq_even hv_even).trans (le_max_right 1 B₁)
    · rw [show c_even = 1 by simp [c_even, Finset.not_nonempty_iff_eq_empty.mp hne]]
      exact le_max_left 1 B₁
  have hbo : c_odd ≤ max 1 B₂ := by
    by_cases hne : R_odd.Nonempty
    · have hcard : 1 ≤ R_odd.card := Finset.card_pos.mpr hne
      have ha4 : 4 ≤ n.factorization 2 := by omega
      exact (hB₂ n hn hS4 hne ha4 hdvd_odd hv_odd).trans (le_max_right 1 B₂)
    · rw [show c_odd = 1 by simp [c_odd, Finset.not_nonempty_iff_eq_empty.mp hne]]
      exact le_max_left 1 B₂
  exact Nat.mul_le_mul hbe hbo

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4
