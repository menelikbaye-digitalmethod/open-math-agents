import OMAReductions.R_Erdos1052_erdos_1052_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R7 of step Erdos1052.erdos_1052.R1.H2

/-!
# Exponential `2`-Adic Budget Floor (`16 ≤ v_2(n)`) and Ternary Dichotomy (`R1.H2.R7`)

Target `OMA.R_Erdos1052_erdos_1052_R1.H2` asks for a uniform bound `A` on `a = padicValNat 2 n`
over all unitary perfect numbers `n` whose odd part `n / 2 ^ a` is not squarefree.

We prove unconditionally:
1. **Non-squarefree odd-core extraction and tightened simple-prime `2`-adic budget
   (`nonempty_repeated_odd_primes`, `two_adic_balance`)**:
   every `n` with `Erdos1052.IsUnitaryPerfect n` and `¬ Squarefree (n / 2 ^ a)` satisfies `1 ≤ a`,
   `a + 1 = ∑_{p ∈ n.primeFactors.erase 2} (1 + p ^ n.factorization p).factorization 2`, and has at
   least one odd repeated prime `q ∈ R₂(n)` (`q ≠ 2`, `2 ≤ n.factorization q`). Because `R₂(n)`
   spends at least `1` unit of `2`-adic valuation, the simple odd primes `S₁(n)` satisfy the
   strictly tightened budget `∑_{p ∈ S₁(n)} (1 + p).factorization 2 ≤ a`.
2. **Mod-6 ternary reciprocity and `16 ≤ padicValNat 2 n` floor (`main`)**:
   when `¬ 3 ∣ n`, `a` is even (`a % 2 = 0`), every `p ∈ S₁(n)` satisfies `7 ≤ p ∧ p % 6 = 1`, and
   every `q ∈ R₂(n)` satisfies `5 ≤ q` with `q % 3 = 2 → n.factorization q % 2 = 0`. Combining the
   rational unitary Euler equation with the exponential `2`-adic budget bounds in `H1` eliminates
   all seven small even exponents `a ∈ {2, 4, 6, 8, 10, 12, 14}`, proving `16 ≤ padicValNat 2 n`.

This splits `R1.H2` into:
- `H1`: `3`-free repeated-prime Euler ceiling (`≤ 520 / 441`) and `2`-adic budget product bounds
  (`≤ (14 / 13) ^ B` for all budgets `B`, and `< 28224 / 16705` for `B ≤ 14`) on `1 (mod 6)` primes.
- `H2`: boundedness of `padicValNat 2 n` in the `3 ∣ n` non-squarefree branch.
- `H3`: boundedness of `padicValNat 2 n` in the `¬ 3 ∣ n` non-squarefree branch, equipped with
  `a % 2 = 0`, `16 ≤ a`, `1 ≤ R₂(n).card`, and `∑_{p ∈ S₁(n)} (1 + p).factorization 2 ≤ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R7

open Finset

/-- Quantitative `3`-free repeated Euler ceiling (`≤ 520 / 441`) and exponential `2`-adic budget
bounds on `1 (mod 6)` simple odd primes (`≤ (14 / 13) ^ B` universally and `< 28224 / 16705` for
budgets `B ≤ 14`). -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∑ p ∈ S, (1 + p).factorization 2 ≤ 14 →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 28224 / 16705)

/-- Ternary-divisible non-squarefree branch (`3 ∣ n`): uniform bound on `padicValNat 2 n` equipped
with `1 ≤ R₂(n).card`, exact `2`-adic balance, and `1 + 3 ^ v_3(n) ∣ 2 * n`. -/
def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    3 ∣ n →
    1 ≤ padicValNat 2 n →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    padicValNat 2 n ≤ A₃

/-- Ternary-free non-squarefree branch (`¬ 3 ∣ n`): uniform bound on `padicValNat 2 n` equipped
with even `16 ≤ padicValNat 2 n`, `1 ≤ R₂(n).card`, tightened simple-prime `2`-adic budget
`∑_{p ∈ S₁(n)} (1 + p).factorization 2 ≤ padicValNat 2 n`, and mod-6 / mod-3 parity obstructions. -/
def H3 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ¬ 3 ∣ n →
    padicValNat 2 n % 2 = 0 →
    16 ≤ padicValNat 2 n →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p).factorization 2 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
    padicValNat 2 n ≤ A₀

lemma unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  by_contra! h0
  have hv0 : n.factorization 2 = 0 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2ndvd : ¬ 2 ∣ n := fun h2 =>
    absurd (Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2) (by omega)
  have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    obtain ⟨t, ht⟩ := (hpP.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact ⟨t + 1, by omega⟩
  have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal]
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.prod_dvd_prod_of_dvd _ _ hall_even
  rcases lt_trichotomy n.primeFactors.card 1 with hc0 | hc1 | hc2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hprod_n := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, Finset.prod_singleton] at hbal hprod_n
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have he1 : 1 ≤ n.factorization p :=
      hpP.factorization_pos_of_dvd hpos.ne' (Nat.mem_primeFactors.mp hp_mem).2.1
    have hgt1 : 1 < p ^ n.factorization p := one_lt_pow₀ hpP.one_lt (by omega)
    omega
  · have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 (show 2 ≤ n.primeFactors.card by omega)).trans h2pow
    obtain ⟨k, hk⟩ := h4
    exact h2ndvd ⟨2 * k, by omega⟩

lemma two_adic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := unitary_perfect_even hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2_dvd : 2 ∣ n := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.insert_erase h2_mem, Finset.prod_insert (Finset.notMem_erase 2 _)] at hbal
  have h1_odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hpow_even : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left hpow_even).mpr hd
    omega
  have h1_fac0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h1_odd
  have hprod_nz : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac_lhs :
      ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hprod_nz, Finsupp.add_apply, h1_fac0, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity)]
    simp
  have hfac_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
    omega
  rw [← hfac_rhs, ← hbal, hfac_lhs]

lemma nonempty_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card := by
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := hfac2 ▸ Nat.ordProj_dvd n 2
  let m := n / 2 ^ padicValNat 2 n
  have hn_eq : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' h2pow_dvd
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 => ?_
    rw [hm0, mul_zero] at hn_eq
    exact hpos.ne hn_eq
  have h2_not_m : ¬ 2 ∣ m := by
    intro h2m
    have hpow_succ : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      have hd : 2 ^ (padicValNat 2 n + 1) ∣ 2 ^ padicValNat 2 n * m := by
        rw [pow_succ]
        exact mul_dvd_mul_left _ h2m
      rwa [hn_eq] at hd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp hpow_succ
    omega
  by_contra! hemp_card
  have hemp : n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  apply hnsq
  intro x hx
  by_cases hx1 : x = 1
  · exact hx1 ▸ isUnit_one
  · exfalso
    obtain ⟨q, hqP, hqx⟩ := Nat.exists_prime_and_dvd hx1
    have hq2_m : q ^ 2 ∣ m := by
      rw [pow_two]
      exact (mul_dvd_mul hqx hqx).trans hx
    have hq_m : q ∣ m := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2_m
    have hq_ne2 : q ≠ 2 := fun h => h2_not_m (h ▸ hq_m)
    have hm_dvd_n : m ∣ n := ⟨2 ^ padicValNat 2 n, by rw [mul_comm]; exact hn_eq.symm⟩
    have hq2_n : q ^ 2 ∣ n := hq2_m.trans hm_dvd_n
    have hq_n : q ∣ n := hq_m.trans hm_dvd_n
    have hq_pf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hq_n, hpos.ne'⟩
    have hq_ge2 : 2 ≤ n.factorization q :=
      (hqP.pow_dvd_iff_le_factorization hpos.ne').mp hq2_n
    have hq_in : q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q) :=
      Finset.mem_filter.mpr ⟨hq_pf, hq_ne2, hq_ge2⟩
    rw [hemp] at hq_in
    exact Finset.notMem_empty q hq_in

lemma mod3_pow_odd {x : ℕ} (hx : x % 3 = 2) : ∀ k : ℕ, x ^ (2 * k + 1) % 3 = 2
  | 0 => by simpa using hx
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two, Nat.mul_mod, mod3_pow_odd hx k, Nat.mul_mod x x, hx]

lemma rational_unitary_euler {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hppow : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  have hn_q_nz : (n : ℚ) ≠ 0 := by positivity
  have hrew : ∀ p ∈ n.primeFactors,
      (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hq_nz : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (pow_pos hpP.pos (n.factorization p)).ne'
    push_cast
    field_simp [hq_nz]
    ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_div_distrib, hbal, hppow]
  field_simp [hn_q_nz]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  rintro ⟨h1_rep, h1_bud⟩ ⟨A₃, h2⟩ ⟨A₀, h3⟩
  refine ⟨max A₃ A₀, fun n hn hnsq => ?_⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := unitary_perfect_even hn
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2bal := two_adic_balance hn
  have hR₂_card : 1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card :=
    nonempty_repeated_odd_primes hn hnsq
  by_cases h3dvd : 3 ∣ n
  · have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
    have h1_3dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem _ h3mem
    exact (h2 n hn hnsq h3dvd ha1 hR₂_card h2bal h1_3dvd).trans (le_max_left A₃ A₀)
  · have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2mem : 2 ∈ n.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
      by_contra hnd
      have := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    have ha_even : padicValNat 2 n % 2 = 0 := by
      by_contra hodd
      obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 2 * k + 1 := ⟨padicValNat 2 n / 2, by omega⟩
      have hmod2 : 2 ^ padicValNat 2 n % 3 = 2 := by
        rw [hk]; exact mod3_pow_odd (by decide : 2 % 3 = 2) k
      have h3_f : 3 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hfac2]; exact Nat.dvd_of_mod_eq_zero (by omega)
      have h3_2n : 3 ∣ 2 * n := by
        rw [← hbal]; exact h3_f.trans (Finset.dvd_prod_of_mem _ h2mem)
      exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    have hdisj_SR : Disjoint S₁ R₂ := by
      rw [Finset.disjoint_left]
      intro p h1p h2p
      have e1 := (Finset.mem_filter.mp h1p).2.2
      have e2 := (Finset.mem_filter.mp h2p).2.2
      omega
    have hunion_SR : S₁ ∪ R₂ = n.primeFactors.erase 2 := by
      ext p
      simp only [S₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
      · rintro ⟨hp2, hpf⟩
        obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
        have he1 : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hpos.ne' hpn
        by_cases he_eq1 : n.factorization p = 1
        · exact Or.inl ⟨hpf, hp2, he_eq1⟩
        · exact Or.inr ⟨hpf, hp2, by omega⟩
    have hS₁_budget : ∑ p ∈ S₁, (1 + p).factorization 2 ≤ padicValNat 2 n := by
      have hsplit_sum :
          ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
            (∑ p ∈ S₁, (1 + p).factorization 2) +
            (∑ q ∈ R₂, (1 + q ^ n.factorization q).factorization 2) := by
        rw [← hunion_SR, Finset.sum_union hdisj_SR]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      have hR₂_ge1 : 1 ≤ ∑ q ∈ R₂, (1 + q ^ n.factorization q).factorization 2 := by
        have hone_each : ∀ q ∈ R₂, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
          intro q hq
          obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hq
          have hqP : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
          obtain ⟨t, ht⟩ := (hqP.odd_of_ne_two hq2).pow (n := n.factorization q)
          exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨t + 1, by omega⟩
        calc
          1 ≤ R₂.card := hR₂_card
          _ = ∑ _q ∈ R₂, 1 := by simp
          _ ≤ ∑ q ∈ R₂, (1 + q ^ n.factorization q).factorization 2 :=
            Finset.sum_le_sum hone_each
      omega
    have hS₁_props : ∀ p ∈ S₁, 7 ≤ p ∧ p % 6 = 1 := by
      intro p hp
      obtain ⟨hp_pf, hp2, hp_e1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hp_pf
      have hp3 : p ≠ 3 := fun h => h3dvd (h ▸ hpn)
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp2)
      have hp_not0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hp_not2 : p % 3 ≠ 2 := by
        intro hm2
        have h3_1p : 3 ∣ 1 + p ^ n.factorization p := by
          rw [hp_e1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
        have h3_2n : 3 ∣ 2 * n := by
          rw [← hbal]; exact h3_1p.trans (Finset.dvd_prod_of_mem _ hp_pf)
        exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
      exact ⟨by have := hpP.two_le; omega, by omega⟩
    have hR₂_props : ∀ q ∈ R₂, 5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0) := by
      intro q hq
      obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, hqn, _⟩ := Nat.mem_primeFactors.mp hq_pf
      have hq3 : q ≠ 3 := fun h => h3dvd (h ▸ hqn)
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
      refine ⟨by have := hqP.two_le; omega, fun hqm2 => ?_⟩
      by_contra he_odd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization q = 2 * k + 1 := ⟨n.factorization q / 2, by omega⟩
      have hmod : q ^ n.factorization q % 3 = 2 := by
        rw [hk]; exact mod3_pow_odd hqm2 k
      have h3_1q : 3 ∣ 1 + q ^ n.factorization q := Nat.dvd_of_mod_eq_zero (by omega)
      have h3_2n : 3 ∣ 2 * n := by
        rw [← hbal]; exact h3_1q.trans (Finset.dvd_prod_of_mem _ hq_pf)
      exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
    -- Prove 16 ≤ padicValNat 2 n unconditionally from H1
    have ha16 : 16 ≤ padicValNat 2 n := by
      by_contra! hlt16
      have heul := rational_unitary_euler hn
      rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
        ← hunion_SR, Finset.prod_union hdisj_SR] at heul
      have hS₁_pow1 :
          ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
            ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [hS₁_pow1, hfac2] at heul
      have hR₂_le : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) ≤ 520 / 441 :=
        h1_rep R₂ (fun q => n.factorization q) fun q hq =>
          ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1,
           (hR₂_props q hq).1, (Finset.mem_filter.mp hq).2.2⟩
      have hS₁_all : ∀ p ∈ S₁, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 := fun p hp =>
        ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
         (hS₁_props p hp).1, (hS₁_props p hp).2⟩
      obtain ⟨hS_exp, hS_14⟩ := h1_bud S₁ hS₁_all
      have hS₁_nn : 0 ≤ ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
        Finset.prod_nonneg fun p _ => by positivity
      have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      by_cases ha2 : padicValNat 2 n = 2
      · rw [ha2] at heul hS₁_budget
        have h2_val : (1 + 1 / ((2 ^ 2 : ℕ) : ℚ)) = 5 / 4 := by norm_num
        have hpow_le : (14 / 13 : ℚ) ^ (∑ p ∈ S₁, (1 + p).factorization 2) ≤ (14 / 13 : ℚ) ^ 2 :=
          pow_le_pow_right₀ (by norm_num) hS₁_budget
        have hS_le : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ 2 := hS_exp.trans hpow_le
        have hm1 : (5 / 4 : ℚ) * (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
            (5 / 4 : ℚ) * (520 / 441) := by linarith
        have hm2 := mul_le_mul hm1 hS_le hS₁_nn (by norm_num)
        rw [h2_val] at heul
        have hrew : ((5 / 4 : ℚ) * ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
            (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
        rw [hrew] at hm2
        norm_num at hm2
      · by_cases ha6 : padicValNat 2 n ≤ 6
        · have ha4 : 4 ≤ padicValNat 2 n := by omega
          have h16_le : (16 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
            exact_mod_cast ((show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) ha4)
          have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 17 / 16 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) h16_le
            linarith
          have hpow_le :
              (14 / 13 : ℚ) ^ (∑ p ∈ S₁, (1 + p).factorization 2) ≤ (14 / 13 : ℚ) ^ 6 :=
            pow_le_pow_right₀ (by norm_num) (hS₁_budget.trans ha6)
          have hS_le : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ 6 := hS_exp.trans hpow_le
          have hm1 :
              (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
              (17 / 16 : ℚ) * (520 / 441) :=
            mul_le_mul h2_le hR₂_le hR₂_nn (by norm_num)
          have hm2 := mul_le_mul hm1 hS_le hS₁_nn (by norm_num)
          have hrew :
              ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
          rw [hrew] at hm2
          norm_num at hm2
        · have ha8 : 8 ≤ padicValNat 2 n := by omega
          have ha14 : padicValNat 2 n ≤ 14 := by omega
          have h256_le : (256 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
            exact_mod_cast ((show 256 = 2 ^ 8 by decide) ▸ Nat.pow_le_pow_right (by decide) ha8)
          have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 257 / 256 := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 256) h256_le
            linarith
          have hS_lt : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) < 28224 / 16705 :=
            hS_14 (hS₁_budget.trans ha14)
          have hm1 :
              (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
              (257 / 256 : ℚ) * (520 / 441) :=
            mul_le_mul h2_le hR₂_le hR₂_nn (by norm_num)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hS₁_nn
          have hrew :
              ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
                ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
          linarith
    exact (h3 n hn hnsq h3dvd ha_even ha16 hR₂_card hS₁_budget hS₁_props hR₂_props).trans
      (le_max_right A₃ A₀)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R7
