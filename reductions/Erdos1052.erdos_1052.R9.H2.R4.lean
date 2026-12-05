import OMAReductions.R_Erdos1052_erdos_1052_R9
import Mathlib

-- Reduction Erdos1052.erdos_1052.R9.H2.R4 of step Erdos1052.erdos_1052.R9.H2

/-!
# Exact `2`-Adic Balance and Unconditional `16 ≤ v_2(n)` Ternary-Free Floor for `R9.H2` (`R9.H2.R4`)

Target `OMA.R_Erdos1052_erdos_1052_R9.H2` asks for a uniform bound `A` on `padicValNat 2 n` across
all unitary perfect numbers `n` with `5 ≤ padicValNat 2 n`, equipped with the Egyptian-fraction
unitary divisor sum, the `5 / 4` harmonic small cluster, and a simple odd prime factor `p ≤ 4 * v_2(n)`.

We prove unconditionally:
1. **Unitary Euler product & exact `2`-adic valuation balance (`two_adic_balance`)**:
   `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` and
   `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`.
2. **Unconditional `16 ≤ padicValNat 2 n` (`65536 ∣ n`) floor in the `3`-free branch (`main`)**:
   whenever `¬ 3 ∣ n` and `5 ≤ padicValNat 2 n`, parity modulo `3` forces `padicValNat 2 n` to be
   even (`6 ≤ padicValNat 2 n`), every simple odd prime `p ∈ S₁(n)` satisfies `7 ≤ p ∧ p % 6 = 1`
   (including the small-cluster witness `p ≤ 4 * padicValNat 2 n`), and the `2`-adic budget bound
   in `H1` eliminates `padicValNat 2 n ∈ {6, 8, 10, 12, 14}` via
   `(65 / 64) * (520 / 441) * (7056 / 4225) = 1911 / 960 < 2`!
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R4

open Finset

/-- Quantitative `3`-free repeated Euler ceiling (`≤ 520 / 441`) and `2`-adic budget bounds on
`1 (mod 6)` primes (`≤ (14 / 13) ^ B` universally and `< 7056 / 4225` for `B ≤ 15`). -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∑ p ∈ S, (1 + p).factorization 2 ≤ 15 →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225)

/-- Ternary-divisible branch (`3 ∣ n`, `5 ≤ v_2(n)`): uniform bound on `padicValNat 2 n` carrying
both the `R9.H2` harmonic/Egyptian invariants and exact `2`-adic / ternary divisibility. -/
def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ padicValNat 2 n →
    3 ∣ n →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    padicValNat 2 n ≤ A₃

/-- Ternary-free branch (`¬ 3 ∣ n`): uniform bound on `padicValNat 2 n` equipped with even
`16 ≤ padicValNat 2 n`, a `1 (mod 6)` simple prime `p ≤ 4 * padicValNat 2 n`, and `2`-adic balance. -/
def H3 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    padicValNat 2 n % 2 = 0 →
    16 ≤ padicValNat 2 n →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, 7 ≤ p ∧ p % 6 = 1 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
    padicValNat 2 n ≤ A₀

lemma two_adic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2_dvd : 2 ∣ n := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn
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

lemma mod3_pow_odd {x : ℕ} (hx : x % 3 = 2) : ∀ k : ℕ, x ^ (2 * k + 1) % 3 = 2
  | 0 => by simpa using hx
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two, Nat.mul_mod, mod3_pow_odd hx k, Nat.mul_mod x x, hx]

lemma rational_unitary_euler {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn
  have hppow : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R9.prod_primeFactors_pow_self hpos.ne'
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  rintro ⟨h1_rep, h1_bud⟩ ⟨A₃, h2⟩ ⟨A₀, h3⟩
  refine ⟨max A₃ A₀, fun n hn ha5 hegypt hclust hex_simple => ?_⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn
  have h2bal := two_adic_balance hn ha1
  by_cases h3dvd : 3 ∣ n
  · have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
    have h1_3dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
    exact (h2 n hn ha5 h3dvd hegypt hclust hex_simple hbal h2bal h1_3dvd).trans (le_max_left A₃ A₀)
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
        rw [← hbal]
        exact h3_f.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem)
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
    have hS₁_budget : ∑ p ∈ S₁, (1 + p).factorization 2 ≤ padicValNat 2 n + 1 := by
      have hsplit_sum :
          ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
            (∑ p ∈ S₁, (1 + p).factorization 2) +
            (∑ q ∈ R₂, (1 + q ^ n.factorization q).factorization 2) := by
        rw [← hunion_SR, Finset.sum_union hdisj_SR]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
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
          rw [← hbal]
          exact h3_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp_pf)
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
        rw [← hbal]
        exact h3_1q.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hq_pf)
      exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
    obtain ⟨p0, hp0_mem, hp0_ne2, hp0_e1, hp0_le⟩ := hex_simple
    have hp0_S₁ : p0 ∈ S₁ := Finset.mem_filter.mpr ⟨hp0_mem, hp0_ne2, hp0_e1⟩
    have hp0_76 := hS₁_props p0 hp0_S₁
    have hex_76 : ∃ p ∈ n.primeFactors,
        7 ≤ p ∧ p % 6 = 1 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n :=
      ⟨p0, hp0_mem, hp0_76.1, hp0_76.2, hp0_e1, hp0_le⟩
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
      obtain ⟨_, hS_15⟩ := h1_bud S₁ hS₁_all
      have hS₁_nn : 0 ≤ ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
        Finset.prod_nonneg fun p _ => by positivity
      have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      have ha6 : 6 ≤ padicValNat 2 n := by omega
      have ha14 : padicValNat 2 n ≤ 14 := by omega
      have h64_le : (64 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
        exact_mod_cast ((show 64 = 2 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) ha6)
      have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 65 / 64 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 64) h64_le
        linarith
      have hS_lt : ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) < 7056 / 4225 :=
        hS_15 (by omega)
      have hm1 :
          (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
            (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
          (65 / 64 : ℚ) * (520 / 441) :=
        mul_le_mul h2_le hR₂_le hR₂_nn (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm1 hS₁_nn
      have hrew :
          ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
            ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) *
          (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
      rw [hrew] at hm2
      linarith
    exact (h3 n hn h3dvd ha_even ha16 hegypt hclust hex_76 hbal h2bal hS₁_props hR₂_props).trans
      (le_max_right A₃ A₀)

end OMA.R_Erdos1052_erdos_1052_R9_H2_R4
