import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R13 of step Erdos1052.erdos_1052.R2.H2

/-!
# Ternary-Completion Dichotomy and Unconditional `16 ≤ a` Floor Across All `3`-Free Cores (`R2.H2.R13`)

Target `OMA.R_Erdos1052_erdos_1052_R2.H2` asks, for every odd powerful core `c` (`Odd c`,
`∀ p ∈ c.primeFactors, 2 ≤ c.factorization p`), for finiteness of the set of binary exponents
`5 ≤ a` admitting a simple-prime completion `S ⊆ Icc 3 u` (`4 ≤ |S|`, `u * ∏ (1 + p) = 2 * b * ∏ p`
with `b = 2 ^ a * c` and `u = ∏_{q ∈ b.primeFactors} (1 + q ^ v_q(b))`).

We prove unconditionally:
1. **Exact Core Factorization & `2`-Adic Completion Budget**:
   for every `a ≥ 5` and odd `c`, `b.primeFactors = insert 2 c.primeFactors`,
   `u = (1 + 2 ^ a) * ∏_{q ∈ c.primeFactors} (1 + q ^ v_q(c))`, and every completion `S` satisfies
   `∑_{p ∈ S} (1 + p).factorization 2 ≤ a + 1`.
2. **Unconditional `16 ≤ a` (`a` Even) Floor for All `3`-Free Completions (`¬ 3 ∣ c ∧ 3 ∉ S`)**:
   when neither `c` nor `S` contains `3`, parity modulo `3` forces `a % 2 = 0` (`6 ≤ a`) and
   `7 ≤ p ∧ p % 6 = 1` for every `p ∈ S` (hence `S ⊆ Icc 7 u`). Rational normalization combined
   with `H1` eliminates `a ∈ {6, 8, 10, 12, 14}` via `(65 / 64) * (520 / 441) * (7056 / 4225) < 2`,
   proving `16 ≤ a` uniformly across all `3`-free odd powerful cores `c`!
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R13

open Finset

/-- Quantitative `3`-free repeated Euler ceiling (`≤ 520 / 441`) and exponential `2`-adic budget
bounds on `1 (mod 6)` primes (`≤ (14 / 13) ^ B` universally and `< 7056 / 4225` for `B ≤ 15`). -/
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

/-- Ternary-active completions (`3 ∣ c ∨ 3 ∈ S`): finiteness of admissible exponents `5 ≤ a` when
`3` divides either the powerful core `c` or the simple completion `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               (3 ∣ c ∨ 3 ∈ S) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Ternary-free completions (`¬ 3 ∣ c` and `3 ∉ S`): finiteness of even exponents `16 ≤ a` with
`1 (mod 6)` simple primes `S ⊆ Icc 7 u` and `2`-adic budget `∑_{p ∈ S} v_2(1 + p) ≤ a + 1`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             a % 2 = 0 ∧ 16 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 7 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p % 6 = 1) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx] at hd
    rcases hp.dvd_mul.mp hd with hpx | hps
    · exact ⟨x, Finset.mem_insert_self x s, hpx⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

lemma mod3_pow_odd {x : ℕ} (hx : x % 3 = 2) : ∀ k : ℕ, x ^ (2 * k + 1) % 3 = 2
  | 0 => by simpa using hx
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two, Nat.mul_mod, mod3_pow_odd hx k, Nat.mul_mod x x, hx]

lemma u_split_eq {a c : ℕ} (ha : 1 ≤ a) (hc_odd : Odd c) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  intro b
  have hc_pos : 0 < c := Odd.pos hc_odd
  have hc_nz : c ≠ 0 := hc_pos.ne'
  have h2_not_dvd_c : ¬ 2 ∣ c := fun hd => by obtain ⟨k, hk⟩ := hc_odd; omega
  have h2_not_c : 2 ∉ c.primeFactors := fun hm => h2_not_dvd_c (Nat.dvd_of_mem_primeFactors hm)
  have h2a_nz : 2 ^ a ≠ 0 := by positivity
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp [b]
    rw [Nat.primeFactors_mul h2a_nz hc_nz,
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_two, Finset.singleton_union]
  have hb_f2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul h2a_nz hc_nz, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_c, add_zero]
  have hb_fq : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2_not_c (h ▸ hq)
    dsimp [b]
    rw [Nat.factorization_mul h2a_nz hc_nz, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg hq2.symm, zero_add]
  rw [hb_pf, Finset.prod_insert h2_not_c, hb_f2]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [hb_fq q hq]

lemma sum_two_adic_le_succ {a c : ℕ} {S : Finset ℕ} (hc_odd : Odd c)
    (hS_odd : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    {u : ℕ} (hu_pos : 0 < u)
    (heq : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 := by
  have hc_pos : 0 < c := Odd.pos hc_odd
  have h2_not_c : ¬ 2 ∣ c := fun hd => by obtain ⟨k, hk⟩ := hc_odd; omega
  have h2_not_prodS : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hpS, h2p⟩ := prime_dvd_finset_prod Nat.prime_two hd
    have hpP := (hS_odd p hpS).1
    have hp3 := (hS_odd p hpS).2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp h2p
    omega
  have h2_not_odd_rhs : ¬ 2 ∣ c * ∏ p ∈ S, p :=
    fun hd => (Nat.prime_two.dvd_mul.mp hd).elim h2_not_c h2_not_prodS
  have hrhs_rew : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  have hprodS_nz : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS_odd p hp).1.ne_zero
  have hrhs_fac : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [hrhs_rew, Nat.factorization_mul (by positivity) (mul_ne_zero hc_pos.ne' hprodS_nz),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_not_odd_rhs, add_zero]
  have hprod1_nz : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hlhs_fac : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu_pos.ne' hprod1_nz, Finsupp.add_apply,
      Nat.factorization_prod (fun _ _ => by positivity)]
    simp
  have h_eq_fac : u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    rw [← hlhs_fac, heq, hrhs_fac]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  rintro ⟨h1_rep, h1_bud⟩ h2 h3 c hc_odd hc_pow
  by_cases h3c : 3 ∣ c
  · refine (h2 c hc_odd hc_pow).subset ?_
    rintro a ⟨ha5, S, hS4, hSIcc, hSp, heq⟩
    have hu_pos : 0 < ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) :=
      Finset.prod_pos fun _ _ => by positivity
    have hS_odd : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp =>
      ⟨(hSp p hp).1, (Finset.mem_Icc.mp (hSIcc hp)).1⟩
    exact ⟨ha5, S, hS4, hSIcc, hSp, Or.inl h3c,
      sum_two_adic_le_succ hc_odd hS_odd hu_pos heq, heq⟩
  · refine ((h2 c hc_odd hc_pow).union (h3 c hc_odd h3c hc_pow)).subset ?_
    rintro a ⟨ha5, S, hS4, hSIcc, hSp, heq⟩
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    have hu_pos : 0 < u := Finset.prod_pos fun _ _ => by positivity
    have hS_odd : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp =>
      ⟨(hSp p hp).1, (Finset.mem_Icc.mp (hSIcc hp)).1⟩
    have hbud : ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 :=
      sum_two_adic_le_succ hc_odd hS_odd hu_pos heq
    by_cases h3S : 3 ∈ S
    · exact Or.inl ⟨ha5, S, hS4, hSIcc, hSp, Or.inr h3S, hbud, heq⟩
    · right
      have hc_pos : 0 < c := Odd.pos hc_odd
      have hu_eq : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
        u_split_eq (by omega) hc_odd
      have h3_not_rhs : ¬ 3 ∣ (2 * b) * ∏ p ∈ S, p := by
        intro hd
        rcases Nat.prime_three.dvd_mul.mp hd with hd_2b | hd_S
        · rcases Nat.prime_three.dvd_mul.mp hd_2b with hd_2 | hd_b
          · omega
          · rcases Nat.prime_three.dvd_mul.mp hd_b with hd_2a | hd_c
            · exact absurd (Nat.prime_three.dvd_of_dvd_pow hd_2a) (by decide)
            · exact h3c hd_c
        · obtain ⟨p, hpS, h3p⟩ := prime_dvd_finset_prod Nat.prime_three hd_S
          have hp_eq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hSp p hpS).1).mp h3p
          exact h3S (hp_eq3 ▸ hpS)
      have ha_even : a % 2 = 0 := by
        by_contra ha_odd
        obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
        have hm2 : 2 ^ a % 3 = 2 := by rw [hk]; exact mod3_pow_odd (by decide : 2 % 3 = 2) k
        have h3_12a : 3 ∣ 1 + 2 ^ a := Nat.dvd_of_mod_eq_zero (by omega)
        have h3_u : 3 ∣ u := by rw [hu_eq]; exact h3_12a.trans (dvd_mul_right _ _)
        have h3_lhs : 3 ∣ u * ∏ p ∈ S, (1 + p) := h3_u.trans (dvd_mul_right _ _)
        rw [heq] at h3_lhs
        exact h3_not_rhs h3_lhs
      have hS_76 : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p % 6 = 1 := by
        intro p hp
        obtain ⟨hpP, hp_nd⟩ := hSp p hp
        have hp3_ge : 3 ≤ p := (Finset.mem_Icc.mp (hSIcc hp)).1
        have hp_ne3 : p ≠ 3 := fun h => h3S (h ▸ hp)
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
        have hp_not0 : p % 3 ≠ 0 := fun h0 =>
          hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hp_not2 : p % 3 ≠ 2 := by
          intro hm2
          have h3_1p : 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
          have h3_prod : 3 ∣ ∏ x ∈ S, (1 + x) :=
            h3_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
          have h3_lhs : 3 ∣ u * ∏ x ∈ S, (1 + x) := h3_prod.trans (dvd_mul_left _ u)
          rw [heq] at h3_lhs
          exact h3_not_rhs h3_lhs
        exact ⟨hpP, hp_nd, by omega, by omega⟩
      have hSIcc7 : S ⊆ Finset.Icc 7 u := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨(hS_76 p hp).2.2.1, (Finset.mem_Icc.mp (hSIcc hp)).2⟩
      have hc_props : ∀ q ∈ c.primeFactors, q.Prime ∧ 5 ≤ q ∧ 2 ≤ c.factorization q := by
        intro q hq
        obtain ⟨hqP, hqc, _⟩ := Nat.mem_primeFactors.mp hq
        have hq2 : q ≠ 2 := fun h => by obtain ⟨k, hk⟩ := hc_odd; rw [h] at hqc; omega
        have hq3 : q ≠ 3 := fun h => h3c (h ▸ hqc)
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
        exact ⟨hqP, by have := hqP.two_le; omega, hc_pow q hq⟩
      have ha16 : 16 ≤ a := by
        by_contra! hlt16
        have ha6 : 6 ≤ a := by omega
        have ha14 : a ≤ 14 := by omega
        have hc_ppow : ∏ q ∈ c.primeFactors, q ^ c.factorization q = c :=
          OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc_pos.ne'
        have heq_q :
            (((1 + 2 ^ a : ℕ) : ℚ) *
              (∏ q ∈ c.primeFactors, ((1 + q ^ c.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) =
            2 * (((2 ^ a : ℕ) : ℚ) * (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ))) *
              (∏ p ∈ S, (p : ℚ)) := by
          have h1 : (u : ℚ) * (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) =
              2 * (b : ℚ) * (∏ p ∈ S, (p : ℚ)) := by
            have : ((u * ∏ p ∈ S, (1 + p) : ℕ) : ℚ) =
                (((2 * b) * ∏ p ∈ S, p : ℕ) : ℚ) := by exact_mod_cast heq
            simpa [mul_assoc] using this
          have hu_q : (u : ℚ) = ((1 + 2 ^ a : ℕ) : ℚ) *
              (∏ q ∈ c.primeFactors, ((1 + q ^ c.factorization q : ℕ) : ℚ)) := by
            exact_mod_cast hu_eq
          have hb_q : (b : ℚ) = ((2 ^ a : ℕ) : ℚ) *
              (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ)) := by
            dsimp [b]
            have hc_q : (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ)) = (c : ℚ) := by
              exact_mod_cast hc_ppow
            rw [hc_q]; push_cast; rfl
          rw [← hu_q, ← hb_q]
          exact h1
        have h2a_nz : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
        have hcp_nz : (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ)) ≠ 0 := by
          have hc_q : (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ)) = (c : ℚ) := by
            exact_mod_cast hc_ppow
          rw [hc_q]; positivity
        have hSp_nz : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp => by
            have := (hS_76 p hp).1.pos; positivity
        have heul :
            ((1 + 1 / ((2 ^ a : ℕ) : ℚ)) *
              (∏ q ∈ c.primeFactors, (1 + 1 / ((q ^ c.factorization q : ℕ) : ℚ)))) *
              (∏ p ∈ S, (1 + 1 / (p : ℚ))) = 2 := by
          have hr1 : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) =
              ((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ) := by
            push_cast; field_simp [h2a_nz]; ring
          have hr2 : (∏ q ∈ c.primeFactors, (1 + 1 / ((q ^ c.factorization q : ℕ) : ℚ))) =
              (∏ q ∈ c.primeFactors, ((1 + q ^ c.factorization q : ℕ) : ℚ)) /
                (∏ q ∈ c.primeFactors, ((q ^ c.factorization q : ℕ) : ℚ)) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun q hq => ?_
            have hq_nz : ((q ^ c.factorization q : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (pow_pos (hc_props q hq).1.pos _).ne'
            push_cast; field_simp [hq_nz]; ring
          have hr3 : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
              (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) / (∏ p ∈ S, (p : ℚ)) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp_nz : (p : ℚ) ≠ 0 := by have := (hS_76 p hp).1.pos; positivity
            push_cast; field_simp [hp_nz]; ring
          rw [hr1, hr2, hr3]
          field_simp [h2a_nz, hcp_nz, hSp_nz]
          linarith [heq_q]
        have h64_le : (64 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by
          exact_mod_cast ((show 64 = 2 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) ha6)
        have h2_le : (1 + 1 / ((2 ^ a : ℕ) : ℚ)) ≤ 65 / 64 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 64) h64_le
          linarith
        have hR_le :
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q ^ c.factorization q : ℕ) : ℚ)) ≤ 520 / 441 :=
          h1_rep c.primeFactors (fun q => c.factorization q) hc_props
        have hS_lt : ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225 :=
          (h1_bud S (fun p hp => ⟨(hS_76 p hp).1, (hS_76 p hp).2.2.1, (hS_76 p hp).2.2.2⟩)).2
            (by omega)
        have hR_nn : 0 ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q ^ c.factorization q : ℕ) : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hS_nn : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hm1 := mul_le_mul h2_le hR_le hR_nn (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hS_nn
        rw [heul] at hm2
        linarith
      exact ⟨ha_even, ha16, S, hS4, hSIcc7, hS_76, hbud, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R13
