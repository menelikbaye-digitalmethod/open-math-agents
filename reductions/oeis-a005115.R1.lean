import OMAStatements.S_oeis_a005115
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Primorial (`W`-trick) structural reduction of OEIS A005115 (Granville's conjecture)

We reduce `OMA.S_oeis_a005115.main` (Andrew Granville's conjecture that for every
`n ≥ 3` there is an `n`-term arithmetic progression of primes whose last term is at
most `n! + 1`) to an exact equivalence `main ↔ H1 ∧ H2` in the primorial (`W`-trick)
parameterization `d = k * P`, where `P(m) = ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p`.

Unconditionally proved here:
1. **Prime-step divisibility** (`prime_dvd_step_of_prime_ap`): for every `n ≥ 3`
   and every `n`-term prime arithmetic progression `a + i * d` (`0 < d`), EVERY
   prime `p < n` divides `d` (minimal-counterexample proof in `ZMod p`).
2. **Primorial divisibility, coprimality, and starting-prime bound**:
   `P(n - 1) ∣ d`, `Nat.Coprime a P(n - 1)`, `n ≤ a`, and `P(n - 1) ∣ (n - 1)!`
   (hence `P(n - 1) ≤ (n - 1)!`).
3. **Exact dichotomy at `p = n`**:
   - When `n` is composite: `n < a` and `P(n) ∣ d` (`P(n) = P(n - 1)`).
   - When `n` is prime: either `a = n` (an initial-prime progression with `n ∤ d`)
     or `n ∣ (d / P(n - 1))` (equivalently `P(n) ∣ d` and `n < a`).
4. **Unconditional resolution of all small lengths `3 ≤ n ≤ 13`**:
   explicit verified prime progressions for every `n ∈ {3, 4, ..., 13}`
   (including the exceptional initial-prime progressions `(3, 2)` for `n = 3` and
   `(5, 6)` for `n = 5`, plus compact shared witnesses `(199, 210)` for `n = 7..10`,
   `(110437, 13860)` for `n = 11, 12`, and `(4943, 60060)` for `n = 13`).
5. **Exact equivalence `main ↔ H1 ∧ H2`**:
   - `H1`: composite lengths `n ≥ 14` in the full-primorial parameterization `d = k * P(n)`,
     with `n < a` and `Nat.Coprime a P(n)`.
   - `H2`: prime lengths `n ≥ 17` in the `P(n - 1)` parameterization `d = k * P(n - 1)`,
     with `n ≤ a`, `Nat.Coprime a P(n - 1)`, and the exact dichotomy `a = n ∨ n ∣ k`.
-/

namespace OMA.R_oeis_a005115_R1

open Finset

/-! ### Part 1: Primorial divisibility, coprimality, and dichotomy at `p = n` -/

lemma prime_dvd_step_of_prime_ap {n a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * d).Prime) :
    ∀ p : ℕ, p < n → p.Prime → p ∣ d := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hpn hp
    by_contra hpndvd
    have : Fact p.Prime := ⟨hp⟩
    have hd0 : (d : ZMod p) ≠ 0 := by
      intro h
      exact hpndvd ((ZMod.natCast_eq_zero_iff d p).mp h)
    let z : ZMod p := -(a : ZMod p) * (d : ZMod p)⁻¹
    let i₀ : ℕ := z.val
    have hi₀_lt : i₀ < p := ZMod.val_lt z
    have hdiv : p ∣ a + i₀ * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      change (a : ZMod p) + (z.val : ZMod p) * (d : ZMod p) = 0
      rw [ZMod.natCast_zmod_val]
      simp [z, mul_assoc, inv_mul_cancel₀ hd0]
    have hprime_i₀ : (a + i₀ * d).Prime := hap ⟨i₀, lt_trans hi₀_lt hpn⟩
    have heq : a + i₀ * d = p := (Nat.prime_dvd_prime_iff_eq hp hprime_i₀).mp hdiv |>.symm
    cases hi₀ : i₀ with
    | zero =>
      rw [hi₀, zero_mul, add_zero] at heq
      have hprime_p : (a + p * d).Prime := hap ⟨p, hpn⟩
      have hdiv_p : p ∣ a + p * d := by
        rw [heq]
        exact ⟨1 + d, by ring⟩
      have heq_p : p = a + p * d := (Nat.prime_dvd_prime_iff_eq hp hprime_p).mp hdiv_p
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    | succ j =>
      rw [hi₀] at heq
      have hap_prime : a.Prime := by simpa using hap ⟨0, by omega⟩
      have ha_lt_p : a < p := by
        have hpos : 0 < (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) hd
        omega
      have ha_dvd_d : a ∣ d := ih a ha_lt_p (lt_trans ha_lt_p hpn) hap_prime
      have hprime_1 : (a + 1 * d).Prime := hap ⟨1, by have := hp.two_le; omega⟩
      have hdiv_1 : a ∣ a + 1 * d := by
        rcases ha_dvd_d with ⟨q, rfl⟩
        exact ⟨1 + q, by ring⟩
      have heq_1 : a = a + 1 * d := (Nat.prime_dvd_prime_iff_eq hap_prime hprime_1).mp hdiv_1
      omega

lemma primorial_pos (m : ℕ) :
    0 < ∏ p ∈ (Finset.range m).filter Nat.Prime, p := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

lemma prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (b : ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ b) :
    (∏ p ∈ s, p) ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr hqp
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

lemma primorial_dvd_step {n a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * d).Prime) :
    (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ d := by
  apply prod_primes_dvd_of_forall_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
    exact prime_dvd_step_of_prime_ap hd hap p (Finset.mem_range.mp hmem) hprime

lemma primorial_dvd_factorial {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ (n - 1).factorial := by
  apply prod_primes_dvd_of_forall_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
    have hlt : p < n := Finset.mem_range.mp hmem
    exact Nat.dvd_factorial hprime.pos (by omega)

lemma primorial_le_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ (Finset.range n).filter Nat.Prime, p ≤ (n - 1).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos (n - 1)) (primorial_dvd_factorial hn)

lemma coprime_start_primorial {n a d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * d).Prime) :
    Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
  have hpdvd : p ∣ d := prime_dvd_step_of_prime_ap hd hap p (Finset.mem_range.mp hmem) hprime
  rw [Nat.Coprime, Nat.gcd_comm]
  exact (hprime.coprime_iff_not_dvd).mpr (fun hpa => by
    have hprime_1 : (a + 1 * d).Prime := hap ⟨1, by omega⟩
    have hdiv_1 : p ∣ a + 1 * d := by
      rcases hpa with ⟨qa, rfl⟩
      rcases hpdvd with ⟨qd, rfl⟩
      exact ⟨qa + qd, by ring⟩
    have heq : p = a + 1 * d := (Nat.prime_dvd_prime_iff_eq hprime hprime_1).mp hdiv_1
    have ha_pos : 0 < a := (by simpa using hap ⟨0, by omega⟩ : a.Prime).pos
    have hle : p ≤ a := Nat.le_of_dvd ha_pos hpa
    omega)

lemma len_le_start_of_prime_ap {n a d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * d).Prime) :
    n ≤ a := by
  by_contra hlt
  have hap0 : a.Prime := by simpa using hap ⟨0, by omega⟩
  have hadvd : a ∣ d := prime_dvd_step_of_prime_ap hd hap a (by omega) hap0
  have hprime_1 : (a + 1 * d).Prime := hap ⟨1, by omega⟩
  have hdiv_1 : a ∣ a + 1 * d := by
    rcases hadvd with ⟨q, rfl⟩
    exact ⟨1 + q, by ring⟩
  have heq : a = a + 1 * d := (Nat.prime_dvd_prime_iff_eq hap0 hprime_1).mp hdiv_1
  omega

lemma primorial_succ_eq_of_not_prime {n : ℕ} (hcomp : ¬ n.Prime) :
    ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p =
      ∏ p ∈ (Finset.range n).filter Nat.Prime, p := by
  rw [Finset.range_add_one, Finset.filter_insert, if_neg hcomp]

lemma prime_len_dichotomy {n a d : ℕ} (hn : 2 ≤ n) (hnp : n.Prime) (hd : 0 < d)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * d).Prime) :
    a = n ∨ n ∣ d := by
  by_cases hndvd : n ∣ d
  · exact Or.inr hndvd
  · left
    have : Fact n.Prime := ⟨hnp⟩
    have hd0 : (d : ZMod n) ≠ 0 := by
      intro h
      exact hndvd ((ZMod.natCast_eq_zero_iff d n).mp h)
    let z : ZMod n := -(a : ZMod n) * (d : ZMod n)⁻¹
    let i₀ : ℕ := z.val
    have hi₀_lt : i₀ < n := ZMod.val_lt z
    have hdiv : n ∣ a + i₀ * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      change (a : ZMod n) + (z.val : ZMod n) * (d : ZMod n) = 0
      rw [ZMod.natCast_zmod_val]
      simp [z, mul_assoc, inv_mul_cancel₀ hd0]
    have hprime_i₀ : (a + i₀ * d).Prime := hap ⟨i₀, hi₀_lt⟩
    have heq : a + i₀ * d = n := (Nat.prime_dvd_prime_iff_eq hnp hprime_i₀).mp hdiv |>.symm
    have hle : n ≤ a := len_le_start_of_prime_ap hn hd hap
    have hi0 : i₀ * d = 0 := by omega
    omega

/-! ### Part 2: Unconditional resolution of all small lengths `3 ≤ n ≤ 13` -/

lemma ap_of_longer {n m a d : ℕ} (hnm : n ≤ m)
    (hap : ∀ i : Fin m, (a + (i : ℕ) * d).Prime) :
    ∀ i : Fin n, (a + (i : ℕ) * d).Prime :=
  fun i => hap ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩

lemma case_n_3 :
    ∃ a d : ℕ, 0 < d ∧ a + (3 - 1) * d ≤ Nat.factorial 3 + 1 ∧
      ∀ i : Fin 3, (a + (i : ℕ) * d).Prime := by
  refine ⟨3, 2, by decide, by decide, fun i => ?_⟩
  fin_cases i <;> norm_num

lemma ap_5_6 : ∀ i : Fin 5, (5 + (i : ℕ) * 6).Prime := by
  intro i
  fin_cases i <;> norm_num

lemma case_n_4 :
    ∃ a d : ℕ, 0 < d ∧ a + (4 - 1) * d ≤ Nat.factorial 4 + 1 ∧
      ∀ i : Fin 4, (a + (i : ℕ) * d).Prime :=
  ⟨5, 6, by decide, by decide, ap_of_longer (by decide) ap_5_6⟩

lemma case_n_5 :
    ∃ a d : ℕ, 0 < d ∧ a + (5 - 1) * d ≤ Nat.factorial 5 + 1 ∧
      ∀ i : Fin 5, (a + (i : ℕ) * d).Prime :=
  ⟨5, 6, by decide, by decide, ap_5_6⟩

lemma case_n_6 :
    ∃ a d : ℕ, 0 < d ∧ a + (6 - 1) * d ≤ Nat.factorial 6 + 1 ∧
      ∀ i : Fin 6, (a + (i : ℕ) * d).Prime := by
  refine ⟨7, 30, by decide, by decide, fun i => ?_⟩
  fin_cases i <;> norm_num

lemma ap_199_210 : ∀ i : Fin 10, (199 + (i : ℕ) * 210).Prime := by
  intro i
  fin_cases i <;> norm_num

lemma case_n_7_to_10 {n : ℕ} (hn7 : 7 ≤ n) (hn10 : n ≤ 10) :
    ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime := by
  refine ⟨199, 210, by decide, ?_, ap_of_longer hn10 ap_199_210⟩
  have h1 : 199 + (n - 1) * 210 ≤ 2089 := by omega
  have h2 : Nat.factorial 7 ≤ n.factorial := Nat.factorial_le hn7
  have h7 : Nat.factorial 7 = 5040 := by decide
  omega

lemma ap_110437_13860 : ∀ i : Fin 12, (110437 + (i : ℕ) * 13860).Prime := by
  intro i
  fin_cases i <;> norm_num

lemma case_n_11_to_12 {n : ℕ} (hn11 : 11 ≤ n) (hn12 : n ≤ 12) :
    ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime := by
  refine ⟨110437, 13860, by decide, ?_, ap_of_longer hn12 ap_110437_13860⟩
  have h1 : 110437 + (n - 1) * 13860 ≤ 262897 := by omega
  have h2 : Nat.factorial 11 ≤ n.factorial := Nat.factorial_le hn11
  have h11 : Nat.factorial 11 = 39916800 := by decide
  omega

lemma case_n_13 :
    ∃ a d : ℕ, 0 < d ∧ a + (13 - 1) * d ≤ Nat.factorial 13 + 1 ∧
      ∀ i : Fin 13, (a + (i : ℕ) * d).Prime := by
  refine ⟨4943, 60060, by decide, ?_, fun i => ?_⟩
  · have h13 : Nat.factorial 13 = 6227020800 := by decide
    omega
  · fin_cases i <;> norm_num

lemma small_cases {n : ℕ} (hn3 : 3 ≤ n) (hn13 : n ≤ 13) :
    ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime := by
  by_cases h3 : n = 3
  · subst h3; exact case_n_3
  by_cases h4 : n = 4
  · subst h4; exact case_n_4
  by_cases h5 : n = 5
  · subst h5; exact case_n_5
  by_cases h6 : n = 6
  · subst h6; exact case_n_6
  by_cases h10 : n ≤ 10
  · exact case_n_7_to_10 (by omega) h10
  by_cases h12 : n ≤ 12
  · exact case_n_11_to_12 (by omega) h12
  have h13 : n = 13 := by omega
  subst h13
  exact case_n_13

/-! ### Part 3: Residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (composite lengths `n ≥ 14`, full-primorial `W`-trick):
for every composite `n ≥ 14`, there exist `a > n` coprime to the primorial `P(n)`
and a positive multiplier `k` such that `a + i * (k * P(n))` (`0 ≤ i < n`) is a
prime arithmetic progression with last term at most `n! + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ¬ n.Prime →
    ∃ a k : ℕ, n < a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residual Hypothesis 2 (prime lengths `n ≥ 17`, primorial `P(n - 1)` `W`-trick):
for every prime `n ≥ 17`, there exist `a ≥ n` coprime to `P(n - 1)` and a positive
multiplier `k` satisfying the exact dichotomy `a = n ∨ n ∣ k` such that
`a + i * (k * P(n - 1))` (`0 ≤ i < n`) is a prime arithmetic progression with last
term at most `n! + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 ≤ n → n.Prime →
    ∃ a k : ℕ, n ≤ a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∧
      (a = n ∨ n ∣ k) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime

lemma reduction_mp (hmain : type_of% @OMA.S_oeis_a005115.main) : H1 ∧ H2 := by
  constructor
  · intro n hn hcomp
    obtain ⟨a, d, hd, hbound, hap⟩ := hmain n (by omega)
    have hP_eq := primorial_succ_eq_of_not_prime hcomp
    have hPdvd : (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ d := primorial_dvd_step hd hap
    rcases hPdvd with ⟨k, hdk⟩
    have hPpos := primorial_pos n
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hle : n ≤ a := len_le_start_of_prime_ap (by omega) hd hap
    have ha_prime : a.Prime := by simpa using hap ⟨0, by omega⟩
    have hlt : n < a := lt_of_le_of_ne hle (fun h => hcomp (h ▸ ha_prime))
    have hcop : Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) :=
      coprime_start_primorial (by omega) hd hap
    have hdk' : d = k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p := by
      rw [hP_eq, mul_comm, ← hdk]
    refine ⟨a, k, hlt, hkpos, by rwa [hP_eq], by rwa [← hdk'], ?_⟩
    intro i
    simpa [hdk'] using hap i
  · intro n hn hnp
    obtain ⟨a, d, hd, hbound, hap⟩ := hmain n (by omega)
    have hPdvd : (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ d := primorial_dvd_step hd hap
    rcases hPdvd with ⟨k, hdk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hle : n ≤ a := len_le_start_of_prime_ap (by omega) hd hap
    have hcop : Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) :=
      coprime_start_primorial (by omega) hd hap
    have hdk' : d = k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p := by
      rw [mul_comm, ← hdk]
    have hdich : a = n ∨ n ∣ k := by
      rcases prime_len_dichotomy (by omega) hnp hd hap with ha_eq | hn_dvd_d
      · exact Or.inl ha_eq
      · right
        have hncop : Nat.Coprime n (∏ p ∈ (Finset.range n).filter Nat.Prime, p) := by
          apply Nat.Coprime.prod_right
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
          exact (Nat.coprime_primes hnp hprime).mpr (ne_of_gt (Finset.mem_range.mp hmem))
        rw [hdk'] at hn_dvd_d
        exact hncop.dvd_of_dvd_mul_right hn_dvd_d
    refine ⟨a, k, hle, hkpos, hcop, hdich, by rwa [← hdk'], ?_⟩
    intro i
    simpa [hdk'] using hap i

lemma reduction_mpr (h1 : H1) (h2 : H2) : type_of% @OMA.S_oeis_a005115.main := by
  intro n hn3
  by_cases hle13 : n ≤ 13
  · exact small_cases hn3 hle13
  · by_cases hnp : n.Prime
    · have hn17 : 17 ≤ n := by
        by_contra hlt
        have h14 : n = 14 ∨ n = 15 ∨ n = 16 := by omega
        rcases h14 with rfl | rfl | rfl <;> norm_num at hnp
      obtain ⟨a, k, _, hkpos, _, _, hbound, hap⟩ := h2 n hn17 hnp
      exact ⟨a, k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p,
        Nat.mul_pos hkpos (primorial_pos n), hbound, hap⟩
    · obtain ⟨a, k, _, hkpos, _, hbound, hap⟩ := h1 n (by omega) hnp
      exact ⟨a, k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p,
        Nat.mul_pos hkpos (primorial_pos (n + 1)), hbound, hap⟩

/-- Exact reduction of `OMA.S_oeis_a005115.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005115.main :=
  reduction_mpr

end OMA.R_oeis_a005115_R1
