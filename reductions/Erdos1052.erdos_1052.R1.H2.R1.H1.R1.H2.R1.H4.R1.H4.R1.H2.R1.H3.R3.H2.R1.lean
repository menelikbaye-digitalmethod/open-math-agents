import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2
-- Credit: @albertmorenos

/-!
# The `19 ∣ n`, `¬ 13 ∣ n` branch for `z = 257`, `32 ∣ e`, `a ≡ 8 (mod 16)`, `a ≥ 24`

Write `P` for the simple odd primes of `n` (every odd prime but `257`). In this branch `5` is the only
`p ∈ P` with `3 ∣ p + 1` and `19` the only one with `5 ∣ p + 1`, so every other `p ∈ P` is `1 (mod 3)`.

1. `31 ∉ P` is impossible: a case split on `127 ∈ P`, `37 ∈ P` (the possible kept parent of `19`),
   then `73` (of `37`) and `223` (of `7`), each leaf closed by the abundancy bound `close257` (weights on
   the chains `3 ← 5 ← 19 ← 37 ← …`, `7 ← …`, `127 ← …`) or by `lower_kill` (a subset with
   abundancy `≥ 2`).
2. `31 ∈ P` forces `37, 61, 127, 151 ∉ P` (each would push the abundancy of `{3, 5, 7, 19, 31, ·}`
   to `≥ 2`). Then `223 ∉ P` (no kept parent `223` of `7`) is impossible too: a generated case
   tree on `433, 607, 1213, 3463, 991` with seven `close257` leaves (Section 3b).
   What is left is `223 ∈ P`, split on its first possible kept parent `1783`:
   H1 (`1783 ∣ n`) and H2 (`¬ 1783 ∣ n`). There the abundancy of known primes comes within
   `4·10⁻⁷` of `2` (e.g. `{3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927, 8191, 32887, 228223}`),
   so the closing bound needs finer constants than `close257` or a different argument.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill
  far_step zleaves_one)

/-- `31 ∣ n`, `223 ∣ n` (the kept parent of `7`) and `1783 ∣ n` (the first possible kept parent of
`223`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
    padicValNat 2 n ≤ A

/-- `31 ∣ n`, `223 ∣ n` and `¬ 1783 ∣ n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. The closing bound for `z = 257` (copied from the parent reduction, where it is private).

theorem zl257 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
        ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
          (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))) := by
  refine zleaves_one (z := 257) (s := 5) (q0 := 4111) (by norm_num) (by norm_num) (by norm_num)
    ?_ hLp hleaf
  intro k hk1 hk5 hp
  interval_cases k <;> first | rfl | (norm_num at hp)

theorem close257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hM : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hMb : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · exact h1
  have hZ1 : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hZ2 := zl257 (fun x hx => hP x (hLP hx)) hleaf
  have hZ := hZ1.trans hZ2
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity
  have hLprod : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hMb hZ hZ0 hM0
  have hpow : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have hle : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hdiv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 24 := one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hkk : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2 := by
    have hpow2 : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hpos2 : (0 : ℚ) < (257 : ℚ) ^ 2 := by positivity
    have hpose : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
    push_cast
    rw [div_le_div_iff₀ hpose hpos2]
    nlinarith
  have hfront : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) :=
    mul_le_mul hpow hkk (by positivity) (by positivity)
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot := hmain.trans (mul_le_mul hfront hLprod hL0 (by positivity))
  linarith

-- Section 2. Arithmetic helpers and kept-parent lower bounds.
theorem mod3_of_unique {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hno3 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h1 : p % 3 ≠ 0 := fun h0 => hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
    (Nat.dvd_of_mod_eq_zero h0)).symm
  have h2 : p % 3 ≠ 2 := fun h2 => hno3 (Nat.dvd_of_mod_eq_zero (by omega))
  omega


-- Section 1b. Lower bounds for kept parents (each candidate below the bound is excluded explicitly).

theorem nx19_151 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37} : Finset ℕ))
    : 151 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 9 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_223 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13} : Finset ℕ))
    : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 33 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx37_3181 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({73} : Finset ℕ))
    : 3181 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 87 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 11 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx127_39877 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    : 39877 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 315 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 13 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 29 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 61 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 73 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 103 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 17 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 71 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_1777 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 19, 31, 43, 61, 67, 73} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13, 223} : Finset ℕ))
    : 1777 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 255 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 31 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 43 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 61 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 67 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 73 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 19 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

-- Section 2. Facts shared by every case of the branch `3, 5, 7, 19 ∈ P`, `13 ∉ P`.

theorem base_facts {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) :
    (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, 5 ∣ p + 1 → p = 19) ∧
    (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∈ P) ∧
    (∀ p ∈ P, ∀ p' ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∣ p' + 1 →
      p = p') := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have n257 : ∀ q : ℕ, q ≠ 257 → q ∉ ({257} : Finset ℕ) := fun q hq h =>
    hq (Finset.mem_singleton.mp h)
  have hu3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hu5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp h5p =>
    F3 5 (by norm_num) (by norm_num) (by decide) p hp 19 h19P h5p (by decide)
  have hmod : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod3_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (hu3 p hp h3p))
  refine ⟨hu3, hu5, hmod, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hq2 hq257 hq3 hq5 hd
    have hqP := F1 q hq hq2 (n257 q hq257) p hp hd
    have := hmod q hqP (by omega) hq5
    omega
  · intro p hp q hq hq2 hq257
    exact F6 q hq hq2 (n257 q hq257) p hp
  · intro p hp q hq hq2 hq257 hd
    exact F1 q hq hq2 (n257 q hq257) p hp hd
  · intro p hp p' hp' q hq hq2 hq257 hd hd'
    exact F3 q hq hq2 (n257 q hq257) p hp p' hp' hd hd'

theorem ne35_of_dvd {p c : ℕ} (hc : 7 ≤ c) (hd : c ∣ p + 1) : p ≠ 3 ∧ p ≠ 5 := by
  constructor
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · nlinarith
    subst hk1
    omega

-- Section 3. The four leaves of the branch `31 ∉ P`.

/-- `127 ∉ P`, `37 ∉ P`. -/
theorem leafA {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, hc31, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∉ P`, `37 ∈ P`, `73 ∉ P`. -/
theorem leafB {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∈ P) (h73P : 73 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 37; · subst e5; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e5, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31, hc127,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∉ P`. -/
theorem leafC {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∈ P`, `73 ∉ P`, `223 ∉ P`. -/
theorem leafD {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∈ P) (h73P : 73 ∉ P) (h223P : 223 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  have hno73 : ∀ p ∈ P, ¬ 73 ∣ p + 1 := fun p hp h =>
    h73P (hF1 p hp 73 (by norm_num) (by norm_num) (by norm_num) h)
  -- `43`, `61`, `67` are not in `P`: their successors carry `11`, `31`, `17`.
  have hno43 : ∀ p ∈ P, ¬ 43 ∣ p + 1 := fun p hp h => by
    have h43 := hF1 p hp 43 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 43 h43 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hno61 : ∀ p ∈ P, ¬ 61 ∣ p + 1 := fun p hp h => by
    have h61 := hF1 p hp 61 (by norm_num) (by norm_num) (by norm_num) h
    exact hno31 61 h61 (by norm_num)
  have hno67 : ∀ p ∈ P, ¬ 67 ∣ p + 1 := fun p hp h => by
    have h67 := hF1 p hp 67 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 67 h67 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (1778 / 1776)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e6 : p = 37; · subst e6; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e6, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2,
        hc31, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_1777 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hno13 p hp
          · intro h19
            have := hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num)
            subst this
            norm_num at hd
          · exact hno31 p hp
          · exact hno43 p hp
          · exact hno61 p hp
          · exact hno67 p hp
          · exact hno73 p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact h13P hp
          · exact h223P hp)
      exact far_step (c := 7) (N := 1777) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- The whole branch `31 ∉ P` is impossible. -/
theorem no31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P)
    (h31P : 31 ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  by_cases h37P : 37 ∈ P
  · have h73P : 73 ∉ P := fun h73P => by
      have hsub : ({3, 5, 7, 19, 37, 73} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact lower_kill hP hz E hsub (by norm_num)
    by_cases h127P : 127 ∈ P
    · have h223P : 223 ∉ P := fun h223P => by
        have hsub : ({3, 5, 7, 19, 37, 127, 223} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        exact lower_kill hP hz E hsub (by norm_num)
      exact leafD hP hm he E h5P h19P h13P h31P h37P h73P h223P
    · exact leafB hP hm he E h5P h19P h13P h31P h127P h37P h73P
  · by_cases h127P : 127 ∈ P
    · exact leafC hP hm he E h5P h19P h13P h31P h37P
    · exact leafA hP hm he E h5P h19P h13P h31P h127P h37P

-- Section 3b. The branch `31 ∈ P`, `223 ∉ P` (generated case tree).

theorem b223_nx1 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 1213 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 1213 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 14761 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 14 := by omega
  obtain rfl : p = 1213 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_nx2 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 3463 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 3463 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 22162 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 8 := by omega
  obtain rfl : p = 3463 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_leaf1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hI_1213 : 1213 ∈ P) (hI_3463 : 3463 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (3779072 / 2237985)
    else if x = 5 then (944768 / 745995)
    else if x = 7 then (87942784 / 76743543)
    else if x = 19 then (472384 / 447597)
    else if x = 31 then (32 / 31)
    else if x = 433 then (76949936 / 76743543)
    else if x = 607 then (2243824 / 2237985)
    else if x = 1213 then (4480267 / 4475970)
    else if x = 3463 then (76772632 / 76743543)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e1213 : p = 1213; · subst e1213; simp [β]; norm_num
    by_cases e3463 : p = 3463; · subst e3463; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, e1213, e3463, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 ∨ c = 1213 ∨ c = 3463 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607, n1213, n3463⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, n1213, n3463, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · have e := hF3 p hp 3463 hI_3463 433 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 1213 hI_1213 607 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx1 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 1213) (N := 14761) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx2 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 3463) (N := 22162) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx3 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 1213 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 1213 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 7235 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 7 := by omega
  obtain rfl : p = 1213 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_nx4 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({3463} : Finset ℕ))
    : 8403 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 21 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hI_1213 : 1213 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_3463 : 3463 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (7409664 / 4387421)
    else if x = 5 then (5557248 / 4387421)
    else if x = 7 then (2084192 / 1819033)
    else if x = 19 then (4631040 / 4387421)
    else if x = 31 then (32 / 31)
    else if x = 433 then (1823668 / 1819033)
    else if x = 607 then (4399488 / 4387421)
    else if x = 1213 then (4392252 / 4387421)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e1213 : p = 1213; · subst e1213; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, e1213, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 ∨ c = 1213 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607, n1213⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, n1213, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx4 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_3463 hp)
      exact far_step (c := 433) (N := 8403) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 1213 hI_1213 607 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx3 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 1213) (N := 7235) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx5 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({1213} : Finset ℕ))
    : 2629 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 6 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · omega
  · omega

theorem b223_nx6 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 3462 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 9 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_1213 : 1213 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (673280 / 398799)
    else if x = 5 then (168320 / 132933)
    else if x = 7 then (1717648 / 1498613)
    else if x = 19 then (420800 / 398799)
    else if x = 31 then (32 / 31)
    else if x = 433 then (1502942 / 1498613)
    else if x = 607 then (399760 / 398799)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx6 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 433) (N := 3462) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx5 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_1213 hp)
      exact far_step (c := 607) (N := 2629) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx7 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37, 151, 607} : Finset ℕ))
    : 1094 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 59 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · omega

theorem b223_nx8 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1730 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 5 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_leaf4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_607 : 607 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (35040 / 20767)
    else if x = 5 then (26280 / 20767)
    else if x = 7 then (858576 / 748657)
    else if x = 19 then (21900 / 20767)
    else if x = 31 then (32 / 31)
    else if x = 433 then (107322 / 106951)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx7 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_37 hp
          · exact hX_151 hp
          · exact hX_607 hp)
      exact far_step (c := 19) (N := 1094) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx8 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 433) (N := 1730) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx9 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1213 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 3 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · omega
  · omega

theorem b223_nx10 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021, 1063, 1777, 2113, 2281, 2953, 3121} : Finset ℕ))
    : 3188 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 457 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_nx11 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 991 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 991 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 5547 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 7 := by omega
  obtain rfl : p = 991 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_leaf5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_607 : 607 ∈ P) (hI_991 : 991 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1063 : 1063 ∉ P := fun hq => by have := hF3 1063 hq 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this
  have hn_1777 : 1777 ∉ P := fun hq => hX_127 (hF1 1777 hq 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2113 : 2113 ∉ P := fun hq => hX_151 (hF1 2113 hq 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_41 : 41 ∉ P := fun hq => by have := hmod 41 hq (by norm_num) (by norm_num); norm_num at this
  have hn_163 : 163 ∉ P := fun hq => hn_41 (hF1 163 hq 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2281 : 2281 ∉ P := fun hq => hn_163 (hF1 2281 hq 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_53 : 53 ∉ P := fun hq => by have := hmod 53 hq (by norm_num) (by norm_num); norm_num at this
  have hn_211 : 211 ∉ P := fun hq => hn_53 (hF1 211 hq 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2953 : 2953 ∉ P := fun hq => hn_211 (hF1 2953 hq 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_3121 : 3121 ∉ P := fun hq => hX_223 (hF1 3121 hq 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (512 / 303)
    else if x = 5 then (128 / 101)
    else if x = 7 then (25512 / 22309)
    else if x = 19 then (320 / 303)
    else if x = 31 then (2840576 / 2748043)
    else if x = 607 then (304 / 303)
    else if x = 991 then (2751808 / 2748043)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e991 : p = 991; · subst e991; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e607, e991, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 607 ∨ c = 991 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n607, n991⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n607, n991, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx10 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp
          · exact hn_1063 hp
          · exact hn_1777 hp
          · exact hn_2113 hp
          · exact hn_2281 hp
          · exact hn_2953 hp
          · exact hn_3121 hp)
      exact far_step (c := 7) (N := 3188) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 991 hI_991 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx9 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 607) (N := 1213) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx11 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 991) (N := 5547) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx12 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1213 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 3 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · omega
  · omega

theorem b223_nx13 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021, 1063} : Finset ℕ))
    : 1568 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 226 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega

theorem b223_nx14 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({61, 991, 2293} : Finset ℕ))
    : 2774 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 91 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_leaf6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_607 : 607 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) (hX_991 : 991 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1063 : 1063 ∉ P := fun hq => by have := hF3 1063 hq 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this
  have hn_2293 : 2293 ∉ P := fun hq => hX_37 (hF1 2293 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (512 / 303)
    else if x = 5 then (128 / 101)
    else if x = 7 then (12552 / 10969)
    else if x = 19 then (320 / 303)
    else if x = 31 then (88800 / 85963)
    else if x = 607 then (304 / 303)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e607, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 607 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n607⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n607, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx13 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp
          · exact hn_1063 hp)
      exact far_step (c := 7) (N := 1568) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx14 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_61 hp
          · exact hX_991 hp
          · exact hn_2293 hp)
      exact far_step (c := 31) (N := 2774) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx12 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 607) (N := 1213) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx15 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37, 151, 607} : Finset ℕ))
    : 1437 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 77 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 17 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_nx16 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021} : Finset ℕ))
    : 1063 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 153 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_nx17 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({61} : Finset ℕ))
    : 991 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 33 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) (hX_607 : 607 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (11504 / 6821)
    else if x = 5 then (8628 / 6821)
    else if x = 7 then (608 / 531)
    else if x = 19 then (7190 / 6821)
    else if x = 31 then (512 / 495)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx16 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp)
      exact far_step (c := 7) (N := 1063) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx15 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_37 hp
          · exact hX_151 hp
          · exact hX_607 hp)
      exact far_step (c := 19) (N := 1437) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx17 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_61 hp)
      exact far_step (c := 31) (N := 991) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem no223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  by_cases hI_433 : 433 ∈ P
  · by_cases hI_607 : 607 ∈ P
    · by_cases hI_1213 : 1213 ∈ P
      · by_cases hI_3463 : 3463 ∈ P
        · exact b223_leaf1 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hI_1213 hI_3463 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223
        · have hX_3463 : 3463 ∉ P := hI_3463
          exact b223_leaf2 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hI_1213 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_3463
      · have hX_1213 : 1213 ∉ P := hI_1213
        exact b223_leaf3 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_1213
    · have hX_607 : 607 ∉ P := hI_607
      exact b223_leaf4 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_607
  · have hX_433 : 433 ∉ P := hI_433
    by_cases hI_607 : 607 ∈ P
    · by_cases hI_991 : 991 ∈ P
      · exact b223_leaf5 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_607 hI_991 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433
      · have hX_991 : 991 ∉ P := hI_991
        exact b223_leaf6 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_607 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433 hX_991
    · have hX_607 : 607 ∉ P := hI_607
      exact b223_leaf7 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433 hX_607

-- Section 4. Assembly.

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 257 := by norm_num
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  have hmem_dvd : ∀ p, p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) →
      p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hdvd_mem : ∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
    fun p hp h2 h257 hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
        Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h257⟩
  have h3P := hdvd_mem 3 (by norm_num) (by norm_num) (by norm_num) h3
  have h5P := hdvd_mem 5 (by norm_num) (by norm_num) (by norm_num) h5
  have h7P := hdvd_mem 7 (by norm_num) (by norm_num) (by norm_num) h7
  have h19P := hdvd_mem 19 (by norm_num) (by norm_num) (by norm_num) h19
  have h13P : 13 ∉ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
    fun h => h13 (hmem_dvd 13 h)
  by_cases h31 : 31 ∣ n
  · have h31P := hdvd_mem 31 (by norm_num) (by norm_num) (by norm_num) h31
    -- each of `37, 61, 127, 151` would bring the abundancy of `{3, 5, 7, 19, 31, ·}` to `≥ 2`
    have hkill : ∀ q ∈ ({37, 61, 127, 151} : Finset ℕ), ¬ q ∣ n := by
      intro q hq hqn
      have hqP := hdvd_mem q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hqn
      have hsub : ({3, 5, 7, 19, 31, q} : Finset ℕ) ⊆
          (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine lower_kill hP hz E hsub ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    have h37 := hkill 37 (by decide)
    have h61 := hkill 61 (by decide)
    have h127 := hkill 127 (by decide)
    have h151 := hkill 151 (by decide)
    by_cases h223 : 223 ∣ n
    · by_cases h1783 : 1783 ∣ n
      · exact (hA1 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223
          h1783).trans (le_max_left _ _)
      · exact (hA2 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223
          h1783).trans (le_max_right _ _)
    · have hX : ∀ q, ¬ q ∣ n →
          q ∉ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
        fun q hq h => hq (hmem_dvd q h)
      exact (no223 hP ha24 he2 E h3P h5P h7P h19P h31P h13P (hX 37 h37) (hX 61 h61)
        (hX 127 h127) (hX 151 h151) (hX 223 h223)).elim
  · exact (no31 hP ha24 he2 E h3P h5P h7P h19P h13P (fun h => h31 (hmem_dvd 31 h))).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
