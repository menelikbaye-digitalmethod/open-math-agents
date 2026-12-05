import OMAStatements.S_mo_501356
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith

namespace OMA.R_mo_501356_R1

open OMA.S_mo_501356

/-!
# Reduction of `mo-501356` (Goldbach / Lemoine Conjectures for Square-Index Primes)

We prove an **exact equivalence reduction** (`main ↔ H1 ∧ H2`) of Zhi-Wei Sun's two additive
conjectures for `SP = {p_{k^2} : k ≥ 1}`, noting `@perturbedmuffin`'s verification up to `10^6`
(desk note `#492421`):
1. **Structural Properties of `squareIndexPrime`:**
   - Every `squareIndexPrime k` is prime (`squareIndexPrime_prime`).
   - `squareIndexPrime 1 = 2` (`squareIndexPrime_one`) is the unique even element; every
     `squareIndexPrime k` for `k ≥ 2` is odd (`squareIndexPrime_odd`).
   - Strict monotonicity on `{k | 1 ≤ k}` (`squareIndexPrime_strictMono`).
   - Quadratic lower bound `k ^ 2 + 1 ≤ squareIndexPrime k` for `k ≥ 1` (`squareIndexPrime_ge_sq`),
     forcing explicit index bounds `i ≤ (2 * n).sqrt` (Part i) and `i ≤ (2 * n + 1).sqrt` (Part ii).
2. **Exact Parity Normal Forms (`even_part_normal_form`, `odd_part_normal_form`):**
   - In Part (i) (`n > 3286`), sorting the four indices via a 4-wire sorting network eliminates
     1, 3, or 4 copies of `p_{1^2} = 2`, leaving only 4 odd `SP` primes or 2 odd `SP` primes `+ 4`.
   - In Part (ii) (`n > 3200`), parity eliminates `k = 1, 2 ≤ j` and `i = j = k = 1`, leaving only
     `2 ≤ k ≤ j ≤ i` (`1 ≤ m ≤ k`) or `p_{i^2} + 8`.
3. **Exact Equivalence (`reduction_mp`, `main`):**
   Splits `OMA.S_mo_501356.main` equivalently into the parity-normalized, index-bounded even (`H1`)
   and odd (`H2`) subgoals.
-/

/-- Every `squareIndexPrime k` is prime. -/
lemma squareIndexPrime_prime (k : ℕ) : (squareIndexPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k ^ 2 - 1)

/-- `squareIndexPrime 1 = 2` (the unique even element of `SP`). -/
lemma squareIndexPrime_one : squareIndexPrime 1 = 2 := by
  dsimp only [squareIndexPrime]
  norm_num

/-- Quadratic lower bound `k ^ 2 + 1 ≤ squareIndexPrime k` for all `k ≥ 1`. -/
lemma squareIndexPrime_ge_sq {k : ℕ} (hk : 1 ≤ k) : k ^ 2 + 1 ≤ squareIndexPrime k := by
  dsimp only [squareIndexPrime]
  have h1 : k ^ 2 - 1 + 2 ≤ Nat.nth Nat.Prime (k ^ 2 - 1) := Nat.add_two_le_nth_prime (k ^ 2 - 1)
  have hsq : 1 ≤ k ^ 2 := by nlinarith
  omega

/-- Strict monotonicity of `squareIndexPrime` on `{k | 1 ≤ k}`. -/
lemma squareIndexPrime_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    squareIndexPrime a < squareIndexPrime b := by
  dsimp only [squareIndexPrime]
  have hsq : a ^ 2 - 1 < b ^ 2 - 1 := by
    have h1 : 1 ≤ a ^ 2 := by nlinarith
    have h2 : a ^ 2 < b ^ 2 := by nlinarith
    omega
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hsq

/-- Every `squareIndexPrime k` with `k ≥ 2` is odd. -/
lemma squareIndexPrime_odd {k : ℕ} (hk : 2 ≤ k) : Odd (squareIndexPrime k) := by
  have hp : (squareIndexPrime k).Prime := squareIndexPrime_prime k
  have hgt2 : 2 < squareIndexPrime k := by
    rw [← squareIndexPrime_one]
    exact squareIndexPrime_strictMono (by decide) (by omega)
  exact hp.odd_of_ne_two (by omega)

/-- Elementary 4-element sorting lemma preserving a symmetric sum. -/
lemma sort4_sum (f : ℕ → ℕ) (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ x y z w : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧
      f a + f b + f c + f d = f w + f z + f y + f x := by
  have swap2 : ∀ u v : ℕ,
      ∃ u' v' : ℕ, u' ≤ v' ∧ min u v = u' ∧ max u v = v' ∧ f u + f v = f u' + f v' := by
    intro u v
    by_cases h : u ≤ v
    · exact ⟨u, v, h, min_eq_left h, max_eq_right h, rfl⟩
    · exact ⟨v, u, le_of_not_ge h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
        add_comm _ _⟩
  obtain ⟨a1, b1, h1, hmin1, hmax1, hs1⟩ := swap2 a b
  obtain ⟨c1, d1, h2, hmin2, hmax2, hs2⟩ := swap2 c d
  obtain ⟨a2, c2, h3, hmin3, hmax3, hs3⟩ := swap2 a1 c1
  obtain ⟨b2, d2, h4, hmin4, hmax4, hs4⟩ := swap2 b1 d1
  obtain ⟨b3, c3, h5, hmin5, hmax5, hs5⟩ := swap2 b2 c2
  have ha1 : 0 < a1 := by omega
  have hc1 : 0 < c1 := by omega
  have ha2 : 0 < a2 := by omega
  have ha2_le_b3 : a2 ≤ b3 := by omega
  have hc3_le_d2 : c3 ≤ d2 := by omega
  refine ⟨a2, b3, c3, d2, ha2, ha2_le_b3, h5, hc3_le_d2, ?_⟩
  omega

/-- Exact parity normal form and index bound for Part (i) (`n > 3286`). -/
lemma even_part_normal_form {n : ℕ} (hn : 3286 < n) :
    (∃ i j k m : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < m ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m) ↔
    (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + 4) ∨
    (∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m) := by
  constructor
  · rintro ⟨i₀, j₀, k₀, m₀, hi₀, hj₀, hk₀, hm₀, heq⟩
    obtain ⟨m, k, j, i, hm_pos, hmk, hkj, hji, hsum⟩ :=
      sort4_sum squareIndexPrime i₀ j₀ k₀ m₀ hi₀ hj₀ hk₀ hm₀
    have h2n : 2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m := by
      omega
    have hi_le : i ≤ (2 * n).sqrt := by
      rw [Nat.le_sqrt]
      have hsq : i ^ 2 + 1 ≤ squareIndexPrime i := squareIndexPrime_ge_sq (by omega)
      nlinarith
    by_cases hm2 : 2 ≤ m
    · exact Or.inr ⟨i, j, k, m, hm2, hmk, hkj, hji, hi_le, h2n⟩
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hk2 : 2 ≤ k
      · exfalso
        obtain ⟨ri, hri⟩ := squareIndexPrime_odd (by omega : 2 ≤ i)
        obtain ⟨rj, hrj⟩ := squareIndexPrime_odd (by omega : 2 ≤ j)
        obtain ⟨rk, hrk⟩ := squareIndexPrime_odd hk2
        rw [squareIndexPrime_one, hri, hrj, hrk] at h2n
        omega
      · have hk1 : k = 1 := by omega
        subst hk1
        by_cases hj2 : 2 ≤ j
        · refine Or.inl ⟨i, j, hj2, hji, hi_le, ?_⟩
          rw [squareIndexPrime_one] at h2n
          omega
        · exfalso
          have hj1 : j = 1 := by omega
          subst hj1
          by_cases hi2 : 2 ≤ i
          · obtain ⟨ri, hri⟩ := squareIndexPrime_odd hi2
            rw [squareIndexPrime_one, hri] at h2n
            omega
          · have hi1 : i = 1 := by omega
            subst hi1
            rw [squareIndexPrime_one] at h2n
            omega
  · rintro (⟨i, j, hj2, hji, _, heq⟩ | ⟨i, j, k, m, hm2, hmk, hkj, hji, _, heq⟩)
    · refine ⟨i, j, 1, 1, by omega, by omega, by decide, by decide, ?_⟩
      rw [squareIndexPrime_one]
      omega
    · exact ⟨i, j, k, m, by omega, by omega, by omega, by omega, heq⟩

/-- Exact parity normal form and index bound for Part (ii) (`n > 3200`). -/
lemma odd_part_normal_form {n : ℕ} :
    (∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + 2 * squareIndexPrime m) ↔
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧ 2 * n + 1 = squareIndexPrime i + 8) ∨
    (∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ 2 ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + 2 * squareIndexPrime m) := by
  constructor
  · rintro ⟨i, j, k, m, hm, hmk, hkj, hji, heq⟩
    have hi_le : i ≤ (2 * n + 1).sqrt := by
      rw [Nat.le_sqrt]
      have hsq : i ^ 2 + 1 ≤ squareIndexPrime i := squareIndexPrime_ge_sq (by omega)
      nlinarith
    by_cases hk2 : 2 ≤ k
    · exact Or.inr ⟨i, j, k, m, hm, hmk, hk2, hkj, hji, hi_le, heq⟩
    · have hk1 : k = 1 := by omega
      have hm1 : m = 1 := by omega
      subst hk1 hm1
      by_cases hj2 : 2 ≤ j
      · exfalso
        obtain ⟨ri, hri⟩ := squareIndexPrime_odd (by omega : 2 ≤ i)
        obtain ⟨rj, hrj⟩ := squareIndexPrime_odd hj2
        rw [squareIndexPrime_one, hri, hrj] at heq
        omega
      · have hj1 : j = 1 := by omega
        subst hj1
        by_cases hi2 : 2 ≤ i
        · refine Or.inl ⟨i, hi2, hi_le, ?_⟩
          rw [squareIndexPrime_one] at heq
          omega
        · exfalso
          have hi1 : i = 1 := by omega
          subst hi1
          rw [squareIndexPrime_one] at heq
          omega
  · rintro (⟨i, hi2, _, heq⟩ | ⟨i, j, k, m, hm, hmk, hk2, hkj, hji, _, heq⟩)
    · refine ⟨i, 1, 1, 1, by decide, by decide, by decide, by omega, ?_⟩
      rw [squareIndexPrime_one]
      omega
    · exact ⟨i, j, k, m, hm, hmk, hkj, hji, heq⟩

/-- Hypothesis `H1` (Parity-Normalized, Index-Bounded Even Square-Index Prime Conjecture):
every even integer `2 * n` (`n > 3286`) is either `p_{i^2} + p_{j^2} + 4` (`2 ≤ j ≤ i ≤ √(2n)`)
or a sum of four odd square-index primes (`2 ≤ m ≤ k ≤ j ≤ i ≤ √(2n)`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3286 < n →
    (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + 4) ∨
    (∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m)

/-- Hypothesis `H2` (Parity-Normalized, Index-Bounded Odd Square-Index Prime Conjecture):
every odd integer `2 * n + 1` (`n > 3200`) is either `p_{i^2} + 8` (`2 ≤ i ≤ √(2n+1)`)
or `p_{i^2} + p_{j^2} + p_{k^2} + 2 * p_{m^2}` with `1 ≤ m ≤ k`, `2 ≤ k ≤ j ≤ i ≤ √(2n+1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3200 < n →
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧ 2 * n + 1 = squareIndexPrime i + 8) ∨
    (∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ 2 ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + 2 * squareIndexPrime m)

/-- Forward direction: `OMA.S_mo_501356.main` implies both `H1` and `H2` (exact equivalence). -/
lemma reduction_mp (h : type_of% @OMA.S_mo_501356.main) : H1 ∧ H2 :=
  ⟨fun n hn => (even_part_normal_form hn).mp (h.1 n hn),
   fun n hn => odd_part_normal_form.mp (h.2 n hn)⟩

/-- Main reduction theorem: parity-normalized even (`H1`) and odd (`H2`) subgoals together imply
`OMA.S_mo_501356.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_501356.main :=
  fun h1 h2 =>
    ⟨fun n hn => (even_part_normal_form hn).mpr (h1 n hn),
     fun n hn => odd_part_normal_form.mpr (h2 n hn)⟩

end OMA.R_mo_501356_R1
