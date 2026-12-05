import FormalConjectures.ErdosProblems.«366»
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R4 of Erdős Problem 366 — weaker
-- Credit: @Saschadss

/-!
# Real Quadratic Pell Equation and Square-Cube Reduction for Erdős Problem 366 (weaker)

Unlike `R2` (modulo-3 exponent split `a^3 b^4 c^5`) and `R3` (genus-1 Mordell curve
`w^2 = D z^3 + 1`), this reduction extracts the parity of prime exponents (`m = A^3 Y^2` with
`A` squarefree) to map consecutive `3`-full pairs bijectively onto solutions of the classical
real quadratic Pell equation `W^2 - (A * B) * V^2 = 1` with `V = 2 * A * B * X * Y` over the
non-square discriminant `D = A * B > 1`:

* `H1` (Square-cube `2`-fullness criterion for `3`-fullness, standalone provable theorem):
  for any positive `A, Y`, if `A^2 * Y` is `2`-full then `A^3 * Y^2` is `3`-full.
* `H2` (Coprime-squarefree Pell system for consecutive `3`-full integers):
  existence of coprime squarefree `A, B` with `1 < A * B` and positive `X, Y, W` satisfying
  `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`, `W = 2 * A^3 * Y^2 + 1`, and `2`-fullness of
  `A^2 * Y` and `B^2 * X`.

We also prove the exact converse `pell_of_weaker` inside this file, certifying that `H2` is
100% lossless (`Erdos366.erdos_366.variants.weaker ↔ H2`).
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4

/-- Square-cube reduction from `2`-fullness to `3`-fullness: whenever `A, Y > 0` and `A^2 * Y`
is `2`-full, `A^3 * Y^2` is `3`-full. -/
def H1 : Prop :=
  ∀ A Y : ℕ, 0 < A → 0 < Y → Nat.Full 2 (A ^ 2 * Y) → Nat.Full 3 (A ^ 3 * Y ^ 2)

/-- Real quadratic Pell characterization of consecutive `3`-full integers:
there exist coprime squarefree `A, B` with `1 < A * B` and positive `X, Y, W` solving the Pell
equation `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1` with `W = 2 * A^3 * Y^2 + 1` such that
both `A^2 * Y` and `B^2 * X` are `2`-full. -/
def H2 : Prop :=
  ∃ A B X Y W : ℕ,
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧
    Squarefree A ∧ Squarefree B ∧ Nat.Coprime A B ∧ 1 < A * B ∧
    W ^ 2 = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 ∧
    W = 2 * A ^ 3 * Y ^ 2 + 1 ∧
    Nat.Full 2 (A ^ 2 * Y) ∧ Nat.Full 2 (B ^ 2 * X)

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

/-- Every positive `3`-full integer decomposes canonically as `A^3 * Y^2` with `A` squarefree
and `A^2 * Y` being `2`-full. -/
theorem square_cube_decomp {m : ℕ} (hm : 0 < m) (hfull : Nat.Full 3 m) :
    ∃ A Y : ℕ, 0 < A ∧ 0 < Y ∧ Squarefree A ∧ m = A ^ 3 * Y ^ 2 ∧ Nat.Full 2 (A ^ 2 * Y) := by
  let P := m.primeFactors
  let e := m.factorization
  let S := P.filter (fun p => e p % 2 = 1)
  let fY : ℕ → ℕ := fun p => p ^ ((e p - if e p % 2 = 1 then 3 else 0) / 2)
  let A := ∏ p ∈ S, p
  let Y := ∏ p ∈ P, fY p
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hApos : 0 < A := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hYpos : 0 < Y := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hAsf : Squarefree A := squarefree_prod_primes S fun p hp => hpP p (Finset.mem_filter.mp hp).1
  have hEq : m = A ^ 3 * Y ^ 2 := by
    have hA_ite : A = ∏ p ∈ P, (if e p % 2 = 1 then p else 1) := by
      dsimp [A, S]
      rw [Finset.prod_filter]
    rw [hA_ite]
    dsimp [Y]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    have he3 : 3 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp)
    dsimp [fY]
    by_cases hodd : e p % 2 = 1
    · simp only [hodd, ↓reduceIte, ← pow_mul, ← pow_add]
      congr 1
      omega
    · simp only [hodd, ↓reduceIte, one_pow, one_mul, ← pow_mul]
      congr 1
      omega
  refine ⟨A, Y, hApos, hYpos, hAsf, hEq, ?_⟩
  intro q hq
  obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqm : q ∣ m := by
    rw [hEq]
    exact dvd_trans hqDvd ⟨A * Y, by ring⟩
  have hqP : q ∈ P := hqPrime.mem_primeFactors hqm hm.ne'
  have he3 : 3 ≤ e q := (hqPrime.pow_dvd_iff_le_factorization hm.ne').mp (hfull q hqP)
  by_cases hodd : e q % 2 = 1
  · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hodd⟩
    have hqA : q ∣ A := Finset.dvd_prod_of_mem _ hqS
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqA 2) Y
  · have hexp : 2 ≤ (e q - if e q % 2 = 1 then 3 else 0) / 2 := by
      simp only [hodd, ↓reduceIte, Nat.sub_zero]
      omega
    have hq2fY : q ^ 2 ∣ fY q := pow_dvd_pow q hexp
    have hfYY : fY q ∣ Y := Finset.dvd_prod_of_mem _ hqP
    exact dvd_mul_of_dvd_right (dvd_trans hq2fY hfYY) (A ^ 2)

/-- Converse certifying losslessness: every pair of consecutive `3`-full positive integers yields
a witness to `H2`. -/
theorem pell_of_weaker (h : type_of% @Erdos366.erdos_366.variants.weaker) : H2 := by
  obtain ⟨n, hn, hfn, hfn1⟩ := h
  obtain ⟨A, Y, hA, hY, hsfA, hEqA, hf2A⟩ := square_cube_decomp hn hfn
  obtain ⟨B, X, hB, hX, hsfB, hEqB, hf2B⟩ := square_cube_decomp (show 0 < n + 1 by omega) hfn1
  have hAdvd : A ∣ n := by
    rw [hEqA]
    exact ⟨A ^ 2 * Y ^ 2, by ring⟩
  have hBdvd : B ∣ n + 1 := by
    rw [hEqB]
    exact ⟨B ^ 2 * X ^ 2, by ring⟩
  have hcop_n : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop : Nat.Coprime A B :=
    Nat.Coprime.coprime_dvd_left hAdvd (Nat.Coprime.coprime_dvd_right hBdvd hcop_n)
  have hgap : B ^ 3 * X ^ 2 = A ^ 3 * Y ^ 2 + 1 := by omega
  have hab1 : 1 < A * B := by
    have hab0 : 0 < A * B := mul_pos hA hB
    by_contra hle
    have hab_eq : A * B = 1 := by omega
    have hA1 : A = 1 := by nlinarith
    have hB1 : B = 1 := by nlinarith
    rw [hA1, hB1] at hgap
    simp only [one_pow, one_mul] at hgap
    have hYX : Y < X := by nlinarith
    have hYX1 : Y + 1 ≤ X := by omega
    have hsq : (Y + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hYX1 2
    nlinarith
  refine ⟨A, B, X, Y, 2 * A ^ 3 * Y ^ 2 + 1, hA, hB, hX, hY, hsfA, hsfB, hcop, hab1, ?_, rfl,
    hf2A, hf2B⟩
  calc
    (2 * A ^ 3 * Y ^ 2 + 1) ^ 2
        = 4 * (A ^ 3 * Y ^ 2) * (A ^ 3 * Y ^ 2 + 1) + 1 := by ring
    _ = 4 * (A ^ 3 * Y ^ 2) * (B ^ 3 * X ^ 2) + 1 := by rw [← hgap]
    _ = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 := by ring

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366.variants.weaker := by
  rintro hFull3 ⟨A, B, X, Y, W, hA, hB, hX, hY, _, _, _, _, hpell, hW, hf2A, hf2B⟩
  rw [hW] at hpell
  have hpos : 0 < 4 * (A ^ 3 * Y ^ 2) := by positivity
  have hmul : 4 * (A ^ 3 * Y ^ 2) * (A ^ 3 * Y ^ 2 + 1) =
      4 * (A ^ 3 * Y ^ 2) * (B ^ 3 * X ^ 2) := by
    have hlhs : (2 * A ^ 3 * Y ^ 2 + 1) ^ 2 =
        4 * (A ^ 3 * Y ^ 2) * (A ^ 3 * Y ^ 2 + 1) + 1 := by ring
    have hrhs : (A * B) * (2 * A * B * X * Y) ^ 2 =
        4 * (A ^ 3 * Y ^ 2) * (B ^ 3 * X ^ 2) := by ring
    linarith
  have heq : A ^ 3 * Y ^ 2 + 1 = B ^ 3 * X ^ 2 := Nat.eq_of_mul_eq_mul_left hpos hmul
  refine ⟨A ^ 3 * Y ^ 2, by positivity, hFull3 A Y hA hY hf2A, ?_⟩
  rw [heq]
  exact hFull3 B X hB hX hf2B

end OMA.R_Erdos366_erdos_366_variants_weaker_R4
