import OMAStatements.S_oeis_a003603

-- Problem: A003603: Fractal sequence obtained from Fibonacci numbers (or Wythoff array).
-- Credit: @sobrien032

/-!
# Gómez Calderón's formula for the row of the Wythoff array

The cellwise proof in namespace `A003603` is adapted from Andrew R. Epstein's
*Proof of a conjecture in A003603* and its Apache-2.0 Lean formalization,
written with Claude (Anthropic). Source revision feafd9b033ee5f4391b001d3dfd4d706b6ddf0ba,
`OEISProofs/OEISProofs/Wythoff.lean` in https://github.com/Eppie/oeis-proofs .
The board proof connects Epstein's Fibonacci expression to the recursive
array and proves that every positive integer occupies a unique cell.
-/

/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), directed by the user
-/

namespace A003603

open scoped goldenRatio
open Real
open Nat (fib)

noncomputable section

/-- `⌊i·φ⌋`: the lower Wythoff sequence, OEIS A000201 (as an integer). -/
def wyth (i : ℕ) : ℤ := ⌊(i : ℝ) * φ⌋

/-- The Wythoff array `W(i,j) = F_{j+1}·⌊iφ⌋ + F_j·(i−1)`, rows `i ≥ 1` and
columns `j ≥ 1` (Morrison 1980); OEIS A035513. Every positive integer
appears exactly once, at row `A003603(n)` and column `A035612(n)`. -/
def wythoffArray (i j : ℕ) : ℤ := fib (j + 1) * wyth i + fib j * ((i : ℤ) - 1)

private lemma signed_aux (i k : ℕ) :
    ⌊(wythoffArray i (k + 1) : ℝ) / φ⌋ -
        ⌊(wythoffArray i (k + 1) : ℝ) * (1 / φ + ψ ^ (k + 2))⌋ =
      (-1) ^ (k + 1) * (i : ℤ) := by
  set θ : ℝ := Int.fract ((i : ℝ) * φ) with hθ_def
  set m : ℤ := fib (k + 1) * wyth i + fib k * ((i : ℤ) - 1) with hm_def
  -- basic bounds; only `0 ≤ θ < 1` is needed, not `0 < θ`
  have hθ0 : 0 ≤ θ := by rw [hθ_def]; exact Int.fract_nonneg _
  have hθ1 : θ < 1 := by rw [hθ_def]; exact Int.fract_lt_one _
  have hφθ : 0 < φ - θ := by linarith [one_lt_goldenRatio]
  have hF1 : (1 : ℝ) ≤ (fib (k + 1) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.fib_pos.mpr k.succ_pos)
  have hF2 : (1 : ℝ) ≤ (fib (k + 2) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.fib_pos.mpr (k + 1).succ_pos)
  -- `φ^{j+1} = F_{j+1}φ + F_j` and `ψ^j = F_jψ + F_{j−1}`, index-normalised
  have hφ2 : φ * (fib (k + 2) : ℝ) + (fib (k + 1) : ℝ) = φ ^ (k + 2) :=
    goldenRatio_mul_fib_succ_add_fib (k + 1)
  have hψ1 : ψ * (fib (k + 1) : ℝ) + (fib k : ℝ) = ψ ^ (k + 1) :=
    goldenConj_mul_fib_succ_add_fib k
  -- cast expansions
  have ha : ((wyth i : ℤ) : ℝ) = (i : ℝ) * φ - θ := by
    rw [hθ_def]
    exact (Int.self_sub_fract _).symm
  have hn : (wythoffArray i (k + 1) : ℝ)
      = (fib (k + 2) : ℝ) * ((wyth i : ℤ) : ℝ) + (fib (k + 1) : ℝ) * ((i : ℝ) - 1) := by
    change (((fib (k + 2) : ℤ) * wyth i + (fib (k + 1) : ℤ) * ((i : ℤ) - 1) : ℤ) : ℝ) = _
    push_cast
    ring
  have hm : (m : ℝ)
      = (fib (k + 1) : ℝ) * ((wyth i : ℤ) : ℝ) + (fib k : ℝ) * ((i : ℝ) - 1) := by
    rw [hm_def]
    push_cast
    ring
  -- Step 1 of the writeup: `n + (F_j + F_{j+1}θ) = i·φ^{j+1}` …
  have h1 : (wythoffArray i (k + 1) : ℝ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)
      = (i : ℝ) * φ ^ (k + 2) := by
    rw [hn, ha, ← hφ2]
    ring
  -- … multiplied by `ψ^{j+1}`, via `(φψ)^{j+1} = (−1)^{j+1}`:
  have hpow : φ ^ (k + 2) * ψ ^ (k + 2) = (-1 : ℝ) ^ (k + 2) := by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  have E1 : (wythoffArray i (k + 1) : ℝ) * ψ ^ (k + 2)
      = (-1 : ℝ) ^ (k + 2) * (i : ℝ)
        - ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ) * ψ ^ (k + 2) := by
    linear_combination ψ ^ (k + 2) * h1 + (i : ℝ) * hpow
  -- Step 2: `n = φ·m + (φ−θ)·ψ^j`, hence `n/φ = m − (φ−θ)·ψ^{j+1}`
  have E2 : (wythoffArray i (k + 1) : ℝ) = φ * (m : ℝ) + (φ - θ) * ψ ^ (k + 1) := by
    rw [hn, hm, ← hψ1, ha]
    have hfib : (fib (k + 2) : ℝ) = (fib k : ℝ) + (fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    linear_combination ((i : ℝ) * φ - θ) * hfib
      + (fib (k + 1) : ℝ) * ((i : ℝ) - 1) * goldenRatio_mul_goldenConj
      - (fib (k + 1) : ℝ) * ((i : ℝ) * φ - θ) * goldenRatio_add_goldenConj
  have hx : (wythoffArray i (k + 1) : ℝ) / φ = (m : ℝ) - (φ - θ) * ψ ^ (k + 2) := by
    rw [div_eq_iff goldenRatio_ne_zero]
    linear_combination E2 + (φ - θ) * ψ ^ (k + 1) * goldenRatio_mul_goldenConj
  -- the inner floor argument, combining both identities
  have hval : (wythoffArray i (k + 1) : ℝ) * (1 / φ + ψ ^ (k + 2))
      = (m : ℝ) + (-1 : ℝ) ^ k * (i : ℝ)
        - ((φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)) * ψ ^ (k + 2) := by
    linear_combination hx + E1
  -- Step 3, the key inequality: `(φ−θ) + F_j + F_{j+1}θ ≤ φ^{j+1}`,
  -- with slack `(F_{j+1} − 1)(φ − θ)`
  have hC0 : 0 < (φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ) := by
    have h2 : 0 ≤ (fib (k + 2) : ℝ) * θ := mul_nonneg (by positivity) hθ0
    linarith
  have hCle : (φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ) ≤ φ ^ (k + 2) := by
    have hq : 0 ≤ ((fib (k + 2) : ℝ) - 1) * (φ - θ) := mul_nonneg (by linarith) hφθ.le
    linarith [hφ2]
  have hufl : φ - θ < φ ^ (k + 2) := by
    have hq : 0 ≤ ((fib (k + 2) : ℝ) - 1) * φ := mul_nonneg (by linarith) goldenRatio_pos.le
    linarith [hφ2]
  -- Step 4: evaluate the two floors, by parity of `k` (`j` odd ↔ `k` even)
  rcases Nat.even_or_odd k with hk | hk
  · -- `j = k+1` odd: `ψ^{j+1} > 0`, `⌊n/φ⌋ = m − 1`, inner floor `m + i − 1`
    have hE2' : Even (k + 2) := by
      obtain ⟨t, ht⟩ := hk
      exact ⟨t + 1, by omega⟩
    have hs : 0 < ψ ^ (k + 2) := hE2'.pow_pos goldenConj_ne_zero
    have hP1 : φ ^ (k + 2) * ψ ^ (k + 2) = 1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj]
      exact hE2'.neg_one_pow
    have hu0 : 0 < (φ - θ) * ψ ^ (k + 2) := mul_pos hφθ hs
    have hu1 : (φ - θ) * ψ ^ (k + 2) < 1 := by
      have := mul_lt_mul_of_pos_right hufl hs
      linarith [hP1]
    have hfl1 : ⌊(wythoffArray i (k + 1) : ℝ) / φ⌋ = m - 1 := by
      rw [hx, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hw0 : 0 < ((φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)) * ψ ^ (k + 2) :=
      mul_pos hC0 hs
    have hw1 : ((φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)) * ψ ^ (k + 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hCle hs.le
      linarith [hP1]
    have hfl2 : ⌊(wythoffArray i (k + 1) : ℝ) * (1 / φ + ψ ^ (k + 2))⌋
        = m + (i : ℤ) - 1 := by
      rw [hval, hk.neg_one_pow, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl1, hfl2, hk.add_one.neg_one_pow]
    ring
  · -- `j = k+1` even (so `j ≥ 2`): `ψ^{j+1} < 0`, `⌊n/φ⌋ = m`, inner floor `m − i`
    have hO2 : Odd (k + 2) := by
      obtain ⟨t, ht⟩ := hk
      exact ⟨t + 1, by omega⟩
    have hs : ψ ^ (k + 2) < 0 := hO2.pow_neg goldenConj_neg
    have hP1 : φ ^ (k + 2) * ψ ^ (k + 2) = -1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj]
      exact hO2.neg_one_pow
    -- here the key inequality is strict: `F_{j+1} ≥ 2` since `j ≥ 2`
    have hk1 : 1 ≤ k := by
      obtain ⟨t, ht⟩ := hk
      omega
    have hF2two : (2 : ℝ) ≤ (fib (k + 2) : ℝ) := by
      have h3 : Nat.fib 3 ≤ fib (k + 2) := Nat.fib_mono (by omega)
      have h4 : Nat.fib 3 = 2 := by norm_num
      exact_mod_cast h4 ▸ h3
    have hClt : (φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ) < φ ^ (k + 2) := by
      have hq : 0 < ((fib (k + 2) : ℝ) - 1) * (φ - θ) := mul_pos (by linarith) hφθ
      linarith [hφ2]
    have hu0 : (φ - θ) * ψ ^ (k + 2) < 0 := mul_neg_of_pos_of_neg hφθ hs
    have hu1 : -1 < (φ - θ) * ψ ^ (k + 2) := by
      have := mul_pos (sub_pos.mpr hufl) (neg_pos.mpr hs)
      nlinarith [hP1]
    have hfl1 : ⌊(wythoffArray i (k + 1) : ℝ) / φ⌋ = m := by
      rw [hx, Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    have hw0 : ((φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)) * ψ ^ (k + 2) < 0 :=
      mul_neg_of_pos_of_neg hC0 hs
    have hw1 : -1 < ((φ - θ) + ((fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) * θ)) * ψ ^ (k + 2) := by
      have := mul_pos (sub_pos.mpr hClt) (neg_pos.mpr hs)
      nlinarith [hP1]
    have hfl2 : ⌊(wythoffArray i (k + 1) : ℝ) * (1 / φ + ψ ^ (k + 2))⌋
        = m - (i : ℤ) := by
      rw [hval, hk.neg_one_pow, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl1, hfl2, hk.add_one.neg_one_pow]
    ring

/-- **Gómez Calderón's formula, signed form**: at every cell `(i, j)` of the
Wythoff array (`j ≥ 1`), with `n = W(i,j)`,

  `⌊n/φ⌋ − ⌊n·(1/φ + ψ^(j+1))⌋ = (−1)^j · i`. -/
theorem gomez_calderon_signed (i j : ℕ) (hj : 1 ≤ j) :
    ⌊(wythoffArray i j : ℝ) / φ⌋ - ⌊(wythoffArray i j : ℝ) * (1 / φ + ψ ^ (j + 1))⌋
      = (-1) ^ j * (i : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact signed_aux i k

/-- **Gómez Calderón's conjecture** (OEIS A003603, Oct 27 2023), proved at
every cell of the Wythoff array: for `j ≥ 1` and `n = W(i,j)`,

  `|⌊n/φ⌋ − ⌊n·(1/φ + 1/(−φ)^(j+1))⌋| = i`.

Since every `n ≥ 1` equals `W(r(n), c(n))` for its (unique) Wythoff row and
column indices `r(n) = A003603(n)`, `c(n) = A035612(n)` (Morrison 1980;
Kimberling 1995), specialising `i = r(n)`, `j = c(n)` gives the conjecture
as stated in OEIS. -/
theorem gomez_calderon (i j : ℕ) (hj : 1 ≤ j) :
    (⌊(wythoffArray i j : ℝ) / φ⌋
        - ⌊(wythoffArray i j : ℝ) * (1 / φ + 1 / (-φ) ^ (j + 1))⌋).natAbs = i := by
  have hpsi : (1 : ℝ) / (-φ) ^ (j + 1) = ψ ^ (j + 1) := by
    rw [one_div, ← inv_pow, inv_neg, inv_goldenRatio, neg_neg]
  rw [hpsi, gomez_calderon_signed i j hj]
  simp [Int.natAbs_mul, Int.natAbs_pow]

end

end A003603

namespace A003603Cover

noncomputable def A (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.goldenRatio⌋₊
noncomputable def B (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊

end A003603Cover

namespace A003603Cover

open Real

theorem B_eq (n : ℕ) : B n = A n + n := by
  unfold B A
  rw [goldenRatio_sq, mul_add, mul_one,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le)]

private theorem remainder_bounds (n : ℕ) (hn : 0 < n) :
    0 < (n : ℝ) * goldenRatio - A n ∧ (n : ℝ) * goldenRatio - A n < 1 := by
  have hle : (A n : ℝ) ≤ (n : ℝ) * goldenRatio :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le)
  have hne := (goldenRatio_irrational.natCast_mul hn.ne').ne_nat (A n)
  have hlt : (n : ℝ) * goldenRatio < A n + 1 := Nat.lt_floor_add_one _
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hle hne.symm), by linarith⟩

private theorem small_product {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    0 < x*y ∧ x*y < 1 := by
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  calc x*y < x*1 := mul_lt_mul_of_pos_left hy.2 hx.1
       _ < 1 := by simpa using hx.2

theorem AA (n : ℕ) (hn : 0 < n) : A (A n) + 1 = A n + n := by
  let t := (n : ℝ) * goldenRatio - A n
  have ht : 0 < t ∧ t < 1 := remainder_bounds n hn
  have hp : 0 < t*(goldenRatio-1) ∧ t*(goldenRatio-1) < 1 :=
    small_product ht ⟨by linarith [one_lt_goldenRatio], by linarith [goldenRatio_lt_two]⟩
  have he : (A n : ℝ)*goldenRatio = A n + (n : ℝ) - t*(goldenRatio-1) := by
    dsimp only [t]
    linear_combination (n : ℝ) * goldenRatio_sq
  have hf : A (A n) = A n + n - 1 := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).2
    rw [Nat.cast_sub (by omega : 1 ≤ A n+n), Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [he, hp.1, hp.2]
  omega

theorem AB (n : ℕ) (hn : 0 < n) : A (B n) = A n + B n := by
  let t := (n : ℝ) * goldenRatio - A n
  have ht : 0 < t ∧ t < 1 := remainder_bounds n hn
  have hp : 0 < t*(2-goldenRatio) ∧ t*(2-goldenRatio) < 1 :=
    small_product ht ⟨by linarith [goldenRatio_lt_two], by linarith [one_lt_goldenRatio]⟩
  have he : ((A n : ℝ) + n)*goldenRatio = A n + ((A n : ℝ) + n) + t*(2-goldenRatio) := by
    dsimp only [t]
    linear_combination (n : ℝ) * goldenRatio_sq
  rw [B_eq]
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).2
  push_cast
  constructor <;> linarith only [he, hp.1, hp.2]

end A003603Cover

namespace A003603Cover

open OMA.S_oeis_a003603 Real
open scoped goldenRatio symmDiff

private theorem beatty_as_naturals (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ((n : ℤ) ∈ {beattySeq x k | k > 0}) ↔
    ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * x⌋₊ = n := by
  constructor
  · rintro ⟨k, hk, he⟩
    lift k to ℕ using hk.le with k
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    have hfloor : (⌊(k : ℝ) * x⌋₊ : ℤ) = n := by
      rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hx)]
      simpa [beattySeq] using he
    exact_mod_cast hfloor
  · rintro ⟨k, hk, he⟩
    refine ⟨(k : ℤ), by exact_mod_cast hk, ?_⟩
    simpa [beattySeq, ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) hx)]
      using (show (⌊(k : ℝ) * x⌋₊ : ℤ) = n by exact_mod_cast he)

theorem partition (n : ℕ) (hn : 0 < n) :
    ((∃ k : ℕ, 0 < k ∧ A k = n) ∧ ¬ ∃ k : ℕ, 0 < k ∧ B k = n) ∨
    ((∃ k : ℕ, 0 < k ∧ B k = n) ∧ ¬ ∃ k : ℕ, 0 < k ∧ A k = n) := by
  have hc : Real.HolderConjugate φ (φ ^ 2) := by
    refine Real.holderConjugate_iff.mpr ⟨one_lt_goldenRatio, ?_⟩
    rw [← inv_pow, inv_goldenRatio]
    nlinarith [goldenConj_sq]
  have h : (n : ℤ) ∈ {beattySeq φ k | k > 0} ∆ {beattySeq (φ^2) k | k > 0} := by
    rw [Irrational.beattySeq_symmDiff_beattySeq_pos hc goldenRatio_irrational]
    change (0 : ℤ) < n
    exact_mod_cast hn
  simpa only [Set.mem_symmDiff, beatty_as_naturals φ goldenRatio_pos.le,
      beatty_as_naturals (φ^2) (sq_nonneg _), A, B] using h

private theorem strict_floor_seq (x : ℝ) (hx : 1 ≤ x) :
    StrictMono (fun n : ℕ => ⌊(n : ℝ) * x⌋₊) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply Nat.le_floor
  have hn := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ x))
  push_cast
  linarith

private theorem A_strict : StrictMono A := strict_floor_seq φ one_lt_goldenRatio.le

private theorem B_strict : StrictMono B :=
  strict_floor_seq (φ^2) (by linarith [goldenRatio_sq, goldenRatio_pos])

private theorem A_one : A 1 = 1 := by
  simp only [A, Nat.cast_one, one_mul]
  apply (Nat.floor_eq_iff goldenRatio_pos.le).mpr
  exact ⟨by simpa using one_lt_goldenRatio.le, by norm_num; exact goldenRatio_lt_two⟩

private theorem lt_A {k : ℕ} (hk : 2 ≤ k) : k < A k := by
  apply Nat.le_floor
  have hφ : (3 : ℝ) < 2 * φ := by
    have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    change 3 < 2 * ((1 + Real.sqrt 5) / 2)
    linarith
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hh := mul_nonneg (sub_nonneg.mpr hkr) (sub_nonneg.mpr one_lt_goldenRatio.le)
  push_cast
  nlinarith

private theorem A_ne_B {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : A u ≠ B v := by
  intro he
  have hz : A 0 = 0 := by simp [A]
  have hp : 0 < A u := by simpa only [hz] using A_strict hu
  rcases partition (A u) hp with h | h
  · exact h.2 ⟨v, hv, he.symm⟩
  · exact h.2 ⟨u, hu, rfl⟩

/-- Shift values by one and number the columns from zero. -/
private noncomputable def cell (r j : ℕ) : ℕ := W r (j + 1) + 1

private theorem cell_pos (r j : ℕ) : 0 < cell r j := Nat.succ_pos _

private theorem dynamics
    (bEq : ∀ n, B n = A n + n)
    (aa : ∀ n, 0 < n → A (A n) + 1 = A n + n)
    (ab : ∀ n, 0 < n → A (B n) = A n + B n) :
    (∀ r, 0 < r → cell r 0 = B r) ∧
    (∀ r, 0 < r → ∀ j, cell r (j + 1) = A (cell r j)) := by
  have h0 (r : ℕ) (hr : 0 < r) : cell r 0 = B r := by
    change A (A r) + 1 = B r
    rw [bEq]
    exact aa r hr
  refine ⟨h0, ?_⟩
  intro r hr j
  induction j with
  | zero =>
    rw [h0 r hr]
    change B (A r) + 1 = A (B r)
    rw [bEq (A r), ab r hr, bEq r]
    have := aa r hr
    omega
  | succ j ih =>
    have hrec : cell r (j + 2) + 1 = cell r (j + 1) + cell r j := by
      change W r (j + 3) + 1 + 1 = (W r (j + 2) + 1) + (W r (j + 1) + 1)
      rw [W]
      omega
    have hh := aa (cell r j) (cell_pos r j)
    rw [← ih] at hh
    exact Nat.add_right_cancel (hrec.trans hh.symm)

private theorem exists_cell
    (seed : ∀ r, 0 < r → cell r 0 = B r)
    (next : ∀ r, 0 < r → ∀ j, cell r (j + 1) = A (cell r j))
    (m : ℕ) (hm : 2 ≤ m) : ∃ r j, 0 < r ∧ cell r j = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases partition m (by omega) with ⟨⟨k,hk,hA⟩,_⟩ | ⟨⟨r,hr,hB⟩,_⟩
    · have hk2 : 2 ≤ k := by
        by_contra! hh
        have e : k = 1 := by omega
        rw [e, A_one] at hA
        omega
      obtain ⟨r,j,hr,h⟩ := ih k (hA ▸ lt_A hk2) hk2
      exact ⟨r,j+1,hr,by rw [next r hr j,h,hA]⟩
    · exact ⟨r,0,hr,(seed r hr).trans hB⟩

private theorem unique_cell
    (seed : ∀ r, 0 < r → cell r 0 = B r)
    (next : ∀ r, 0 < r → ∀ j, cell r (j + 1) = A (cell r j))
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (j k : ℕ) (h : cell r j = cell s k) :
    r = s ∧ j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [seed r hr,seed s hs] at h
      exact ⟨B_strict.injective h,rfl⟩
    | succ k =>
      rw [seed r hr,next s hs k] at h
      exact (A_ne_B (cell_pos s k) hr h.symm).elim
  | succ j ih =>
    cases k with
    | zero =>
      rw [next r hr j,seed s hs] at h
      exact (A_ne_B (cell_pos r j) hs h).elim
    | succ k =>
      rw [next r hr j,next s hs k] at h
      obtain ⟨a,b⟩ := ih k (A_strict.injective h)
      exact ⟨a,congrArg Nat.succ b⟩

private theorem indices_of_dynamics
    (seed : ∀ r, 0 < r → cell r 0 = B r)
    (next : ∀ r, 0 < r → ∀ j, cell r (j + 1) = A (cell r j))
    (n : ℕ) (hn : 1 ≤ n) : 1 ≤ row n ∧ 1 ≤ col n ∧ W (row n) (col n) = n := by
  obtain ⟨r,j,hr,e⟩ := exists_cell seed next (n+1) (by omega)
  have hw : W r (j+1) = n := Nat.add_right_cancel e
  have hu {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (h : W u v = n) : u = r ∧ v = j+1 := by
    obtain ⟨k,rfl⟩ : ∃ k, v = k+1 := ⟨v-1,by omega⟩
    obtain ⟨p,q⟩ := unique_cell seed next hu hr k j (by simp [cell,h,hw])
    exact ⟨p,congrArg Nat.succ q⟩
  have hrs : {u : ℕ | 1 ≤ u ∧ ∃ v, 1 ≤ v ∧ W u v = n} = {r} := by
    ext u
    constructor
    · rintro ⟨hu',v,hv,h⟩
      exact (hu hu' hv h).1
    · rintro (rfl : u = r)
      exact ⟨hr,j+1,by omega,hw⟩
  have hcs : {v : ℕ | 1 ≤ v ∧ ∃ u, 1 ≤ u ∧ W u v = n} = {j+1} := by
    ext v
    constructor
    · rintro ⟨hv,u,hu',h⟩
      exact (hu hu' hv h).2
    · rintro (rfl : v = j+1)
      exact ⟨by omega,r,hr,hw⟩
  have hrow : row n = r := by rw [row,hrs,csInf_singleton]
  have hcol : col n = j+1 := by rw [col,hcs,csInf_singleton]
  rw [hrow,hcol]
  exact ⟨hr,by omega,hw⟩

theorem location (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ row n ∧ 1 ≤ col n ∧ W (row n) (col n) = n := by
  obtain ⟨seed, next⟩ := dynamics B_eq AA AB
  exact indices_of_dynamics seed next n hn

end A003603Cover

namespace A003603Cover

open OMA.S_oeis_a003603 A003603

private theorem cast_A (r : ℕ) : (A r : ℤ) = wyth r := by
  unfold A wyth
  exact Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)

private theorem cell_add (r j : ℕ) :
    wythoffArray r (j+3) = wythoffArray r (j+2) + wythoffArray r (j+1) := by
  have h₁ : Nat.fib ((j+3)+1) = Nat.fib ((j+1)+1) + Nat.fib ((j+2)+1) :=
    Nat.fib_add_two
  have h₂ : Nat.fib (j+3) = Nat.fib (j+1) + Nat.fib (j+2) := Nat.fib_add_two
  unfold wythoffArray
  rw [h₁, h₂]
  push_cast
  ring

/-- The board's recursive array agrees with the Fibonacci expression at every positive cell. -/
theorem board_cell
    (hAA : ∀ r, 0 < r → A (A r) + 1 = A r + r)
    (hB : ∀ r, B r = A r + r) (r : ℕ) (hr : 0 < r) :
    ∀ j : ℕ, (W r (j+1) : ℤ) = wythoffArray r (j+1)
  | 0 => by
    have h : (A (A r) : ℤ) + 1 = (A r : ℤ) + r := by exact_mod_cast hAA r hr
    change (A (A r) : ℤ) = wythoffArray r 1
    norm_num [wythoffArray, ← cast_A]
    linarith
  | 1 => by
    have h : (A (A r) : ℤ) + 1 = (A r : ℤ) + r := by exact_mod_cast hAA r hr
    change (B (A r) : ℤ) = wythoffArray r 2
    rw [hB, Nat.cast_add]
    norm_num [wythoffArray, ← cast_A]
    linarith
  | j+2 => by
    change ((W r (j+2) + W r (j+1) : ℕ) : ℤ) = wythoffArray r (j+3)
    rw [Nat.cast_add, board_cell hAA hB r hr (j+1), board_cell hAA hB r hr j, cell_add]

theorem row_formula
    (hAA : ∀ r, 0 < r → A (A r) + 1 = A r + r)
    (hB : ∀ r, B r = A r + r)
    (hl : ∀ n, 1 ≤ n → 1 ≤ row n ∧ 1 ≤ col n ∧ W (row n) (col n) = n) :
    type_of% @OMA.S_oeis_a003603.main := by
  intro n hn
  obtain ⟨hr, hc, hW⟩ := hl n hn
  have he : wythoffArray (row n) (col n) = (n : ℤ) := by
    obtain ⟨j, hj⟩ : ∃ j, col n = j+1 := ⟨col n - 1, by omega⟩
    calc
      wythoffArray (row n) (col n) = (W (row n) (col n) : ℤ) := by
        rw [hj]
        exact (board_cell hAA hB _ hr j).symm
      _ = n := by rw [hW]
  have hg := gomez_calderon (row n) (col n) hc
  rw [he, Int.cast_natCast] at hg
  simpa only [Int.natCast_natAbs] using (congrArg (fun k : ℕ => (k : ℤ)) hg).symm

end A003603Cover

open A003603Cover in
theorem OMA.solution : type_of% @OMA.S_oeis_a003603.main :=
  row_formula AA B_eq location

/-
The following license accompanies the adapted cellwise proof above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
