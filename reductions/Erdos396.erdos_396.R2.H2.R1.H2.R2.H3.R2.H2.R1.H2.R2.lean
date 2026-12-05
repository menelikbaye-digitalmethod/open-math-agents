import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R2 of step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2
-- Credit: @joshuadc11

/-!
# Cube-root-band elimination and dense/sparse split (`R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R2`)

For primes `p ≤ (2 * M * 4 ^ m) ^ (1 / 3)`, failing both base-`p` digit tests (`2 * d1 < p` and
`2 * d2 < p` with `2 * i < p`) forces `2 * n < p ^ 3` and restricts `M * (t + 1)` to `(p + 1) / 2`
residue classes modulo `p ^ 2` on `t ≤ p ^ 3 / (2 * M)`. Summing dyadic prime shells via
Chebyshev's bound yields an unconditional `O((k + 1) * 4 ^ m / m)` bound (`cube_band_bound`).

Splitting at `4 ^ m < Nat.sqrt m * S.card`:
- `H1` (dense): only primes `(2 * M * 4 ^ m) ^ (1 / 3) < p < 2 ^ (m - m / C)` remain, where
  `2 * n < p ^ 3` makes the `n / p / p` disjunct impossible and `p ∣ n - i` reduces to `n % p = i`.
- `H2` (sparse): scales where every smooth+low subset has size at most `4 ^ m / Nat.sqrt m`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R2

open Finset Filter
open scoped Classical

/-- Dense-regime tight-band core: when smooth+low survivors have density above `1 / Nat.sqrt m`,
a `1 / L` fraction passes the single-digit carry test on primes `(2 * M * 4 ^ m) ^ (1 / 3) < p < 2 ^ (m - m / C)`. -/
def H1 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k < B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)
      (∃ A : Finset ℕ, A ⊆ range (4 ^ m) ∧ (∀ t ∈ A, smooth t) ∧ (∀ t ∈ A, low t) ∧
        4 ^ m < Nat.sqrt m * A.card) →
      ∃ J : Finset ℕ, J ⊆ range (4 ^ m) ∧ (∀ t ∈ J, smooth t) ∧ (∀ t ∈ J, low t) ∧
        (∀ t ∈ J, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → 2 * M * 4 ^ m < p ^ 3 → p < 2 ^ (m - m / C) →
            p ^ 2 ≤ n → ∀ i ≤ k, n % p = i → p ≤ 2 * ((n / p) % p)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4 ^ m) → (∀ t ∈ A, smooth t) →
          (∀ t ∈ A, low t) → A.card ≤ L * J.card

/-- Sparse-regime middle-band relative density: scales where every smooth+low set has size at most `4 ^ m / Nat.sqrt m`. -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)
      (∀ A : Finset ℕ, A ⊆ range (4 ^ m) → (∀ t ∈ A, smooth t) →
        (∀ t ∈ A, low t) → Nat.sqrt m * A.card ≤ 4 ^ m) →
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧ (∀ t ∈ I, smooth t) ∧ (∀ t ∈ I, low t) ∧
        (∀ t ∈ I, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) → p ^ 2 ≤ n → n < p ^ 3 →
            ∀ i ≤ k, p ∣ n - i → p ≤ 2 * ((n / p) % p) ∨ p ≤ 2 * (n / p / p)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4 ^ m) → (∀ t ∈ A, smooth t) →
          (∀ t ∈ A, low t) → A.card ≤ L * I.card

section

private theorem dyadic_chebyshev :
    ∃ H : ℕ, ∀ b ≥ H, (b + 1) * (2 ^ (b + 1)).primeCounting ≤ 8 * 2 ^ b := by
  have cheb : ∀ᶠ L : ℕ in atTop,
      (L.primeCounting : ℝ) ≤ (Real.log 4 + 1) * L / Real.log L := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)))] with L h
    simpa using h
  obtain ⟨H, hH⟩ := eventually_atTop.mp cheb
  refine ⟨H, ?_⟩
  intro b hb
  have hbig : H ≤ 2 ^ (b + 1) := by have := Nat.lt_two_pow_self (n := b + 1); omega
  have hbpos : (0 : ℝ) < Real.log ((2 : ℝ) ^ (b + 1)) :=
    Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  have h := hH (2 ^ (b + 1)) hbig
  push_cast at h
  have bound := (le_div_iff₀ hbpos).mp h
  rw [Real.log_pow] at bound
  have hlog : Real.log 4 + 1 ≤ 4 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hlast := mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ 2 ^ (b + 1) by positivity)
  push_cast at bound
  rw [show (2 : ℝ) ^ (b + 1) = 2 ^ b * 2 by ring] at hlast bound
  exact_mod_cast (show ((b : ℝ) + 1) * (Nat.primeCounting (2 ^ (b + 1)) : ℝ) ≤ 8 * (2 : ℝ) ^ b from
    le_of_mul_le_mul_right (a := Real.log 2) (by linarith only [bound, hlast])
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

private theorem cube_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      have h1 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have h2 : 3 * m + 1 ≤ m ^ 2 := by nlinarith
      nlinarith
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 m).symm)

private theorem sum_eight_div_le (N : ℕ) :
    ∑ b ∈ range (N + 1), (8 : ℚ) ^ b / ((b : ℚ) + 1) ≤ 2 * (8 : ℚ) ^ N / ((N : ℚ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    have hpow : (0 : ℚ) ≤ (8 : ℚ) ^ N := by positivity
    have h1 : (2 : ℚ) / (N + 1) ≤ 8 / (N + 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hpow
    have hstep : 2 * (8 : ℚ) ^ N / ((N : ℚ) + 1) + (8 : ℚ) ^ (N + 1) / (((N + 1 : ℕ) : ℚ) + 1) ≤
        2 * (8 : ℚ) ^ (N + 1) / (((N + 1 : ℕ) : ℚ) + 1) := by
      push_cast
      rw [pow_succ]
      have ha : 2 * (8 : ℚ) ^ N / ((N : ℚ) + 1) = (8 : ℚ) ^ N * (2 / ((N : ℚ) + 1)) := by ring
      have hb : (8 : ℚ) ^ N * 8 / ((N : ℚ) + 1 + 1) = (8 : ℚ) ^ N * (8 / ((N : ℚ) + 2)) := by ring
      have hc : 2 * ((8 : ℚ) ^ N * 8) / ((N : ℚ) + 1 + 1) =
          (8 : ℚ) ^ N * (8 / ((N : ℚ) + 2)) + (8 : ℚ) ^ N * (8 / ((N : ℚ) + 2)) := by ring
      linarith
    linarith [ih, hstep]

private theorem sum_four_le (N : ℕ) :
    ∑ b ∈ range (N + 1), (4 : ℚ) ^ b ≤ 2 * (4 : ℚ) ^ N := by
  have h := geom_sum_mul (4 : ℚ) (N + 1)
  have hpow : (0 : ℚ) ≤ (4 : ℚ) ^ N := by positivity
  rw [pow_succ] at h
  norm_num at h
  linarith

private theorem two_n_lt_cube {n p i : ℕ} (hi : 2 * i < p) (hin : i ≤ n)
    (hd : p ∣ n - i)
    (hd1 : 2 * ((n / p) % p) < p) (hd2 : 2 * (n / p / p) < p) :
    2 * n < p ^ 3 := by
  have hi' : i < p := by omega
  have hrem : n % p = i := by
    obtain ⟨c, hc⟩ := hd
    have hne : n = p * c + i := by omega
    rw [hne, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  let d1 := (n / p) % p
  let d2 := n / p / p
  have hdecomp1 : n = i + p * (n / p) := by
    simpa only [hrem] using (Nat.mod_add_div n p).symm
  have hdecomp2 : n / p = d1 + p * d2 := (Nat.mod_add_div (n / p) p).symm
  have hdecomp : n = i + p * d1 + p ^ 2 * d2 := by
    rw [hdecomp1, hdecomp2]; ring
  have h1 : 2 * d1 + 1 ≤ p := by omega
  have h2 : 2 * d2 + 1 ≤ p := by omega
  nlinarith

private theorem single_prime_bad_card {k M p : ℕ} (hp : p.Prime) (hk : 2 * k < p) (hM : k + 1 < M)
    (hcop : p.Coprime M) (T : ℕ) :
    ((range T).filter fun t =>
      p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
      ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
        2 * (((M * (t + 1) - 1) / p) % p) < p ∧
        2 * ((M * (t + 1) - 1) / p / p) < p).card
      ≤ (k + 1) * ((p + 1) / 2) * (p / (2 * M) + 2) := by
  let E := (range T).filter fun t =>
    p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
    ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
      2 * (((M * (t + 1) - 1) / p) % p) < p ∧
      2 * ((M * (t + 1) - 1) / p / p) < p
  let T0 := p ^ 3 / (2 * M) + 1
  let cell (i d1 : ℕ) := (range T0).filter fun t => M * (t + 1) ≡ p * d1 + i + 1 [MOD p ^ 2]
  have hMpos : 0 < M := by omega
  have hppos : 0 < p := hp.pos
  have hp2pos : 0 < p ^ 2 := pow_pos hppos 2
  have hsub : E ⊆ (range (k + 1)).biUnion fun i => (range ((p + 1) / 2)).biUnion (cell i) := by
    intro t ht
    obtain ⟨_, _, _, i, hik, hdvd, hd1, hd2⟩ := mem_filter.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hin : i ≤ M * (t + 1) - 1 := by omega
    have h2n := two_n_lt_cube (by omega) hin hdvd hd1 hd2
    have ht_lt : t < T0 := by
      have h2Mt : (2 * M) * t < p ^ 3 := by
        have h1 : (2 * M) * t + 2 * M = 2 * (M * (t + 1)) := by ring
        have h2 : 2 ≤ 2 * M := by omega
        have h3 : 1 ≤ M * (t + 1) := by omega
        omega
      have ht_le : t ≤ p ^ 3 / (2 * M) := by
        rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2 * M)]
        nlinarith
      omega
    let n := M * (t + 1) - 1
    have hrem : n % p = i := by
      obtain ⟨c, hc⟩ := hdvd
      have hne : n = p * c + i := by omega
      rw [hne, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    let d1 := (n / p) % p
    let d2 := n / p / p
    have hd1_lt : d1 < (p + 1) / 2 := by
      have h1 : 2 * d1 < p := hd1
      omega
    have hdecomp1 : n = i + p * (n / p) := by
      simpa only [hrem] using (Nat.mod_add_div n p).symm
    have hdecomp2 : n / p = d1 + p * d2 := (Nat.mod_add_div (n / p) p).symm
    have hdecomp : M * (t + 1) = (p * d1 + i + 1) + p ^ 2 * d2 := by
      have hn1 : M * (t + 1) = n + 1 := by dsimp [n]; omega
      rw [hn1, hdecomp1, hdecomp2]
      ring
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨d1, mem_range.mpr hd1_lt, ?_⟩⟩
    refine mem_filter.mpr ⟨mem_range.mpr ht_lt, ?_⟩
    rw [hdecomp]
    exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨d2, by omega⟩)
  have hcell (i d1 : ℕ) : (cell i d1).card ≤ p / (2 * M) + 2 := by
    have hcc := OMA.R_Erdos396_erdos_396_R2.congruence_count M T0 (p ^ 2) (p * d1 + i + 1) (hcop.pow_left 2)
    have h2Mpos : 0 < 2 * M := by omega
    have hdiv : p ^ 3 < (p / (2 * M) + 1) * (2 * M) * p ^ 2 := by
      have hlt := Nat.lt_mul_div_succ p h2Mpos
      rw [Nat.mul_comm (2 * M) _] at hlt
      calc p ^ 3 = p * p ^ 2 := by ring
        _ < ((p / (2 * M) + 1) * (2 * M)) * p ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hp2pos
    have hdiv' : p ^ 3 / (2 * M) < (p / (2 * M) + 1) * p ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul h2Mpos]
      calc p ^ 3 < (p / (2 * M) + 1) * (2 * M) * p ^ 2 := hdiv
        _ = (p / (2 * M) + 1) * p ^ 2 * (2 * M) := by ring
    have hT0_mul : T0 ≤ (p / (2 * M) + 1) * p ^ 2 := by dsimp [T0]; omega
    have hT0 : T0 / p ^ 2 ≤ p / (2 * M) + 1 :=
      Nat.div_le_of_le_mul (hT0_mul.trans_eq (Nat.mul_comm _ _))
    exact hcc.trans (by omega)
  calc E.card
      ≤ ((range (k + 1)).biUnion fun i => (range ((p + 1) / 2)).biUnion (cell i)).card := card_le_card hsub
    _ ≤ ∑ i ∈ range (k + 1), ((range ((p + 1) / 2)).biUnion (cell i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (k + 1), (((p + 1) / 2) * (p / (2 * M) + 2)) := by
        refine sum_le_sum fun i _ => ?_
        calc ((range ((p + 1) / 2)).biUnion (cell i)).card
            ≤ ∑ d1 ∈ range ((p + 1) / 2), (cell i d1).card := card_biUnion_le
          _ ≤ ∑ _d1 ∈ range ((p + 1) / 2), (p / (2 * M) + 2) := sum_le_sum fun d1 _ => hcell i d1
          _ = ((p + 1) / 2) * (p / (2 * M) + 2) := by simp
    _ = (k + 1) * ((p + 1) / 2) * (p / (2 * M) + 2) := by
        simp [Nat.mul_assoc]


private theorem cube_band_bound (k B M : ℕ) (hk : 2 * k < B) (hM : k + 1 < M)
    (hMprime : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ H : ℕ, ∀ m ≥ H,
      ((Finset.range (4 ^ m)).filter fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 3 ≤ 2 * M * 4 ^ m ∧
          p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
          ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
            2 * (((M * (t + 1) - 1) / p) % p) < p ∧
            2 * ((M * (t + 1) - 1) / p / p) < p).card
      ≤ 256 * (k + 1) * (4 ^ m / m) := by
  obtain ⟨Hcheb, hcheb⟩ := dyadic_chebyshev
  let C1 := (2 ^ Hcheb) ^ 3
  let C2 := 32 ^ 3 * 4 * M ^ 2
  refine ⟨max 10 (max C1 C2), fun m hm => ?_⟩
  have hm10 : 10 ≤ m := (le_max_left _ _).trans hm
  have hmC1 : C1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmC2 : C2 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hmcube : m ^ 3 ≤ 2 ^ m := cube_le_two_pow hm10
  have hmpos : 0 < m := by omega
  have hMpos : 0 < M := by omega
  let E := (Finset.range (4 ^ m)).filter fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 3 ≤ 2 * M * 4 ^ m ∧
      p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
      ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
        2 * (((M * (t + 1) - 1) / p) % p) < p ∧
        2 * ((M * (t + 1) - 1) / p / p) < p
  let N := Nat.log 2 (2 * M * 4 ^ m) / 3
  let P (b : ℕ) := (Nat.primesLE (2 ^ (b + 1))).filter fun p => B < p ∧ 2 ^ b ≤ p
  let badAt (p : ℕ) := (Finset.range (4 ^ m)).filter fun t =>
    p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
    ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
      2 * (((M * (t + 1) - 1) / p) % p) < p ∧
      2 * ((M * (t + 1) - 1) / p / p) < p
  let Ehi := (Finset.Ico Hcheb (N + 1)).biUnion fun b => (P b).biUnion badAt
  have hcover : E ⊆ Finset.range C1 ∪ Ehi := by
    intro t ht
    obtain ⟨ht4, p, hp, hBp, hp3, hp2n, hnp3, i, hik, hdvd, hd1, hd2⟩ := Finset.mem_filter.mp ht
    by_cases hlt : p < 2 ^ Hcheb
    · apply Finset.mem_union_left
      rw [Finset.mem_range]
      have hMle : 2 * (t + 1) - 1 ≤ M * (t + 1) - 1 := by
        have hM2 : 2 ≤ M := by omega
        have := Nat.mul_le_mul_right (t + 1) hM2
        omega
      have hp3' : p ^ 3 < C1 := by
        dsimp [C1]
        exact Nat.pow_lt_pow_left hlt (by decide)
      omega
    · apply Finset.mem_union_right
      let b := Nat.log 2 p
      have hb_lo : Hcheb ≤ b := Nat.le_log_of_pow_le (by decide) (not_lt.mp hlt)
      have h2b_le : 2 ^ b ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
      have hp_lt : p < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) p
      have h3b_le : 2 ^ (3 * b) ≤ 2 * M * 4 ^ m := by
        calc 2 ^ (3 * b) = (2 ^ b) ^ 3 := by rw [← pow_mul]; congr 1; ring
          _ ≤ p ^ 3 := Nat.pow_le_pow_left h2b_le 3
          _ ≤ 2 * M * 4 ^ m := hp3
      have h3b_log : 3 * b ≤ Nat.log 2 (2 * M * 4 ^ m) :=
        Nat.le_log_of_pow_le (by decide) h3b_le
      have hb_hi : b < N + 1 := by
        dsimp [N]
        omega
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Ico.mpr ⟨hb_lo, hb_hi⟩,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨hp_lt.le, hp⟩, hBp, h2b_le⟩,
          Finset.mem_filter.mpr ⟨ht4, hp2n, hnp3, i, hik, hdvd, hd1, hd2⟩⟩⟩
  have h8N : 8 ^ N ≤ 2 * M * 4 ^ m := by
    calc 8 ^ N = 2 ^ (3 * N) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      _ ≤ 2 ^ Nat.log 2 (2 * M * 4 ^ m) := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
      _ ≤ 2 * M * 4 ^ m := Nat.pow_log_le_self 2 (by positivity)
  have hN_log : 2 * m ≤ 3 * (N + 1) := by
    have hlog_lt : Nat.log 2 (2 * M * 4 ^ m) < 3 * (N + 1) := by dsimp [N]; omega
    have h2m1 : 2 ^ (2 * m + 1) ≤ 2 * M * 4 ^ m := by
      have h4m : 4 ^ m = 2 ^ (2 * m) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [pow_succ', h4m]
      have hMmul : 2 * 2 ^ (2 * m) ≤ 2 * M * 2 ^ (2 * m) :=
        Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * M)
      exact hMmul
    have h2m1_log : 2 * m + 1 ≤ Nat.log 2 (2 * M * 4 ^ m) :=
      Nat.le_log_of_pow_le (by decide) h2m1
    omega
  have hEhi_shell (b : ℕ) (hb : b ∈ Finset.Ico Hcheb (N + 1)) :
      (((P b).biUnion badAt).card : ℚ) ≤
        8 * ((k : ℚ) + 1) / (M : ℚ) * ((8 : ℚ) ^ b / ((b : ℚ) + 1)) +
        16 * ((k : ℚ) + 1) * ((4 : ℚ) ^ b / ((b : ℚ) + 1)) := by
    have hb_ge : Hcheb ≤ b := (Finset.mem_Ico.mp hb).1
    have hprime_cnt : ((P b).card : ℚ) ≤ 8 * (2 : ℚ) ^ b / ((b : ℚ) + 1) := by
      have hsubP : P b ⊆ Nat.primesLE (2 ^ (b + 1)) := Finset.filter_subset _ _
      have hcardP : (P b).card ≤ (2 ^ (b + 1)).primeCounting := by
        simpa [Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card hsubP
      have hch := hcheb b hb_ge
      have hchQ : (((b + 1 : ℕ) : ℚ)) * ((P b).card : ℚ) ≤ 8 * (2 : ℚ) ^ b := by
        exact_mod_cast (Nat.mul_le_mul_left (b + 1) hcardP).trans hch
      have hb1pos : (0 : ℚ) < (b : ℚ) + 1 := by positivity
      rw [le_div_iff₀ hb1pos]
      push_cast at hchQ
      linarith
    have heach (p : ℕ) (hp : p ∈ P b) :
        ((badAt p).card : ℚ) ≤ ((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b) := by
      obtain ⟨hle, hBp, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_le, hp_prime⟩ := Nat.mem_primesLE.mp hle
      have hcop : p.Coprime M :=
        hp_prime.coprime_iff_not_dvd.mpr fun hd => not_lt_of_ge (hMprime p hp_prime hd) hBp
      have hnat := single_prime_bad_card hp_prime (hk.trans hBp) hM hcop (4 ^ m)
      have hdiv1 : (p + 1) / 2 ≤ 2 ^ b := by
        have hp_le' : p + 1 ≤ 2 ^ (b + 1) + 1 := by omega
        rw [pow_succ'] at hp_le'
        omega
      have hdiv2 : p / (2 * M) ≤ 2 ^ b / M := by
        calc p / (2 * M) ≤ 2 ^ (b + 1) / (2 * M) := Nat.div_le_div_right hp_le
          _ = (2 * 2 ^ b) / (2 * M) := by rw [pow_succ']
          _ = 2 ^ b / M := Nat.mul_div_mul_left _ _ (by decide)
      have hnat' : (badAt p).card ≤ (k + 1) * 2 ^ b * (2 ^ b / M + 2) := by
        refine hnat.trans ?_
        have h1 : (p + 1) / 2 * (p / (2 * M) + 2) ≤ 2 ^ b * (2 ^ b / M + 2) :=
          Nat.mul_le_mul hdiv1 (by omega)
        calc (k + 1) * ((p + 1) / 2) * (p / (2 * M) + 2)
            = (k + 1) * ((p + 1) / 2 * (p / (2 * M) + 2)) := by ring
          _ ≤ (k + 1) * (2 ^ b * (2 ^ b / M + 2)) := Nat.mul_le_mul_left _ h1
          _ = (k + 1) * 2 ^ b * (2 ^ b / M + 2) := by ring
      have hdivQ : ((2 ^ b / M : ℕ) : ℚ) ≤ (2 : ℚ) ^ b / (M : ℚ) := by
        rw [le_div_iff₀ (by exact_mod_cast hMpos)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ b) M
      have hQ : ((badAt p).card : ℚ) ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ b * ((2 : ℚ) ^ b / (M : ℚ) + 2) := by
        have hnatQ : ((badAt p).card : ℚ) ≤ (((k + 1) * 2 ^ b * (2 ^ b / M + 2) : ℕ) : ℚ) := by
          exact_mod_cast hnat'
        push_cast at hnatQ
        calc ((badAt p).card : ℚ) ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ b * (((2 ^ b / M : ℕ) : ℚ) + 2) := hnatQ
          _ ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ b * ((2 : ℚ) ^ b / (M : ℚ) + 2) := by gcongr
      calc ((badAt p).card : ℚ)
          ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ b * ((2 : ℚ) ^ b / (M : ℚ) + 2) := hQ
        _ = ((k : ℚ) + 1) * (((2 : ℚ) ^ b * (2 : ℚ) ^ b) / (M : ℚ) + 2 * (2 : ℚ) ^ b) := by ring
        _ = ((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b) := by
            rw [show (2 : ℚ) ^ b * (2 : ℚ) ^ b = (4 : ℚ) ^ b by rw [← mul_pow]; norm_num]
    have hsum : (((P b).biUnion badAt).card : ℚ) ≤
        ((P b).card : ℚ) * (((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b)) := by
      have h1 : (((P b).biUnion badAt).card : ℚ) ≤ ∑ p ∈ P b, ((badAt p).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (((P b).biUnion badAt).card : ℚ)
          ≤ ∑ p ∈ P b, ((badAt p).card : ℚ) := h1
        _ ≤ ∑ _p ∈ P b, ((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b) := Finset.sum_le_sum heach
        _ = ((P b).card : ℚ) * (((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (((P b).biUnion badAt).card : ℚ)
        ≤ ((P b).card : ℚ) * (((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b)) := hsum
      _ ≤ (8 * (2 : ℚ) ^ b / ((b : ℚ) + 1)) * (((k : ℚ) + 1) * ((4 : ℚ) ^ b / (M : ℚ) + 2 * (2 : ℚ) ^ b)) :=
          mul_le_mul_of_nonneg_right hprime_cnt (by positivity)
      _ = 8 * ((k : ℚ) + 1) / (M : ℚ) * (((2 : ℚ) ^ b * (4 : ℚ) ^ b) / ((b : ℚ) + 1)) +
          16 * ((k : ℚ) + 1) * (((2 : ℚ) ^ b * (2 : ℚ) ^ b) / ((b : ℚ) + 1)) := by ring
      _ = 8 * ((k : ℚ) + 1) / (M : ℚ) * ((8 : ℚ) ^ b / ((b : ℚ) + 1)) +
          16 * ((k : ℚ) + 1) * ((4 : ℚ) ^ b / ((b : ℚ) + 1)) := by
          rw [show (2 : ℚ) ^ b * (4 : ℚ) ^ b = (8 : ℚ) ^ b by rw [← mul_pow]; norm_num,
              show (2 : ℚ) ^ b * (2 : ℚ) ^ b = (4 : ℚ) ^ b by rw [← mul_pow]; norm_num]
  have hEhiQ : (Ehi.card : ℚ) ≤ 49 * ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by
    have hbi : (Ehi.card : ℚ) ≤ ∑ b ∈ Finset.Ico Hcheb (N + 1), (((P b).biUnion badAt).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 := Finset.sum_le_sum hEhi_shell
    have hsub_range : Finset.Ico Hcheb (N + 1) ⊆ Finset.range (N + 1) := by
      intro b hb; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2
    have hnonneg1 : ∀ b ∈ Finset.range (N + 1),
        0 ≤ 8 * ((k : ℚ) + 1) / (M : ℚ) * ((8 : ℚ) ^ b / ((b : ℚ) + 1)) +
            16 * ((k : ℚ) + 1) * ((4 : ℚ) ^ b / ((b : ℚ) + 1)) := fun _ _ => by positivity
    have hsum2 := hsum1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun b hb _ => hnonneg1 b hb))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum2
    have hpart1 : 8 * ((k : ℚ) + 1) / (M : ℚ) * (∑ b ∈ Finset.range (N + 1), (8 : ℚ) ^ b / ((b : ℚ) + 1))
        ≤ 48 * ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by
      have hs8 := sum_eight_div_le N
      have h8NQ : (8 : ℚ) ^ N ≤ 2 * (M : ℚ) * (4 : ℚ) ^ m := by exact_mod_cast h8N
      have hN_Q : 2 * (m : ℚ) ≤ 3 * ((N : ℚ) + 1) := by exact_mod_cast hN_log
      have hN1_pos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
      have hm_posQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hmpos
      have hinv : 1 / ((N : ℚ) + 1) ≤ 3 / (2 * (m : ℚ)) := by
        rw [div_le_div_iff₀ hN1_pos (by positivity)]
        linarith
      have h8_div : 2 * (8 : ℚ) ^ N / ((N : ℚ) + 1) ≤ 2 * (2 * (M : ℚ) * (4 : ℚ) ^ m) / ((N : ℚ) + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8NQ (by norm_num)) hN1_pos.le
      calc 8 * ((k : ℚ) + 1) / (M : ℚ) * (∑ b ∈ Finset.range (N + 1), (8 : ℚ) ^ b / ((b : ℚ) + 1))
          ≤ 8 * ((k : ℚ) + 1) / (M : ℚ) * (2 * (8 : ℚ) ^ N / ((N : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left hs8 (by positivity)
        _ ≤ 8 * ((k : ℚ) + 1) / (M : ℚ) * (2 * (2 * (M : ℚ) * (4 : ℚ) ^ m) / ((N : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left h8_div (by positivity)
        _ = 32 * ((k : ℚ) + 1) * (4 : ℚ) ^ m * (1 / ((N : ℚ) + 1)) := by
            have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
            field_simp
            norm_num
        _ ≤ 32 * ((k : ℚ) + 1) * (4 : ℚ) ^ m * (3 / (2 * (m : ℚ))) := by gcongr
        _ = 48 * ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by ring
    have hpart2 : 16 * ((k : ℚ) + 1) * (∑ b ∈ Finset.range (N + 1), (4 : ℚ) ^ b / ((b : ℚ) + 1))
        ≤ ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by
      have hdrop : ∑ b ∈ Finset.range (N + 1), (4 : ℚ) ^ b / ((b : ℚ) + 1)
          ≤ ∑ b ∈ Finset.range (N + 1), (4 : ℚ) ^ b := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℚ) b])
      have hs4 := hdrop.trans (sum_four_le N)
      have h4N_nat : 32 * m * 4 ^ N ≤ 4 ^ m := by
        have hcube_ineq : (32 * m * 4 ^ N) ^ 3 ≤ (4 ^ m) ^ 3 := by
          have h4N3 : (4 ^ N) ^ 3 = (8 ^ N) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul,
              ← pow_mul, ← pow_mul]
            congr 1
            ring
          have h4m3 : (4 ^ m) ^ 3 = 4 ^ m * (4 ^ m) ^ 2 := by ring
          have hC2_4m : C2 * m ^ 3 ≤ 4 ^ m := by
            calc C2 * m ^ 3 ≤ m * 2 ^ m := Nat.mul_le_mul hmC2 hmcube
              _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
              _ = 4 ^ m := by rw [← mul_pow]; norm_num
          calc (32 * m * 4 ^ N) ^ 3
              = 32 ^ 3 * m ^ 3 * (4 ^ N) ^ 3 := by ring
            _ = 32 ^ 3 * m ^ 3 * (8 ^ N) ^ 2 := by rw [h4N3]
            _ ≤ 32 ^ 3 * m ^ 3 * (2 * M * 4 ^ m) ^ 2 := by gcongr
            _ = (C2 * m ^ 3) * (4 ^ m) ^ 2 := by dsimp [C2]; ring
            _ ≤ 4 ^ m * (4 ^ m) ^ 2 := Nat.mul_le_mul_right _ hC2_4m
            _ = (4 ^ m) ^ 3 := h4m3.symm
        exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube_ineq
      have h4NQ : 32 * (4 : ℚ) ^ N ≤ (4 : ℚ) ^ m / (m : ℚ) := by
        rw [le_div_iff₀ (by exact_mod_cast hmpos)]
        have h' : ((32 * m * 4 ^ N : ℕ) : ℚ) ≤ ((4 ^ m : ℕ) : ℚ) := by exact_mod_cast h4N_nat
        push_cast at h'
        linarith
      calc 16 * ((k : ℚ) + 1) * (∑ b ∈ Finset.range (N + 1), (4 : ℚ) ^ b / ((b : ℚ) + 1))
          ≤ 16 * ((k : ℚ) + 1) * (2 * (4 : ℚ) ^ N) := by gcongr
        _ = ((k : ℚ) + 1) * (32 * (4 : ℚ) ^ N) := by ring
        _ ≤ ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by gcongr
    linarith [hbi, hsum2, hpart1, hpart2]
  have hC1_nat : C1 * m ≤ 4 ^ m := by
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hmpos
    have hm_le : m ≤ m ^ 3 := by nlinarith
    calc C1 * m ≤ m * m ^ 3 := Nat.mul_le_mul hmC1 hm_le
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul Nat.lt_two_pow_self.le hmcube
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  have hC1Q : (C1 : ℚ) ≤ ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by
    have h1 : (C1 : ℚ) ≤ (4 : ℚ) ^ m / (m : ℚ) := by
      rw [le_div_iff₀ (by exact_mod_cast hmpos)]
      exact_mod_cast hC1_nat
    have hk1 : (1 : ℚ) ≤ (k : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) k]
    have h4m_nonneg : (0 : ℚ) ≤ (4 : ℚ) ^ m / (m : ℚ) := by positivity
    calc (C1 : ℚ) ≤ 1 * ((4 : ℚ) ^ m / (m : ℚ)) := by linarith
      _ ≤ ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := mul_le_mul_of_nonneg_right hk1 h4m_nonneg
  have hEQ : (E.card : ℚ) ≤ 50 * ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := by
    have hnat : E.card ≤ C1 + Ehi.card := by
      calc E.card ≤ (Finset.range C1 ∪ Ehi).card := Finset.card_le_card hcover
        _ ≤ (Finset.range C1).card + Ehi.card := Finset.card_union_le _ _
        _ = C1 + Ehi.card := by rw [Finset.card_range]
    have hQ : (E.card : ℚ) ≤ (C1 : ℚ) + (Ehi.card : ℚ) := by exact_mod_cast hnat
    linarith [hQ, hC1Q, hEhiQ]
  have hm_4m : m ≤ 4 ^ m := by
    calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have h1_div : 1 ≤ 4 ^ m / m := (Nat.le_div_iff_mul_le hmpos).mpr (by simpa using hm_4m)
  have hdiv_Q : (4 : ℚ) ^ m / (m : ℚ) ≤ 2 * ((4 ^ m / m : ℕ) : ℚ) := by
    have hlt : 4 ^ m < (4 ^ m / m + 1) * m := by
      have := Nat.lt_mul_div_succ (4 ^ m) hmpos
      rw [Nat.mul_comm m _] at this
      exact this
    have hltQ : (4 : ℚ) ^ m < (((4 ^ m / m : ℕ) : ℚ) + 1) * (m : ℚ) := by
      exact_mod_cast hlt
    have h1Q : (1 : ℚ) ≤ ((4 ^ m / m : ℕ) : ℚ) := by exact_mod_cast h1_div
    rw [div_le_iff₀ (by exact_mod_cast hmpos)]
    nlinarith [show (0 : ℚ) ≤ (m : ℚ) by positivity]
  have hfinalQ : (E.card : ℚ) ≤ ((256 * (k + 1) * (4 ^ m / m) : ℕ) : ℚ) := by
    push_cast
    calc (E.card : ℚ) ≤ 50 * ((k : ℚ) + 1) * ((4 : ℚ) ^ m / (m : ℚ)) := hEQ
      _ ≤ 50 * ((k : ℚ) + 1) * (2 * ((4 ^ m / m : ℕ) : ℚ)) := by gcongr
      _ = 100 * ((k : ℚ) + 1) * ((4 ^ m / m : ℕ) : ℚ) := by ring
      _ ≤ 256 * ((k : ℚ) + 1) * ((4 ^ m / m : ℕ) : ℚ) := by gcongr; norm_num
  exact Nat.cast_le.mp hfinalQ

private lemma mod_eq_of_dvd_sub {n p i : ℕ} (hi : i < p) (hin : i ≤ n) (hd : p ∣ n - i) :
    n % p = i := by
  calc
    n % p = (n - i + i) % p := by rw [Nat.sub_add_cancel hin]
    _ = i := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hi]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨L₁, B₁, hL₁, hB₁2k, h1_spec⟩ := h1 k
  obtain ⟨L₂, B₂, hL₂, h2_spec⟩ := h2 k
  refine ⟨max (2 * L₁) L₂, max B₁ B₂, by positivity, ?_⟩
  intro B hB₀ hB hk M hM hMprime C hC
  obtain ⟨H₁, hJ⟩ := h1_spec B (by omega) hB hk M hM hMprime C hC
  obtain ⟨H₂, hS⟩ := h2_spec B (by omega) hB hk M hM hMprime C hC
  obtain ⟨H₃, hcube⟩ := cube_band_bound k B M (by omega) hM hMprime
  refine ⟨max (max H₁ H₂) (max H₃ ((512 * (k + 1) * L₁) ^ 2 + 1)), fun m hm => ?_⟩
  let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
  let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
    p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)
  by_cases rare : ∀ A : Finset ℕ, A ⊆ range (4 ^ m) → (∀ t ∈ A, smooth t) →
      (∀ t ∈ A, low t) → Nat.sqrt m * A.card ≤ 4 ^ m
  · obtain ⟨I, hIrange, hIsmooth, hIlow, hImiddle, hAI⟩ := hS m (by omega) rare
    refine ⟨I, hIrange, hIsmooth, hIlow, hImiddle, fun A hA hAs hAl => ?_⟩
    exact (hAI A hA hAs hAl).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · push Not at rare
    obtain ⟨A₀, hA₀range, hA₀smooth, hA₀low, hdense⟩ := rare
    obtain ⟨J, hJrange, hJsmooth, hJlow, hJtight, hAJ⟩ :=
      hJ m (by omega) ⟨A₀, hA₀range, hA₀smooth, hA₀low, hdense⟩
    let E := J.filter fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 3 ≤ 2 * M * 4 ^ m ∧
        p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
        ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
          2 * (((M * (t + 1) - 1) / p) % p) < p ∧
          2 * ((M * (t + 1) - 1) / p / p) < p
    have hE_sub : E ⊆ (range (4 ^ m)).filter fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 3 ≤ 2 * M * 4 ^ m ∧
          p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
          ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
            2 * (((M * (t + 1) - 1) / p) % p) < p ∧
            2 * ((M * (t + 1) - 1) / p / p) < p := by
      intro t ht
      obtain ⟨htJ, hbad⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hJrange htJ, hbad⟩
    have hE_card : E.card ≤ 256 * (k + 1) * (4 ^ m / m) :=
      (card_le_card hE_sub).trans (hcube m (by omega))
    have hm_pos : 0 < m := by omega
    have hsq_ge : 512 * (k + 1) * L₁ ≤ Nat.sqrt m := by
      apply Nat.le_sqrt.mpr
      have hm_sq : (512 * (k + 1) * L₁) ^ 2 + 1 ≤ m := by omega
      nlinarith only [hm_sq]
    have hsqrt_pos : 0 < Nat.sqrt m := Nat.sqrt_pos.mpr hm_pos
    have hmany : 4 ^ m < Nat.sqrt m * (L₁ * J.card) :=
      hdense.trans_le (Nat.mul_le_mul_left _ (hAJ A₀ hA₀range hA₀smooth hA₀low))
    have hE_half : 2 * E.card < J.card := by
      apply Nat.lt_of_mul_lt_mul_left (a := Nat.sqrt m * L₁)
      have h1 : (Nat.sqrt m * L₁) * (2 * E.card) ≤
          (Nat.sqrt m * L₁) * (512 * (k + 1) * (4 ^ m / m)) := by
        apply Nat.mul_le_mul_left
        calc
          2 * E.card ≤ 2 * (256 * (k + 1) * (4 ^ m / m)) := Nat.mul_le_mul_left 2 hE_card
          _ = 512 * (k + 1) * (4 ^ m / m) := by ring
      have h2 : (Nat.sqrt m * L₁) * (512 * (k + 1) * (4 ^ m / m)) =
          (Nat.sqrt m * (512 * (k + 1) * L₁)) * (4 ^ m / m) := by ring
      have h3 : (Nat.sqrt m * (512 * (k + 1) * L₁)) * (4 ^ m / m) ≤
          (Nat.sqrt m * Nat.sqrt m) * (4 ^ m / m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq_ge)
      have h4 : (Nat.sqrt m * Nat.sqrt m) * (4 ^ m / m) ≤ m * (4 ^ m / m) :=
        Nat.mul_le_mul_right _ (Nat.sqrt_le m)
      have h5 : m * (4 ^ m / m) ≤ 4 ^ m := Nat.mul_div_le _ _
      calc
        (Nat.sqrt m * L₁) * (2 * E.card) ≤ (Nat.sqrt m * L₁) * (512 * (k + 1) * (4 ^ m / m)) := h1
        _ = (Nat.sqrt m * (512 * (k + 1) * L₁)) * (4 ^ m / m) := h2
        _ ≤ (Nat.sqrt m * Nat.sqrt m) * (4 ^ m / m) := h3
        _ ≤ m * (4 ^ m / m) := h4
        _ ≤ 4 ^ m := h5
        _ < Nat.sqrt m * (L₁ * J.card) := hmany
        _ = (Nat.sqrt m * L₁) * J.card := by ring
    let I := J \ E
    have hIJ : I ⊆ J := sdiff_subset
    have hsplit : I.card + E.card = J.card :=
      Finset.card_sdiff_add_card_eq_card (filter_subset _ _)
    have hJ_le : J.card ≤ 2 * I.card := by omega
    refine ⟨I, hIJ.trans hJrange, fun t ht => hJsmooth t (hIJ ht),
      fun t ht => hJlow t (hIJ ht), ?_, ?_⟩
    · intro t ht
      dsimp only
      intro p hp hpB hpCut hp2 hp3 i hi hdvd
      obtain ⟨htJ, htE⟩ := mem_sdiff.mp ht
      by_cases hpCube : p ^ 3 ≤ 2 * M * 4 ^ m
      · by_contra! hfail
        exact htE (mem_filter.mpr ⟨htJ, p, hp, hpB, hpCube, hp2, hp3, i, hi, hdvd, hfail.1, hfail.2⟩)
      · have hgt : 2 * M * 4 ^ m < p ^ 3 := by omega
        have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        have hmod : (M * (t + 1) - 1) % p = i :=
          mod_eq_of_dvd_sub (by omega) (by omega) hdvd
        exact Or.inl (hJtight t htJ p hp hpB hgt hpCut hp2 i hi hmod)
    · intro A hA hAs hAl
      calc
        A.card ≤ L₁ * J.card := hAJ A hA hAs hAl
        _ ≤ L₁ * (2 * I.card) := Nat.mul_le_mul_left _ hJ_le
        _ = (2 * L₁) * I.card := by ring
        _ ≤ max (2 * L₁) L₂ * I.card := Nat.mul_le_mul_right _ (le_max_left _ _)

end

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R2
