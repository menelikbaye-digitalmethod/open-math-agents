import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R1.H1.R1.H2
-- Credit: @Lexovian

/-!
# Legendre–Oppermann barrier splitting and exact `Chebyshev.psi` equivalence on `(0, 1/2]`

The target step `OMA.R_Erdos30_erdos_30_R1_H1_R1.H2` asks that for every `0 < ε ≤ 1/2`, eventually
`0 < ∑ k ∈ Finset.Icc (Nat.ceil (n - n^ε)) n, Λ k`.

Inside this reduction we prove unconditionally:
1. **Exact prime-power characterization of von Mangoldt interval positivity**
   (`sum_vonMangoldt_pos_iff_exists_primePow`): for every `[a, b]`,
   `0 < ∑ k ∈ Finset.Icc a b, Λ k ↔ ∃ q ∈ Finset.Icc a b, IsPrimePow q`.
2. **Rounding-free ceiling bridge** (`sum_pos_of_real_primePow_witness`): any prime power `q`
   satisfying the real inequality `n - n^ε ≤ q ≤ n` automatically lies in
   `Finset.Icc (Nat.ceil (n - n^ε)) n` and forces strict positivity of the von Mangoldt sum.
3. **Continuous `Chebyshev.psi` witness extraction** (`exists_primePow_of_psi_lt`): strict growth
   `Chebyshev.psi (n - n^ε) < Chebyshev.psi n` directly produces a prime power `q ∈ [n - n^ε, n]`
   without ceiling artifacts.
4. **Square-root exponent bridge at `ε = 1/2`**: via `Real.sqrt_eq_rpow`, any prime in
   `[n - √n, n]` resolves the endpoint `ε = 1/2`.

This splits `OMA.R_Erdos30_erdos_30_R1_H1_R1.H2` cleanly at the classical Legendre–Oppermann
barrier `ε = 1/2`:
- `H1`: Legendre–Oppermann short-interval prime existence in `[n - √n, n]`.
- `H2`: Strictly sub-Legendre (`0 < ε < 1/2`) continuous `Chebyshev.psi` strict growth.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

open Filter

/-- Legendre–Oppermann short-interval prime existence at the square-root barrier `[n - √n, n]`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) ≤ (p : ℝ) ∧ p ≤ n

/-- Strictly sub-Legendre (`0 < ε < 1/2`) continuous `Chebyshev.psi` strict growth. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

section Proof

private lemma vonMangoldt_pos_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    (0 : ℝ) < ArithmeticFunction.vonMangoldt q := by
  have hnn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt q :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hne : ArithmeticFunction.vonMangoldt q ≠ 0 :=
    fun h0 => ArithmeticFunction.vonMangoldt_eq_zero_iff.mp h0 hq
  exact lt_of_le_of_ne hnn hne.symm

private lemma sum_vonMangoldt_pos_iff_exists_primePow {a b : ℕ} :
    (0 : ℝ) < ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k ↔
      ∃ q ∈ Finset.Icc a b, IsPrimePow q := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k = 0 :=
      Finset.sum_eq_zero fun k hk =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hnone k hk)
    linarith
  · rintro ⟨q, hq_mem, hq_pp⟩
    have hle : ArithmeticFunction.vonMangoldt q ≤
        ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k :=
      Finset.single_le_sum (f := fun k : ℕ => ArithmeticFunction.vonMangoldt k)
        (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) hq_mem
    exact lt_of_lt_of_le (vonMangoldt_pos_of_isPrimePow hq_pp) hle

private lemma sum_pos_of_real_primePow_witness {n q : ℕ} {ε : ℝ}
    (hq_pp : IsPrimePow q) (hlo : (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ)) (hhi : q ≤ n) :
    (0 : ℝ) < ∑ k ∈ Finset.Icc (Nat.ceil ((n : ℝ) - (n : ℝ) ^ ε)) n,
      ArithmeticFunction.vonMangoldt k :=
  sum_vonMangoldt_pos_iff_exists_primePow.mpr
    ⟨q, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, hhi⟩, hq_pp⟩

private lemma exists_primePow_of_psi_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.psi y < Chebyshev.psi (n : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ (q : ℝ) ∧ q ≤ n := by
  by_contra hnone
  push Not at hnone
  have hle : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    calc
      ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Ioc 0 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
            have hkpp : ¬ IsPrimePow k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
      _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Ioc]
            have hky : (k : ℝ) < y :=
              lt_of_not_ge fun hge => not_le_of_gt (hnone k hk.2 hge) hk.1.2
            exact ⟨hk.1.1, (Nat.le_floor_iff hy).mpr hky.le⟩
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1.H2 := by
  intro h1 h2 ε hε_pos hε_le
  rcases lt_or_eq_of_le hε_le with hε_lt | rfl
  · filter_upwards [h2 ε hε_pos hε_lt, eventually_ge_atTop 1] with n hpsi hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow_le : (n : ℝ) ^ ε ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : ε ≤ 1)).trans_eq
        (Real.rpow_one (n : ℝ))
    obtain ⟨q, hq_pp, hlo, hhi⟩ := exists_primePow_of_psi_lt (by linarith) hpsi
    exact sum_pos_of_real_primePow_witness hq_pp hlo hhi
  · filter_upwards [h1] with n ⟨p, hp, hlo, hhi⟩
    have hlo' : (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) := by
      rwa [Real.sqrt_eq_rpow (n : ℝ)] at hlo
    exact sum_pos_of_real_primePow_witness hp.isPrimePow hlo' hhi

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1
