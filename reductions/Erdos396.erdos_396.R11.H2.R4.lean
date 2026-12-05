import OMAReductions.R_Erdos396_erdos_396_R11
import Mathlib.Tactic

-- Reduction Erdos396.erdos_396.R11.H2.R4 of step Erdos396.erdos_396.R11.H2
-- Credit: @JustinFleenor

/-!
# Factorial-Power Progression Sieve, `(k + 1, B]` Prime Elimination, and Unified Single Odd-Scale Reduction

Reduces `OMA.R_Erdos396_erdos_396_R11.H2` onto the factorial-power progression
`n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` (`3 ≤ B`, `k + 1 ≤ B`), completely orthogonal to Kummer
digit-sum, consecutive central-binomial divisor, and deflated cofactor-length reductions:

Unconditionally proved below:
1. `prog_gt_and_dvd`: for every `3 ≤ B` and `k + 1 ≤ B`, every `n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1`
   automatically satisfies `k + 1 < n` and `((k + 1)!) ^ ((k + 1) ^ 2) ∣ n + 1`.
2. `not_dvd_shift_of_le_B`: every prime `k + 1 < p ≤ B` divides `n + 1` and therefore cannot divide
   any shifted factor `n - i` (`i ≤ k`), eliminating the entire prime range `(k + 1, B]` outright.
3. `val_le_one_of_not_sq_dvd`: once `t` avoids prime squares `p ^ 2 ∣ n - i` (`p > B`), every factor
   `n - i` has `(n - i).factorization p ≤ 1`.
4. `single_odd_scale_unifies`: a single witness `1 ≤ j` with `p ^ j ≤ 2 * n` and `Odd ((2 * n) / p ^ j)`
   simultaneously yields `1 ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter ...).card` for `p ≤ √(2n)` and
   forces `j = 1` (hence `Odd ((2 * n) / p)`) for `√(2n) < p`.

This splits `R11.H2` into:
- `H1`: pigeonhole square-sieve bound `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` over `t < T` for
  prime squares `p ^ 2 ∣ M * (t + 1) - 1 - i` with `p > B`.
- `H2`: existence of `3 ≤ B` (`k + 1 ≤ B`), `T`, and a positive-excess endpoint set `G ⊆ range T`
  on `n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` where every prime `p > B` dividing `n - i` (`i ≤ k`)
  admits a single odd-quotient scale `1 ≤ j` with `p ^ j ≤ 2 * n`.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R4

open Finset

/-- Pigeonhole square-sieve bound over progression endpoints `t < T`. -/
def H1 : Prop :=
  ∀ k B M T : ℕ, k + 1 ≤ B → k + 1 < M →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Positive-excess endpoint set `G ⊆ range T` on `n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` providing
a single odd-quotient scale `1 ≤ j` (`p ^ j ≤ 2 * n`) for every prime `p > B` dividing `n - i`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 3 ≤ B ∧ k + 1 ≤ B ∧
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ Odd ((2 * n) / p ^ j)

/-- Every progression member `n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` with `3 ≤ B` and `k + 1 ≤ B`
satisfies `k + 1 < M`, `k + 1 < n`, and `((k + 1)!) ^ ((k + 1) ^ 2) ∣ n + 1`. -/
theorem prog_gt_and_dvd {k B : ℕ} (hB3 : 3 ≤ B) (hkB : k + 1 ≤ B) (t : ℕ) :
    let M := B.factorial ^ ((k + 1) ^ 2)
    let n := M * (t + 1) - 1
    k + 1 < M ∧ k + 1 < n ∧ ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 := by
  intro M n
  have hfac6 : 6 ≤ B.factorial :=
    calc 6 = (3 : ℕ).factorial := by decide
      _ ≤ B.factorial := Nat.factorial_le hB3
  have hk2_lt_M : k + 2 < M := by
    rcases k with _ | k
    · dsimp only [M]
      norm_num
      omega
    · have hexp : k + 1 + 2 ≤ (k + 1 + 1) ^ 2 := by nlinarith
      calc
        k + 1 + 2 < 2 ^ (k + 1 + 2) := Nat.lt_two_pow_self
        _ ≤ 2 ^ ((k + 1 + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ B.factorial ^ ((k + 1 + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hn_succ : n + 1 = M * (t + 1) := by
    dsimp only [n]
    omega
  refine ⟨by omega, by dsimp only [n]; omega, ?_⟩
  rw [hn_succ]
  have hfac_dvd : (k + 1).factorial ∣ B.factorial := Nat.factorial_dvd_factorial hkB
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hfac_dvd _) (t + 1)

/-- No prime `k + 1 < p ≤ B` can divide any shifted factor `n - i` (`i ≤ k`) along the progression
`n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1`. -/
theorem not_dvd_shift_of_le_B {k B t p i : ℕ} (hB3 : 3 ≤ B) (hkB : k + 1 ≤ B)
    (hp : p.Prime) (hkp : k + 1 < p) (hpB : p ≤ B) (hik : i ≤ k) :
    ¬ p ∣ (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1) - i := by
  intro hdvd
  obtain ⟨_, hkn, _⟩ := prog_gt_and_dvd hB3 hkB t
  set M := B.factorial ^ ((k + 1) ^ 2)
  set n := M * (t + 1) - 1
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hp_fac : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hpB
  have hp_M : p ∣ M := dvd_trans hp_fac (dvd_pow_self _ (by positivity))
  have hp_succ : p ∣ n + 1 := by
    have hn1 : n + 1 = M * (t + 1) := by dsimp only [n]; omega
    rw [hn1]
    exact Dvd.dvd.mul_right hp_M (t + 1)
  have hdiff_eq : (n + 1) - (n - i) = i + 1 := by omega
  have hp_i1 : p ∣ i + 1 := hdiff_eq ▸ Nat.dvd_sub hp_succ hdvd
  have hle : p ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hp_i1
  omega

/-- Squarefreeness at `p` bounds `(n - i).factorization p` by `1`. -/
theorem val_le_one_of_not_sq_dvd {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hnsq : ¬ p ^ 2 ∣ m) :
    m.factorization p ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ m.factorization p := by omega
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr hge2)

/-- Unified single odd-scale consequence: if `1 ≤ j`, `p ^ j ≤ 2 * n`, and `Odd ((2 * n) / p ^ j)`,
then `1 ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter ...).card`, and if `Nat.sqrt (2 * n) < p` then
`Odd ((2 * n) / p)`. -/
theorem single_odd_scale_unifies {n p j : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hj1 : 1 ≤ j) (hpj : p ^ j ≤ 2 * n) (hodd : Odd ((2 * n) / p ^ j)) :
    1 ≤ ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun r => Odd ((2 * n) / p ^ r))).card ∧
    (Nat.sqrt (2 * n) < p → Odd ((2 * n) / p)) := by
  have hj_le_log : j ≤ Nat.log p (2 * n) :=
    (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpj
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun r => Odd ((2 * n) / p ^ r)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, hodd⟩
  refine ⟨Finset.card_pos.mpr ⟨j, hmem⟩, fun hbig => ?_⟩
  have hj_lt2 : j < 2 := by
    by_contra hge2
    have hp2_le : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    have h2n_lt : 2 * n < p * p :=
      (Nat.lt_succ_sqrt (2 * n)).trans_le (Nat.mul_le_mul hbig hbig)
    rw [sq] at hp2_le
    omega
  have hj_eq1 : j = 1 := by omega
  subst hj_eq1
  simpa only [pow_one] using hodd

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB3, hkB, T, G, hGT, hsize, hgood⟩ := h2 k
  set M := B.factorial ^ ((k + 1) ^ 2)
  obtain ⟨hM_gt, _, _⟩ := prog_gt_and_dvd hB3 hkB 0
  obtain ⟨bad, hbad_card, hbad⟩ := h1 k B M T hkB hM_gt
  have hnot_sub : ¬ G ⊆ bad := fun hsub =>
    (hbad_card.trans_lt hsize).not_ge (Finset.card_le_card hsub)
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨_, hkn, hdvd_succ⟩ := prog_gt_and_dvd hB3 hkB t
  set n := M * (t + 1) - 1
  refine ⟨n, hkn, hdvd_succ, ?_, ?_⟩
  · intro p hp hkp _ i hik hpni
    by_cases hpB : p ≤ B
    · exact (not_dvd_shift_of_le_B hB3 hkB hp hkp hpB hik hpni).elim
    · have hp_gt_B : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := fun hsq =>
        ht_not_bad (hbad t (Finset.mem_range.mp (hGT htG)) i hik p hp hp_gt_B hsq)
      have hval1 : (n - i).factorization p ≤ 1 :=
        val_le_one_of_not_sq_dvd hp (by omega) hnsq
      obtain ⟨j, hj1, hpj, hodd⟩ := hgood t htG p hp hp_gt_B i hik hpni
      have hcard1 := (single_odd_scale_unifies hp (by omega) hj1 hpj hodd).1
      exact hval1.trans hcard1
  · intro p hp hkp hbig i hik hpni
    by_cases hpB : p ≤ B
    · exact (not_dvd_shift_of_le_B hB3 hkB hp hkp hpB hik hpni).elim
    · have hp_gt_B : B < p := by omega
      obtain ⟨j, hj1, hpj, hodd⟩ := hgood t htG p hp hp_gt_B i hik hpni
      exact (single_odd_scale_unifies hp (by omega) hj1 hpj hodd).2 hbig

end OMA.R_Erdos396_erdos_396_R11_H2_R4
