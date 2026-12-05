import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2
import Mathlib

/-!
# Dilation rigidity: quasi-progressions of diameter log N suffice

A `k`-term quasi-progression of diameter `w` is a sequence `x 0 < x 1 < … < x (k - 1)` whose
consecutive gaps all lie in one window `[d, d + w]` with `d > 0` (Brown, Erdős and Freedman;
Landman and Robertson, Ramsey Theory on the Integers, ch. 3). Every progression is one.

`H1` (rigidity of dilates). If `S` has no `k`-term progression and `w < m`, then the dilate
`m * S` has no `k`-term quasi-progression of diameter `w`: all gaps of `m * S` are multiples of
`m`, and a window of `w + 1 ≤ m` consecutive integers contains at most one multiple of `m`, so
all gaps are equal and the preimages form a progression in `S`.

`H2` (open core). The super-polylogarithmic saving for sets without 4-term quasi-progressions
of diameter `⌊log N⌋`. It is implied by the target with the same constants, so it is no
stronger than the target; it is only a mild weakening of it (by `H1`, such sets are AP-free sets
up to a dilation costing a factor `log N`), and the substance of the split is the rigidity
lemma `H1`.

`main`. Take an extremal 4-AP-free `S ⊆ [1, N]`, put `m = 2 ⌊log N⌋ + 4` and `M = m N`. Then
`m * S ⊆ [1, M]` has `|S|` elements and, since `log M ≤ 2 log N < m`, no 4-term
quasi-progression of diameter `⌊log M⌋`. Hence `r 4 N = |S| ≤ m N exp(-c (log log M)^A)`, and
the factor `m ≤ 2 log N + 4 ≤ (log N)^2 ≤ exp((c/2) (log log N)^A)` is absorbed by halving `c`,
because `A > 1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16

open Erdos142 Filter
open scoped Topology

/-- Dilates of progression-free sets have no quasi-progressions of diameter below the
dilation factor. -/
def H1 : Prop :=
  ∀ (k m w : ℕ) (S : Finset ℕ), w < m →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S.image (fun y => m * y)) ∧
      ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + w

/-- The super-polylogarithmic saving for sets without 4-term quasi-progressions of diameter
`⌊log N⌋`. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < 4, x i ∈ S) ∧
      ∀ i, i + 1 < 4 → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + ⌊Real.log (N : ℝ)⌋₊) →
    (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

/-- The elementary asymptotics: eventually `2 log N + 4` is at most `N` and at most
`exp ((c / 2) (log log N) ^ A)`. -/
lemma eventually_scale (A c : ℝ) (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (16 : ℝ) ≤ N ∧ 4 ≤ Real.log (N : ℝ) ∧
      2 * Real.log (N : ℝ) + 4 ≤ N ∧
      2 * Real.log (N : ℝ) + 4 ≤ Real.exp (c / 2 * Real.log (Real.log (N : ℝ)) ^ A) := by
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hP := (tendsto_rpow_atTop (show 0 < A - 1 by linarith)).comp hL
  have hlo := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [eventually_ge_atTop 16, hL.eventually_ge_atTop 3,
    hP.eventually_ge_atTop (4 / c), hlo] with N hN16 hL3 hP4 hlo
  simp only [Function.comp, id] at hP4 hlo
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlogpos.le, Real.norm_of_nonneg (by linarith)] at hlo
  have hlogN : Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ) := Real.exp_log hlogpos
  set L := Real.log (Real.log (N : ℝ)) with hLdef
  have hLpos : 0 < L := by linarith
  have h4 : 4 ≤ Real.log (N : ℝ) := by
    rw [← hlogN]
    linarith [Real.add_one_le_exp L]
  refine ⟨hNR, h4, by linarith, ?_⟩
  have hsplit : L ^ A = L * L ^ (A - 1) := by
    conv_lhs => rw [show A = 1 + (A - 1) by ring]
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have hP4' : 4 ≤ L ^ (A - 1) * c := (div_le_iff₀ hc).mp hP4
  have h2L : 2 * L ≤ c / 2 * L ^ A := by
    rw [hsplit]
    nlinarith
  have hexp : Real.log (N : ℝ) * Real.log (N : ℝ) ≤ Real.exp (c / 2 * L ^ A) := by
    rw [← hlogN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H1 := by
  intro hrig hcore
  obtain ⟨A, c, hA, hc, hev⟩ := hcore
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [eventually_scale A c hA hc, eventually_ge_atTop N₀] with N hscale hNN₀
  obtain ⟨hN16, hlog4, hmN', hmexp⟩ := hscale
  obtain ⟨S, hSsub, hSfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3.exists_maximizer (show 1 < 4 by norm_num) N
  have hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S := by
    have := (OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff
      (show 1 < 4 by norm_num)).mp hSfree
    simpa only [Finset.mem_coe] using this
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogpos : 0 ≤ Real.log (N : ℝ) := by linarith
  set m : ℕ := 2 * ⌊Real.log (N : ℝ)⌋₊ + 4 with hm
  have hmR : (m : ℝ) = 2 * (⌊Real.log (N : ℝ)⌋₊ : ℝ) + 4 := by rw [hm]; push_cast; ring
  have hmR_le : (m : ℝ) ≤ 2 * Real.log (N : ℝ) + 4 := by
    rw [hmR]; linarith [Nat.floor_le hlogpos]
  have hmR_gt : 2 * Real.log (N : ℝ) + 2 < (m : ℝ) := by
    rw [hmR]; linarith [Nat.lt_floor_add_one (Real.log (N : ℝ))]
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hmN : (m : ℝ) ≤ N := hmR_le.trans hmN'
  have hM : ((m * N : ℕ) : ℝ) = (m : ℝ) * N := by push_cast; ring
  have hNM : (N : ℝ) ≤ ((m * N : ℕ) : ℝ) := by
    rw [hM]; nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm_pos]
  have hlogM : Real.log ((m * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    rw [hM, Real.log_mul hmR_pos.ne' hNpos.ne']
    linarith [Real.log_le_log hmR_pos hmN]
  have hw : ⌊Real.log ((m * N : ℕ) : ℝ)⌋₊ < m := by
    rw [Nat.floor_lt (Real.log_nonneg (by linarith))]
    linarith
  have hTsub : S.image (fun y => m * y) ⊆ Finset.Icc 1 (m * N) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hSsub hy)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul_left m h2⟩
  have hTcard : (S.image (fun y => m * y)).card = S.card :=
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hm_pos h)
  have hTfree := hrig 4 m _ S hw hnoAP
  have hMN₀ : N₀ ≤ m * N := le_trans hNN₀ (Nat.le_mul_of_pos_left N hm_pos)
  have hbound := hN₀ (m * N) hMN₀ (S.image (fun y => m * y)) hTsub hTfree
  have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log ((m * N : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log hNpos hNM)
  have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
  have hrp : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (Real.log ((m * N : ℕ) : ℝ)) ^ A :=
    Real.rpow_le_rpow hll0 hll (by linarith)
  have hmE : (m : ℝ) ≤ Real.exp (c / 2 * Real.log (Real.log (N : ℝ)) ^ A) := hmR_le.trans hmexp
  calc (r 4 N : ℝ) = ((S.image (fun y => m * y)).card : ℝ) := by rw [hcard, hTcard]
    _ ≤ ((m * N : ℕ) : ℝ) * Real.exp (-c * Real.log (Real.log ((m * N : ℕ) : ℝ)) ^ A) := hbound
    _ ≤ ((m * N : ℕ) : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    _ = ((m : ℝ) * N) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by rw [hM]
    _ ≤ (Real.exp (c / 2 * Real.log (Real.log (N : ℝ)) ^ A) * N) *
          Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
        gcongr
    _ = (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
        rw [mul_comm (Real.exp _) (N : ℝ), mul_assoc, ← Real.exp_add]
        congr 2
        ring

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16
