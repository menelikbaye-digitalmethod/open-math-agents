import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

/-!
# Finitary to infinitary: a universal progression-free set

`R4.H1` is a uniform statement: one exponent `ε` and one threshold in `N` must work for all
subsets of `[1, N]` without `k`-term progressions at once. This reduction shows that it follows
from a statement about each single infinite set `A ⊆ ℕ` without `k`-term progressions, in which
both the exponent and the threshold may depend on `A` (`H2`).

The bridge is `H1`: for every `k ≥ 3` there is one set `A` without `k`-term progressions whose
counting function dominates the extremal function at every scale, `r_k(N) ≤ |A ∩ [1, 20 N]|`
for all `N`. One places a translate of an extremal subset of `[1, 4 ^ j]` into the block
`(4 * 4 ^ j, 5 * 4 ^ j]`; the blocks are so far apart that a progression with at least three
terms cannot meet two of them, and for `N ≥ 1` the block with `4 ^ (j - 1) ≤ N < 4 ^ j` lies in
`[1, 20 N]`. The restriction `k ≥ 3` is necessary, since two blocks already contain a two-term
progression. The same packing of extremizers is carried out inline in the proofs of the merged
reductions `lower.R2` and `lower.R1.H2.R4` (their hypothesis `H2` is the bare packing lemma);
here the outcome of the construction, the universal set together with its count, is isolated as
a statement of its own.

Applying `H2` to this single set and pulling the eventual bound back along `N ↦ 20 N` gives
`r_k(N) ≤ 20 N / (log N) ^ (1 + ε)` for large `N`, and the constant `20` is absorbed by
lowering the exponent to `1 + ε / 2`.

`H2` is not a weakening of the node: it is equivalent to `R4.H1`. Indeed `A ∩ [1, N]` is a
subset of `[1, N]` without `k`-term progressions, so `R4.H1` gives `H2` with the same `ε`. What
changes is the quantifier structure (for every `A` there is `ε` such that eventually in `N`),
which is the weakest possible one; this is the analogue of the equivalence between the finitary
and the infinitary form of Szemerédi's theorem. `H2` is open for `k ≥ 4` and holds for `k = 3`
by the theorem of Kelley and Meka.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12

open Erdos142 Filter Real

/-- A universal set: no `k`-term progression, yet at least `r_k(N)` elements up to `20 N`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A : Set ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) ∧
    ∀ N : ℕ, r k N ≤ (A ∩ Set.Icc 1 (20 * N)).ncard

/-- The power saving beyond one logarithm for the counting function of each single set of
naturals without `k`-term progressions; exponent and threshold may depend on the set. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Set ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro hUniv hSet k hk
  obtain ⟨A, hA, hcount⟩ := hUniv k hk
  obtain ⟨ε, hε, hev⟩ := hSet k hk A hA
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hmul : Tendsto (fun N : ℕ ↦ 20 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hBig : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp hLog
  filter_upwards [hmul.eventually hev, eventually_gt_atTop 1,
    hBig.eventually_ge_atTop 20] with N hN hN1 h20
  have hN1' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hL : 0 < log (N : ℝ) := log_pos hN1'
  have hcast : ((20 * N : ℕ) : ℝ) = 20 * (N : ℝ) := by push_cast; ring
  have hLL : log (N : ℝ) ≤ log ((20 * N : ℕ) : ℝ) := by
    apply log_le_log (by positivity)
    rw [hcast]
    linarith
  have hpow : log (N : ℝ) ^ (1 + ε) ≤ log ((20 * N : ℕ) : ℝ) ^ (1 + ε) :=
    rpow_le_rpow hL.le hLL (by linarith)
  have hsplit : log (N : ℝ) ^ (1 + ε) = log (N : ℝ) ^ (1 + ε / 2) * log (N : ℝ) ^ (ε / 2) := by
    rw [← rpow_add hL]
    congr 1
    ring
  have hP : 0 < log (N : ℝ) ^ (1 + ε / 2) := rpow_pos_of_pos hL _
  have hQ : 0 < log (N : ℝ) ^ (ε / 2) := rpow_pos_of_pos hL _
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    (r k N : ℝ) ≤ ((A ∩ Set.Icc 1 (20 * N)).ncard : ℝ) := by exact_mod_cast hcount N
    _ ≤ ((20 * N : ℕ) : ℝ) / log ((20 * N : ℕ) : ℝ) ^ (1 + ε) := hN
    _ ≤ ((20 * N : ℕ) : ℝ) / log (N : ℝ) ^ (1 + ε) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos hL _) hpow
    _ ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2) := by
      rw [hsplit, hcast, div_le_div_iff₀ (mul_pos hP hQ) hP]
      nlinarith [mul_nonneg (mul_nonneg hNnn hP.le) (sub_nonneg.mpr h20)]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12
