import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
Tree-prime count for `q % 3 = 2` via the real multiplicative balance.

From `(1 + 2 ^ a) * (1 + q ^ e) * ∏_{p ∈ S}(1 + p) = 2 ^ (a + 1) * q ^ e * ∏_{p ∈ S} p` we get
`∏_{p ∈ S}(1 + 1/p) = 2 * (q ^ e / (1 + q ^ e)) * (2 ^ a / (1 + 2 ^ a))`, strictly below `2` for `5 ≤ a`.
Split `S = S_seed ⊔ S_tree` with `S_seed = S.filter (p ↦ p ∣ 1 + 2 ^ a ∨ p ∣ 1 + q ^ e)` and
`S_tree` the complement; then `∏_{p ∈ S_tree}(1 + 1/p) ≤ ∏_{p ∈ S}(1 + 1/p)` since seed factors are
at least `1`.

`H1` is this inequality `∏_{p ∈ S_tree} ≤ ∏_{p ∈ S}` (proved). `H2` is a combinatorial lower bound
`(4/3)^#S_tree ≤ ∏_{p ∈ S_tree}(1 + 1/p)` under the shifted-parent hypotheses already in the step;
with `H2`, `#S_tree ≤ 2` since `(4/3)^3 > 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

open Finset

private noncomputable def treeF : ℕ → ℝ := fun p => 1 + 1 / (p : ℝ)

private lemma balanceRatio (a q e : ℕ) (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (E : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (∏ p ∈ S, (1 + 1 / (p : ℝ))) =
      (2 * (q : ℝ) ^ e / (1 + (q : ℝ) ^ e)) * ((2 : ℝ) ^ a / (1 + (2 : ℝ) ^ a)) := by
  let P := ∏ p ∈ S, (1 + 1 / (p : ℝ))
  let D := ∏ p ∈ S, (p : ℝ)
  have hD : 0 < D := Finset.prod_pos (fun p hp => by exact_mod_cast hpos p hp)
  have hmul : P * D = ∏ p ∈ S, (1 + (p : ℝ)) := by
    dsimp [P, D]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  have hE : (1 + (2 : ℝ) ^ a) * (1 + (q : ℝ) ^ e) * (∏ p ∈ S, (1 + (p : ℝ))) =
      (2 : ℝ) ^ (a + 1) * (q : ℝ) ^ e * D := by
    dsimp [D]
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) E
    push_cast at hcast
    exact hcast
  rw [← hmul, ← mul_assoc] at hE
  have hC := mul_right_cancel₀ hD.ne' hE
  change P = _
  field_simp
  rw [pow_succ] at hC
  nlinarith only [hC]

private lemma balance_lt_two {a q e : ℕ} (ha5 : 5 ≤ a) (_he3 : 3 ≤ e) {S : Finset ℕ}
    (hq : q.Prime) (hpos_nat : ∀ p ∈ S, 0 < p)
    (E : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    ∏ p ∈ S, treeF p < (2 : ℝ) := by
  have ha0 : 0 < a := by omega
  have hqe : (1 : ℝ) < (q : ℝ) ^ e :=
    one_lt_pow₀ (by exact_mod_cast hq.one_lt) (by omega)
  have hden1 : 0 < (1 : ℝ) + q ^ e := by positivity
  have hden2 : 0 < (1 : ℝ) + 2 ^ a := by positivity
  have hpowa : (1 : ℝ) < (2 : ℝ) ^ a := by
    have hnat : 1 < 2 ^ a := Nat.one_lt_pow (by omega : a ≠ 0) (by decide : 1 < (2 : ℕ))
    exact_mod_cast hnat
  have hfrac : (q : ℝ) ^ e / (1 + q ^ e) < 1 := (div_lt_one hden1).mpr (by linarith only [hqe])
  have hterm : (2 : ℝ) ^ a / (1 + 2 ^ a) < 1 :=
    (div_lt_one hden2).mpr (by linarith only [hpowa])
  have hpos : 0 < 2 * (q : ℝ) ^ e / (1 + q ^ e) := by positivity
  have hstep : (2 * (q : ℝ) ^ e / (1 + q ^ e)) * ((2 : ℝ) ^ a / (1 + 2 ^ a)) <
      (2 * (q : ℝ) ^ e / (1 + q ^ e)) * 1 :=
    mul_lt_mul_of_pos_left hterm hpos
  have hseed : (2 * (q : ℝ) ^ e / (1 + q ^ e)) * 1 < (2 : ℝ) := by
    have hlt : 2 * ((q : ℝ) ^ e / (1 + q ^ e)) < 2 * 1 :=
      mul_lt_mul_of_pos_left hfrac (by norm_num)
    have heq : (2 * (q : ℝ) ^ e / (1 + q ^ e)) * 1 = 2 * ((q : ℝ) ^ e / (1 + q ^ e)) := by ring
    have hone : (2 : ℝ) * 1 = 2 := by ring
    linarith
  calc
    ∏ p ∈ S, treeF p = (2 * (q : ℝ) ^ e / (1 + q ^ e)) * ((2 : ℝ) ^ a / (1 + 2 ^ a)) := by
      simpa [treeF] using balanceRatio a q e S hpos_nat E
    _ < (2 * (q : ℝ) ^ e / (1 + q ^ e)) * 1 := hstep
    _ < (2 : ℝ) := hseed

/-- `∏_{tree} ≤ ∏_S` from partitioning into seed and tree factors. -/
def H1 : Prop :=
  ∀ a q e : ℕ, ∀ S : Finset ℕ,
    let T := S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)
    ∏ p ∈ T, treeF p ≤ ∏ p ∈ S, treeF p

/-- Each tree prime contributes at least `4/3` in the `(1 + 1/p)` product (uses shifted parents). -/
def H2 : Prop :=
  ∀ a q e : ℕ, ∀ S : Finset ℕ,
    let T := S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)
    (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
      (∀ p ∈ T, 3 ≤ p) →
        ((4 : ℝ) / 3) ^ T.card ≤ ∏ p ∈ T, treeF p

theorem h1 : H1 := by
  intro a q e S
  classical
  change ∏ p ∈ S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e), treeF p ≤ ∏ p ∈ S, treeF p
  refine Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_ ?_
  · intro p hp
    dsimp [treeF]
    have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast Nat.zero_le p
    show 0 ≤ 1 + 1 / (p : ℝ)
    exact add_nonneg (by norm_num) (div_nonneg (by norm_num) hp0)
  · intro p hp _
    dsimp [treeF]
    have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast Nat.zero_le p
    show 1 ≤ 1 + 1 / (p : ℝ)
    exact le_add_of_nonneg_right (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hp0)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro _h1 h2 q e hq hq2 hq32 he3 heodd h1q hqsq
  refine ⟨2, ?_⟩
  intro a S ha5 _ _ _ _ hSIcc hSp _ _ hbal htree
  have hprime3 : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(hSp p hp).1, (mem_Icc.mp (hSIcc hp)).1⟩
  have hT3 : ∀ p ∈ S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e), 3 ≤ p := fun p hp =>
    (mem_Icc.mp (hSIcc (mem_filter.mp hp).1)).1
  have hle : ∏ p ∈ S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e), treeF p ≤
      ∏ p ∈ S, treeF p := _h1 a q e S
  have hfull : ∏ p ∈ S, treeF p < 2 := by
    exact balance_lt_two ha5 he3 hq (fun p hp => (hSp p hp).1.pos) hbal
  have hlow := h2 a q e S hprime3 hT3
  by_contra h3
  have hcard : 3 ≤ (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card := by omega
  have hpow : (2 : ℝ) < ((4 : ℝ) / 3) ^ 3 := by norm_num
  have hmono : ((4 : ℝ) / 3) ^ 3 ≤
      ((4 : ℝ) / 3) ^ (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (4 : ℝ) / 3) hcard
  have hchain : (2 : ℝ) < ∏ p ∈ S, treeF p :=
    lt_of_lt_of_le hpow (hmono.trans (hlow.trans hle))
  linarith [hfull, hchain]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1