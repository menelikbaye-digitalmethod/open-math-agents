import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R3.H2.R1.H2.R1.H2
-- Shorter proof of the identical statement: port of the merged proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R2.H2.R1.H2.R1.H2 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

/-! Adapted from Mapika’s accepted sibling proof in PR #37819.
https://github.com/lefttosolve2/open-math-agents/pull/37819

Use Parseval to bound the fourth moment by the largest coefficient times the
second moment, then apply the estimate to each derivative. -/

namespace E142W
open Finset

variable {p : ℕ} [NeZero p]

lemma sn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pa (u : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ t : ZMod p, (u t : ℂ) * ZMod.stdAddChar (t * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, (u t) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, sn]
  push_cast
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  have key : ∀ x i j : ZMod p, (u i : ℂ) * ZMod.stdAddChar (i * x) *
      ((u j : ℂ) * ZMod.stdAddChar (-(j * x))) =
      (u i : ℂ) * (u j : ℂ) * ZMod.stdAddChar (x * (i - j)) := by
    intro x i j
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [key]
  rw [sum_comm]
  refine (sum_congr rfl fun i _ => (sum_comm)).trans ?_
  have h2 : ∀ i y : ZMod p, ∑ x : ZMod p, (u i : ℂ) * (u y : ℂ) * ZMod.stdAddChar (x * (i - y))
      = if i = y then (u i : ℂ) * (u y : ℂ) * p else 0 := by
    intro i y
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : i = y <;> simp [h, sub_eq_zero]
  simp_rw [h2, sum_ite_eq, mem_univ, if_true, mul_sum]
  exact sum_congr rfl fun i _ => by ring

noncomputable def G (g : ZMod p → ℝ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)

noncomputable def corr (g : ZMod p → ℝ) (t : ZMod p) : ℝ := ∑ y : ZMod p, g y * g (y + t)

noncomputable def U2 (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)

lemma sg (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖G g ξ‖ ^ 2 : ℝ) : ℂ) = ∑ t : ZMod p, (corr g t : ℂ) * ZMod.stdAddChar (t * ξ) := by
  rw [sn, G, map_sum, sum_mul_sum]
  simp_rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  rw [sum_comm]
  have hy : ∀ y : ZMod p, ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ) *
      ((g y : ℂ) * ZMod.stdAddChar (-(y * ξ))) =
      ∑ t : ZMod p, (g y : ℂ) * (g (y + t) : ℂ) * ZMod.stdAddChar (t * ξ) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addLeft y)]
    refine sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    rw [show (y + t) * ξ + -(y * ξ) = t * ξ by ring]
    ring
  simp_rw [hy]
  rw [sum_comm]
  simp_rw [corr, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]

lemma sc (g : ZMod p → ℝ) : ∑ t : ZMod p, corr g t ^ 2 = U2 g := by
  simp_rw [U2, corr, sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_right_comm i t h]
  ring

lemma key (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∃ ξ0 : ZMod p, U2 g ≤ (p : ℝ) * ‖G g ξ0‖ ^ 2 := by
  obtain ⟨ξ0, -, hmax⟩ := exists_max_image univ (fun ξ => ‖G g ξ‖ ^ 2)
    univ_nonempty
  refine ⟨ξ0, ?_⟩
  have h4 : ∑ ξ : ZMod p, (‖G g ξ‖ ^ 2) ^ 2 = p * U2 g := by
    rw [← sc, ← pa]
    refine sum_congr rfl fun ξ _ => ?_
    rw [← sg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsq : ∑ x : ZMod p, g x ^ 2 ≤ p := by
    calc
      _ ≤ ∑ _ : ZMod p, (1 : ℝ) := sum_le_sum fun x _ =>
        (sq_abs (g x)) ▸ pow_le_one₀ (abs_nonneg _) (hg x)
      _ = _ := by simp [ZMod.card]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos p : (0 : ℝ) < p)
  rw [← h4]
  calc
    _ ≤ ‖G g ξ0‖ ^ 2 * ∑ ξ : ZMod p, ‖G g ξ‖ ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun ξ _ => by
        rw [sq (‖G g ξ‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (hmax ξ (mem_univ _)) (by positivity)
    _ = p * ((∑ x : ZMod p, g x ^ 2) * ‖G g ξ0‖ ^ 2) := by
      simp only [G]
      rw [pa]
      ring
    _ ≤ _ := by gcongr

end E142W

open Finset E142W in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro p _ f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  choose ξ hξ using fun h : ZMod p =>
    key (fun x => f x * f (x + h)) (fun x => by
      rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _))
  refine ⟨ξ, ?_⟩
  simp_rw [← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  calc _ = ∑ h₃ : ZMod p, U2 (fun x => f x * f (x + h₃)) := by
        simp only [U2]
        refine (sum_congr rfl fun x _ =>
          (sum_congr rfl fun h1 _ => sum_comm).trans sum_comm).trans ?_
        rw [sum_comm]
        refine sum_congr rfl fun h3 _ => sum_congr rfl fun x _ =>
          sum_congr rfl fun h1 _ => sum_congr rfl fun h2 _ => ?_
        ring
    _ ≤ ∑ h : ZMod p, (p : ℝ) * ‖G (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 :=
        sum_le_sum fun h _ => hξ h
    _ = _ := by rw [← mul_sum]; rfl
