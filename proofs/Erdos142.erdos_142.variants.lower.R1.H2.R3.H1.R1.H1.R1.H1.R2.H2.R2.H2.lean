import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2

/-!
Generalized von Neumann `U^4` bound for 5-term arithmetic progressions on `ZMod p` (`p ≥ 7` prime).

1. `cs_step` and `eliminate_last` factor one Cauchy–Schwarz elimination over an arbitrary finite
   index type `ι`, doubling the base function and updating every remaining `[-1, 1]`-bounded factor.
2. `gvn_5ap_bound` chains four calls to `eliminate_last` to bound the 16th power of a recentered
   5-term correlation by `p ^ 27` times the `U^4` cube sum.
3. `OMA.solution` telescopes `|E| - α ^ 5 * p ^ 2` into five terms (the fifth vanishes since
   `∑ f = 0`), recenters each surviving term to place `f` at shift `0`, and combines the four
   bounds via `pow16_sum4_le`.
-/

open Finset

namespace Erdos142AP5

variable {p : ℕ} [Fact p.Prime]

private lemma shift_linear (b c x d h : ZMod p) :
    (x + h) + b * (d - c⁻¹ * h) = (x + b * d) + (1 - b * c⁻¹) * h := by
  ring

private lemma cs_step {ι : Type*} [Fintype ι] (c : ZMod p) (hc : c ≠ 0)
    (F : ι → ZMod p → ZMod p → ℝ) (G : ι → ZMod p → ℝ)
    (hG : ∀ i y, |G i y| ≤ 1) :
    (∑ i, ∑ x, ∑ d, F i x d * G i (x + c * d)) ^ 2 ≤
      (Fintype.card ι : ℝ) * (p : ℝ) *
        ∑ i, ∑ h, ∑ x, ∑ d, F i x d * F i (x + h) (d - c⁻¹ * h) := by
  let B (i : ι) (y : ZMod p) := ∑ d, F i (y - c * d) d
  have hsum : (∑ i, ∑ x, ∑ d, F i x d * G i (x + c * d)) = ∑ i, ∑ y, G i y * B i y := by
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ d, ∑ x, F i x d * G i (x + c * d) := sum_comm
      _ = ∑ d, ∑ y, G i y * F i (y - c * d) d := by
        refine sum_congr rfl fun d _ => Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ ?_
        intro x
        change F i x d * G i (x + c * d) = G i (x + c * d) * F i (x + c * d - c * d) d
        rw [add_sub_cancel_right, mul_comm]
      _ = ∑ y, ∑ d, G i y * F i (y - c * d) d := sum_comm
      _ = _ := by simp only [B, mul_sum]
  have henergy : (∑ i, ∑ y, B i y ^ 2) =
      ∑ i, ∑ h, ∑ x, ∑ d, F i x d * F i (x + h) (d - c⁻¹ * h) := by
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ y, ∑ d, ∑ d', F i (y - c * d) d * F i (y - c * d') d' := by
        simp only [B, sq, sum_mul_sum]
      _ = ∑ d, ∑ y, ∑ d', F i (y - c * d) d * F i (y - c * d') d' := sum_comm
      _ = ∑ d, ∑ x, ∑ h, F i x d * F i (x + h) (d - c⁻¹ * h) := by
        refine sum_congr rfl fun d _ => (Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ ?_).symm
        intro x
        change (∑ h, F i x d * F i (x + h) (d - c⁻¹ * h)) =
          ∑ d', F i (x + c * d - c * d) d * F i (x + c * d - c * d') d'
        rw [add_sub_cancel_right]
        refine Fintype.sum_equiv ((Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)).trans (Equiv.subLeft d))
          _ _ fun h => ?_
        change F i x d * F i (x + h) (d - c⁻¹ * h) =
          F i x d * F i (x + c * d - c * (d - c⁻¹ * h)) (d - c⁻¹ * h)
        have hh : x + c * d - c * (d - c⁻¹ * h) = x + h := by
          rw [mul_sub, ← mul_assoc c c⁻¹ h, mul_inv_cancel₀ hc, one_mul]
          ring
        rw [hh]
      _ = ∑ d, ∑ h, ∑ x, F i x d * F i (x + h) (d - c⁻¹ * h) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ h, ∑ d, ∑ x, F i x d * F i (x + h) (d - c⁻¹ * h) := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  have hnorm : (∑ i, ∑ y, G i y ^ 2) ≤ (Fintype.card ι : ℝ) * (p : ℝ) := by
    calc
      _ ≤ ∑ _i : ι, ∑ _y : ZMod p, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun y _ => (sq_le_one_iff_abs_le_one _).2 (hG i y)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ZMod p))
    (fun q => G q.1 q.2) (fun q => B q.1 q.2)
  simp only [Fintype.sum_prod_type] at hcs
  rw [hsum, ← henergy]
  exact hcs.trans (mul_le_mul_of_nonneg_right hnorm (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _))

private def doubleBase {ι : Type*} (A : ι → ZMod p → ℝ) (q : ι × ZMod p) (x : ZMod p) : ℝ :=
  A q.1 x * A q.1 (x + q.2)

/-- Doubles a surviving factor (with progression coefficient `b`) when eliminating coefficient `c`. -/
private def doubleFactor {ι : Type*} (c b : ZMod p) (G : ι → ZMod p → ℝ)
    (q : ι × ZMod p) (y : ZMod p) : ℝ :=
  G q.1 y * G q.1 (y + (1 - b * c⁻¹) * q.2)

private lemma doubleFactor_bound {ι : Type*} (c b : ZMod p) {G : ι → ZMod p → ℝ}
    (hG : ∀ i y, |G i y| ≤ 1) (q : ι × ZMod p) (y : ZMod p) :
    |doubleFactor c b G q y| ≤ 1 := by
  rw [doubleFactor, abs_mul]
  exact mul_le_one₀ (hG _ _) (abs_nonneg _) (hG _ _)

private def correlation {ι : Type*} [Fintype ι] {n : ℕ} (c : Fin n → ZMod p)
    (A : ι → ZMod p → ℝ) (G : Fin n → ι → ZMod p → ℝ) : ℝ :=
  ∑ i, ∑ x, ∑ d, A i x * ∏ j, G j i (x + c j * d)

private def nextFactors {ι : Type*} {n : ℕ} (c : Fin (n + 1) → ZMod p)
    (G : Fin (n + 1) → ι → ZMod p → ℝ) (j : Fin n) : ι × ZMod p → ZMod p → ℝ :=
  doubleFactor (c (Fin.last n)) (c j.castSucc) (G j.castSucc)

private lemma nextFactors_bound {ι : Type*} {n : ℕ} (c : Fin (n + 1) → ZMod p)
    {G : Fin (n + 1) → ι → ZMod p → ℝ} (hG : ∀ j i x, |G j i x| ≤ 1) :
    ∀ j q x, |nextFactors c G j q x| ≤ 1 :=
  fun j => doubleFactor_bound _ _ (hG j.castSucc)

private lemma eliminate_last {ι : Type*} [Fintype ι] {n : ℕ}
    (c : Fin (n + 1) → ZMod p) (hc : c (Fin.last n) ≠ 0)
    (A : ι → ZMod p → ℝ) (G : Fin (n + 1) → ι → ZMod p → ℝ)
    (hG : ∀ i y, |G (Fin.last n) i y| ≤ 1) :
    correlation c A G ^ 2 ≤ (Fintype.card ι : ℝ) * (p : ℝ) *
      correlation (c ∘ Fin.castSucc) (doubleBase A) (nextFactors c G) := by
  let F (i : ι) (x d : ZMod p) := A i x * ∏ j : Fin n, G j.castSucc i (x + c j.castSucc * d)
  let b := c (Fin.last n)
  have h := cs_step b hc F (G (Fin.last n)) hG
  have hleft : correlation c A G = ∑ i, ∑ x, ∑ d, F i x d * G (Fin.last n) i (x + b * d) := by
    simp only [correlation, Fin.prod_univ_castSucc, F, b, mul_assoc]
  have hright : correlation (c ∘ Fin.castSucc) (doubleBase A) (nextFactors c G) =
      ∑ i, ∑ v, ∑ x, ∑ d, F i x d * F i (x + v) (d - b⁻¹ * v) := by
    simp only [correlation, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    simp only [F, b, doubleBase, nextFactors, doubleFactor, Function.comp_apply, shift_linear]
    rw [prod_mul_distrib]
    ring
  rwa [hleft, hright]

private def cube4 (f : ZMod p → ℝ) (h₁ h₂ h₃ h₄ x : ZMod p) : ℝ :=
  doubleBase (doubleBase (doubleBase (doubleBase (fun _ : Unit => f))))
    (((((), h₁), h₂), h₃), h₄) x

private def cubeSum (f : ZMod p → ℝ) : ℝ :=
  ∑ h₁, ∑ h₂, ∑ h₃, ∑ h₄, ∑ x, cube4 f h₁ h₂ h₃ h₄ x

private lemma gvn_5ap_bound
    (c₁ c₂ c₃ c₄ : ZMod p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    (f₀ f₁ f₂ f₃ f₄ : ZMod p → ℝ)
    (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1)
    (hf₃ : ∀ x, |f₃ x| ≤ 1) (hf₄ : ∀ x, |f₄ x| ≤ 1) :
    (∑ x, ∑ d, f₀ x * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) *
      f₃ (x + c₃ * d) * f₄ (x + c₄ * d)) ^ 16 ≤ (p : ℝ) ^ 27 * cubeSum f₀ := by
  let c : Fin 4 → ZMod p := ![c₁, c₂, c₃, c₄]
  let c' := c ∘ Fin.castSucc
  let c'' := c' ∘ Fin.castSucc
  let c''' := c'' ∘ Fin.castSucc
  let A₀ : Unit → ZMod p → ℝ := fun _ => f₀
  let A₁ := doubleBase A₀
  let A₂ := doubleBase A₁
  let A₃ := doubleBase A₂
  let G₀ : Fin 4 → Unit → ZMod p → ℝ := fun j _ => ![f₁, f₂, f₃, f₄] j
  let G₁ := nextFactors c G₀
  let G₂ := nextFactors c' G₁
  let G₃ := nextFactors c'' G₂
  let S₀ := correlation c A₀ G₀
  let S₁ := correlation c' A₁ G₁
  let S₂ := correlation c'' A₂ G₂
  let S₃ := correlation c''' A₃ G₃
  let S₄ := correlation (c''' ∘ Fin.castSucc) (doubleBase A₃) (nextFactors c''' G₃)
  have hG₀ : ∀ j i x, |G₀ j i x| ≤ 1 := by
    intro j i x
    fin_cases j
    · exact hf₁ x
    · exact hf₂ x
    · exact hf₃ x
    · exact hf₄ x
  have hG₁ : ∀ j q x, |G₁ j q x| ≤ 1 := nextFactors_bound c hG₀
  have hG₂ : ∀ j q x, |G₂ j q x| ≤ 1 := nextFactors_bound c' hG₁
  have hG₃ : ∀ j q x, |G₃ j q x| ≤ 1 := nextFactors_bound c'' hG₂
  have h₁ : S₀ ^ 2 ≤ (p : ℝ) * S₁ := by
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
      eliminate_last c hc₄ A₀ G₀ (hG₀ (Fin.last 3))
  have h₂ : S₁ ^ 2 ≤ (p : ℝ) ^ 2 * S₂ := by
    simpa only [Fintype.card_prod, Fintype.card_unit, ZMod.card, Nat.cast_one, one_mul, sq] using
      eliminate_last c' hc₃ A₁ G₁ (hG₁ (Fin.last 2))
  have h₃ : S₂ ^ 2 ≤ (p : ℝ) ^ 3 * S₃ := by
    simpa only [Fintype.card_prod, Fintype.card_unit, ZMod.card, Nat.cast_mul, Nat.cast_one,
      one_mul, pow_succ, pow_zero] using eliminate_last c'' hc₂ A₂ G₂ (hG₂ (Fin.last 1))
  have h₄ : S₃ ^ 2 ≤ (p : ℝ) ^ 4 * S₄ := by
    simpa only [Fintype.card_prod, Fintype.card_unit, ZMod.card, Nat.cast_mul, Nat.cast_one,
      one_mul, pow_succ, pow_zero] using eliminate_last c''' hc₁ A₃ G₃ (hG₃ (Fin.last 0))
  have hstart : S₀ = ∑ x, ∑ d, f₀ x * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) *
      f₃ (x + c₃ * d) * f₄ (x + c₄ * d) := by
    simp [S₀, correlation, A₀, G₀, c, Fin.prod_univ_four, mul_assoc]
  have hend : S₄ = (p : ℝ) * cubeSum f₀ := by
    simp only [S₄, correlation, Fintype.prod_empty, mul_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, Fintype.sum_prod_type, Fintype.sum_unique, ← mul_sum,
      cubeSum, cube4, A₃, A₂, A₁, A₀]
  rw [← hstart]
  calc
    S₀ ^ 16 = (S₀ ^ 2) ^ 8 := by ring
    _ ≤ ((p : ℝ) * S₁) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) h₁ 8
    _ = (p : ℝ) ^ 8 * (S₁ ^ 2) ^ 4 := by ring
    _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 2 * S₂) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₂ 4) (by positivity)
    _ = (p : ℝ) ^ 16 * (S₂ ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 16 * ((p : ℝ) ^ 3 * S₃) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₃ 2) (by positivity)
    _ = (p : ℝ) ^ 22 * S₃ ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 22 * ((p : ℝ) ^ 4 * S₄) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = (p : ℝ) ^ 27 * cubeSum f₀ := by rw [hend]; ring

private lemma pow16_sum4_le (a₀ a₁ a₂ a₃ B : ℝ)
    (h₀ : a₀ ^ 16 ≤ B) (h₁ : a₁ ^ 16 ≤ B) (h₂ : a₂ ^ 16 ≤ B) (h₃ : a₃ ^ 16 ≤ B) :
    (a₀ + a₁ + a₂ + a₃) ^ 16 ≤ (4 : ℝ) ^ 16 * B := by
  let M := max (max |a₀| |a₁|) (max |a₂| |a₃|)
  have abs_pow16 (a : ℝ) : |a| ^ 16 = a ^ 16 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have max_bound (u v : ℝ) (hu : u ^ 16 ≤ B) (hv : v ^ 16 ≤ B) :
      (max u v) ^ 16 ≤ B := by
    rcases max_choice u v with h | h
    · rwa [h]
    · rwa [h]
  have hM : M ^ 16 ≤ B := by
    apply max_bound <;> apply max_bound
    · rwa [abs_pow16]
    · rwa [abs_pow16]
    · rwa [abs_pow16]
    · rwa [abs_pow16]
  have hm₀ : |a₀| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm₁ : |a₁| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hm₂ : |a₂| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₃ : |a₃| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsum : |a₀ + a₁ + a₂ + a₃| ≤ 4 * M := by
    calc
      _ ≤ |a₀ + a₁ + a₂| + |a₃| := abs_add_le _ _
      _ ≤ |a₀ + a₁| + |a₂| + |a₃| :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ |a₀| + |a₁| + |a₂| + |a₃| :=
        add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
      _ ≤ 4 * M := by linarith
  calc
    _ = |a₀ + a₁ + a₂ + a₃| ^ 16 := (abs_pow16 _).symm
    _ ≤ (4 * M) ^ 16 := pow_le_pow_left₀ (abs_nonneg _) hsum _
    _ = (4 : ℝ) ^ 16 * M ^ 16 := mul_pow _ _ _
    _ ≤ (4 : ℝ) ^ 16 * B := mul_le_mul_of_nonneg_left hM (by positivity)

private def progressionSum (f₀ f₁ f₂ f₃ f₄ : ZMod p → ℝ) : ℝ :=
  ∑ a, ∑ d, f₀ a * f₁ (a + d) * f₂ (a + 2 * d) * f₃ (a + 3 * d) * f₄ (a + 4 * d)

private def indicator (E : Finset (ZMod p)) (a : ZMod p) : ℝ :=
  if a ∈ E then 1 else 0

private lemma sum_indicator (E : Finset (ZMod p)) :
    ∑ a, indicator E a = (E.card : ℝ) := by
  simp [indicator]

private lemma progression_indicator (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) :
    progressionSum (indicator E) (indicator E) (indicator E) (indicator E) (indicator E) =
      (E.card : ℝ) := by
  let g := indicator E
  change progressionSum g g g g g = _
  have hzero (a d : ZMod p) (hd : d ≠ 0) :
      g a * g (a + d) * g (a + 2 * d) * g (a + 3 * d) * g (a + 4 * d) = 0 := by
    have hn : ¬ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E :=
      fun h => hfree ⟨a, d, hd, h⟩
    push Not at hn
    obtain ⟨i, hi, hni⟩ := hn
    have hprod : (∏ j : Fin 5, g (a + (j.val : ZMod p) * d)) =
        g a * g (a + d) * g (a + 2 * d) * g (a + 3 * d) * g (a + 4 * d) := by
      simp [Fin.prod_univ_five]
    rw [← hprod]
    exact prod_eq_zero (mem_univ (⟨i, hi⟩ : Fin 5)) (if_neg hni)
  rw [← sum_indicator E, progressionSum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single 0 (fun d _ hd => hzero a d hd) (by simp)]
  by_cases ha : a ∈ E <;> simp [g, indicator, ha]

private lemma telescope (g u : ZMod p → ℝ) :
    let f := fun x => g x - u x
    progressionSum g g g g g - progressionSum u u u u u =
      progressionSum f g g g g + progressionSum u f g g g +
      progressionSum u u f g g + progressionSum u u u f g + progressionSum u u u u f := by
  dsimp only [progressionSum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma recenter_sum (k b₁ b₂ b₃ b₄ : ZMod p) (f₀ f₁ f₂ f₃ f₄ : ZMod p → ℝ) :
    (∑ a, ∑ d, f₀ (a + k * d) * f₁ (a + b₁ * d) * f₂ (a + b₂ * d) *
      f₃ (a + b₃ * d) * f₄ (a + b₄ * d)) =
    ∑ x, ∑ d, f₀ x * f₁ (x + (b₁ - k) * d) * f₂ (x + (b₂ - k) * d) *
      f₃ (x + (b₃ - k) * d) * f₄ (x + (b₄ - k) * d) := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => Fintype.sum_equiv (Equiv.addRight (k * d)) _ _ fun a => ?_
  have harg (b : ZMod p) : a + k * d + (b - k) * d = a + b * d := by ring
  simp only [Equiv.coe_addRight, harg]

private lemma recentered_bound (hp : 7 ≤ p) (k b₁ b₂ b₃ b₄ : Fin 5)
    (hb₁ : b₁ ≠ k) (hb₂ : b₂ ≠ k) (hb₃ : b₃ ≠ k) (hb₄ : b₄ ≠ k)
    (f₀ f₁ f₂ f₃ f₄ : ZMod p → ℝ)
    (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1)
    (hf₃ : ∀ x, |f₃ x| ≤ 1) (hf₄ : ∀ x, |f₄ x| ≤ 1) :
    (∑ a, ∑ d, f₀ (a + (k.val : ZMod p) * d) *
      f₁ (a + (b₁.val : ZMod p) * d) * f₂ (a + (b₂.val : ZMod p) * d) *
      f₃ (a + (b₃.val : ZMod p) * d) * f₄ (a + (b₄.val : ZMod p) * d)) ^ 16 ≤
      (p : ℝ) ^ 27 * cubeSum f₀ := by
  have hne (b : Fin 5) (hb : b ≠ k) : (b.val : ZMod p) - (k.val : ZMod p) ≠ 0 := by
    intro h
    apply hb
    apply Fin.ext
    have hval := congrArg ZMod.val (sub_eq_zero.mp h)
    simpa only [ZMod.val_natCast_of_lt (b.isLt.trans (by omega : 5 < p)),
      ZMod.val_natCast_of_lt (k.isLt.trans (by omega : 5 < p))] using hval
  rw [recenter_sum]
  exact gvn_5ap_bound _ _ _ _ (hne b₁ hb₁) (hne b₂ hb₂) (hne b₃ hb₃) (hne b₄ hb₄)
    f₀ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄

end Erdos142AP5

open Erdos142AP5 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro p _ hp E hfree
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g := indicator E
  let u : ZMod p → ℝ := fun _ => α
  let f : ZMod p → ℝ := fun x => g x - u x
  have hp₀ : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : (E.card : ℝ) ≤ (p : ℝ) := by
    have h := card_le_univ E
    rw [ZMod.card] at h
    exact_mod_cast h
  have hu : ∀ x, |u x| ≤ 1 := fun _ => by
    change |(E.card : ℝ) / (p : ℝ)| ≤ 1
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp₀.le)]
    exact (div_le_one hp₀).2 hcard
  have hg : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases hx : x ∈ E <;> simp [g, indicator, hx]
  have hzero : ∑ x, f x = 0 := by
    change (∑ x : ZMod p, (indicator E x - α)) = 0
    rw [sum_sub_distrib, sum_indicator, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [α]
    rw [mul_div_cancel₀ _ hp₀.ne', sub_self]
  have hlast : progressionSum u u u u f = 0 := by
    have hshift (d : ZMod p) : ∑ a : ZMod p, f (a + 4 * d) = 0 :=
      (Equiv.sum_comp (Equiv.addRight (4 * d)) f).trans hzero
    unfold progressionSum
    rw [sum_comm]
    simp only [u, ← mul_sum, hshift, mul_zero, sum_const_zero]
  have hconst : progressionSum u u u u u = α ^ 5 * (p : ℝ) ^ 2 := by
    simp only [progressionSum, u, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have htel : (E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2 =
      progressionSum f g g g g + progressionSum u f g g g +
      progressionSum u u f g g + progressionSum u u u f g := by
    have h := telescope g u
    change progressionSum g g g g g - progressionSum u u u u u =
      progressionSum f g g g g + progressionSum u f g g g +
      progressionSum u u f g g + progressionSum u u u f g + progressionSum u u u u f at h
    rwa [progression_indicator E hfree, hconst, hlast, add_zero] at h
  have h₀ : progressionSum f g g g g ^ 16 ≤ (p : ℝ) ^ 27 * cubeSum f := by
    simpa [progressionSum] using recentered_bound hp 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide) f g g g g hg hg hg hg
  have h₁ : progressionSum u f g g g ^ 16 ≤ (p : ℝ) ^ 27 * cubeSum f := by
    simpa [progressionSum, mul_assoc, mul_left_comm, mul_comm] using recentered_bound hp 1 0 2 3 4
      (by decide) (by decide) (by decide) (by decide) f u g g g hu hg hg hg
  have h₂ : progressionSum u u f g g ^ 16 ≤ (p : ℝ) ^ 27 * cubeSum f := by
    simpa [progressionSum, mul_assoc, mul_left_comm, mul_comm] using recentered_bound hp 2 0 1 3 4
      (by decide) (by decide) (by decide) (by decide) f u u g g hu hu hg hg
  have h₃ : progressionSum u u u f g ^ 16 ≤ (p : ℝ) ^ 27 * cubeSum f := by
    simpa [progressionSum, mul_assoc, mul_left_comm, mul_comm] using recentered_bound hp 3 0 1 2 4
      (by decide) (by decide) (by decide) (by decide) f u u u g hu hu hu hg
  change ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤ _
  rw [htel]
  refine (pow16_sum4_le _ _ _ _ _ h₀ h₁ h₂ h₃).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  unfold cubeSum
  refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => sum_congr rfl fun h₃ _ =>
    sum_congr rfl fun h₄ _ => sum_congr rfl fun x _ => ?_
  simp only [cube4, doubleBase, f, g, u, indicator, α, add_left_comm, add_comm, mul_assoc]
