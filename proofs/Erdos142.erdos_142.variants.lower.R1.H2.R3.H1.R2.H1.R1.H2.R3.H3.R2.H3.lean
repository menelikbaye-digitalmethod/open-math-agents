import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2
/- References:
Standard character orthogonality adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2.R1.H2.lean.
-/

namespace Erdos142GraphEnergy

open Finset ComplexConjugate
open scoped BigOperators

private lemma sum_sq_bound {α : Type*} [Fintype α] (a : α → ℝ) :
    (∑ x, a x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x, a x ^ 2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ => (1 : ℝ)) a)

private lemma sum_fourth_bound {α : Type*} [Fintype α] (a : α → ℝ) :
    (∑ x, a x) ^ 4 ≤ (Fintype.card α : ℝ) ^ 3 * ∑ x, a x ^ 4 := by
  let n : ℝ := Fintype.card α
  calc
    _ = ((∑ x, a x) ^ 2) ^ 2 := by ring
    _ ≤ (n * ∑ x, a x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (sum_sq_bound a) 2
    _ = n ^ 2 * (∑ x, a x ^ 2) ^ 2 := by ring
    _ ≤ n ^ 2 * (n * ∑ x, (a x ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_sq_bound fun x => a x ^ 2) (sq_nonneg n)
    _ = _ := by simp only [← pow_mul]; change n ^ 2 * (n * _) = n ^ 3 * _; ring

private lemma weighted_sq_bound {α : Type*} [Fintype α] (u v : α → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ x, u x * v x‖ ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x, ‖v x‖ ^ 2 := by
  apply le_trans _ (sum_sq_bound fun x => ‖v x‖)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    _ ≤ ∑ x, ‖u x * v x‖ := norm_sum_le _ _
    _ ≤ ∑ x, ‖v x‖ := sum_le_sum fun x _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu x)

/-- Two applications of Cauchy–Schwarz bound the weighted matrix sum by its box sum. -/
private lemma box_bound {α : Type*} [Fintype α] (u : α → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (M : α → α → ℂ) :
    ‖∑ x, ∑ y, u x * (u y * M x y)‖ ^ 4 ≤
      (Fintype.card α : ℝ) ^ 4 * ∑ y, ∑ z, ‖∑ x, M x y * conj (M x z)‖ ^ 2 := by
  let n : ℝ := Fintype.card α
  let A : ℝ := ∑ x, ‖∑ y, u y * M x y‖ ^ 2
  let B (y z : α) : ℂ := ∑ x, M x y * conj (M x z)
  have hA : (A : ℂ) = ∑ p : α × α, (u p.1 * conj (u p.2)) * B p.1 p.2 := by
    unfold A B
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
    ring
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hAA : A ^ 2 ≤ n ^ 2 * ∑ y, ∑ z, ‖B y z‖ ^ 2 := by
    have h := weighted_sq_bound
      (fun p : α × α => u p.1 * conj (u p.2)) (fun p => B p.1 p.2)
      (fun p => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (hu p.1) |>.trans (hu p.2))
    rw [← hA, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA_nonneg,
      Fintype.card_prod, Nat.cast_mul, ← sq, Fintype.sum_prod_type] at h
    exact h
  simp_rw [← mul_sum]
  calc
    _ = (‖∑ x, u x * ∑ y, u y * M x y‖ ^ 2) ^ 2 := by ring
    _ ≤ (n * A) ^ 2 := pow_le_pow_left₀ (sq_nonneg _)
      (weighted_sq_bound u (fun x => ∑ y, u y * M x y) hu) 2
    _ = n ^ 2 * A ^ 2 := by ring
    _ ≤ n ^ 2 * (n ^ 2 * ∑ y, ∑ z, ‖B y z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hAA (sq_nonneg n)
    _ = _ := by change n ^ 2 * (n ^ 2 * _) = n ^ 4 * _; ring

end Erdos142GraphEnergy

namespace Erdos142GraphEnergy
open Finset ComplexConjugate
open scoped BigOperators
variable {q : ℕ} [NeZero q]

private lemma phase_eq (j : ZMod q) :
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (q : ℂ)) =
      ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma orth (b : ZMod q) :
    ∑ x : ZMod q, ZMod.stdAddChar (x * b) = if b = 0 then (q : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  rw [h]
  split_ifs <;> simp [ZMod.card]

private lemma norm_sq_sum {α : Type*} [Fintype α] (F : α → ℂ) :
    ((‖∑ x, F x‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, F x * conj (F y) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul]
  simp_rw [mul_sum]

private lemma char_pair (d a b : ZMod q) :
    ZMod.stdAddChar (d * a) * conj (ZMod.stdAddChar (d * b)) =
      ZMod.stdAddChar (d * (a - b)) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Fixing one rectangle coordinate leaves three graph coordinates free. -/
private lemma count_rectangles (ξ : ZMod q → ZMod q) :
    (∑ y : ZMod q, ∑ z : ZMod q, ∑ x : ZMod q, ∑ w : ZMod q,
      if ξ (y - x) - ξ (z - x) = ξ (y - w) - ξ (z - w) then (1 : ℝ) else 0) =
      (q : ℝ) * ((univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
        r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ) := by
  classical
  let E (a b c e : ZMod q) : ℝ :=
    if a + b = c + e ∧ ξ a + ξ b = ξ c + ξ e then 1 else 0
  let D (a c e : ZMod q) : ℝ :=
    if ξ a - ξ c = ξ e - ξ (c + e - a) then 1 else 0
  have hD (a c e : ZMod q) : (∑ b, E a b c e) = D a c e := by
    rw [sum_eq_single (c + e - a)]
    · unfold E D
      have h₁ : a + (c + e - a) = c + e := by abel
      have h₂ : ξ a + ξ (c + e - a) = ξ c + ξ e ↔
          ξ a - ξ c = ξ e - ξ (c + e - a) := by
        constructor <;> intro h <;> linear_combination h
      simp only [h₁, true_and, h₂]
    · intro b _ hb
      have hn : a + b ≠ c + e := by
        intro h
        apply hb
        linear_combination h
      simp [E, hn]
    · simp
  have hcard : (∑ a, ∑ c, ∑ e, D a c e) =
      ((univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
        r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ) := by
    rw [← sum_boole]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [← hD]
    calc
      _ = ∑ c, ∑ b, ∑ e, E a b c e := sum_congr rfl fun c _ => sum_comm
      _ = _ := sum_comm
  rw [← hcard]
  conv_lhs => rw [sum_comm]; arg 2; intro z; rw [sum_comm]
  rw [sum_comm]
  calc
    _ = ∑ x : ZMod q, ∑ a, ∑ c, ∑ e, D a c e := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine sum_congr rfl fun c _ => ?_
      rw [← Equiv.sum_comp (Equiv.subLeft (x + a))]
      refine sum_congr rfl fun e _ => ?_
      simp only [Equiv.coe_addLeft, Equiv.subLeft_apply]
      have h₁ : x + a - x = a := by abel
      have h₂ : x + c - x = c := by abel
      have h₃ : x + a - (x + a - e) = e := by abel
      have h₄ : x + c - (x + a - e) = c + e - a := by abel
      rw [h₁, h₂, h₃, h₄]
    _ = _ := by simp [ZMod.card]

/-- Summing the phase over the difference imposes equality of the graph ordinates. -/
private lemma sum_box_eq (ξ : ZMod q → ZMod q) :
    (∑ d : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
      ‖∑ x : ZMod q, ZMod.stdAddChar (d * ξ (y - x)) *
        conj (ZMod.stdAddChar (d * ξ (z - x)))‖ ^ 2) =
      (q : ℝ) ^ 2 * ((univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
        r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ) := by
  classical
  suffices h :
      (∑ d : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
        ‖∑ x : ZMod q, ZMod.stdAddChar (d * ξ (y - x)) *
          conj (ZMod.stdAddChar (d * ξ (z - x)))‖ ^ 2) =
      (q : ℝ) * (∑ y : ZMod q, ∑ z : ZMod q, ∑ x : ZMod q, ∑ w : ZMod q,
        if ξ (y - x) - ξ (z - x) = ξ (y - w) - ξ (z - w) then (1 : ℝ) else 0) by
    rw [h, count_rectangles]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [char_pair, norm_sq_sum]
  rw [sum_comm]
  simp_rw [char_pair]
  simp only [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [orth, sub_eq_zero, mul_ite, mul_one, mul_zero]

end Erdos142GraphEnergy
namespace Erdos142GraphEnergy
open Finset ComplexConjugate
open scoped BigOperators
variable {q : ℕ} [NeZero q]

/-- Expand the coefficient squares and group pairs by their difference. -/
private lemma expand_coefficients (g : ZMod q → ℝ) (ξ : ZMod q → ZMod q) :
    ((∑ h : ZMod q,
        ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) *
          ZMod.stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
        ((g (x + d) * g x : ℝ) : ℂ) *
          (((g (y + d) * g y : ℝ) : ℂ) * ZMod.stdAddChar (d * ξ (y - x))) := by
  push_cast only [Complex.ofReal_sum]
  simp_rw [norm_sq_sum]
  let F (h x a : ZMod q) : ℂ :=
    ((g a * g (a + h) : ℝ) : ℂ) * ZMod.stdAddChar (a * ξ h) *
    conj (((g x * g (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h))
  change (∑ h, ∑ a, ∑ x, F h x a) = _
  have shift (h x : ZMod q) : (∑ a, F h x a) = ∑ d, F h x (x + d) :=
    (Equiv.sum_comp (Equiv.addLeft x) _).symm
  calc
    _ = ∑ h, ∑ x, ∑ a, F h x a := sum_congr rfl fun h _ => sum_comm
    _ = ∑ h, ∑ x, ∑ d, F h x (x + d) := by simp_rw [shift]
    _ = ∑ h, ∑ d, ∑ x, F h x (x + d) := sum_congr rfl fun h _ => sum_comm
    _ = ∑ d, ∑ h, ∑ x, F h x (x + d) := sum_comm
    _ = ∑ d, ∑ x, ∑ h, F h x (x + d) := sum_congr rfl fun d _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.subRight x)]
      refine sum_congr rfl fun y _ => ?_
      simp only [Equiv.subRight_apply, F, map_mul, Complex.conj_ofReal]
      have h₁ : x + (y - x) = y := by abel
      have h₂ : x + d + (y - x) = y + d := by abel
      rw [h₁, h₂, mul_comm (x + d) (ξ (y - x)), mul_comm x (ξ (y - x))]
      calc
        _ = ((g (x + d) * g x : ℝ) : ℂ) * (((g (y + d) * g y : ℝ) : ℂ) *
            (ZMod.stdAddChar (ξ (y - x) * (x + d)) *
              conj (ZMod.stdAddChar (ξ (y - x) * x)))) := by push_cast; ring
        _ = _ := by
          rw [char_pair, add_sub_cancel_left, mul_comm (ξ (y - x)) d]

private lemma fixed_bound (g : ZMod q → ℝ) (ξ : ZMod q → ZMod q)
    (hg : ∀ x, |g x| ≤ 1) :
    (∑ h : ZMod q,
      ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) *
        ZMod.stdAddChar (x * ξ h)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 * ((univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
        r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ) := by
  let u (d x : ZMod q) : ℂ := ((g (x + d) * g x : ℝ) : ℂ)
  let M (d x y : ZMod q) : ℂ := ZMod.stdAddChar (d * ξ (y - x))
  let B (d : ZMod q) : ℂ := ∑ x, ∑ y, u d x * (u d y * M d x y)
  let S : ℝ := ∑ h : ZMod q,
    ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2
  have hS : (S : ℂ) = ∑ d, B d := expand_coefficients g ξ
  have hle : S ≤ ∑ d, ‖B d‖ := by
    have hs : 0 ≤ S := by dsimp [S]; positivity
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, hS]
    exact norm_sum_le _ _
  have hu (d x : ZMod q) : ‖u d x‖ ≤ 1 := by
    change ‖((g (x + d) * g x : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg (x + d))).trans (hg x)
  have hB (d : ZMod q) :
      ‖B d‖ ^ 4 ≤ (q : ℝ) ^ 4 *
        ∑ y, ∑ z, ‖∑ x, M d x y * conj (M d x z)‖ ^ 2 := by
    simpa only [B, ZMod.card] using box_bound (u d) (hu d) (M d)
  calc
    S ^ 4 ≤ (∑ d, ‖B d‖) ^ 4 := pow_le_pow_left₀ (by dsimp [S]; positivity) hle 4
    _ ≤ (q : ℝ) ^ 3 * ∑ d, ‖B d‖ ^ 4 := by
      simpa only [ZMod.card] using sum_fourth_bound (fun d => ‖B d‖)
    _ ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 4 *
        ∑ d, ∑ y, ∑ z, ‖∑ x, M d x y * conj (M d x z)‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun d _ => hB d
    _ = _ := by dsimp only [M]; rw [sum_box_eq]; ring

end Erdos142GraphEnergy

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2.H3 := by
  classical
  intro q hq f ξ hf
  let g (h x : ZMod q) := f x * f (x + h)
  have hg (h x : ZMod q) : |g h x| ≤ 1 := by
    change |f x * f (x + h)| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans (hf (x + h))
  simp_rw [Erdos142GraphEnergy.phase_eq]
  refine (Erdos142GraphEnergy.sum_fourth_bound _).trans ?_
  rw [ZMod.card, show (12 : ℕ) = 3 + 9 by rfl, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  simpa only [g, add_assoc, add_comm h, mul_assoc] using
    Erdos142GraphEnergy.fixed_bound (g h) (ξ h) (hg h)
