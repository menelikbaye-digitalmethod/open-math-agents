import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R3
import Mathlib

namespace OMA.S17e

open Finset

noncomputable def e (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ := ZMod.stdAddChar (N := p) t

variable {p : ℕ} [Fact p.Prime]

theorem e_add (a b : ZMod p) : e p (a + b) = e p a * e p b := AddChar.map_add_eq_mul _ _ _

theorem e_conj (a : ZMod p) : (starRingEnd ℂ) (e p a) = e p (-a) :=
  (AddChar.map_neg_eq_conj _ _).symm

theorem e_zero : e p 0 = 1 := AddChar.map_zero_eq_one _

theorem e_mul_neg (a : ZMod p) : e p a * e p (-a) = 1 := by
  rw [← e_add, add_neg_cancel, e_zero]

theorem e_norm (a : ZMod p) : ‖e p a‖ ≤ 1 := by
  have h : (e p a) * (starRingEnd ℂ) (e p a) = 1 := by rw [e_conj, e_mul_neg]
  rw [Complex.mul_conj'] at h
  have h' : ‖e p a‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (e p a)]

theorem ortho (x y : ZMod p) :
    ∑ r : ZMod p, e p (x * r) * (starRingEnd ℂ) (e p (y * r)) = if x = y then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar p)
  calc ∑ r : ZMod p, e p (x * r) * (starRingEnd ℂ) (e p (y * r))
      = ∑ r : ZMod p, (ZMod.stdAddChar (N := p) (r * (x - y)) : ℂ) := by
        refine sum_congr rfl fun r _ => ?_
        rw [e_conj, ← e_add]
        show e p _ = e p _
        congr 1
        ring
    _ = if x = y then (p : ℂ) else 0 := by
        rw [h]
        simp [sub_eq_zero, ZMod.card]

theorem wk (a : ZMod p → ℝ) (h : ZMod p) :
    ∑ r : ZMod p, (∑ x, (a x : ℂ) * e p (x * r)) *
      (starRingEnd ℂ) (∑ y, (a y : ℂ) * e p (y * r)) * e p (-(h * r))
      = p * ∑ y, ((a (y + h) * a y : ℝ) : ℂ) := by
  calc ∑ r : ZMod p, (∑ x, (a x : ℂ) * e p (x * r)) *
      (starRingEnd ℂ) (∑ y, (a y : ℂ) * e p (y * r)) * e p (-(h * r))
      = ∑ r : ZMod p, ∑ x, ∑ y, ((a x : ℂ) * (a y : ℂ)) *
          (e p (x * r) * (starRingEnd ℂ) (e p ((y + h) * r))) := by
        refine sum_congr rfl fun r _ => ?_
        rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, add_mul, e_add, map_mul, e_conj (h * r)]
        ring
    _ = ∑ x, ∑ y, ∑ r : ZMod p, ((a x : ℂ) * (a y : ℂ)) *
          (e p (x * r) * (starRingEnd ℂ) (e p ((y + h) * r))) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ((a x : ℂ) * (a y : ℂ)) * (if x = y + h then (p : ℂ) else 0) := by
        simp only [← Finset.mul_sum, ortho]
    _ = ∑ y, ∑ x, ((a x : ℂ) * (a y : ℂ)) * (if x = y + h then (p : ℂ) else 0) := Finset.sum_comm
    _ = p * ∑ y, ((a (y + h) * a y : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
        push_cast
        ring

noncomputable def G (f : ZMod p → ℝ) (u r : ZMod p) : ℂ :=
  ∑ x, ((f x * f (x + u) : ℝ) : ℂ) * e p (x * r)

noncomputable def S (ξ : ZMod p → ZMod p) (u r : ZMod p) : ℂ :=
  ∑ h, e p (-(h * r)) * e p (-(u * ξ h))

theorem P1 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    (p : ℂ) * ∑ h, G f h (ξ h) * (starRingEnd ℂ) (G f h (ξ h)) =
      ∑ u, ∑ r, G f u r * (starRingEnd ℂ) (G f u r) * S ξ u r := by
  symm
  calc ∑ u, ∑ r, G f u r * (starRingEnd ℂ) (G f u r) * S ξ u r
      = ∑ u, ∑ h, (∑ r, G f u r * (starRingEnd ℂ) (G f u r) * e p (-(h * r))) *
          e p (-(u * ξ h)) := by
        refine sum_congr rfl fun u _ => ?_
        simp only [S, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul]
        exact sum_congr rfl fun r _ => by ring
    _ = ∑ u, ∑ h, ((p : ℂ) * ∑ y, ((f (y + h) * f (y + h + u) * (f y * f (y + u)) : ℝ) : ℂ)) *
          e p (-(u * ξ h)) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun h _ => ?_
        rw [← wk (fun x => f x * f (x + u)) h]
        rfl
    _ = (p : ℂ) * ∑ h, ∑ y, ∑ u, ((f (y + h) * f (y + h + u) * (f y * f (y + u)) : ℝ) : ℂ) *
          e p (-(u * ξ h)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (p : ℂ) * ∑ h, G f h (ξ h) * (starRingEnd ℂ) (G f h (ξ h)) := by
        refine congrArg _ (sum_congr rfl fun h _ => ?_)
        simp only [G]
        rw [map_sum, Finset.sum_mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft y) (fun b => ((f y * f (y + h) : ℝ) : ℂ) * e p (y * ξ h) *
          (starRingEnd ℂ) (((f b * f (b + h) : ℝ) : ℂ) * e p (b * ξ h)))]
        refine sum_congr rfl fun u _ => ?_
        simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal, add_mul, e_add, e_conj]
        have hc := e_mul_neg (y * ξ h)
        rw [show y + u + h = y + h + u by ring]
        push_cast
        linear_combination (-((f (y + h) : ℂ) * f (y + h + u) * (f y * f (y + u)) *
          e p (-(u * ξ h)))) * hc


theorem P2 (ξ : ZMod p → ZMod p) :
    ∑ u, ∑ r, (S ξ u r * (starRingEnd ℂ) (S ξ u r)) ^ 2 = (p : ℂ) ^ 2 *
      ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℂ) := by
  have hSS : ∀ u r, S ξ u r * S ξ u r =
      ∑ a, ∑ b, e p ((-(a + b)) * r) * e p ((-(ξ a + ξ b)) * u) := by
    intro u r
    simp only [S]
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show (-(a + b)) * r = -(a * r) + -(b * r) by ring,
      show (-(ξ a + ξ b)) * u = -(u * ξ a) + -(u * ξ b) by ring, e_add, e_add]
    ring
  have hA : ∀ u r, (S ξ u r * (starRingEnd ℂ) (S ξ u r)) ^ 2 =
      ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (e p ((-(q.2.2.1 + q.2.2.2)) * r) * (starRingEnd ℂ) (e p ((-(q.1 + q.2.1)) * r))) *
        (e p ((-(ξ q.2.2.1 + ξ q.2.2.2)) * u) *
          (starRingEnd ℂ) (e p ((-(ξ q.1 + ξ q.2.1)) * u))) := by
    intro u r
    rw [show (S ξ u r * (starRingEnd ℂ) (S ξ u r)) ^ 2 =
      (S ξ u r * S ξ u r) * (starRingEnd ℂ) (S ξ u r * S ξ u r) by rw [map_mul]; ring, hSS]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by ring
  simp only [hA]
  calc ∑ u, ∑ r, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (e p ((-(q.2.2.1 + q.2.2.2)) * r) * (starRingEnd ℂ) (e p ((-(q.1 + q.2.1)) * r))) *
        (e p ((-(ξ q.2.2.1 + ξ q.2.2.2)) * u) *
          (starRingEnd ℂ) (e p ((-(ξ q.1 + ξ q.2.1)) * u)))
      = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p, ∑ u, ∑ r,
        (e p ((-(q.2.2.1 + q.2.2.2)) * r) * (starRingEnd ℂ) (e p ((-(q.1 + q.2.1)) * r))) *
        (e p ((-(ξ q.2.2.1 + ξ q.2.2.2)) * u) *
          (starRingEnd ℂ) (e p ((-(ξ q.1 + ξ q.2.1)) * u))) := by
        refine (sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (if -(q.2.2.1 + q.2.2.2) = -(q.1 + q.2.1) then (p : ℂ) else 0) *
        (if -(ξ q.2.2.1 + ξ q.2.2.2) = -(ξ q.1 + ξ q.2.1) then (p : ℂ) else 0) := by
        refine sum_congr rfl fun q _ => ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum, ortho]
    _ = _ := by
        rw [Finset.card_filter]
        push_cast
        rw [Finset.mul_sum]
        refine sum_congr rfl fun q _ => ?_
        have hn : ∀ x y : ZMod p, (-x = -y) ↔ (y = x) := fun x y => by rw [neg_inj, eq_comm]
        simp only [hn]
        split_ifs <;> simp_all <;> ring

theorem G_norm (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (u r : ZMod p) : ‖G f u r‖ ≤ p := by
  unfold G
  calc ‖∑ x, ((f x * f (x + u) : ℝ) : ℂ) * e p (x * r)‖
      ≤ ∑ x, ‖((f x * f (x + u) : ℝ) : ℂ) * e p (x * r)‖ := norm_sum_le _ _
    _ ≤ ∑ x : ZMod p, (1 : ℝ) := sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h1 := hf x
        have h2 := hf (x + u)
        have h3 := e_norm (x * r)
        calc |f x| * |f (x + u)| * ‖e p (x * r)‖ ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by ring
    _ = p := by simp [ZMod.card]

theorem G_sq (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (u : ZMod p) :
    ∑ r, ‖G f u r‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  have h := wk (fun x => f x * f (x + u)) 0
  simp only [zero_mul, neg_zero, e_zero, mul_one, add_zero] at h
  have h' : ((∑ r, ‖G f u r‖ ^ 2 : ℝ) : ℂ) =
      ((p * ∑ y, (f y * f (y + u)) * (f y * f (y + u)) : ℝ) : ℂ) := by
    push_cast
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun r _ => ?_
    rw [← Complex.mul_conj']
    simp only [G]
    push_cast
    rfl
  have h'' : ∑ r, ‖G f u r‖ ^ 2 = p * ∑ y, (f y * f (y + u)) * (f y * f (y + u)) := by
    exact_mod_cast h'
  rw [h'', sq]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc ∑ y, (f y * f (y + u)) * (f y * f (y + u)) ≤ ∑ y : ZMod p, (1 : ℝ) :=
        sum_le_sum fun y _ => by
          have h1 := hf y
          have h2 := hf (y + u)
          have h3 : |f y * f (y + u)| ≤ 1 := by
            rw [abs_mul]
            calc |f y| * |f (y + u)| ≤ 1 * 1 := by gcongr
              _ = 1 := by ring
          rw [← abs_mul_abs_self]
          calc |f y * f (y + u)| * |f y * f (y + u)| ≤ 1 * 1 := by gcongr
            _ = 1 := by ring
    _ = p := by simp [ZMod.card]

theorem cs4 {ι : Type*} (s : Finset ι) (A B : ι → ℝ) (hA : ∀ i, 0 ≤ A i) :
    (∑ i ∈ s, A i * B i) ^ 4 ≤ (∑ i ∈ s, A i) ^ 2 * (∑ i ∈ s, A i ^ 2) * (∑ i ∈ s, B i ^ 4) := by
  have h1 : (∑ i ∈ s, A i * B i) ^ 2 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, A i * B i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (A i))
      (fun i => Real.sqrt (A i) * B i)
    have e1 : ∀ i, Real.sqrt (A i) * (Real.sqrt (A i) * B i) = A i * B i := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hA i)]
    have e2 : ∀ i, Real.sqrt (A i) ^ 2 = A i := fun i => Real.sq_sqrt (hA i)
    have e3 : ∀ i, (Real.sqrt (A i) * B i) ^ 2 = A i * B i ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hA i)]
    simpa only [e1, e2, e3] using this
  have h2 : (∑ i ∈ s, A i * B i ^ 2) ^ 2 ≤ (∑ i ∈ s, A i ^ 2) * (∑ i ∈ s, B i ^ 4) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s A (fun i => B i ^ 2)
    simpa only [← pow_mul] using this
  have h0 : 0 ≤ ∑ i ∈ s, A i := sum_nonneg fun i _ => hA i
  calc (∑ i ∈ s, A i * B i) ^ 4 = ((∑ i ∈ s, A i * B i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, A i) * (∑ i ∈ s, A i * B i ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, A i) ^ 2 * (∑ i ∈ s, A i * B i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, A i) ^ 2 * ((∑ i ∈ s, A i ^ 2) * (∑ i ∈ s, B i ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

end OMA.S17e

open Finset OMA.S17e in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R3.H2 := by
  refine ⟨1 / 8 ^ 32, 128, by positivity, ?_⟩
  intro p _ f α hf hα ξ hyp
  have hψ : ∀ t : ZMod p, (ZMod.stdAddChar (N := p) t : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) := by
    intro t
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hT : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤ ∑ h, ‖G f h (ξ h)‖ ^ 2 := by
    simpa only [G, e, hψ] using hyp
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0 : 0 ≤ ∑ h, ‖G f h (ξ h)‖ ^ 2 := sum_nonneg fun h _ => sq_nonneg _
  have h1 : (p : ℝ) * ∑ h, ‖G f h (ξ h)‖ ^ 2 ≤
      ∑ q : ZMod p × ZMod p, ‖G f q.1 q.2‖ ^ 2 * ‖S ξ q.1 q.2‖ := by
    have e1 := P1 f ξ
    have e2 : (p : ℂ) * ∑ h, G f h (ξ h) * (starRingEnd ℂ) (G f h (ξ h)) =
        (((p : ℝ) * ∑ h, ‖G f h (ξ h)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      congr 1
      exact sum_congr rfl fun h _ => Complex.mul_conj' _
    rw [e2] at e1
    have e3 := congrArg norm e1
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hp.le hT0)] at e3
    rw [e3, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => (norm_sum_le _ _).trans
      (sum_le_sum fun r _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
  have h2 := cs4 univ (fun q : ZMod p × ZMod p => ‖G f q.1 q.2‖ ^ 2)
    (fun q => ‖S ξ q.1 q.2‖) (fun q => sq_nonneg _)
  have hA1 : ∑ q : ZMod p × ZMod p, ‖G f q.1 q.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
    rw [Fintype.sum_prod_type]
    calc ∑ u, ∑ r, ‖G f u r‖ ^ 2 ≤ ∑ u : ZMod p, (p : ℝ) ^ 2 :=
          sum_le_sum fun u _ => G_sq f hf u
      _ = (p : ℝ) ^ 3 := by
          simp [ZMod.card]
          ring
  have hA2 : ∑ q : ZMod p × ZMod p, (‖G f q.1 q.2‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    calc ∑ u, ∑ r, (‖G f u r‖ ^ 2) ^ 2 ≤ ∑ u : ZMod p, (p : ℝ) ^ 2 * (p : ℝ) ^ 2 :=
          sum_le_sum fun u _ => by
            calc ∑ r, (‖G f u r‖ ^ 2) ^ 2 ≤ ∑ r, (p : ℝ) ^ 2 * ‖G f u r‖ ^ 2 :=
                  sum_le_sum fun r _ => by
                    have h0 := norm_nonneg (G f u r)
                    have : ‖G f u r‖ ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ h0 (G_norm f hf u r) 2
                    nlinarith [sq_nonneg ‖G f u r‖]
              _ = (p : ℝ) ^ 2 * ∑ r, ‖G f u r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
              _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left (G_sq f hf u) (sq_nonneg _)
      _ = (p : ℝ) ^ 5 := by
          simp [ZMod.card]
          ring
  have hB : ∑ q : ZMod p × ZMod p, ‖S ξ q.1 q.2‖ ^ 4 = (p : ℝ) ^ 2 *
      ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
    have e := P2 ξ
    have e' : ((∑ q : ZMod p × ZMod p, ‖S ξ q.1 q.2‖ ^ 4 : ℝ) : ℂ) = (((p : ℝ) ^ 2 *
        ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
          q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
            ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [← e, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun r _ => ?_
      rw [Complex.mul_conj']
      ring
    exact_mod_cast e'
  have hA0 : 0 ≤ ∑ q : ZMod p × ZMod p, ‖G f q.1 q.2‖ ^ 2 := sum_nonneg fun q _ => sq_nonneg _
  have hA20 : 0 ≤ ∑ q : ZMod p × ZMod p, (‖G f q.1 q.2‖ ^ 2) ^ 2 :=
    sum_nonneg fun q _ => sq_nonneg _
  have h3 : ((p : ℝ) * ∑ h, ‖G f h (ξ h)‖ ^ 2) ^ 4 ≤ ((p : ℝ) ^ 3) ^ 2 * (p : ℝ) ^ 5 *
      ((p : ℝ) ^ 2 * ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) := by
    refine (pow_le_pow_left₀ (mul_nonneg hp.le hT0) h1 4).trans (h2.trans ?_)
    rw [hB]
    have hE : (0 : ℝ) ≤ (p : ℝ) ^ 2 * ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hE
    exact mul_le_mul (pow_le_pow_left₀ hA0 hA1 2) hA2 hA20 (by positivity)
  have h4 : ((p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8)) ^ 4 ≤
      ((p : ℝ) * ∑ h, ‖G f h (ξ h)‖ ^ 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT hp.le) 4
  have h5 : (p : ℝ) ^ 13 * (1 / 8 ^ 32 * α ^ 128 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 13 *
      ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
    calc (p : ℝ) ^ 13 * (1 / 8 ^ 32 * α ^ 128 * (p : ℝ) ^ 3)
        = ((p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8)) ^ 4 := by ring
      _ ≤ _ := h4.trans h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 (by positivity)
