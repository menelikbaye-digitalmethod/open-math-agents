import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.S14E
open Finset
open scoped ComplexConjugate

noncomputable def e {p : ℕ} [Fact p.Prime] (t : ZMod p) : ℂ := ZMod.stdAddChar t

lemma e_eq {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = e t := by
  unfold e
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma e_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) : e (a + b) = e a * e b := by
  unfold e
  exact AddChar.map_add_eq_mul _ _ _

lemma e_conj {p : ℕ} [Fact p.Prime] (a : ZMod p) : conj (e a) = e (-a) := by
  unfold e
  rw [AddChar.map_neg_eq_conj]

lemma e_mul_conj {p : ℕ} [Fact p.Prime] (a b : ZMod p) : e a * conj (e b) = e (a - b) := by
  rw [e_conj, ← e_add, sub_eq_add_neg]

lemma e_sum {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    ∑ u : ZMod p, e (u * b) = if b = 0 then (p : ℂ) else 0 := by
  unfold e
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card]

lemma nsq_sum {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (c : ι → ℝ) (t : ι → ZMod p) :
    ((‖∑ i, (c i : ℂ) * e (t i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, (c i : ℂ) * (c j : ℂ) * e (t i - t j) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← e_mul_conj]
  ring

lemma nsq_sum1 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (t : ι → ZMod p) :
    ((‖∑ i, e (t i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, e (t i - t j) := by
  have := nsq_sum (fun _ : ι => (1 : ℝ)) t
  simpa using this

lemma ccs {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ι → ℂ) (M : ℝ) (ha : ∀ i, |a i| ≤ M) :
    ‖∑ i, (a i : ℂ) * b i‖ ^ 2 ≤ M ^ 2 * (Fintype.card ι) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, (a i : ℂ) * b i‖ ≤ ∑ i, |a i| * ‖b i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖b i‖)
  have h3 : ∑ i, |a i| ^ 2 ≤ M ^ 2 * Fintype.card ι := by
    calc ∑ i, |a i| ^ 2 ≤ ∑ _i : ι, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ = M ^ 2 * Fintype.card ι := by simp [mul_comm]
  calc ‖∑ i, (a i : ℂ) * b i‖ ^ 2 ≤ (∑ i, |a i| * ‖b i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, |a i| ^ 2) * ∑ i, ‖b i‖ ^ 2 := h2
    _ ≤ M ^ 2 * Fintype.card ι * ∑ i, ‖b i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma shiftC {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℂ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma shiftR {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℝ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma abs_mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

set_option maxHeartbeats 1000000 in
lemma energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- (A)
  have hA : ((∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ∑ x : ZMod p, ((f x * f (x + u) : ℝ) : ℂ) *
          ∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u)) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ h : ZMod p, ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 : ℝ) : ℂ)
        = ∑ x : ZMod p, ∑ u : ZMod p, ((f x * f (x + u) : ℝ) : ℂ) *
            (((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))) := by
      intro h
      rw [nsq_sum (fun x => f x * f (x + h)) (fun x => x * ξ h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shiftC x]
      refine Finset.sum_congr rfl fun u _ => ?_
      have e1 : x * ξ h - (x + u) * ξ h = ξ h * (-u) := by ring
      rw [e1, add_right_comm x u h]
      push_cast
      ring
    simp_rw [h1, Finset.mul_sum]
    exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm)
  -- (B)
  have hB : ∀ u : ZMod p, ((∑ x : ZMod p, ‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 : ℝ) : ℂ)
      = ∑ s : ZMod p, ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
          ∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u)) := by
    intro u
    rw [Complex.ofReal_sum]
    have h1 : ∀ x : ZMod p, ((‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 : ℝ) : ℂ)
        = ∑ h : ZMod p, ∑ h' : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) *
            ((f (x + h') * f (x + h' + u) : ℝ) : ℂ) * e ((ξ h - ξ h') * (-u)) := by
      intro x
      rw [nsq_sum (fun h => f (x + h) * f (x + h + u)) (fun h => ξ h * (-u))]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
      have e1 : ξ h * (-u) - ξ h' * (-u) = (ξ h - ξ h') * (-u) := by ring
      rw [e1]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ h : ZMod p, (∑ x : ZMod p, ∑ h' : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) *
            ((f (x + h') * f (x + h' + u) : ℝ) : ℂ) * e ((ξ h - ξ h') * (-u)))
        = ∑ s : ZMod p, ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
            e ((ξ h - ξ (h + s)) * (-u)) := by
      intro h
      rw [Finset.sum_comm, shiftC h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => ?_)
      simp only [Equiv.coe_addRight]
      have e2 : x + (h + s) = x + h + s := by ring
      rw [e2]
      push_cast
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  -- (D)
  have hD : ∀ s : ZMod p, (∑ u : ZMod p, ‖∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u))‖ ^ 2)
      = ∑ h : ZMod p, ∑ h' : ZMod p,
          (p : ℝ) * (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
    intro s
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [nsq_sum1]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have e1 : ∀ u : ZMod p, (ξ h - ξ (h + s)) * (-u) - (ξ h' - ξ (h' + s)) * (-u)
        = u * ((ξ h' - ξ (h' + s)) - (ξ h - ξ (h + s))) := by
      intro u
      ring
    simp_rw [e1]
    rw [e_sum]
    by_cases hc : ξ h - ξ (h + s) = ξ h' - ξ (h' + s)
    · simp [hc]
    · have hne : (ξ h' - ξ (h' + s)) - (ξ h - ξ (h + s)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      simp [hc, hne]
  -- real inequalities
  set W : ℝ := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 with hW
  set W2 : ℝ := ∑ u : ZMod p, ∑ x : ZMod p,
    ‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 with hW2
  set W3 : ℝ := ∑ s : ZMod p, ∑ u : ZMod p, ‖∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u))‖ ^ 2 with hW3
  have i1 : W ^ 2 ≤ (p : ℝ) ^ 2 * W2 := by
    have c1 := ccs (fun q : ZMod p × ZMod p => f q.2 * f (q.2 + q.1))
      (fun q => ∑ h : ZMod p, ((f (q.2 + h) * f (q.2 + h + q.1) : ℝ) : ℂ) * e (ξ h * (-q.1))) 1
      (fun q => abs_mul_le (hf _) (hf _))
    simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul] at c1
    rw [← hA, Complex.norm_real, Real.norm_eq_abs, sq_abs] at c1
    calc W ^ 2 ≤ 1 ^ 2 * ((p : ℝ) * p) * W2 := c1
      _ = (p : ℝ) ^ 2 * W2 := by ring
  have hcc : ∀ u s : ZMod p, |∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u))| ≤ (p : ℝ) := by
    intro u s
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z : ZMod p, |(f z * f (z + u)) * (f (z + s) * f (z + s + u))| ≤ ∑ _z : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => abs_mul_le (abs_mul_le (hf _) (hf _)) (abs_mul_le (hf _) (hf _))
      _ = p := by simp [ZMod.card]
  have i2 : W2 ^ 2 ≤ (p : ℝ) ^ 4 * W3 := by
    have hW2c : ((W2 : ℝ) : ℂ) = ∑ u : ZMod p, ∑ s : ZMod p,
        ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
          ∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u)) := by
      rw [hW2, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun u _ => hB u
    have c2 := ccs (fun q : ZMod p × ZMod p => ∑ z : ZMod p, (f z * f (z + q.1)) * (f (z + q.2) * f (z + q.2 + q.1)))
      (fun q => ∑ h : ZMod p, e ((ξ h - ξ (h + q.2)) * (-q.1))) (p : ℝ) (fun q => hcc q.1 q.2)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul] at c2
    rw [← hW2c, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_comm] at c2
    calc W2 ^ 2 ≤ (p : ℝ) ^ 2 * ((p : ℝ) * p) * W3 := c2
      _ = (p : ℝ) ^ 4 * W3 := by ring
  have i3 : W3 = (p : ℝ) * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
    rw [hW3]
    simp_rw [hD, ← Finset.mul_sum]
  calc W ^ 4 = (W ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * W2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) i1 2
    _ = (p : ℝ) ^ 4 * W2 ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * W3) := mul_le_mul_of_nonneg_left i2 (pow_nonneg hp.le 4)
    _ = _ := by rw [i3]; ring

lemma rotR {Y : Type} [Fintype Y] (g : Y → Y → Y → ℝ) :
    ∑ c, ∑ a, ∑ b, g c a b = ∑ a, ∑ b, ∑ c, g c a b :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma count_eq {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)
      = ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  have hb : ∀ a c d : ZMod p, (∑ b : ZMod p, (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = if ξ a + ξ (c + d - a) = ξ c + ξ d then 1 else 0 := by
    intro a c d
    rw [Finset.sum_eq_single (c + d - a)]
    · have e1 : a + (c + d - a) = c + d := by ring
      simp [e1]
    · intro b _ hb
      have hne : ¬ (a + b = c + d) := fun h => hb (by rw [← h]; ring)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ a : ZMod p, (∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
        (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = ∑ c : ZMod p, ∑ s : ZMod p, (if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0) := by
    intro a
    rw [rotR]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [hb]
    rw [shiftR a]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : c + (a + s) - a = c + s := by ring
    rw [e2]
    exact if_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ rfl rfl
  simp_rw [h1]
  exact (rotR (fun s a c => if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0)).symm

lemma final {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ) (hf : ∀ x, |f x| ≤ 1) (hα : 0 < α)
    (ξ : ZMod p → ZMod p)
    (hW : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) :
    1 / 8 ^ 32 * α ^ 128 * (p : ℝ) ^ 3 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp_rw [e_eq] at hW
  rw [count_eq]
  have hE := energy f hf ξ
  have h1 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le 3) (pow_nonneg (div_nonneg (pow_nonneg hα.le 4) (by norm_num)) 8)) hW 4
  have h2 := h1.trans hE
  have h3 : (p : ℝ) ^ 9 * (1 / 8 ^ 32 * α ^ 128 * (p : ℝ) ^ 3) = ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ^ 4 := by ring
  rw [← h3] at h2
  exact le_of_mul_le_mul_left h2 (pow_pos hp 9)
end OMA.S14E

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R1_H2_R1.H1 := by
  refine ⟨1 / 8 ^ 32, 128, by norm_num, ?_⟩
  intro p _ f α hf hα ξ hW
  exact OMA.S14E.final f α hf hα ξ hW
