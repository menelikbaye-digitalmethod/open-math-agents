import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R2
abbrev Z (n : ℕ) : Type := ZMod n

namespace OMA.Pars
open Finset

lemma psi_eq {p : ℕ} [NeZero p] (t : Z p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma psi_conj {p : ℕ} [NeZero p] (t : Z p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, Complex.inv_eq_conj]
  exact Circle.norm_coe _

lemma pa {p : ℕ} [NeZero p] (c : Z p → ℂ) :
    ∑ ξ : Z p, ‖∑ a, c a * ZMod.stdAddChar (a * ξ)‖ ^ 2 = (p : ℝ) * ∑ a, ‖c a‖ ^ 2 := by
  have key : ∀ ξ : Z p, ((‖∑ a, c a * ZMod.stdAddChar (a * ξ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, c a * (starRingEnd ℂ) (c b) * ZMod.stdAddChar (ξ * (a - b)) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [RingHom.map_mul, psi_conj, show ξ * (a - b) = a * ξ + -(b * ξ) by ring, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  rw [sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero]
  simp only [ZMod.card]
  rw [sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb)]; simp)
    (fun h => absurd (mem_univ a) h)]
  rw [if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- core: U2-type sum bounded by p times the largest Fourier coefficient squared -/
lemma core {p : ℕ} [NeZero p] (g : Z p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : Z p, ∑ x : Z p, ∑ a : Z p, ∑ b : Z p,
        g x * g (x + a) * g (x + b) * g (x + a + b) ≤
      (p : ℝ) * ‖∑ x : Z p, ((g x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  set F : Z p → ℂ := fun ξ => ∑ x : Z p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ) with hF
  set D : Z p → ℝ := fun a => ∑ y : Z p, g y * g (y + a) with hD
  -- S = sum of D^2
  have hS : ∑ x : Z p, ∑ a : Z p, ∑ b : Z p,
        g x * g (x + a) * g (x + b) * g (x + a + b) = ∑ a, D a ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_two, hD]
    simp only
    rw [sum_mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun b => g x * g (x + a) * g (x + b) * g (x + a + b))
      (fun y => g x * g (x + a) * (g y * g (y + a)))]
    intro b
    simp only [Equiv.coe_addLeft]
    rw [add_right_comm x b a]
    ring
  -- |F|^2 as a Fourier sum of D
  have hFD : ∀ ξ, ((‖F ξ‖ ^ 2 : ℝ) : ℂ) = ∑ a, ((D a : ℝ) : ℂ) * ZMod.stdAddChar (a * ξ) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hF]
    simp only
    rw [map_sum, sum_mul_sum, sum_comm]
    have hR : ∑ a, ((D a : ℝ) : ℂ) * ZMod.stdAddChar (a * ξ) =
        ∑ y, ∑ a, ((g y * g (y + a) : ℝ) : ℂ) * ZMod.stdAddChar (a * ξ) := by
      simp only [hD, Complex.ofReal_sum, sum_mul]
      exact sum_comm
    rw [hR]
    refine sum_congr rfl fun y _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft y)
      (fun a => ((g y * g (y + a) : ℝ) : ℂ) * ZMod.stdAddChar (a * ξ))
      (fun x => (g x : ℂ) * ZMod.stdAddChar (x * ξ) *
        (starRingEnd ℂ) ((g y : ℂ) * ZMod.stdAddChar (y * ξ)))]
    intro a
    simp only [Equiv.coe_addLeft]
    rw [RingHom.map_mul, psi_conj, Complex.conj_ofReal,
      show a * ξ = (y + a) * ξ + -(y * ξ) by ring, AddChar.map_add_eq_mul]
    push_cast
    ring
  have h4 : ∑ ξ, ‖F ξ‖ ^ 4 = (p : ℝ) * ∑ a, D a ^ 2 := by
    have := pa (p := p) (fun a => ((D a : ℝ) : ℂ))
    simp only [← hFD, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_pow] at this
    rw [← this]
    refine sum_congr rfl fun ξ _ => ?_
    ring
  have h2 : ∑ ξ, ‖F ξ‖ ^ 2 ≤ (p : ℝ) * p := by
    have := pa (p := p) (fun a => ((g a : ℝ) : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    rw [hF]
    simp only
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc ∑ a, g a ^ 2 ≤ ∑ _a : Z p, (1 : ℝ) :=
          sum_le_sum fun a _ => by
            have := hg a
            rw [abs_le] at this
            nlinarith [this.1, this.2]
      _ = p := by simp [ZMod.card]
  obtain ⟨q0, -, qb⟩ := exists_max_image (univ : Finset (Z p))
    (fun ξ => ‖F ξ‖) ⟨0, mem_univ _⟩
  refine ⟨q0, ?_⟩
  simp_rw [psi_eq]
  rw [hS]
  have h4' : ∑ ξ, ‖F ξ‖ ^ 4 ≤ ‖F q0‖ ^ 2 * ∑ ξ, ‖F ξ‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    have h1 := qb ξ (mem_univ _)
    have h0 : 0 ≤ ‖F ξ‖ := norm_nonneg _
    have : ‖F ξ‖ ^ 2 ≤ ‖F q0‖ ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith [sq_nonneg (‖F ξ‖)]
  have h5 : (p : ℝ) * ∑ a, D a ^ 2 ≤ ‖F q0‖ ^ 2 * ((p : ℝ) * p) :=
    h4 ▸ h4'.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have h6 : (p : ℝ) * ∑ a, D a ^ 2 ≤ (p : ℝ) * ((p : ℝ) * ‖F q0‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left h6 hp

end OMA.Pars

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R2.H2 := by
  intro p _ f hf g1 g2 g3 g4
  have m : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → |u * v| ≤ 1 := fun {u v} hu hv => by
    rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) hv
  have b1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => m (hf _) (hf _)
  have b2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => m (b1 _ _) (b1 _ _)
  have b3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x => m (b2 _ _ _) (b2 _ _ _)
  choose ξ hξ using fun h₁ h₂ h₃ => OMA.Pars.core (g3 h₁ h₂ h₃) (b3 h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun h₁ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h₂ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h₃ _ => ?_
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂ h₃)
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans sum_comm ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
  show g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + a) * (g3 h₁ h₂ h₃ (x + b) * g3 h₁ h₂ h₃ (x + b + a)) = _
  rw [add_right_comm x b a]
  ring
