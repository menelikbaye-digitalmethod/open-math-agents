import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R3
import Mathlib

namespace OMA.S14P
open Finset
open scoped ComplexConjugate

noncomputable def ft {p : ℕ} [Fact p.Prime] (h : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ∑ a, h a * ZMod.stdAddChar (a * ξ)

lemma ft_key {p : ℕ} [Fact p.Prime] (h : ZMod p → ℂ) (ξ : ZMod p) :
    ft h ξ * conj (ft h ξ) = ∑ a, ∑ b, h a * conj (h b) * ZMod.stdAddChar (ξ * (a - b)) := by
  rw [ft, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul (starRingEnd ℂ)]
  have e : (ZMod.stdAddChar (ξ * (a - b)) : ℂ) = ZMod.stdAddChar (a * ξ) * conj (ZMod.stdAddChar (b * ξ) : ℂ) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [e]
  ring

lemma parseval {p : ℕ} [Fact p.Prime] (h : ZMod p → ℂ) :
    ∑ ξ, ‖ft h ξ‖ ^ 2 = p * ∑ a, ‖h a‖ ^ 2 := by
  have hc : ∑ ξ, ft h ξ * conj (ft h ξ) = p * ∑ a, h a * conj (h a) := by
    simp_rw [ft_key]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero]
    simp [ZMod.card]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  exact hc

noncomputable def U2 {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ a, ∑ b, g x * g (x + a) * g (x + b) * g (x + a + b)

noncomputable def cc {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (a : ZMod p) : ℝ :=
  ∑ x, g x * g (x + a)

lemma sq_eq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖ft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) = ft (fun a => (cc g a : ℂ)) (-ξ) := by
  push_cast
  rw [← Complex.mul_conj', ft_key]
  simp only [ft, cc, Complex.conj_ofReal]
  have : ∀ a : ZMod p, ∑ b, (g a : ℂ) * (g b : ℂ) * ZMod.stdAddChar (ξ * (a - b))
      = ∑ d, (g a : ℂ) * (g (a + d) : ℂ) * ZMod.stdAddChar (d * -ξ) := by
    intro a
    rw [← Fintype.sum_equiv (Equiv.addLeft a) (fun d => (g a : ℂ) * (g (a + d) : ℂ) * ZMod.stdAddChar (d * -ξ))
      (fun b => (g a : ℂ) * (g b : ℂ) * ZMod.stdAddChar (ξ * (a - b)))]
    intro d
    simp only [Equiv.coe_addLeft]
    congr 2
    ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  rw [Finset.sum_mul]

lemma sum_cc_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) : ∑ a, cc g a ^ 2 = U2 g := by
  unfold U2 cc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addLeft x) (fun b => g x * g (x + a) * g (x + b) * g (x + a + b))
      (fun y => g x * g (x + a) * (g y * g (y + a)))]
  intro b
  simp only [Equiv.coe_addLeft]
  rw [show x + b + a = x + a + b by ring]
  ring

lemma main {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p, U2 g ≤ (p : ℝ) * ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖ft (fun x => (g x : ℂ)) ξ‖ ^ 2) Finset.univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have hform : (∑ x : ZMod p, ((g x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))) = ft (fun x => (g x : ℂ)) ξ₀ := by
    unfold ft
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [hform]
  set G := ft (fun x => (g x : ℂ)) with hG
  have h4 : ∑ ξ, (‖G ξ‖ ^ 2) ^ 2 = p * U2 g := by
    rw [← sum_cc_sq]
    have := parseval (fun a => (cc g a : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    rw [← this, ← Equiv.sum_comp (Equiv.neg (ZMod p))]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [Equiv.neg_apply]
    have e := sq_eq g (-ξ)
    rw [neg_neg] at e
    rw [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ ξ, ‖G ξ‖ ^ 2 ≤ p * p := by
    rw [hG, parseval]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc ∑ a : ZMod p, ‖(g a : ℂ)‖ ^ 2 ≤ ∑ a : ZMod p, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg a)
      _ = p := by simp [ZMod.card]
  have h3 : ∑ ξ, (‖G ξ‖ ^ 2) ^ 2 ≤ ‖G ξ₀‖ ^ 2 * ∑ ξ, ‖G ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ _
    rw [sq (‖G ξ‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ _)) (by positivity)
  have h5 : p * U2 g ≤ p * (p * ‖G ξ₀‖ ^ 2) := by
    rw [← h4]
    refine h3.trans ?_
    calc ‖G ξ₀‖ ^ 2 * ∑ ξ, ‖G ξ‖ ^ 2 ≤ ‖G ξ₀‖ ^ 2 * (p * p) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = p * (p * ‖G ξ₀‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h5 hp

end OMA.S14P

namespace OMA.S14P
lemma U2_alt {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    U2 g = ∑ a, ∑ b, ∑ x, g x * g (x + a) * g (x + b) * g (x + a + b) := by
  unfold U2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma abs_mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb
end OMA.S14P

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R3.H2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := by
    intro h₁ h₂ h₃ x
    simp only [g3, g2, g1]
    repeat' apply OMA.S14P.abs_mul_le
    all_goals exact hf _
  choose ξ hξ using fun h₁ h₂ h₃ => OMA.S14P.main (g3 h₁ h₂ h₃) (hg h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₂ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₃ _
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂ h₃)
  rw [OMA.S14P.U2_alt]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  show g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + a) * (g3 h₁ h₂ h₃ (x + b) * g3 h₁ h₂ h₃ (x + b + a)) = _
  rw [add_right_comm x b a]
  ring
