import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up77645_H1

open Finset
open scoped BigOperators Classical

private noncomputable def e (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))

private lemma e_zero (p : ℕ) [Fact p.Prime] : e p 0 = 1 := by
  simp [e]

private lemma e_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a + b) = e p a * e p b := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval.symm
  unfold e
  rw [← Complex.exp_add]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
        (((a.val + b.val) / p : ℕ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
    have hq : ((((a.val + b.val) / p : ℕ) : ℤ) : ℂ) = (((a.val + b.val) / p : ℕ) : ℂ) :=
      Int.cast_natCast ((a.val + b.val) / p)
    rw [h1, hcast, hq]
    field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_e {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖e p a‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma e_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    e p (-a) = starRingEnd ℂ (e p a) := by
  have h1 : e p a * e p (-a) = 1 := by
    rw [← e_add, add_neg_cancel, e_zero]
  have h2 : e p a * starRingEnd ℂ (e p a) = 1 := by
    rw [← ofReal_norm_sq, norm_e, one_pow, Complex.ofReal_one]
  have hne : e p a ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma e_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a - b) = e p a * starRingEnd ℂ (e p b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : e p a ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun hz => ha ((ZMod.val_eq_zero a).mp hz)
  have ha_lt : a.val < p := ZMod.val_lt a
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
  have hdiv : (a.val : ℂ) / (p : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hmul
  have hre : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_intCast]
    exact hdiv
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hre, div_lt_one hp_pos]
    exact_mod_cast ha_lt
  have hgt0 : (0 : ℝ) < (n : ℝ) := by
    rw [← hre]
    have ha_r : (0 : ℝ) < (a.val : ℝ) := by exact_mod_cast ha_pos
    exact div_pos ha_r hp_pos
  have h1 : (0 : ℤ) < n := by exact_mod_cast hgt0
  have h2 : n < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_e {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ x : ZMod p, e p (x * c) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [e_zero, ZMod.card]
  · rw [if_neg hc]
    have hshift : e p c * ∑ x : ZMod p, e p (x * c) = ∑ x : ZMod p, e p (x * c) := by
      rw [Finset.mul_sum]
      have h1 : ∑ x : ZMod p, e p c * e p (x * c) = ∑ x : ZMod p, e p ((x + 1) * c) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← e_add]
        congr 1
        ring
      rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => e p (x * c))
    have hsub : (e p c - 1) * ∑ x : ZMod p, e p (x * c) = 0 := by
      linear_combination hshift
    have hne : e p c - 1 ≠ 0 := sub_ne_zero.mpr (e_ne_one hc)
    exact (mul_eq_zero.mp hsub).resolve_left hne


private lemma ofReal_norm_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ((‖∑ i ∈ s, g i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, g i * starRingEnd ℂ (g j) := by
  rw [ofReal_norm_sq, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]


theorem solution_aux : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1.H1 := by
  intro p _ ξ
  have hp_pr : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hp_pos2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  let S : ZMod p → ZMod p → ℂ := fun r s => ∑ h : ZMod p, e p (r * h + s * ξ h)
  let E_fin := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)
  -- 1. Fourth moment: ∑ r, ∑ s, ‖S r s‖^4 = p^2 * E
  have hM4 : ∑ r : ZMod p, ∑ s : ZMod p, (‖S r s‖ ^ 2) ^ 2 = (p : ℝ) ^ 2 * (E_fin.card : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hsq_sq : ∀ r s : ZMod p,
        ((‖S r s‖ : ℂ) ^ 2) ^ 2 =
        ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
          e p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
            e p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) := by
      intro r s
      rw [sq, ← Complex.ofReal_pow, ofReal_norm_sum_sq]
      rw [Finset.sum_mul]
      have h1 :
          ∑ h₁ : ZMod p, (∑ h₃ : ZMod p, e p (r * h₁ + s * ξ h₁) * starRingEnd ℂ (e p (r * h₃ + s * ξ h₃))) *
            (∑ h₂ : ZMod p, ∑ h₄ : ZMod p, e p (r * h₂ + s * ξ h₂) * starRingEnd ℂ (e p (r * h₄ + s * ξ h₄))) =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            e p (r * (h₁ + h₂ - h₃ - h₄)) * e p (s * (ξ h₁ + ξ h₂ - ξ h₃ - ξ h₄)) := by
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_mul]
        trans ∑ h₃ : ZMod p, ∑ h₂ : ZMod p, ∑ h₄ : ZMod p,
            e p (r * (h₁ + h₂ - h₃ - h₄)) * e p (s * (ξ h₁ + ξ h₂ - ξ h₃ - ξ h₄))
        · apply Finset.sum_congr rfl; intro h₃ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h₂ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h₄ _
          rw [← e_sub, ← e_sub, ← e_add, ← e_add]
          congr 1; ring
        · rw [Finset.sum_comm]
      rw [h1]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro h₁ _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro h₂ _
      rw [Fintype.sum_prod_type]
    simp_rw [hsq_sq]
    rw [Finset.sum_comm]
    trans ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (∑ r : ZMod p, e p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
          (∑ s : ZMod p, e p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)))
    · trans ∑ s : ZMod p, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
          (∑ r : ZMod p, e p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
            e p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2))
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [← Finset.mul_sum]
    simp_rw [sum_e]
    have hcardE : (E_fin.card : ℂ) =
        ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
          if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 then (1 : ℂ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp
    rw [hcardE, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    have h1 : (q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0) ↔ (q.1 + q.2.1 = q.2.2.1 + q.2.2.2) := by
      constructor <;> intro h <;> linear_combination h
    have h2 : (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0) ↔ (ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2) := by
      constructor <;> intro h <;> linear_combination h
    by_cases ha : q.1 + q.2.1 = q.2.2.1 + q.2.2.2
    · by_cases hb : ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2
      · simp [h1.mpr ha, h2.mpr hb, ha, hb, sq]
      · have hb' : ¬ ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0 := fun x => hb (h2.mp x)
        simp [h1.mpr ha, hb', ha, hb]
    · have ha' : ¬ q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 := fun x => ha (h1.mp x)
      simp [ha', ha]
  -- 2. Second moment: ∑ r, ∑ s, ‖S r s‖^2 = p^3
  have hM2 : ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 2 = (p : ℝ) ^ 3 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hsq : ∀ r s : ZMod p,
        (‖S r s‖ : ℂ) ^ 2 =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, e p (r * (h₁ - h₂)) * e p (s * (ξ h₁ - ξ h₂)) := by
      intro r s
      rw [← Complex.ofReal_pow, ofReal_norm_sum_sq]
      apply Finset.sum_congr rfl; intro h₁ _
      apply Finset.sum_congr rfl; intro h₂ _
      rw [← e_sub, ← e_add]
      congr 1; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    trans ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (∑ r : ZMod p, e p (r * (h₁ - h₂))) * (∑ s : ZMod p, e p (s * (ξ h₁ - ξ h₂)))
    · trans ∑ s : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (∑ r : ZMod p, e p (r * (h₁ - h₂))) * e p (s * (ξ h₁ - ξ h₂))
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₂ _
        rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₂ _
        rw [← Finset.mul_sum]
    simp_rw [sum_e]
    have hinner : ∀ h₁ : ZMod p,
        (∑ h₂ : ZMod p, (if h₁ - h₂ = 0 then (p : ℂ) else 0) * (if ξ h₁ - ξ h₂ = 0 then (p : ℂ) else 0)) =
          (p : ℂ) ^ 2 := by
      intro h₁
      rw [Finset.sum_eq_single h₁]
      · simp [sq]
      · intro h₂ _ hne
        have : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    simp [ZMod.card]; ring
  -- 3. Slice s = 0
  have hS0 : ∀ r : ZMod p, ‖S r 0‖ ^ 2 = if r = 0 then (p : ℝ) ^ 2 else 0 := by
    intro r
    have hSr : S r 0 = if r = 0 then (p : ℂ) else 0 := by
      dsimp only [S]
      have h1 : ∀ h : ZMod p, e p (r * h + 0 * ξ h) = e p (h * r) := by
        intro h; congr 1; ring
      simp_rw [h1]
      exact sum_e r
    rw [hSr]
    split_ifs <;> simp [abs_of_pos hp_pos]
  have hM4_s0 : ∑ r : ZMod p, (‖S r 0‖ ^ 2) ^ 2 = (p : ℝ) ^ 4 := by
    simp_rw [hS0]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp; ring
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- 4. Split s = 0 vs s ≠ 0 and pick maximizer
  let F : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun rs => rs.2 ≠ 0)
  have hF_ne : F.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero⟩⟩
  have hF4 : ∑ rs ∈ F, (‖S rs.1 rs.2‖ ^ 2) ^ 2 = (p : ℝ) ^ 2 * (E_fin.card : ℝ) - (p : ℝ) ^ 4 := by
    have hsplit : (∑ rs : ZMod p × ZMod p, (‖S rs.1 rs.2‖ ^ 2) ^ 2) =
        (∑ r : ZMod p, (‖S r 0‖ ^ 2) ^ 2) + ∑ rs ∈ F, (‖S rs.1 rs.2‖ ^ 2) ^ 2 := by
      have hcomp : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun rs => rs.2 = 0) ∪ F = Finset.univ := by
        ext rs; simp [F]; tauto
      have hdisj : Disjoint ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun rs => rs.2 = 0)) F := by
        rw [Finset.disjoint_left]; intro rs h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h0 : ∑ rs ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun rs => rs.2 = 0),
          (‖S rs.1 rs.2‖ ^ 2) ^ 2 = ∑ r : ZMod p, (‖S r 0‖ ^ 2) ^ 2 := by
        refine Finset.sum_bij (fun rs _ => rs.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · intro r _
          exact ⟨(r, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro rs hrs
          rw [(Finset.mem_filter.mp hrs).2]
      rw [← hcomp, Finset.sum_union hdisj, h0]
    rw [Fintype.sum_prod_type, hM4, hM4_s0] at hsplit
    linarith
  have hF2 : ∑ rs ∈ F, ‖S rs.1 rs.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
    calc ∑ rs ∈ F, ‖S rs.1 rs.2‖ ^ 2
        ≤ ∑ rs : ZMod p × ZMod p, ‖S rs.1 rs.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = (p : ℝ) ^ 3 := by rw [Fintype.sum_prod_type]; exact hM2
  obtain ⟨⟨r₀, s₀⟩, hrs_mem, hmax⟩ := Finset.exists_max_image F (fun rs => ‖S rs.1 rs.2‖ ^ 2) hF_ne
  refine ⟨r₀, s₀, (Finset.mem_filter.mp hrs_mem).2, ?_⟩
  have hbound : (p : ℝ) ^ 2 * (E_fin.card : ℝ) - (p : ℝ) ^ 4 ≤ (p : ℝ) ^ 3 * ‖S r₀ s₀‖ ^ 2 := by
    rw [← hF4]
    calc ∑ rs ∈ F, (‖S rs.1 rs.2‖ ^ 2) ^ 2
        ≤ ∑ rs ∈ F, ‖S r₀ s₀‖ ^ 2 * ‖S rs.1 rs.2‖ ^ 2 := by
          apply Finset.sum_le_sum; intro rs hrs
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax rs hrs) (sq_nonneg _)
      _ = ‖S r₀ s₀‖ ^ 2 * ∑ rs ∈ F, ‖S rs.1 rs.2‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖S r₀ s₀‖ ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hF2 (sq_nonneg _)
      _ = (p : ℝ) ^ 3 * ‖S r₀ s₀‖ ^ 2 := mul_comm _ _
  have hmul : (p : ℝ) ^ 2 * ((E_fin.card : ℝ) - (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ‖S r₀ s₀‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul hp_pos2

end OMA.Proof_Erdos142_Up77645_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1.H1 :=
  OMA.Proof_Erdos142_Up77645_H1.solution_aux
