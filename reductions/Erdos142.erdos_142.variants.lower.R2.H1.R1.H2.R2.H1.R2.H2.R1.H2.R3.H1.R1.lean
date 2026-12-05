import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3
import Mathlib

/-! # Degree-sensitive extraction from a set and its shift intersections

For every modular three-term progression, charge one third of the sum of
the cubes of its three vertex weights. Rounding the resulting fractional
selection gives an independent subset controlled by each point's own
degree. This closes every whole-set or fixed-derivative case in which the
degree sum meets the explicit threshold. For the remaining sets, the
second moment of positive shift intersections distinguishes the two
residual questions. Above the pair-count threshold a dense shift exists.

The degree-sequence approach is classical. See Yair Caro and Zsolt Tuza,
“Improved lower bounds on k-independence”, Journal of Graph Theory 15 (1991).
The finite rounding proof and the application here are written for this step.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1

open Finset Erdos142

/-- Degree-deficient pools when the shift second moment is below the pair-count threshold. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
      (A.filter (fun x => x % 12 = r.val)).card * A.card →
    40 * N < A.card ^ 2 →
    (∀ d ∈ Finset.Icc 1 N,
      A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 →
      4 * (A.filter (fun a => a + d ∈ A)).card <
        (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
            p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card) →
    (∀ d ∈ Finset.range (N+1),
      let U := A.filter (fun x => x+d ∈ A)
      let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
      (N:ℝ)*(∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
    4*N*(∑ d ∈ Finset.Icc 1 N, (A.filter fun x => x+d ∈ A).card^2)^2 ≤ A.card^3*(A.card.choose 2)^2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L * N * B.card ^ 3

/-- Degree-deficient pools with a high shift second moment and a dense positive derivative. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
      (A.filter (fun x => x % 12 = r.val)).card * A.card →
    40 * N < A.card ^ 2 →
    (∀ d ∈ Finset.Icc 1 N,
      A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 →
      4 * (A.filter (fun a => a + d ∈ A)).card <
        (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
            p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card) →
    (∀ d ∈ Finset.range (N+1),
      let U := A.filter (fun x => x+d ∈ A)
      let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
      (N:ℝ)*(∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
    A.card^3*(A.card.choose 2)^2 < 4*N*(∑ d ∈ Finset.Icc 1 N, (A.filter fun x => x+d ∈ A).card^2)^2 →
    (∃ d ∈ Finset.Icc 1 N, A.card^3 ≤ 4*N*(A.filter fun x => x+d ∈ A).card^2) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L * N * B.card ^ 3

namespace ProgressionDegrees

private lemma mix_point (w : ℕ → ℝ) (i v : ℕ) :
    w v = (1 - w i) * Function.update w i 0 v + w i * Function.update w i 1 v := by
  by_cases h : v = i
  · simp [h]
  · simp [Function.update, h]
    ring

private lemma mix_triple (w : ℕ → ℝ) (i a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    w a * w b * w c =
      (1 - w i) * (Function.update w i 0 a * Function.update w i 0 b * Function.update w i 0 c) +
      w i * (Function.update w i 1 a * Function.update w i 1 b * Function.update w i 1 c) := by
  by_cases ha : a = i
  · subst i
    simp [Function.update, Ne.symm hab, Ne.symm hac, mul_assoc]
  by_cases hb : b = i
  · subst i
    simp [Function.update, hab, Ne.symm hbc]
    ring
  by_cases hc : c = i
  · subst i
    simp [Function.update, hac, hbc]
    ring
  simp [Function.update, ha, hb, hc]
  ring

section Rounding

variable (reward : Finset ℕ → Finset (ℕ × ℕ) → (ℕ → ℝ) → ℝ)
variable (formula : ∀ U E w, reward U E w =
  (∑ v ∈ U, w v) - ∑ e ∈ E, w e.1 * w (e.1 + e.2) * w (e.1 + 2 * e.2))
include formula

private lemma reward_mix (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ e ∈ E, 0 < e.2) (w : ℕ → ℝ) (i : ℕ) :
    reward U E w = (1 - w i) * reward U E (Function.update w i 0) +
      w i * reward U E (Function.update w i 1) := by
  simp only [formula, mul_sub, mul_sum]
  have hV := Finset.sum_congr (s₁ := U) (s₂ := U) rfl
    (fun v _ => mix_point w i v)
  have hE := Finset.sum_congr (s₁ := E) (s₂ := E) rfl
    (fun e h => mix_triple w i e.1 (e.1 + e.2) (e.1 + 2 * e.2)
      (by have := he e h; omega) (by have := he e h; omega) (by have := he e h; omega))
  simp only [sum_add_distrib] at hV hE
  linarith only [hV,hE]

private lemma round_vertex (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ e ∈ E, 0 < e.2) (w : ℕ → ℝ) (i : ℕ) (h0 : 0 ≤ w i) (h1 : w i ≤ 1) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ reward U E w ≤ reward U E (Function.update w i b) := by
  let a := reward U E (Function.update w i 0)
  let b := reward U E (Function.update w i 1)
  have hm : reward U E w = (1-w i)*a + w i*b := reward_mix reward formula U E he w i
  by_cases h : a ≤ b
  · refine ⟨1, Or.inr rfl, ?_⟩
    change reward U E w ≤ b
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · refine ⟨0, Or.inl rfl, ?_⟩
    change reward U E w ≤ a
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_of_not_ge h))]

private lemma round_all (U : Finset ℕ) (E : Finset (ℕ × ℕ)) (he : ∀ e ∈ E, 0 < e.2)
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    ∃ z : ℕ → ℝ, (∀ x ∈ S, z x = 0 ∨ z x = 1) ∧ (∀ x ∉ S, z x = w x) ∧
      reward U E w ≤ reward U E z := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨w, by simp, by simp, le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb,hR⟩ := round_vertex reward formula U E he w i (hw i).1 (hw i).2
    let y := Function.update w i b
    have hy (x : ℕ) : 0 ≤ y x ∧ y x ≤ 1 := by
      by_cases h : x = i
      · subst x; rcases hb with rfl | rfl <;> simp [y]
      · simpa [y, Function.update, h] using hw x
    obtain ⟨z,hz,hout,hR'⟩ := ih y hy
    refine ⟨z, ?_, ?_, hR.trans hR'⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | hx
      · subst x
        rw [hout i hi]
        simpa [y] using hb
      · exact hz x hx
    · intro x hx
      have hxi : x ≠ i := by intro h; subst x; simp at hx
      have hxS : x ∉ S := by intro h; exact hx (Finset.mem_insert_of_mem h)
      simp [hout x hxS, y, hxi]

/-- Rounding individual probabilities leaves a set with at least its initial
reward and with no surviving triple. -/
theorem weighted_cut (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ e ∈ E, 0 < e.2 ∧ e.1 ∈ U ∧ e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U)
    (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    ∃ B ⊆ U, (∀ e ∈ E, e.1 ∈ B → e.1 + e.2 ∈ B → e.1 + 2*e.2 ∉ B) ∧
      reward U E w ≤ B.card := by
  classical
  obtain ⟨z,hz,-,hle⟩ := round_all reward formula U E (fun e h => (he e h).1) U w hw
  let W := U.filter (fun x => z x = 1)
  let bad := E.filter (fun e => e.1 ∈ W ∧ e.1 + e.2 ∈ W ∧ e.1 + 2*e.2 ∈ W)
  let B := W \ bad.image Prod.fst
  have wsub : W ⊆ U := filter_subset _ _
  have bsub : B ⊆ W := sdiff_subset
  refine ⟨B, bsub.trans wsub, ?_, hle.trans ?_⟩
  · intro e hE hx hy hc
    have hbad : e ∈ bad := mem_filter.mpr ⟨hE, bsub hx, bsub hy, bsub hc⟩
    exact (mem_sdiff.mp hx).2 (mem_image_of_mem Prod.fst hbad)
  · have zw (x : ℕ) (hx : x ∈ U) : z x = if x ∈ W then 1 else 0 := by
      rcases hz x hx with h | h <;> simp [W, hx, h]
    have count (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
        (∑ i ∈ s, if P i then (1:ℝ) else 0) = ((s.filter P).card : ℝ) := by
      simp
    have hv : (∑ x ∈ U, z x) = (W.card:ℝ) := by
      calc
        _ = ∑ x ∈ U, if z x = 1 then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro x hx
          rcases hz x hx with h | h <;> simp [h]
        _ = _ := count U _
    have hprod : (∑ e ∈ E, z e.1 * z (e.1+e.2) * z (e.1+2*e.2)) = (bad.card:ℝ) := by
      calc
        _ = ∑ e ∈ E, if e.1 ∈ W ∧ e.1+e.2 ∈ W ∧ e.1+2*e.2 ∈ W then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro e hE
          obtain ⟨_,ha,hb,hc⟩ := he e hE
          rw [zw _ ha, zw _ hb, zw _ hc]
          split_ifs <;> simp_all
        _ = _ := by simp [bad]
    have hc : W.card ≤ B.card + bad.card := calc
      _ ≤ B.card + (bad.image Prod.fst).card := card_le_card_sdiff_add_card
      _ ≤ _ := Nat.add_le_add_left card_image_le _
    have hcast : (W.card:ℝ) ≤ B.card + (bad.card:ℝ) := by exact_mod_cast hc
    rw [formula, hv, hprod]
    linarith

end Rounding

private lemma vertex_sum (U : Finset ℕ) (a b c : ℕ) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : ℕ → ℝ) :
    (∑ v ∈ U, if v = a ∨ v = b ∨ v = c then g v else 0) = g a + g b + g c := by
  classical
  have splitTerm (v : ℕ) : (if v = a ∨ v = b ∨ v = c then g v else 0) =
      (if v = a then g v else 0) + (if v = b then g v else 0) +
        (if v = c then g v else 0) := by
    by_cases h : v = a
    · subst v; simp [hab,hac]
    by_cases h' : v = b
    · subst v; simp [h,hbc]
    by_cases h'' : v = c
    · subst v; simp [Ne.symm hac, Ne.symm hbc]
    · simp [h,h',h'']
  simp_rw [splitTerm, sum_add_distrib]
  simp [ha,hb,hc]

private lemma incidence_sum (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ e ∈ E, 0 < e.2 ∧ e.1 ∈ U ∧ e.1+e.2 ∈ U ∧ e.1+2*e.2 ∈ U)
    (g : ℕ → ℝ) :
    (∑ v ∈ U, ((E.filter (fun e => v = e.1 ∨ v = e.1+e.2 ∨ v = e.1+2*e.2)).card:ℝ) * g v) =
      ∑ e ∈ E, (g e.1 + g (e.1+e.2) + g (e.1+2*e.2)) := by
  classical
  calc
    _ = ∑ v ∈ U, ∑ e ∈ E, if v=e.1 ∨ v=e.1+e.2 ∨ v=e.1+2*e.2 then g v else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e hE
      obtain ⟨ht,ha,hb,hc⟩ := he e hE
      exact vertex_sum U _ _ _ ha hb hc (by omega) (by omega) (by omega) g

private lemma triple_amgm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a*b*c) ≤ a^3 + b^3 + c^3 := by
  have hs : 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2) := by positivity
  nlinarith only [hs]

/-- A degree-sequence bound for a three-uniform progression hypergraph.
At degree zero the reciprocal square root is taken to be one. -/
theorem degree_mass_independent (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ e ∈ E, 0 < e.2 ∧ e.1 ∈ U ∧ e.1 + e.2 ∈ U ∧ e.1 + 2 * e.2 ∈ U) :
    ∃ B ⊆ U, (∀ e ∈ E, e.1 ∈ B → e.1 + e.2 ∈ B → e.1 + 2 * e.2 ∉ B) ∧
      2 * (∑ v ∈ U, (Real.sqrt (max 1 (E.filter (fun e => v = e.1 ∨ v = e.1+e.2 ∨ v = e.1+2*e.2)).card : ℕ))⁻¹) ≤ 3 * (B.card : ℝ) := by
  classical
  let degree (v : ℕ) : ℕ := (E.filter (fun e => v = e.1 ∨ v = e.1+e.2 ∨ v = e.1+2*e.2)).card
  let w (v : ℕ) : ℝ := (Real.sqrt (max 1 (degree v) : ℕ))⁻¹
  have den (v : ℕ) : 1 ≤ Real.sqrt (max 1 (degree v) : ℕ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast le_max_left 1 (degree v)
  have hw (v : ℕ) : 0 ≤ w v ∧ w v ≤ 1 := by
    exact ⟨inv_nonneg.mpr (le_trans zero_le_one (den v)), inv_le_one_of_one_le₀ (den v)⟩
  have cube (v : ℕ) : (degree v:ℝ) * (w v)^3 ≤ w v := by
    let z := Real.sqrt (max 1 (degree v) : ℕ)
    have hz : 0 < z := lt_of_lt_of_le zero_lt_one (den v)
    have hh : (degree v:ℝ) ≤ z^2 := by
      dsimp [z]; rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast le_max_right 1 (degree v)
    change (degree v:ℝ) * z⁻¹ ^ 3 ≤ z⁻¹
    calc
      _ ≤ z^2 * z⁻¹ ^ 3 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by field_simp
  let score (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (p : ℕ → ℝ) :=
    (∑ v ∈ S, p v) - ∑ e ∈ T, p e.1 * p (e.1+e.2) * p (e.1+2*e.2)
  obtain ⟨B,hBU,hfree,hbound⟩ := weighted_cut score (fun _ _ _ => rfl) U E he w hw
  refine ⟨B,hBU,hfree, ?_⟩
  have hAM : 3*(∑ e ∈ E, w e.1*w (e.1+e.2)*w (e.1+2*e.2)) ≤ ∑ v ∈ U, w v := calc
    _ = ∑ e ∈ E, 3*(w e.1*w (e.1+e.2)*w (e.1+2*e.2)) := mul_sum ..
    _ ≤ ∑ e ∈ E, (w e.1^3+w (e.1+e.2)^3+w (e.1+2*e.2)^3) := by
      apply sum_le_sum
      intro e _
      exact triple_amgm _ _ _ (hw _).1 (hw _).1 (hw _).1
    _ = ∑ v ∈ U, (degree v:ℝ) * (w v)^3 := (incidence_sum U E he (fun v => (w v)^3)).symm
    _ ≤ _ := sum_le_sum (fun v _ => cube v)
  change 2*(∑ v ∈ U, w v) ≤ 3*(B.card:ℝ)
  dsimp only [score] at hbound
  linarith

/-- An increasing pair determines its starting point and its positive shift. -/
theorem shift_mass_le (N : ℕ) (A : Finset ℕ) :
    (∑ d ∈ Icc 1 N, (A.filter fun x => x+d ∈ A).card) ≤ A.card.choose 2 := by
  classical
  let S := (Icc 1 N).sigma (fun d => A.filter (fun x => x+d ∈ A))
  let P := (A ×ˢ A).filter (fun u => u.1 < u.2)
  have hc : S.card ≤ P.card := by
    refine card_le_card_of_injOn (fun u : (Σ _ : ℕ, ℕ) => (u.2, u.2 + u.1)) ?_ ?_
    · rintro ⟨d,x⟩ h
      rcases mem_sigma.mp h with ⟨hd,hx⟩
      obtain ⟨hxA,hxd⟩ := mem_filter.mp hx
      have hd' : 0 < d := (mem_Icc.mp hd).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hxA,hxd⟩, by dsimp; omega⟩
    · rintro ⟨d,x⟩ _ ⟨e,y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, he⟩ := h
      congr 1
      omega
  simpa [S, P, card_product_filter_lt] using hc

/-- Above the pair-count threshold there must be a large positive shift intersection. -/
theorem popular_shift (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hE : A.card^3 * (A.card.choose 2)^2 <
      4*N*(∑ d ∈ Icc 1 N, (A.filter fun x => x+d ∈ A).card ^ 2)^2) :
    ∃ d ∈ Icc 1 N, A.card^3 ≤ 4*N*(A.filter fun x => x+d ∈ A).card^2 := by
  classical
  let f (d : ℕ) := (A.filter fun x => x+d ∈ A).card
  have hi : (Icc 1 N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image (Icc 1 N) f hi
  refine ⟨d, hd, ?_⟩
  by_contra! h
  have hs : (∑ i ∈ Icc 1 N, f i^2) ≤ f d * A.card.choose 2 := calc
    _ ≤ ∑ i ∈ Icc 1 N, f d * f i := by
      apply sum_le_sum
      intro i hI
      simpa [pow_two] using Nat.mul_le_mul_right (f i) (hmax i hI)
    _ = f d * ∑ i ∈ Icc 1 N, f i := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (shift_mass_le N A)
  have hbound : 4*N*(∑ i ∈ Icc 1 N, f i^2)^2 ≤ A.card^3*(A.card.choose 2)^2 := calc
    _ ≤ 4*N*(f d * A.card.choose 2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = (4*N*(f d)^2)*(A.card.choose 2)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_lt h)
  exact (not_lt_of_ge hbound) hE

end ProgressionDegrees

/-- A cut of a fixed shift pool, including the whole set as its zero shift. -/
private lemma degree_cut (N : ℕ) (A U : Finset ℕ) (hUA : U ⊆ A) (ha : 0 < A.card)
    (htest :
      let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
      (A.card:ℝ)^3 ≤ (N:ℝ)*(∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
        (fun e => e.1+e.2∈B ∧ e.1+2*e.2∈B ∧ m ∣ e.2)).card) ≤ 21*N*B.card^3 := by
  classical
  let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
  let W : ℝ := (∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)
  change (A.card:ℝ)^3 ≤ N*W^2 at htest
  have he (e : ℕ × ℕ) (h : e ∈ E) :
      0 < e.2 ∧ e.1 ∈ U ∧ e.1+e.2 ∈ U ∧ e.1+2*e.2 ∈ U := by
    obtain ⟨hp,hb,hc,_⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp (mem_product.mp hp).2).1, (mem_product.mp hp).1, hb, hc⟩
  obtain ⟨B,hBU,hB,hsize⟩ := ProgressionDegrees.degree_mass_independent U E he
  change 2*W ≤ 3*(B.card:ℝ) at hsize
  have hW : 0 ≤ W := by
    apply sum_nonneg
    intro x _
    positivity
  have hpos : B.Nonempty := by
    by_contra hn
    have hcard : B.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    rw [hcard] at hsize
    have hzero : W = 0 := by norm_num at hsize; linarith
    rw [hzero] at htest
    have ha' : 0 < (A.card:ℝ) := by exact_mod_cast ha
    nlinarith [pow_pos ha' 3]
  have h0 : ((B ×ˢ Icc 1 N).filter (fun e => e.1+e.2∈B ∧ e.1+2*e.2∈B ∧ 12 ∣ e.2)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨hp,hy,hz,hm⟩ := mem_filter.mp h
    obtain ⟨hx,ht⟩ := mem_product.mp hp
    have hE : e∈E := mem_filter.mpr ⟨mem_product.mpr ⟨hBU hx,ht⟩, hBU hy, hBU hz, hm⟩
    exact hB e hE hx hy hz
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 2*W) hsize 2)
    (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have hn : 9*A.card^3 ≤ 21*N*B.card^2 := by
    have hh : (9:ℝ)*(A.card:ℝ)^3 ≤ 21*(N:ℝ)*(B.card:ℝ)^2 := by
      nlinarith only [htest, hsq, mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) (sq_nonneg (B.card:ℝ))]
    exact_mod_cast hh
  refine ⟨B, hBU.trans hUA, hpos, 12, 1, by decide, by decide, ?_⟩
  rw [h0]
  simp only [card_empty, add_zero, pow_one]
  calc
    _ = (9*A.card^3)*B.card := by ring
    _ ≤ (21*N*B.card^2)*B.card := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3.H1 := by
  classical
  rintro ⟨L,hL⟩ ⟨K,hK⟩
  refine ⟨max 21 (max L K), ?_⟩
  intro N A r hN hI hfour hflat h12 h144 hsum hroth hclass ha2 hslices
  let V (d : ℕ) := A.filter (fun x => x+d ∈ A)
  let W (d : ℕ) : ℝ :=
    let U := V d
    let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
    (∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)
  let S := (∑ d ∈ Finset.Icc 1 N, (A.filter fun x => x+d ∈ A).card^2)
  let C (c : ℕ) := ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
    A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
      (fun e => e.1+e.2∈B ∧ e.1+2*e.2∈B ∧ m ∣ e.2)).card) ≤ c*N*B.card^3
  have mono {c c' : ℕ} (h : c ≤ c') (hc : C c) : C c' := by
    obtain ⟨B,hBA,hB,m,k,hm,hk,hcost⟩ := hc
    exact ⟨B,hBA,hB,m,k,hm,hk,hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))⟩
  change C (max 21 (max L K))
  by_cases hdef : ∀ d ∈ range (N+1), (N:ℝ)*(W d)^2 < (A.card:ℝ)^3
  · by_cases hlow : 4*N*S^2 ≤ A.card^3*(A.card.choose 2)^2
    · exact mono ((le_max_left L K).trans (le_max_right _ _))
        (hL N A r hN hI hfour hflat h12 h144 hsum hroth hclass ha2 hslices hdef hlow)
    · have hhigh := lt_of_not_ge hlow
      obtain ⟨d,hd,hpop⟩ := ProgressionDegrees.popular_shift N A hN hhigh
      exact mono ((le_max_right L K).trans (le_max_right _ _))
        (hK N A r hN hI hfour hflat h12 h144 hsum hroth hclass ha2 hslices hdef hhigh ⟨d,hd,hpop⟩)
  · push Not at hdef
    obtain ⟨d,_,ht⟩ := hdef
    have ha : 0 < A.card := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at ha2
    exact mono (le_max_left _ _) (degree_cut N A (V d) (filter_subset _ _) ha ht)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1
