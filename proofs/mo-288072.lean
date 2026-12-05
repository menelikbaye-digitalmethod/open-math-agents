import OMAStatements.S_mo_288072
import Mathlib

namespace OMA.Sol288072

open Set MeasureTheory
open scoped ENNReal

/-- All real functions on the line; topologised by convergence in (outer) measure on `(0,1]`. -/
def FR : Type := ℝ → ℝ

noncomputable instance instCommRingFR : CommRing FR := inferInstanceAs (CommRing (ℝ → ℝ))

theorem add_apply (x y : FR) (t : ℝ) : (x + y) t = x t + y t := rfl
theorem sub_apply (x y : FR) (t : ℝ) : (x - y) t = x t - y t := rfl
theorem mul_apply (x y : FR) (t : ℝ) : (x * y) t = x t * y t := rfl
theorem neg_apply (x : FR) (t : ℝ) : (-x) t = -(x t) := rfl
theorem one_apply (t : ℝ) : (1 : FR) t = 1 := rfl

/-- outer Lebesgue measure of the part of the support inside `(0,1]` -/
noncomputable def phi (x : FR) : ℝ≥0∞ := volume ({t : ℝ | x t ≠ 0} ∩ Ioc 0 1)

theorem phi_le (x y z : FR) (h : ∀ t, x t ≠ 0 → y t ≠ 0 ∨ z t ≠ 0) :
    phi x ≤ phi y + phi z := by
  unfold phi
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro t ⟨ht, ht1⟩
  rcases h t ht with h1 | h1
  · exact Or.inl ⟨h1, ht1⟩
  · exact Or.inr ⟨h1, ht1⟩

theorem phi_mono (x y : FR) (h : ∀ t, x t ≠ 0 → y t ≠ 0) : phi x ≤ phi y := by
  unfold phi
  refine measure_mono ?_
  rintro t ⟨ht, ht1⟩
  exact ⟨h t ht, ht1⟩

noncomputable instance instPEMS : PseudoEMetricSpace FR where
  edist x y := phi (x - y)
  edist_self x := by
    have : ({t : ℝ | (x - x) t ≠ 0} ∩ Ioc 0 1) = ∅ := by
      ext t
      simp [sub_apply]
    unfold phi
    rw [this]
    exact measure_empty
  edist_comm x y := by
    apply le_antisymm
    · apply phi_mono
      intro t ht
      rw [sub_apply] at ht ⊢
      intro h0
      apply ht
      linarith
    · apply phi_mono
      intro t ht
      rw [sub_apply] at ht ⊢
      intro h0
      apply ht
      linarith
  edist_triangle x y z := by
    apply phi_le
    intro t ht
    rw [sub_apply] at ht
    rw [sub_apply, sub_apply]
    by_contra hcon
    push Not at hcon
    apply ht
    linarith [hcon.1, hcon.2]

theorem edist_def (x y : FR) : edist x y = phi (x - y) := rfl

theorem cont_of (f : FR × FR → FR)
    (h : ∀ p q, edist (f p) (f q) ≤ edist p.1 q.1 + edist p.2 q.2) : Continuous f := by
  have hl : LipschitzWith 2 f := by
    intro p q
    refine (h p q).trans ?_
    rw [Prod.edist_eq]
    have h2 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
    rw [h2, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hl.continuous

instance instTR : IsTopologicalRing FR where
  continuous_add := by
    apply cont_of
    intro p q
    rw [edist_def, edist_def, edist_def]
    apply phi_le
    intro t ht
    rw [sub_apply, add_apply, add_apply] at ht
    rw [sub_apply, sub_apply]
    by_contra hcon
    push Not at hcon
    apply ht
    linarith [hcon.1, hcon.2]
  continuous_mul := by
    apply cont_of
    intro p q
    rw [edist_def, edist_def, edist_def]
    apply phi_le
    intro t ht
    rw [sub_apply, mul_apply, mul_apply] at ht
    rw [sub_apply, sub_apply]
    by_contra hcon
    push Not at hcon
    apply ht
    have h1 : p.1 t = q.1 t := by linarith [hcon.1]
    have h2 : p.2 t = q.2 t := by linarith [hcon.2]
    rw [h1, h2]
    ring
  continuous_neg := by
    have hl : LipschitzWith 1 (fun x : FR => -x) := by
      intro x y
      show edist (-x) (-y) ≤ ((1 : NNReal) : ℝ≥0∞) * edist x y
      have h1 : ((1 : NNReal) : ℝ≥0∞) = 1 := by norm_num
      rw [h1, one_mul, edist_def, edist_def]
      apply phi_mono
      intro t ht
      rw [sub_apply, neg_apply, neg_apply] at ht
      rw [sub_apply]
      intro h0
      apply ht
      linarith
    exact hl.continuous

/-- the open n-system -/
def N : Set FR := {x | 0 < phi x}

theorem N_open : IsOpen N := by
  rw [EMetric.isOpen_iff]
  intro x hx
  refine ⟨phi x, hx, ?_⟩
  intro y hy
  rw [Metric.mem_eball, edist_def] at hy
  show 0 < phi y
  by_contra h0
  have h0' : phi y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have h1 : phi x ≤ phi y + phi (y - x) := by
    apply phi_le
    intro t ht
    rw [sub_apply]
    by_contra hcon
    push Not at hcon
    apply ht
    linarith [hcon.1, hcon.2]
  rw [h0', zero_add] at h1
  exact absurd hy (not_lt.mpr h1)

theorem N_nsys : ∀ x ∈ N, ∃ f : FR, x * f * x ∈ N := by
  intro x hx
  refine ⟨1, ?_⟩
  have hx' : 0 < phi x := hx
  refine lt_of_lt_of_le hx' ?_
  apply phi_mono
  intro t ht
  rw [mul_apply, mul_apply, one_apply, mul_one]
  exact mul_ne_zero ht ht

theorem one_mem_N : (1 : FR) ∈ N := by
  show 0 < phi 1
  have h1 : volume (Ioc (0 : ℝ) 1) ≤ phi 1 := by
    unfold phi
    apply measure_mono
    intro t ht
    refine ⟨?_, ht⟩
    show (1 : FR) t ≠ 0
    rw [one_apply]
    exact one_ne_zero
  refine lt_of_lt_of_le ?_ h1
  rw [Real.volume_Ioc]
  simp

/-- the function vanishing exactly on `(j/k, (j+1)/k]` -/
noncomputable def cut (k j : ℕ) : FR :=
  fun t => if (j : ℝ) / k < t ∧ t ≤ ((j : ℝ) + 1) / k then 0 else 1

theorem edist_cut (k j : ℕ) (hk : 0 < k) : edist (cut k j) 1 ≤ ((k : ℝ≥0∞))⁻¹ := by
  rw [edist_def]
  have hsub : ({t : ℝ | (cut k j - 1) t ≠ 0} ∩ Ioc 0 1) ⊆ Ioc ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
    rintro t ⟨ht, -⟩
    by_contra hcon
    apply ht
    rw [sub_apply, one_apply]
    have : cut k j t = 1 := by
      unfold cut
      rw [if_neg]
      intro hh
      exact hcon ⟨hh.1, hh.2⟩
    rw [this, sub_self]
  unfold phi
  refine le_trans (measure_mono hsub) ?_
  rw [Real.volume_Ioc]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : ((j : ℝ) + 1) / k - (j : ℝ) / k = ((k : ℝ))⁻¹ := by
    field_simp
    ring
  rw [this, ENNReal.ofReal_inv_of_pos hk', ENNReal.ofReal_natCast]

end OMA.Sol288072

open OMA.Sol288072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288072.main) := by
  intro h
  obtain ⟨M, hMo, hMm, h1M, hMN⟩ := h FR N N_open N_nsys 1 one_mem_N
  obtain ⟨ε, hε, hball⟩ := EMetric.isOpen_iff.mp hMo 1 h1M
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hε)
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
    · exact h0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hcut : ∀ j : ℕ, cut k j ∈ M := by
    intro j
    apply hball
    rw [Metric.mem_eball]
    exact lt_of_le_of_lt (edist_cut k j hkpos) hk
  have key : ∀ j : ℕ, ∃ z ∈ M, ∀ t : ℝ, 0 < t → t ≤ (j : ℝ) / k → z t = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, h1M, ?_⟩
      intro t ht ht'
      simp at ht'
      linarith
    | succ j ih =>
      obtain ⟨z, hzM, hz⟩ := ih
      obtain ⟨g, hg⟩ := hMm z hzM (cut k j) (hcut j)
      refine ⟨z * g * cut k j, hg, ?_⟩
      intro t ht ht'
      rw [mul_apply, mul_apply]
      by_cases hc : t ≤ (j : ℝ) / k
      · rw [hz t ht hc]
        ring
      · have : cut k j t = 0 := by
          unfold cut
          rw [if_pos]
          refine ⟨not_le.mp hc, ?_⟩
          push_cast at ht'
          exact ht'
        rw [this, mul_zero]
  obtain ⟨z, hzM, hz⟩ := key k
  have hzN : 0 < phi z := hMN hzM
  have hempty : ({t : ℝ | z t ≠ 0} ∩ Set.Ioc 0 1) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro t ⟨hne, h0, h1⟩
    apply hne
    apply hz t h0
    rw [div_self (ne_of_gt hkR)]
    exact h1
  unfold phi at hzN
  rw [hempty, MeasureTheory.measure_empty] at hzN
  exact lt_irrefl _ hzN
