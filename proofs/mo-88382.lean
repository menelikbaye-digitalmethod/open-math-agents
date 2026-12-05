import OMAStatements.S_mo_88382
import Mathlib

namespace OMA.W256d
open OMA.S_mo_88382 Finset
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def surv (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → I, if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

theorem hits_cons {t : ℕ} (a : I) (w : Fin t → I) (i : I) :
    hits (Fin.cons a w : Fin (t + 1) → I) i = (if a = i then 1 else 0) + hits w i := by
  simp only [hits]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem cap_cons_zero {t : ℕ} (d : I → ℕ) (a : I) (w : Fin t → I) (ha : d a = 0) :
    (∑ i, min (d i) (hits (Fin.cons a w : Fin (t + 1) → I) i)) = ∑ i, min (d i) (hits w i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hits_cons]
  by_cases h : a = i
  · subst h; simp [ha]
  · simp [h]

theorem cap_cons_pos {t : ℕ} (d : I → ℕ) (a : I) (w : Fin t → I) (ha : d a ≠ 0) :
    (∑ i, min (d i) (hits (Fin.cons a w : Fin (t + 1) → I) i)) =
      1 + ∑ i, min (takeOne d a i) (hits w i) := by
  have : ∀ i, min (d i) (hits (Fin.cons a w : Fin (t + 1) → I) i) =
      (if a = i then 1 else 0) + min (takeOne d a i) (hits w i) := by
    intro i
    rw [hits_cons]
    by_cases h : a = i
    · subst h
      simp only [takeOne, Function.update_self, if_true]
      omega
    · simp only [if_neg h, zero_add, takeOne, Function.update_of_ne (Ne.symm h)]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem surv_zero_k (p : I → ℝ≥0∞) (d : I → ℕ) (t : ℕ) : surv p 0 d t = 0 := by
  simp [surv]

theorem surv_zero_t (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    surv p (k + 1) d 0 = 1 := by
  unfold surv
  rw [Fintype.sum_unique]
  simp [hits]

theorem surv_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) :
    surv p (k + 1) d (t + 1) = rejected p d * surv p (k + 1) d t +
      ∑ i, (if d i = 0 then 0 else p i) * surv p k (takeOne d i) t := by
  unfold surv
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => I)).sum_comp, Fintype.sum_prod_type]
  have hce : ∀ (a : I) (w : Fin t → I),
      (Fin.consEquiv (fun _ : Fin (t + 1) => I)) (a, w) = Fin.cons a w := fun _ _ => rfl
  simp only [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [rejected, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : d a = 0
  · simp only [cap_cons_zero d a _ ha, if_pos ha, zero_mul, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  · simp only [cap_cons_pos d a _ ha, if_neg ha, zero_mul, zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have : (1 + ∑ i, min (takeOne d a i) (hits w i) < k + 1) ↔
        (∑ i, min (takeOne d a i) (hits w i) < k) := by omega
    simp only [this]
    split_ifs <;> simp

theorem drawMean_eq (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p k d = ∑' t, surv p k d t := rfl

theorem drawMean_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p (k + 1) d = 1 + rejected p d * drawMean p (k + 1) d +
      ∑ i, (if d i = 0 then 0 else p i) * drawMean p k (takeOne d i) := by
  conv_lhs => rw [drawMean_eq, tsum_eq_zero_add' ENNReal.summable, surv_zero_t]
  simp only [surv_succ]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, add_assoc]
  congr 2
  rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.tsum_mul_left, drawMean_eq]

theorem rejected_le (p : I → ℝ≥0∞) (d : I → ℕ) (hp : ∑ i, p i = 1) : rejected p d ≤ 1 := by
  rw [← hp, rejected]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp

theorem value_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    value p (k + 1) d = (1 - rejected p d)⁻¹ *
      (1 + ∑ i, (if d i = 0 then 0 else p i) * value p k (takeOne d i)) := by
  rw [value]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem fixpt (ρ Y : ℝ≥0∞) (hρ : ρ ≤ 1) (hY : 1 ≤ Y) :
    Y + ρ * ((1 - ρ)⁻¹ * Y) = (1 - ρ)⁻¹ * Y := by
  rcases eq_or_lt_of_le hρ with h | h
  · subst h
    have hY0 : Y ≠ 0 := by
      intro h0; rw [h0] at hY; simp at hY
    simp [ENNReal.top_mul hY0]
  · have ha0 : 1 - ρ ≠ 0 := by
      intro h0; rw [tsub_eq_zero_iff_le] at h0; exact absurd h (not_lt.mpr h0)
    have hat : 1 - ρ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have hY' : (1 - ρ) * ((1 - ρ)⁻¹ * Y) = Y := ENNReal.mul_inv_cancel_left ha0 hat
    calc Y + ρ * ((1 - ρ)⁻¹ * Y) = (1 - ρ) * ((1 - ρ)⁻¹ * Y) + ρ * ((1 - ρ)⁻¹ * Y) := by
          rw [hY']
      _ = ((1 - ρ) + ρ) * ((1 - ρ)⁻¹ * Y) := by rw [add_mul]
      _ = (1 - ρ)⁻¹ * Y := by rw [tsub_add_cancel_of_le hρ, one_mul]

theorem main_eq (p : I → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ k d, drawMean p k d = value p k d := by
  intro k
  induction k with
  | zero =>
    intro d
    rw [drawMean_eq]
    simp [surv_zero_k, value]
  | succ k ih =>
    intro d
    set ρ := rejected p d
    set c : I → ℝ≥0∞ := fun i => if d i = 0 then 0 else p i
    set X := ∑ i, c i * value p k (takeOne d i)
    have hρ : ρ ≤ 1 := rejected_le p d hp
    have hV : value p (k + 1) d = (1 - ρ)⁻¹ * (1 + X) := value_succ p k d
    have hS : drawMean p (k + 1) d = 1 + ρ * drawMean p (k + 1) d + X := by
      conv_lhs => rw [drawMean_succ]
      simp only [ih]
      rfl
    have hfix := fixpt ρ (1 + X) hρ le_self_add
    -- upper bound
    have hup : drawMean p (k + 1) d ≤ value p (k + 1) d := by
      rw [drawMean_eq]
      apply ENNReal.tsum_le_of_sum_range_le
      intro T
      induction T with
      | zero => simp
      | succ T ihT =>
        rw [Finset.sum_range_succ', surv_zero_t]
        simp only [surv_succ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum]
        calc ρ * ∑ t ∈ Finset.range T, surv p (k + 1) d t +
              ∑ i, c i * ∑ t ∈ Finset.range T, surv p k (takeOne d i) t + 1
            ≤ ρ * value p (k + 1) d + ∑ i, c i * value p k (takeOne d i) + 1 := by
              gcongr with i
              rw [← ih, drawMean_eq]
              exact ENNReal.sum_le_tsum _
          _ = value p (k + 1) d := by
              have hX : ∑ i, c i * value p k (takeOne d i) = X := rfl
              rw [hX, show ρ * value p (k + 1) d + X + 1 = 1 + X + ρ * value p (k + 1) d by ring,
                hV]
              exact hfix
    rcases eq_or_ne (drawMean p (k + 1) d) ⊤ with htop | hfin
    · rw [htop] at hup ⊢
      exact (top_le_iff.mp hup).symm
    · -- finite case
      set S := drawMean p (k + 1) d
      have hρS : ρ * S ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hρ) hfin
      have h1 : (1 - ρ) * S = 1 + X := by
        rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul]
        apply ENNReal.sub_eq_of_eq_add hρS
        conv_lhs => rw [hS]
        ring
      have ha0 : 1 - ρ ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1
        have : (1 : ℝ≥0∞) ≤ 0 := h1 ▸ le_self_add
        simp at this
      have hat : 1 - ρ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
      rw [hV, ← h1, ENNReal.inv_mul_cancel_left ha0 hat]

theorem cap_take (p : I → ℝ≥0∞) (d : I → ℕ) (i : I) (hd : d i ≠ 0) (hp : p i ≠ 0) :
    capacity p (takeOne d i) + 1 = capacity p d := by
  have : ∀ j, (if p j = 0 then 0 else takeOne d i j) + (if i = j then 1 else 0) =
      (if p j = 0 then 0 else d j) := by
    intro j
    by_cases h : i = j
    · subst h
      simp only [takeOne, Function.update_self, if_neg hp, if_true]
      omega
    · simp [h, takeOne, Function.update_of_ne (Ne.symm h)]
  unfold capacity
  rw [← Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
  simp

theorem fin_iff (p : I → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ k d, (value p k d ≠ ⊤ ↔ k ≤ capacity p d) := by
  have hpt : ∀ i, p i ≠ ⊤ := by
    intro i h
    have : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => by simp) (Finset.mem_univ i)
    rw [hp, h] at this
    simp at this
  intro k
  induction k with
  | zero => intro d; simp [value]
  | succ k ih =>
    intro d
    set ρ := rejected p d
    set c : I → ℝ≥0∞ := fun i => if d i = 0 then 0 else p i
    have hsplit : ρ + ∑ i, c i = 1 := by
      rw [← hp]
      simp only [ρ, rejected, c]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    have hct : ∀ i, c i ≠ ⊤ := by
      intro i; simp only [c]; split_ifs
      · simp
      · exact hpt i
    rw [value_succ]
    have hY1 : (1 : ℝ≥0∞) ≤ 1 + ∑ i, c i * value p k (takeOne d i) := le_self_add
    have hY0 : (1 + ∑ i, c i * value p k (takeOne d i)) ≠ 0 := by
      intro h; rw [h] at hY1; simp at hY1
    have hat : 1 - ρ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    constructor
    · intro hv
      have ha0 : 1 - ρ ≠ 0 := by
        intro h0
        rw [h0, ENNReal.inv_zero, ENNReal.top_mul hY0] at hv
        exact hv rfl
      -- some i with c i ≠ 0
      have hex : ∃ i, c i ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_not] at hne
        simp only [hne, Finset.sum_const_zero, add_zero] at hsplit
        rw [hsplit] at ha0; simp at ha0
      obtain ⟨i, hi⟩ := hex
      have hdi : d i ≠ 0 := by intro h; simp [c, h] at hi
      have hpi : p i ≠ 0 := by intro h; simp [c, h] at hi
      have hvi : value p k (takeOne d i) ≠ ⊤ := by
        intro htop
        apply hv
        apply ENNReal.mul_eq_top.mpr
        left
        refine ⟨ENNReal.inv_ne_zero.mpr hat, ?_⟩
        rw [ENNReal.add_eq_top]
        right
        rw [ENNReal.sum_eq_top]
        exact ⟨i, Finset.mem_univ _, by rw [htop]; exact ENNReal.mul_top hi⟩
      have := (ih (takeOne d i)).mp hvi
      have := cap_take p d i hdi hpi
      omega
    · intro hk
      have hpos : ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_and, not_not] at hne
        have : capacity p d = 0 := by
          unfold capacity
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with h
          · rfl
          · by_contra h2; exact h (hne i h2)
        omega
      obtain ⟨i0, hd0, hp0⟩ := hpos
      have ha0 : 1 - ρ ≠ 0 := by
        intro h0
        rw [tsub_eq_zero_iff_le] at h0
        have hle : ρ + c i0 ≤ 1 := by
          rw [← hsplit]
          gcongr
          exact Finset.single_le_sum (f := c) (fun j _ => by simp) (Finset.mem_univ i0)
        have hρ1 : ρ = 1 := le_antisymm (rejected_le p d hp) h0
        rw [hρ1] at hle
        have h2 : 1 + c i0 ≤ 1 + 0 := by rw [add_zero]; exact hle
        have : c i0 = 0 :=
          le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h2) (by simp)
        simp [c, hd0, hp0] at this
      apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0)
      rw [Ne, ENNReal.add_eq_top, not_or]
      refine ⟨ENNReal.one_ne_top, ?_⟩
      rw [ENNReal.sum_eq_top]
      simp only [not_exists, not_and]
      intro i _
      by_cases hci : c i = 0
      · have hci' : (if d i = 0 then 0 else p i) = 0 := hci
        rw [hci', zero_mul]; exact ENNReal.zero_ne_top
      · have hdi : d i ≠ 0 := by intro h; simp [c, h] at hci
        have hpi : p i ≠ 0 := by intro h; simp [c, h] at hci
        have := cap_take p d i hdi hpi
        exact ENNReal.mul_ne_top (hct i) ((ih (takeOne d i)).mpr (by omega))

end OMA.W256d

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hp _ _ _
  rw [OMA.W256d.main_eq p hp]
  exact ⟨rfl, OMA.W256d.fin_iff p hp N d⟩
