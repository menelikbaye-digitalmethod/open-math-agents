import OMAStatements.S_mo_196083
import Mathlib

namespace OMA

def Vq : Fin 4 → Fin 2 → ℚ := ![![7/12, 1/2], ![1/3, 1/12], ![5/12, 1/4], ![11/12, 1]]

noncomputable def Vr : Fin 4 → Fin 2 → ℝ := fun i j => (Vq i j : ℝ)

def mq (A : Fin 4 → Fin 2) (j : Fin 2) : ℚ :=
  if h : (OMA.S_mo_196083.assigned A j).Nonempty then
    (OMA.S_mo_196083.assigned A j).sup' h (fun i => Vq i j) else 0

def qq (A : Fin 4 → Fin 2) (j : Fin 2) : Finset (Fin 4) :=
  (OMA.S_mo_196083.assigned A j).filter (fun i => (1/2 : ℚ) * mq A j ≤ Vq i j)

def pq (A : Fin 4 → Fin 2) (i : Fin 4) : ℚ :=
  if (1/2 : ℚ) * mq A (A i) ≤ Vq i (A i) then Vq i (A i) / ((qq A (A i)).card : ℚ) else 0

theorem maxVal_eq (A : Fin 4 → Fin 2) (j : Fin 2) :
    OMA.S_mo_196083.maxVal Vr A j = (mq A j : ℝ) := by
  unfold OMA.S_mo_196083.maxVal mq
  split_ifs with h
  · rw [Finset.comp_sup'_eq_sup'_comp h (fun x : ℚ => (x : ℝ)) (fun a b => Rat.cast_max a b)]
    rfl
  · simp

theorem half_le_iff (a b : ℚ) : ((1:ℝ)/2 * (a:ℝ) ≤ (b:ℝ)) ↔ ((1:ℚ)/2 * a ≤ b) := by
  have : ((1:ℝ)/2 * (a:ℝ)) = (((1:ℚ)/2 * a : ℚ) : ℝ) := by push_cast; ring
  rw [this, Rat.cast_le]

theorem qual_eq (A : Fin 4 → Fin 2) (j : Fin 2) :
    OMA.S_mo_196083.qualifying Vr (1/2) A j = qq A j := by
  unfold OMA.S_mo_196083.qualifying qq
  apply Finset.filter_congr
  intro i _
  rw [maxVal_eq]
  exact half_le_iff _ _

theorem payoff_eq (A : Fin 4 → Fin 2) (i : Fin 4) :
    OMA.S_mo_196083.payoff Vr (1/2) A i = (pq A i : ℝ) := by
  unfold OMA.S_mo_196083.payoff pq
  rw [qual_eq, maxVal_eq]
  by_cases h : (1:ℝ)/2 * ((mq A (A i) : ℚ) : ℝ) ≤ Vr i (A i)
  · rw [if_pos h, if_pos ((half_le_iff _ _).1 h)]
    simp only [Vr, Rat.cast_div, Rat.cast_natCast]
  · rw [if_neg h, if_neg (fun h' => h ((half_le_iff _ _).2 h')), Rat.cast_zero]

theorem noStableQ : ∀ A : Fin 4 → Fin 2, ¬ ∀ i j, pq (Function.update A i j) i ≤ pq A i := by
  decide +kernel

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196083.main) := by
  intro h
  have hV01 : ∀ i j, 0 ≤ OMA.Vr i j ∧ OMA.Vr i j ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [OMA.Vr, OMA.Vq]
  have hdistQ : ∀ i₁ j₁ i₂ j₂, OMA.Vq i₁ j₁ = OMA.Vq i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    decide +kernel
  have hdist : ∀ i₁ j₁ i₂ j₂, OMA.Vr i₁ j₁ = OMA.Vr i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ he
    exact hdistQ i₁ j₁ i₂ j₂ (by simpa [OMA.Vr] using he)
  obtain ⟨A, hA⟩ := h 4 2 (by norm_num) (by norm_num) OMA.Vr hV01 hdist (1/2)
    ⟨by norm_num, by norm_num⟩
  apply OMA.noStableQ A
  intro i j
  have := hA i j
  rw [OMA.payoff_eq, OMA.payoff_eq] at this
  exact_mod_cast this
