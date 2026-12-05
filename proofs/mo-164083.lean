import OMAStatements.S_mo_164083
import Mathlib

namespace OMA.S_mo_164083

private lemma lower_le_self {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

private lemma self_le_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

private lemma upper_le_iff {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ) :
    upper F i t ≤ c ↔ ∀ j, i ≤ j → F j t ≤ c := by
  constructor
  · intro h j hj
    exact le_trans (Finset.le_sup' (fun k => F k t) (Finset.mem_Ici.mpr hj)) h
  · intro h
    exact Finset.sup'_le _ _ fun j hj => h j (Finset.mem_Ici.mp hj)

private lemma le_lower_iff {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ) :
    c ≤ lower F i t ↔ ∀ j, j ≤ i → c ≤ F j t := by
  constructor
  · intro h j hj
    exact le_trans h (Finset.inf'_le (fun k => F k t) (Finset.mem_Iic.mpr hj))
  · intro h
    exact Finset.le_inf' _ _ fun j hj => h j (Finset.mem_Iic.mp hj)

private lemma exists_eq_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    ∃ j, i ≤ j ∧ upper F i t = F j t := by
  obtain ⟨j, hj, hEq⟩ :=
    Finset.exists_mem_eq_sup' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ (fun j => F j t)
  exact ⟨j, Finset.mem_Ici.mp hj, hEq⟩

private lemma exists_eq_lower {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    ∃ k, k ≤ i ∧ lower F i t = F k t := by
  obtain ⟨k, hk, hEq⟩ :=
    Finset.exists_mem_eq_inf' ⟨i, Finset.mem_Iic.mpr le_rfl⟩ (fun j => F j t)
  exact ⟨k, Finset.mem_Iic.mp hk, hEq⟩

private theorem project_isKernel {n : ℕ} (F : Rows n) (hF : IsKernel F) :
    IsKernel (project F) := by
  rcases hF with ⟨hbnd, hmono, hlast⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    have h1 : 0 ≤ F i t := (hbnd i t).1
    have h2 : F i t ≤ upper F i t := self_le_upper F i t
    have h3 : upper F i t ≤ 1 := (upper_le_iff F i t 1).mpr (fun j _ => (hbnd j t).2)
    have h4 : 0 ≤ lower F i t := (le_lower_iff F i t 0).mpr (fun j _ => (hbnd j t).1)
    have h5 : lower F i t ≤ F i t := lower_le_self F i t
    have h6 : F i t ≤ 1 := (hbnd i t).2
    unfold project
    constructor <;> linarith
  · intro i t₁ t₂ ht
    have hu : upper F i t₁ ≤ upper F i t₂ :=
      (upper_le_iff F i t₁ _).mpr fun j hj =>
        le_trans (hmono j ht) (Finset.le_sup' (fun k => F k t₂) (Finset.mem_Ici.mpr hj))
    have hl : lower F i t₁ ≤ lower F i t₂ :=
      (le_lower_iff F i t₂ _).mpr fun j hj =>
        le_trans (Finset.inf'_le (fun k => F k t₁) (Finset.mem_Iic.mpr hj)) (hmono j ht)
    unfold project
    linarith
  · intro i
    have hu1 : upper F i (Fin.last n) ≤ 1 :=
      (upper_le_iff F i (Fin.last n) 1).mpr fun j _ => (hlast j).le
    have hu2 : 1 ≤ upper F i (Fin.last n) := by
      rw [← hlast i]
      exact self_le_upper F i (Fin.last n)
    have hl1 : 1 ≤ lower F i (Fin.last n) :=
      (le_lower_iff F i (Fin.last n) 1).mpr fun j _ => (hlast j).ge
    have hl2 : lower F i (Fin.last n) ≤ 1 := by
      rw [← hlast i]
      exact lower_le_self F i (Fin.last n)
    unfold project
    linarith

private theorem project_stochMonotone {n : ℕ} (F : Rows n) :
    StochMonotone (project F) := by
  intro t i₁ i₂ hi
  have hu : upper F i₂ t ≤ upper F i₁ t :=
    (upper_le_iff F i₂ t _).mpr fun j hj =>
      Finset.le_sup' (fun k => F k t) (Finset.mem_Ici.mpr (le_trans hi hj))
  have hl : lower F i₂ t ≤ lower F i₁ t :=
    (le_lower_iff F i₁ t _).mpr fun j hj =>
      Finset.inf'_le (fun k => F k t) (Finset.mem_Iic.mpr (le_trans hj hi))
  unfold project
  linarith

private theorem w_main : ∀ (n : ℕ) (F : Rows n), IsKernel F →
    IsKernel (project F) ∧ StochMonotone (project F) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε) ∧
        (∀ G : Rows n, IsKernel G → StochMonotone G → Within F G ε → Within F (project F) ε) := by
  intro n F hF
  have hsm := project_stochMonotone F
  refine ⟨project_isKernel F hF, hsm, ?_⟩
  intro ε _
  have hiff : (∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε := by
    constructor
    · intro h i t
      obtain ⟨j, hj, hEqU⟩ := exists_eq_upper F i t
      obtain ⟨k, hk, hEqL⟩ := exists_eq_lower F i t
      have hdiff : upper F i t - lower F i t ≤ 2 * ε := by
        rw [hEqU, hEqL]
        exact h k j t (le_trans hk hj)
      have hlow := lower_le_self F i t
      have hupp := self_le_upper F i t
      rw [abs_le]
      unfold project
      constructor <;> linarith
    · intro hw i j t hij
      have h1 := (abs_le.mp (hw j t)).2
      have h2 := (abs_le.mp (hw i t)).1
      have h3 := hsm t hij
      linarith
  refine ⟨hiff, ?_⟩
  intro G _ hGsm hFG
  apply hiff.mp
  intro i j t hij
  have h1 := (abs_le.mp (hFG j t)).2
  have h2 := (abs_le.mp (hFG i t)).1
  have h3 := hGsm t hij
  linarith

end OMA.S_mo_164083

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := OMA.S_mo_164083.w_main
