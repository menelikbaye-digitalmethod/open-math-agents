import OMAStatements.S_mo_272369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  have key : ∀ n k : ℕ, ∀ π ∈ OMA.S_mo_272369.B n k,
      ((finCongr (Nat.add_comm n k)).permCongr π⁻¹) ∈ OMA.S_mo_272369.B k n := by
    intro n k π hπ
    simp only [OMA.S_mo_272369.B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro j
    have h := hπ (π⁻¹ ((finCongr (Nat.add_comm n k)).symm j))
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    simp only [Equiv.Perm.inv_def, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast] at h ⊢
    constructor <;> omega
  intro n k
  refine Finset.card_bij' (fun π _ => (finCongr (Nat.add_comm n k)).permCongr π⁻¹)
    (fun σ _ => (finCongr (Nat.add_comm k n)).permCongr σ⁻¹)
    (fun π hπ => key n k π hπ) (fun σ hσ => key k n σ hσ) ?_ ?_
  · intro π _
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
  · intro σ _
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]

