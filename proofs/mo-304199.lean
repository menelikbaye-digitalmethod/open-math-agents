import OMAStatements.S_mo_304199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hmem
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    exact hp.ne_one hcop
  have key : ∀ x : R ⧸ V.toAddSubgroup, ℓ • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      show ℓ • r ∈ V
      rw [nsmul_eq_mul]
      exact V.mul_mem_right r hmem
  have : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : AddGroup.FG (R ⧸ V.toAddSubgroup) := inferInstance
  have htors : IsAddTorsion (R ⧸ V.toAddSubgroup) := by
    intro x
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨ℓ, Nat.pos_of_ne_zero hℓ, key x⟩
  have : Finite (R ⧸ V.toAddSubgroup) := AddCommGroup.finite_of_fg_isAddTorsion _ htors
  have hidx : V.toAddSubgroup.index = Nat.card (R ⧸ V.toAddSubgroup) := rfl
  refine ⟨?_, ?_⟩
  · rw [hidx]
    exact Nat.card_pos.ne'
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, hidx]
    intro hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
    have h1 : addOrderOf x ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (key x)
    rw [hx] at h1
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hcop h1
