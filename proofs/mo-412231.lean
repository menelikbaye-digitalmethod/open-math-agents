-- Credit: @zhibuzhibu
import OMAStatements.S_mo_412231

namespace OMA.Work

open OMA.S_mo_412231
open scoped MatrixGroups

-- The second condition forces every invertible scalar matrix into the image.
-- One diagonal entry, together with zero, then enumerates the whole field.
theorem field_countable_of_works
    {G K : Type} [Group G] [Countable G] [Field K]
    {n : ℕ} (hn : 0 < n) (rep : G →* GL (Fin n) K)
    (hw : Works G K n rep) : Countable K := by
  classical
  let i : Fin n := ⟨0, hn⟩
  have hs (u : Kˣ) : Matrix.GeneralLinearGroup.scalar (Fin n) u ∈ rep.range := by
    apply hw.2.1
    refine ⟨1, ?_⟩
    intro x
    rw [Matrix.GeneralLinearGroup.scalar_commute]
    simp [mul_assoc]
  let f : Option G → K :=
    fun x => x.elim 0 (fun y => (rep y : Matrix (Fin n) (Fin n) K) i i)
  have hf : Function.Surjective f := by
    intro a
    by_cases ha : a = 0
    · exact ⟨none, ha.symm⟩
    · obtain ⟨x, hx⟩ := hs (Units.mk0 a ha)
      refine ⟨some x, ?_⟩
      change (rep x : Matrix (Fin n) (Fin n) K) i i = a
      simpa using congrArg
        (fun M : GL (Fin n) K => (M : Matrix (Fin n) (Fin n) K) i i) hx
  exact hf.countable

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412231.main) := by
  intro h
  letI : Countable (OMA.S_mo_412231.Surface 2) := by
    unfold OMA.S_mo_412231.Surface
    exact (PresentedGroup.mk_surjective _).countable
  obtain ⟨n, hn, hrep⟩ := h 2 (by decide)
  rcases hrep with ⟨rep, hw⟩ | ⟨rep, hw⟩
  · exact not_countable (OMA.Work.field_countable_of_works hn rep hw)
  · letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
    exact not_countable (OMA.Work.field_countable_of_works hn rep hw)
