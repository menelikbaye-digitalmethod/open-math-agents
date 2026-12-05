import OMAStatements.S_mo_307460
import Mathlib
open OMA.S_mo_307460
private theorem splitStep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℕ → Submodule K V) (m : Monotone F) (i : ℕ) :
    Nonempty (((F i) × Layer F i) ≃ₗ[K] (F (i+1))) := by
  let p := (F i).comap (F (i+1)).subtype
  obtain ⟨q,h⟩ := p.exists_isCompl
  exact ⟨((Submodule.comapSubtypeEquivOfLe (m (Nat.le_succ i))).symm.prodCongr
    (p.quotientEquivOfIsCompl q h)).trans (p.prodEquivOfIsCompl q h)⟩
theorem OMA.solution : type_of% @OMA.S_mo_307460.main := by
  intro K _ A B _ _ _ _ L F G mf mg f0 g0 ft gt pages
  classical
  refine ⟨fun n => ?_⟩
  have step : ∀ i, i ≤ L n → Nonempty ((F n i) ≃ₗ[K] (G n i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [f0, g0]
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    | succ i ih =>
      intro hi
      exact ⟨(splitStep (F n) (mf n) i).some.symm.trans
        (((ih (by omega)).some.prodCongr (pages n i (by omega)).some).trans
          (splitStep (G n) (mg n) i).some)⟩
  exact (LinearEquiv.ofTop _ (ft n)).symm.trans
    ((step _ le_rfl).some.trans (LinearEquiv.ofTop _ (gt n)))
