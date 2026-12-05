import OMAStatements.S_arxiv_2311_03234

open scoped BigOperators
open OMA.S_arxiv_2311_03234

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234.main := by
  classical
  intro S _ hs R _ p n
  let reflect : S → S := fun s => ⟨s.val.image Neg.neg, hs s.val s.property⟩
  have hreflect : Function.Involutive reflect := by
    intro s
    apply Subtype.ext
    change (s.val.image Neg.neg).image Neg.neg = s.val
    rw [Finset.image_image]
    simp
  let flip : (Fin n → S) → (Fin n → S) := fun w i => reflect (w i.rev)
  have hflip : Function.Involutive flip := by
    intro w
    funext i
    change reflect (reflect (w i.rev.rev)) = w i
    rw [Fin.rev_rev, hreflect]
  have travel (w : Fin n → S) (hw : IsExcursion w) : IsExcursion (flip w) := by
    obtain ⟨h, hzero, hlast, hnonneg, hadj⟩ := hw
    refine ⟨fun i => h i.rev, by simpa using hlast, by simpa using hzero, fun i => hnonneg _, ?_⟩
    intro i
    change h i.succ.rev - h i.castSucc.rev ∈ (w i.rev).val.image Neg.neg
    rw [Fin.rev_succ, Fin.rev_castSucc]
    exact Finset.mem_image.mpr ⟨_, hadj i.rev, by omega⟩
  have hiff (w : Fin n → S) : IsExcursion (flip w) ↔ IsExcursion w := by
    constructor
    · intro hw
      simpa only [hflip w] using travel (flip w) hw
    · exact travel w
  unfold excursionCoeff
  apply Fintype.sum_equiv (⟨flip, flip, hflip, hflip⟩)
  intro w
  change (if IsExcursion w then ∏ i, p (w i) else 0) =
    if IsExcursion (flip w) then ∏ i, p (reflect (flip w i)) else 0
  rw [hiff]
  congr 1
  calc
    (∏ i, p (w i)) = ∏ i : Fin n, p (w i.rev) :=
      (Equiv.prod_comp Fin.revPerm (fun i => p (w i))).symm
    _ = ∏ i, p (reflect (flip w i)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg p (hreflect (w i.rev)).symm
