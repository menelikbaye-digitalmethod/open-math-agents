import OMAStatements.S_mo_145689
import Mathlib
open OMA.S_mo_145689

theorem OMA.solution : type_of% @OMA.S_mo_145689.main := by
  refine ⟨?_, ?_⟩
  · intro X Y π S T
    exact Set.image_subset_iff
  · intro A R I n m f
    induction f with
    | rel => intro e; rfl
    | eqv => intro e; rfl
    | mem => intro e; rfl
    | neg f ih => intro e; exact not_congr (ih e)
    | conj f g ih jh => intro e; exact and_congr (ih e) (jh e)
    | ex f ih =>
      rintro ⟨x,p⟩
      constructor
      · rintro ⟨⟨y,q⟩,hy,h⟩
        cases h
        use y 0
        have he : Fin.cases (y 0) (y ∘ Fin.succ) = y := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        change holds I f (Fin.cases (y 0) (y ∘ Fin.succ)) q
        rw [he]
        exact (ih _).mp hy
      · rintro ⟨a,ha⟩
        exact ⟨(Fin.cases a x,p), (ih _).mpr ha, rfl⟩
    | exP f ih =>
      rintro ⟨x,p⟩
      constructor
      · rintro ⟨⟨y,q⟩,hy,h⟩
        cases h
        use q 0
        have he : Fin.cases (q 0) (q ∘ Fin.succ) = q := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        change holds I f y (Fin.cases (q 0) (q ∘ Fin.succ))
        rw [he]
        exact (ih _).mp hy
      · rintro ⟨s,hs⟩
        exact ⟨(x,Fin.cases s p), (ih _).mpr hs, rfl⟩
