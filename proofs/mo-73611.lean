import OMAStatements.S_mo_73611
import Mathlib
open OMA.S_mo_73611
theorem OMA.solution : type_of% @OMA.S_mo_73611.main := by
  refine ⟨fun X Y f s t => Set.image_subset_iff, ?_⟩
  intro D R I n p
  induction p with
  | atom => intro x; rfl
  | equal => intro x; rfl
  | conj p q hp hq => intro x; exact and_congr (hp x) (hq x)
  | neg p hp => intro x; exact not_congr (hp x)
  | ex p hp =>
    intro x
    constructor
    · rintro ⟨d, h⟩
      exact ⟨Fin.cons d x, (hp _).mp h, funext (fun i => Fin.cons_succ _ _ _)⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y 0, ?_⟩
      have he : Fin.cons (y 0) (y ∘ Fin.succ) = y := funext (Fin.cases rfl (fun i => Fin.cons_succ _ _ _))
      rw [he]
      exact (hp y).mpr hy
