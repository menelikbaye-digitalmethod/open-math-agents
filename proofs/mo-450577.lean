import OMAStatements.S_mo_450577
import Mathlib
open OMA.S_mo_450577
private theorem twice {M : Type} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
private theorem app {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N] (d t : M →ₗ[K] N) (x : M × M) : liftD d t x = (d x.1 + t (x.1+x.2), d x.2 + t (x.1+x.2)) := rfl
private theorem aug {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N] (d t : M →ₗ[K] N) (x : M × M) : (liftD d t x).1 + (liftD d t x).2 = d (x.1+x.2) := by
  rw [app, map_add d]; dsimp only
  rw [add_add_add_comm, twice, add_zero]
theorem OMA.solution : type_of% @OMA.S_mo_450577.main := by
  intro C _ _ d hd t
  have sq (n : ℕ) (x : C (n+2) × C (n+2)) : liftD (d n) (t n) (liftD (d (n+1)) (t (n+1)) x) = (d n (t (n+1) (x.1+x.2)) + t n (d (n+1) (x.1+x.2)), d n (t (n+1) (x.1+x.2)) + t n (d (n+1) (x.1+x.2))) := by
    rw [app, aug, app]; simp only [map_add (d n), hd, zero_add]
  refine ⟨⟨?_, ?_⟩, fun n => aug _ _, ?_, ?_⟩
  · intro h n x
    have hh := h n (x,0)
    rw [sq] at hh
    simpa using congrArg Prod.fst hh
  · intro h n x
    rw [sq, h]; rfl
  · intro n x
    rw [app, app]; simp [add_comm]
  · intro n D hp hs
    let u := (LinearMap.snd K _ _).comp (D.comp (LinearMap.inl K _ _))
    have hu (x : C (n+1)) : u x = (D (x,0)).2 := rfl
    have hf (x : C (n+1)) : (D (x,0)).1 = d n x + u x := by
      have H := hp (x,0)
      simp only [add_zero] at H
      rw [hu, ← H, add_assoc, twice, add_zero]
    refine ⟨u, ?_, ?_⟩
    · apply LinearMap.ext
      rintro ⟨x,y⟩
      have hy : D (0,y) = (D (y,0)).swap := hs (y,0)
      rw [app, show (x,y) = (x,0)+(0,y) by simp, map_add D, hy]
      apply Prod.ext <;> simp [hf, ← hu, map_add, add_assoc, add_left_comm, add_comm]
    · intro v hv
      apply LinearMap.ext
      intro x
      rw [hu, hv, app]; simp
