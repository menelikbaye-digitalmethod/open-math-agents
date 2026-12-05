import OMAStatements.S_mo_225326
import Mathlib
open OMA.S_mo_225326
theorem OMA.solution : type_of% @OMA.S_mo_225326.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    have h : (2:R) = 0 := by
      have h' := congrArg (algebraMap K R) (show (1:K)+1 = 0 by decide)
      rw [map_add, map_one, map_zero, one_add_one_eq_two] at h'
      exact h'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b x
      simp [act, add_sq, h, add_mul]
    · intro a b x
      simp [act, mul_pow, mul_assoc]
    · intro a x y
      simp [act, mul_add]
    · intro x
      simp [act]
    · intro a
      simp [act]
  · intros
    simp [act]
  · rintro ⟨n, hn⟩
    let D := TrivSqZeroExt K K
    let t : D := ⟨0,1⟩
    have ht : t*t = 0 := by
      apply TrivSqZeroExt.ext <;> decide +revert
    have hne : t ≠ 0 := by intro h; have := congrArg TrivSqZeroExt.snd h; simpa [t] using this
    obtain ⟨e, ha, hs⟩ := hn D
    have hz : e 0 = 0 := by simpa [act] using hs 0 0
    cases n with
    | zero => exact hne (e.injective (Subsingleton.elim _ _))
    | succ n =>
      obtain ⟨x,hx⟩ := e.surjective (fun _ => 1)
      have H := hs t x
      rw [act, pow_two, ht, zero_mul, hz, hx] at H
      have HH := congrFun H 0
      exact hne (by simpa using HH.symm)
