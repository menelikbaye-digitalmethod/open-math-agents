import OMAStatements.S_mo_476793
import Mathlib
open OMA.S_mo_476793
private theorem noInj (K : Type) [Field K] (f : Words K →ₗ[K] K) :
    ¬ Function.Injective f := by
  let w (n : ℕ) : Words K := DirectSum.lof K ℕ (fun _ : ℕ => K) n 1
  let p (n : ℕ) : Words K →ₗ[K] K := DirectSum.component K ℕ (fun _ : ℕ => K) n
  have hw (i j : ℕ) : p i (w j) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp [p, w, DirectSum.component.of]
    · simp [p, w, DirectSum.component.of, h]
  intro hf
  have he : f (f (w 1) • w 0) = f (f (w 0) • w 1) := by
    simp [mul_comm]
  have e := congrArg (p 0) (hf he)
  simp [hw] at e
  have hz : w 1 = 0 := hf (by simpa using e)
  have q := congrArg (p 1) hz
  simpa [hw] using q
 theorem OMA.solution : type_of% @OMA.S_mo_476793.main := by
  intro K _ d hd
  have dz (i : ℤ) : d i = 0 := by
    apply LinearMap.ext
    intro x
    by_cases hi : i = 0
    · have ht : i - 1 ≠ 0 := by omega
      have hs : Subsingleton (GradedWords K (i - 1)) := by
        rw [GradedWords, if_neg ht]
        exact inferInstanceAs (Subsingleton PUnit)
      exact hs.elim _ _
    · have hs : Subsingleton (GradedWords K i) := by
        rw [GradedWords, if_neg hi]
        exact inferInstanceAs (Subsingleton PUnit)
      rw [hs.elim x 0]
      simp
  refine ⟨dz, ?_⟩
  rintro ⟨e⟩
  have h : ¬ ∃ f : GradedWords K 0 →ₗ[K] K, Function.Injective f := by
    change ¬ ∃ f : Words K →ₗ[K] K, Function.Injective f
    rintro ⟨f, hf⟩
    exact noInj K f hf
  apply h
  exact ⟨e.toLinearMap, e.injective⟩
