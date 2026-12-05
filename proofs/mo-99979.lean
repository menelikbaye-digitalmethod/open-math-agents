import OMAStatements.S_mo_99979
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_99979.main := by
  let b : ℤ → Polynomial ℝ := fun j =>
    (Polynomial.bernoulli j.toNat).map (algebraMap ℚ ℝ)
  let p : ℝ → Polynomial ℝ := fun s =>
    Polynomial.C (1 - (s - (⌊s⌋ : ℤ))) * b ⌊s⌋ +
    Polynomial.C (s - (⌊s⌋ : ℤ)) * b (⌊s⌋ + 1)
  refine ⟨fun s x => (p s).eval x, ?_, ?_⟩
  · intro n x
    simp [p, b, Int.floor_natCast]
  · intro s
    exact ⟨p s, fun x => rfl⟩
