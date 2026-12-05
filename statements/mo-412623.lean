import Mathlib

/-!
# Eventual periodicity of the decimal digit-count iteration

Source: Bernardo Recamán Santos, https://mathoverflow.net/questions/412623
Recurrence as posted: https://i.sstatic.net/hUfEh.png
Credit: @retiredrats
-/

namespace OMA.S_mo_412623

/-- Divide by the decimal digit count if it divides the current term, and multiply otherwise. -/
def step (k : ℕ) : ℕ :=
  let d := (Nat.digits 10 k).length
  if d ∣ k then k / d else k * d

/-- After zero steps the value is the source's first term, the seed `n`.
We read “periodical” as allowing a finite initial segment: for instance, 10 goes to 5
and then stays there. The start of the periodic tail and its period may depend on the seed. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ start period : ℕ, 0 < period ∧
        ∀ t ≥ start, step^[t + period] n = step^[t] n := by
  sorry

end OMA.S_mo_412623
