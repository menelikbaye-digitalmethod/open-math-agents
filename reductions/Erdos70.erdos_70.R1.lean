import FormalConjectures.ErdosProblems.«70»

/-!
Credit: @LordMike

Erdős Problem 70: for every countable ordinal β and 2 ≤ n < ω, does 𝔠 → (β, n)³₂ hold?
Split on n. The cases n ≤ 3 are trivial (as the source notes): two reals form a blue set
vacuously, and for n = 3 either some triple is blue or every triple is red, and a countable
ordinal embeds in the reals. The remaining case n ≥ 4 is the open problem.
-/

namespace OMA.R_Erdos70_erdos_70_R1

open scoped Cardinal

/-- The trivial cases n ≤ 3. -/
def H1 : Prop :=
  ∀ᵉ (β : Ordinal.{0}) (n : ℕ) (_ : β.card ≤ ℵ₀) (_ : 2 ≤ n) (_ : n ≤ 3),
    Erdos70.RealCardinalRamsey3 β n

/-- The open case n ≥ 4. -/
def H2 : Prop :=
  ∀ᵉ (β : Ordinal.{0}) (n : ℕ) (_ : β.card ≤ ℵ₀) (_ : 4 ≤ n),
    Erdos70.RealCardinalRamsey3 β n

theorem main : H1 → H2 → type_of% @Erdos70.erdos_70 := by
  intro h1 h2 β n hβ hn
  by_cases h : n ≤ 3
  · exact h1 β n hβ hn h
  · exact h2 β n hβ (by omega)

end OMA.R_Erdos70_erdos_70_R1
