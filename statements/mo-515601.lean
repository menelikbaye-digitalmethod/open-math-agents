import Mathlib

/-!
# A numerical lipogram

Source: https://mathoverflow.net/questions/515601
Credit: @jarrettbranch

The question: *Let d : ℕ → ℕ be the "lipogram" map that deletes every digit 7 from the decimal
expansion of n, e.g. d(2798) = 298 and d(7) = 0. Let G be the smallest set of functions ℕ → ℝ
containing all real constants and the identity, and closed under f + g, fg, -g, E(g), and 1/g
whenever g never vanishes. Is d ∈ G?* (`E` is the integer part.)

Conventions:
* `G` is the inductive closure `InG`; `E` is `Int.floor`, cast back to `ℝ`.
* `d n` deletes the digits `7` from `Nat.digits 10 n` and reads the rest back with `Nat.ofDigits`.
* `main` states the affirmative answer, `d ∈ G`. A disproof shows `d ∉ G`.
-/

namespace OMA.S_mo_515601

/-- The class `G` of functions `ℕ → ℝ`. -/
inductive InG : (ℕ → ℝ) → Prop
  | const (c : ℝ) : InG fun _ => c
  | id : InG fun n => n
  | add {f g : ℕ → ℝ} : InG f → InG g → InG fun n => f n + g n
  | mul {f g : ℕ → ℝ} : InG f → InG g → InG fun n => f n * g n
  | neg {g : ℕ → ℝ} : InG g → InG fun n => -g n
  | floor {g : ℕ → ℝ} : InG g → InG fun n => (⌊g n⌋ : ℝ)
  | inv {g : ℕ → ℝ} : InG g → (∀ n, g n ≠ 0) → InG fun n => 1 / g n

/-- The lipogram map: delete every digit `7` from the decimal expansion. -/
def d (n : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 n).filter fun x => x ≠ 7)

/-- The question of mo-515601, in the affirmative. -/
theorem main : InG fun n => (d n : ℝ) := by
  sorry

end OMA.S_mo_515601
