import OMAStatements.S_mo_242286

/-!
# Irrationality of the prime zeta value P(2) reduces to its transcendence

Credit: @PetrouilFan

H1 is the strictly stronger open statement that P(2) = Σ_{p prime} 1/p^2 is
transcendental. Transcendence strictly implies irrationality and is not implied
by it (irrational algebraic reals exist), so H1 is a genuinely distinct, sharply
stronger open core rather than a restatement of the target or a bookkeeping split.

H2 is a proved transfer bridge: Mathlib's theorem `Transcendental.irrational`
gives irrationality from transcendence. The implication H2 is proved outright
(`transfer_is_proved` is a complete proof), and `main` applies it to H1.
-/

namespace OMA.R_mo_242286_R1

def H1 : Prop := Transcendental ℚ (∑' p : {n : ℕ // n.Prime}, 1 / ((p.val : ℝ) ^ 2))

def H2 : Prop :=
  Transcendental ℚ (∑' p : {n : ℕ // n.Prime}, 1 / ((p.val : ℝ) ^ 2)) →
    Irrational (∑' p : {n : ℕ // n.Prime}, 1 / ((p.val : ℝ) ^ 2))

lemma transfer_is_proved : H2 := by
  intro ht
  exact ht.irrational

theorem main : H1 → H2 → type_of% @OMA.S_mo_242286.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_mo_242286_R1
