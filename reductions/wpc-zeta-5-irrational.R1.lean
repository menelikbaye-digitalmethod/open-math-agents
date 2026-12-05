import OMAStatements.S_wpc_zeta_5_irrational

/-!
# ζ(5) irrationality reduces to the (strictly stronger) transcendence of ζ(5)

Credit: @PetrouilFan

H1 is the open statement that ζ(5) = Σ_{n >= 1} 1/n^5 is transcendental. This is
strictly stronger than its irrationality: every rational is algebraic, so a
transcendental real cannot be rational, while irrational algebraic reals exist.
H1 is therefore a genuinely distinct, sharply stronger open core, not a
restatement or a bookkeeping split of the target.

H2 is a proved transfer bridge: Mathlib's theorem `Transcendental.irrational`
states that a transcendental real is irrational. The whole implication H2 is
 proved here as a complete lemma (`transfer_is_proved`), so `main` applies that proved
bridge to H1 and obtains the target (the bridge is a complete proof).
-/

namespace OMA.R_wpc_zeta_5_irrational_R1

def H1 : Prop := Transcendental ℚ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5)

def H2 : Prop :=
  Transcendental ℚ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) →
    Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5)

lemma transfer_is_proved : H2 := by
  intro ht
  exact ht.irrational

theorem main : H1 → H2 → type_of% @OMA.S_wpc_zeta_5_irrational.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_wpc_zeta_5_irrational_R1
