import OMAStatements.S_opg_giugas_conjecture_on_primality

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction opg-giugas-conjecture-on-primality.R1. If `n` is prime then each `j` with
`1 ≤ j ≤ n - 1` is a unit mod `n`, so `j ^ (n - 1) = 1` by Fermat and the sum is
`n - 1 = -1`; this direction is proved below. The converse is split according to whether
`n` is squarefree (a counterexample must be a squarefree Giuga–Carmichael number). -/

namespace OMA.R_opg_giugas_conjecture_on_primality_R1

/-- Non-squarefree case of the converse. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Squarefree n →
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) = -1 → n.Prime

/-- Squarefree case of the converse (the open core of Giuga's conjecture). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n →
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) = -1 → n.Prime

theorem prime_sum (p : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.Icc 1 (p - 1), (j : ZMod p) ^ (p - 1)) = -1 := by
  have := Fact.mk hp
  have hterm : ∀ j ∈ Finset.Icc 1 (p - 1), (j : ZMod p) ^ (p - 1) = 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply ZMod.pow_card_sub_one_eq_one
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    show p - 1 + 1 - 1 = p - 1 by omega, Nat.cast_sub hp.one_le, ZMod.natCast_self]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_opg_giugas_conjecture_on_primality.main := by
  intro h1 h2 n hn
  constructor
  · intro hp
    exact prime_sum n hp
  · intro hs
    by_cases hsq : Squarefree n
    · exact h2 n hn hsq hs
    · exact h1 n hn hsq hs

end OMA.R_opg_giugas_conjecture_on_primality_R1
