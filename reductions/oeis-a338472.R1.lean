import OMAStatements.S_oeis_a338472

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction oeis-a338472.R1. Write `S p = 1 + ∑_{j=1}^{(p-1)/2} 2 (2j)^(p-1)`. If `p` is an odd
prime then every `2j` is a unit mod `p`, so by Fermat each term is `2` and `S p ≡ 1 + (p - 1) ≡ 0`;
this direction is proved below. The converse is split by the parity of `p`. -/

namespace OMA.R_oeis_a338472_R1

/-- Even `p`: the divisibility forces an odd prime (it never holds). -/
def H1 : Prop :=
  ∀ p : ℕ, 2 ≤ p → Even p →
    p ∣ 1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), 2 * (2 * j) ^ (p - 1) → Nat.Prime p ∧ p ≠ 2

/-- Odd `p`: the divisibility forces `p` to be prime (the open core). -/
def H2 : Prop :=
  ∀ p : ℕ, 2 ≤ p → Odd p →
    p ∣ 1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), 2 * (2 * j) ^ (p - 1) → Nat.Prime p

theorem odd_prime_dvd (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) :
    p ∣ 1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), 2 * (2 * j) ^ (p - 1) := by
  have := Fact.mk hp
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).mp he) h2
    · exact Nat.odd_iff.mp ho
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hterm : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2), (2 : ZMod p) * (2 * (j : ZMod p)) ^ (p - 1) = 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hne : (2 * (j : ZMod p)) ≠ 0 := by
      have : ((2 * j : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact_mod_cast this
    rw [ZMod.pow_card_sub_one_eq_one hne, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
  simp only [nsmul_eq_mul]
  have : (((p - 1) / 2 + 1 - 1 : ℕ) : ZMod p) * 2 = ((p - 1 : ℕ) : ZMod p) := by
    have e : (p - 1) / 2 + 1 - 1 = (p - 1) / 2 := by omega
    have e2 : (p - 1) / 2 * 2 = p - 1 := by omega
    rw [e, show ((2 : ZMod p)) = ((2 : ℕ) : ZMod p) by norm_num, ← Nat.cast_mul, e2]
  rw [this]
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]
    ring
  rw [hp1]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338472.main := by
  intro h1 h2 p hp
  constructor
  · intro hd
    rcases Nat.even_or_odd p with he | ho
    · exact h1 p hp he hd
    · refine ⟨h2 p hp ho hd, ?_⟩
      rintro rfl
      exact absurd ho (by decide)
  · rintro ⟨hpr, hp2⟩
    exact odd_prime_dvd p hpr hp2

end OMA.R_oeis_a338472_R1
