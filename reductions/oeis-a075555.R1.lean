import OMAStatements.S_oeis_a075555

/-!
# Reduction R1 for oeis-a075555

The square case is settled here. If `n = m ^ 2` and `p + m ^ 2 = r ^ 2` with `p` prime,
then `r = m + d` with `d ≥ 1` and `p = d (2m + d)`, so `d = 1` and `p = 2m + 1`. Hence for
square `n` a prime exists exactly when `2m + 1` is prime (take `p = 2m + 1`, `r = m + 1`).
What remains is that every non-square `n` has a prime `p` with `p + n` a square. It is split
by the parity of `n`.
-/

namespace OMA.R_oeis_a075555_R1

/-- Even non-squares. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → (¬ ∃ m : ℕ, n = m ^ 2) → ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

/-- Odd non-squares. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

theorem square_case (m p r : ℕ) (hp : p.Prime) (h : p + m ^ 2 = r ^ 2) : p = 2 * m + 1 := by
  have hrm : m < r := by
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 2
    have := hp.pos
    omega
  obtain ⟨d, rfl⟩ : ∃ d, r = m + d := ⟨r - m, by omega⟩
  have hd : 1 ≤ d := by omega
  have hpd : p = d * (2 * m + d) := by
    have : p + m ^ 2 = d * (2 * m + d) + m ^ 2 := by rw [h]; ring
    omega
  rw [hpd] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨hdp, h1⟩ | ⟨_, h1⟩
  · have : d = 1 := by omega
    rw [this] at hdp
    exact absurd hdp Nat.not_prime_one
  · rw [hpd, h1]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075555.main := by
  intro h1 h2 n
  constructor
  · intro hno
    by_cases hsq : ∃ m : ℕ, n = m ^ 2
    · obtain ⟨m, rfl⟩ := hsq
      refine ⟨m, rfl, fun hp => hno ⟨2 * m + 1, m + 1, hp, by ring⟩⟩
    · exfalso
      rcases Nat.even_or_odd n with he | ho
      · exact hno (h1 n he hsq)
      · exact hno (h2 n ho hsq)
  · rintro ⟨m, rfl, hm⟩ ⟨p, r, hp, hpr⟩
    exact hm (square_case m p r hp hpr ▸ hp)

end OMA.R_oeis_a075555_R1
