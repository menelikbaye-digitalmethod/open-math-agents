import OMAStatements.S_oeis_a351494

-- Reduction of A351494. Credit: @perturbedmuffin
namespace OMA.R_oeis_a351494_R1

/-- The quadratic in the prime-pair parametrization has no rational root when
the discriminant 4(n+1) is nonsquare. Complete the square at a putative root. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ IsSquare (n + 1) →
    ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0

/-- The one-witness case of Schinzel's hypothesis H for the particular
linear and quadratic polynomials needed here. The hypotheses express
irreducibility of the quadratic and the absence of a fixed prime divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) →
    (∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧
      ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) →
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime

/-- At k = d the two values are 1 and -1 modulo d. -/
lemma admissible (n d : ℕ) (hd : d.Prime) :
    ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1 := by
  refine ⟨d, hd.pos, ?_, ?_⟩
  · intro h
    exact hd.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left d n)).mpr h)
  · intro h
    have hsum : d ∣ n * d ^ 2 + 2 * d := by
      exact ⟨n * d + 2, by ring⟩
    have hpos : 1 ≤ n * d ^ 2 + 2 * d := by have := hd.pos; omega
    have hdiv : d ∣ (n * d ^ 2 + 2 * d - 1) + 1 := by
      rwa [Nat.sub_add_cancel hpos]
    exact hd.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdiv)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351494.main := by
  intro h1 h2 n hn hzero
  by_contra hns
  obtain ⟨k, hk, hq, hp⟩ := h2 n hn (h1 n hn hns) (admissible n)
  have hpos : 1 ≤ n * k ^ 2 + 2 * k := by omega
  have hid : n * (n * k ^ 2 + 2 * k - 1 + 1) + 1 = (n * k + 1) ^ 2 := by
    rw [Nat.sub_add_cancel hpos]
    ring
  have hne : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ n * (p + 1) + 1 = q ^ 2}.Nonempty :=
    ⟨_, hp, _, hq, hid⟩
  have hprime : (OMA.S_oeis_a351494.a n).Prime := (Nat.sInf_mem hne).1
  exact hprime.ne_zero hzero

end OMA.R_oeis_a351494_R1
