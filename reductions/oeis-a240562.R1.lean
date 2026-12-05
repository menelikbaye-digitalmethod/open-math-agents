import OMAStatements.S_oeis_a240562

-- Reduction oeis-a240562.R1 of A240562: Integers whose squares are in A000073 (tribonacci numbers).
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a240562_R1

open OMA.S_oeis_a240562

-- The cubic norm invariant of three consecutive Tribonacci numbers.
-- For a root t of t^3 - t^2 - t - 1, the polynomial below is
-- Norm(a + (c - b) * t + b * t^2). Its value is preserved by
-- (a, b, c) ↦ (b, c, a + b + c), and its initial value is 1.
def H1 : Prop :=
  ∀ n : ℕ,
    (tribonacci n : ℤ) ^ 3 +
      2 * (tribonacci n : ℤ) ^ 2 * (tribonacci (n + 1) : ℤ) +
      (tribonacci n : ℤ) ^ 2 * (tribonacci (n + 2) : ℤ) +
      2 * (tribonacci n : ℤ) * (tribonacci (n + 1) : ℤ) ^ 2 -
      2 * (tribonacci n : ℤ) * (tribonacci (n + 1) : ℤ) *
        (tribonacci (n + 2) : ℤ) -
      (tribonacci n : ℤ) * (tribonacci (n + 2) : ℤ) ^ 2 +
      2 * (tribonacci (n + 1) : ℤ) ^ 3 -
      2 * (tribonacci (n + 1) : ℤ) * (tribonacci (n + 2) : ℤ) ^ 2 +
      (tribonacci (n + 2) : ℤ) ^ 3 = 1

-- The remaining Diophantine step: finiteness of nonnegative integral
-- points on an explicit sextic norm surface. No recurrence or index
-- occurs here. This is an open sufficient condition, not a claimed
-- application of a general theorem about integral points on curves.
def H2 : Prop :=
  Set.Finite {p : ℕ × ℕ × ℕ |
    ((p.1 : ℤ) ^ 2) ^ 3 +
      2 * ((p.1 : ℤ) ^ 2) ^ 2 * (p.2.1 : ℤ) +
      ((p.1 : ℤ) ^ 2) ^ 2 * (p.2.2 : ℤ) +
      2 * (p.1 : ℤ) ^ 2 * (p.2.1 : ℤ) ^ 2 -
      2 * (p.1 : ℤ) ^ 2 * (p.2.1 : ℤ) * (p.2.2 : ℤ) -
      (p.1 : ℤ) ^ 2 * (p.2.2 : ℤ) ^ 2 +
      2 * (p.2.1 : ℤ) ^ 3 -
      2 * (p.2.1 : ℤ) * (p.2.2 : ℤ) ^ 2 +
      (p.2.2 : ℤ) ^ 3 = 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240562.main := by
  intro h1 h2
  have hf := Set.Finite.image (fun p : ℕ × ℕ × ℕ => p.1) h2
  apply hf.subset
  intro k hk
  obtain ⟨n, hn⟩ := hk
  refine ⟨(k, tribonacci (n + 1), tribonacci (n + 2)), ?_, rfl⟩
  have hi := h1 n
  rw [← hn] at hi
  simpa only [Set.mem_ofPred_eq, Nat.cast_pow] using hi

end OMA.R_oeis_a240562_R1
