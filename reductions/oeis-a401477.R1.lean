import OMAStatements.S_oeis_a401477

/-!
A mixed-power approach to sums of six 5-full numbers.
-/

namespace OMA.R_oeis_a401477_R1

open OMA.S_oeis_a401477

/-- Prime-power solubility of the mixed fifth- and sixth-power equation.

For p ≠ 5, either every residue is a fifth power, or p ≡ 1 modulo 5
and there are (p − 1) / 5 + 1 fifth-power residues. In the second case,
fivefold Cauchy–Davenport covers the field. For the zero residue one
can take 1 and −1, so there is a unit fifth-power coordinate for lifting.
For p = 5, take the sixth-power coordinate to be 1 and use that fifth
powers give all residues. The sixth-power coordinate is then nonsingular. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c d e f : ℕ,
    Nat.ModEq (p ^ k) (a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 + f ^ 6) n

/-- Uniform global representation for large locally soluble targets. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c d e f : ℕ,
      Nat.ModEq (p ^ k) (a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 + f ^ 6) n) →
    ∃ a b c d e f : ℕ, a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 + f ^ 6 = n

lemma full_of_power {a k : ℕ} (hk : 5 ≤ k) (ha : 0 < a ^ k) : IsFull 5 (a ^ k) := by
  refine ⟨ha, ?_⟩
  intro p hp hd
  exact pow_dvd_pow_of_dvd_of_le (hp.dvd_of_dvd_pow hd) hk

private lemma sum_filter_ne_zero (l : List ℕ) : (l.filter (· != 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401477.main := by
  intro localRep globalRep
  obtain ⟨N, hN⟩ := globalRep
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change n < N
  by_contra! hlarge
  obtain ⟨a, b, c, d, e, f, hsum⟩ := hN n hlarge (localRep n)
  let terms : List ℕ := [a ^ 5, b ^ 5, c ^ 5, d ^ 5, e ^ 5, f ^ 6]
  refine hn ⟨terms.filter (· != 0), ?_, ?_, ?_⟩
  · exact (List.length_filter_le _ _).trans (by rfl : terms.length ≤ 6)
  · intro x hx
    obtain ⟨hmem, hpos⟩ := List.mem_filter.mp hx
    have hxpos : 0 < x := Nat.pos_of_ne_zero (by simpa using hpos)
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact full_of_power (by decide) hxpos
  · rw [sum_filter_ne_zero]
    simpa [terms, Nat.add_assoc] using hsum

end OMA.R_oeis_a401477_R1
