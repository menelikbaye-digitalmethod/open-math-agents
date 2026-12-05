import OMAStatements.S_oeis_a309581

-- Reduction oeis-a309581.R1 of OEIS A309581: primes p with 2 zeros in a fundamental period of the Pell numbers mod p
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A309581: density `5/12 = 1/4 + 1/6`, by residue classes modulo 8

Write `z(p)` for the number of zeros of the Pell numbers in a fundamental period modulo `p`.

* `H1`: every prime `p ≡ 3 (mod 8)` has `z(p) = 2` (the statement file records that the entry
  notes this).
* `H2`: a prime with `z(p) = 2` is `≡ 1` or `3 (mod 8)`; that is, `2` and the primes
  `≡ 5, 7 (mod 8)` never have two zeros.
* `H3`: the primes `≡ 3 (mod 8)` have density `1/4` in the primes.
* `H4`: the primes `p ≡ 1 (mod 8)` with `z(p) = 2` have density `1/6` in the primes. This is the
  part of the conjecture that is not a statement about a whole residue class.

`H1` and `H2` are statements about individual primes, `H3` is the equidistribution of primes in
one class modulo 8, and `H4` is the remaining density.

The reduction proves the rest: by `H1` and `H2` the terms up to `x` are exactly the disjoint
union of the primes `≡ 3 (mod 8)` up to `x` and the primes `≡ 1 (mod 8)` up to `x` with two
zeros; both sets are finite, so the counts add, and the two limits add to `1/4 + 1/6 = 5/12`.
-/

namespace OMA.R_oeis_a309581_R1

open OMA.S_oeis_a309581 Filter

/-- Primes `≡ 3 (mod 8)` have exactly two zeros. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 3 → zeros p = 2

/-- Primes with exactly two zeros are `≡ 1` or `3 (mod 8)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → zeros p = 2 → p % 8 = 1 ∨ p % 8 = 3

/-- The primes `≡ 3 (mod 8)` have density `1/4` in the primes. -/
def H3 : Prop :=
  Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 3} : ℝ) / (primeCount x : ℝ))
    atTop (nhds (1 / 4))

/-- The primes `≡ 1 (mod 8)` with exactly two zeros have density `1/6` in the primes. -/
def H4 : Prop :=
  Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} : ℝ) / (primeCount x : ℝ))
    atTop (nhds (1 / 6))

/-- The terms up to `x` split into the two residue classes. -/
lemma count_split (h1 : H1) (h2 : H2) (x : ℕ) :
    count x = Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 3} +
      Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} := by
  have heq : {p : ℕ | p ≤ x ∧ InSeq p} =
      {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 3} ∪
        {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, InSeq]
    constructor
    · rintro ⟨hle, hp, hz⟩
      rcases h2 p hp hz with h | h
      · exact Or.inr ⟨hle, hp, h, hz⟩
      · exact Or.inl ⟨hle, hp, h⟩
    · rintro (⟨hle, hp, h⟩ | ⟨hle, hp, _, hz⟩)
      · exact ⟨hle, hp, h1 p hp h⟩
      · exact ⟨hle, hp, hz⟩
  have hdisj : Disjoint {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 3}
      {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} := by
    rw [Set.disjoint_left]
    rintro p ⟨_, _, h3⟩ ⟨_, _, h1', _⟩
    omega
  have hfin1 : {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 3}.Finite :=
    (Set.finite_Iic x).subset fun p hp => hp.1
  have hfin2 : {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2}.Finite :=
    (Set.finite_Iic x).subset fun p hp => hp.1
  unfold count
  rw [heq, Set.ncard_union_eq hdisj hfin1 hfin2]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a309581.main := by
  intro h1 h2 h3 h4
  have h := h3.add h4
  have e : (1 / 4 + 1 / 6 : ℝ) = 5 / 12 := by norm_num
  rw [e] at h
  refine h.congr fun x => ?_
  rw [count_split h1 h2 x]
  push_cast
  ring

end OMA.R_oeis_a309581_R1
