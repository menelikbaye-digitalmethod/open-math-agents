import OMAStatements.S_oeis_a373611

-- Reduction oeis-a373611.R1 of A373611: Positive integers that cannot be written as a sum of a practical number and a nonagonal number.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373611_R1

open OMA.S_oeis_a373611 Finset

-- Margenstern's multiplicative lemma for practical numbers:
-- M. Margenstern, Les nombres pratiques: theorie, observations et conjectures,
-- Journal of Number Theory 37 (1991), 1-36, Proposition 2.
-- This generalizes the Stewart--Sierpinski criterion (1954, 1955).
def H1 : Prop :=
  ∀ m q : ℕ, IsPractical m → 0 < q →
    q ≤ (∑ d ∈ m.divisors, d) + 1 → IsPractical (m * q)

-- Finite arithmetic certificate at the proposed last exception.
-- For each possible nonagonal summand, the small divisors of the remainder
-- have total less than some number that practicality would have to represent.
def H2 : Prop :=
  ∀ k : ℕ, k < 306 → ∃ m : ℕ,
    m ≤ 325808 - polygonal k ∧
    (∑ d ∈ (range (m + 1)).filter (· ∣ 325808 - polygonal k), d) < m

-- The open arithmetic covering step: find a nonagonal summand and a list
-- of factors satisfying explicit divisor-sum growth inequalities.
-- There are no subset-sum or practical-number predicates in this step.
def H3 : Prop :=
  ∀ n : ℕ, 325808 < n → ∃ k : ℕ, ∃ fs : List ℕ,
    fs.prod + polygonal k = n ∧
    ∀ i (hi : i < fs.length),
      0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma chain_practical (h : H1) (fs : List ℕ)
    (hfs : ∀ i (hi : i < fs.length),
      0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) :
    IsPractical fs.prod := by
  have pref : ∀ i, i ≤ fs.length → IsPractical (fs.take i).prod := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using practical_one
    | succ i ih =>
      intro hi
      have hi' : i < fs.length := by omega
      have hstep := h (fs.take i).prod fs[i] (ih (by omega))
        (hfs i hi').1 (hfs i hi').2
      rw [List.prod_take_succ fs i hi']
      exact hstep
  simpa using pref fs.length le_rfl

lemma endpoint_not_representable (h : H2) : ¬ IsRepresentable 325808 := by
  rintro ⟨p, k, hp, he⟩
  have hk : k < 306 := by
    by_contra! hk
    have hmul := Nat.mul_le_mul hk (show 2137 ≤ 7 * k - 5 by omega)
    unfold polygonal at he
    omega
  obtain ⟨m, hm, hgap⟩ := h k hk
  rw [show 325808 - polygonal k = p by omega] at hm hgap
  obtain ⟨s, hs, hsum⟩ := hp.2 m hm
  apply hgap.not_ge
  rw [← hsum]
  apply sum_le_sum_of_subset
  intro d hd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (hsum ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd)),
    Nat.dvd_of_mem_divisors (hs hd)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373611.main := by
  intro h1 h2 h3
  refine ⟨⟨by omega, endpoint_not_representable h2⟩, ?_⟩
  intro n hn
  by_contra! hlarge
  obtain ⟨k, fs, he, hfs⟩ := h3 n hlarge
  exact hn.2 ⟨fs.prod, k, chain_practical h1 fs hfs, he⟩

end OMA.R_oeis_a373611_R1
