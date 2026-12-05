import OMAStatements.S_oeis_a373633

-- Reduction oeis-a373633.R1 of A373633: Positive integers that cannot be written as a sum of a practical number and a 15-gonal number.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373633_R1

open OMA.S_oeis_a373633 Finset

-- Margenstern's multiplicative lemma for practical numbers:
-- M. Margenstern, Les nombres pratiques: theorie, observations et conjectures,
-- Journal of Number Theory 37 (1991), 1-36, Proposition 2
-- (generalizing B. M. Stewart, Amer. J. Math. 76 (1954), 779-785, and W. Sierpinski, 1955).
def H1 : Prop :=
  ∀ m q : ℕ, IsPractical m → 0 < q →
    q ≤ (∑ d ∈ m.divisors, d) + 1 → IsPractical (m * q)

-- Finite divisor-sum gap certificate excluding the proposed largest exception 1486748:
-- every valid 15-gonal remainder has a gap below its small-divisor sum.
def H2 : Prop :=
  ∀ k : ℕ, k < 479 → ∃ m : ℕ,
    m ≤ 1486748 - polygonal k ∧
    (∑ d ∈ (range (m + 1)).filter (· ∣ 1486748 - polygonal k), d) < m

-- Open arithmetic covering problem for integers above 1486748, with the practical-number
-- subset-sum predicate replaced by explicit factor-chain divisor-sum inequalities.
-- By Stewart (1954) and Sierpinski (1955), this is equivalent to representability of all n > 1486748.
def H3 : Prop :=
  ∀ n : ℕ, 1486748 < n → ∃ k : ℕ, ∃ fs : List ℕ,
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

lemma endpoint_not_representable (h : H2) : ¬ IsRepresentable 1486748 := by
  rintro ⟨p, k, hp, he⟩
  have hk : k < 479 := by
    by_contra! hk
    have hmul := Nat.mul_le_mul hk (show 6216 ≤ 13 * k - 11 by omega)
    unfold polygonal at he
    omega
  obtain ⟨m, hm, hgap⟩ := h k hk
  rw [show 1486748 - polygonal k = p by omega] at hm hgap
  obtain ⟨s, hs, hsum⟩ := hp.2 m hm
  apply hgap.not_ge
  rw [← hsum]
  apply sum_le_sum_of_subset
  intro d hd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (hsum ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd)),
    Nat.dvd_of_mem_divisors (hs hd)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373633.main := by
  intro h1 h2 h3
  refine ⟨⟨by omega, endpoint_not_representable h2⟩, ?_⟩
  intro n hn
  by_contra! hlarge
  obtain ⟨k, fs, he, hfs⟩ := h3 n hlarge
  exact hn.2 ⟨fs.prod, k, chain_practical h1 fs hfs, he⟩

end OMA.R_oeis_a373633_R1
