import OMAStatements.S_arxiv_2607_23004

-- Reduction arxiv-2607.23004.R1 of the exact value of t(N) in Erdős Problem #272
-- Credit: Opus research team (Left to Solve), claude-opus-5-5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Conjecture 1.3 of arXiv:2607.23004 (Z. Yang, 2026) says t(N) = C(N,2) + 1 + ⌊(N-1)/4⌋, where t(N)
-- is the largest family of distinct subsets of {1, …, N} any two of which meet in a nonempty
-- arithmetic progression. A family is starred if all its members share an element. It splits into:
--
-- * H1 (attainment, provable): Szabó's family (Szabó, European J. Combin. 20 (1999) 429–444, §5;
--   arXiv:2607.23004 Thm 1.2): with m = ⌈N/2⌉ and k = ⌊(N-1)/4⌋, the sets of size at most 3
--   through m except the 2k triples {m-2d, m, m+d}, {m-d, m, m+2d}, plus, for 1 ≤ d ≤ k, the
--   5-term progression {m-2d, …, m+2d} and its two 4-term sub-progressions through m.
--   A Lean proof of H1 is filed as its step.
-- * H2 (small N, known): t(N) = C(N,2) + 1 + ⌊(N-1)/4⌋ for 3 ≤ N ≤ 12 is Thm 1.1 of
--   arXiv:2607.23004 (exhaustive computer search, max clique over the nonempty subsets);
--   N = 1, 2 are immediate (bounds 1 and 2).
-- * H3 (starred families, known): Thm 1.4 of arXiv:2607.23004: every starred family has at most
--   C(N,2) + 1 + ⌊(N-1)/4⌋ members, for every N (computer-assisted: an exact dynamic program for
--   parameters up to 500 and an analytic tail). Only N ≥ 13 is needed here.
-- * H4 (families with no common element, N ≥ 13): the open part. Szabó's kernel problem
--   (Problem 7.1 of arXiv:2607.23004: some extremal family is starred) would give it (Cor 5.4).

namespace OMA.R_arxiv_2607_23004_R1

open OMA.S_arxiv_2607_23004

/-- Attainment: for every N ≥ 1 some arithmetic intersection family in {1, …, N} has exactly
C(N,2) + 1 + ⌊(N-1)/4⌋ members. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset (Finset ℕ), IsArithInterFamily N A ∧ A.card = N.choose 2 + 1 + (N - 1) / 4

/-- Upper bound for 1 ≤ N ≤ 12 (arXiv:2607.23004, Thm 1.1, for 3 ≤ N ≤ 12). -/
def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N ≤ 12 →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → A.card ≤ N.choose 2 + 1 + (N - 1) / 4

/-- Upper bound for starred families, N ≥ 13 (arXiv:2607.23004, Thm 1.4). -/
def H3 : Prop :=
  ∀ N : ℕ, 13 ≤ N →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → (∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

/-- Upper bound for families with no common element, N ≥ 13 (open). -/
def H4 : Prop :=
  ∀ N : ℕ, 13 ≤ N →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2607_23004.main := by
  intro h1 h2 h3 h4 N hN
  refine ⟨h1 N hN, fun A hA => ?_⟩
  by_cases hs : N ≤ 12
  · exact h2 N hN hs A hA
  · by_cases hx : ∃ x : ℕ, ∀ S ∈ A, x ∈ S
    · exact h3 N (by omega) A hA hx
    · exact h4 N (by omega) A hA hx

end OMA.R_arxiv_2607_23004_R1
