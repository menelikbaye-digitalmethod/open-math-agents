import OMAStatements.S_oeis_a084562

-- Reduction oeis-a084562.R1 of A084562: Even numbers having no more than two partitions into two odd primes.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a084562_R1

-- A084562: even numbers with at most two partitions into two odd primes. The merged target is
-- `∀ n, Even n → numPartitions n ≤ 2 → n ≤ 68`, i.e. 68 is the last term.
-- Exhaustive exact arithmetic in Python over the statement's own definition reproduces the published
-- list exactly: the even n in [2, 20000] with at most two partitions are
-- 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68
-- (partition counts 0,0,1,1,2,1,2,2,2,2,2,2,2,2), and 22, 24, 26, 30 already have three or more.
-- H1 is the small window as a biconditional, so it pins the term set below 2000 to the published
-- fourteen terms. H2 is the window 2000 < n <= 20000, also exhaustively checked. H3 is the open
-- tail: every even n above 20000 has at least three partitions into two odd primes. Proving H3 is
-- the whole content of the conjecture; it is Goldbach-strength, beyond a bounded case check.
-- main closes the target from H3 by contraposition, so nothing beyond the hypotheses is needed.

def H1 : Prop :=
  ∀ n : ℕ, Even n → n ≤ 2000 →
    (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 2000 < n → n ≤ 20000 →
    OMA.S_oeis_a084562.numPartitions n ≤ 2 → n ≤ 68

def H3 : Prop :=
  ∀ n : ℕ, Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084562.main := by
  intro h1 h2 h3 n hEven hLe
  by_contra h
  by_cases hb1 : n ≤ 2000
  · have hmem := (h1 n hEven hb1).mp hLe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · by_cases hb2 : n ≤ 20000
    · exact absurd (h2 n hEven (Nat.not_le.mp hb1) hb2 hLe) h
    · exact absurd hLe (Nat.not_le_of_gt (Nat.lt_of_succ_le (h3 n hEven (Nat.not_le.mp hb2))))

end OMA.R_oeis_a084562_R1
