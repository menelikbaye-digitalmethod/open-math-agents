import OMAStatements.S_oeis_a336397

open OMA.S_oeis_a336397

namespace OMA.A336397Proof

private def firstFactors : List ℕ :=
  [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 41, 61]

private def secondFactors : List ℕ :=
  [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 61, 83]

private def thirdFactors : List ℕ :=
  [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 41, 61]

/- The product, primality, and order certify the entire factor list. -/
private theorem certifyFactors {n : ℕ} {ps : List ℕ}
    (hprod : ps.prod = n) (hprime : ps.all (fun p => decide p.Prime) = true)
    (hsorted : ps.Pairwise (· ≤ ·)) : n.primeFactorsList = ps := by
  have h := Nat.primeFactorsList_unique hprod (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hprime p hp))
  exact h.symm.eq_of_sortedLE (Nat.primeFactorsList_sorted n) hsorted.sortedLE

private theorem firstFactorization : (439151400324000 : ℕ).primeFactorsList = firstFactors :=
  certifyFactors (by decide) (by decide) (by decide)

private theorem secondFactorization : (889013810412000 : ℕ).primeFactorsList = secondFactors :=
  certifyFactors (by decide) (by decide) (by decide)

private theorem thirdFactorization : (106713790278732000 : ℕ).primeFactorsList = thirdFactors :=
  certifyFactors (by decide) (by decide) (by decide)

private theorem primeAt_of_count {rank p : ℕ} (hp : p.Prime)
    (hr : Nat.count Nat.Prime p = rank - 1) : primeAt rank = p := by
  rw [primeAt, ← hr, Nat.nth_count hp]

set_option maxRecDepth 2048 in
private theorem conjugates :
    conjugate 439151400324000 = 439151400324000 ∧
    conjugate 889013810412000 = 106713790278732000 ∧
    conjugate 106713790278732000 = 889013810412000 := by
  have p1 : primeAt 1 = 2 := primeAt_of_count (by decide) (by decide)
  have p2 : primeAt 2 = 3 := primeAt_of_count (by decide) (by decide)
  have p3 : primeAt 3 = 5 := primeAt_of_count (by decide) (by decide)
  have p4 : primeAt 4 = 7 := primeAt_of_count (by decide) (by decide)
  have p6 : primeAt 6 = 13 := primeAt_of_count (by decide) (by decide)
  have p8 : primeAt 8 = 19 := primeAt_of_count (by decide) (by decide)
  have p11 : primeAt 11 = 31 := primeAt_of_count (by decide) (by decide)
  have p13 : primeAt 13 = 41 := primeAt_of_count (by decide) (by decide)
  have p18 : primeAt 18 = 61 := primeAt_of_count (by decide) (by decide)
  have p23 : primeAt 23 = 83 := primeAt_of_count (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [conjugate, primeRanks, firstFactorization]
    change ([18, 13, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1].map primeAt).prod =
      439151400324000
    simp only [List.map_cons, List.map_nil, p1, p2, p3, p4, p6, p8, p11, p13, p18]
    decide
  · rw [conjugate, primeRanks, secondFactorization]
    change
      ([18, 13, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1].map
        primeAt).prod = 106713790278732000
    simp only [List.map_cons, List.map_nil, p1, p2, p3, p4, p6, p8, p11, p13, p18]
    decide
  · rw [conjugate, primeRanks, thirdFactorization]
    change ([23, 18, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1].map primeAt).prod =
      889013810412000
    simp only [List.map_cons, List.map_nil, p1, p2, p3, p4, p6, p8, p11, p18, p23]
    decide

open scoped BigOperators in
private theorem sigmaFromFactors {n : ℕ} (hn : n ≠ 0) {ps : List ℕ}
    (h : n.primeFactorsList = ps) (k : ℕ) :
    ArithmeticFunction.sigma k n =
      ∏ p ∈ ps.toFinset, ∑ i ∈ Finset.range (ps.count p + 1), p ^ (i * k) := by
  simp only [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    ← Nat.toFinset_factors, ← Nat.primeFactorsList_count_eq, h]

private theorem firstOre : IsOre 439151400324000 := by
  refine ⟨by decide, ⟨2050, ?_⟩⟩
  rw [sigmaFromFactors (by decide) firstFactorization 0,
    sigmaFromFactors (by decide) firstFactorization 1]
  decide

private theorem secondOre : IsOre 889013810412000 := by
  refine ⟨by decide, ⟨2075, ?_⟩⟩
  rw [sigmaFromFactors (by decide) secondFactorization 0,
    sigmaFromFactors (by decide) secondFactorization 1]
  decide

private theorem thirdOre : IsOre 106713790278732000 := by
  refine ⟨by decide, ⟨5265, ?_⟩⟩
  rw [sigmaFromFactors (by decide) thirdFactorization 0,
    sigmaFromFactors (by decide) thirdFactorization 1]
  decide

end OMA.A336397Proof

open OMA.A336397Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a336397.main := by
  obtain ⟨hfirst, hsecond, hthird⟩ := conjugates
  exact ⟨⟨firstOre, hfirst.symm ▸ firstOre⟩,
    ⟨secondOre, hsecond.symm ▸ thirdOre⟩, ⟨thirdOre, hthird.symm ▸ secondOre⟩⟩
