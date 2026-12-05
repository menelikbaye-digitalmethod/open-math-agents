import OMAStatements.S_oeis_a292355

open OMA.S_oeis_a292355 Polynomial

private theorem halfTurn (j : ℕ) (c : Counts) (hc : Polygon (2^j) c) :
    symmetric (2^j) c := by
  let n : ℕ := 2^j
  have hpos : 0 < n := by dsimp [n]; positivity
  obtain ⟨outside, _, _, hdiv⟩ := hc
  change cyclotomic (2*n) ℚ ∣ edgePolynomial n c at hdiv
  have hdeg : (cyclotomic (2*n) ℚ).natDegree = n := by
    rw [natDegree_cyclotomic, show 2*n = 2^(j+1) by simp [n, pow_succ, Nat.mul_comm],
      Nat.totient_prime_pow_succ Nat.prime_two] <;> simp [n]
  have hlt : (edgePolynomial n c).natDegree ≤ n-1 := by
    unfold edgePolynomial
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_monomial_le _).trans
    simp only [Finset.mem_range] at hi
    omega
  have hz : edgePolynomial n c = 0 := by
    by_contra h
    have hle := natDegree_le_of_dvd hdiv h
    omega
  have hop (i : ℕ) (hi : i < n) : c i = c (i+n) := by
    have he := congrArg (fun p : Polynomial ℚ => p.coeff i) hz
    have hd : (c i : ℚ) - (c (i+n) : ℚ) = 0 := by
      simpa [edgePolynomial, finsetSum_coeff, coeff_monomial, hi] using he
    exact_mod_cast sub_eq_zero.mp hd
  refine ⟨n, hpos, by change n < 2*n; omega, ?_⟩
  funext i
  change (if i < 2*n then c ((i+n) % (2*n)) else 0) = c i
  by_cases hi : i < 2*n
  · rw [if_pos hi]
    by_cases h : i < n
    · rw [Nat.mod_eq_of_lt (by omega : i+n < 2*n)]
      exact (hop i h).symm
    · have hm : (i+n) % (2*n) = i-n := by
        rw [Nat.mod_eq_sub_mod (by omega : 2*n ≤ i+n)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hm]
      have he := hop (i-n) (by omega)
      rwa [Nat.sub_add_cancel (by omega : n ≤ i)] at he
  · rw [if_neg hi]
    exact (outside i (by change 2*n ≤ i; omega)).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a292355.main := by
  intro j _
  apply congrArg Set.ncard
  ext s
  constructor
  · rintro ⟨c, h, _, hs⟩
    exact ⟨c, h, trivial, hs⟩
  · rintro ⟨c, h, _, hs⟩
    exact ⟨c, h, halfTurn j c h, hs⟩
