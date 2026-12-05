import OMAStatements.S_oeis_a217696

open scoped BigOperators

namespace OMA.S_oeis_a217696

private theorem infinitePrimeThreeModFour :
    (Set.ofPred primeThreeModFour).Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)

private theorem existsQualifyingIndex (p : ℕ) (hp : primeThreeModFour p) :
    ∃ k, qualifies p k := by
  classical
  obtain ⟨hpPrime, hpMod⟩ := hp
  -- Form the product of all smaller primes in the required residue class.
  let smaller := (Finset.range p).filter primeThreeModFour
  let L := ∏ r ∈ smaller, r
  have memSmaller (r : ℕ) : r ∈ smaller ↔ r < p ∧ primeThreeModFour r := by
    simp [smaller]
  have hLpos : 0 < L :=
    Finset.prod_pos fun r hr => ((memSmaller r).mp hr).2.1.pos
  have hpL : p.Coprime L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hrLt, hrPrime, _⟩ := (memSmaller r).mp hr
    exact hpPrime.coprime_iff_not_dvd.mpr fun hd =>
      (Nat.not_lt_of_ge (Nat.le_of_dvd hrPrime.pos hd)) hrLt
  have hLodd : Odd L := by
    apply Nat.coprime_two_left.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    have hrMod := ((memSmaller r).mp hr).2.2
    exact Nat.coprime_two_left.mpr ⟨r / 2, by omega⟩
  -- Dirichlet applies to 2L-p modulo 4L, a residue coprime to both L and 4.
  let residue : ℤ := 2 * (L : ℤ) - p
  have hResidueMod : residue ≡ 3 [ZMOD 4] := by
    obtain ⟨u, hu⟩ := hLodd
    unfold Int.ModEq residue
    omega
  have hCoprimeL : IsCoprime residue (L : ℤ) := by
    have h : IsCoprime (p : ℤ) (L : ℤ) := by simpa using hpL
    obtain ⟨x, y, hxy⟩ := h
    refine ⟨-x, y + 2 * x, ?_⟩
    dsimp [residue]
    linear_combination hxy
  have hCoprimeFour : IsCoprime residue (4 : ℤ) := by
    have h : residue % 4 = 3 := by simpa [Int.ModEq] using hResidueMod
    refine ⟨-1, (residue + 1) / 4, ?_⟩
    omega
  obtain ⟨q, hqGt, hqPrime, hqCongruence⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (2 * p) (q := 4 * L) (by omega)
      (by push_cast; exact hCoprimeFour.mul_right hCoprimeL)
  have hqMod : q % 4 = 3 := by
    have hd : (4 : ℤ) ∣ ↑(4 * L) := ⟨(L : ℤ), by push_cast; ring⟩
    have h := (hqCongruence.of_dvd hd).trans hResidueMod
    exact_mod_cast h
  let k := (p + q - 2) / 4
  have hSum : p + q = 4 * k + 2 := by
    dsimp [k]
    omega
  refine ⟨k, by dsimp [k]; omega, ⟨hpPrime, hpMod⟩, ⟨q, hqPrime, hSum⟩, ?_⟩
  -- Every smaller eligible r divides the total and hence its own complement.
  intro r hrLt hr ⟨t, htPrime, htSum⟩
  have hrL : r ∣ L := Finset.dvd_prod_of_mem _ ((memSmaller r).mpr ⟨hrLt, hr⟩)
  have hrModulus : (r : ℤ) ∣ ↑(4 * L) := by
    exact_mod_cast dvd_mul_of_dvd_right hrL 4
  have hrDifference : (r : ℤ) ∣ (q : ℤ) - residue :=
    Int.modEq_iff_dvd.mp (hqCongruence.of_dvd hrModulus).symm
  have hrTwiceL : (r : ℤ) ∣ 2 * (L : ℤ) :=
    dvd_mul_of_dvd_right (by exact_mod_cast hrL) 2
  have hrSum : r ∣ p + q := by
    have hEq : (p : ℤ) + (q : ℤ) = ((q : ℤ) - residue) + 2 * (L : ℤ) := by
      dsimp [residue]
      ring
    have h : (r : ℤ) ∣ (p : ℤ) + (q : ℤ) := hEq ▸ hrDifference.add hrTwiceL
    exact_mod_cast h
  rw [hSum, ← htSum] at hrSum
  have hrT : r ∣ t := (Nat.dvd_add_iff_right (dvd_refl r)).mpr hrSum
  have hrEq : r = t := (Nat.prime_dvd_prime_iff_eq hr.1 htPrime).mp hrT
  omega

end OMA.S_oeis_a217696

theorem OMA.solution : type_of% @OMA.S_oeis_a217696.main := by
  classical
  open OMA.S_oeis_a217696 in
  intro n hn
  have hp : primeThreeModFour (prime n) :=
    Nat.nth_mem_of_infinite infinitePrimeThreeModFour (n - 1)
  have hk : 1 ≤ n ∧ ∃ k, qualifies (prime n) k := ⟨hn, existsQualifyingIndex _ hp⟩
  exact ⟨Nat.find hk.2, by rw [a, dif_pos hk]⟩
