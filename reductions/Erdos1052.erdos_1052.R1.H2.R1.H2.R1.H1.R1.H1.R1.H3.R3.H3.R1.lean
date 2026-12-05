import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3

/-!
Split the simple odd primes outside the nine allowed small primes according to
whether their successor is divisible by the repeated prime r. The exact
supplier count bounds the first group by the exponent of r. The other group
can be studied with that exponent bounded. Subbarao and Warren's Theorem 4,
as proved in the imported first reduction, then gives finiteness at each rank.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1

/-- Bound the multiplicity of the distinguished repeated prime. -/
def H1 : Prop := ∀ r : Fin 280000, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∀ p ∈ n.primeFactors, ¬r.val^2 ∣ p^(n.factorization p)+1) →
    n.factorization r.val =
      (((n.primeFactors.erase 2).erase r.val).filter (fun p => r.val ∣ p^(n.factorization p)+1)).card →
    n.factorization r.val ≤ E

/-- With the multiplicity bounded, control the simple large primes whose
successors do not supply the distinguished repeated prime. -/
def H2 : Prop := ∀ (r : Fin 280000) (E : ℕ), ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∀ p ∈ n.primeFactors, ¬r.val^2 ∣ p^(n.factorization p)+1) →
    n.factorization r.val =
      (((n.primeFactors.erase 2).erase r.val).filter (fun p => r.val ∣ p^(n.factorization p)+1)).card →
    n.factorization r.val ≤ E →
    (n.primeFactors.filter (fun q => 1899 ≤ q ∧ n.factorization q = 1 ∧ ¬r.val ∣ q + 1)).card ≤ B

theorem rank_bound {n r : ℕ} {S : Finset ℕ} (hr : r ∈ S)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hcount : n.factorization r =
      (((n.primeFactors.erase 2).erase r).filter (fun q => r ∣ q^(n.factorization q)+1)).card) :
    n.primeFactors.card ≤ 9 + S.card + n.factorization r +
      (n.primeFactors.filter (fun q => 1899 ≤ q ∧ n.factorization q = 1 ∧ ¬r ∣ q+1)).card := by
  let core : Finset ℕ := {2, 3, 5, 7, 19, 31, 223, 991, 1783}
  let suppliers := ((n.primeFactors.erase 2).erase r).filter (fun q => r ∣ q^(n.factorization q)+1)
  let others := n.primeFactors.filter (fun q => 1899 ≤ q ∧ n.factorization q = 1 ∧ ¬r ∣ q+1)
  have cover : n.primeFactors ⊆ ((core ∪ S) ∪ suppliers) ∪ others := by
    intro q hq
    obtain ⟨hqprime, hqdvd, hn⟩ := Nat.mem_primeFactors.mp hq
    by_cases hsmallq : q < 1899
    · have hc : q ∈ core := by
        simpa [core] using hsmall q hqprime hqdvd hsmallq
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    by_cases hqs : q ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hqs))
    have hq2 : q ≠ 2 := by omega
    have hqr : q ≠ r := fun eq => hqs (eq.symm ▸ hr)
    have hone : n.factorization q = 1 := by
      have hpos := hqprime.factorization_pos_of_dvd hn hqdvd
      by_contra h
      exact hqs ((hs q).2 ⟨hqprime,hq2,(hqprime.pow_dvd_iff_le_factorization hn).2 (by omega)⟩)
    by_cases hdvd : r ∣ q+1
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hq2,hq⟩⟩,
        by simpa [hone] using hdvd⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by omega, hone, hdvd⟩)
  have hcore : core.card = 9 := by decide
  calc
    n.primeFactors.card ≤ (((core ∪ S) ∪ suppliers) ∪ others).card := Finset.card_le_card cover
    _ ≤ ((core ∪ S) ∪ suppliers).card + others.card := Finset.card_union_le _ _
    _ ≤ (core ∪ S).card + suppliers.card + others.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ core.card + S.card + suppliers.card + others.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ = _ := by rw [hcore, hcount]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H3 := by
  intro h1 h2 r
  obtain ⟨E, hE⟩ := h1 r
  obtain ⟨B, hB⟩ := h2 r E
  have finiteRanks := (Set.finite_Iic (9 + 20 + E + B)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (finiteRanks.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hu S hs ha hratio h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783 h48
    hthick hcard hr hindirect hsq hcount
  have he := hE n hn hu S hs ha hratio h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783 h48
    hthick hcard hr hindirect hsq hcount
  have hb := hB n hn hu S hs ha hratio h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783 h48
    hthick hcard hr hindirect hsq hcount he
  have htotal := rank_bound hr hs hsmall hcount
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) ?_ ⟨hn, rfl⟩, rfl⟩
  change n.primeFactors.card ≤ 9 + 20 + E + B
  clear * - he hb htotal hcard
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1
