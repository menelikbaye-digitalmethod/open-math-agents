import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! A reduction of the odd-exponent case to bounds on Cunningham chains of prime divisors. -/

-- Credit: @liban-codes

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-- A uniform bound on the number of starts of Cunningham chains of the second kind
among prime divisors of n congruent to one modulo three. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    (P.filter (fun r => ∀ q ∈ P, 2 * q - 1 ≠ r)).card ≤ B

/-- A uniform bound on the length of such a chain lying entirely in the prime support. -/
def H2 : Prop := ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    ∀ r ∈ P, ∃ i ≤ L, (fun q : ℕ => 2 * q - 1)^[i] r ∉ P

open OMA.R_Erdos1052_erdos_1052_R1

/-- Every member lies on a chain from a starting vertex. An upper bound on
the length therefore turns a bound on the number of starts into a bound on cardinality. -/
lemma chain_count (P : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hg : ∀ q ∈ P, q < f q) (hstop : ∀ r ∈ P, ∃ i ≤ L, f^[i] r ∉ P) :
    P.card ≤ (P.filter (fun r => ∀ q ∈ P, f q ≠ r)).card * L := by
  classical
  let starts := P.filter (fun r => ∀ q ∈ P, f q ≠ r)
  have cover (p : ℕ) (hp : p ∈ P) :
      ∃ r ∈ starts, ∃ j : ℕ, f^[j] r = p ∧ ∀ i ≤ j, f^[i] r ∈ P := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases hs : ∀ q ∈ P, f q ≠ p
      · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hs⟩, 0, rfl, by simpa using hp⟩
      · push Not at hs
        obtain ⟨q, hq, rfl⟩ := hs
        obtain ⟨r, hr, j, hj, hprefix⟩ := ih q (hg q hq) hq
        have hlast : f^[j+1] r = f q := by rw [Function.iterate_succ_apply', hj]
        refine ⟨r, hr, j+1, hlast, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with h | rfl
        · exact hprefix i (by omega)
        · simpa only [hlast] using hp
  have sub : P ⊆ (starts ×ˢ Finset.range L).image (fun t => f^[t.2] t.1) := by
    intro p hp
    obtain ⟨r, hr, j, hj, hprefix⟩ := cover p hp
    obtain ⟨i, hi, hmiss⟩ := hstop r (Finset.mem_filter.mp hr).1
    have hij : ¬ i ≤ j := fun h => hmiss (hprefix i h)
    exact Finset.mem_image.mpr ⟨(r,j), Finset.mem_product.mpr
      ⟨hr, Finset.mem_range.mpr (by omega)⟩, hj⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by simp [starts]))

/-- Each odd prime divisor congruent to two modulo three uses a separate
factor of three in the unitary divisor sum. -/
lemma count_two_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    (n.primeFactors.filter fun p => p ≠ 2 ∧ p % 3 = 2).card ≤ n.factorization 3 := by
  classical
  let Q := n.primeFactors.filter fun p => p ≠ 2 ∧ p % 3 = 2
  have hd : 3 ^ Q.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun p (hp : p ∈ Q) => ?_)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    obtain ⟨hmem, htwo, hmod⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hmem)
    have hsmall : ¬ 2 ≤ n.factorization p := by
      intro h
      have := (hrep p).mp ⟨hprime, htwo, (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
      omega
    rw [show n.factorization p = 1 by omega, pow_one]
    omega
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn.2.ne')).mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at h
  simpa [Nat.Prime.factorization, Nat.prime_two] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨L,hL⟩
  let K := B * L + 9
  have hfin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hrep he hlow hodd hs hcount _ => ?_⟩
  let P := n.primeFactors.filter (fun p => p % 3 = 1)
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2)
  have hc := chain_count P (fun q => 2 * q - 1) L
    (fun q hq => by have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le; omega)
    (hL n hn hrep he hlow hodd hs hcount)
  have hP : P.card ≤ B * L := hc.trans (Nat.mul_le_mul_right L (hB n hn hrep he hlow hodd hs hcount))
  have hQ : Q.card ≤ 7 := (count_two_mod_three hn hrep).trans he.le
  have sub : n.primeFactors ⊆ insert 2 (insert 3 (P ∪ Q)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    by_cases h3 : p = 3
    · simp [h3]
    have hnd : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hp)).mp hd).symm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h2,h⟩)
  have hk : n.primeFactors.card ≤ K := by
    have := Finset.card_le_card sub
    have := Finset.card_insert_le 2 (insert 3 (P ∪ Q))
    have := Finset.card_insert_le 3 (P ∪ Q)
    have := Finset.card_union_le P Q
    dsimp [K]; omega
  exact hA ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hk) ⟨hn,rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2
