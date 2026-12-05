import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

-- Credit: @djinyus
-- For primes p congruent to one modulo three, a prime (p+1)/2 must also
-- divide n. Iterating gives a Cunningham chain of the second kind.
-- Its least member has composite (p+1)/2. Count those starting primes
-- and bound the first missing member of their explicit sequences.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2

private lemma predecessor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (hp : p ∈ n.primeFactors) (hmod : p % 3 = 1)
    (hq : ((p+1)/2).Prime) :
    (p+1)/2 ∈ n.primeFactors ∧ (p+1)/2 % 3 = 1 ∧
      2 * ((p+1)/2 - 1) + 1 = p := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have he : n.factorization p = 1 := by
    by_contra h
    exact h3 ((unique p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have odd := pr.odd_of_ne_two h2
  obtain ⟨k,hk⟩ := odd
  have shift : p+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa [he, Nat.add_comm] using hd
  have half : (p+1)/2 ∣ p+1 := ⟨2, by omega⟩
  have qmod : (p+1)/2 % 3 = 1 := by omega
  have qdv : (p+1)/2 ∣ n := (hq.dvd_mul.mp (half.trans shift)).resolve_left (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    omega)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq,qdv,hn.2.ne'⟩,qmod,by omega⟩

private lemma chain_from_start {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hm : p % 3 = 1) :
    ∃ r ∈ n.primeFactors, r % 3 = 1 ∧ ¬ ((r+1)/2).Prime ∧
      ∃ k : ℕ, p = 2^k*(r-1)+1 ∧ ∀ j ≤ k, 2^j*(r-1)+1 ∈ n.primeFactors := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have low := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hq : ((p+1)/2).Prime
    · obtain ⟨hqmem,hmod,hstep⟩ := predecessor hn unique hp hm hq
      obtain ⟨r,hr,hrm,hstart,k,hval,hpath⟩ := ih ((p+1)/2) (by omega) hqmem hmod
      have hnext : p = 2^(k+1)*(r-1)+1 := by
        rw [hval] at hstep
        simp only [Nat.add_sub_cancel] at hstep
        rw [pow_succ]
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hstep.symm
      refine ⟨r,hr,hrm,hstart,k+1,hnext,?_⟩
      intro j hj
      by_cases h : j = k+1
      · simpa only [h, ← hnext] using hp
      · exact hpath j (by omega)
    · have base : 2^0*(p-1)+1 = p := by simp; omega
      refine ⟨p,hp,hm,hq,0,base.symm,?_⟩
      intro j hj
      have : j = 0 := by omega
      simpa only [this,base] using hp

def H1 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ ¬ ((p+1)/2).Prime)).card ≤ B

def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  classical
  intro h1 h2 E
  obtain ⟨B,hB⟩ := h1 E
  obtain ⟨D,hD⟩ := h2 E
  refine ⟨B*D,?_⟩
  intro n hn hu hc hd he
  let roots := n.primeFactors.filter (fun p => p % 3 = 1 ∧ ¬ ((p+1)/2).Prime)
  let f := fun t : ℕ × ℕ => 2^t.2*(t.1-1)+1
  have hsub : (n.primeFactors.filter (fun p => p % 3 = 1)) ⊆
      (roots ×ˢ Finset.range D).image f := by
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,hrm,hstart,k,hval,hpath⟩ := chain_from_start hn hu p hp hm
    obtain ⟨j,hj,hgap⟩ := hD n hn hu hc hd he r hr hrm hstart
    have hk : k < D := by
      by_contra! h
      exact hgap (hpath j (by omega))
    exact Finset.mem_image.mpr ⟨(r,k),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hr,hrm,hstart⟩,Finset.mem_range.mpr hk⟩,hval.symm⟩
  apply le_trans (Finset.card_le_card (Finset.Subset.trans ?_ hsub))
  · apply (Finset.card_image_le).trans
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right D (hB n hn hu hc hd he)
  · intro p hp
    obtain ⟨hp,hm,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2,hm⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2
