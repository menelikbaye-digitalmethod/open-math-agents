import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3

/-! Cover the support primes outside the binary factor by the core and the successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1

/-- Bound the number of successors supplying a support prime outside the binary factor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun q => ((q+1).primeFactors.filter (fun p => p ∈ S ∧ ¬ p ∣ 2^a+1)).Nonempty)).card ≤ K

/-- Bound the number of distinct such support primes supplied by any single successor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      ∀ q ∈ S, ((q+1).primeFactors.filter (fun p => p ∈ S ∧ ¬ p ∣ 2^a+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3.H2 := by
  classical
  intro hcount hwidth c hc hf hne
  obtain ⟨M, hm⟩ := hcount c hc hf hne
  obtain ⟨W, hw⟩ := hwidth c hc hf hne
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have ha0 : A ≠ 0 := (Finset.prod_pos (fun q _ => by positivity) : 0 < A).ne'
  refine ⟨A.primeFactors.card + M*W, ?_⟩
  intro a S low size hp bal
  let F := fun q : ℕ => ((q+1).primeFactors.filter (fun p => p ∈ S ∧ ¬ p ∣ 2^a+1))
  let Q := S.filter (fun q => (F q).Nonempty)
  have sub : S.filter (fun p => ¬ p ∣ 2^a+1) ⊆ A.primeFactors ∪ Q.biUnion F := by
    intro p h
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp h
    have pp := (hp p hs).1
    have hd : p ∣ (2^a+1)*A*(∏ q ∈ S, (1+q)) := by
      rw [show (2^a+1)*A*(∏ q ∈ S, (1+q)) = _ from bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hs) _
    rcases pp.dvd_mul.mp hd with hleft | hright
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨pp, (pp.dvd_mul.mp hleft).resolve_left hn, ha0⟩)
    · obtain ⟨q,hq,hdiv⟩ := (pp.prime.dvd_finsetProd_iff _).mp hright
      have hmem : p ∈ F q := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pp, by simpa [Nat.add_comm] using hdiv, by omega⟩, hs, hn⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, p, hmem⟩, hmem⟩)
  have bound : (Q.biUnion F).card ≤ M*W := calc
    _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, W := Finset.sum_le_sum fun q hq =>
      hw a S low size hp bal q (Finset.mem_filter.mp hq).1
    _ = Q.card * W := by simp
    _ ≤ M*W := Nat.mul_le_mul_right W (hm a S low size hp bal)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left bound _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1
