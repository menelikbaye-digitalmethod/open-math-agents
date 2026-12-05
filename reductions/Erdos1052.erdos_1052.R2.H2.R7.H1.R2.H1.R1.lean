import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H1_R1

/-- A Mersenne prime above three has odd multiplicative order for two. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → ordCompl[2] (1+p) = 1 → p ∣ 2^a+1 → p = 3

/-- Bound the number of shifted factors supplying at least one Mersenne vertex. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      (S.filter (fun q => ∃ p ∈ S, ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)).card ≤ M

/-- Bound the number of distinct Mersenne vertices supplied by a single shift. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      ∀ q ∈ S, (S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2.H1 := by
  classical
  intro seed sources width c hc hpow hexc
  obtain ⟨B, hb⟩ := sources c hc hpow hexc
  obtain ⟨W, hw⟩ := width c hc hpow hexc
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  refine ⟨(insert 3 K.primeFactors).card + B*W, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hsub hp hbal
  have bound := hb a S ha hcard hsub hp hbal
  have localBound := hw a S ha hcard hsub hp hbal
  rw [Core19181.sigma_power_two_times (by omega) hc hc.pos.ne'] at hbal
  let T := S.filter (fun q => ∃ p ∈ S, ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)
  let A := fun q : ℕ => S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)
  have cover : S.filter (fun p => ordCompl[2] (1+p) = 1) ⊆
      insert 3 K.primeFactors ∪ T.biUnion A := by
    intro p h
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp h
    have prime := (hp p hs).1
    have div := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hs)
      (2*(2^a*c))
    rw [← hbal] at div
    rcases prime.dvd_mul.mp div with hbase | hprod
    · apply Finset.mem_union_left
      rcases prime.dvd_mul.mp hbase with hseed | hcore
      · rw [seed p a prime hm hseed]
        exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨prime,hcore,hK⟩)
    · obtain ⟨q,hq,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp hprod
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q,Finset.mem_filter.mpr ⟨hq,p,hs,hm,hd⟩,Finset.mem_filter.mpr ⟨hs,hm,hd⟩⟩)
  have total : (T.biUnion A).card ≤ B*W := calc
    _ ≤ ∑ q ∈ T, (A q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, W := Finset.sum_le_sum fun q hq => localBound q (Finset.mem_filter.mp hq).1
    _ = T.card * W := by simp
    _ ≤ B*W := Nat.mul_le_mul_right W bound
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left total _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H1_R1
