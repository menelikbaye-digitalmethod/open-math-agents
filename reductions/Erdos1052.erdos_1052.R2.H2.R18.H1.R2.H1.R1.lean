import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2

/-! Count the Mersenne primes by covering them with the prime divisors of individual factors on the left of the balance equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ n ∈ insert u (S.image (fun q => 1+q)),
          ((S.filter (fun p => (1+p).primeFactors.erase 2 = ∅)).filter (fun p => p ∣ n)).card ≤ M

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ((insert u (S.image (fun q => 1+q))).filter
          (fun n => ∃ p ∈ S.filter (fun p => (1+p).primeFactors.erase 2 = ∅), p ∣ n)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2.H1 := by
  classical
  intro localBound factorBound c hc hpow hexc
  obtain ⟨L, hl⟩ := localBound c hc hpow hexc
  obtain ⟨B, hb⟩ := factorBound c hc hpow hexc
  refine ⟨B * L, ?_⟩
  intro a S b u ha hs hsub hp bal
  let T := S.filter (fun p => (1+p).primeFactors.erase 2 = ∅)
  let F := insert u (S.image (fun q => 1+q))
  let D := F.filter (fun n => ∃ p ∈ T, p ∣ n)
  let fiber := fun n : ℕ => T.filter (fun p => p ∣ n)
  have cover : T ⊆ D.biUnion fiber := by
    intro p h
    have hS := (Finset.mem_filter.mp h).1
    have hd : p ∣ u * (∏ q ∈ S, (1+q)) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hS) _
    have hit : ∃ n ∈ F, p ∣ n := by
      rcases ((hp p hS).1.dvd_mul).mp hd with hu | hprod
      · exact ⟨u, Finset.mem_insert_self _ _, hu⟩
      · obtain ⟨q, hq, hdiv⟩ := ((hp p hS).1.prime.dvd_finsetProd_iff _).mp hprod
        exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq), hdiv⟩
    obtain ⟨n, hn, hd⟩ := hit
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, p, h, hd⟩,
      Finset.mem_filter.mpr ⟨h, hd⟩⟩
  calc
    T.card ≤ (D.biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ n ∈ D, (fiber n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ D, L := Finset.sum_le_sum fun n hn =>
      hl a S ha hs hsub hp bal n (Finset.mem_filter.mp hn).1
    _ = D.card * L := by simp
    _ ≤ B * L := Nat.mul_le_mul_right _ (hb a S ha hs hsub hp bal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R1
