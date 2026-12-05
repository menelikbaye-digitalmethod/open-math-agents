import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2

/-! Locate Mersenne ends among the fixed core factors and the shifted support. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2

/- A residue-one Mersenne prime has odd exponent, so two has odd
order modulo it. Thus it cannot divide a power of two plus one. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → ordCompl[2] (1+p) = 1 →
    ∀ a : ℕ, ¬ p ∣ 2^a+1

/- Count the shifts that supply at least one such prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      (S.filter (fun q => ∃ p ∈ S, p % 3 = 1 ∧ ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)).card ≤ B

/- Bound the number of distinct such divisors supplied by a single shift. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ q ∈ S, (S.filter (fun p => p % 3 = 1 ∧ ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2.H1 := by
  classical
  intro seed sources width c hc power
  obtain ⟨L,hL⟩ := sources c hc power
  obtain ⟨W,hW⟩ := width c hc power
  let K := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hK : 0 < K := Finset.prod_pos fun q _ => by omega
  refine ⟨K.primeFactors.card + L*W, ?_⟩
  intro a S b u odd rough ha sc sub hs bal
  let T := S.filter (fun p => p % 3 = 1 ∧ ordCompl[2] (1+p) = 1)
  let D := S.filter (fun q => ∃ p ∈ S, p % 3 = 1 ∧ ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)
  let F := fun q : ℕ => S.filter (fun p => p % 3 = 1 ∧ ordCompl[2] (1+p) = 1 ∧ p ∣ 1+q)
  have count : D.card ≤ L := hL a S odd rough ha sc sub hs bal
  have localBound : ∀ q ∈ D, (F q).card ≤ W := fun q h =>
    hW a S odd rough ha sc sub hs bal q (Finset.mem_filter.mp h).1
  change (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
    (∏ p ∈ S, (1+p)) = _ at bal
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at bal
  have cover : T ⊆ K.primeFactors ∪ D.biUnion F := by
    intro p h
    obtain ⟨hp,hr,he⟩ := Finset.mem_filter.mp h
    have prime := (hs p hp).1
    have dv := (Finset.dvd_prod_of_mem (fun t : ℕ => t) hp).mul_left (2*(2^a*c))
    rw [← bal] at dv
    rcases prime.dvd_mul.mp dv with fixed | shifted
    · rcases prime.dvd_mul.mp fixed with bad | core
      · exact False.elim (seed p prime hr he a bad)
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨prime,core,hK.ne'⟩)
    · obtain ⟨q,hq,div⟩ := (prime.prime.dvd_finsetProd_iff _).mp shifted
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q,Finset.mem_filter.mpr ⟨hq,p,hp,hr,he,div⟩,Finset.mem_filter.mpr ⟨hp,hr,he,div⟩⟩)
  have size : (D.biUnion F).card ≤ L*W := calc
    _ ≤ ∑ q ∈ D, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ D, W := Finset.sum_le_sum localBound
    _ = D.card*W := by simp
    _ ≤ _ := Nat.mul_le_mul_right W count
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left size _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2
