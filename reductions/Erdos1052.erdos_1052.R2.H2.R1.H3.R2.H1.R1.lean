import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2

/-!
# Counting simple Mersenne primes through shifts modulo eight

Let V be the support primes congruent to seven modulo eight. Quadratic
reciprocity excludes every prime of V from the seed 2^a+1. Every vertex
of V must therefore come from the fixed core numerator or a shift.
A shift in V with one child in V pays for its child by counting itself.
Only entries into V and children beyond the first at internal forks need
uniform bounds. Mersenne primes above three lie in V and have no children.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1

/-- Bound the number of distinct primes entering the class 7 mod 8 from outside. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let V := S.filter (fun r => r % 8 = 7)
      ((S \ V).biUnion (fun p => V.filter (fun r => r ∣ 1+p))).card ≤ M

/-- Bound the excess number of children at shifts branching within the class. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let V := S.filter (fun r => r % 8 = 7)
      (∑ p ∈ V, ((V.filter (fun r => r ∣ 1+p)).card - 1)) ≤ M

theorem not_seed_of_seven {r : ℕ} (hr : r.Prime) (h7 : r % 8 = 7) (a : ℕ) :
    ¬ r ∣ 2^a + 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := r) (by omega)).2 (Or.inr h7)
  intro hd
  have hz : (2 : ZMod r)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd
  have he : (2 : ZMod r)^a = -1 := by linear_combination hz
  have hn := hs.pow a
  rw [he] at hn
  have := ZMod.exists_sq_eq_neg_one_iff.mp hn
  omega

private theorem seven_of_terminal {q : ℕ} (hq : 3 < q)
    (ht : ordCompl[2] (1+q) = 1) : q % 8 = 7 := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [ht, mul_one] at h
  let k := (1+q).factorization 2
  change 2^k = 1+q at h
  have hk : 3 ≤ k := by
    by_contra! hh
    interval_cases k <;> norm_num at h <;> omega
  have hd : 2^3 ∣ 2^k := pow_dvd_pow 2 hk
  rw [h] at hd
  norm_num at hd
  omega

-- The core factorization is the one established in the parent reduction.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.H1 := by
  classical
  intro h₁ h₂ c hc powerful multi survives
  obtain ⟨B, hB⟩ := h₁ c hc powerful multi survives
  obtain ⟨D, hD⟩ := h₂ c hc powerful multi survives
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  refine ⟨1 + σ.primeFactors.card + B + D, ?_⟩
  intro a S b u ha hcard hsub hp balance
  let V := S.filter (fun r => r % 8 = 7)
  let C := fun p : ℕ => V.filter (fun r => r ∣ 1+p)
  let E := (S \ V).biUnion C
  let T := V.filter (fun p => ordCompl[2] (1+p) = 1)
  let N := V.filter (fun p => ordCompl[2] (1+p) ≠ 1)
  have hEntry : E.card ≤ B := hB a S ha hcard hsub hp balance
  have hFork : ∑ p ∈ V, ((C p).card - 1) ≤ D := hD a S ha hcard hsub hp balance
  have hσ : σ ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  have hbal : ((2^a+1)*σ)*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p := by
    simpa only [u, b, sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne', σ] using balance
  have cover : V ⊆ (σ.primeFactors ∪ E) ∪ N.biUnion C := by
    intro r hr
    obtain ⟨hrS,h7⟩ := Finset.mem_filter.mp hr
    have hrp := (hp r hrS).1
    have hd : r ∣ ((2^a+1)*σ)*(∏ p ∈ S, (1+p)) := by
      rw [hbal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hrS) _
    rcases hrp.dvd_mul.mp hd with root | shift
    · rcases hrp.dvd_mul.mp root with seed | core
      · exact (not_seed_of_seven hrp h7 a seed).elim
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Nat.mem_primeFactors.mpr ⟨hrp,core,hσ⟩))
    · obtain ⟨p,hpS,hdp⟩ := (hrp.prime.dvd_finsetProd_iff _).mp shift
      have child : r ∈ C p := Finset.mem_filter.mpr ⟨hr,hdp⟩
      by_cases hin : p ∈ V
      · have hn : ordCompl[2] (1+p) ≠ 1 := by
          intro ht
          have hpow := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
          rw [ht,mul_one] at hpow
          rw [← hpow] at hdp
          have hle := Nat.le_of_dvd (by decide : 0 < 2) (hrp.dvd_of_dvd_pow hdp)
          omega
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p,Finset.mem_filter.mpr ⟨hin,hn⟩,child⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hpS,hin⟩,child⟩))
  have hcover := Finset.card_le_card cover
  have hu := Finset.card_union_le (σ.primeFactors ∪ E) (N.biUnion C)
  have he := Finset.card_union_le σ.primeFactors E
  have hk : (N.biUnion C).card ≤ ∑ p ∈ N, (C p).card := Finset.card_biUnion_le
  have hN : ∑ p ∈ N, (C p).card ≤ N.card + D := calc
    _ ≤ ∑ p ∈ N, (1 + ((C p).card - 1)) := Finset.sum_le_sum fun p _ => by omega
    _ = N.card + ∑ p ∈ N, ((C p).card - 1) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ V)).trans hFork) _
  have part : T.card + N.card = V.card := by
    apply Finset.card_filter_add_card_filter_not
  have htarg : S.filter (fun q => ordCompl[2] (1+q) = 1) ⊆ insert 3 T := by
    intro q hq
    obtain ⟨hqS,ht⟩ := Finset.mem_filter.mp hq
    have hlo := (Finset.mem_Icc.mp (hsub hqS)).1
    rcases eq_or_lt_of_le hlo with heq | hlt
    · exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hqS,seven_of_terminal hlt ht⟩,ht⟩)
  have hm := Finset.card_le_card htarg
  have hi := Finset.card_insert_le 3 T
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1
