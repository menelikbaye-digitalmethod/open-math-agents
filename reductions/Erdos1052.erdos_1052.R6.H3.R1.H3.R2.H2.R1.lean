import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2

/-! Split repeated bases using prime divisors of successors of odd powers. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1

/-- Bound repeated bases in the split residue class modulo four. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B →
    (s.filter fun p => 2 ≤ e p ∧ p % 4 ≠ 3).card ≤ C

/-- Bound the distinct inert prime divisors supplied by odd-exponent successors. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B →
    (((s.filter fun q => ¬ Even (e q)).biUnion fun q =>
      (1 + q ^ e q).primeFactors).filter fun p => p % 4 = 3).card ≤ C


private lemma exclude_even_power {p b k : ℕ} (hp : p.Prime) (hm : p % 4 = 3)
    (hk : Even k) : ¬ p ∣ 1 + b ^ k := by
  rintro hd
  obtain ⟨j, rfl⟩ := hk
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (b : ZMod p) ^ j) _ hm
  linear_combination hz

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2.H2 := by
  intro hsplit hinert B
  obtain ⟨D, hD⟩ := hsplit B
  obtain ⟨E, hE⟩ := hinert B
  refine ⟨D + E, ?_⟩
  intro a s e ha ha50 hmin heven hs hbal hv hb
  classical
  apply le_trans (Finset.card_le_card (t :=
    (s.filter fun p => 2 ≤ e p ∧ p % 4 ≠ 3) ∪
    (((s.filter fun q => ¬ Even (e q)).biUnion fun q =>
      (1 + q ^ e q).primeFactors).filter fun p => p % 4 = 3)) ?_)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (hD a s e ha ha50 hmin heven hs hbal hv hb)
      (hE a s e ha ha50 hmin heven hs hbal hv hb))
  · intro p hp
    obtain ⟨hps, hrep⟩ := Finset.mem_filter.mp hp
    by_cases hm : p % 4 = 3
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨?_, hm⟩
      have hprime := (hs p hps).1
      have hd : p ∣ (1 + 2 ^ a) * (∏ q ∈ s, (1 + q ^ e q)) := by
        rw [hbal]
        exact dvd_mul_of_dvd_right ((dvd_pow_self p (by omega : e p ≠ 0)).trans
          (Finset.dvd_prod_of_mem (fun q => q ^ e q) hps)) _
      have hprod := (hprime.dvd_mul.mp hd).resolve_left (exclude_even_power hprime hm ha)
      obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
        ⟨hq, fun he => exclude_even_power hprime hm he hdq⟩,
        Nat.mem_primeFactors.mpr ⟨hprime, hdq, by positivity⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hps, hrep, hm⟩)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1
