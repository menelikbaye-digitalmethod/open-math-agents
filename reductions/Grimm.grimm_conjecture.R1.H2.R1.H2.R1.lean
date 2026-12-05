import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1

/-!
# Grimm's conjecture and distances within a deficient set

If fewer primes than positions occur in a set of terms, assign each prime to a
position where its valuation is maximal. Some position is left unassigned. Each
prime power in that term divides the difference to the corresponding maximizer,
so the entire term divides the least common multiple of its distances to the
other positions. For fixed positions this restricts the candidate starting values.

The finite branch covers lengths 14 through 25 and only gaps containing a divisor
of lcm(1,...,24). This lies within the numerical range of Laishram and Shorey,
https://doi.org/10.1142/S1793042106000498 . The other branch keeps the smoothness
and size bounds from the parent reduction and imposes the distance condition.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1

/-- For lengths 14 through 25 it suffices to inspect gaps containing a divisor
of the least common multiple of the integers from 1 through 24. -/
def H1 : Prop :=
  ∀ d ∈ (5354228880 : ℕ).divisors, ∀ n k : ℕ, 1 ≤ n → 14 ≤ k → k ≤ 25 →
    n ≤ d → d < n + k → (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i, (ps i).Prime ∧ ps i ∣ (n + i)

/-- For longer gaps, test Hall's inequality only when a member of the proposed
set divides the least common multiple of its distances to the other members. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 26 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (∃ i ∈ T, n + (i : ℕ) ∣ (T.erase i).lcm (fun j => Nat.dist (i : ℕ) (j : ℕ))) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

lemma dvd_dist {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ Nat.dist a b := by
  unfold Nat.dist
  exact Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

-- Maximizer construction adapted from @rickmanelius.
/-- Strengthened `exists_member_small_powers`: an unchosen member divides the lcm of its
distances to the other members. -/
lemma exists_distance_lcm {n k : ℕ} (hn : ∀ i : Fin k, n + (i : ℕ) ≠ 0)
    (T : Finset (Fin k))
    (hT : (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card < T.card) :
    ∃ i ∈ T, n + (i : ℕ) ∣ (T.erase i).lcm (fun j => Nat.dist (i : ℕ) (j : ℕ)) := by
  classical
  let S := T.biUnion fun i => (n + (i : ℕ)).primeFactors
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h] at hT
    · exact h
  have hmax : ∀ p : ℕ, ∃ j ∈ T, ∀ j' ∈ T,
      (n + (j' : ℕ)).factorization p ≤ (n + (j : ℕ)).factorization p :=
    fun p => Finset.exists_max_image T (fun j => (n + (j : ℕ)).factorization p) hTne
  choose g hgT hg using hmax
  have himg : (S.image g).card < T.card := lt_of_le_of_lt Finset.card_image_le hT
  have hex : ∃ m ∈ T, m ∉ S.image g := by
    by_contra h
    have hsub : T ⊆ S.image g := by
      intro m hm
      by_contra hm'
      exact h ⟨m, hm, hm'⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨m, hmT, hmg⟩ := hex
  refine ⟨m, hmT, ?_⟩
  set L := (T.erase m).lcm (fun j => Nat.dist (m : ℕ) (j : ℕ))
  by_cases hL : L = 0
  · rw [hL]
    exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (hn m) hL, Finsupp.le_def]
  intro p
  by_cases hp : p ∈ (n + (m : ℕ)).primeFactors
  · have hpP : p ∈ S := Finset.mem_biUnion.mpr ⟨m, hmT, hp⟩
    have hne : g p ≠ m := fun h => hmg (Finset.mem_image.mpr ⟨p, hpP, h⟩)
    have hgmem : g p ∈ T.erase m := Finset.mem_erase.mpr ⟨hne, hgT p⟩
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hd1 : p ^ (n + (m : ℕ)).factorization p ∣ n + (m : ℕ) := Nat.ordProj_dvd _ _
    have hd2 : p ^ (n + (m : ℕ)).factorization p ∣ n + (g p : ℕ) :=
      (hpp.pow_dvd_iff_le_factorization (hn (g p))).mpr (hg p m hmT)
    have hdist : p ^ (n + (m : ℕ)).factorization p ∣ Nat.dist (m : ℕ) (g p : ℕ) := by
      have h := dvd_dist hd1 hd2
      rwa [Nat.dist_add_add_left] at h
    have hLdvd : Nat.dist (m : ℕ) (g p : ℕ) ∣ L :=
      Finset.dvd_lcm (s := T.erase m) (f := fun j => Nat.dist (m : ℕ) (j : ℕ)) hgmem
    exact (hpp.pow_dvd_iff_le_factorization hL).mp (Nat.dvd_trans hdist hLdvd)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    rw [hp]
    exact Nat.zero_le _

/-- The finite certificate gives distinct primes for every run of these lengths, regardless of where it starts. -/
lemma all_runs_of_finite_cases (h₁ : H1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 14 ≤ k) (hk' : k ≤ 25)
    (hc : ∀ i : Fin k, (n + i).Composite) :
    ∃ ps : Fin k ↪ ℕ, ∀ i, (ps i).Prime ∧ ps i ∣ n + i := by
  classical
  have hpos : ∀ i : Fin k, n + (i : ℕ) ≠ 0 := fun i => by omega
  have hall := Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : Fin k => (n + (i : ℕ)).primeFactors)
  have hsets : ∀ T : Finset (Fin k), T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card := by
    intro T
    by_contra h
    obtain ⟨i, _, hpow⟩ :=
      OMA.R_Grimm_grimm_conjecture_R1_H2_R1.exists_member_small_powers hpos T (lt_of_not_ge h)
    have hd : n + (i : ℕ) ∣ (Finset.Ico 1 25).lcm id :=
      OMA.R_Grimm_grimm_conjecture_R1_H2_R1.dvd_lcm_of_small_powers
        (hpos i) (fun p hp => (hpow p hp).trans_le hk')
    have hcalc : (Finset.Ico 1 25).lcm id = 5354228880 := by decide
    rw [hcalc] at hd
    obtain ⟨ps, hps⟩ := h₁ (n + (i : ℕ)) (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
      n k hn hk hk' (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt n) hc
    exact h (hall.mpr ⟨ps, ps.injective, fun j =>
      Nat.mem_primeFactors.mpr ⟨(hps j).1, (hps j).2, hpos j⟩⟩ T)
  obtain ⟨f, hf, hp⟩ := hall.mp hsets
  exact ⟨⟨f, hf⟩, fun i => ⟨(Nat.mem_primeFactors.mp (hp i)).1,
    (Nat.mem_primeFactors.mp (hp i)).2.1⟩⟩

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n k hn hk hbound hcomp T hsmooth hsize
  classical
  by_contra h
  have hfail := lt_of_not_ge h
  have hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0 := fun i => by omega
  by_cases hshort : k ≤ 25
  · obtain ⟨ps, hps⟩ := all_runs_of_finite_cases h1 hn hk hshort hcomp
    exact h ((Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun j : Fin k => (n + (j : ℕ)).primeFactors)).mpr
      ⟨ps, ps.injective, fun j => Nat.mem_primeFactors.mpr ⟨(hps j).1, (hps j).2, hn0 j⟩⟩ T)
  · exact h (h2 n k hn (by omega) hbound hcomp T hsmooth hsize
      (exists_distance_lcm hn0 T hfail))

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1
