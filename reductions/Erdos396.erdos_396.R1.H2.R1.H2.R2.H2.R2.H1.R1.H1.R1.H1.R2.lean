import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1

/-!
# Successive shifts in an eighteen-term smooth window

On a dyadic interval, expose the shifts from -8 to +9 in order. Every prime
above the fixed square-root cutoff forbids one residue class at each shift.
H1 is a one-sided estimate for the total number of hits after conditioning on
all preceding shifts. It allows surpluses and deficits at different primes to
cancel. H2 follows in ordinary mathematics from Mertens' second theorem: the
reciprocal prime sum between the square root of X and 3X tends to log 2.
The counting argument below supplies the iteration and the density constant.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2

/-- The prime classes need not be disjoint for this estimate. -/
private lemma retain (A B P : Finset ℕ) (F : ℕ → Finset ℕ)
    (hc : A ⊆ B ∪ P.biUnion F)
    (herr : 16 * ((∑ p ∈ P, (F p).card) - ∑ p ∈ P, A.card / p) ≤ A.card)
    (hmean : 4 * ∑ p ∈ P, A.card / p ≤ 3 * A.card) : A.card ≤ 8 * B.card := by
  have hbi : (P.biUnion F).card ≤ ∑ p ∈ P, (F p).card := card_biUnion_le
  have hcard := (card_le_card hc).trans (card_union_le B _)
  omega

/-- On arbitrarily large dyadic intervals, the aggregate surplus in the forbidden
residue classes is small relative to the population surviving preceding shifts. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ X ≥ L,
    let P := (Icc 2 (3 * X)).filter fun p => Nat.Prime p ∧ X < p ^ 2
    let S (j : ℕ) := (Ico X (2 * X)).filter fun m =>
      ∀ i < j, ∀ p ∈ P, ¬ p ∣ m - 8 + i
    ∀ j < 18,
      16 * ((∑ p ∈ P, ((S j).filter fun m => p ∣ m - 8 + j).card) -
        ∑ p ∈ P, (S j).card / p) ≤ (S j).card

/-- A uniform integer consequence of the reciprocal-prime estimate in the square-root band. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ X ≥ K,
    let P := (Icc 2 (3 * X)).filter fun p => Nat.Prime p ∧ X < p ^ 2
    ∀ w : ℕ, 4 * ∑ p ∈ P, w / p ≤ 3 * w

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  rintro hdist ⟨K, hK⟩
  refine ⟨3 * 8 ^ 18, ?_⟩
  intro L
  obtain ⟨X, hX, hE⟩ := hdist (max (max K L) 18)
  have hXK : K ≤ X := (le_max_left K L).trans ((le_max_left _ _).trans hX)
  have hXL : L ≤ X := (le_max_right K L).trans ((le_max_left _ _).trans hX)
  have hX18 : 18 ≤ X := (le_max_right _ _).trans hX
  let P := (Icc 2 (3 * X)).filter fun p => Nat.Prime p ∧ X < p ^ 2
  let S (j : ℕ) := (Ico X (2 * X)).filter fun m =>
    ∀ i < j, ∀ p ∈ P, ¬ p ∣ m - 8 + i
  have hstart : (S 0).card = X := by simp [S, two_mul]
  have hkeep (j : ℕ) (hj : j < 18) : (S j).card ≤ 8 * (S (j + 1)).card := by
    let F (p : ℕ) := (S j).filter fun m => p ∣ m - 8 + j
    apply retain (S j) (S (j + 1)) P F _ (hE j hj) (hK X hXK (S j).card)
    intro m hm
    obtain ⟨hr, hsafe⟩ := mem_filter.mp hm
    by_cases hnew : ∃ p ∈ P, p ∣ m - 8 + j
    · obtain ⟨p, hp, hdvd⟩ := hnew
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hm, hdvd⟩⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hr, ?_⟩
      intro i hi p hp hdvd
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ j) with hij | rfl
      · exact hsafe i hij p hp hdvd
      · exact hnew ⟨p, hp, hdvd⟩
  have hiter (j : ℕ) (hj : j ≤ 18) : X ≤ 8 ^ j * (S j).card := by
    induction j with
    | zero => simp [hstart]
    | succ j ih =>
      have hs := Nat.mul_le_mul_left (8 ^ j) (hkeep j (by omega))
      rw [pow_succ, Nat.mul_assoc]
      exact (ih (by omega)).trans hs
  let G := (range (2 * X)).filter fun m => 9 ≤ m ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
      (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ^ 2 ≤ 2 * t
  have hsub : S 18 ⊆ G := by
    intro m hm
    obtain ⟨hr, hsafe⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hr
    refine mem_filter.mpr ⟨mem_range.mpr hhi, by omega, ?_⟩
    intro t ht p hp hdvd _ _
    obtain ⟨htlo, hthi⟩ := mem_Icc.mp ht
    by_contra! hbad
    have hpT : p ≤ t := Nat.le_of_dvd (by omega) hdvd
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp, by omega⟩
    have hit := hsafe (t - (m - 8)) (by omega) p hpP
    exact hit (by rwa [Nat.add_sub_of_le htlo])
  have hend := (hiter 18 (by decide)).trans (Nat.mul_le_mul_left (8 ^ 18) (card_le_card hsub))
  refine ⟨2 * X, by omega, ?_⟩
  change 2 * X < (3 * 8 ^ 18) * G.card
  rw [Nat.mul_assoc]
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2

-- Balog and Wooley, On strings of consecutive integers with no large prime factors (1998).
