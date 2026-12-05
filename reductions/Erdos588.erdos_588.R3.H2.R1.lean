import OMAReductions.R_Erdos588_erdos_588_R3

-- Reduction Erdos588.erdos_588.R3.H2.R1 of step Erdos588.erdos_588.R3.H2 (Erdős Problem 588)
-- Credit: @MykhailoDmytriakha

/-!
# Clean subfamilies of generating anchors

The finite step bounds rich lines by two counts of unordered pairs. The
remaining geometric question concerns only configurations for which every
clean subfamily of anchors leaves a positive fraction of the points outside
its first-round closure. For unrestricted generic plane anchors the full
first-round closure has no collinear triple outside the anchor joins, so
these are excluded even without assuming the remaining geometric step.
The quantitative deletion idea is also used in desk note 192815 for
generic conic anchors, where extra Pascal triples occur.

k-point version of Erdos101.erdos_101.R3.H2.R2 (reductions/Erdos101.erdos_101.R3.H2.R2.lean, Apache-2.0,
credited there to its author; about 63% of the long lines are shared with it). Changes: four-point lines
become k-point lines (k ≥ 4) in the hypotheses and in main; the counting lemma H1 is proved in
its own step file, not here, so that main genuinely uses H1.
-/

namespace OMA.R_Erdos588_erdos_588_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- If every rich line containing three points outside U is a join of G,
charge each rich line to an unordered pair of G or an unordered pair of U. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ T G U : Finset ℝ², (∀ L ∈ linesWithPointsFor k (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
    (linesWithPointsFor k (T : Set ℝ²)).ncard ≤ G.card.choose 2 + U.card.choose 2

/-- Sparsity of k-point lines for anchor-generated sets in which every clean anchor subfamily
(no k-point line with three points outside its first-round closure that is not a join of the
subfamily) leaves a density-dependent fraction of the points outside that closure. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor (k + 1) (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor k (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    s * (linesWithPointsFor k (T : Set ℝ²)).ncard < T.card ^ 2

-- Finiteness and line-cardinality lemmas for k-point lines, and the join membership used by H1.
lemma four_finite (k : ℕ) (T : Finset ℝ²) :
    (linesWithPointsFor k (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_card {k : ℕ} {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = k := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma joins_card (G : Finset ℝ²) : (((G : Finset ℝ²).powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))).card ≤ G.card.choose 2 :=
  (Finset.card_image_le).trans (by simp)

lemma join_mem {X : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b)
    (hab : line[ℝ,a,b] = L) : L ∈ ((X : Finset ℝ²).powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)) := by
  apply Finset.mem_image.mpr
  refine ⟨{a,b}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp [hne]
  · simpa using hab

lemma twice_choose_two_le_square (n : ℕ) : 2 * n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_div_le (n*(n-1)) 2
  have h' := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  simpa only [pow_two] using (show 2 * (n * (n-1) / 2) ≤ n * n by omega)

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R3.H2 := by
  intro bound residual k hk s C hs
  obtain ⟨N, take⟩ := residual k hk s C hs
  refine ⟨max N (s*C+1), ?_⟩
  intro T B large cap sub cheap gen
  by_contra! dense
  apply (fun far => (take T B ((le_max_left ..).trans large) cap sub cheap gen far).not_ge dense)
  intro G hGB
  let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
  change (∀ L ∈ linesWithPointsFor k (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) → T.card ^ 2 ≤ s * U.card ^ 2
  intro clean
  have count := bound k hk T G U clean
  have gprice : G.card ^ 2 ≤ C*T.card :=
    (Nat.pow_le_pow_left (Finset.card_le_card hGB) 2).trans cheap
  have nlarge : s*C < T.card := (le_max_right ..).trans large
  have npos : 0 < T.card := Nat.zero_lt_of_lt nlarge
  have terms := Nat.mul_lt_mul_of_pos_right nlarge npos
  have pairs : 2 * (linesWithPointsFor k (T : Set ℝ²)).ncard ≤ C*T.card + U.card^2 := by
    have hg := (twice_choose_two_le_square G.card).trans gprice
    have hu := twice_choose_two_le_square U.card
    omega
  have twice := Nat.mul_le_mul_left s pairs
  nlinarith

end OMA.R_Erdos588_erdos_588_R3_H2_R1
