import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5

/-! Removing the focus from each of the three four-point lines through a center
leaves three triples. Their union has at most nine points, and each point belongs
to at most nine such unions. Disjoint packing therefore retains at least one
center in every eighty-one while preserving degrees in the ambient set. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- In a maximal disjoint subfamily every unchosen block meets a chosen one.
Each nonempty chosen block accounts for at most a times b indices, each empty one for itself. -/
def H1 : Prop :=
  ∀ (α β : Type) (I : Finset α) (B : α → Finset β) (a b : ℕ),
    0 < a → 0 < b → (∀ i ∈ I, (B i).card ≤ a) →
    (∀ (x : β) (J : Finset α), J ⊆ I → (∀ i ∈ J, x ∈ B i) → J.card ≤ b) →
    ∃ S ⊆ I, I.card ≤ a * b * S.card ∧ (S : Set α).PairwiseDisjoint B

/-- Sparsity for centers whose three focal triples are disjoint from those of
every other center. The degree is measured in the original point set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V S : Finset ℝ²) (D : ℕ),
    N ≤ V.card → S ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q₁ q₂ q₃ : ℝ², q₁ ∈ V → q₂ ∈ V → q₃ ∈ V →
      ¬ Collinear ℝ ({q₁, q₂, q₃} : Set ℝ²) →
      (∀ p ∈ S, p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
        ∀ q ∈ ({q₁, q₂, q₃} : Finset ℝ²),
          line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (S : Set ℝ²).PairwiseDisjoint (fun p =>
        ({q₁, q₂, q₃} : Finset ℝ²).biUnion (fun q =>
          (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) →
      ε * (V.card : ℝ) ≤ D → 3 * D ≤ V.card →
      (∀ p ∈ S,
        D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card ∧
        ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card < 2 * D) →
      (S.card : ℝ) < ε * V.card

open OMA.R_Erdos101_erdos_101_R5

private lemma triple_card {V : Finset ℝ²} {q p : ℝ²} (hq : q ∈ V)
    (h : line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ((V.filter (fun x => x ∈ line[ℝ, q, p])).erase q).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ℝ q p⟩),
    four_points h]

/-- Once x and the focus are fixed, all centers whose triples contain x lie on
one line. Removing the focus leaves only three possible centers. -/
private lemma triple_load {V I : Finset ℝ²} {q : ℝ²} (hq : q ∈ V)
    (hIV : I ⊆ V) (hqI : q ∉ I)
    (hfour : ∀ p ∈ I, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) (x : ℝ²) :
    (I.filter (fun p => x ∈ (V.filter (fun y => y ∈ line[ℝ, q, p])).erase q)).card ≤ 3 := by
  let T := I.filter (fun p => x ∈ (V.filter (fun y => y ∈ line[ℝ, q, p])).erase q)
  change T.card ≤ 3
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp⟩ := hT
    obtain ⟨hpI, hxp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxq, hx⟩ := Finset.mem_erase.mp hxp
    have same (r : ℝ²) (hr : r ∈ I) (hxr : x ∈ line[ℝ, q, r]) :
        line[ℝ, q, x] = line[ℝ, q, r] :=
      line_through (hfour r hr) (left_mem_affineSpan_pair ℝ q r) hxr hxq.symm
    have heq := same p hpI (Finset.mem_filter.mp hx).2
    have hsub : T ⊆ (V.filter (fun y => y ∈ line[ℝ, q, x])).erase q := by
      intro r hr
      obtain ⟨hrI, hxr⟩ := Finset.mem_filter.mp hr
      have hline := same r hrI (Finset.mem_filter.mp (Finset.mem_erase.mp hxr).2).2
      refine Finset.mem_erase.mpr ⟨fun e => hqI (e ▸ hrI), Finset.mem_filter.mpr ⟨hIV hrI, ?_⟩⟩
      rw [hline]
      exact right_mem_affineSpan_pair ℝ q r
    exact (Finset.card_le_card hsub).trans_eq (triple_card hq (heq ▸ hfour p hpI))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R5.H2 := by
  intro hpack hsparse η c hη hc
  let ε := min η (c / 81)
  have hε : 0 < ε := lt_min hη (by positivity)
  obtain ⟨N, hN⟩ := hsparse ε hε
  refine ⟨N, ?_⟩
  intro V W I D hV hWV hIW h5 q₁ q₂ q₃ h₁ h₂ h₃ hnc hw
    _ _ _ _ _ _ _ _ _ _ hcI hηD hDV hdeg
  let Q : Finset ℝ² := {q₁, q₂, q₃}
  let A (q p : ℝ²) := (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q
  let B (p : ℝ²) := Q.biUnion (fun q => A q p)
  have hQ : Q.card ≤ 3 := Finset.card_le_three
  have hQV (q) (hq : q ∈ Q) : q ∈ V := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  have hfour (p) (hp : p ∈ I) (q) (hq : q ∈ Q) :
      line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨_, _, _, ha, hb, hd⟩ := hw p (hIW hp)
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
  have hof (q) (hq : q ∈ Q) : q ∉ I := by
    intro hi
    obtain ⟨ha, hb, _, _⟩ := hw q (hIW hi)
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha (left_mem_affineSpan_pair ℝ _ _)
    · exact ha (right_mem_affineSpan_pair ℝ _ _)
    · exact hb (right_mem_affineSpan_pair ℝ _ _)
  have hsum (F : ℝ² → Finset ℝ²) (hf : ∀ q ∈ Q, (F q).card ≤ 3) :
      (Q.biUnion F).card ≤ 9 := by
    calc
      _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, 3 := Finset.sum_le_sum hf
      _ = Q.card * 3 := by simp
      _ ≤ 9 := Nat.mul_le_mul_right 3 hQ
  have hsize (p) (hp : p ∈ I) : (B p).card ≤ 9 :=
    hsum _ (fun q hq => (triple_card (hQV q hq) (hfour p hp q hq)).le)
  have hload (x : ℝ²) : (I.filter (fun p => x ∈ B p)).card ≤ 9 := by
    let F (q : ℝ²) := I.filter (fun p => x ∈ A q p)
    have hsub : I.filter (fun p => x ∈ B p) ⊆ Q.biUnion F := by
      intro p hp
      obtain ⟨hpI, hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hpI, hxq⟩⟩
    exact (Finset.card_le_card hsub).trans (hsum F (fun q hq =>
      triple_load (hQV q hq) (hIW.trans hWV) (hof q hq) (fun p hp => hfour p hp q hq) x))
  have hcommon (x : ℝ²) (J : Finset ℝ²) (hJI : J ⊆ I) (hx : ∀ p ∈ J, x ∈ B p) :
      J.card ≤ 9 := by
    have hsub : J ⊆ I.filter (fun p => x ∈ B p) :=
      fun p hp => Finset.mem_filter.mpr ⟨hJI hp, hx p hp⟩
    exact (Finset.card_le_card hsub).trans (hload x)
  obtain ⟨S, hSI, hcard, hdisj⟩ := hpack _ _ I B 9 9 (by decide) (by decide) hsize hcommon
  have hsmall := hN V S D hV (hSI.trans (hIW.trans hWV)) h5 q₁ q₂ q₃ h₁ h₂ h₃ hnc
    (fun p hp => ⟨(hw p (hIW (hSI hp))).1, (hw p (hIW (hSI hp))).2.1,
      (hw p (hIW (hSI hp))).2.2.1, hfour p (hSI hp)⟩) hdisj
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg V.card)).trans hηD)
    hDV (fun p hp => hdeg p (hSI hp))
  have hscale := mul_le_mul_of_nonneg_right (min_le_right η (c / 81)) (Nat.cast_nonneg V.card)
  have hcount : (I.card : ℝ) ≤ 81 * S.card := by exact_mod_cast hcard
  change (S.card : ℝ) < min η (c / 81) * V.card at hsmall
  exfalso
  linarith only [hsmall, hscale, hcount, hcI]

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1
