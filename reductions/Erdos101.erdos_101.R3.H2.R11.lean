import OMAReductions.R_Erdos101_erdos_101_R3

-- Reduction Erdos101.erdos_101.R3.H2.R11 of the critical anchor problem
-- Credit: @GlobalARB

/-!
# Pruning anchors with few surviving witnesses

Fix two witnessing secants for each nonanchor. Choose a subset of anchors
by maximizing the number of retained nonanchors with a penalty for retained
anchors. Comparing the optimum with the original set controls the total
deletion. Comparing it with one further deletion bounds from below the number
of distinct surviving nonanchors supported by each surviving anchor.

At density parameter `s` and anchor budget `C`, the extraction retains at
least half the original points and has at least `|T|²/(2s)` four-point lines.
Each selected anchor supports at least `|A|/(4s(C+1))` distinct points. The
upper degree condition in reduction R9 concerns secants through nonanchors.
Here the lower bound concerns the individual anchor endpoints. The loss
estimate for removing points is from @ubuwaits's reduction R1.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11
open EuclideanGeometry
open scoped Classical

/-- A bipartite incidence certificate for choosing anchors. A point survives
exactly when every anchor in its selected witness set survives. -/
theorem anchor_core {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (B : Finset β) (W : α → Finset β)
    (hW : ∀ p ∈ U, W p ⊆ B) (q : ℕ) :
    ∃ S : Finset β, S ⊆ B ∧ ∃ V : Finset α, V ⊆ U ∧
      (∀ p, p ∈ V ↔ p ∈ U ∧ W p ⊆ S) ∧
      q * (U \ V).card ≤ B.card ^ 2 ∧
      ∀ a ∈ S, B.card ≤ q * (V.filter (fun p => a ∈ W p)).card := by
  classical
  let keep (S : Finset β) := U.filter fun p => W p ⊆ S
  let score (S : Finset β) := q * (keep S).card + B.card * (B \ S).card
  obtain ⟨S,hS,maxS⟩ := Finset.exists_max_image B.powerset score ⟨B,Finset.mem_powerset.mpr fun _ h => h⟩
  have sub : S ⊆ B := Finset.mem_powerset.mp hS
  have kept : keep S ⊆ U := Finset.filter_subset _ _
  have full : keep B = U := Finset.filter_eq_self.mpr hW
  refine ⟨S,sub,keep S,kept,(fun _ => Finset.mem_filter),?_,?_⟩
  · have comp := maxS B (Finset.mem_powerset.mpr fun _ h => h)
    change q * (keep B).card + B.card * (B \ B).card ≤
      q * (keep S).card + B.card * (B \ S).card at comp
    rw [full] at comp
    simp only [Finset.sdiff_self,Finset.card_empty,Nat.mul_zero,Nat.add_zero] at comp
    have split := congrArg (q * ·) (Finset.card_sdiff_add_card_eq_card kept)
    simp only [Nat.mul_add] at split
    have bound : B.card * (B \ S).card ≤ B.card^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
    omega
  · intro a ha
    have comp := maxS (S.erase a) (Finset.mem_powerset.mpr ((Finset.erase_subset a S).trans sub))
    change q * (keep (S.erase a)).card + B.card * (B \ S.erase a).card ≤
      q * (keep S).card + B.card * (B \ S).card at comp
    have erase_eq : keep (S.erase a) = (keep S).filter (fun p => a ∉ W p) := by
      ext p
      simp only [keep,Finset.mem_filter,Finset.subset_erase]
      tauto
    have split := Finset.card_filter_add_card_filter_not (s := keep S) (p := fun p => a ∈ W p)
    rw [← erase_eq] at split
    have mult := congrArg (q * ·) split
    simp only [Nat.mul_add] at mult
    have sc : (B \ S.erase a).card = (B \ S).card + 1 := by
      have hs := Finset.card_sdiff_add_card_eq_card sub
      have he := Finset.card_sdiff_add_card_eq_card ((Finset.erase_subset a S).trans sub)
      have hz := Finset.card_erase_add_one ha
      omega
    rw [sc,Nat.mul_add,Nat.mul_one] at comp
    omega
-- The following deletion estimate and its supporting lemmas are from @ubuwaits,
-- reductions/Erdos101.erdos_101.R1.lean. Reductions may import only their parent.
private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct lines through p use disjoint triples among the other points. -/
private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Retaining every point of a four-point line keeps that line in the count. -/
private lemma mem_after_restriction {S T : Finset ℝ²} (hTS : T ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hkeep : ∀ p ∈ S, p ∈ L → p ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hkeep a ha haL, b, hkeep b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
    Set.ext fun p => ⟨fun h => ⟨h.1, hTS h.2⟩, fun h => ⟨h.1, hkeep p h.2 h.1⟩⟩
  rw [hinter]
  exact hcard

/-- Removing k points destroys at most k times (n−1)/3 four-point lines.
This also controls configurations with a small exceptional set off a curve. -/
private lemma delete_points_bound {S T : Finset ℝ²} (hTS : T ⊆ S) :
    3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard + (S \ T).card * (S.card - 1) := by
  let A := (four_lines_finite S).toFinset
  let B := (four_lines_finite T).toFinset
  let through := fun p : ℝ² => A.filter (fun L => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ hL => (four_lines_finite S).mem_toFinset.mp hL
  have cover : A ⊆ B ∪ (S \ T).biUnion through := by
    intro L hL
    by_cases hkeep : ∀ p ∈ S, p ∈ L → p ∈ T
    · exact Finset.mem_union_left _ ((four_lines_finite T).mem_toFinset.mpr
        (mem_after_restriction hTS (hA L hL) hkeep))
    · push Not at hkeep
      obtain ⟨p, hp, hpL, hdel⟩ := hkeep
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp, hdel⟩, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩)
  have hsum : 3 * (∑ p ∈ S \ T, (through p).card) ≤ (S \ T).card * (S.card - 1) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ S \ T, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => pencil_bound hA (Finset.mem_sdiff.mp hp).1
      _ = _ := by simp
  have hcount := (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le ..) B.card))
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S),
    Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
  change 3 * A.card ≤ 3 * B.card + (S \ T).card * (S.card - 1)
  omega



private theorem support_choice (T B : Finset ℝ²) (gen : (∀ p ∈ T, p ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]))) :
    ∃ W : ℝ² → Finset ℝ², ∀ p ∈ T \ B, W p ⊆ B ∧
      (∀ S, W p ⊆ S → (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) ∧
      ∀ a ∈ W p, ∃ b ∈ W p, a ≠ b ∧ p ∈ line[ℝ,a,b] := by
  classical
  have aux (p : ℝ²) : ∃ F : Finset ℝ², p ∈ T \ B → F ⊆ B ∧
      (∀ S, F ⊆ S → (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) ∧
      ∀ a ∈ F, ∃ b ∈ F, a ≠ b ∧ p ∈ line[ℝ,a,b] := by
    by_cases hp : p ∈ T \ B
    · obtain ⟨ht,hnot⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hL,hp₁,hp₂⟩ := (gen p ht).resolve_left hnot
      let F : Finset ℝ² := {a,b,c,d}
      have ma : a ∈ F := by simp [F]
      have mb : b ∈ F := by simp [F]
      have mc : c ∈ F := by simp [F]
      have md : d ∈ F := by simp [F]
      refine ⟨F,fun _ => ⟨?_,?_,?_⟩⟩
      · simp [F, Finset.insert_subset_iff, ha,hb,hc,hd]
      · intro S hS
        exact ⟨a,hS ma,b,hS mb,c,hS mc,d,hS md,hab,hcd,hL,hp₁,hp₂⟩
      · intro x hx
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact ⟨b,mb,hab,hp₁⟩
        · exact ⟨a,ma,hab.symm,by simpa only [Set.pair_comm x a] using hp₁⟩
        · exact ⟨d,md,hcd,hp₂⟩
        · exact ⟨c,mc,hcd.symm,by simpa only [Set.pair_comm x c] using hp₂⟩
    · exact ⟨∅,fun hm => (hp hm).elim⟩
  choose W hW using aux
  exact ⟨W,hW⟩

/-- Uniform density survives while discarding poorly supported anchors and all
nonanchors whose selected witnesses use one of the discarded anchors. -/
def H1 : Prop := ∀ s C : ℕ, 0 < s → ∀ T B : Finset ℝ²,
  (4*s)^2*C+1 ≤ T.card → B ⊆ T → B.card^2 ≤ C*T.card → (∀ p ∈ T, p ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) →
  T.card^2 ≤ s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard →
  ∃ V A : Finset ℝ², A ⊆ B ∧ A ⊆ V ∧ V ⊆ T ∧ T.card ≤ 2*V.card ∧
    T.card^2 ≤ (2*s)*(linesWithPointsFor 4 (V : Set ℝ²)).ncard ∧
    (∀ p ∈ V, p ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) ∧ (∀ a ∈ A, A.card ≤ ((C+1)*(4*s)) * ((V \ A).filter
        (fun p => ∃ b ∈ A, a ≠ b ∧ p ∈ line[ℝ,a,b])).card)

/-- The residual asks only about configurations whose every anchor supports
a fixed positive proportion of the anchor count in distinct generated points. -/
def H2 : Prop := ∀ s C q : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
  N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ C*T.card →
  (∀ p ∈ T, p ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) → (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
        (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
  s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2

theorem supported_extraction : H1 := by
  classical
  intro s C spos T B hsize sub budget gen dense
  let U := T \ B
  obtain ⟨W,hW⟩ := support_choice T B gen
  obtain ⟨A,hAB,X,hX,hmem,lost,used⟩ := anchor_core U B W
    (fun p hp => (hW p hp).1) ((C+1)*(4*s))
  let V := A ∪ X
  have AV : A ⊆ V := Finset.subset_union_left
  have XV : X ⊆ V := Finset.subset_union_right
  have VT : V ⊆ T := Finset.union_subset (hAB.trans sub) (hX.trans Finset.sdiff_subset)
  have ux : X ⊆ T \ B := hX
  have vx : V \ A = X := by
    ext p
    simp only [V,Finset.mem_sdiff,Finset.mem_union]
    have hh : p ∈ X → p ∉ A := fun hx ha => (Finset.mem_sdiff.mp (ux hx)).2 (hAB ha)
    tauto
  have smallB : (4*s)*B.card ≤ T.card := by
    have sq : ((4*s)*B.card)^2 ≤ T.card^2 := calc
      _ = (4*s)^2 * B.card^2 := by ring
      _ ≤ (4*s)^2 * (C*T.card) := Nat.mul_le_mul_left _ budget
      _ = ((4*s)^2*C)*T.card := by ring
      _ ≤ T.card*T.card := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    nlinarith only [sq]
  have smallX : (4*s)*(U \ X).card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < C+1)
    calc
      (C+1)*((4*s)*(U \ X).card) = ((C+1)*(4*s))*(U \ X).card := by ring
      _ ≤ B.card^2 := lost
      _ ≤ C*T.card := budget
      _ ≤ (C+1)*T.card := Nat.mul_le_mul_right _ (by omega)
  have missing : (T \ V).card ≤ B.card+(U \ X).card := by
    have h₀ := Finset.card_sdiff_add_card_eq_card sub
    have h₁ := Finset.card_sdiff_add_card_eq_card hX
    have h₂ := Finset.card_sdiff_add_card_eq_card VT
    have h₃ := Finset.card_le_card XV
    change U.card+B.card=T.card at h₀
    omega
  have small : (2*s)*(T \ V).card ≤ T.card := by
    have h := Nat.mul_le_mul_left (4*s) missing
    rw [Nat.mul_add] at h
    nlinarith only [h,smallB,smallX]
  have small2 : 2*(T \ V).card ≤ T.card :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*s)).trans small
  have part := Finset.card_sdiff_add_card_eq_card VT
  refine ⟨V,A,hAB,AV,VT,by omega,?_,?_,?_⟩
  · have loss := delete_points_bound VT
    have scaledLoss := Nat.mul_le_mul_left (2*s) loss
    have lossCost : ((2*s)*(T \ V).card)*(T.card-1) ≤ T.card^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul small (Nat.sub_le ..)
    have d6 := Nat.mul_le_mul_left 6 dense
    nlinarith only [scaledLoss,lossCost,d6]
  · intro p hp
    by_cases ha : p ∈ A
    · exact Or.inl ha
    · have hx := vx ▸ Finset.mem_sdiff.mpr ⟨hp,ha⟩
      exact Or.inr ((hW p (hX hx)).2.1 A ((hmem p).mp hx).2)
  · intro a ha
    have hs := used a ha
    have hcardA := Finset.card_le_card hAB
    rw [vx]
    apply (hcardA.trans hs).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro p hp
    obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hb,hne,hL⟩ := (hW p (hX hx)).2.2 a hax
    exact Finset.mem_filter.mpr ⟨hx,b,((hmem p).mp hx).2 hb,hne,hL⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro extract sparse s C hs
  obtain ⟨M,gap⟩ := sparse (2*s) (2*C) ((C+1)*(4*s)) (by omega)
  refine ⟨max ((4*s)^2*C+1) (2*M), ?_⟩
  intro T B size cap sub budget gen
  by_contra! dense
  obtain ⟨V,A,hAB,hAV,hVT,len,retained,hgen,hsup⟩ :=
    extract s C hs T B (by omega) sub budget gen dense
  have hca : A.card^2 ≤ B.card^2 := Nat.pow_le_pow_left (Finset.card_le_card hAB) 2
  have cb : A.card^2 ≤ (2*C)*V.card := calc
    _ ≤ B.card^2 := hca
    _ ≤ C*T.card := budget
    _ ≤ C*(2*V.card) := Nat.mul_le_mul_left _ len
    _ = _ := by ring
  have small := gap V A (by omega) (cap.subset (by exact_mod_cast hVT)) hAV cb hgen hsup
  have subsize := Nat.pow_le_pow_left (Finset.card_le_card hVT) 2
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R11
