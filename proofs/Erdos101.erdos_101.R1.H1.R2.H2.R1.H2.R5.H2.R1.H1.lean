import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1

/-!
Four-class high-degree rainbow core extraction via iterative low-degree peeling
and affine line uniqueness through two distinct points.
-/

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R1
-- Credit: @NlkIas9

section

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_two_mem {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) (hne : p ≠ q) : L1 = L2 := by
  rcases h1.1 with ⟨a1, _, b1, _, _, rfl⟩
  rcases h2.1 with ⟨a2, _, b2, _, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hne)

private lemma card_filter_le_other {W A : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    {S : Set ℝ²} (hdisj : Disjoint W A) (hBline : ∀ L ∈ B, L ∈ linesWithPointsFor 4 S)
    (hAuniq : ∀ L ∈ B, (A.filter (fun q => q ∈ L)).card = 1) {p : ℝ²} (hp : p ∈ W) :
    (B.filter (fun L => p ∈ L)).card ≤ A.card := by
  have hex : ∀ L ∈ B.filter (fun L => p ∈ L), ∃ q ∈ A, q ∈ L := by
    intro L hL
    have hcard := hAuniq L (Finset.mem_filter.mp hL).1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
    have hqmem : q ∈ A.filter (fun q => q ∈ L) := hq ▸ Finset.mem_singleton_self q
    exact ⟨q, (Finset.mem_filter.mp hqmem).1, (Finset.mem_filter.mp hqmem).2⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ B.filter (fun L => p ∈ L) then Classical.choose (hex L h) else p
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro L hL
    have hL' : L ∈ B.filter (fun L => p ∈ L) := Finset.mem_coe.mp hL
    change f L ∈ A
    simp only [f, dif_pos hL']
    exact (Classical.choose_spec (hex L hL')).1
  · intro L1 hL1 L2 hL2 heq
    have hL1' : L1 ∈ B.filter (fun L => p ∈ L) := Finset.mem_coe.mp hL1
    have hL2' : L2 ∈ B.filter (fun L => p ∈ L) := Finset.mem_coe.mp hL2
    simp only [f, dif_pos hL1', dif_pos hL2'] at heq
    set q := Classical.choose (hex L1 hL1')
    have hqA : q ∈ A := (Classical.choose_spec (hex L1 hL1')).1
    have hq1 : q ∈ L1 := (Classical.choose_spec (hex L1 hL1')).2
    have hq2 : q ∈ L2 := heq ▸ (Classical.choose_spec (hex L2 hL2')).2
    have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hqA)
    exact line_eq_of_two_mem
      (hBline L1 (Finset.mem_filter.mp hL1').1) (hBline L2 (Finset.mem_filter.mp hL2').1)
      (Finset.mem_filter.mp hL1').2 hq1 (Finset.mem_filter.mp hL2').2 hq2 hne

private lemma card_B_le_mul {W A : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    {S : Set ℝ²} (hdisj : Disjoint W A) (hBline : ∀ L ∈ B, L ∈ linesWithPointsFor 4 S)
    (hWuniq : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1)
    (hAuniq : ∀ L ∈ B, (A.filter (fun q => q ∈ L)).card = 1) :
    B.card ≤ W.card * A.card := by
  have h1 : B.card = ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card := by
    rw [Finset.sum_congr rfl fun L hL => hWuniq L hL]
    simp
  have h2 : ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card =
      ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, h2]
  calc ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card
      ≤ ∑ _p ∈ W, A.card := Finset.sum_le_sum fun p hp => card_filter_le_other hdisj hBline hAuniq hp
    _ = W.card * A.card := by simp

private lemma filter_erase_eq {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²} (hpL : p ∉ L) :
    (W.erase p).filter (fun x => x ∈ L) = W.filter (fun x => x ∈ L) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxW⟩, hxL⟩; exact ⟨hxW, hxL⟩
  · rintro ⟨hxW, hxL⟩; exact ⟨⟨fun h => hpL (h ▸ hxL), hxW⟩, hxL⟩

private lemma erase_deficit {W W' : Finset ℝ²} {p : ℝ²} (hsub : W' ⊆ W) (hp : p ∈ W') :
    ((W.card - (W'.erase p).card : ℕ) : ℝ) = ((W.card - W'.card : ℕ) : ℝ) + 1 := by
  have hle : W'.card ≤ W.card := Finset.card_le_card hsub
  have hpos : 1 ≤ W'.card := Finset.one_le_card.mpr ⟨p, hp⟩
  have her : (W'.erase p).card = W'.card - 1 := Finset.card_erase_of_mem hp
  have hnat : W.card - (W'.erase p).card = (W.card - W'.card) + 1 := by omega
  exact_mod_cast hnat

private lemma filter_not_card_sub {B : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²} :
    (B.card : ℝ) - ((B.filter (fun L => p ∉ L)).card : ℝ) =
      ((B.filter (fun L => p ∈ L)).card : ℝ) := by
  have h : (B.filter (fun L => p ∈ L)).card + (B.filter (fun L => p ∉ L)).card = B.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not B B (fun L => p ∈ L)),
      Finset.filter_union_filter_not_eq]
  have h' : ((B.filter (fun L => p ∈ L)).card : ℝ) + ((B.filter (fun L => p ∉ L)).card : ℝ) =
      (B.card : ℝ) := by exact_mod_cast h
  linarith

private lemma card_four_disj_le {S W0 W1 W2 W3 : Finset ℝ²}
    (h0 : W0 ⊆ S) (h1 : W1 ⊆ S) (h2 : W2 ⊆ S) (h3 : W3 ⊆ S)
    (d01 : Disjoint W0 W1) (d02 : Disjoint W0 W2) (d03 : Disjoint W0 W3)
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3) :
    W0.card + W1.card + W2.card + W3.card ≤ S.card := by
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hd012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  have hd0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hcard : (W0 ∪ W1 ∪ W2 ∪ W3).card = W0.card + W1.card + W2.card + W3.card := by
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint d01]
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma class_card_ge {η : ℝ} {S W A : Finset ℝ²}
    {B : Finset (AffineSubspace ℝ ℝ²)} (hAS : A ⊆ S)
    (hBcard : (η / 8) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ))
    (hBA : B.card ≤ W.card * A.card) :
    (η / 8) * (S.card : ℝ) ≤ (W.card : ℝ) := by
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hA : (A.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hAS
    have hBmul : (B.card : ℝ) ≤ (W.card : ℝ) * (S.card : ℝ) := by
      have h1 : (B.card : ℝ) ≤ (W.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hBA
      exact h1.trans (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _))
    nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1.H1 := by
  intro η hη S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 B' hB' hBr
  set t : ℝ := (η / 8) * (S.card : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hpeel : ∀ k : ℕ, ∀ W0' W1' W2' W3' : Finset ℝ², ∀ B'' : Finset (AffineSubspace ℝ ℝ²),
      W0'.card + W1'.card + W2'.card + W3'.card = k →
      W0' ⊆ W0 → W1' ⊆ W1 → W2' ⊆ W2 → W3' ⊆ W3 → B'' ⊆ B' →
      (∀ L ∈ B'',
        (W0'.filter (fun p => p ∈ L)).card = 1 ∧
        (W1'.filter (fun p => p ∈ L)).card = 1 ∧
        (W2'.filter (fun p => p ∈ L)).card = 1 ∧
        (W3'.filter (fun p => p ∈ L)).card = 1) →
      (B'.card : ℝ) - (B''.card : ℝ) ≤
        t * (((W0.card - W0'.card : ℕ) : ℝ) + ((W1.card - W1'.card : ℕ) : ℝ) +
             ((W2.card - W2'.card : ℕ) : ℝ) + ((W3.card - W3'.card : ℕ) : ℝ)) →
      ∃ V0 ⊆ W0, ∃ V1 ⊆ W1, ∃ V2 ⊆ W2, ∃ V3 ⊆ W3, ∃ C ⊆ B',
        (B'.card : ℝ) - (C.card : ℝ) ≤
          t * (((W0.card - V0.card : ℕ) : ℝ) + ((W1.card - V1.card : ℕ) : ℝ) +
               ((W2.card - V2.card : ℕ) : ℝ) + ((W3.card - V3.card : ℕ) : ℝ)) ∧
        (∀ L ∈ C,
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ V0, t ≤ (C.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V1, t ≤ (C.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V2, t ≤ (C.filter (fun L => p ∈ L)).card) ∧
        (∀ p ∈ V3, t ≤ (C.filter (fun L => p ∈ L)).card) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro W0' W1' W2' W3' B'' hk s0 s1 s2 s3 sB huniq hdef
      by_cases hd0 : ∀ p ∈ W0', t ≤ (B''.filter (fun L => p ∈ L)).card
      · by_cases hd1 : ∀ p ∈ W1', t ≤ (B''.filter (fun L => p ∈ L)).card
        · by_cases hd2 : ∀ p ∈ W2', t ≤ (B''.filter (fun L => p ∈ L)).card
          · by_cases hd3 : ∀ p ∈ W3', t ≤ (B''.filter (fun L => p ∈ L)).card
            · exact ⟨W0', s0, W1', s1, W2', s2, W3', s3, B'', sB, hdef, huniq, hd0, hd1, hd2, hd3⟩
            · push Not at hd3
              obtain ⟨p, hp, hlt⟩ := hd3
              have hlt_k : W0'.card + W1'.card + W2'.card + (W3'.erase p).card < k := by
                have := Finset.card_erase_lt_of_mem hp; omega
              refine ih _ hlt_k W0' W1' W2' (W3'.erase p) (B''.filter (fun L => p ∉ L)) rfl
                s0 s1 s2 ((Finset.erase_subset p W3').trans s3) ((Finset.filter_subset _ _).trans sB) ?_ ?_
              · intro L hL
                obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
                obtain ⟨u0, u1, u2, u3⟩ := huniq L hLB
                exact ⟨u0, u1, u2, by rw [filter_erase_eq hpL]; exact u3⟩
              · rw [erase_deficit s3 hp]
                linarith [filter_not_card_sub (B := B'') (p := p)]
          · push Not at hd2
            obtain ⟨p, hp, hlt⟩ := hd2
            have hlt_k : W0'.card + W1'.card + (W2'.erase p).card + W3'.card < k := by
              have := Finset.card_erase_lt_of_mem hp; omega
            refine ih _ hlt_k W0' W1' (W2'.erase p) W3' (B''.filter (fun L => p ∉ L)) rfl
              s0 s1 ((Finset.erase_subset p W2').trans s2) s3 ((Finset.filter_subset _ _).trans sB) ?_ ?_
            · intro L hL
              obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
              obtain ⟨u0, u1, u2, u3⟩ := huniq L hLB
              exact ⟨u0, u1, by rw [filter_erase_eq hpL]; exact u2, u3⟩
            · rw [erase_deficit s2 hp]
              linarith [filter_not_card_sub (B := B'') (p := p)]
        · push Not at hd1
          obtain ⟨p, hp, hlt⟩ := hd1
          have hlt_k : W0'.card + (W1'.erase p).card + W2'.card + W3'.card < k := by
            have := Finset.card_erase_lt_of_mem hp; omega
          refine ih _ hlt_k W0' (W1'.erase p) W2' W3' (B''.filter (fun L => p ∉ L)) rfl
            s0 ((Finset.erase_subset p W1').trans s1) s2 s3 ((Finset.filter_subset _ _).trans sB) ?_ ?_
          · intro L hL
            obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
            obtain ⟨u0, u1, u2, u3⟩ := huniq L hLB
            exact ⟨u0, by rw [filter_erase_eq hpL]; exact u1, u2, u3⟩
          · rw [erase_deficit s1 hp]
            linarith [filter_not_card_sub (B := B'') (p := p)]
      · push Not at hd0
        obtain ⟨p, hp, hlt⟩ := hd0
        have hlt_k : (W0'.erase p).card + W1'.card + W2'.card + W3'.card < k := by
          have := Finset.card_erase_lt_of_mem hp; omega
        refine ih _ hlt_k (W0'.erase p) W1' W2' W3' (B''.filter (fun L => p ∉ L)) rfl
          ((Finset.erase_subset p W0').trans s0) s1 s2 s3 ((Finset.filter_subset _ _).trans sB) ?_ ?_
        · intro L hL
          obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
          obtain ⟨u0, u1, u2, u3⟩ := huniq L hLB
          exact ⟨by rw [filter_erase_eq hpL]; exact u0, u1, u2, u3⟩
        · rw [erase_deficit s0 hp]
          linarith [filter_not_card_sub (B := B'') (p := p)]
  obtain ⟨V0, s0, V1, s1, V2, s2, V3, s3, C, sC, hdef, huniq, hd0, hd1, hd2, hd3⟩ :=
    hpeel _ W0 W1 W2 W3 B' rfl (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.Subset.refl _)
      (Finset.Subset.refl _) (Finset.Subset.refl _)
      (fun L hL => (hBr L hL).2) (by simp)
  have hsum_le : (((W0.card - V0.card : ℕ) : ℝ) + ((W1.card - V1.card : ℕ) : ℝ) +
      ((W2.card - V2.card : ℕ) : ℝ) + ((W3.card - V3.card : ℕ) : ℝ)) ≤ (S.card : ℝ) := by
    have h4 := card_four_disj_le h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
    have hnat : (W0.card - V0.card) + (W1.card - V1.card) + (W2.card - V2.card) + (W3.card - V3.card) ≤ S.card := by
      omega
    exact_mod_cast hnat
  have hCcard : (η / 8) * (S.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    have hdefS : (B'.card : ℝ) - (C.card : ℝ) ≤ t * (S.card : ℝ) :=
      hdef.trans (mul_le_mul_of_nonneg_left hsum_le ht0)
    have hts : t * (S.card : ℝ) = (η / 8) * (S.card : ℝ) ^ 2 := by simp only [t]; ring
    have hS2 : 0 ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hCline : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hBr L (sC hL)).1
  have hV0card : (η / 8) * (S.card : ℝ) ≤ (V0.card : ℝ) :=
    class_card_ge (s1.trans h1) hCcard
      (card_B_le_mul (d01.mono s0 s1) hCline (fun L hL => (huniq L hL).1) (fun L hL => (huniq L hL).2.1))
  have hV1card : (η / 8) * (S.card : ℝ) ≤ (V1.card : ℝ) :=
    class_card_ge (s0.trans h0) hCcard
      (card_B_le_mul (d01.symm.mono s1 s0) hCline (fun L hL => (huniq L hL).2.1) (fun L hL => (huniq L hL).1))
  have hV2card : (η / 8) * (S.card : ℝ) ≤ (V2.card : ℝ) :=
    class_card_ge (s0.trans h0) hCcard
      (card_B_le_mul (d02.symm.mono s2 s0) hCline (fun L hL => (huniq L hL).2.2.1) (fun L hL => (huniq L hL).1))
  have hV3card : (η / 8) * (S.card : ℝ) ≤ (V3.card : ℝ) :=
    class_card_ge (s0.trans h0) hCcard
      (card_B_le_mul (d03.symm.mono s3 s0) hCline (fun L hL => (huniq L hL).2.2.2) (fun L hL => (huniq L hL).1))
  exact ⟨V0, s0, V1, s1, V2, s2, V3, s3, C, sC,
    hV0card, hV1card, hV2card, hV3card, hCcard, huniq, hd0, hd1, hd2, hd3⟩

end
