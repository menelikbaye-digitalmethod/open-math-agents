import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6
import Mathlib

/-!
# Disjoint anchor certificates for four-point lines

Suppose n points have b generating anchors, b² ≤ Cn and at least n²/s
four-point lines. Once n ≥ 8sC and n > 0, there are more than
b/(256s(C+1)) pairwise disjoint sets of at most sixteen anchors. Each set generates four collinear points. Their lines are pairwise distinct
and each differs from every line spanned by two original anchors. A maximal family gives a set of anchors and a set of used lines, while
the geometric deletion estimate bounds the rich lines this set can destroy.

The remaining question asks whether a small anchor cut makes surviving
nonsecant lines sparse in configurations carrying that many certificates.
The final lemma also transfers the generic-anchor theorem from #41672
and #45711 to an explicitly bounded exceptional set. CataP97 obtained
a related exceptional-set estimate independently in team note #223907.
The finite four-point line lemmas follow mattdorman’s #39800 and #41081.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1

open EuclideanGeometry Finset
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt_eq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hfilt_eq]
    exact four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp htwo
  have hpU := Finset.mem_filter.mp hp
  have hqU := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpU.1, q, hqU.1, hpq, line_through hL hpU.2 hqU.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

/-- The arithmetic cost of the cut, including all remaining anchor secants. -/
private theorem sparsity_after_cut (T B D U : Finset ℝ²) (s C : ℕ)
    (hn : 8*s*C ≤ T.card) (hBT : B ⊆ T) (hbudget : B.card^2 ≤ C*T.card)
    (hsmall : 16*s*(C+1)*D.card ≤ B.card)
    (hremoved : (T \ U).card ≤ D.card*(1+2*B.card))
    (hlines : 3*(linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      3*(linesWithPointsFor 4 (U : Set ℝ²)).ncard + (T \ U).card*T.card)
    (hafter : ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → L ≠ line[ℝ,a,b]) →
          2*s*A.card < T.card^2) :
    s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2 := by
  classical

  let K := (four_lines_finite U).toFinset
  let secants := (B ×ˢ B).image (fun ab => line[ℝ,ab.1,ab.2])
  let A := K \ secants
  have hfew : 2*s*A.card < T.card^2 := by
    apply hafter A
    intro L hL
    obtain ⟨hK,hnsec⟩ := mem_sdiff.mp hL
    refine ⟨(four_lines_finite U).mem_toFinset.mp hK,fun a ha b hb _ h => hnsec ?_⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h.symm⟩
  have secant_card : secants.card ≤ B.card^2 := by
    exact card_image_le.trans_eq (by rw [card_product,pow_two])
  have hK : (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ A.card + B.card^2 := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
    calc
      K.card = A.card + (K ∩ secants).card := (card_sdiff_add_card_inter K secants).symm
      _ ≤ _ := Nat.add_le_add_left ((card_le_card inter_subset_right).trans secant_card) _
  have hb := card_le_card hBT
  have hsD : 8*s*D.card*(1+2*B.card) ≤ T.card := by
    refine Nat.le_of_mul_le_mul_left (c := C+1) ?_ (by omega)
    nlinarith only [Nat.mul_le_mul_right (1+2*B.card) hsmall,hbudget,hb,Nat.zero_le T.card]
  have hR : 8*s*(T \ U).card ≤ T.card := by
    calc
      _ ≤ (8*s)*(D.card*(1+2*B.card)) := Nat.mul_le_mul_left _ hremoved
      _ = _ := by ring
      _ ≤ _ := hsD
  have hB : 8*s*B.card^2 ≤ T.card^2 := by
    calc
      _ ≤ (8*s)*(C*T.card) := Nat.mul_le_mul_left _ hbudget
      _ = (8*s*C)*T.card := by ring
      _ ≤ T.card*T.card := Nat.mul_le_mul_right _ hn
      _ = _ := (pow_two _).symm
  have hraw : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (U : Set ℝ²)).ncard + (T \ U).card*T.card := by omega
  nlinarith only [Nat.mul_le_mul_left s hraw, Nat.mul_le_mul_left s hK,
    Nat.mul_le_mul_right T.card hR, hB, hfew]

/-- A maximal collection with disjoint supports and distinct labels meets
each further admissible pair in either its support or its label. -/
private theorem maximal_certificates {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α × β)) :
    ∃ M ⊆ F, (M : Set (Finset α × β)).PairwiseDisjoint Prod.fst ∧
      Set.InjOn Prod.snd (M : Set (Finset α × β)) ∧
      ∀ e ∈ F, Disjoint e.1 (M.biUnion Prod.fst) → e.2 ∈ M.image Prod.snd := by
  classical
  let families := F.powerset.filter (fun M : Finset (Finset α × β) =>
    (M : Set (Finset α × β)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset α × β)))
  have hzero : ∅ ∈ families := by simp [families]
  obtain ⟨M,hM,hmax⟩ := families.exists_max_image (fun M => M.card) ⟨∅,hzero⟩
  obtain ⟨hMF,dis,inj⟩ := mem_filter.mp hM
  refine ⟨M,mem_powerset.mp hMF,dis,inj,?_⟩
  intro e he apart
  by_contra fresh
  have hnot : e ∉ M := fun h => fresh (mem_image_of_mem Prod.snd h)
  have hnew : insert e M ∈ families := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he (mem_powerset.mp hMF)),?_,?_⟩
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨dis,fun f hf _ => apart.mono_right (subset_biUnion_of_mem Prod.fst hf)⟩
    · rw [coe_insert,Set.injOn_insert hnot]
      exact ⟨inj,fun ⟨f,hf,eq⟩ => fresh (mem_image.mpr ⟨f,hf,eq⟩)⟩
  have larger := hmax (insert e M) hnew
  rw [card_insert_of_notMem hnot] at larger
  omega


/-- Combine pointwise witnesses into one finite set of anchors. -/
private theorem joint_witness {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (P : Finset β) (k : ℕ) (supports : Finset α → β → Prop)
    (mono : ∀ ⦃Q R : Finset α⦄, Q ⊆ R → ∀ ⦃p⦄, supports Q p → supports R p)
    (pick : ∀ p ∈ P, ∃ Q ⊆ G, Q.card ≤ k ∧ supports Q p) :
    ∃ Q ⊆ G, Q.card ≤ k*P.card ∧ ∀ p ∈ P, supports Q p := by
  classical
  have chooseOne (p : β) : ∃ Q ⊆ G, Q.card ≤ k ∧ (p ∈ P → supports Q p) := by
    by_cases h : p ∈ P
    · obtain ⟨Q,hQ,hk,hp⟩ := pick p h
      exact ⟨Q,hQ,hk,fun _ => hp⟩
    · exact ⟨∅,empty_subset _,by simp,fun hp => (h hp).elim⟩
  choose w wsub wcard hw using chooseOne
  refine ⟨P.biUnion w,biUnion_subset.mpr (fun p _ => wsub p),?_,?_⟩
  · calc
      _ ≤ ∑ p ∈ P, (w p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, k := sum_le_sum (fun p _ => wcard p)
      _ = _ := by simp [Nat.mul_comm]
  · intro p hp
    exact mono (subset_biUnion_of_mem w hp) (hw p hp)


/-- A quadratic number of four-point lines forces disjoint anchor sets that
generate distinct four-point lines outside the original anchor secants. -/
private theorem force_packing (supports : Finset ℝ² → ℝ² → Prop)
    (mono : ∀ ⦃Q R : Finset ℝ²⦄, Q ⊆ R → ∀ ⦃p⦄, supports Q p → supports R p)
    (empty : ∀ p, ¬supports ∅ p)
    (chooseFour : ∀ G p, supports G p → ∃ Q ⊆ G, Q.card ≤ 4 ∧ supports Q p)
    (T B : Finset ℝ²) (s C : ℕ) (hpos : 0 < T.card) (hn : 8*s*C ≤ T.card)
    (hBT : B ⊆ T) (hbudget : B.card^2 ≤ C*T.card)
    (dense : T.card^2 ≤ s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard)
    (drop : ∀ D ⊆ B, ∃ U : Finset ℝ², B \ D ⊆ U ∧ U ⊆ T ∧
      (∀ p ∈ U, supports (B \ D) p) ∧ (T \ U).card ≤ D.card*(1+2*B.card) ∧
      3*(linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        3*(linesWithPointsFor 4 (U : Set ℝ²)).ncard + (T \ U).card*T.card) :
    ∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supports e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b] := by
  classical
  let allLines := (T ×ˢ T).image (fun z => line[ℝ,z.1,z.2])
  let admissible (e : Finset ℝ² × AffineSubspace ℝ ℝ²) : Prop :=
    e.1.Nonempty ∧ e.1.card ≤ 16 ∧ ∃ P ⊆ T, P.card = 4 ∧
      (∀ p ∈ P, supports e.1 p) ∧ e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
        ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]
  let F := (B.powerset ×ˢ allLines).filter admissible
  obtain ⟨M,hMF,hdis,hinj,hit⟩ := maximal_certificates F
  have support_sub (e) (he : e ∈ M) : e.1 ⊆ B :=
    mem_powerset.mp (mem_product.mp (mem_filter.mp (hMF he)).1).1
  have valid (e) (he : e ∈ M) : admissible e := (mem_filter.mp (hMF he)).2
  refine ⟨M,?_,hdis,hinj,fun e he => ⟨support_sub e he,valid e he⟩⟩
  by_contra! small
  let D := M.biUnion Prod.fst
  have hDB : D ⊆ B := biUnion_subset.mpr support_sub
  have hD : D.card ≤ 16*M.card := by
    calc
      _ ≤ ∑ e ∈ M, e.1.card := card_biUnion_le
      _ ≤ ∑ _e ∈ M, 16 := sum_le_sum (fun e he => (valid e he).2.1)
      _ = _ := by simp [Nat.mul_comm]
  have hsmall : 16*s*(C+1)*D.card ≤ B.card := by
    calc
      _ ≤ 16*s*(C+1)*(16*M.card) := Nat.mul_le_mul_left _ hD
      _ = 256*s*(C+1)*M.card := by ring
      _ ≤ _ := small
  obtain ⟨U,_,hUT,hgen,hremoved,hlines⟩ := drop D hDB
  apply (not_lt_of_ge dense)
  apply sparsity_after_cut T B D U s C hn hBT hbudget hsmall hremoved hlines
  intro A family
  have cover : A ⊆ M.image Prod.snd := by
    intro L hL
    obtain ⟨hfour,hsec⟩ := family L hL
    let P := U.filter (fun p => p ∈ L)
    have hp4 : P.card = 4 := four_points hfour
    have hPU : P ⊆ U := filter_subset ..
    obtain ⟨Q,hQG,hsize,hw⟩ := joint_witness (B \ D) P 4 supports mono
      (fun p hp => chooseFour _ p (hgen p (hPU hp)))
    have hQne : Q.Nonempty := by
      obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
      by_contra he
      exact empty p ((not_nonempty_iff_eq_empty.mp he) ▸ hw p hp)
    have hLine : L ∈ allLines := by
      obtain ⟨x,hx,y,hy,_,eq⟩ := hfour.1
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hUT hx,hUT hy⟩,eq⟩
    apply hit (Q,L)
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (hQG.trans sdiff_subset),hLine⟩,?_⟩
      exact ⟨hQne,by simpa only [hp4] using hsize,P,hPU.trans hUT,hp4,hw,
        line_mem_four_of_subset hPU hfour (fun _ hp => hp),hsec⟩
    · exact Finset.disjoint_left.mpr (fun x hx => (mem_sdiff.mp (hQG hx)).2)
  have hA : A.card ≤ M.card := (card_le_card cover).trans card_image_le
  have hcost : 4*s*M.card ≤ T.card := by
    apply le_trans _ (small.trans (card_le_card hBT))
    apply Nat.mul_le_mul_right
    nlinarith only [Nat.zero_le s,Nat.zero_le (s*C)]
  have hnSq : T.card ≤ T.card^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hpos
  nlinarith only [hpos,hnSq,hcost,Nat.mul_le_mul_left (2*s) hA]


/-- An anchor generates itself and a nonanchor has a witness of four endpoints. -/
private theorem four_witnesses :
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ G p, supported G p → ∃ Q ⊆ G, Q.card ≤ 4 ∧ supported Q p := by
  dsimp only
  intro G p h
  rcases h with hp | ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hp,hq⟩
  · exact ⟨{p},singleton_subset_iff.mpr hp,by simp,Or.inl (mem_singleton_self _)⟩
  · let Q : Finset ℝ² := {a,b,c,d}
    have hQ : Q ⊆ G := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have hn : Q.card ≤ 4 := by
      have h₁ := card_insert_le a ({b,c,d} : Finset ℝ²)
      have h₂ := card_insert_le b ({c,d} : Finset ℝ²)
      have h₃ := card_insert_le c ({d} : Finset ℝ²)
      dsimp [Q]
      simp only [card_singleton] at h₃
      omega
    exact ⟨Q,hQ,hn,Or.inr ⟨a,by simp [Q],b,by simp [Q],c,by simp [Q],d,by simp [Q],
      hab,hcd,hne,hp,hq⟩⟩


/-- Generation and four-line loss when a prescribed set of anchors is removed. -/
def H1 : Prop :=
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ T B D : Finset ℝ², B ⊆ T → D ⊆ B → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, supported B p) →
    ∃ U : Finset ℝ², B \ D ⊆ U ∧ U ⊆ T ∧ (∀ p ∈ U, supported (B \ D) p) ∧
      (T \ U).card ≤ D.card * (1 + 2 * B.card) ∧
      3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        3 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard + (T \ U).card * T.card

/-- A dense configuration forces distinct nonsecant four-point lines generated
by pairwise disjoint sets of at most sixteen anchors apiece. -/
theorem rich_line_packing (drop : H1) :
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ T B : Finset ℝ², ∀ s C : ℕ, 0 < T.card → 8*s*C ≤ T.card →
    B ⊆ T → B.card^2 ≤ C*T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, supported B p) →
    T.card^2 ≤ s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supported e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) := by
  dsimp only
  intro T B s C hpos hn hBT hbudget cap gen dense
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  have mono : ∀ ⦃Q R⦄, Q ⊆ R → ∀ ⦃p⦄, supported Q p → supported R p := by
    intro Q R hQR p h
    rcases h with hp | ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hl,hp,hq⟩
    · exact Or.inl (hQR hp)
    · exact Or.inr ⟨a,hQR ha,b,hQR hb,c,hQR hc,d,hQR hd,hab,hcd,hl,hp,hq⟩
  exact force_packing supported mono (by simp [supported]) four_witnesses T B s C
    hpos hn hBT hbudget dense (fun D hDB => drop T B D hBT hDB cap gen)

/-- In configurations with many disjoint incidence certificates, find a small
anchor cut that makes the surviving nonsecant four-point lines sparse. -/
def H2 : Prop :=
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ F : Finset ℝ², F ⊆ B ∧ F.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, supported B p) →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supported e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) →
    ∃ D ⊆ B, 16 * s * (C + 1) * D.card ≤ B.card ∧
      ∀ U : Finset ℝ², B \ D ⊆ U → U ⊆ T → (∀ p ∈ U, supported (B \ D) p) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → L ≠ line[ℝ,a,b]) →
          2 * s * A.card < T.card ^ 2

/-- It suffices to hit the surviving nonsecant lines in configurations
which already contain a large disjoint family of incidence certificates. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6.H2 := by
  intro drop hit s C hs
  obtain ⟨N,cut⟩ := hit s C hs
  refine ⟨max N (8*s*C+1), ?_⟩
  intro T B hn hcap hBT hbudget hdep gen
  have hlarge : 8*s*C+1 ≤ T.card := (le_max_right ..).trans hn
  by_contra! dense
  have pack := rich_line_packing drop T B s C (by omega) (by omega) hBT hbudget hcap gen dense
  obtain ⟨D,hDB,hsmall,hafter⟩ := cut T B ((le_max_left ..).trans hn)
    hcap hBT hbudget hdep gen pack
  obtain ⟨U,hGU,hUT,generation,hremoved,hlines⟩ := drop T B D hBT hDB hcap gen
  exact (not_lt_of_ge dense) (sparsity_after_cut T B D U s C (by omega) hBT hbudget
    hsmall hremoved hlines (hafter U hGU hUT generation))


/-- The independent-anchor result from R6 extends to any configuration for
which deleting D restores local independence. The error depends on the actual
number of exceptional anchors. -/
theorem near_generic_bound (drop : H1) (generic : OMA.R_Erdos101_erdos_101_R3_H2_R6.H1) :
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ T B D : Finset ℝ², B ⊆ T → D ⊆ B → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, supported B p) →
    (∀ F : Finset ℝ², F ⊆ B \ D → F.card ≤ 12 →
      AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      3 * (B \ D).card.choose 2 + D.card * (1+2*B.card) * T.card := by
  dsimp only
  intro T B D hBT hDB hcap generation independent
  obtain ⟨U,hGU,_,hgen,hR,hlines⟩ := drop T B D hBT hDB hcap generation
  exact hlines.trans (Nat.add_le_add
    (Nat.mul_le_mul_left 3 (generic U (B \ D) hGU independent hgen))
    (Nat.mul_le_mul_right T.card hR))


end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1
