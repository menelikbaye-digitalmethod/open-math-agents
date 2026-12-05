import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2

/-!
# Adaptive curve avoidance in rich bipartite subgraphs

Join a point of W to each other point of S on a four-point line through it.
At least η² |S| / 2 centers see at least η² |S| / 2 points of W.
Split the centers according to membership in W. On the larger side, either
a bounded-degree curve already captures η² |S| / 8 points of W, or we
can select any fixed number k of distinct anchors from W. Each anchor
avoids a prescribed curve depending on all preceding choices, and the
anchors have at least (η² / 8)^(k+1) |S| common rich neighbors on that side.

The two geometric inverse questions concern internal and external common
centers respectively. The list records the newest anchor first.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Choosing one other point from each rich line gives at least as many distinct neighbors. -/
lemma rich_neighbors {S : Finset ℝ²} {p : ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (h : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ (S.filter (fun x => p ≠ x ∧ line[ℝ, p, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card := by
  classical
  let V := S.filter (fun x => p ≠ x ∧ line[ℝ, p, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have sub : A ⊆ V.image (fun x => line[ℝ,p,x]) := by
    intro L hL
    obtain ⟨hp, hr⟩ := h L hL
    obtain ⟨a, ha, b, hb, hab, e⟩ := hr.1
    subst L
    by_cases hpa : p = a
    · subst p
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hab, hr⟩, rfl⟩
    · have eqn := affineSpan_pair_eq_of_mem_of_mem_of_ne hp (left_mem_affineSpan_pair ℝ a b) hpa
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hpa, eqn ▸ hr⟩, eqn⟩
  exact (card_le_card sub).trans card_image_le

/-- Many centers have large degree into W. The loss is independent of the number of anchors. -/
lemma popular_centers {α β : Type*} (R : α → β → Prop) (W : Finset α) (S : Finset β)
    {η : ℝ} (hη : 0 < η) (hn : 0 < (S.card : ℝ))
    (hW : η * S.card ≤ W.card) (hsize : W.card ≤ S.card)
    (hdeg : ∀ p ∈ W, η * S.card ≤ (S.filter (R p)).card) :
    η ^ 2 / 2 * S.card ≤
      (S.filter (fun b => η ^ 2 / 2 * S.card ≤ (W.filter (fun p => R p b)).card)).card := by
  classical
  let a := η ^ 2 / 2 * S.card
  let G := S.filter (fun b => a ≤ (W.filter (fun p => R p b)).card)
  have edges : (∑ p ∈ W, ((S.filter (R p)).card : ℝ)) =
      ∑ b ∈ S, ((W.filter (fun p => R p b)).card : ℝ) := by
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := W) (t := S)
  have lower := W.card_nsmul_le_sum (fun p => ((S.filter (R p)).card : ℝ)) (η * S.card) hdeg
  rw [nsmul_eq_mul, edges] at lower
  have upper : (∑ b ∈ S, ((W.filter (fun p => R p b)).card : ℝ)) ≤
      ∑ b ∈ S, (a + if b ∈ G then (S.card : ℝ) else 0) := by
    apply sum_le_sum
    intro b hb
    by_cases h : b ∈ G
    · rw [if_pos h]
      have hc : ((W.filter (fun p => R p b)).card : ℝ) ≤ S.card := by
        exact_mod_cast (card_filter_le _ _).trans hsize
      dsimp [a]; nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) hn.le]
    · rw [if_neg h, add_zero]
      exact le_of_lt (lt_of_not_ge (fun hh => h (mem_filter.mpr ⟨hb, hh⟩)))
  have gsub : G ⊆ S := filter_subset _ _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter] at upper
  have gf : S.filter (· ∈ G) = G := by ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨gsub h,h⟩⟩
  rw [gf, sum_const, nsmul_eq_mul] at upper
  change a ≤ (G.card : ℝ)
  dsimp only [a] at *
  nlinarith [mul_le_mul_of_nonneg_right hW (mul_nonneg hη.le hn.le),
    (lower.trans upper)]

/-- For a family of centers each adjacent to many available points, one point retains
a positive fraction of the centers. -/
lemma retain_centers {α β : Type*} (R : α → β → Prop) (V : Finset α) (C : Finset β)
    {n a : ℝ} (ha : 0 < a) (hc : C.Nonempty)
    (hv : (V.card : ℝ) ≤ n)
    (h : ∀ b ∈ C, a * n < (V.filter (fun p => R p b)).card) :
    ∃ p ∈ V, a * C.card < (C.filter (R p)).card := by
  classical
  by_contra! bad
  have e := card_nsmul_lt_card_nsmul_of_lt_of_le (fun b p => R p b) hc h bad
  simp only [nsmul_eq_mul] at e
  have hc0 : 0 ≤ (C.card : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hv (mul_nonneg ha.le hc0)]

/-- Greedy extraction, allowing the forbidden polynomial to depend on all earlier choices
(in reverse order). Each step costs a factor a in the number of common centers. -/
lemma avoid_curves {β : Type*} (R : ℝ² → β → Prop) (W : Finset ℝ²) (T : Finset β)
    (B : List ℝ² → MvPolynomial (Fin 2) ℝ) (k : ℕ) {a n : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hk : (k : ℝ) ≤ a * n) (hw : (W.card : ℝ) ≤ n)
    (ht : a * n ≤ T.card)
    (hdeg : ∀ b ∈ T, 4 * a * n ≤ (W.filter (fun p => R p b)).card)
    (hmiss : ∀ l, ((W.filter (fun p => eval (fun i => p i) (B l) = 0)).card : ℝ) < a * n) :
    ∃ l : List ℝ², l.length = k ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
      (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
      ∃ C ⊆ T, a ^ (k+1) * n ≤ C.card ∧ ∀ b ∈ C, ∀ p ∈ l, R p b := by
  classical
  suffices aux : ∀ j ≤ k, ∃ l : List ℝ², l.length = j ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
      (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
      ∃ C ⊆ T, a ^ (j+1) * n ≤ C.card ∧ ∀ b ∈ C, ∀ p ∈ l, R p b by
    exact aux k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨[], rfl, by simp, by simp, by simp, T, Subset.rfl, by simpa using ht, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨l, hl, hnd, hW, hB, C, hCT, hC, hR⟩ := ih (by omega)
    let Z := W.filter (fun p => eval (fun i => p i) (B l) = 0)
    let bad := Z ∪ l.toFinset
    let V := W \ bad
    have hbad : (bad.card : ℝ) < 2 * a * n := by
      have hz := hmiss l
      change (Z.card : ℝ) < a * n at hz
      have hlist : (l.toFinset.card : ℝ) ≤ k := by
        exact_mod_cast l.toFinset_card_le.trans (by omega : l.length ≤ k)
      have hbound : (bad.card : ℝ) ≤ Z.card + l.toFinset.card := by exact_mod_cast card_union_le Z l.toFinset
      linarith
    have hV : V.card ≤ W.card := card_le_card sdiff_subset
    have hgood : ∀ b ∈ C, a * n < (V.filter (fun p => R p b)).card := by
      intro b hb
      have e : W.filter (fun p => R p b) \ bad = V.filter (fun p => R p b) := by
        ext p; simp [V, and_assoc, and_comm]
      have cnt := card_le_card_sdiff_add_card (s := W.filter (fun p => R p b)) (t := bad)
      rw [e] at cnt
      have cnt' : ((W.filter (fun p => R p b)).card : ℝ) ≤ (V.filter (fun p => R p b)).card + bad.card := by exact_mod_cast cnt
      linarith [hdeg b (hCT hb), mul_pos ha hn]
    have hcpos : 0 < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC
    have hcne : C.Nonempty := card_pos.mp (by exact_mod_cast hcpos)
    obtain ⟨p, hpV, hp⟩ := retain_centers R V C ha hcne (le_trans (by exact_mod_cast hV) hw) hgood
    have hmem := mem_sdiff.mp hpV
    have hnot : p ∉ l := fun hp => hmem.2 (mem_union_right _ (List.mem_toFinset.mpr hp))
    have hnon : eval (fun i => p i) (B l) ≠ 0 := fun he =>
      hmem.2 (mem_union_left _ (mem_filter.mpr ⟨hmem.1,he⟩))
    refine ⟨p :: l, by simp [hl], List.nodup_cons.mpr ⟨hnot,hnd⟩, ?_, ?_,
      C.filter (R p), (filter_subset _ _).trans hCT, ?_, ?_⟩
    · simpa using And.intro hmem.1 hW
    · intro u x v eqn
      cases u with
      | nil =>
        change p :: l = x :: v at eqn
        cases eqn
        exact hnon
      | cons y u =>
        exact hB u x v (List.cons.inj eqn).2
    · calc
        a ^ (j + 1 + 1) * n = a * (a ^ (j+1) * n) := by rw [pow_succ]; ring
        _ ≤ a * C.card := mul_le_mul_of_nonneg_left hC ha.le
        _ ≤ _ := hp.le
    · intro b hb x hx
      obtain ⟨hb, hpb⟩ := mem_filter.mp hb
      rcases List.mem_cons.mp hx with rfl | hold
      · exact hpb
      · exact hR b hb x hold

/-- The inverse problem with common rich centers inside W. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ k D d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      let rich := linesWithPointsFor 4 (S : Set ℝ²)
      let a : ℝ := η ^ 2 / 8
      ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q,r,s} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ,q,r] ∧ p ∉ line[ℝ,r,s] ∧ p ∉ line[ℝ,s,q] ∧
        line[ℝ,q,p] ∈ rich ∧ line[ℝ,r,p] ∈ rich ∧ line[ℝ,s,p] ∈ rich) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
      let P := fun x : ℝ² => W.image (fun p => line[ℝ,x,p])
      Disjoint (P q) (P r) → Disjoint (P r) (P s) → Disjoint (P s) (P q) →
      η * S.card ≤ (P q).card → η * S.card ≤ (P r).card → η * S.card ≤ (P s).card →
      3 * (P q).card ≤ S.card - 1 → 3 * (P r).card ≤ S.card - 1 → 3 * (P s).card ≤ S.card - 1 →
      W.card ≤ (P q).card * (P r).card → W.card ≤ (P r).card * (P s).card →
      W.card ≤ (P s).card * (P q).card → 2 * (P q).card < W.card →
      (∃ L ∈ P q, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
      ∀ A₀ : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A₀, q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ L ∈ rich) →
      (η * (S.card : ℝ) - 3) * W.card ≤ 4 * (A₀.card : ℝ) →
      ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
      (∀ B : List ℝ² → MvPolynomial (Fin 2) ℝ, (∀ v, B v ≠ 0 ∧ (B v).totalDegree ≤ D) →
        ∃ l : List ℝ², l.length = k ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
          (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
          ∃ C ⊆ W, a ^ (k+1) * S.card ≤ C.card ∧
            ∀ b ∈ C, ∀ p ∈ l, p ≠ b ∧ line[ℝ,p,b] ∈ rich) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- The inverse problem with common rich centers outside W. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ k D d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      let rich := linesWithPointsFor 4 (S : Set ℝ²)
      let a : ℝ := η ^ 2 / 8
      ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q,r,s} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ,q,r] ∧ p ∉ line[ℝ,r,s] ∧ p ∉ line[ℝ,s,q] ∧
        line[ℝ,q,p] ∈ rich ∧ line[ℝ,r,p] ∈ rich ∧ line[ℝ,s,p] ∈ rich) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
      let P := fun x : ℝ² => W.image (fun p => line[ℝ,x,p])
      Disjoint (P q) (P r) → Disjoint (P r) (P s) → Disjoint (P s) (P q) →
      η * S.card ≤ (P q).card → η * S.card ≤ (P r).card → η * S.card ≤ (P s).card →
      3 * (P q).card ≤ S.card - 1 → 3 * (P r).card ≤ S.card - 1 → 3 * (P s).card ≤ S.card - 1 →
      W.card ≤ (P q).card * (P r).card → W.card ≤ (P r).card * (P s).card →
      W.card ≤ (P s).card * (P q).card → 2 * (P q).card < W.card →
      (∃ L ∈ P q, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
      ∀ A₀ : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A₀, q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ L ∈ rich) →
      (η * (S.card : ℝ) - 3) * W.card ≤ 4 * (A₀.card : ℝ) →
      ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
      (∀ B : List ℝ² → MvPolynomial (Fin 2) ℝ, (∀ v, B v ≠ 0 ∧ (B v).totalDegree ≤ D) →
        ∃ l : List ℝ², l.length = k ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
          (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
          ∃ C ⊆ (S \ W), a ^ (k+1) * S.card ≤ C.card ∧
            ∀ b ∈ C, ∀ p ∈ l, p ≠ b ∧ line[ℝ,p,b] ∈ rich) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2.H2 := by
  intro hin hout η hη he
  obtain ⟨ki, Di, di, ci, hci, Ni, hi⟩ := hin η hη he
  obtain ⟨ko, Do, do', co, hco, No, ho⟩ := hout η hη he
  let a := η ^ 2 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge ((max ki ko : ℕ) / a)
  let d := max (max Di Do) (max di do')
  let c := min a (min ci co)
  have hc : 0 < c := lt_min ha (lt_min hci hco)
  refine ⟨d,c,hc,max (M+1) (max Ni No), ?_⟩
  intro S W hN hWS hnc hW q r s hq hr hs htri hweb hstars P1 P2 P3
    hd1 hd2 hd3 hp1 hp2 hp3 hu1 hu2 hu3 he1 he2 he3 hheavy hray A0 hA hAc t ht
  classical
  let R := fun (p b : ℝ²) => p ≠ b ∧ line[ℝ,p,b] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let richDec (p b : ℝ²) : Decidable (R p b) := Classical.propDecidable _
  let G := S.filter (fun b => η ^ 2 / 2 * S.card ≤ (W.filter (fun p => R p b)).card)
  have hn : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hbudget : (max ki ko : ℕ) ≤ a * (S.card : ℝ) := by
    have hm : (M : ℝ) ≤ S.card := by exact_mod_cast (show M ≤ S.card by omega)
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hM.trans hm)
  have hw := card_le_card hWS
  have hpop : 4 * a * S.card ≤ G.card := by
    have hrow : ∀ p ∈ W, η * S.card ≤ (S.filter (R p)).card := by
      intro p hp
      obtain ⟨A,hA,hrich⟩ := hstars p hp
      refine hA.trans ?_
      exact_mod_cast rich_neighbors hrich
    have h := popular_centers R W S hη hn hW hw hrow
    change η ^ 2 / 2 * S.card ≤ (G.card : ℝ) at h
    dsimp only [a]; linarith
  have hdegree : ∀ b ∈ G, 4 * a * S.card ≤ (W.filter (fun p => R p b)).card := by
    intro b hb
    have := (mem_filter.mp hb).2
    dsimp only [a]; linarith
  by_contra! hnone
  have hmiss : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ((W.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < a * S.card := by
    intro F hF hD
    exact (hnone F hF hD).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
  have step (T U : Finset ℝ²) (k D : ℕ) (hTU : T ⊆ U) (hTG : T ⊆ G)
      (hT : a * S.card ≤ T.card) (hk : k ≤ max ki ko) (hD : D ≤ d)
      (B : List ℝ² → MvPolynomial (Fin 2) ℝ) (hB : ∀ v, B v ≠ 0 ∧ (B v).totalDegree ≤ D) :
      ∃ l : List ℝ², l.length = k ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
        (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
        ∃ C ⊆ U, a ^ (k+1) * S.card ≤ C.card ∧ ∀ b ∈ C, ∀ p ∈ l, R p b := by
    obtain ⟨l,hl,hnd,hlW,hlB,C,hCT,hC,hR⟩ :=
      avoid_curves R W T B k ha hn (le_trans (by exact_mod_cast hk) hbudget)
        (by exact_mod_cast hw) hT (fun b hb => hdegree b (hTG hb))
        (fun v => hmiss _ (hB v).1 ((hB v).2.trans hD))
    exact ⟨l,hl,hnd,hlW,hlB,C,hCT.trans hTU,hC,hR⟩
  by_cases inside : a * S.card ≤ (G ∩ W).card
  · obtain ⟨F,hF,hD,hcap⟩ := hi S W (by omega) hWS hnc hW q r s hq hr hs htri hweb hstars
      hd1 hd2 hd3 hp1 hp2 hp3 hu1 hu2 hu3 he1 he2 he3 hheavy hray A0 hA hAc t ht
      (step (G ∩ W) W ki Di inter_subset_right inter_subset_left inside (le_max_left ..)
        (by dsimp [d]; omega))
    have hci' : c ≤ ci := (min_le_right ..).trans (min_le_left ..)
    exact (hnone F hF (hD.trans (by dsimp [d]; omega))).not_ge
      ((mul_le_mul_of_nonneg_right hci' hn.le).trans hcap)
  · have hsizes := card_sdiff_add_card_inter G W
    have hsizes' : ((G \ W).card : ℝ) + (G ∩ W).card = G.card := by exact_mod_cast hsizes
    have outside : a * S.card ≤ (G \ W).card := by linarith [mul_pos ha hn]
    have hsub : G \ W ⊆ S \ W := sdiff_subset_sdiff_left W (filter_subset _ _)
    obtain ⟨F,hF,hD,hcap⟩ := ho S W (by omega) hWS hnc hW q r s hq hr hs htri hweb hstars
      hd1 hd2 hd3 hp1 hp2 hp3 hu1 hu2 hu3 he1 he2 he3 hheavy hray A0 hA hAc t ht
      (step (G \ W) (S \ W) ko Do hsub sdiff_subset outside (le_max_right ..)
        (by dsimp [d]; omega))
    have hco' : c ≤ co := (min_le_right ..).trans (min_le_right ..)
    exact (hnone F hF (hD.trans (by dsimp [d]; omega))).not_ge
      ((mul_le_mul_of_nonneg_right hco' hn.le).trans hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1
