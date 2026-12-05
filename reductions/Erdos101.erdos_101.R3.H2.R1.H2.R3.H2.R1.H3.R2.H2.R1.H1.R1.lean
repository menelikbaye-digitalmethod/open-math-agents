import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1

/-!
# A permutation of anchor secants

Represent every point by the intersection of a secant and its successor under
a single permutation. A Hall matching orients all witness pairs at once.
Starting secants are distinct, as are their successors. Their overlap has
size at least twice the number of points minus the number of anchor pairs.
Each secant in the overlap contains exactly two of the original points.

The secant set and its count by unordered anchor pairs follow the construction
of @GlobalARB in the merged Erdős 101 reduction R3.H2.R9. The matching proof
uses mathlib's finite Hall theorem and its extension of two injections to a permutation.
The tight anchor budget and rainbow-line hypotheses are from @scott-cmd11's parent reduction.
-/

-- Credit: @UlteriorAI

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1

open EuclideanGeometry Finset Function
open scoped Classical

/-- Two perfect matchings in a symmetric incidence table with two entries per row. -/
private theorem split_regular {γ : Type*} [Fintype γ] (N : γ → Finset γ)
    (two : ∀ x, (N x).card = 2) (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) :
    ∃ f g : γ → γ, Injective f ∧ Injective g ∧
      ∀ x, f x ∈ N x ∧ g x ∈ N x ∧ f x ≠ g x := by
  classical
  have hall (A : Finset γ) : A.card ≤ (A.biUnion N).card := by
    have hl (x) (hx : x ∈ A) :
        2 ≤ ((A.biUnion N).bipartiteAbove (fun a b => b ∈ N a) x).card := by
      have sub : N x ⊆ (A.biUnion N).bipartiteAbove (fun a b => b ∈ N a) x :=
        fun y hy => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, hy⟩
      exact (two x).ge.trans (card_le_card sub)
    have hr (y) (_ : y ∈ A.biUnion N) :
        (A.bipartiteBelow (fun a b => b ∈ N a) y).card ≤ 2 := by
      apply le_trans (card_le_card (t := N y) _) (two y).le
      exact fun x hx => (sym x y).mp (mem_filter.mp hx).2
    have h := card_mul_le_card_mul (fun a b => b ∈ N a) hl hr
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have other (x) : ∃ y, y ∈ N x ∧ y ≠ f x := by
    have h : 0 < ((N x).erase (f x)).card := by
      rw [card_erase_of_mem (hmem x), two]; decide
    obtain ⟨y, hy⟩ := card_pos.mp h
    exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
  choose g hg hgf using other
  refine ⟨f, g, hf, ?_, fun x => ⟨hmem x, hg x, (hgf x).symm⟩⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hf (g x)
  have hx : x ∈ N (g x) := (sym x _).mp (hg x)
  have hy : y ∈ N (g x) := hxy ▸ (sym y _).mp (hg y)
  have hz' : z ∈ N (g x) := hz ▸ (sym z _).mp (hmem z)
  obtain ⟨a, b, _, he⟩ := card_eq_two.mp (two (g x))
  rw [he] at hx hy hz'
  simp only [mem_insert, mem_singleton] at hx hy hz'
  have := hgf x
  have := hgf y
  grind

/-- Reflect the incidence table and fill each degree-one column with a diagonal entry. -/
private theorem split_used {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (E : α → Finset β)
    (two : ∀ p, (E p).card = 2)
    (used : ∀ b, 1 ≤ (univ.filter (fun p => b ∈ E p)).card)
    (cap : ∀ b, (univ.filter (fun p => b ∈ E p)).card ≤ 2) :
    ∃ f g : α → β, Injective f ∧ Injective g ∧
      ∀ p, f p ∈ E p ∧ g p ∈ E p ∧ f p ≠ g p := by
  classical
  let owners := fun b => univ.filter (fun p => b ∈ E p)
  let N : α ⊕ β → Finset (α ⊕ β) := Sum.elim
    (fun p => (∅ : Finset α).disjSum (E p))
    (fun b => (owners b).disjSum (if (owners b).card = 1 then {b} else ∅))
  have hN (x) : (N x).card = 2 := by
    cases x with
    | inl p => simp [N, two]
    | inr b =>
      have lo := used b
      have hi := cap b
      change 1 ≤ (owners b).card at lo
      change (owners b).card ≤ 2 at hi
      by_cases h : (owners b).card = 1
      · simp [N, h]
      · have h' : (owners b).card = 2 := by omega
        simp [N, h']
  have hs (x y) : y ∈ N x ↔ x ∈ N y := by
    cases x with
    | inl p => cases y <;> simp [N, owners]
    | inr b =>
      cases y with
      | inl p => simp [N, owners]
      | inr c =>
        by_cases h : b = c
        · subst c; rfl
        · by_cases hb : (owners b).card = 1 <;> by_cases hc : (owners c).card = 1 <;>
            simp [N, hb, hc, h, Ne.symm h]
  obtain ⟨F, G, hF, hG, h⟩ := split_regular N hN hs
  have readSecant (k : α ⊕ β → α ⊕ β) (hk : ∀ p : α, k (.inl p) ∈ N (.inl p))
      (p : α) : ∃ b ∈ E p, k (.inl p) = .inr b := by
    have hem := hk p
    cases eq : k (.inl p) with
    | inl a => simp [eq, N] at hem
    | inr b => exact ⟨b, by simpa [eq, N] using hem, rfl⟩
  choose f hf ef using readSecant F (fun p => (h (.inl p)).1)
  choose g hg eg using readSecant G (fun p => (h (.inl p)).2.1)
  refine ⟨f, g, ?_, ?_, fun p => ⟨hf p, hg p, ?_⟩⟩
  · intro p q hpq
    exact Sum.inl.inj (hF ((ef p).trans (hpq ▸ (ef q).symm)))
  · intro p q hpq
    exact Sum.inl.inj (hG ((eg p).trans (hpq ▸ (eg q).symm)))
  · intro he
    exact (h (.inl p)).2.2 ((ef p).trans (he ▸ (eg p).symm))

/-- A capacity-two family of pairs admits an injective choice of sources, whose
partners are given by one permutation of the entire label set. -/
theorem orient_pairs (α β : Type*) [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → Finset β) (two : ∀ p, (E p).card = 2)
    (cap : ∀ b, (univ.filter (fun p => b ∈ E p)).card ≤ 2) :
    ∃ (f : α ↪ β) (σ : Equiv.Perm β), ∀ p,
      f p ∈ E p ∧ σ (f p) ∈ E p ∧ f p ≠ σ (f p) := by
  classical
  let U := univ.biUnion E
  let W := fun p => (E p).subtype (· ∈ U)
  have sub (p) : E p ⊆ U := fun _ hb => mem_biUnion.mpr ⟨p, mem_univ _, hb⟩
  have hW (p) : (W p).card = 2 := by
    rw [show (W p).card = (E p).card from ?_, two]
    rw [← subtype_map_of_mem (sub p), card_map]
  obtain ⟨f, g, hf, hg, hw⟩ := split_used W hW
    (fun b => by
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp b.property
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, mem_subtype.mpr hp⟩⟩)
    (fun b => by
      apply le_trans (card_le_card ?_) (cap b.val)
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _, mem_subtype.mp (mem_filter.mp hp).2⟩)
  let F : α ↪ β := ⟨fun p => (f p).val, Subtype.val_injective.comp hf⟩
  let G : α ↪ β := ⟨fun p => (g p).val, Subtype.val_injective.comp hg⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair F G F.injective G.injective
  refine ⟨F, σ, fun p => ?_⟩
  rw [hσ]
  exact ⟨mem_subtype.mp (hw p).1, mem_subtype.mp (hw p).2.1,
    fun he => (hw p).2.2 (Subtype.ext he)⟩

/-- All points have distinct starting secants, and a single permutation supplies
their partners. Inclusion-exclusion forces many secants to occur in both roles. -/
def H1 : Prop :=
  ∀ V B : Finset ℝ²,
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    let S := (B.powersetCard 2).image (fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²))
    ∃ (f : ↥V ↪ ↥S) (σ : Equiv.Perm ↥S),
      (∀ p : V, f p ≠ σ (f p) ∧ p.val ∈ (f p).val ∧ p.val ∈ (σ (f p)).val) ∧
      let D := univ.map f
      let I := D ∩ D.map σ.toEmbedding
      4 * V.card + B.card ≤ B.card ^ 2 + 2 * I.card ∧
      ∀ L ∈ I, (V.filter (fun p => p ∈ L.val)).card = 2

theorem exists_secant_permutation : H1 := by
  classical
  intro V B hcap hgen
  let S := (B.powersetCard 2).image (fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²))
  have sec {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) : line[ℝ, a, b] ∈ S := by
    apply mem_image.mpr
    exact ⟨{a,b}, mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩,
      card_pair hne⟩, by rw [coe_insert, coe_singleton]⟩
  have capS (L : S) : (V.filter (fun p => p ∈ L.val)).card ≤ 2 := by
    obtain ⟨ab, hab, he⟩ := mem_image.mp L.property
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hab
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hc
    rw [← he, coe_insert, coe_singleton]
    exact hcap a (hs (by simp)) b (hs (by simp)) hne
  have witnesses (p : V) : ∃ E : Finset ↥S, E.card = 2 ∧ ∀ L ∈ E, p.val ∈ L.val := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hlines, hp, hq⟩ :=
      hgen p p.property
    let l : S := ⟨_, sec ha hb hab⟩
    let m : S := ⟨_, sec hc hd hcd⟩
    refine ⟨{l,m}, card_pair (fun he => hlines (congrArg Subtype.val he)), ?_⟩
    intro L hL
    rcases mem_insert.mp hL with rfl | hL
    · exact hp
    · obtain rfl := mem_singleton.mp hL
      exact hq
  choose E two inc using witnesses
  have count (L : S) : (univ.filter (fun p : V => L ∈ E p)).card ≤ 2 := by
    apply le_trans ?_ (capS L)
    apply card_le_card_of_injOn Subtype.val
    · intro p hp
      exact mem_filter.mpr ⟨p.property, inc p L (mem_filter.mp hp).2⟩
    · intro p _ q _ he
      exact Subtype.ext he
  obtain ⟨f, σ, hσ⟩ := orient_pairs (↥V) (↥S) E two count
  have meet (p : V) : f p ≠ σ (f p) ∧ p.val ∈ (f p).val ∧ p.val ∈ (σ (f p)).val :=
    ⟨(hσ p).2.2, inc p _ (hσ p).1, inc p _ (hσ p).2.1⟩
  let D := univ.map f
  let I := D ∩ D.map σ.toEmbedding
  have nr : D.card = V.card := by simp [D]
  have pairBound : S.card ≤ B.card.choose 2 := by
    simpa only [S, card_powersetCard] using
      (card_image_le (s := B.powersetCard 2) (f := fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²)))
  have overlap : 4 * V.card + B.card ≤ B.card ^ 2 + 2 * I.card := by
    have hu : (D ∪ D.map σ.toEmbedding).card ≤ S.card := by
      simpa only [Fintype.card_coe] using card_le_univ (D ∪ D.map σ.toEmbedding)
    have hi := card_union_add_card_inter D (D.map σ.toEmbedding)
    change (D ∪ D.map σ.toEmbedding).card + I.card = D.card + (D.map σ.toEmbedding).card at hi
    have hm : (D.map σ.toEmbedding).card = D.card := card_map _
    have choose_id (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        nlinarith
    have := choose_id B.card
    omega
  have full (L : S) (hL : L ∈ I) : (V.filter (fun p => p ∈ L.val)).card = 2 := by
    obtain ⟨hstart, hend⟩ := mem_inter.mp hL
    obtain ⟨p, _, hp⟩ := mem_map.mp hstart
    obtain ⟨M, hM, hm⟩ := mem_map.mp hend
    obtain ⟨q, _, hq⟩ := mem_map.mp hM
    have endq : σ (f q) = L := (congrArg σ hq).trans hm
    have diff : p.val ≠ q.val := by
      intro he
      have e : p = q := Subtype.ext he
      exact (meet p).1 (hp.trans (e ▸ endq.symm))
    have subset : {p.val, q.val} ⊆ V.filter (fun x => x ∈ L.val) := by
      apply insert_subset_iff.mpr
      exact ⟨mem_filter.mpr ⟨p.property, hp ▸ (meet p).2.1⟩, singleton_subset_iff.mpr
        (mem_filter.mpr ⟨q.property, endq ▸ (meet q).2.2⟩)⟩
    exact le_antisymm (capS L) ((card_pair diff).ge.trans (card_le_card subset))
  exact ⟨f, σ, meet, overlap, full⟩

/-- Bound rainbow lines when all generating incidences come from one permutation
of the anchor secants. The common secants are consecutive links in its cycles. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → 7 * η < 1 → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ 4 * V.card →
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
    let S := (B.powersetCard 2).image (fun ab : Finset ℝ² => affineSpan ℝ (ab : Set ℝ²))
    ∀ (f : ↥V ↪ ↥S) (σ : Equiv.Perm ↥S),
      (∀ p : V, f p ≠ σ (f p) ∧ p.val ∈ (f p).val ∧ p.val ∈ (σ (f p)).val) →
      let D := univ.map f
      let I := D ∩ D.map σ.toEmbedding
      4 * V.card + B.card ≤ B.card ^ 2 + 2 * I.card →
      (∀ L ∈ I, (V.filter (fun p => p ∈ L.val)).card = 2) →
      ∀ C : Fin 4 → Finset ℝ², (∀ i, C i ⊆ V ∧ η * (V.card : ℝ) ≤ (C i).card) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          ∀ i, ((C i).filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ C 0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (A.card : ℝ) < η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1.H1 := by
  classical
  intro orient sparse _ η _ hη hsmall
  obtain ⟨N, bound⟩ := sparse η hη hsmall
  refine ⟨N, ?_⟩
  intro V B hn hVB hnc hbudget _ hord hcap hgen
  obtain ⟨f, σ, meet, overlap, full⟩ := orient V B hcap (fun p hp => by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, _, _, _, _, hcd, hl, h₁, h₂⟩ := hgen p hp
    exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hl, h₁, h₂⟩)
  intro V0 V1 V2 V3 hsub hd h0 h1 h2 h3 A hA hfour hslope hdeg
  obtain ⟨s0, s1, s2, s3⟩ := hsub
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hd
  let C : Fin 4 → Finset ℝ² := ![V0, V1, V2, V3]
  have sizes (i : Fin 4) : C i ⊆ V ∧ η * (V.card : ℝ) ≤ (C i).card := by
    fin_cases i
    · exact ⟨s0,h0⟩
    · exact ⟨s1,h1⟩
    · exact ⟨s2,h2⟩
    · exact ⟨s3,h3⟩
  have separate (i j : Fin 4) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | assumption | apply Disjoint.symm; assumption
  have rainbow (L) (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      ∀ i, ((C i).filter (fun p => p ∈ L)).card = 1 := by
    obtain ⟨h, c0, c1, c2, c3⟩ := hfour L hL
    refine ⟨h, ?_⟩
    intro i
    fin_cases i <;> assumption
  exact (bound V B hn hVB hnc hbudget hord f σ meet overlap full C sizes separate A
    rainbow hslope hdeg).not_ge hA

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1
