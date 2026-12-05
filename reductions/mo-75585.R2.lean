import OMAStatements.S_mo_75585
import Mathlib

/-!
# Identifying ground points in the union-closed family problem

Let the generators be k-sets and let their number be the binomial coefficient
n choose k. A counterexample of minimum support must use between n+1 and nk
points. Every pair of those points either belongs to a generator or identifying
the two points merges two generators. H1 treats support n+1, H2 the larger
supports. The proof settles n=k+1 for every k, including uniqueness.

For the upper bound on support, a minimum subcover has a private point in each
member. Its subfamilies have distinct unions. For the identification argument,
the image of a union is the union of the images. If identifying two points gives
the complete family on n points, the split points yield two distinct unions
with the same image, so uniqueness survives the induction.

Credit: @Jianxiang21. The target is Peter Hegarty's MathOverflow question 75585.
-/

namespace OMA.R_mo_75585_R2

open Finset
open OMA.S_mo_75585 (gen)

private lemma mem_gen {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = A := by
  simp [gen, and_assoc]

private lemma image_support (f : ℕ → ℕ) (F : Finset (Finset ℕ)) :
    (F.image (Finset.image f)).sup id = (F.sup id).image f := by
  simp only [sup_eq_biUnion, image_biUnion, biUnion_image, id_eq]

private lemma projection_subset (f : ℕ → ℕ) (F : Finset (Finset ℕ)) :
    gen (F.image (Finset.image f)) ⊆ (gen F).image (Finset.image f) := by
  intro A hA
  obtain ⟨G,hG,hne,rfl⟩ := mem_gen.mp hA
  let L := F.filter (fun B => B.image f ∈ G)
  have him : L.image (Finset.image f) = G := by
    ext B
    constructor
    · rintro h
      obtain ⟨C,hC,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hC).2
    · intro hB
      obtain ⟨C,hC,rfl⟩ := mem_image.mp (hG hB)
      exact mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,hB⟩,rfl⟩
  have hL : L.Nonempty := by
    rw [← him] at hne
    exact image_nonempty.mp hne
  exact mem_image.mpr ⟨L.sup id, mem_gen.mpr ⟨L,filter_subset ..,hL,rfl⟩,
    (image_support f L).symm.trans (congrArg (fun s : Finset (Finset ℕ) => s.sup id) him)⟩

private lemma merged_support_card {U : Finset ℕ} {a b : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    (U.image (fun x => if x = b then a else x)).card = U.card - 1 := by
  have eq : U.image (fun x => if x = b then a else x) = U.erase b := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      by_cases h : y = b
      · simp [h, hab, ha]
      · simp [h, hy]
    · intro hx
      obtain ⟨hxb,hxU⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x,hxU,if_neg hxb⟩
  rw [eq, card_erase_of_mem hb]

private lemma no_pair_card {A : Finset ℕ} {a b : ℕ} (hab : ¬ (a ∈ A ∧ b ∈ A)) :
    (A.image (fun x => if x = b then a else x)).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  change x ∈ A at hx
  change y ∈ A at hy
  dsimp at h
  split_ifs at h <;> grind




private lemma independent_cover (F : Finset (Finset ℕ)) :
    ∃ G ⊆ F, G.sup id = F.sup id ∧
      Set.InjOn (fun T : Finset (Finset ℕ) => T.sup id) (G.powerset : Set (Finset (Finset ℕ))) := by
  let covers := F.powerset.filter (fun G => G.sup id = F.sup id)
  have hall : F ∈ covers := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), rfl⟩
  obtain ⟨G,hG,hmin⟩ := covers.exists_min_image Finset.card ⟨F,hall⟩
  obtain ⟨hGF,hs⟩ := mem_filter.mp hG
  have hsub := mem_powerset.mp hGF
  refine ⟨G,hsub,hs,?_⟩
  have private_point {A : Finset ℕ} (hA : A ∈ G) : ¬ A ⊆ (G.erase A).sup id := by
    intro hbad
    have he : (G.erase A).sup id = G.sup id := by
      apply le_antisymm (sup_mono (erase_subset ..))
      apply Finset.sup_le
      intro B hB
      by_cases hb : B = A
      · simpa [hb] using hbad
      · exact le_sup (f := id) (mem_erase.mpr ⟨hb,hB⟩)
    have herase : G.erase A ∈ covers :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hsub),he.trans hs⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hA)) (hmin _ herase)
  have recover {L Q : Finset (Finset ℕ)} (hL : L ⊆ G) (hQ : Q ⊆ G)
      (heq : L.sup id = Q.sup id) : L ⊆ Q := by
    intro A hA
    by_contra ha
    apply private_point (hL hA)
    have h1 : A ≤ L.sup id := le_sup (f := id) hA
    rw [heq] at h1
    exact h1.trans (sup_mono (fun B hB => mem_erase.mpr ⟨fun e => ha (e ▸ hB),hQ hB⟩))
  intro L hL Q hQ heq
  exact Subset.antisymm (recover (mem_powerset.mp hL) (mem_powerset.mp hQ) heq)
    (recover (mem_powerset.mp hQ) (mem_powerset.mp hL) heq.symm)

private lemma large_support {F : Finset (Finset ℕ)} {k n : ℕ}
    (hn : 0 < n) (uniform : ∀ A ∈ F, A.card = k) (large : n * k < (F.sup id).card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  obtain ⟨G,hG,hs,hinj⟩ := independent_cover F
  have bound : (F.sup id).card ≤ G.card * k := by
    rw [← hs, sup_eq_biUnion]
    exact card_biUnion_le.trans (sum_const_nat (fun A hA => uniform A (hG hA))).le
  have hsize : n < G.card := by
    by_contra! h
    exact (not_le_of_gt large) (bound.trans (Nat.mul_le_mul_right _ h))
  have maps : Set.MapsTo (fun T : Finset (Finset ℕ) => T.sup id)
      G.powerset (↑(insert ∅ (gen F)) : Set (Finset ℕ)) := by
    intro T hT
    by_cases he : T.Nonempty
    · exact mem_insert_of_mem (mem_gen.mpr ⟨T,(mem_powerset.mp hT).trans hG,he,rfl⟩)
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hcount := card_le_card_of_injOn _ maps hinj
  rw [card_powerset] at hcount
  have hins := card_insert_le ∅ (gen F)
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) hsize
  rw [pow_succ] at hg
  have htwo : 1 < 2 ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hsum : (∑ j ∈ Icc k n, n.choose j) ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    · intros; omega
  omega


private lemma codimension_one {F : Finset (Finset ℕ)} {k : ℕ}
    (hk : 0 < k) (hF : F.card = k + 1) (uniform : ∀ A ∈ F, A.card = k)
    (hU : k + 1 < (F.sup id).card) :
    k + 2 < (gen F).card := by
  let U := F.sup id
  have inside {A : Finset ℕ} (hA : A ∈ F) : A ⊆ U := le_sup (f := id) hA
  have pair : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∪ B ≠ U := by
    by_contra! hall
    have hd : (F : Set (Finset ℕ)).PairwiseDisjoint (fun A => U \ A) := by
      intro A hA B hB hab
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxU,hxa⟩ := mem_sdiff.mp hx
      rw [← hall A hA B hB hab] at hxU
      exact (mem_union.mp hxU).elim hxa (mem_sdiff.mp hy).2
    have hsub : F.biUnion (fun A => U \ A) ⊆ U := by
      intro x hx
      obtain ⟨A,_,ha⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp ha).1
    have count := card_le_card hsub
    rw [card_biUnion hd, sum_const_nat (m := U.card - k) (fun A ha => by
      rw [card_sdiff_of_subset (inside ha), uniform A ha]), hF] at count
    change k + 1 < U.card at hU
    have hdiff : U.card = k + (U.card - k) := by omega
    have hprod := Nat.mul_le_mul_left k (show 2 ≤ U.card - k by omega)
    nlinarith only [count, hdiff, hprod, hk]
  obtain ⟨A,hA,B,hB,hab,hpair⟩ := pair
  have big : k < (A ∪ B).card := by
    by_contra! h
    have ea := eq_of_subset_of_card_le (subset_union_left (s₂ := B)) (h.trans_eq (uniform A hA).symm)
    have eb := eq_of_subset_of_card_le (subset_union_right (s₁ := A)) (h.trans_eq (uniform B hB).symm)
    exact hab (ea.trans eb.symm)
  have hUF : U ∉ F := by
    intro h
    change k + 1 < U.card at hU
    have := uniform U h
    omega
  have hpairF : A ∪ B ∉ F := by
    intro h
    exact (uniform _ h).not_gt big
  have huGen : U ∈ gen F := mem_gen.mpr ⟨F,Subset.rfl,⟨A,hA⟩,rfl⟩
  have hpGen : A ∪ B ∈ gen F := by
    apply mem_gen.mpr
    refine ⟨{A,B},by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hA hB,by simp,?_⟩
    simp
  have hFG : F ⊆ gen F := by
    intro X hX
    exact mem_gen.mpr ⟨{X},by simpa,by simp,by simp⟩
  have hs : insert U (insert (A ∪ B) F) ⊆ gen F := by
    simpa only [insert_subset_iff] using And.intro huGen (And.intro hpGen hFG)
  have hc := card_le_card hs
  rw [card_insert_of_notMem (by simp [hpair.symm, hUF] : U ∉ insert (A ∪ B) F),
    card_insert_of_notMem hpairF, hF] at hc
  omega


private lemma clique_card {k : ℕ} (hk : 0 < k) (T : Finset ℕ) :
    (gen (T.powersetCard k)).card = ∑ j ∈ Icc k T.card, T.card.choose j := by
  let D := T.powerset.filter (fun U => k ≤ U.card)
  have eq : gen (T.powersetCard k) = D := by
    ext U
    constructor
    · intro h
      obtain ⟨G,hG,⟨A,hA⟩,rfl⟩ := mem_gen.mp h
      have hT : G.sup id ⊆ T :=
        Finset.sup_le fun B hB => (mem_powersetCard.mp (hG hB)).1
      exact mem_filter.mpr ⟨mem_powerset.mpr hT,
        (mem_powersetCard.mp (hG hA)).2 ▸ card_le_card (le_sup (f := id) hA)⟩
    · intro h
      obtain ⟨hUT,hkU⟩ := mem_filter.mp h
      have hsub := mem_powerset.mp hUT
      obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hkU
      apply mem_gen.mpr
      refine ⟨U.powersetCard k, fun B hb => mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hb).1.trans hsub,(mem_powersetCard.mp hb).2⟩,
        ⟨A, mem_powersetCard.mpr ⟨hA,ha⟩⟩,?_⟩
      apply Subset.antisymm (Finset.sup_le fun B hB => (mem_powersetCard.mp hB).1)
      intro x hx
      obtain ⟨B,hxB,hBU,hcard⟩ := exists_subsuperset_card_eq
        (singleton_subset_iff.mpr hx) (by simpa using (show 1 ≤ k by omega)) hkU
      exact Finset.mem_sup.mpr ⟨B,mem_powersetCard.mpr ⟨hBU,hcard⟩,singleton_subset_iff.mp hxB⟩
  rw [eq]
  have maps : Set.MapsTo Finset.card (D : Set (Finset ℕ)) (↑(Icc k T.card) : Set ℕ) := by
    intro A hA
    obtain ⟨ha,hkA⟩ := mem_filter.mp hA
    exact mem_Icc.mpr ⟨hkA,card_le_card (mem_powerset.mp ha)⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro j hj
  have fiber : D.filter (fun A => A.card = j) = T.powersetCard j := by
    ext A
    simp only [D, mem_filter, mem_powerset, mem_powersetCard]
    have := (mem_Icc.mp hj).1
    grind
  rw [fiber,card_powersetCard]

private lemma small_support {F : Finset (Finset ℕ)} {k n : ℕ} (hk : 0 < k)
    (hF : F.card = n.choose k) (uni : ∀ A ∈ F, A.card = k) (sz : (F.sup id).card ≤ n) :
    (gen F).card = ∑ j ∈ Icc k n, n.choose j ∧
      ∃ T : Finset ℕ, T.card = n ∧ F = T.powersetCard k := by
  obtain ⟨T,hT,ht⟩ := Infinite.exists_superset_card_eq (F.sup id) n sz
  have hsub : F ⊆ T.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(le_sup (f := id) ha).trans hT, uni A ha⟩
  have he := eq_of_subset_of_card_le hsub (by rw [card_powersetCard,ht,hF])
  exact ⟨by rw [he,clique_card hk,ht], T,ht,he⟩


/-- If identifying a and b produces every k-subset of an n-set, lifting both
    copies of the identified point produces two different unions with the same image. -/
private lemma split_clique {F : Finset (Finset ℕ)} {k n a b : ℕ}
    (hk : 0 < k) (hkn : k < n) (ha : a ∈ F.sup id) (hb : b ∈ F.sup id) (hab : a ≠ b)
    (separate : ∀ A ∈ F, ¬ (a ∈ A ∧ b ∈ A))
    (hF : F.card = n.choose k) (uni : ∀ A ∈ F, A.card = k)
    (hsz : (F.sup id).card = n + 1)
    (hcount : (F.image (Finset.image (fun x => if x = b then a else x))).card = F.card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  let f : ℕ → ℕ := fun x => if x = b then a else x
  let U := F.sup id
  let T := U.image f
  have hT : T.card = n := by
    change (U.image (fun x => if x = b then a else x)).card = n
    rw [merged_support_card ha hb hab]
    omega
  have sub : F.image (Finset.image f) ⊆ T.powersetCard k := by
    intro X hX
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨image_subset_image (le_sup (f := id) hA),
      (no_pair_card (separate A hA)).trans (uni A hA)⟩
  have full := eq_of_subset_of_card_le sub (by rw [card_powersetCard,hT,hcount,hF])
  have haT : a ∈ T := mem_image.mpr ⟨a,ha,if_neg hab⟩
  let D := F.filter (fun B => a ∉ B ∧ b ∉ B)
  have no_a {s : Finset ℕ} (hs : s ∈ D) : a ∉ s := (mem_filter.mp hs).2.1
  have cover : T.erase a ⊆ D.sup id := by
    intro x hx
    obtain ⟨Y,hxY,hYT,hY⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr hx) (by simpa using (show 1 ≤ k by omega))
      (show k ≤ (T.erase a).card by rw [card_erase_of_mem haT,hT]; omega)
    have hm : Y ∈ F.image (Finset.image f) := by
      rw [full]
      exact mem_powersetCard.mpr ⟨hYT.trans (erase_subset ..),hY⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hm
    have miss : a ∉ C.image f := fun h => (mem_erase.mp (hYT h)).1 rfl
    have ca : a ∉ C := fun h => miss (mem_image.mpr ⟨a,h,if_neg hab⟩)
    have cb : b ∉ C := fun h => miss (mem_image.mpr ⟨b,h,if_pos rfl⟩)
    have hcD : C ∈ D := mem_filter.mpr ⟨hC,ca,cb⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp (singleton_subset_iff.mp hxY)
    have hz' : z ≠ b := fun e => cb (e ▸ hz)
    have : z = x := by simpa [f,hz'] using he
    exact Finset.mem_sup.mpr ⟨C,hcD,this ▸ hz⟩
  obtain ⟨A,hA,haA⟩ := Finset.mem_sup.mp ha
  obtain ⟨B,hB,hbB⟩ := Finset.mem_sup.mp hb
  let left := (insert A D).sup id
  let right := (insert B D).sup id
  have in_gen {C : Finset ℕ} (hc : C ∈ F) : (insert C D).sup id ∈ gen F :=
    mem_gen.mpr ⟨insert C D,insert_subset hc (filter_subset ..),⟨C,mem_insert_self ..⟩,rfl⟩
  have neq : left ≠ right := by
    have hla : a ∈ left := Finset.mem_sup.mpr ⟨A,mem_insert_self ..,haA⟩
    intro he
    rw [he] at hla
    obtain ⟨C,hC,hx⟩ := Finset.mem_sup.mp hla
    rcases mem_insert.mp hC with rfl | hc
    · exact separate _ hB ⟨hx,hbB⟩
    · exact no_a hc hx
  have whole {C : Finset ℕ} (hc : C ∈ F) (hac : a ∈ C.image f) :
      ((insert C D).sup id).image f = T := by
    apply Subset.antisymm (image_subset_image (sup_mono (insert_subset hc (filter_subset ..))))
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact image_subset_image (le_sup (f := id) (mem_insert_self C D)) hac
    · have hxb : x ≠ b := by
        obtain ⟨z,_,hz⟩ := mem_image.mp hx
        by_cases e : z = b
        · simp [f,e] at hz; omega
        · simp [f,e] at hz; omega
      have memD := cover (mem_erase.mpr ⟨hxa,hx⟩)
      exact mem_image.mpr ⟨x,(sup_mono (Finset.subset_insert C D) : D.sup id ≤ _ ) memD,if_neg hxb⟩
  have hsame : left.image f = right.image f :=
    (whole hA (mem_image.mpr ⟨a,haA,if_neg hab⟩)).trans
      (whole hB (mem_image.mpr ⟨b,hbB,if_pos rfl⟩)).symm
  have hlt : ((gen F).image (Finset.image f)).card < (gen F).card := by
    apply lt_of_le_of_ne card_image_le
    intro he
    exact neq (card_image_iff.mp he (in_gen hA) (in_gen hB) hsame)
  have bound := (card_le_card (projection_subset f F)).trans_lt hlt
  rwa [full,clique_card hk,hT] at bound


/-- Families on exactly n+1 points for which every identification destroys uniformity or a generator. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) →
    (F.sup id).card = n + 1 → (F.sup id).card ≤ n * k →
    (∀ a ∈ F.sup id, ∀ b ∈ F.sup id, a ≠ b →
      (∃ A ∈ F, a ∈ A ∧ b ∈ A) ∨
      (F.image (Finset.image (fun x => if x = b then a else x))).card < F.card) →
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card

/-- The same obstruction on more than n+1 points, up to the irredundant-cover bound. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) →
    n + 1 < (F.sup id).card → (F.sup id).card ≤ n * k →
    (∀ a ∈ F.sup id, ∀ b ∈ F.sup id, a ≠ b →
      (∃ A ∈ F, a ∈ A ∧ b ∈ A) ∨
      (F.image (Finset.image (fun x => if x = b then a else x))).card < F.card) →
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_75585.main := by
  intro h1 h2 n k hk hkn F size uni
  have strict : ∀ d : ℕ, ∀ G : Finset (Finset ℕ), (G.sup id).card = d →
      G.card = n.choose k → (∀ A ∈ G, A.card = k) → n < d →
      (∑ j ∈ Icc k n, n.choose j) < (gen G).card := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro G hd hg hu hlarge
      by_cases wide : n * k < d
      · exact large_support (by omega) hu (hd ▸ wide)
      have hk2 : 2 ≤ k := by
        by_contra! h
        have : k = 1 := by omega
        subst k
        simp at wide
        omega
      have not_same : k ≠ n := by
        rintro rfl
        rw [Nat.choose_self] at hg
        obtain ⟨A,rfl⟩ := card_eq_one.mp hg
        have hA := hu A (mem_singleton_self A)
        simp [hA] at hd
        omega
      by_cases near : n = k + 1
      · subst n
        rw [Nat.choose_succ_self_right] at hg
        have e : Icc k (k + 1) = {k, k + 1} := by
          ext j
          simp only [mem_Icc, mem_insert, mem_singleton]
          omega
        have h := codimension_one hk hg hu (by omega)
        simpa [e, Nat.choose_succ_self_right, Nat.add_assoc] using h
      have gap : k + 2 ≤ n := by omega
      by_cases stuck : ∀ a ∈ G.sup id, ∀ b ∈ G.sup id, a ≠ b →
          (∃ A ∈ G, a ∈ A ∧ b ∈ A) ∨
          (G.image (Finset.image (fun x => if x = b then a else x))).card < G.card
      · by_cases boundary : d = n + 1
        · exact h1 n k hk2 gap G hg hu (hd.trans boundary) (by omega) stuck
        · exact h2 n k hk2 gap G hg hu (by omega) (by omega) stuck
      · push Not at stuck
        obtain ⟨a,ha,b,hb,hab,hsep,hcount⟩ := stuck
        let f : ℕ → ℕ := fun x => if x = b then a else x
        let J := G.image (Finset.image f)
        have count : J.card = G.card := le_antisymm card_image_le hcount
        have sep : ∀ A ∈ G, ¬ (a ∈ A ∧ b ∈ A) := by grind
        have smaller : (J.sup id).card = d - 1 := by
          rw [show J.sup id = (G.sup id).image f from image_support f G,
            merged_support_card ha hb hab, hd]
        by_cases boundary : d = n + 1
        · exact split_clique hk (by omega) ha hb hab sep hg hu (hd.trans boundary) count
        · have hJ : ∀ A ∈ J, A.card = k := by
            intro A hA
            obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
            exact (no_pair_card (sep B hB)).trans (hu B hB)
          exact (ih (d-1) (by omega) J smaller (count.trans hg) hJ (by omega)).trans_le
            ((card_le_card (projection_subset f G)).trans card_image_le)
  by_cases small : (F.sup id).card ≤ n
  · obtain ⟨he,hT⟩ := small_support hk size uni small
    exact ⟨he.ge,fun _ => hT,fun _ => he⟩
  · have h := strict _ F rfl size uni (by omega)
    refine ⟨h.le, fun he => (h.ne he.symm).elim, ?_⟩
    rintro ⟨T,hT,hF⟩
    have hc : F.sup id ⊆ T := by
      rw [hF]
      exact Finset.sup_le fun A hA => (mem_powersetCard.mp hA).1
    exact (small ((card_le_card hc).trans_eq hT)).elim

end OMA.R_mo_75585_R2
