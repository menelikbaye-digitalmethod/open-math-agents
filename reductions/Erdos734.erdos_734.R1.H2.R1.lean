import OMAReductions.R_Erdos734_erdos_734_R1
import Mathlib

/-!
A finite-sample reduction for Erdős 734. The square-window formulation and the
probabilistic restriction method are due to Cinna Davis. We give the exact trace,
pair-budget and factorial-moment arguments in Lean. The construction and the
quantitative joint-intersection bound are hypotheses.
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/restriction/
-/

open Finset
namespace DesignRestriction
variable {v n : ℕ}

/-- Two points in common determine an original block uniquely. -/
theorem eq_of_pair {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    {A B Q : Finset (Fin v)} (ha : A ∈ H) (hb : B ∈ H)
    (hq : Q.card = 2) (hA : Q ⊆ A) (hB : Q ⊆ B) : A = B :=
  (hd.2 Q hq).unique ⟨ha,hA⟩ ⟨hb,hB⟩

theorem inter_card_le_one {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    {A B : Finset (Fin v)} (ha : A ∈ H) (hb : B ∈ H) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  by_contra! h
  obtain ⟨Q, hQ, hq⟩ := exists_subset_card_eq (show 2 ≤ (A∩B).card by omega)
  exact hne (eq_of_pair hd ha hb hq (hQ.trans inter_subset_left) (hQ.trans inter_subset_right))

/-- Choose three retained points witnessing that no block is the entire ground set. -/
theorem triple {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    (hv : 2 ≤ v) (proper : ∀ B ∈ H, B.card < v) :
    ∃ W : Finset (Fin v), W.card = 3 ∧ ∀ B ∈ H, ¬W ⊆ B := by
  obtain ⟨Q, -, hq⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n:=2) (by simpa using hv)
  obtain ⟨A, ⟨ha,hA⟩, _⟩ := hd.2 Q hq
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card (s:=A) (t:=univ) (by simpa using proper A ha)
  refine ⟨insert x Q, by rw [card_insert_of_notMem (fun h => hx (hA h)),hq], ?_⟩
  intro B hb hs
  have eq := eq_of_pair hd ha hb hq hA ((subset_insert ..).trans hs)
  exact hx (eq ▸ hs (mem_insert_self x Q))

/-- Relabel an induced design, preserving every nondegenerate block with its exact multiplicity. -/
theorem restrict_exact {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    (S : Finset (Fin v)) (hc : S.card = n) :
    ∃ D : Finset (Finset (Fin n)), D.IsPairwiseBalancedDesign ∧
      (∀ t : ℕ, 2 ≤ t → (D.filter (fun B => B.card = t)).card =
          (H.filter (fun B => (B ∩ S).card = t)).card) ∧
      ((∃ W ⊆ S, ∀ B ∈ H, ¬ W ⊆ B) → ∀ B ∈ D, B.card < n) := by
  classical
  let f := (S.orderEmbOfFin hc).toEmbedding
  have fu : univ.map f = S := map_orderEmbOfFin_univ S hc
  let pull := fun B : Finset (Fin v) => univ.filter (fun i : Fin n => f i ∈ B)
  have pullmem (B : Finset (Fin v)) (i : Fin n) : i ∈ pull B ↔ f i ∈ B := by simp [pull]
  have maps (B : Finset (Fin v)) : (pull B).map f = B ∩ S := by
    rw [←fu]; ext x
    simp only [mem_map, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨(pullmem B i).mp hi, i, rfl⟩
    · rintro ⟨hx,i,rfl⟩; exact ⟨i,(pullmem B i).mpr hx,rfl⟩
  have cards (B : Finset (Fin v)) : (pull B).card = (B∩S).card := by rw [←maps,card_map]
  have adj (Q : Finset (Fin n)) (B : Finset (Fin v)) : Q ⊆ pull B ↔ Q.map f ⊆ B := by
    constructor
    · intro h i hi; obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (pullmem B j).mp (h hj)
    · intro h i hi; exact (pullmem B i).mpr (h (mem_map_of_mem f hi))
  let L := H.filter fun B => 2 ≤ (pull B).card
  let D := L.image pull
  have orig {b : Finset (Fin n)} (hb : b ∈ D) : ∃ B ∈ H, 2 ≤ (pull B).card ∧ pull B = b := by
    obtain ⟨B,hB,eq⟩ := mem_image.mp hb
    exact ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2,eq⟩
  have inD {B : Finset (Fin v)} (hb : B ∈ H) (h : 2 ≤ (pull B).card) : pull B ∈ D :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hb,h⟩)
  refine ⟨D,⟨?_,?_⟩,?_,?_⟩
  · intro b hb; obtain ⟨B,_,h,rfl⟩ := orig hb; exact h
  · intro Q hq
    have hp : (Q.map f).card = 2 := by rwa [card_map]
    obtain ⟨B,⟨hb,hQB⟩,hu⟩ := hd.2 _ hp
    have sub := (adj Q B).mpr hQB
    refine ⟨pull B,⟨inD hb (hq ▸ card_le_card sub),sub⟩,?_⟩
    rintro b ⟨h,hs⟩
    obtain ⟨C,hC,_,rfl⟩ := orig h
    exact congrArg pull (hu C ⟨hC,(adj Q C).mp hs⟩)
  · intro t ht
    let T := H.filter fun B => (B∩S).card=t
    have same : D.filter (fun b => b.card=t) = T.image pull := by
      ext b
      constructor
      · intro h
        obtain ⟨B,hB,_,rfl⟩ := orig (mem_filter.mp h).1
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hB,(cards B).symm.trans (mem_filter.mp h).2⟩)
      · intro h
        obtain ⟨B,hB,rfl⟩ := mem_image.mp h
        have h := (cards B).trans (mem_filter.mp hB).2
        exact mem_filter.mpr ⟨inD (mem_filter.mp hB).1 (h ▸ ht),h⟩
    rw [same]
    apply card_image_of_injOn
    intro B hb C hC eq
    have hsz : 2 ≤ (pull B).card := by rw [cards,(mem_filter.mp hb).2]; exact ht
    obtain ⟨Q,hs,hq⟩ := exists_subset_card_eq hsz
    exact eq_of_pair hd (mem_filter.mp hb).1 (mem_filter.mp hC).1
      (by simpa only [card_map] using hq : (Q.map f).card = 2)
      ((adj Q B).mp hs) ((adj Q C).mp (eq ▸ hs))
  · rintro ⟨W,hw,avoid⟩ b hb
    obtain ⟨B,hB,_,rfl⟩ := orig hb
    by_contra! h
    have full : pull B = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
    have covered : S ⊆ B := by
      have eq := maps B; rw [full,fu] at eq
      exact fun x hx => (mem_inter.mp (eq ▸ hx : x ∈ B∩S)).1
    exact avoid B hB (hw.trans covered)

end DesignRestriction

open Finset
namespace DesignRestriction

/-- The unnormalized binomial moment counts pairs of a sample and a set of successful blocks. -/
theorem moment_sum {α β : Type*} [DecidableEq β] (P : Finset α) (H : Finset β)
    (hit : α → β → Prop) [DecidableRel hit] (k : ℕ) :
    ∑ S ∈ P, ((H.filter (hit S)).card.choose k) =
      ∑ T ∈ H.powersetCard k, (P.filter (fun S => ∀ B ∈ T, hit S B)).card := by
  classical
  have es (S : α) : (H.filter (hit S)).powersetCard k =
      (H.powersetCard k).filter (fun T => ∀ B ∈ T, hit S B) := by
    ext T
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨sub,hc⟩
      exact ⟨⟨fun B hb => (mem_filter.mp (sub hb)).1,hc⟩,fun B hb => (mem_filter.mp (sub hb)).2⟩
    · rintro ⟨⟨sub,hc⟩,all⟩
      exact ⟨fun B hb => mem_filter.mpr ⟨sub hb,all B hb⟩,hc⟩
  simp_rw [← card_powersetCard, es, card_filter]
  exact sum_comm

theorem tail_count {α β : Type*} [DecidableEq β] (P : Finset α) (H : Finset β)
    (hit : α → β → Prop) [DecidableRel hit] {k m : ℕ} (hm : k ≤ m) :
    (P.filter (fun S => m ≤ (H.filter (hit S)).card)).card ≤
      (∑ T ∈ H.powersetCard k, (P.filter (fun S => ∀ B ∈ T, hit S B)).card) / (m.choose k) := by
  classical
  rw [← moment_sum, Nat.le_div_iff_mul_le (Nat.choose_pos hm)]
  let R := P.filter (fun S => m ≤ (H.filter (hit S)).card)
  calc
    _ = ∑ _S ∈ R, m.choose k := by simp [R]
    _ ≤ ∑ S ∈ R, (H.filter (hit S)).card.choose k :=
      sum_le_sum fun S hS => Nat.choose_le_choose k (mem_filter.mp hS).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

/-- When the sum of the tail bounds is below the number of allowed samples, one of those
samples avoids every large size class. The moment order may vary with the output size. -/
theorem select_sample {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P A : Finset α) (hA : A ⊆ P) (H : Finset β) (J : Finset ℕ)
    (hit : ℕ → α → β → Prop) [∀ t, DecidableRel (hit t)] (m : ℕ) (k : ℕ → ℕ)
    (hk : ∀ t ∈ J, k t ≤ m)
    (budget : (∑ t ∈ J,
      (∑ T ∈ H.powersetCard (k t), (P.filter (fun S => ∀ B ∈ T, hit t S B)).card) /
        (m.choose (k t))) < A.card) :
    ∃ S ∈ A, ∀ t ∈ J, (H.filter (hit t S)).card < m := by
  classical
  let bad := fun t => P.filter (fun S => m ≤ (H.filter (hit t S)).card)
  have small : (J.biUnion bad).card < A.card :=
    (card_biUnion_le.trans (sum_le_sum (fun t ht => tail_count P H (hit t) (hk t ht)))).trans_lt budget
  obtain ⟨S,hs,hgood⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨S,hs,fun t ht => lt_of_not_ge ?_⟩
  exact fun h => hgood (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hA hs,h⟩⟩)

end DesignRestriction

open Finset
namespace DesignRestriction
variable {v : ℕ}

/-- No point-pair is used twice, even if we retain only some of the blocks. -/
theorem pair_budget {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    (E : Finset (Finset (Fin v))) (sub : E ⊆ H) :
    ∑ B ∈ E, B.card.choose 2 ≤ v.choose 2 := by
  classical
  have sep : (E : Set (Finset (Fin v))).PairwiseDisjoint (fun B => B.powersetCard 2) := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro Q hA hB
    exact ne (eq_of_pair hd (sub ha) (sub hb) (mem_powersetCard.mp hA).2
      (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1)
  have incl : E.biUnion (fun B => B.powersetCard 2) ⊆ (univ : Finset (Fin v)).powersetCard 2 := by
    intro Q h
    obtain ⟨B,_,hh⟩ := mem_biUnion.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hh).2⟩
  have hh := card_le_card incl
  simpa only [card_biUnion sep, card_powersetCard, card_univ,Fintype.card_fin] using hh

theorem large_count {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign) :
    (H.filter (fun B => v^3 < B.card^4)).card^2 ≤ 4*v := by
  classical
  let E := H.filter fun B => v^3 < B.card^4
  change E.card^2 ≤ 4*v
  rcases E.eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨B,hB,hmin⟩ := E.exists_min_image Finset.card he
  have hb2 := hd.1 B (mem_filter.mp hB).1
  have thresh := (mem_filter.mp hB).2
  have hh : E.card * B.card.choose 2 ≤ v.choose 2 := calc
    _ = ∑ _C ∈ E, B.card.choose 2 := by simp
    _ ≤ ∑ C ∈ E, C.card.choose 2 := sum_le_sum (fun C hc => Nat.choose_le_choose 2 (hmin C hc))
    _ ≤ _ := pair_budget hd E (filter_subset ..)
  have hr : (E.card:ℝ) * (B.card.choose 2:ℝ) ≤ (v.choose 2:ℝ) := by exact_mod_cast hh
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hr
  have br : 2 ≤ (B.card:ℝ) := by exact_mod_cast hb2
  have vr : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have cr : 0 ≤ (E.card:ℝ) := Nat.cast_nonneg _
  have h1 : (E.card:ℝ)*B.card^2 ≤ 2*(v:ℝ)^2 := by
    nlinarith only [hr,vr,mul_nonneg cr (show 0 ≤ (B.card:ℝ)*((B.card:ℝ)-2) by positivity)]
  have h2 := pow_le_pow_left₀ (mul_nonneg cr (sq_nonneg _)) h1 2
  have h3 : (v:ℝ)^3 ≤ (B.card:ℝ)^4 := by exact_mod_cast thresh.le
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (E.card:ℝ))
  have vpos : (0:ℝ) < v := by
    have := card_le_univ B
    simp only [Fintype.card_fin] at this
    exact_mod_cast (show 0 < v by omega)
  have final : (E.card:ℝ)^2 ≤ 4*(v:ℝ) := by
    apply le_of_mul_le_mul_right (a := (v:ℝ)^3) _ (by positivity)
    nlinarith only [h2,h4]
  exact_mod_cast final

end DesignRestriction

open Finset
namespace DesignRestriction
variable {v : ℕ}

/-- If the removed points are covered by r original blocks, a restricted size class
has at most (r+1)c+r blocks, where c bounds the original size multiplicities. -/
theorem deletion_cover {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    (S : Finset (Fin v)) (A : Finset (Finset (Fin v))) (hA : A ⊆ H)
    (cover : ∀ x : Fin v, x ∉ S → ∃ C ∈ A, x ∈ C)
    (c : ℕ) (hc : ∀ j, (H.filter (fun B => B.card = j)).card ≤ c) (t : ℕ) :
    (H.filter (fun B => (B ∩ S).card = t)).card ≤ (A.card + 1) * c + A.card := by
  classical
  let J := Icc t (t + A.card)
  let bin := fun j => H.filter (fun B => B.card = j)
  have incl : H.filter (fun B => (B ∩ S).card = t) ⊆ A ∪ J.biUnion bin := by
    intro B hB
    obtain ⟨hb, et⟩ := mem_filter.mp hB
    by_cases ha : B ∈ A
    · exact mem_union_left _ ha
    have sub : B \ S ⊆ A.biUnion (fun C => B ∩ C) := by
      intro x hx
      obtain ⟨b,s⟩ := mem_sdiff.mp hx
      obtain ⟨C,hm,hxC⟩ := cover x s
      exact mem_biUnion.mpr ⟨C,hm,mem_inter.mpr ⟨b,hxC⟩⟩
    have loss : (B \ S).card ≤ A.card := calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _C ∈ A, 1 := sum_le_sum fun C hm =>
        inter_card_le_one hd hb (hA hm) (fun he => ha (he ▸ hm))
      _ = A.card := by simp
    have tot := card_sdiff_add_card_inter B S
    exact mem_union_right _ (mem_biUnion.mpr ⟨B.card, mem_Icc.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨hb,rfl⟩⟩)
  have hj : J.card = A.card+1 := by simp [J, Nat.card_Icc]; omega
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ _ := card_union_le ..
    _ ≤ A.card + ∑ j ∈ J, (bin j).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ A.card + ∑ _j ∈ J, c := Nat.add_le_add_left (sum_le_sum (fun j _ => hc j)) _
    _ = _ := by simp [hj, Nat.add_comm]

end DesignRestriction

open Finset
namespace DesignRestriction
variable {v : ℕ}

/-- Expose exactly min(h, |B|) points of every block in a tuple of h blocks.
The unexposed parts are disjoint, so after the exposed choices are fixed the
remaining point choices belong to separate blocks. -/
theorem expose_tuple {H : Finset (Finset (Fin v))} (hd : H.IsPairwiseBalancedDesign)
    (T : Finset (Finset (Fin v))) (ht : T ⊆ H) :
    ∃ E : Finset (Fin v), E ⊆ T.biUnion id ∧
      (∀ B ∈ T, (B ∩ E).card = min T.card B.card) ∧
      (T : Set (Finset (Fin v))).PairwiseDisjoint (fun B => B \ E) := by
  classical
  let shared := fun (B : Finset (Fin v)) => (T.erase B).biUnion (fun C => B ∩ C)
  have within (B) : shared B ⊆ B := by
    intro x hx
    obtain ⟨C,_,hh⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hh).1
  have count (B) (hb : B ∈ T) : (shared B).card ≤ T.card := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _C ∈ T.erase B, 1 := sum_le_sum (fun C hc =>
      inter_card_le_one hd (ht hb) (ht (mem_erase.mp hc).2) (mem_erase.mp hc).1.symm)
    _ ≤ _ := by simpa using card_le_card (erase_subset B T)
  have pick (B) (hb : B ∈ T) : ∃ U, shared B ⊆ U ∧ U ⊆ B ∧ U.card = min T.card B.card :=
    exists_subsuperset_card_eq (within B) (le_min (count B hb) (card_le_card (within B))) (min_le_right ..)
  choose mark hm using pick
  let E := T.attach.biUnion (fun B => mark B.val B.property)
  have all_in {B} (hB : B ∈ T) : mark B hB ⊆ E := by
    intro x hx
    exact mem_biUnion.mpr ⟨⟨B,hB⟩,mem_attach ..,hx⟩
  have cross {B C} (hC : C ∈ T) (ne : C ≠ B) : B ∩ C ⊆ shared B := by
    intro x hx
    exact mem_biUnion.mpr ⟨C,mem_erase.mpr ⟨ne,hC⟩,hx⟩
  refine ⟨E,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨B,hB⟩,_,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨B,hB,(hm B hB).2.1 hx⟩
  · intro B hB
    have eq : B ∩ E = mark B hB := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨hxB,hxE⟩ := mem_inter.mp hx
        obtain ⟨⟨C,hC⟩,_,hxC⟩ := mem_biUnion.mp hxE
        by_cases same : C = B
        · subst C
          exact hxC
        · exact (hm B hB).1 (cross hC same (mem_inter.mpr ⟨hxB,(hm C hC).2.1 hxC⟩))
      · exact subset_inter (hm B hB).2.1 (all_in hB)
    rw [eq,(hm B hB).2.2]
  · intro B hb C hc ne
    apply disjoint_left.mpr
    intro x hxB hxC
    exact (mem_sdiff.mp hxB).2 (all_in hb ((hm B hb).1 (cross hc ne.symm
      (mem_inter.mpr ⟨(mem_sdiff.mp hxB).1,(mem_sdiff.mp hxC).1⟩))))

end DesignRestriction

namespace OMA.R_Erdos734_erdos_734_R1_H2_R1
open Finset DesignRestriction

/-- Construct designs at multiplicatively spaced orders. Only the aggregate histogram on
each square window is bounded. Individual sizes within the window may be much more common. -/
def H1 : Prop :=
  ∃ A L V : ℕ, ∀ u : ℕ, V ≤ u → ∃ v : ℕ, u ≤ v ∧ v ≤ L*u ∧
    ∃ H : Finset (Finset (Fin v)), H.IsPairwiseBalancedDesign ∧ (∀ B ∈ H, B.card < v) ∧
      ∀ j : ℕ, (H.filter (fun B => j^2 ≤ B.card ∧ B.card < (j+1)^2)).card^2 ≤
        A*v*(2*j+1)^2

/-- A finite joint-intersection estimate for exact-size samples. The inner sum runs over
sets of selected original blocks. Blocks above the fourth-power cutoff are handled by the
pair budget. The three marked points reserve a positive fraction of all samples. -/
def H2 : Prop :=
  ∀ A R : ℕ, ∃ G V : ℕ, ∀ v n : ℕ, V ≤ v → 2*n ≤ v → v ≤ R*n →
    ∀ H : Finset (Finset (Fin v)), H.IsPairwiseBalancedDesign →
    (∀ j : ℕ, (H.filter (fun B => j^2 ≤ B.card ∧ B.card < (j+1)^2)).card^2 ≤ A*v*(2*j+1)^2) →
    ∀ W : Finset (Fin v), W.card = 3 →
    let P := (univ : Finset (Fin v)).powersetCard n
    let small := H.filter (fun B => B.card^4 ≤ v^3)
    ∃ m : ℕ, m^2 ≤ G*v ∧ ∃ k : ℕ → ℕ, (∀ t ∈ Icc 2 n, k t ≤ m) ∧
      (∑ t ∈ Icc 2 n,
        (∑ T ∈ small.powersetCard (k t), (P.filter (fun S => ∀ B ∈ T, (B ∩ S).card = t)).card)
          / (m.choose (k t))) < (P.filter (fun S => W ⊆ S)).card

theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R1.H2 := by
  classical
  intro make moments
  obtain ⟨A,L,U,make⟩ := make
  obtain ⟨G,V,moments⟩ := moments A (2*L)
  refine ⟨(2*G+8)*(2*L), max 3 (max U V), ?_⟩
  intro n hn
  obtain ⟨v,lo,hi,H,design,proper,windows⟩ := make (2*n) (by omega)
  have upper : v ≤ (2*L)*n := by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
  obtain ⟨W,hW,noncol⟩ := triple design (by omega) proper
  let P := (univ : Finset (Fin v)).powersetCard n
  let O := H.filter (fun B => v^3 < B.card^4)
  let F := H.filter (fun B => B.card^4 ≤ v^3)
  let hit := fun (t : ℕ) (S B : Finset (Fin v)) => (B∩S).card=t
  let safe := P.filter (fun S => W ⊆ S)
  obtain ⟨m,hm,k,hk,hr⟩ := moments v n (by omega) lo upper H design windows W hW
  have hs : safe ⊆ P := filter_subset (fun S => W ⊆ S) P
  have selected : ∃ S ∈ safe, ∀ t ∈ Icc 2 n, (F.filter (hit t S)).card < m := by
    apply select_sample (α := Finset (Fin v)) (β := Finset (Fin v)) P safe hs F (Icc 2 n)
      (fun (t : ℕ) (S B : Finset (Fin v)) => (B ∩ S).card = t) m k hk
    refine Nat.lt_of_le_of_lt ?_ hr
    apply sum_le_sum
    intro t ht
    apply Nat.div_le_div_right
    apply sum_le_sum
    intro T hT
    apply card_le_card
    intro S hS
    simpa only [mem_filter] using hS
  obtain ⟨S,hS,light⟩ := selected
  have hcard : S.card = n := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  obtain ⟨D,hd,count,pd⟩ := restrict_exact design S hcard
  refine ⟨D,hd,pd ⟨W,(mem_filter.mp hS).2,noncol⟩,?_⟩
  intro t ht
  by_cases ht2 : 2 ≤ t
  · have hlight := light t (mem_Icc.mpr ⟨ht2,ht.le⟩)
    have incl : H.filter (fun B => (B∩S).card=t) ⊆ F.filter (hit t S) ∪ O := by
      intro B hB
      obtain ⟨hb,eq⟩ := mem_filter.mp hB
      rcases le_or_gt (B.card^4) (v^3) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,h⟩,eq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
    have hbound := (card_le_card incl).trans (card_union_le ..)
    have ho : O.card^2 ≤ 4*v := large_count design
    rw [count t ht2]
    calc
      _ ≤ (m+O.card)^2 := Nat.pow_le_pow_left (hbound.trans (Nat.add_le_add_right hlight.le _)) _
      _ ≤ 2*m^2+2*O.card^2 := by
        have h : (0:ℤ) ≤ ((m:ℤ)-O.card)^2 := sq_nonneg _
        zify
        nlinarith only [h]
      _ ≤ (2*G+8)*v := by nlinarith only [hm,ho]
      _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*G+8) upper
  · have empty : D.filter (fun B => B.card=t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hB,eq⟩ := mem_filter.mp hb
      exact ht2 (eq ▸ hd.1 B hB)
    simp [empty]

end OMA.R_Erdos734_erdos_734_R1_H2_R1
