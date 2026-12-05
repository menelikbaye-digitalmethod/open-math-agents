import OMAStatements.S_mo_514705

/-!
# Five generators in the weighted Frankl problem

The following reduction proves the weighted five-generator theorem
directly, including degree zero. Both remaining hypotheses concern families
requiring at least six generators. They ask for ordinary Frankl abundance in
degree zero and the weighted inequality in positive degree.

Choose a point of maximum generator incidence. If at most two of the generators
omit it, each nonempty layer set has at most three extensions omitting the point.
A smaller family of positive extensions is a chain; its least extensions recover
the negative rows. This high-incidence observation is from chillout222's parent
desk note 803973, which used it to settle four generators.

In the remaining five-generator case, each coordinate occurs in one or two
generators. Collapse coordinates with the same incidence pattern. A generator
with at most two remaining coordinate types is covered by the weighted pair
lemma of mo-514705.R1.H2.R1. Otherwise the incidence graph has a vertex adjacent
to every active vertex without a singleton marker. Its markers distinguish the
rows of a join injection. Duplicate coordinates are restored by monotonicity.
-/

/- The paired-face and extension-count proofs below come from the merged
reduction mo-514705.R1.H2.R1 (upstream PR 31552). They are included here so
the root submission depends only on its official statement. -/
namespace PhanLayer

/-- The signed contributions on one face of the Boolean cube. Closing the face under
adjoining both distinguished elements forces its upper corner whenever the face is occupied. -/
private lemma face_nonneg (e p q t : Prop) [Decidable e] [Decidable p] [Decidable q]
    [Decidable t] (he : e → t) (hp : p → t) (hq : q → t)
    (u v z : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hz : u ≤ z) :
    0 ≤ (if e then -u - u else 0) + (if q then u - z else 0) +
        ((if p then u - v else 0) + (if t then z + v else 0)) := by
  by_cases ht : t
  · by_cases h₀ : e <;> by_cases h₁ : p <;> by_cases h₂ : q <;>
      simp only [ht, h₀, h₁, h₂, if_true, if_false] <;> linarith
  · simp [ht, mt he ht, mt hp ht, mt hq ht]

/-- If adjoining a fixed pair preserves a finite family, the two weighted excesses
sum to a nonnegative number, for every nonnegative inclusion-monotone weight. -/
theorem pair_excess_nonneg {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) {a b : α} (hab : a ≠ b)
    (hc : ∀ A ∈ F, insert a (insert b A) ∈ F)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (hm : Monotone w) :
    0 ≤ ((∑ A ∈ F.filter (a ∈ ·), w (A.erase a)) - ∑ A ∈ F.filter (a ∉ ·), w A) +
        ((∑ A ∈ F.filter (b ∈ ·), w (A.erase b)) - ∑ A ∈ F.filter (b ∉ ·), w A) := by
  classical
  let score (k : α) (A : Finset α) := if k ∈ A then w (A.erase k) else -w A
  have excess (k : α) :
      (∑ A ∈ F.filter (k ∈ ·), w (A.erase k)) - (∑ A ∈ F.filter (k ∉ ·), w A) =
        ∑ A ∈ F, score k A := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : k ∈ A <;> simp [score, h]
  rw [excess, excess, ← Finset.sum_add_distrib]
  let f (A : Finset α) := if A ∈ F then score a A + score b A else 0
  let s := ((F.biUnion id).erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := by simp [s]
  have covers : F ⊆ (insert a (insert b s)).powerset := by
    intro A hA
    apply Finset.mem_powerset.mpr
    intro i hi
    have hiU : i ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hi⟩
    by_cases hia : i = a <;> by_cases hib : i = b <;> simp [s, *]
  have extend : (∑ A ∈ (insert a (insert b s)).powerset, f A) =
      ∑ A ∈ F, (score a A + score b A) := by
    simp only [f, Finset.sum_ite_mem, Finset.inter_eq_right.mpr covers]
  rw [← extend, Finset.sum_powerset_insert (by simp [hab, ha]), Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro A hA
  have hsub := Finset.mem_powerset.mp hA
  have haA : a ∉ A := fun h => ha (hsub h)
  have hbA : b ∉ A := fun h => hb (hsub h)
  have hp (h : insert a A ∈ F) : insert a (insert b A) ∈ F := by
    simpa only [Finset.insert_comm b a, Finset.insert_idem] using hc _ h
  have hq (h : insert b A ∈ F) : insert a (insert b A) ∈ F := by
    simpa using hc _ h
  have face := face_nonneg (A ∈ F) (insert a A ∈ F) (insert b A ∈ F)
    (insert a (insert b A) ∈ F) (hc A) hp hq (w A) (w (insert a A)) (w (insert b A))
    (hw A) (hm (Finset.subset_insert _ _)) (hm (Finset.subset_insert _ _))
  simpa [f, score, haA, hbA, hab, Ne.symm hab, Finset.erase_insert_of_ne, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using face

/-- Compare the numbers of extensions of each rank-`m` subset separately.
A uniform coordinate comparison then holds for all nonnegative layer coefficients. -/
theorem coordinate_of_extension_counts {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ) (k : α)
    (h : ∀ B ∈ U.powersetCard m, k ∉ B →
      (F.filter (fun A => B ⊆ A ∧ k ∉ A)).card ≤
        (F.filter (fun A => B ⊆ A ∧ k ∈ A)).card)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  have expand (S : Finset (Finset α)) (f : Finset α → Finset α) (hf : ∀ A ∈ S, f A ⊆ U) :
      (∑ A ∈ S, ∑ B ∈ (f A).powersetCard m, c B) =
        ∑ B ∈ U.powersetCard m, ((S.filter (fun A => B ⊆ f A)).card : ℝ) * c B := by
    calc
      _ = ∑ A ∈ S, ∑ B ∈ U.powersetCard m, if B ⊆ f A then c B else 0 := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [← Finset.sum_filter]
        congr 1
        ext B
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨hB, hm⟩ => ⟨⟨hB.trans (hf A hA), hm⟩, hB⟩,
          fun ⟨⟨_, hm⟩, hB⟩ => ⟨hB, hm⟩⟩
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro B _
        rw [← Finset.sum_filter]
        simp
  rw [expand (F.filter (k ∉ ·)) (fun A => A) (fun A hA => hsub A (Finset.mem_filter.mp hA).1),
    expand (F.filter (k ∈ ·)) (fun A => A.erase k)
      (fun A hA => (Finset.erase_subset _ _).trans (hsub A (Finset.mem_filter.mp hA).1))]
  apply Finset.sum_le_sum
  intro B hB
  apply mul_le_mul_of_nonneg_right _ (hc B)
  apply Nat.cast_le.mpr
  by_cases hk : k ∈ B
  · have hz : ((F.filter (k ∉ ·)).filter (fun A => B ⊆ A)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hA
      exact (Finset.mem_filter.mp h₁).2 (h₂ hk)
    simp [hz]
  · simpa only [Finset.filter_filter, Finset.subset_erase, hk, not_false_eq_true,
      and_true, true_and, and_comm] using h B hB hk

end PhanLayer

namespace PhanJoin

open Finset

/-- Adjoining a fixed member pairs every extension omitting the coordinate with a
distinct extension containing it. The chosen coordinate works in every degree. -/
theorem coordinate_of_join_injective {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {U T : Finset α} {k : α} (cover : ∀ A ∈ F, A ⊆ U)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hT : T ∈ F) (hk : k ∈ T)
    (inj : ∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)
    (m : ℕ) (w : Finset α → ℝ) (hw : ∀ C, 0 ≤ w C) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, w B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, w B := by
  apply PhanLayer.coordinate_of_extension_counts F cover m k _ w hw
  intro C _ _
  apply Finset.card_le_card_of_injOn (fun A => A ∪ T)
  · intro A hA
    obtain ⟨hAF, hCA, _⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨closed A hAF T hT, hCA.trans Finset.subset_union_left,
      Finset.mem_union_right A hk⟩
  · intro A hA B hB hab
    obtain ⟨hAF, _, hkA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, _, hkB⟩ := Finset.mem_filter.mp hB
    exact inj A hAF hkA B hBF hkB hab

end PhanJoin

namespace PhanFive
open Finset

/-- If a finite family contains its top and has at most two members, any two of
its members are comparable. -/
private theorem chain_of_two {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {U : Finset α}
    (top : U ∈ P) (covers : ∀ A ∈ P, A ⊆ U) (small : P.card ≤ 2)
    {A B : Finset α} (ha : A ∈ P) (hb : B ∈ P) : A ⊆ B ∨ B ⊆ A := by
  by_cases a : A = U
  · exact Or.inr (a ▸ covers B hb)
  by_cases b : B = U
  · exact Or.inl (b ▸ covers A ha)
  by_cases e : A = B
  · exact Or.inl e.subset
  have hsub : {A,B,U} ⊆ P := by simpa [Finset.insert_subset_iff] using And.intro ha (And.intro hb top)
  have hle := Finset.card_le_card hsub
  simp [e, a, b] at hle
  omega

/-- A maximum-incidence coordinate that is omitted by at most two generators
works simultaneously for every positive degree and every nonnegative layer. -/
theorem high_incidence_wide {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (G : ι → Finset α) {F : Finset (Finset α)} {U : Finset α} (k : α)
    (gens : ∀ i, G i ∈ F) (generate : ∀ A ∈ F, ∃ I : Finset ι, A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (top : U ∈ F) (covers : ∀ A ∈ F, A ⊆ U)
    (hk : k ∈ U)
    (maximal : ∀ z, (Finset.univ.filter (fun i => z ∈ G i)).card ≤
      (Finset.univ.filter (fun i => k ∈ G i)).card)
    (few : (Finset.univ.filter (fun i => k ∉ G i)).card ≤ 2)
    (m : ℕ) (hm : 0 < m ∨ 8 ≤ F.card) (w : Finset α → ℝ) (hw : ∀ B, 0 ≤ w B) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, w B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, w B := by
  classical
  apply PhanLayer.coordinate_of_extension_counts F covers m k _ w hw
  intro C hC _
  obtain ⟨hCU, hCm⟩ := Finset.mem_powersetCard.mp hC
  let D := Finset.univ.filter (fun i => k ∉ G i)
  let V := D.biUnion G
  let N := F.filter (fun A => C ⊆ A ∧ k ∉ A)
  let P := F.filter (fun A => C ⊆ A ∧ k ∈ A)
  change N.card ≤ P.card
  have anyrep (A : Finset α) (ha : A ∈ N) : ∃ I ⊆ D, A = I.biUnion G := by
    obtain ⟨hAF, _, hkA⟩ := Finset.mem_filter.mp ha
    obtain ⟨I, rfl⟩ := generate A hAF
    exact ⟨I, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hki =>
      hkA (Finset.mem_biUnion.mpr ⟨i, hi, hki⟩)⟩, rfl⟩
  by_cases ec : C = ∅
  · subst C
    have large : 8 ≤ F.card := hm.resolve_left (by simpa using hCm.symm.le)
    have incl : N ⊆ D.powerset.image (fun I => I.biUnion G) := by
      intro A hA
      obtain ⟨I, hI, rfl⟩ := anyrep A hA
      exact Finset.mem_image.mpr ⟨I, Finset.mem_powerset.mpr hI, rfl⟩
    have nb := (Finset.card_le_card incl).trans Finset.card_image_le
    rw [Finset.card_powerset] at nb
    have bound : 2 ^ D.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) few
    have total : P.card + N.card = F.card := by
      simpa [P, N] using Finset.card_filter_add_card_filter_not (s := F) (fun A => k ∈ A)
    omega
  have cpos : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr ec
  have rep (A : Finset α) (ha : A ∈ N) : ∃ I ⊆ D, I.Nonempty ∧ A = I.biUnion G := by
    obtain ⟨I, hI, rfl⟩ := anyrep A ha
    refine ⟨I, hI, ?_, rfl⟩
    by_contra! h
    simpa [h] using cpos.mono (Finset.mem_filter.mp ha).2.1
  have bound : N.card ≤ 3 := by
    have incl : N ⊆ (D.powerset.erase ∅).image (fun I => I.biUnion G) := by
      intro A hA
      obtain ⟨I, hI, hi, rfl⟩ := rep A hA
      exact Finset.mem_image.mpr ⟨I, Finset.mem_erase.mpr ⟨hi.ne_empty, Finset.mem_powerset.mpr hI⟩, rfl⟩
    have eqc : (D.powerset.erase ∅).card = 2^D.card - 1 := by
      rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]
    have hpow : 2 ^ D.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) few
    exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans (by omega))
  by_cases hP : 3 ≤ P.card
  · exact bound.trans hP
  have htop : U ∈ P := Finset.mem_filter.mpr ⟨top, hCU, hk⟩
  have comp := @chain_of_two α _ P U htop
    (fun A ha => covers A (Finset.mem_filter.mp ha).1) (by omega)
  have misses (z : α) (hz : z ∈ V) : ∃ i, k ∈ G i ∧ z ∉ G i := by
    by_contra! h
    obtain ⟨i, hi, hiz⟩ := Finset.mem_biUnion.mp hz
    have lt : Finset.univ.filter (fun t => k ∈ G t) ⊂ Finset.univ.filter (fun t => z ∈ G t) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h t (Finset.mem_filter.mp ht).2⟩, ?_⟩
      intro eq
      have hzI : i ∈ Finset.univ.filter (fun t => z ∈ G t) := by simp [hiz]
      rw [← eq] at hzI
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hzI).2
    exact (Nat.not_lt_of_ge (maximal z)) (Finset.card_lt_card lt)
  have incl : N ⊆ P.image (fun T => T ∩ V) := by
    intro A hA
    obtain ⟨hAF, hCA, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨I, hI, _, eI⟩ := rep A hA
    have av : A ⊆ V := by
      rw [eI]
      intro z hz
      obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨i, hI hi, hzi⟩
    let Q := P.filter (A ⊆ ·)
    have hQ : Q.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨htop, covers A hAF⟩⟩
    obtain ⟨T, hT, hmin⟩ := Q.exists_min_image Finset.card hQ
    obtain ⟨hTP, hAT⟩ := Finset.mem_filter.mp hT
    have least (B : Finset α) (hb : B ∈ Q) : T ⊆ B := by
      rcases comp hTP (Finset.mem_filter.mp hb).1 with ht | hb'
      · exact ht
      · exact (Finset.eq_of_subset_of_card_le hb' (hmin B hb)).ge
    refine Finset.mem_image.mpr ⟨T, hTP, Finset.Subset.antisymm ?_ (Finset.subset_inter hAT av)⟩
    intro z hz
    obtain ⟨hzT, hzV⟩ := Finset.mem_inter.mp hz
    obtain ⟨i, hi, hzi⟩ := misses z hzV
    have hp : A ∪ G i ∈ P := Finset.mem_filter.mpr ⟨closed A hAF _ (gens i),
      hCA.trans Finset.subset_union_left, Finset.mem_union_right _ hi⟩
    have h := least (A ∪ G i) (Finset.mem_filter.mpr ⟨hp, Finset.subset_union_left⟩) hzT
    exact (Finset.mem_union.mp h).resolve_right hzi
  exact (Finset.card_le_card incl).trans Finset.card_image_le

end PhanFive

namespace PhanFive

open Finset

/-- Pass one weighted inequality back from a family with duplicate columns
identified. Erasing one representative can only leave more weight than erasing
the entire class. -/
theorem lift_coordinate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (U : Finset α) (cover : ∀ A ∈ F, A ⊆ U)
    (sig : α → β) (sat : ∀ A ∈ F, ∀ z ∈ U, ∀ t ∈ A, sig z = sig t → z ∈ A)
    (k : α) (hk : k ∈ U) (w : Finset α → ℝ) (mono : Monotone w)
    (h : let S := F.image (fun A => A.image sig)
         let v := fun (B : Finset β) => w (U.filter (fun z => sig z ∈ B))
         (∑ B ∈ S.filter (sig k ∉ ·), v B) ≤ ∑ B ∈ S.filter (sig k ∈ ·), v (B.erase (sig k))) :
    (∑ A ∈ F.filter (k ∉ ·), w A) ≤ ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  classical
  let p := fun (A : Finset α) => A.image sig
  let u := fun (B : Finset β) => U.filter (fun z => sig z ∈ B)
  have inv (A : Finset α) (hA : A ∈ F) : u (p A) = A := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzU, hzP⟩ := Finset.mem_filter.mp hz
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hzP
      exact sat A hA z hzU t ht heq.symm
    · intro hz
      exact Finset.mem_filter.mpr ⟨cover A hA hz, Finset.mem_image_of_mem sig hz⟩
  have inj : Set.InjOn p (↑F : Set (Finset α)) := by
    intro a ha b hb eq
    simpa only [inv a ha, inv b hb] using congrArg u eq
  have echo (A : Finset α) (hA : A ∈ F) : sig k ∈ p A ↔ k ∈ A := by
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := Finset.mem_image.mp h
      exact sat A hA k hk t ht e.symm
    · exact Finset.mem_image_of_mem sig
  have pop (A : Finset α) (hA : A ∈ F) : u ((p A).erase (sig k)) ⊆ A.erase k := by
    intro z hz
    obtain ⟨hzU, hzP⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzneq, hzp⟩ := Finset.mem_erase.mp hzP
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hzneq (congrArg sig e), ?_⟩
    rw [← inv A hA]
    exact Finset.mem_filter.mpr ⟨hzU,hzp⟩
  change (∑ B ∈ (F.image p).filter (sig k ∉ ·), w (u B)) ≤
    ∑ B ∈ (F.image p).filter (sig k ∈ ·), w (u (B.erase (sig k))) at h
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image inj, Finset.sum_image inj] at h
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    _ = ∑ A ∈ F, if sig k ∉ p A then w (u (p A)) else 0 := by
      exact Finset.sum_congr rfl fun A hA => by simp [echo A hA, inv A hA]
    _ ≤ _ := h
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro A hA
      simp only [echo A hA]
      split_ifs
      · exact mono (pop A hA)
      · rfl

end PhanFive

namespace PhanFive
open Finset

private lemma type_cases {α : Type*} [DecidableEq α] {e : Finset α} {v : α}
    (hev : v ∈ e) (size : e.card ≤ 2) :
    e = {v} ∨ ∃ u, u ≠ v ∧ e = {v,u} := by
  by_cases rest : ∃ u ∈ e, u ≠ v
  · obtain ⟨u, hu, hne⟩ := rest
    right
    refine ⟨u, hne, (Finset.eq_of_subset_of_card_le (s := {v,u}) (t := e) ?_ ?_).symm⟩
    · simp [Finset.insert_subset_iff, hev, hu]
    · simpa [Ne.symm hne] using size
  · left
    push Not at rest
    ext u
    simp only [Finset.mem_singleton]
    exact ⟨fun hu => rest u hu, fun h => h ▸ hev⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem fixed_on_five : ∀ f : Fin 5 → Fin 5, (∀ i, f (f i) = i) → ∃ i, f i = i := by
  decide +kernel

/-- Every nonempty five-vertex incidence graph in which every active vertex
has at least three incident types has a vertex adjacent to every other active
vertex without a singleton marker. -/
theorem graph_star (E : Finset (Finset (Fin 5))) (e2 : ∀ e ∈ E, e.card ≤ 2)
    (active : ∃ i, (E.filter (i ∈ ·)).Nonempty)
    (many : ∀ i, (E.filter (i ∈ ·)).Nonempty → 3 ≤ (E.filter (i ∈ ·)).card) :
    ∃ v u : Fin 5, u ≠ v ∧ {v,u} ∈ E ∧
      ∀ z, z ≠ v → (E.filter (z ∈ ·)).Nonempty → {z} ∈ E ∨ {z,v} ∈ E := by
  classical
  let on := fun i => (E.filter (i ∈ ·)).Nonempty
  have two (z p q : Fin 5) (hz : on z) (hp : p ≠ z) (hq : q ≠ z) (hpq : p ≠ q)
      (nol : {z} ∉ E) (np : {z,p} ∉ E) (nq : {z,q} ∉ E) : False := by
    let R := ((Finset.univ.erase z).erase p).erase q
    have hp' : p ∈ (Finset.univ.erase z : Finset (Fin 5)) := by simp [hp]
    have hq' : q ∈ ((Finset.univ.erase z).erase p : Finset (Fin 5)) := by simp [hq, Ne.symm hpq]
    have rc : R.card = 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp',
        Finset.card_erase_of_mem (Finset.mem_univ z)]
      decide
    have sub : E.filter (z ∈ ·) ⊆ R.image (fun t => {z,t}) := by
      intro e he
      obtain ⟨hE,hzmem⟩ := Finset.mem_filter.mp he
      rcases type_cases hzmem (e2 e hE) with h | ⟨t,ht,h⟩
      · exact (nol (h ▸ hE)).elim
      · have htp : t ≠ p := fun e => np (e ▸ h ▸ hE)
        have htq : t ≠ q := fun e => nq (e ▸ h ▸ hE)
        exact Finset.mem_image.mpr ⟨t, by simp [R, ht, htp, htq], h.symm⟩
    have bound := (Finset.card_le_card sub).trans Finset.card_image_le
    have lower := many z hz
    omega
  have center : ∃ v, on v ∧ ∀ z, z ≠ v → on z → {z} ∈ E ∨ {z,v} ∈ E := by
    by_contra! h
    have miss (v : Fin 5) (hv : on v) :
        ∃ z, z ≠ v ∧ on z ∧ {z} ∉ E ∧ {z,v} ∉ E := h v hv
    obtain ⟨a, ha⟩ := active
    obtain ⟨z, hza, hz, zl, za⟩ := miss a ha
    have allon (p : Fin 5) : on p := by
      by_contra np
      have hpz : p ≠ z := fun e => np (e ▸ hz)
      have hpa : p ≠ a := fun e => np (e ▸ ha)
      have znp : {z,p} ∉ E := fun edge => np ⟨_, Finset.mem_filter.mpr ⟨edge, by simp⟩⟩
      exact two z a p hz (Ne.symm hza) hpz (Ne.symm hpa) zl za znp
    choose f diff _ loop nonedge using fun i => miss i (allon i)
    have none (i : Fin 5) : {i} ∉ E := by
      intro hi
      have hne : f (f i) ≠ i := fun e => loop (f i) (by rw [e]; exact hi)
      have eback : {f i, f (f i)} ∉ E := by simpa [Finset.pair_comm] using nonedge (f i)
      exact two (f i) i (f (f i)) (allon _) (Ne.symm (diff i)) (diff _) (Ne.symm hne)
        (loop i) (nonedge i) eback
    have invol (i : Fin 5) : f (f i) = i := by
      by_contra ne
      exact two (f i) i (f (f i)) (allon _) (Ne.symm (diff i)) (diff _) (Ne.symm ne)
        (none _) (nonedge i) (by simpa [Finset.pair_comm] using nonedge (f i))
    obtain ⟨j, hj⟩ := fixed_on_five f invol
    exact diff j hj
  obtain ⟨v, hv, star⟩ := center
  have hedge : ∃ e ∈ E.filter (v ∈ ·), e ≠ {v} := by
    by_contra! h
    have sub : E.filter (v ∈ ·) ⊆ {{v}} := fun e he => Finset.mem_singleton.mpr (h e he)
    have a := Finset.card_le_card sub
    have b := many v hv
    simp at a
    omega
  obtain ⟨e, he, neq⟩ := hedge
  obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
  obtain h | ⟨u, hne, eu⟩ := type_cases hve (e2 e heE)
  · exact (neq h).elim
  · exact ⟨v,u,hne,eu ▸ heE,star⟩

end PhanFive

namespace PhanFive
open Finset

theorem small_join_weight {β : Type*} [DecidableEq β]
    (F : Finset (Finset β)) (T : Finset β) (hne : T.Nonempty) (hcard : T.card ≤ 2)
    (closed : ∀ A ∈ F, A ∪ T ∈ F) (w : Finset β → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hm : Monotone w) :
    ∃ k ∈ T, (∑ A ∈ F.filter (k ∉ ·), w A) ≤ ∑ A ∈ F.filter (k ∈ ·), w (A.erase k) := by
  classical
  by_cases one : T.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp one
    refine ⟨k, by simp, ?_⟩
    let N := F.filter (k ∉ ·)
    let P := F.filter (k ∈ ·)
    have inj : Set.InjOn (insert k) (↑N : Set (Finset β)) := by
      intro A hA B hB eq
      simpa [Finset.erase_insert (Finset.mem_filter.mp hA).2, Finset.erase_insert (Finset.mem_filter.mp hB).2]
        using congrArg (fun s : Finset β => s.erase k) eq
    have sub : N.image (insert k) ⊆ P := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_filter.mpr ⟨by simpa using closed B (Finset.mem_filter.mp hB).1, by simp⟩
    change ∑ A ∈ N, w A ≤ ∑ A ∈ P, w (A.erase k)
    calc
      _ = ∑ A ∈ N.image (insert k), w (A.erase k) := by
        rw [Finset.sum_image inj]
        exact Finset.sum_congr rfl fun a ha => by rw [Finset.erase_insert (Finset.mem_filter.mp ha).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun A _ _ => hw (A.erase k)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by have := Finset.card_pos.mpr hne; omega)
    have h := PhanLayer.pair_excess_nonneg F hab
      (fun A hA => by simpa [Finset.union_comm] using closed A hA) w hw hm
    by_cases ha : (∑ A ∈ F.filter (a ∉ ·), w A) ≤ ∑ A ∈ F.filter (a ∈ ·), w (A.erase a)
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, by linarith⟩

theorem star_injection {α : Type*} [DecidableEq α] (G : Fin 5 → Finset α)
    {F : Finset (Finset α)} (generate : ∀ A ∈ F, ∃ I : Finset (Fin 5), A = I.biUnion G)
    (sig : α → Finset (Fin 5)) (hsig : ∀ i z, i ∈ sig z ↔ z ∈ G i)
    (u v : Fin 5) (huv : u ≠ v) (k : α) (hk : sig k = {v,u})
    (star : ∀ z, z ≠ v → (G z).Nonempty → (∃ t, sig t = {z}) ∨ (∃ t, sig t = {z,v})) :
    ∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ G u = B ∪ G u → A = B := by
  classical
  have ku : k ∈ G u := (hsig u k).mp (by simp [hk])
  have kv : k ∈ G v := (hsig v k).mp (by simp [hk])
  have sub (I J : Finset (Fin 5)) (hi : k ∉ I.biUnion G) (hj : k ∉ J.biUnion G)
      (add : I.biUnion G ∪ G u ⊆ J.biUnion G ∪ G u) : I.biUnion G ⊆ J.biUnion G := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
    have zu : z ≠ u := fun e => hi (Finset.mem_biUnion.mpr ⟨z,hz,e ▸ ku⟩)
    have zv : z ≠ v := fun e => hi (Finset.mem_biUnion.mpr ⟨z,hz,e ▸ kv⟩)
    have vJ : v ∉ J := fun hv => hj (Finset.mem_biUnion.mpr ⟨v,hv,kv⟩)
    have mark : ∃ t, z ∈ sig t ∧ u ∉ sig t ∧ ∀ b ∈ sig t, b = z ∨ b = v := by
      rcases star z zv ⟨x,hxz⟩ with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact ⟨t, by simp [ht], by simp [ht, Ne.symm zu], by simp [ht]⟩
      · exact ⟨t, by simp [ht], by simp [ht, Ne.symm zu, huv], by simp [ht]⟩
    obtain ⟨t, zt, ut, supp⟩ := mark
    have tI : t ∈ I.biUnion G := Finset.mem_biUnion.mpr ⟨z,hz,(hsig z t).mp zt⟩
    have tJ : t ∈ J.biUnion G := (Finset.mem_union.mp (add (Finset.mem_union_left _ tI))).resolve_right
      (fun h => ut ((hsig u t).mpr h))
    obtain ⟨b,hb,htb⟩ := Finset.mem_biUnion.mp tJ
    have bz : b = z := (supp b ((hsig b t).mpr htb)).resolve_right (fun h => vJ (h ▸ hb))
    exact Finset.mem_biUnion.mpr ⟨z,bz ▸ hb,hxz⟩
  intro A hA hkA B hB hkB eq
  obtain ⟨I, rfl⟩ := generate A hA
  obtain ⟨J, rfl⟩ := generate B hB
  exact Finset.Subset.antisymm (sub I J hkA hkB eq.le) (sub J I hkB hkA eq.ge)

end PhanFive

namespace PhanFive
open Finset

/-- Phan's inequality for every union-closed family generated by five members,
in every positive degree and for arbitrary nonnegative weights on the layer.
The generators can repeat. -/
theorem five_generators_wide {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (G : Fin 5 → Finset α) (gens : ∀ i, G i ∈ F)
    (generate : ∀ A ∈ F, ∃ I : Finset (Fin 5), A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset α) (top : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U) (nonempty : U.Nonempty)
    (m : ℕ) (hm : 0 < m ∨ 8 ≤ F.card) (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k : α,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  let sig := fun (z : α) => Finset.univ.filter (fun i => z ∈ G i)
  have mem (i : Fin 5) (z : α) : i ∈ sig z ↔ z ∈ G i := by simp [sig]
  obtain ⟨k, hk, greatest⟩ := U.exists_max_image (fun z => (sig z).card) nonempty
  by_cases hi : 3 ≤ (sig k).card
  · have mx (z : α) : (sig z).card ≤ (sig k).card := by
      by_cases hz : z ∈ U
      · exact greatest z hz
      · have ez : sig z = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact hz (cover _ (gens i) ((mem i z).mp hi))
        simp [ez]
    have tot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => k ∈ G i)
    change (sig k).card + (Finset.univ.filter (fun i => k ∉ G i)).card = _ at tot
    simp only [Finset.card_univ, Fintype.card_fin] at tot
    exact ⟨k,high_incidence_wide G k gens generate closed top cover hk mx (by omega) m hm c hc⟩
  let E := U.image sig
  let S := F.image (fun A => A.image sig)
  have e2 (e : Finset (Fin 5)) (he : e ∈ E) : e.card ≤ 2 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    have := greatest z hz
    omega
  have gen_image (i : Fin 5) : (G i).image sig = E.filter (i ∈ ·) := by
    ext e
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (cover _ (gens i) hz), (mem i z).mpr hz⟩
    · intro h
      obtain ⟨he,hie⟩ := Finset.mem_filter.mp h
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image_of_mem _ ((mem i z).mp hie)
  have sat (A : Finset α) (hA : A ∈ F) (z : α) (_ : z ∈ U) (t : α) (ht : t ∈ A)
      (same : sig z = sig t) : z ∈ A := by
    obtain ⟨I,rfl⟩ := generate A hA
    obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨i,hi,(mem i z).mp (same ▸ (mem i t).mpr hit)⟩
  have active : ∃ i, (E.filter (i ∈ ·)).Nonempty := by
    obtain ⟨z,hz⟩ := nonempty
    obtain ⟨I,eI⟩ := generate U top
    rw [eI] at hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    exact ⟨i, gen_image i ▸ ⟨sig z, Finset.mem_image_of_mem sig h⟩⟩
  by_cases many : ∀ i, (E.filter (i ∈ ·)).Nonempty → 3 ≤ (E.filter (i ∈ ·)).card
  · obtain ⟨v,u,uv,edge,star⟩ := graph_star E e2 active many
    obtain ⟨t,ht,st⟩ := Finset.mem_image.mp edge
    have hut : t ∈ G u := (mem u t).mp (by simp [st])
    have marker (z : Fin 5) (zv : z ≠ v) (on : (G z).Nonempty) :
        (∃ x, sig x = {z}) ∨ (∃ x, sig x = {z,v}) := by
      have ha : (E.filter (z ∈ ·)).Nonempty := gen_image z ▸ on.image _
      rcases star z zv ha with one | two
      · obtain ⟨x,_,sx⟩ := Finset.mem_image.mp one
        exact Or.inl ⟨x,sx⟩
      · obtain ⟨x,_,sx⟩ := Finset.mem_image.mp two
        exact Or.inr ⟨x,sx⟩
    exact ⟨t, PhanJoin.coordinate_of_join_injective cover closed (gens u) hut
      (star_injection G generate sig mem u v uv t st marker) m c hc⟩
  · push Not at many
    obtain ⟨i, hi, size⟩ := many
    let w := fun (A : Finset α) => ∑ B ∈ A.powersetCard m, c B
    let w' := fun (B : Finset (Finset (Fin 5))) => w (U.filter (fun z => sig z ∈ B))
    have mono : Monotone w := by
      intro A B h
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono h) fun D _ _ => hc D
    have mono' : Monotone w' := fun A B h => mono (fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h (Finset.mem_filter.mp hz).2⟩)
    have nonneg' (B) : 0 ≤ w' B := Finset.sum_nonneg fun D _ => hc D
    have add (A : Finset (Finset (Fin 5))) (ha : A ∈ S) : A ∪ (E.filter (i ∈ ·)) ∈ S := by
      obtain ⟨a,haf,rfl⟩ := Finset.mem_image.mp ha
      rw [← gen_image, ← Finset.image_union]
      exact Finset.mem_image_of_mem _ (closed a haf _ (gens i))
    obtain ⟨b, hb, good⟩ := small_join_weight S _ hi (by omega) add w' nonneg' mono'
    obtain ⟨z,hz,sz⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    exact ⟨z,lift_coordinate F U cover sig sat z hz w mono (sz ▸ good)⟩

end PhanFive

/-!
The column compression proof below is adapted from the project reduction
`UnionClosed.union_closed.variants.family_card.R1`, based on Roberts and Simpson.
The occurrence-pattern inequality is Falgas-Ravry's bound as formalized in
`UnionClosed.union_closed.R1.H3.R3`. The pair-injection lemma is adapted from
`UnionClosed.union_closed.variants.family_card.R1.H1`. All three files are part
of the Apache-2.0-licensed open-math-agents repository.
-/
namespace PhanSmall
open Finset
open scoped Classical

lemma normalize {α : Type*} [DecidableEq α] [Nonempty α]
    (F : Finset (Finset α)) (hnt : F ≠ {∅}) (hc : (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F))
    (go : ∀ m : ℕ, 0 < m → ∀ B : Finset (Finset (Fin m)),
      B.card = F.card → B ≠ {∅} → (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) → (∀ i, ∃ X ∈ B, i ∈ X) → (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) → (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card)) :
    (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card) := by
  classical
  by_cases zero : F = ∅
  · subst F; exact ⟨Classical.arbitrary α,by simp⟩
  have someSet : ∃ S ∈ F, S.Nonempty := by
    by_contra! empty
    apply hnt
    apply (Finset.nonempty_iff_ne_empty.mpr zero).subset_singleton_iff.mp
    intro S hS
    exact mem_singleton.mpr (empty S hS)
  let T := F.biUnion id
  let col (i : α) := F.filter (i ∈ ·)
  let P := T.image col
  let m := P.card
  let e : Fin m ≃ ↥P := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have rep (i : Fin m) : ∃ a ∈ T, col a = (e i).val := mem_image.mp (e i).property
  choose f fmem feq using rep
  have same (i : Fin m) (a : α) (h : col a = (e i).val)
      (X : Finset α) (hx : X ∈ F) : a ∈ X ↔ f i ∈ X := by
    have t : X ∈ col a ↔ X ∈ col (f i) := by rw [h,feq]
    simpa [col,hx] using t
  let pull (X : Finset α) := univ.filter (fun i : Fin m => f i ∈ X)
  let B := F.image pull
  have pmem (X : Finset α) (i : Fin m) : i ∈ pull X ↔ f i ∈ X := by simp [pull]
  have sub (X : Finset α) (hx : X ∈ F) : X ⊆ T :=
    fun _ ha => mem_biUnion.mpr ⟨X,hx,ha⟩
  have inj : Set.InjOn pull (F : Set (Finset α)) := by
    intro X hx Y hy eq
    ext a
    by_cases ha : a ∈ T
    · let p : ↥P := ⟨col a,mem_image_of_mem _ ha⟩
      let i := e.symm p
      have h : col a = (e i).val := by simp [i,p]
      rw [same i a h X hx,same i a h Y hy,← pmem X,← pmem Y,eq]
    · have nx : a ∉ X := fun h => ha (sub X hx h)
      have ny : a ∉ Y := fun h => ha (sub Y hy h)
      simp [nx,ny]
  have bc : B.card = F.card := card_image_of_injOn inj
  have bclosed : (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) := by
    intro U hu V hv
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨X∪Y,hc _ hX _ hY,?_⟩
    ext; simp [pull]
  have ba : (∀ i, ∃ X ∈ B, i ∈ X) := by
    intro i
    obtain ⟨X,hX,hi⟩ := mem_biUnion.mp (fmem i)
    exact ⟨pull X,mem_image_of_mem _ hX,(pmem _ _).mpr hi⟩
  obtain ⟨X,hX,a,ha⟩ := someSet
  have hm : 0 < m := Finset.card_pos.mpr ⟨col a,mem_image_of_mem _ (sub X hX ha)⟩
  have bn : B ≠ {∅} := by
    intro h
    obtain ⟨U,hu,hi⟩ := ba ⟨0,hm⟩
    have := mem_singleton.mp (h ▸ hu)
    subst U; simp at hi
  have bs : (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) := by
    intro i j eq
    change B.filter (i ∈ ·) = B.filter (j ∈ ·) at eq
    apply e.injective
    apply Subtype.ext
    rw [← feq i,← feq j]
    ext X
    by_cases hx : X ∈ F
    · have hb : pull X ∈ B := mem_image_of_mem _ hx
      have t : pull X ∈ B.filter (i ∈ ·) ↔ pull X ∈ B.filter (j ∈ ·) := by rw [eq]
      simpa [col,hx,hb,pmem] using t
    · simp [col,hx]
  obtain ⟨i,hi⟩ := go m hm B bc bn bclosed ba bs
  have eqf : B.filter (i ∈ ·) = (F.filter (f i ∈ ·)).image pull := by
    ext U
    constructor
    · intro hU
      obtain ⟨hU,u⟩ := mem_filter.mp hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,(pmem _ _).mp u⟩,rfl⟩
    · intro hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hX).1,(pmem _ _).mpr (mem_filter.mp hX).2⟩
  have fi : Set.InjOn pull (↑(F.filter (f i ∈ ·)) : Set (Finset α)) :=
    inj.mono (fun _ hs => (mem_filter.mp hs).1)
  have ff : (B.filter (i ∈ ·)).card = (F.filter (f i ∈ ·)).card := by simp only [eqf,card_image_of_injOn fi]
  exact ⟨f i,by rwa [← bc,← ff]⟩


private theorem sup_mem_family {m : ℕ} {A B : Finset (Finset (Fin m))}
    (hA : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)) (hBA : B ⊆ A) (hB : B.Nonempty) :
    B.sup id ∈ A := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hB
  | @insert X B hX ih =>
    have hXA : X ∈ A := hBA (mem_insert_self _ _)
    by_cases hem : B.Nonempty
    · rw [sup_insert]
      exact hA _ hXA _ (ih (subset_trans (subset_insert _ _) hBA) hem)
    · have hB0 := not_nonempty_iff_eq_empty.mp hem
      simpa [hB0] using hXA

private theorem occurrence_bound {m : ℕ} {A : Finset (Finset (Fin m))}
    (hA : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)) (hEx : ∃ X ∈ A, X ≠ ∅) :
    ∃ x : Fin m, ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card ≤
      (A.filter (fun X ↦ x ∈ X)).card := by
  classical
  obtain ⟨X₀, hX₀, hX₀ne⟩ := hEx
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hX₀ne
  let occ (y : Fin m) := A.filter (fun X ↦ y ∈ X)
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun y : Fin m ↦ (occ y).card)
    ⟨x₀, mem_univ _⟩
  let S := (univ.image occ).erase ∅
  let avoid (D : Finset (Finset (Fin m))) := (A \ D).sup id
  let send (D : Finset (Finset (Fin m))) := if D = occ x then A.sup id else avoid D
  have hrep (D : Finset (Finset (Fin m))) (hD : D ∈ S) :
      ∃ y : Fin m, D = occ y ∧ D.Nonempty := by
    obtain ⟨hne, him⟩ := mem_erase.mp hD
    obtain ⟨y, _, hy⟩ := mem_image.mp him
    exact ⟨y, hy.symm, nonempty_iff_ne_empty.mpr hne⟩
  have hxnon : (occ x).Nonempty := by
    have hx₀non : (occ x₀).Nonempty := ⟨X₀, mem_filter.mpr ⟨hX₀, hx₀⟩⟩
    exact card_pos.mp ((card_pos.mpr hx₀non).trans_le (hx x₀ (mem_univ _)))
  have hselected (D : Finset (Finset (Fin m))) (hD : D ∈ S) (hne : D ≠ occ x) :
      ∃ X ∈ A \ D, x ∈ X := by
    by_contra! hn
    have hsub : occ x ⊆ D := by
      intro X hX
      obtain ⟨hXA, hxX⟩ := mem_filter.mp hX
      by_contra hXD
      exact hn X (mem_sdiff.mpr ⟨hXA, hXD⟩) hxX
    obtain ⟨y, rfl, _⟩ := hrep D hD
    exact hne (eq_of_subset_of_card_le hsub (hx y (mem_univ _))).symm
  have havoid (y : Fin m) : y ∉ avoid (occ y) := by
    intro h
    obtain ⟨X, hX, hy⟩ := mem_sup.mp h
    obtain ⟨hXA, hn⟩ := mem_sdiff.mp hX
    exact hn (mem_filter.mpr ⟨hXA, hy⟩)
  have hdifferent (D : Finset (Finset (Fin m))) (hD : D ∈ S) : avoid D ≠ A.sup id := by
    obtain ⟨y, rfl, Z, hZ⟩ := hrep D hD
    obtain ⟨hZA, hy⟩ := mem_filter.mp hZ
    intro he
    apply havoid y
    rw [he]
    exact mem_sup.mpr ⟨Z, hZA, hy⟩
  have hrecover (D : Finset (Finset (Fin m))) (hD : D ∈ S)
      (X : Finset (Fin m)) (hX : X ∈ A) : X ∉ D ↔ X ⊆ avoid D := by
    constructor
    · intro hXD
      exact le_sup (f := id) (mem_sdiff.mpr ⟨hX, hXD⟩)
    · obtain ⟨y, rfl, _⟩ := hrep D hD
      intro hsub hXD
      exact havoid y (hsub (mem_filter.mp hXD).2)
  refine ⟨x, card_le_card_of_injOn send ?_ ?_⟩
  · intro D hD
    change D ∈ S at hD
    by_cases h : D = occ x
    · obtain ⟨Y, hY⟩ := hxnon
      obtain ⟨hYA, hxY⟩ := mem_filter.mp hY
      simpa only [send, if_pos h, mem_coe, mem_filter] using
        (show A.sup id ∈ A ∧ x ∈ A.sup id from
          ⟨sup_mem_family hA (Subset.rfl) ⟨Y, hYA⟩, mem_sup.mpr ⟨Y, hYA, hxY⟩⟩)
    · obtain ⟨Y, hY, hxY⟩ := hselected D hD h
      simpa only [send, if_neg h, mem_coe, mem_filter] using
        (show avoid D ∈ A ∧ x ∈ avoid D from
          ⟨sup_mem_family hA sdiff_subset ⟨Y, hY⟩, mem_sup.mpr ⟨Y, hY, hxY⟩⟩)
  · intro D hD E hE hDE
    change D ∈ S at hD
    change E ∈ S at hE
    by_cases hd : D = occ x <;> by_cases he : E = occ x
    · exact hd.trans he.symm
    · exact (hdifferent E hE (by simpa only [send, if_pos hd, if_neg he] using hDE.symm)).elim
    · exact (hdifferent D hD (by simpa only [send, if_pos he, if_neg hd] using hDE)).elim
    · have hev : avoid D = avoid E := by simpa only [send, if_neg hd, if_neg he] using hDE
      ext X
      by_cases hX : X ∈ A
      · have hn : X ∉ D ↔ X ∉ E := by
          rw [hrecover D hD X hX, hrecover E hE X hX, hev]
        simpa only [not_not] using not_congr hn
      · obtain ⟨y, rfl, _⟩ := hrep D hD
        obtain ⟨z, rfl, _⟩ := hrep E hE
        simp [occ, hX]


private lemma small_member {m : ℕ} (F:Finset (Finset (Fin m))) (closed:(∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F))
 (a b:Fin m) (pair:{a,b}∈F):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 let A:=F.filter (a∈·);let B:=F.filter (b∈·);let none:=F \ (A∪B)
 have v0 {X:Finset (Fin m)} (hX:X∈none):X∈F∧a∉X∧b∉X:=by
  have h:=mem_sdiff.mp hX;simpa[A,B,h.1] using h
 have inj:none.card≤ (A∩B).card:=by
  apply card_le_card_of_injOn (fun X=>X∪{a,b})
  · intro X hX;obtain ⟨xf,_,_⟩:=v0 hX;have u:=closed _ xf _ pair;exact mem_inter.mpr ⟨mem_filter.mpr ⟨u,by simp⟩,mem_filter.mpr ⟨u,by simp⟩⟩
  · intro X hX Y hY eq
    have x:=v0 hX;have y:=v0 hY;ext i;by_cases ia:i=a
    · simp[ia,x.2.1,y.2.1]
    by_cases ib:i=b
    · simp[ib,x.2.2,y.2.2]
    simpa[ia,ib] using Finset.ext_iff.mp eq i
 have sub:A∪B⊆F:=union_subset (filter_subset _ _) (filter_subset _ _);have v1:=card_sdiff_add_card_eq_card sub;have overlap:=card_union_add_card_inter A B;change none.card+(A∪B).card=F.card at v1;by_cases h:F.card≤ 2*A.card
 · exact ⟨a,h⟩
 · exact ⟨b,by change F.card≤ 2*B.card;omega⟩

private theorem three_coordinates {m : ℕ} (hm : 0 < m) (h3 : m ≤ 3)
    (B : Finset (Finset (Fin m))) (closed : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B)
    (active : ∀ i, ∃ X ∈ B, i ∈ X) : ∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card := by
  classical
  by_cases h : ∃ a b : Fin m, {a,b} ∈ B
  · obtain ⟨a,b,h⟩ := h
    exact small_member B closed a b h
  have only {X : Finset (Fin m)} (hx : X ∈ B) (hn : X.Nonempty) : X = univ := by
    have cpos := card_pos.mpr hn
    have c1 : X.card ≠ 1 := by
      intro h1
      obtain ⟨a,rfl⟩ := card_eq_one.mp h1
      exact h ⟨a,a,by simpa using hx⟩
    have c2 : X.card ≠ 2 := by
      intro h2
      obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp h2
      exact h ⟨a,b,hx⟩
    apply eq_of_subset_of_card_le (subset_univ _)
    simp only [card_univ, Fintype.card_fin]
    omega
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨X,hX,hi⟩ := active i
  have one : 0 < (B.filter (i ∈ ·)).card := card_pos.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩⟩
  have sub : B ⊆ {∅,univ} := by
    intro X hx
    by_cases ne : X.Nonempty
    · simp [only hx ne]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have two := (card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [card_singleton] at two
  exact ⟨i,by omega⟩

theorem frankl_seven {n : ℕ} (F : Finset (Finset (Fin n))) (small : F.card ≤ 7)
    (closed : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (active : ∃ A ∈ F, A.Nonempty) :
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨A,hA,i,hi⟩ := active
  letI : Nonempty (Fin n) := ⟨i⟩
  have hnt : F ≠ {∅} := by
    rintro rfl
    have := mem_singleton.mp hA
    subst A
    simpa using hi
  have good := normalize F hnt closed (by
    intro m hm B size _ bclosed ba separated
    obtain ⟨X,hX,hx⟩ := ba ⟨0,hm⟩
    have ex : ∃ Y ∈ B, Y ≠ ∅ := ⟨X,hX,(show X.Nonempty from ⟨_,hx⟩).ne_empty⟩
    obtain ⟨z,hz⟩ := occurrence_bound bclosed ex
    have perf : ((univ.image (fun j : Fin m => B.filter (j ∈ ·))).erase ∅).card = m := by
      have alive : ∅ ∉ univ.image (fun j : Fin m => B.filter (j ∈ ·)) := by
        rintro h
        obtain ⟨j,_,hj⟩ := mem_image.mp h
        obtain ⟨Y,hY,hy⟩ := ba j
        exact (show (B.filter (j ∈ ·)).Nonempty from ⟨Y,mem_filter.mpr ⟨hY,hy⟩⟩).ne_empty hj
      rw [erase_eq_of_notMem alive, card_image_of_injective _ separated, card_univ, Fintype.card_fin]
    rw [perf] at hz
    by_cases h3 : m ≤ 3
    · exact three_coordinates hm h3 B bclosed ba
    · exact ⟨z,by omega⟩)
  obtain ⟨k,hk⟩ := good
  have hsum := card_filter_add_card_filter_not (s := F) (p := fun A => k ∈ A)
  exact ⟨k,by omega⟩

end PhanSmall

namespace PhanFive

/-- Phan's inequality for all degrees and all nonnegative layer coefficients on
families generated by at most five members, with arbitrary ground-set size. -/
theorem five_generators {n : ℕ} (F : Finset (Finset (Fin n)))
    (G : Fin 5 → Finset (Fin n)) (gens : ∀ i, G i ∈ F)
    (generate : ∀ A ∈ F, ∃ I : Finset (Fin 5), A = I.biUnion G)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (U : Finset (Fin n)) (top : U ∈ F) (cover : ∀ A ∈ F, A ⊆ U) (nonempty : U.Nonempty)
    (m : ℕ) (c : Finset (Fin n) → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  by_cases h : 0 < m ∨ 8 ≤ F.card
  · exact five_generators_wide F G gens generate closed U top cover nonempty m h c hc
  · have zm : m = 0 := by omega
    subst m
    obtain ⟨k,hk⟩ := PhanSmall.frankl_seven F (by omega) closed ⟨U,top,nonempty⟩
    refine ⟨k, ?_⟩
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hk) (hc ∅)

end PhanFive

namespace OMA.R_mo_514705_R2

/-- A nonempty union-closed finite family has a greatest member. -/
private lemma family_greatest {α : Type*} [DecidableEq α] (G : Finset (Finset α))
    (hne : G.Nonempty) (huc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) :
    ∃ V ∈ G, ∀ A ∈ G, A ⊆ V := by
  obtain ⟨V, hV, hm⟩ := G.exists_max_image Finset.card hne
  refine ⟨V, hV, fun A hA => ?_⟩
  have h := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := A) (s₂ := V))
    (hm _ (huc A hA V hV))
  exact h.symm ▸ Finset.subset_union_left


/-- Frankl abundance is the remaining degree-zero assertion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
      ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card

/-- Every five-tuple of generators misses a member of this family. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m → m < n → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
      ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
    (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → type_of% @OMA.S_mo_514705.main := by
  intro h₁ h₂ n m F x hmn closed some hx
  by_cases generated : ∃ G : Fin 5 → Finset (Fin n),
      (∀ i, G i ∈ F) ∧ ∀ A ∈ F, ∃ I : Finset (Fin 5), A = I.biUnion G
  · obtain ⟨G, gens, rep⟩ := generated
    obtain ⟨B, hB, nonempty⟩ := some
    obtain ⟨U, hU, cover⟩ := family_greatest F ⟨B,hB⟩ closed
    exact PhanFive.five_generators F G gens rep closed U hU cover (nonempty.mono (cover B hB))
      m _ (fun A => Finset.prod_nonneg fun i _ => hx i)
  · push Not at generated
    by_cases zero : m = 0
    · subst m
      obtain ⟨k, hk⟩ := h₁ n F closed some generated
      refine ⟨k, ?_⟩
      simpa using (Nat.cast_le (α := ℝ)).mpr hk
    · exact h₂ n m F x (Nat.pos_of_ne_zero zero) hmn closed some generated hx

end OMA.R_mo_514705_R2
