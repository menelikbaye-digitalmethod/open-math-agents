import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1
import Mathlib.Combinatorics.Hall.Finite

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2

private lemma three_edges {m : ℕ} {G : SimpleGraph (Fin m)}
    {t : Finset (Fin m)} (ht : G.IsNClique 3 t) :
    (t.sym2.filter (fun e => ¬ e.IsDiag)).card = 3 := by
  have hd : t.sym2.filter Sym2.IsDiag = t.image (fun x => s(x, x)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨a, ha, h | h⟩
        · exact ⟨⟨h.1 ▸ ha, h.2 ▸ ha⟩, h.1.symm.trans h.2⟩
        · exact ⟨⟨h.2 ▸ ha, h.1 ▸ ha⟩, h.2.symm.trans h.1⟩
  have hinj : Function.Injective (fun x : Fin m => s(x, x)) :=
    fun _ _ h => (Sym2.eq_iff.mp h).elim And.left And.left
  have htotal : t.sym2.card = 6 := by
    rw [card_sym2, ht.2]
    decide
  have hparts := card_filter_add_card_filter_not (s := t.sym2) Sym2.IsDiag
  rw [hd, card_image_of_injective _ hinj, ht.2, htotal] at hparts
  omega

private lemma incidence_count {α β : Type*} [DecidableEq β]
    (T : Finset α) (E : α → Finset β) (hthree : ∀ t ∈ T, (E t).card = 3) :
    T.card * 3 = ∑ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card := by
  let U := T.biUnion E
  change T.card * 3 = ∑ e ∈ U, (T.filter (fun t => e ∈ E t)).card
  calc
    T.card * 3 = ∑ t ∈ T, (E t).card := (sum_const_nat hthree).symm
    _ = ∑ t ∈ T, ∑ e ∈ U, if e ∈ E t then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      have hfilter : U.filter (fun e => e ∈ E t) = E t := by
        ext e
        exact mem_filter.trans
          ⟨And.right, fun he => ⟨mem_biUnion.mpr ⟨t, ht, he⟩, he⟩⟩
      rw [← sum_filter, hfilter]
      simp
    _ = ∑ e ∈ U, ∑ t ∈ T, if e ∈ E t then 1 else 0 := sum_comm
    _ = ∑ e ∈ U, (T.filter (fun t => e ∈ E t)).card := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp

private lemma occurrence_le {α β : Type*} [DecidableEq β]
    {A T : Finset α} (E : α → Finset β) (hAT : A ⊆ T)
    (hreg : ∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) :
    ∀ e ∈ A.biUnion E, (A.filter (fun t => e ∈ E t)).card ≤ 3 := by
  intro e he
  obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
  rw [← hreg e (mem_biUnion.mpr ⟨t, hAT ht, het⟩)]
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨hAT (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩

private lemma incidence_bounds {α β : Type*} [DecidableEq β]
    (T : Finset α) (E : α → Finset β) (hthree : ∀ t ∈ T, (E t).card = 3)
    (hcap : ∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card ≤ 3) :
    T.card ≤ (T.biUnion E).card ∧
      ((T.biUnion E).card ≤ T.card →
        ∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) := by
  let U := T.biUnion E
  let d (e : β) := (T.filter (fun t => e ∈ E t)).card
  change T.card ≤ U.card ∧ (U.card ≤ T.card → ∀ e ∈ U, d e = 3)
  have htotal : T.card * 3 = ∑ e ∈ U, d e := incidence_count T E hthree
  have hconst : (∑ _e ∈ U, (3 : ℕ)) = U.card * 3 := sum_const_nat (fun _ _ => rfl)
  have hle : (∑ e ∈ U, d e) ≤ ∑ _e ∈ U, (3 : ℕ) := sum_le_sum hcap
  constructor
  · omega
  · intro hU e he
    by_contra hn
    have hlt : (∑ a ∈ U, d a) < ∑ _a ∈ U, (3 : ℕ) :=
      sum_lt_sum hcap ⟨e, he, lt_of_le_of_ne (hcap e he) hn⟩
    omega

private lemma perfect_matching {α β : Type*} [DecidableEq β]
    (T : Finset α) (E : α → Finset β) (hthree : ∀ t ∈ T, (E t).card = 3)
    (hreg : ∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) :
    ∃ M : ↥T ≃ ↥(T.biUnion E), ∀ t : ↥T, (M t).val ∈ E t.val := by
  classical
  have hall : ∀ S : Finset ↥T, S.card ≤ (S.biUnion (fun t => E t.val)).card := by
    intro S
    let A : Finset α := S.image Subtype.val
    have hAT : A ⊆ T := by
      intro t ht
      obtain ⟨a, _, rfl⟩ := mem_image.mp ht
      exact a.property
    have hunion : A.biUnion E = S.biUnion (fun t => E t.val) := by
      ext e
      simp only [A, mem_biUnion, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
        exact ⟨a, ha, he⟩
      · rintro ⟨a, ha, he⟩
        exact ⟨a.val, ⟨a, ha, rfl⟩, he⟩
    calc
      S.card = A.card := (card_image_of_injective S Subtype.coe_injective).symm
      _ ≤ (A.biUnion E).card :=
        (incidence_bounds A E (fun t ht => hthree t (hAT ht))
          (occurrence_le E hAT hreg)).1
      _ = (S.biUnion (fun t => E t.val)).card := congrArg Finset.card hunion
  have hmatch : ∃ f : ↥T → β, Function.Injective f ∧ ∀ t : ↥T, f t ∈ E t.val := by
    first
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun t : ↥T => E t.val)).mp hall
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective
        (fun t : ↥T => E t.val)).mp hall
    | exact?
  obtain ⟨f, hf, hmem⟩ := hmatch
  let g (t : ↥T) : ↥(T.biUnion E) :=
    ⟨f t, mem_biUnion.mpr ⟨t.val, t.property, hmem t⟩⟩
  have hcard : T.card = (T.biUnion E).card := by
    have h := incidence_count T E hthree
    rw [sum_const_nat hreg] at h
    omega
  have hg : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h => hf (congrArg Subtype.val h), by
        simpa only [Fintype.card_coe] using hcard⟩
  exact ⟨Equiv.ofBijective g hg, hmem⟩

private lemma grow_cycle {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (k : ℕ) (hk : 0 < k) (p : ℕ → ι) (hp : Set.InjOn p (Set.Iio (2 * k)))
    (hend : p (2 * k) = p 0) (hstep : ∀ i < 2 * k, R (p i) (p (i + 1))) :
    ∃ (S : Finset ι) (c : ι → Bool), S.Nonempty ∧
      (∀ a ∈ S, ∃ b ∈ S, R a b ∧ c a ≠ c b) ∧
      (∀ a ∉ S, ∀ b ∈ S, ¬ R a b) := by
  classical
  let C := (range (2 * k)).image p
  let c₀ (a : ι) : Bool := decide (∃ i < 2 * k, p i = a ∧ i % 2 = 0)
  have hc₀ (i : ℕ) (hi : i < 2 * k) : c₀ (p i) = decide (i % 2 = 0) := by
    have hiff : (∃ j < 2 * k, p j = p i ∧ j % 2 = 0) ↔ i % 2 = 0 := by
      constructor
      · rintro ⟨j, hj, he, hjp⟩
        have hji : j = i :=
          hp (show j ∈ Set.Iio (2 * k) from hj) (show i ∈ Set.Iio (2 * k) from hi) he
        simpa only [hji] using hjp
      · exact fun h => ⟨i, hi, rfl, h⟩
    by_cases h : i % 2 = 0
    · simp [c₀, h, hiff.mpr h]
    · have hn : ¬ ∃ j < 2 * k, p j = p i ∧ j % 2 = 0 := fun he => h (hiff.mp he)
      simp [c₀, h, hn]
  let good (S : Finset ι) : Prop :=
    S.Nonempty ∧ ∃ c : ι → Bool, ∀ a ∈ S, ∃ b ∈ S, R a b ∧ c a ≠ c b
  have hzero : p 0 ∈ C := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have hC : good C := by
    refine ⟨⟨p 0, hzero⟩, c₀, ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have hi' : i < 2 * k := mem_range.mp hi
    by_cases hnext : i + 1 < 2 * k
    · refine ⟨p (i + 1), mem_image.mpr ⟨i + 1, mem_range.mpr hnext, rfl⟩,
        hstep i hi', ?_⟩
      rw [hc₀ i hi', hc₀ (i + 1) hnext]
      by_cases h : i % 2 = 0
      · have hn : ¬ (i + 1) % 2 = 0 := by omega
        simp [h, hn]
      · have hn : (i + 1) % 2 = 0 := by omega
        simp [h, hn]
    · have hlast : i + 1 = 2 * k := by omega
      have harc : R (p i) (p 0) := by simpa only [hlast, hend] using hstep i hi'
      refine ⟨p 0, hzero, harc, ?_⟩
      have hn : ¬ i % 2 = 0 := by omega
      rw [hc₀ i hi', hc₀ 0 (by omega)]
      simp [hn]
  let candidates := (univ : Finset ι).powerset.filter good
  obtain ⟨S, hS, hmax⟩ := exists_max_image candidates card
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hC⟩⟩
  obtain ⟨hne, c, hc⟩ := (mem_filter.mp hS).2
  refine ⟨S, c, hne, hc, ?_⟩
  intro a ha b hb hab
  let d (x : ι) : Bool := if x = a then !(c b) else c x
  have keep (x : ι) (hx : x ∈ S) : d x = c x := by
    have hxa : x ≠ a := fun he => ha (he ▸ hx)
    exact if_neg hxa
  have hadd : good (insert a S) := by
    refine ⟨⟨a, mem_insert_self _ _⟩, d, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine ⟨b, mem_insert_of_mem hb, hab, ?_⟩
      rw [keep b hb]
      cases hcb : c b <;> simp [d, hcb]
    · obtain ⟨y, hy, hxy, hcy⟩ := hc x hx
      exact ⟨y, mem_insert_of_mem hy, hxy, by simpa only [keep x hx, keep y hy] using hcy⟩
  exact (not_le_of_gt (card_lt_card (ssubset_insert ha)))
    (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hadd⟩))

private lemma color_of_cycle {α β : Type*} [DecidableEq β]
    (T : Finset α) (E : α → Finset β)
    (hstrict : ∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card)
    (M : ↥T ≃ ↥(T.biUnion E)) (hM : ∀ a : ↥T, (M a).val ∈ E a.val)
    (k : ℕ) (hk : 0 < k) (p : ℕ → ↥T) (hp : Set.InjOn p (Set.Iio (2 * k)))
    (hend : p (2 * k) = p 0)
    (hstep : ∀ i < 2 * k, (M (p (i + 1))).val ∈ E (p i).val) :
    ∃ c : β → Bool, ∀ t ∈ T, (∃ e ∈ E t, c e = true) ∧ (∃ e ∈ E t, c e = false) := by
  classical
  obtain ⟨S, c, hS, hgood, hstop⟩ :=
    grow_cycle (fun a b : ↥T => (M b).val ∈ E a.val) k hk p hp hend hstep
  let W : Finset ↥T := univ \ S
  let A : Finset α := W.image Subtype.val
  have hA (a : ↥T) : a.val ∈ A ↔ a ∉ S := by
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := mem_image.mp ha
      have hba : b = a := Subtype.ext he
      exact hba ▸ (mem_sdiff.mp hb).2
    · intro ha
      exact mem_image.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩, rfl⟩
  have hAT : A ⊆ T := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    exact a.property
  have hproper : A ⊂ T := by
    obtain ⟨a, ha⟩ := hS
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hAT, fun heq => ?_⟩
    have haA : a.val ∈ A := by simpa only [heq] using a.property
    exact (hA a).mp haA ha
  have hcover : A.biUnion E ⊆ W.image (fun b : ↥T => (M b).val) := by
    intro e he
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    let a : ↥T := ⟨t, hAT ht⟩
    have heT : e ∈ T.biUnion E := mem_biUnion.mpr ⟨t, hAT ht, het⟩
    obtain ⟨b, hb⟩ := M.surjective (⟨e, heT⟩ : ↥(T.biUnion E))
    have hbe : (M b).val = e := congrArg Subtype.val hb
    have hbs : b ∉ S := by
      intro hs
      apply hstop a ((hA a).mp ht) b hs
      simpa only [hbe] using het
    exact mem_image.mpr ⟨b, mem_sdiff.mpr ⟨mem_univ _, hbs⟩, hbe⟩
  have hcard : (A.biUnion E).card ≤ A.card := calc
    _ ≤ (W.image (fun b : ↥T => (M b).val)).card := card_le_card hcover
    _ = W.card := card_image_of_injective W (fun _ _ h => M.injective (Subtype.ext h))
    _ = A.card := (card_image_of_injective W Subtype.coe_injective).symm
  have hallS (a : ↥T) : a ∈ S := by
    by_contra ha
    exact (not_le_of_gt (hstrict A hproper ⟨a.val, (hA a).mpr ha⟩)) hcard
  let color (e : β) : Bool :=
    if he : e ∈ T.biUnion E then c (M.symm ⟨e, he⟩) else false
  have hcolor (a : ↥T) : color (M a).val = c a := by
    simp only [color, dif_pos (M a).property, M.symm_apply_apply]
  refine ⟨color, ?_⟩
  intro t ht
  let a : ↥T := ⟨t, ht⟩
  obtain ⟨b, _, hab, hdiff⟩ := hgood a (hallS a)
  have hea : (M a).val ∈ E t := hM a
  have heb : (M b).val ∈ E t := hab
  have hne : color (M a).val ≠ color (M b).val := by
    simpa only [hcolor a, hcolor b] using hdiff
  cases hca : color (M a).val <;> cases hcb : color (M b).val
  · exact (hne (by simp [hca, hcb])).elim
  · exact ⟨⟨_, heb, by simp [hcb]⟩, ⟨_, hea, by simp [hca]⟩⟩
  · exact ⟨⟨_, hea, by simp [hca]⟩, ⟨_, heb, by simp [hcb]⟩⟩
  · exact (hne (by simp [hca, hcb])).elim

/-- An alternating cycle of even length after contraction, with Hall surplus at least two. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Finset (Fin m))),
    let E := fun t : Finset (Fin m) => t.sym2.filter (fun e => ¬ e.IsDiag)
    T.Nonempty → G.CliqueFree 4 → (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) →
    (∀ A ⊂ T, A.Nonempty → A.card + 2 ≤ (A.biUnion E).card) →
    ∀ M : ↥T ≃ ↥(T.biUnion E), (∀ t : ↥T, (M t).val ∈ E t.val) →
      ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ → ↥T,
        Set.InjOn p (Set.Iio (2 * k)) ∧ p (2 * k) = p 0 ∧
        ∀ i < 2 * k, (M (p (i + 1))).val ∈ E (p i).val

/-- The cycle in the strictly expanding case with a subfamily of Hall surplus one. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Finset (Fin m))),
    let E := fun t : Finset (Fin m) => t.sym2.filter (fun e => ¬ e.IsDiag)
    G.CliqueFree 4 → (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) →
    (∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card) →
    (∃ A ⊂ T, A.Nonempty ∧ (A.biUnion E).card = A.card + 1) →
    ∀ M : ↥T ≃ ↥(T.biUnion E), (∀ t : ↥T, (M t).val ∈ E t.val) →
      ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ → ↥T,
        Set.InjOn p (Set.Iio (2 * k)) ∧ p (2 * k) = p 0 ∧
        ∀ i < 2 * k, (M (p (i + 1))).val ∈ E (p i).val

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ m G T four
  let E := fun t : Finset (Fin m) => t.sym2.filter (fun e => ¬ e.IsDiag)
  change (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) →
    ∃ c : Sym2 (Fin m) → Bool, ∀ t ∈ T,
      (∃ e ∈ E t, c e = true) ∧ (∃ e ∈ E t, c e = false)
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro htri hreg
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨fun _ => false, by simp⟩
    have hthree : ∀ t ∈ T, (E t).card = 3 := fun t ht => three_edges (htri t ht)
    by_cases hsplit : ∃ A ⊂ T, A.Nonempty ∧ (A.biUnion E).card ≤ A.card
    · obtain ⟨A, hA, hAn, hAc⟩ := hsplit
      let D := T \ A
      have hDT : D ⊂ T := by
        obtain ⟨a, ha⟩ := hAn
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq => ?_⟩
        have haD : a ∈ D := by simpa only [heq] using hA.subset ha
        exact (mem_sdiff.mp haD).2 ha
      have hAr := (incidence_bounds A E (fun t ht => hthree t (hA.subset ht))
        (occurrence_le E hA.subset hreg)).2 hAc
      have same (e : Sym2 (Fin m)) (he : e ∈ A.biUnion E) :
          A.filter (fun t => e ∈ E t) = T.filter (fun t => e ∈ E t) := by
        obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
        have heT : e ∈ T.biUnion E := mem_biUnion.mpr ⟨t, hA.subset ht, het⟩
        have hsub : A.filter (fun t => e ∈ E t) ⊆ T.filter (fun t => e ∈ E t) := by
          intro u hu
          exact mem_filter.mpr ⟨hA.subset (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
        by_contra hne
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        rw [hAr e he, hreg e heT] at hlt
        omega
      have separate (t : Finset (Fin m)) (ht : t ∈ D) (e : Sym2 (Fin m))
          (he : e ∈ E t) : e ∉ A.biUnion E := by
        intro heA
        have htA : t ∈ A.filter (fun u => e ∈ E u) := by
          rw [same e heA]
          exact mem_filter.mpr ⟨hDT.subset ht, he⟩
        exact (mem_sdiff.mp ht).2 (mem_filter.mp htA).1
      have hDr : ∀ e ∈ D.biUnion E, (D.filter (fun t => e ∈ E t)).card = 3 := by
        intro e he
        obtain ⟨u, hu, heu⟩ := mem_biUnion.mp he
        have hfilter : D.filter (fun t => e ∈ E t) = T.filter (fun t => e ∈ E t) := by
          ext t
          simp only [D, mem_filter, mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · intro h
            refine ⟨⟨h.1, fun ht => ?_⟩, h.2⟩
            exact separate u hu e heu (mem_biUnion.mpr ⟨t, ht, h.2⟩)
        rw [hfilter]
        exact hreg e (mem_biUnion.mpr ⟨u, hDT.subset hu, heu⟩)
      obtain ⟨cA, hcA⟩ := ih A hA (fun t ht => htri t (hA.subset ht)) hAr
      obtain ⟨cD, hcD⟩ := ih D hDT (fun t ht => htri t (hDT.subset ht)) hDr
      let color (e : Sym2 (Fin m)) := if e ∈ A.biUnion E then cA e else cD e
      refine ⟨color, ?_⟩
      intro t ht
      by_cases htA : t ∈ A
      · obtain ⟨⟨e, he, hce⟩, ⟨f, hf, hcf⟩⟩ := hcA t htA
        exact ⟨⟨e, he, by simpa only [color, if_pos (mem_biUnion.mpr ⟨t, htA, he⟩)]
          using hce⟩, ⟨f, hf, by simpa only [color, if_pos (mem_biUnion.mpr ⟨t, htA, hf⟩)]
          using hcf⟩⟩
      · have htD : t ∈ D := mem_sdiff.mpr ⟨ht, htA⟩
        obtain ⟨⟨e, he, hce⟩, ⟨f, hf, hcf⟩⟩ := hcD t htD
        exact ⟨⟨e, he, by simpa only [color, if_neg (separate t htD e he)] using hce⟩,
          ⟨f, hf, by simpa only [color, if_neg (separate t htD f hf)] using hcf⟩⟩
    · have hstrict (A : Finset (Finset (Fin m))) (hA : A ⊂ T) (hne : A.Nonempty) :
          A.card < (A.biUnion E).card :=
        lt_of_not_ge (fun h => hsplit ⟨A, hA, hne, h⟩)
      obtain ⟨M, hM⟩ := perfect_matching T E hthree hreg
      have hcycle : ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ → ↥T,
          Set.InjOn p (Set.Iio (2 * k)) ∧ p (2 * k) = p 0 ∧
          ∀ i < 2 * k, (M (p (i + 1))).val ∈ E (p i).val := by
        by_cases hwide : ∀ A ⊂ T, A.Nonempty → A.card + 2 ≤ (A.biUnion E).card
        · exact h₁ m G T hT four htri hreg hwide M hM
        · have hnear : ∃ A ⊂ T, A.Nonempty ∧ (A.biUnion E).card = A.card + 1 := by
            by_contra hn
            apply hwide
            intro A hA hne
            have hlt := hstrict A hA hne
            have hneq : (A.biUnion E).card ≠ A.card + 1 :=
              fun he => hn ⟨A, hA, hne, he⟩
            omega
          exact h₂ m G T four htri hreg hstrict hnear M hM
      obtain ⟨k, hk, p, hp, hend, hstep⟩ := hcycle
      exact color_of_cycle T E hstrict M hM k hk p hp hend hstep

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2
