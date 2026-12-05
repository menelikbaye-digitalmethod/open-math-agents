import OMAStatements.S_mo_108265
import Mathlib

open Finset Filter
open scoped BigOperators Topology

namespace OMA.P_mo_108265

open OMA.S_mo_108265

/-! ### 1. Basic lattice properties and Bernoulli product probability algebra -/

abbrev Edge (d L : ℕ) := Sym2 (Vertex d L)

noncomputable def bonds (d L : ℕ) : Finset (Edge d L) := by
  classical exact (lattice d L).edgeFinset

def graphOf {d L : ℕ} (s : Finset (Edge d L)) : SimpleGraph (Vertex d L) :=
  SimpleGraph.fromEdgeSet (s : Set (Edge d L))

lemma not_isDiag_of_mem_bonds {d L : ℕ} {e : Edge d L} (he : e ∈ bonds d L) : ¬ e.IsDiag := by
  classical
  have hmem : e ∈ (lattice d L).edgeSet := by
    simpa [bonds] using he
  exact (lattice d L).not_isDiag_of_mem_edgeSet hmem

lemma edgeSet_graphOf {d L : ℕ} {s : Finset (Edge d L)} (hs : s ⊆ bonds d L) :
    (graphOf s).edgeSet = (s : Set (Edge d L)) := by
  unfold graphOf
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
  intro he
  exact not_isDiag_of_mem_bonds (hs he)

lemma graphOf_le_lattice {d L : ℕ} {s : Finset (Edge d L)} (hs : s ⊆ bonds d L) :
    graphOf s ≤ lattice d L := by
  classical
  intro u v huv
  have hmem : s(u, v) ∈ (graphOf s).edgeSet := huv
  rw [edgeSet_graphOf hs] at hmem
  have hmem' : s(u, v) ∈ bonds d L := hs hmem
  simpa [bonds] using hmem'

noncomputable def subWeight {α : Type*} [DecidableEq α] (W : Finset α) (p : ℝ) (s : Finset α) : ℝ :=
  p ^ s.card * (1 - p) ^ (W.card - s.card)

lemma subWeight_nonneg {α : Type*} [DecidableEq α] (W : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset α) :
    0 ≤ subWeight W p s := by
  unfold subWeight
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma sum_subWeight {α : Type*} [DecidableEq α] (W : Finset α) (p : ℝ) :
    ∑ s ∈ W.powerset, subWeight W p s = 1 := by
  induction W using Finset.induction_on with
  | empty => simp [subWeight]
  | @insert a W ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint W.powerset (W.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (W.powerset : Set (Finset α)) := by
      intro s1 hs1 s2 hs2 heq
      have h1 : a ∉ s1 := fun h => ha (Finset.mem_powerset.mp hs1 h)
      have h2 : a ∉ s2 := fun h => ha (Finset.mem_powerset.mp hs2 h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have h1 : ∑ s ∈ W.powerset, subWeight (insert a W) p s =
        (1 - p) * ∑ s ∈ W.powerset, subWeight W p s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hle : s.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp hs)
      unfold subWeight
      rw [Finset.card_insert_of_notMem ha]
      have hsub : W.card + 1 - s.card = (W.card - s.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have h2 : ∑ s ∈ W.powerset, subWeight (insert a W) p (insert a s) =
        p * ∑ s ∈ W.powerset, subWeight W p s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      unfold subWeight
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has]
      have hsub : W.card + 1 - (s.card + 1) = W.card - s.card := by omega
      rw [hsub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

lemma sum_subWeight_union {α : Type*} [DecidableEq α] {W₁ W₂ : Finset α}
    (hdisj : Disjoint W₁ W₂) (p : ℝ) (f₁ f₂ : Finset α → ℝ)
    (hf₁ : ∀ s₁ ⊆ W₁, ∀ s₂ ⊆ W₂, f₁ (s₁ ∪ s₂) = f₁ s₁)
    (hf₂ : ∀ s₁ ⊆ W₁, ∀ s₂ ⊆ W₂, f₂ (s₁ ∪ s₂) = f₂ s₂) :
    (∑ s ∈ (W₁ ∪ W₂).powerset, f₁ s * f₂ s * subWeight (W₁ ∪ W₂) p s) =
    (∑ s₁ ∈ W₁.powerset, f₁ s₁ * subWeight W₁ p s₁) *
    (∑ s₂ ∈ W₂.powerset, f₂ s₂ * subWeight W₂ p s₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 ∪ x.2) (fun s => (s ∩ W₁, s ∩ W₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s₁, s₂⟩ hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · intro s hs
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨s₁, s₂⟩ hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    have hs1 := Finset.mem_powerset.mp h1
    have hs2 := Finset.mem_powerset.mp h2
    have hd1 : Disjoint s₂ W₁ := Disjoint.mono_left hs2 hdisj.symm
    have hd2 : Disjoint s₁ W₂ := Disjoint.mono_left hs1 hdisj
    apply Prod.ext
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs1,
        Finset.disjoint_iff_inter_eq_empty.mp hd1, Finset.union_empty]
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs2,
        Finset.disjoint_iff_inter_eq_empty.mp hd2, Finset.empty_union]
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  · rintro ⟨s₁, s₂⟩ hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    have hs1 := Finset.mem_powerset.mp h1
    have hs2 := Finset.mem_powerset.mp h2
    have hds : Disjoint s₁ s₂ := Disjoint.mono hs1 hs2 hdisj
    rw [hf₁ s₁ hs1 s₂ hs2, hf₂ s₁ hs1 s₂ hs2]
    unfold subWeight
    rw [Finset.card_union_of_disjoint hds, Finset.card_union_of_disjoint hdisj]
    have hle1 : s₁.card ≤ W₁.card := Finset.card_le_card hs1
    have hle2 : s₂.card ≤ W₂.card := Finset.card_le_card hs2
    have hsub : W₁.card + W₂.card - (s₁.card + s₂.card) =
        (W₁.card - s₁.card) + (W₂.card - s₂.card) := by omega
    rw [hsub, pow_add, pow_add]
    ring

lemma eventProbability_eq_sum {d L : ℕ} (p : ℝ) (E : SimpleGraph (Vertex d L) → Prop) :
    eventProbability d L p E =
      letI := Classical.decPred E
      ∑ s ∈ (bonds d L).powerset, if E (graphOf s) then subWeight (bonds d L) p s else 0 := by
  classical
  rfl

lemma eventProbability_nonneg {d L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : SimpleGraph (Vertex d L) → Prop) :
    0 ≤ eventProbability d L p E := by
  classical
  rw [eventProbability_eq_sum]
  exact Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact subWeight_nonneg _ hp0 hp1 s
    · exact le_rfl

lemma eventProbability_le_one {d L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : SimpleGraph (Vertex d L) → Prop) :
    eventProbability d L p E ≤ 1 := by
  classical
  rw [eventProbability_eq_sum, ← sum_subWeight (bonds d L) p]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs
  · exact le_rfl
  · exact subWeight_nonneg _ hp0 hp1 s

lemma eventProbability_mono {d L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : SimpleGraph (Vertex d L) → Prop} (h : ∀ G, G ≤ lattice d L → E₁ G → E₂ G) :
    eventProbability d L p E₁ ≤ eventProbability d L p E₂ := by
  classical
  rw [eventProbability_eq_sum, eventProbability_eq_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hle : graphOf s ≤ lattice d L := graphOf_le_lattice (Finset.mem_powerset.mp hs)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h _ hle h1) h2
  · exact subWeight_nonneg _ hp0 hp1 s
  · exact le_rfl

lemma eventProbability_compl {d L : ℕ} (p : ℝ) (E : SimpleGraph (Vertex d L) → Prop) :
    eventProbability d L p (fun G => ¬ E G) = 1 - eventProbability d L p E := by
  classical
  rw [eventProbability_eq_sum, eventProbability_eq_sum, ← sum_subWeight (bonds d L) p]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : E (graphOf s) <;> simp [h]

lemma eventProbability_or_le {d L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : SimpleGraph (Vertex d L) → Prop) :
    eventProbability d L p (fun G => E₁ G ∨ E₂ G) ≤
      eventProbability d L p E₁ + eventProbability d L p E₂ := by
  classical
  rw [eventProbability_eq_sum, eventProbability_eq_sum, eventProbability_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hw := subWeight_nonneg (bonds d L) hp0 hp1 s
  by_cases h1 : E₁ (graphOf s) <;> by_cases h2 : E₂ (graphOf s) <;> simp [h1, h2, hw]

lemma eventProbability_exists_le {α : Type*} {d L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset α) (E : α → SimpleGraph (Vertex d L) → Prop) :
    eventProbability d L p (fun G => ∃ i ∈ I, E i G) ≤
      ∑ i ∈ I, eventProbability d L p (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, eventProbability_eq_sum]
    simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have hle : eventProbability d L p (fun G => ∃ i ∈ insert a I, E i G) ≤
        eventProbability d L p (fun G => E a G ∨ ∃ i ∈ I, E i G) := by
      refine eventProbability_mono hp0 hp1 fun G _ h => ?_
      rcases h with ⟨i, hi, hEi⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hEi
      · exact Or.inr ⟨i, hi', hEi⟩
    linarith [eventProbability_or_le hp0 hp1 (E a) (fun G => ∃ i ∈ I, E i G)]

/-- Exact product formula for independent avoiding events on pairwise-disjoint bond blocks. -/
lemma sum_subWeight_avoid_blocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : ℝ) (I : Finset α) (A B : α → Finset β) :
    ∀ (W : Finset β),
      (∀ i ∈ I, A i ⊆ W ∧ B i ⊆ W ∧ Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) →
      (∑ s ∈ W.powerset,
        (if ∀ i ∈ I, ¬ (A i ⊆ s ∧ Disjoint (B i) s) then (1 : ℝ) else 0) * subWeight W p s) =
      ∏ i ∈ I, (1 - p ^ (A i).card * (1 - p) ^ (B i).card) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro W _ _
    simp [sum_subWeight]
  | @insert a I ha ih =>
    intro W hsub hdisj
    let Ua := A a ∪ B a
    let W' := W \ Ua
    have hUa_sub : Ua ⊆ W :=
      Finset.union_subset (hsub a (Finset.mem_insert_self a I)).1
        (hsub a (Finset.mem_insert_self a I)).2.1
    have hW_eq : W = Ua ∪ W' := (Finset.union_sdiff_of_subset hUa_sub).symm
    have hdisj_U : Disjoint Ua W' := Finset.disjoint_sdiff
    have hsub' : ∀ i ∈ I, A i ⊆ W' ∧ B i ⊆ W' ∧ Disjoint (A i) (B i) := by
      intro i hi
      have hhi := hsub i (Finset.mem_insert_of_mem hi)
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hd := hdisj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a I) hne
      refine ⟨?_, ?_, hhi.2.2⟩
      · exact Finset.subset_sdiff.mpr ⟨hhi.1, Disjoint.mono_left Finset.subset_union_left hd⟩
      · exact Finset.subset_sdiff.mpr ⟨hhi.2.1, Disjoint.mono_left Finset.subset_union_right hd⟩
    have hdisj' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j) :=
      fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    let f₁ : Finset β → ℝ := fun s => if ¬ (A a ⊆ s ∧ Disjoint (B a) s) then 1 else 0
    let f₂ : Finset β → ℝ := fun s => if ∀ i ∈ I, ¬ (A i ⊆ s ∧ Disjoint (B i) s) then 1 else 0
    have hsplit : ∀ s ∈ W.powerset,
        (if ∀ i ∈ insert a I, ¬ (A i ⊆ s ∧ Disjoint (B i) s) then (1 : ℝ) else 0) =
        f₁ s * f₂ s := by
      intro s _
      dsimp only [f₁, f₂]
      by_cases h1 : ¬ (A a ⊆ s ∧ Disjoint (B a) s) <;>
        by_cases h2 : ∀ i ∈ I, ¬ (A i ⊆ s ∧ Disjoint (B i) s)
      · rw [if_pos (by intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'; exact h1; exact h2 i hi'),
          if_pos h1, if_pos h2, mul_one]
      · rw [if_neg (fun h => h2 fun i hi => h i (Finset.mem_insert_of_mem hi)),
          if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg (fun h => h1 (h a (Finset.mem_insert_self a I))),
          if_neg h1, if_pos h2, zero_mul]
      · rw [if_neg (fun h => h1 (h a (Finset.mem_insert_self a I))),
          if_neg h1, if_neg h2, zero_mul]
    have hsum_eq : (∑ s ∈ W.powerset,
        (if ∀ i ∈ insert a I, ¬ (A i ⊆ s ∧ Disjoint (B i) s) then (1 : ℝ) else 0) * subWeight W p s) =
        ∑ s ∈ (Ua ∪ W').powerset, f₁ s * f₂ s * subWeight (Ua ∪ W') p s := by
      rw [← hW_eq]
      exact Finset.sum_congr rfl fun s hs => by rw [hsplit s hs]
    rw [hsum_eq, sum_subWeight_union hdisj_U p f₁ f₂]
    · rw [ih W' hsub' hdisj', Finset.prod_insert ha]
      congr 1
      -- Compute ∑ s₁ ∈ Ua.powerset, f₁ s₁ * subWeight Ua p s₁ = 1 - p^|A a| * (1-p)^|B a|
      have hUa_card : Ua.card = (A a).card + (B a).card :=
        Finset.card_union_of_disjoint (hsub a (Finset.mem_insert_self a I)).2.2
      have huniq : ∀ s₁ ∈ Ua.powerset, (A a ⊆ s₁ ∧ Disjoint (B a) s₁) ↔ s₁ = A a := by
        intro s₁ hs₁
        have hs₁_sub : s₁ ⊆ A a ∪ B a := Finset.mem_powerset.mp hs₁
        constructor
        · rintro ⟨hAs, hBs⟩
          refine Finset.Subset.antisymm ?_ hAs
          intro x hx
          rcases Finset.mem_union.mp (hs₁_sub hx) with hxA | hxB
          · exact hxA
          · exact absurd hx (Finset.disjoint_left.mp hBs hxB)
        · rintro rfl
          exact ⟨Finset.Subset.refl _, (hsub a (Finset.mem_insert_self a I)).2.2.symm⟩
      have hcomp : (∑ s₁ ∈ Ua.powerset, f₁ s₁ * subWeight Ua p s₁) =
          (∑ s₁ ∈ Ua.powerset, subWeight Ua p s₁) -
          (∑ s₁ ∈ Ua.powerset, if s₁ = A a then subWeight Ua p s₁ else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        dsimp only [f₁]
        by_cases h : s₁ = A a
        · have h' : A a ⊆ s₁ ∧ Disjoint (B a) s₁ := (huniq s₁ hs₁).mpr h
          rw [if_neg (not_not.mpr h'), if_pos h]; ring
        · have h' : ¬ (A a ⊆ s₁ ∧ Disjoint (B a) s₁) := fun hh => h ((huniq s₁ hs₁).mp hh)
          rw [if_pos h', if_neg h]; ring
      rw [hcomp, sum_subWeight Ua p, Finset.sum_ite_eq' Ua.powerset (A a)]
      have hAa_mem : A a ∈ Ua.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
      rw [if_pos hAa_mem]
      unfold subWeight
      rw [hUa_card, Nat.add_sub_cancel_left]
    · intro s₁ hs₁ s₂ hs₂
      dsimp only [f₁]
      have hdA : Disjoint (A a) s₂ :=
        Disjoint.mono Finset.subset_union_left hs₂ hdisj_U
      have hdB : Disjoint (B a) s₂ :=
        Disjoint.mono Finset.subset_union_right hs₂ hdisj_U
      have hiff : (A a ⊆ s₁ ∪ s₂ ∧ Disjoint (B a) (s₁ ∪ s₂)) ↔
          (A a ⊆ s₁ ∧ Disjoint (B a) s₁) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, Finset.disjoint_union_right.mp h2 |>.1⟩
          rcases Finset.mem_union.mp (h1 hx) with h | h
          · exact h
          · exact absurd h (Finset.disjoint_left.mp hdA hx)
        · rintro ⟨h1, h2⟩
          exact ⟨Finset.Subset.trans h1 Finset.subset_union_left,
            Finset.disjoint_union_right.mpr ⟨h2, hdB⟩⟩
      by_cases h : A a ⊆ s₁ ∧ Disjoint (B a) s₁
      · rw [if_neg (not_not.mpr (hiff.mpr h)), if_neg (not_not.mpr h)]
      · rw [if_pos (fun hh => h (hiff.mp hh)), if_pos h]
    · intro s₁ hs₁ s₂ hs₂
      dsimp only [f₂]
      have hiff : (∀ i ∈ I, ¬ (A i ⊆ s₁ ∪ s₂ ∧ Disjoint (B i) (s₁ ∪ s₂))) ↔
          (∀ i ∈ I, ¬ (A i ⊆ s₂ ∧ Disjoint (B i) s₂)) := by
        refine forall₂_congr fun i hi => not_congr ?_
        have hhi := hsub' i hi
        have hdA : Disjoint (A i) s₁ := Disjoint.mono hhi.1 hs₁ hdisj_U.symm
        have hdB : Disjoint (B i) s₁ := Disjoint.mono hhi.2.1 hs₁ hdisj_U.symm
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, Finset.disjoint_union_right.mp h2 |>.2⟩
          rcases Finset.mem_union.mp (h1 hx) with h | h
          · exact absurd h (Finset.disjoint_left.mp hdA hx)
          · exact h
        · rintro ⟨h1, h2⟩
          exact ⟨Finset.Subset.trans h1 Finset.subset_union_right,
            Finset.disjoint_union_right.mpr ⟨hdB, h2⟩⟩
      by_cases h : ∀ i ∈ I, ¬ (A i ⊆ s₂ ∧ Disjoint (B i) s₂)
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

lemma eventProbability_cylinder {d L : ℕ} (p : ℝ) {A B : Finset (Edge d L)}
    (hA : A ⊆ bonds d L) (hB : B ⊆ bonds d L) (hdisj : Disjoint A B) :
    eventProbability d L p (fun G => (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)) =
      p ^ A.card * (1 - p) ^ B.card := by
  classical
  have h1 := sum_subWeight_avoid_blocks p ({()} : Finset Unit) (fun _ => A) (fun _ => B)
    (bonds d L) (by intro _ _; exact ⟨hA, hB, hdisj⟩)
    (by intro i _ j _ hne; exact absurd (Subsingleton.elim i j) hne)
  simp only [Finset.mem_singleton, forall_const, Finset.prod_singleton] at h1
  have hcompl := eventProbability_compl p
    (fun G => (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet))
  have hlhs : eventProbability d L p (fun G => ¬ ((∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet))) =
      1 - p ^ A.card * (1 - p) ^ B.card := by
    rw [eventProbability_eq_sum, ← h1]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsub := Finset.mem_powerset.mp hs
    have hedge := edgeSet_graphOf hsub
    have hiff : ((∀ e ∈ A, e ∈ (graphOf s).edgeSet) ∧ (∀ e ∈ B, e ∉ (graphOf s).edgeSet)) ↔
        (A ⊆ s ∧ Disjoint B s) := by
      rw [hedge]
      simp only [Finset.mem_coe, Finset.subset_iff, Finset.disjoint_left]
    by_cases h : A ⊆ s ∧ Disjoint B s
    · rw [if_neg (not_not.mpr (hiff.mpr h)), if_neg (not_not.mpr h), zero_mul]
    · rw [if_pos (fun hh => h (hiff.mp hh)), if_pos h, one_mul]
  linarith

lemma eventProbability_open_set {d L : ℕ} (p : ℝ) {A : Finset (Edge d L)}
    (hA : A ⊆ bonds d L) :
    eventProbability d L p (fun G => ∀ e ∈ A, e ∈ G.edgeSet) = p ^ A.card := by
  have h := eventProbability_cylinder p hA (Finset.empty_subset _) (Finset.disjoint_empty_right A)
  simpa using h

lemma eventProbability_closed_set {d L : ℕ} (p : ℝ) {B : Finset (Edge d L)}
    (hB : B ⊆ bonds d L) :
    eventProbability d L p (fun G => ∀ e ∈ B, e ∉ G.edgeSet) = (1 - p) ^ B.card := by
  have h := eventProbability_cylinder p (Finset.empty_subset _) hB (Finset.disjoint_empty_left B)
  simpa using h

lemma one_sub_eventProbability_exists_blocks_le {α : Type*} [DecidableEq α] {d L : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset α) (A B : α → Finset (Edge d L))
    (hsub : ∀ i ∈ I, A i ⊆ bonds d L ∧ B i ⊆ bonds d L ∧ Disjoint (A i) (B i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {E : SimpleGraph (Vertex d L) → Prop}
    (hE : ∀ i ∈ I, ∀ G, G ≤ lattice d L →
      ((∀ e ∈ A i, e ∈ G.edgeSet) ∧ (∀ e ∈ B i, e ∉ G.edgeSet)) → E G)
    {q : ℝ} (hq : ∀ i ∈ I, q ≤ p ^ (A i).card * (1 - p) ^ (B i).card) :
    1 - eventProbability d L p E ≤ Real.exp (- (I.card : ℝ) * q) := by
  classical
  have havoid : 1 - eventProbability d L p E ≤
      eventProbability d L p (fun G => ∀ i ∈ I,
        ¬ ((∀ e ∈ A i, e ∈ G.edgeSet) ∧ (∀ e ∈ B i, e ∉ G.edgeSet))) := by
    rw [← eventProbability_compl]
    refine eventProbability_mono hp0 hp1 fun G hG hnotE i hi hhit => hnotE (hE i hi G hG hhit)
  have hprod : eventProbability d L p (fun G => ∀ i ∈ I,
      ¬ ((∀ e ∈ A i, e ∈ G.edgeSet) ∧ (∀ e ∈ B i, e ∉ G.edgeSet))) =
      ∏ i ∈ I, (1 - p ^ (A i).card * (1 - p) ^ (B i).card) := by
    rw [eventProbability_eq_sum, ← sum_subWeight_avoid_blocks p I A B (bonds d L) hsub hdisj]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hedge := edgeSet_graphOf (Finset.mem_powerset.mp hs)
    have hiff : (∀ i ∈ I, ¬ ((∀ e ∈ A i, e ∈ (graphOf s).edgeSet) ∧
        (∀ e ∈ B i, e ∉ (graphOf s).edgeSet))) ↔
        (∀ i ∈ I, ¬ (A i ⊆ s ∧ Disjoint (B i) s)) := by
      refine forall₂_congr fun i _ => not_congr ?_
      rw [hedge]
      simp only [Finset.mem_coe, Finset.subset_iff, Finset.disjoint_left]
    by_cases h : ∀ i ∈ I, ¬ (A i ⊆ s ∧ Disjoint (B i) s)
    · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
    · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h, zero_mul]
  have hprod_le : ∏ i ∈ I, (1 - p ^ (A i).card * (1 - p) ^ (B i).card) ≤
      ∏ _i ∈ I, Real.exp (-q) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro i _
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hle1 : p ^ (A i).card ≤ 1 := pow_le_one₀ hp0 hp1
      have hle2 : (1 - p) ^ (B i).card ≤ 1 := pow_le_one₀ h1p (by linarith)
      have hnn1 : 0 ≤ p ^ (A i).card := pow_nonneg hp0 _
      have hnn2 : 0 ≤ (1 - p) ^ (B i).card := pow_nonneg h1p _
      have hmul : p ^ (A i).card * (1 - p) ^ (B i).card ≤ 1 * 1 :=
        mul_le_mul hle1 hle2 hnn2 zero_le_one
      linarith
    · intro i hi
      calc 1 - p ^ (A i).card * (1 - p) ^ (B i).card
          ≤ 1 - q := by linarith [hq i hi]
        _ = -q + 1 := by ring
        _ ≤ Real.exp (-q) := Real.add_one_le_exp (-q)
  rw [Finset.prod_const, ← Real.exp_nat_mul] at hprod_le
  have hexp_eq : Real.exp ((I.card : ℝ) * (-q)) = Real.exp (-(I.card : ℝ) * q) := by ring_nf
  linarith

/-! ### 2. Isolated witness blocks and all 7 supercritical (`→ 1`) limits -/

/-- Closed boundary/non-witness bonds incident to vertex set `V` outside open edge set `A`. -/
noncomputable def closedAround {d L : ℕ} (V : Finset (Vertex d L)) (A : Finset (Edge d L)) :
    Finset (Edge d L) := by
  classical
  exact (bonds d L).filter (fun e => (∃ x ∈ V, x ∈ e) ∧ e ∉ A)

lemma isolated_witness_component {d L : ℕ} {G : SimpleGraph (Vertex d L)} (hG : G ≤ lattice d L)
    {V : Finset (Vertex d L)} {A : Finset (Edge d L)}
    (hA_sub : A ⊆ bonds d L)
    (hA_in : ∀ e ∈ A, ∀ x ∈ e, x ∈ V)
    (hA_conn : ∀ u ∈ V, ∀ w ∈ V, (graphOf A).Reachable u w)
    (hopen : ∀ e ∈ A, e ∈ G.edgeSet)
    (hclosed : ∀ e ∈ closedAround V A, e ∉ G.edgeSet)
    {v₀ : Vertex d L} (hv₀ : v₀ ∈ V) :
    component G v₀ = V ∧
      letI := Classical.decRel G.Adj
      (G.induce (V : Set (Vertex d L))).edgeFinset.card = A.card := by
  classical
  have hcomp : component G v₀ = V := by
    ext x
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hreach
      obtain ⟨w⟩ := hreach
      -- Walk in G starting at v₀ ∈ V cannot leave V because every lattice edge leaving V is in closedAround V A
      have hstay : ∀ {a b : Vertex d L} (p : G.Walk a b), a ∈ V → b ∈ V := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          apply ih
          by_contra hb
          have hlat : (lattice d L).Adj a b := hG hab
          have he_mem : s(a, b) ∈ bonds d L := by simpa [bonds] using hlat
          have he_notA : s(a, b) ∉ A := fun hA => hb (hA_in _ hA b (by simp))
          have he_cl : s(a, b) ∈ closedAround V A :=
            Finset.mem_filter.mpr ⟨he_mem, ⟨a, ha, by simp⟩, he_notA⟩
          exact hclosed _ he_cl hab
      exact hstay w hv₀
    · intro hx
      have hAG : graphOf A ≤ G := by
        intro a b hab
        have hmem : s(a, b) ∈ (graphOf A).edgeSet := hab
        rw [edgeSet_graphOf hA_sub] at hmem
        exact hopen _ hmem
      exact (hA_conn v₀ hv₀ x hx).map (SimpleGraph.Hom.ofLE hAG)
  refine ⟨hcomp, ?_⟩
  -- Map (G.induce V).edgeFinset bijectively onto A via Sym2.map Subtype.val
  let ι : Sym2 {x : Vertex d L // x ∈ V} → Edge d L := Sym2.map Subtype.val
  have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
  have himg : (G.induce (V : Set (Vertex d L))).edgeFinset.image ι = A := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      rcases e' with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hab : G.Adj a b := he'
      have hlat : (lattice d L).Adj a b := hG hab
      have hbond : s(a, b) ∈ bonds d L := by simpa [bonds] using hlat
      by_contra hnotA
      exact hclosed s(a, b) (Finset.mem_filter.mpr ⟨hbond, ⟨a, ha, by simp⟩, hnotA⟩) hab
    · intro heA
      rcases e with ⟨a, b⟩
      have ha : a ∈ V := hA_in _ heA a (by simp)
      have hb : b ∈ V := hA_in _ heA b (by simp)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      exact hopen _ heA
  rw [← himg, Finset.card_image_of_injective _ hι_inj]

lemma card_closedAround_of_interior {d L : ℕ} (_hd : 0 < d) {V : Finset (Vertex d L)}
    {A : Finset (Edge d L)}
    (hint : ∀ v ∈ V, ∀ i : Fin d, 1 ≤ (v i).val ∧ (v i).val + 1 < L)
    (hA_sub : A ⊆ bonds d L)
    (hA_in : ∀ e ∈ A, ∀ x ∈ e, x ∈ V)
    (hA_induced : ∀ u ∈ V, ∀ w ∈ V, (lattice d L).Adj u w → s(u, w) ∈ A) :
    (closedAround V A).card = 2 * d * V.card - 2 * A.card := by
  classical
  -- Every vertex v ∈ V has degree 2 * d in lattice d L
  have hdeg_lat : ∀ v ∈ V, (lattice d L).degree v = 2 * d := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let step : Fin d × Bool → Vertex d L := fun ib =>
      fun j => if j = ib.1 then
        if ib.2 then ⟨(v ib.1).val + 1, (hint v hv ib.1).2⟩
        else ⟨(v ib.1).val - 1, by have := (hint v hv ib.1).1; omega⟩
      else v j
    have hstep_inj : Function.Injective step := by
      intro ⟨i1, b1⟩ ⟨i2, b2⟩ h
      have h1 : step (i1, b1) i1 = step (i2, b2) i1 := congrFun h i1
      by_cases hi : i1 = i2
      · subst hi
        simp only [step, ↓reduceIte] at h1
        have hval := congrArg Fin.val h1
        have hge := (hint v hv i1).1
        cases b1 <;> cases b2
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval; omega
        · rfl
      · simp only [step, ↓reduceIte, if_neg hi] at h1
        have hval := congrArg Fin.val h1
        have hge := (hint v hv i1).1
        cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hval <;> omega
    have himg : (Finset.univ : Finset (Fin d × Bool)).image step = (lattice d L).neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨i, b⟩, rfl⟩
        refine ⟨i, ?_, fun j hj => by simp [step, hj]⟩
        cases b <;> simp [step]
        right; have := (hint v hv i).1; omega
      · rintro ⟨i, hi, hrest⟩
        rcases hi with hinc | hdec
        · refine ⟨(i, true), funext fun j => ?_⟩
          by_cases hj : j = i
          · subst hj; apply Fin.ext; simp [step, hinc]
          · simp [step, hj, hrest j hj]
        · refine ⟨(i, false), funext fun j => ?_⟩
          by_cases hj : j = i
          · subst hj; apply Fin.ext; simp [step]; omega
          · simp [step, hj, hrest j hj]
    rw [← himg, Finset.card_image_of_injective _ hstep_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  -- Count directed incidences (v, e) with v ∈ V, e ∈ bonds d L, v ∈ e
  let Inc := (V ×ˢ bonds d L).filter (fun p => p.1 ∈ p.2)
  have hInc1 : Inc.card = 2 * d * V.card := by
    have hsum : Inc.card = ∑ v ∈ V, ((bonds d L).filter (fun e => v ∈ e)).card := by
      dsimp only [Inc]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hrow : ∀ v ∈ V, ((bonds d L).filter (fun e => v ∈ e)).card = 2 * d := fun v hv => by
      rw [← hdeg_lat v hv, ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨by simpa [bonds] using hw, by simp⟩
      · intro w1 _ w2 _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact h
        · rfl
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he_bond, hv_e⟩
        rcases e with ⟨a, b⟩
        have hadj : (lattice d L).Adj a b := by simpa [bonds] using he_bond
        simp only [Sym2.mem_iff] at hv_e
        rcases hv_e with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, Sym2.eq_swap⟩
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
  have hInc2 : Inc.card = 2 * A.card + (closedAround V A).card := by
    have hsum : Inc.card = ∑ e ∈ bonds d L, (V.filter (fun v => v ∈ e)).card := by
      dsimp only [Inc]
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hsplit : ∀ e ∈ bonds d L, (V.filter (fun v => v ∈ e)).card =
        (if e ∈ A then 2 else 0) + (if e ∈ closedAround V A then 1 else 0) := by
      intro e he
      rcases e with ⟨a, b⟩
      have hadj : (lattice d L).Adj a b := by simpa [bonds] using he
      have hab : a ≠ b := (lattice d L).ne_of_adj hadj
      by_cases hA : s(a, b) ∈ A
      · have hnotCl : s(a, b) ∉ closedAround V A := fun h => (Finset.mem_filter.mp h).2.2 hA
        rw [if_pos hA, if_neg hnotCl, add_zero]
        have ha : a ∈ V := hA_in _ hA a (by simp)
        have hb : b ∈ V := hA_in _ hA b (by simp)
        have hEq : V.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact ha; exact hb, h⟩⟩
        rw [hEq, Finset.card_pair hab]
      · rw [if_neg hA, zero_add]
        by_cases hCl : s(a, b) ∈ closedAround V A
        · rw [if_pos hCl]
          rcases (Finset.mem_filter.mp hCl).2.1 with ⟨x, hxV, hxe⟩
          simp only [Sym2.mem_iff] at hxe
          rcases hxe with hxa | hxb
          · have haV : a ∈ V := hxa ▸ hxV
            have hb_not : b ∉ V := fun hbV => hA (hA_induced a haV b hbV hadj)
            have hEq : V.filter (fun v => v ∈ s(a, b)) = {a} := by
              ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              exact ⟨fun h => by rcases h.2 with rfl | rfl; rfl; exact absurd h.1 hb_not,
                fun h => by rw [h]; exact ⟨haV, Or.inl rfl⟩⟩
            rw [hEq, Finset.card_singleton]
          · have hbV : b ∈ V := hxb ▸ hxV
            have ha_not : a ∉ V := fun haV => hA (hA_induced a haV b hbV hadj)
            have hEq : V.filter (fun v => v ∈ s(a, b)) = {b} := by
              ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              exact ⟨fun h => by rcases h.2 with rfl | rfl; exact absurd h.1 ha_not; rfl,
                fun h => by rw [h]; exact ⟨hbV, Or.inr rfl⟩⟩
            rw [hEq, Finset.card_singleton]
        · rw [if_neg hCl]
          have hemp : V.filter (fun v => v ∈ s(a, b)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v hvV hve
            exact hCl (Finset.mem_filter.mpr ⟨he, ⟨v, hvV, hve⟩, hA⟩)
          rw [hemp, Finset.card_empty]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : (∑ e ∈ bonds d L, if e ∈ A then 2 else 0) = 2 * A.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ e ∈ bonds d L, if e ∈ closedAround V A then 1 else 0) = (closedAround V A).card := by
      have hcl_sub : closedAround V A ⊆ bonds d L := Finset.filter_subset _ _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hcl_sub,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, h2]
  omega

/-- Unified `a × b` rectangle witness in coordinates `0, 1` inside block `c` of side `S = max a b + 2`. -/
def rectPt {d L : ℕ} (_hd : 2 ≤ d) (a b : ℕ) (c : Fin d → Fin ((L - 2) / (max a b + 2)))
    (x : Fin a) (y : Fin b) : Vertex d L :=
  fun i =>
    let S := max a b + 2
    let base := S * (c i).val + 1
    have hbase : base + max a b ≤ L - 1 := by
      have hc : (c i).val + 1 ≤ (L - 2) / S := (c i).isLt
      have hmul : S * (c i).val + S ≤ S * ((L - 2) / S) := by
        have h1 : S * ((c i).val + 1) ≤ S * ((L - 2) / S) := Nat.mul_le_mul_left S hc
        have h2 : S * ((c i).val + 1) = S * (c i).val + S := by ring
        omega
      have hdiv : S * ((L - 2) / S) ≤ L - 2 := Nat.mul_div_le (L - 2) S
      dsimp only [base, S] at *
      omega
    if i.val = 0 then ⟨base + x.val, by have := x.isLt; have := le_max_left a b; omega⟩
    else if i.val = 1 then ⟨base + y.val, by have := y.isLt; have := le_max_right a b; omega⟩
    else ⟨base, by omega⟩

lemma rectPt_val_0 {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) (x : Fin a) (y : Fin b) :
    (rectPt hd a b c x y ⟨0, by omega⟩).val = (max a b + 2) * (c ⟨0, by omega⟩).val + 1 + x.val := by
  simp [rectPt]

lemma rectPt_val_1 {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) (x : Fin a) (y : Fin b) :
    (rectPt hd a b c x y ⟨1, by omega⟩).val = (max a b + 2) * (c ⟨1, by omega⟩).val + 1 + y.val := by
  simp [rectPt]

lemma rectPt_val_other {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) (x : Fin a) (y : Fin b)
    (i : Fin d) (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1) :
    (rectPt hd a b c x y i).val = (max a b + 2) * (c i).val + 1 := by
  simp [rectPt, hi0, hi1]

noncomputable def rectV {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) : Finset (Vertex d L) := by
  classical
  exact (Finset.univ : Finset (Fin a × Fin b)).image (fun p => rectPt hd a b c p.1 p.2)

lemma rectPt_mem_rectV {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) (x : Fin a) (y : Fin b) :
    rectPt hd a b c x y ∈ rectV hd a b c := by
  classical
  unfold rectV
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

noncomputable def rectA {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) : Finset (Edge d L) := by
  classical
  exact (bonds d L).filter (fun e => ∀ v ∈ e, v ∈ rectV hd a b c)

lemma rectPt_injective {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) :
    Function.Injective (fun p : Fin a × Fin b => rectPt hd a b c p.1 p.2) := by
  intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  have h0 := congrArg Fin.val (congrFun h ⟨0, by omega⟩)
  have h1 := congrArg Fin.val (congrFun h ⟨1, by omega⟩)
  rw [rectPt_val_0, rectPt_val_0] at h0
  rw [rectPt_val_1, rectPt_val_1] at h1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma card_rectV {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) :
    (rectV hd a b c).card = a * b := by
  classical
  unfold rectV
  rw [Finset.card_image_of_injective _ (rectPt_injective hd a b c), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma rectV_interior {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) :
    ∀ v ∈ rectV hd a b c, ∀ i : Fin d, 1 ≤ (v i).val ∧ (v i).val + 1 < L := by
  classical
  intro v hv i
  rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, _, rfl⟩
  let S := max a b + 2
  have hc : (c i).val + 1 ≤ (L - 2) / S := (c i).isLt
  have hmul : S * (c i).val + S ≤ L - 2 := by
    have h1 : S * ((c i).val + 1) ≤ L - 2 :=
      le_trans (Nat.mul_le_mul_left S hc) (Nat.mul_div_le (L - 2) S)
    have h2 : S * ((c i).val + 1) = S * (c i).val + S := by ring
    omega
  have hL : 2 ≤ L := by
    have : 1 ≤ (L - 2) / S := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hc
    have : S ≤ L - 2 := by
      calc S = S * 1 := (mul_one S).symm
        _ ≤ S * ((L - 2) / S) := Nat.mul_le_mul_left S this
        _ ≤ L - 2 := Nat.mul_div_le (L - 2) S
    dsimp only [S] at this; omega
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, rectPt_val_0]
    rw [hi_eq] at hmul
    have := x.isLt; have := le_max_left a b; dsimp only [S] at hmul; omega
  · by_cases hi1 : i.val = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi_eq, rectPt_val_1]
      rw [hi_eq] at hmul
      have := y.isLt; have := le_max_right a b; dsimp only [S] at hmul; omega
    · rw [rectPt_val_other hd a b c x y i hi0 hi1]
      dsimp only [S] at hmul; omega

lemma rect_adj_iff {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) (x1 x2 : Fin a) (y1 y2 : Fin b) :
    (lattice d L).Adj (rectPt hd a b c x1 y1) (rectPt hd a b c x2 y2) ↔
      (((x1.val + 1 = x2.val ∨ x2.val + 1 = x1.val) ∧ y1 = y2) ∨
       (x1 = x2 ∧ (y1.val + 1 = y2.val ∨ y2.val + 1 = y1.val))) := by
  constructor
  · rintro ⟨i, hi, hrest⟩
    by_cases hi0 : i.val = 0
    · left
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, rectPt_val_0, rectPt_val_0] at hi
      have h10 : (⟨1, by omega⟩ : Fin d) ≠ i := fun h => by
        have hv : (1 : ℕ) = i.val := congrArg Fin.val h; omega
      have h1 := congrArg Fin.val (hrest ⟨1, by omega⟩ h10)
      rw [rectPt_val_1, rectPt_val_1] at h1
      exact ⟨by omega, Fin.ext (by omega)⟩
    · by_cases hi1 : i.val = 1
      · right
        have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq, rectPt_val_1, rectPt_val_1] at hi
        have h01 : (⟨0, by omega⟩ : Fin d) ≠ i := fun h => by
          have hv : (0 : ℕ) = i.val := congrArg Fin.val h; omega
        have h0 := congrArg Fin.val (hrest ⟨0, by omega⟩ h01)
        rw [rectPt_val_0, rectPt_val_0] at h0
        exact ⟨Fin.ext (by omega), by omega⟩
      · exfalso
        rw [rectPt_val_other hd a b c x1 y1 i hi0 hi1,
          rectPt_val_other hd a b c x2 y2 i hi0 hi1] at hi
        omega
  · rintro (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
    · refine ⟨⟨0, by omega⟩, ?_, fun j hj => ?_⟩
      · rw [rectPt_val_0, rectPt_val_0]; omega
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        by_cases hj1 : j.val = 1
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj_eq]; apply Fin.ext; rw [rectPt_val_1, rectPt_val_1]
        · apply Fin.ext
          rw [rectPt_val_other hd a b c _ _ j hj0 hj1, rectPt_val_other hd a b c _ _ j hj0 hj1]
    · refine ⟨⟨1, by omega⟩, ?_, fun j hj => ?_⟩
      · rw [rectPt_val_1, rectPt_val_1]; omega
      · have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]; apply Fin.ext; rw [rectPt_val_0, rectPt_val_0]
        · apply Fin.ext
          rw [rectPt_val_other hd a b c _ _ j hj0 hj1, rectPt_val_other hd a b c _ _ j hj0 hj1]

lemma card_rectA {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) :
    (rectA hd a b c).card = (a - 1) * b + a * (b - 1) := by
  classical
  let Ehoriz : Finset (Edge d L) :=
    ((Finset.univ : Finset (Fin (a - 1) × Fin b))).image (fun p =>
      s(rectPt hd a b c ⟨p.1.val, by omega⟩ p.2, rectPt hd a b c ⟨p.1.val + 1, by omega⟩ p.2))
  let Evert : Finset (Edge d L) :=
    ((Finset.univ : Finset (Fin a × Fin (b - 1)))).image (fun p =>
      s(rectPt hd a b c p.1 ⟨p.2.val, by omega⟩, rectPt hd a b c p.1 ⟨p.2.val + 1, by omega⟩))
  have hEq : rectA hd a b c = Ehoriz ∪ Evert := by
    ext e
    simp only [rectA, Finset.mem_filter, Finset.mem_union, Ehoriz, Evert, Finset.mem_image,
      Finset.mem_univ, true_and]
    rcases e with ⟨u, w⟩
    constructor
    · rintro ⟨hbond, hmem⟩
      have hadj : (lattice d L).Adj u w := by simpa [bonds] using hbond
      rcases Finset.mem_image.mp (hmem u (by simp)) with ⟨⟨x1, y1⟩, _, rfl⟩
      rcases Finset.mem_image.mp (hmem w (by simp)) with ⟨⟨x2, y2⟩, _, rfl⟩
      rw [rect_adj_iff] at hadj
      dsimp only at hadj ⊢
      rcases hadj with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
      · left
        have hx1 := x1.isLt; have hx2 := x2.isLt
        rcases hx with h1 | h2
        · refine ⟨(⟨x1.val, by omega⟩, y1), ?_⟩
          congr 2; exact Fin.ext h1
        · refine ⟨(⟨x2.val, by omega⟩, y1), ?_⟩
          rw [Sym2.eq_swap]; congr 2; exact Fin.ext h2
      · right
        have hy1 := y1.isLt; have hy2 := y2.isLt
        rcases hy with h1 | h2
        · refine ⟨(x1, ⟨y1.val, by omega⟩), ?_⟩
          congr 2; exact Fin.ext h1
        · refine ⟨(x1, ⟨y2.val, by omega⟩), ?_⟩
          rw [Sym2.eq_swap]; congr 2; exact Fin.ext h2
    · rintro (⟨⟨x, y⟩, heq⟩ | ⟨⟨x, y⟩, heq⟩)
      · rw [← heq]
        have hadj : (lattice d L).Adj (rectPt hd a b c ⟨x.val, by omega⟩ y)
            (rectPt hd a b c ⟨x.val + 1, by omega⟩ y) :=
          (rect_adj_iff hd a b c _ _ _ _).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
        refine ⟨by simpa [bonds] using hadj, fun v hv => ?_⟩
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact rectPt_mem_rectV hd a b c _ _
      · rw [← heq]
        have hadj : (lattice d L).Adj (rectPt hd a b c x ⟨y.val, by omega⟩)
            (rectPt hd a b c x ⟨y.val + 1, by omega⟩) :=
          (rect_adj_iff hd a b c _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
        refine ⟨by simpa [bonds] using hadj, fun v hv => ?_⟩
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact rectPt_mem_rectV hd a b c _ _
  have hdisj : Disjoint Ehoriz Evert := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨x1, y1⟩, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨x2, y2⟩, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · have h1' := rectPt_injective hd a b c (a₁ := (⟨x1.val, by omega⟩, y1)) (a₂ := (x2, ⟨y2.val, by omega⟩)) ha1.symm
      have h2' := rectPt_injective hd a b c (a₁ := (⟨x1.val + 1, by omega⟩, y1)) (a₂ := (x2, ⟨y2.val + 1, by omega⟩)) hb1.symm
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1' h2'
      omega
    · have h1' := rectPt_injective hd a b c (a₁ := (⟨x1.val + 1, by omega⟩, y1)) (a₂ := (x2, ⟨y2.val, by omega⟩)) ha1.symm
      have h2' := rectPt_injective hd a b c (a₁ := (⟨x1.val, by omega⟩, y1)) (a₂ := (x2, ⟨y2.val + 1, by omega⟩)) hb1.symm
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1' h2'
      omega
  have hinj1 : Function.Injective (fun p : Fin (a - 1) × Fin b =>
      s(rectPt hd a b c ⟨p.1.val, by omega⟩ p.2, rectPt hd a b c ⟨p.1.val + 1, by omega⟩ p.2)) := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · have h1' := rectPt_injective hd a b c (a₁ := (⟨x1.val, by omega⟩, y1)) (a₂ := (⟨x2.val, by omega⟩, y2)) ha1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1'
      exact Prod.ext (Fin.ext h1'.1) (Fin.ext h1'.2)
    · have h1' := rectPt_injective hd a b c (a₁ := (⟨x1.val, by omega⟩, y1)) (a₂ := (⟨x2.val + 1, by omega⟩, y2)) ha1
      have h2' := rectPt_injective hd a b c (a₁ := (⟨x1.val + 1, by omega⟩, y1)) (a₂ := (⟨x2.val, by omega⟩, y2)) hb1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1' h2'
      omega
  have hinj2 : Function.Injective (fun p : Fin a × Fin (b - 1) =>
      s(rectPt hd a b c p.1 ⟨p.2.val, by omega⟩, rectPt hd a b c p.1 ⟨p.2.val + 1, by omega⟩)) := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · have h1' := rectPt_injective hd a b c (a₁ := (x1, ⟨y1.val, by omega⟩)) (a₂ := (x2, ⟨y2.val, by omega⟩)) ha1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1'
      exact Prod.ext (Fin.ext h1'.1) (Fin.ext h1'.2)
    · have h1' := rectPt_injective hd a b c (a₁ := (x1, ⟨y1.val, by omega⟩)) (a₂ := (x2, ⟨y2.val + 1, by omega⟩)) ha1
      have h2' := rectPt_injective hd a b c (a₁ := (x1, ⟨y1.val + 1, by omega⟩)) (a₂ := (x2, ⟨y2.val, by omega⟩)) hb1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h1' h2'
      omega
  rw [hEq, Finset.card_union_of_disjoint hdisj]
  dsimp only [Ehoriz, Evert]
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

lemma rectA_connected {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (c : Fin d → Fin ((L - 2) / (max a b + 2))) :
    ∀ u ∈ rectV hd a b c, ∀ w ∈ rectV hd a b c, (graphOf (rectA hd a b c)).Reachable u w := by
  classical
  have hsub : rectA hd a b c ⊆ bonds d L := Finset.filter_subset _ _
  have h00 : ∀ (x : ℕ) (hx : x < a) (y : ℕ) (hy : y < b),
      (graphOf (rectA hd a b c)).Reachable
        (rectPt hd a b c ⟨0, by omega⟩ ⟨0, by omega⟩)
        (rectPt hd a b c ⟨x, hx⟩ ⟨y, hy⟩) := by
    intro x hx y hy
    have hx_step : ∀ (r : ℕ) (hr : r < a),
        (graphOf (rectA hd a b c)).Reachable
          (rectPt hd a b c ⟨0, by omega⟩ ⟨0, by omega⟩)
          (rectPt hd a b c ⟨r, hr⟩ ⟨0, by omega⟩) := by
      intro r
      induction r with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ r ih =>
        intro hr
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        have hadj : (lattice d L).Adj (rectPt hd a b c ⟨r, by omega⟩ ⟨0, by omega⟩)
            (rectPt hd a b c ⟨r + 1, hr⟩ ⟨0, by omega⟩) :=
          (rect_adj_iff hd a b c _ _ _ _).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
        have hmem : s(rectPt hd a b c ⟨r, by omega⟩ ⟨0, by omega⟩,
            rectPt hd a b c ⟨r + 1, hr⟩ ⟨0, by omega⟩) ∈ rectA hd a b c := by
          refine Finset.mem_filter.mpr ⟨by simpa [bonds] using hadj, fun v hv => ?_⟩
          simp only [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact rectPt_mem_rectV hd a b c _ _
        have hedge : s(rectPt hd a b c ⟨r, by omega⟩ ⟨0, by omega⟩,
            rectPt hd a b c ⟨r + 1, hr⟩ ⟨0, by omega⟩) ∈ (graphOf (rectA hd a b c)).edgeSet := by
          rw [edgeSet_graphOf hsub]; exact hmem
        exact hedge
    have hy_step : ∀ (r : ℕ) (hr : r < b),
        (graphOf (rectA hd a b c)).Reachable
          (rectPt hd a b c ⟨x, hx⟩ ⟨0, by omega⟩)
          (rectPt hd a b c ⟨x, hx⟩ ⟨r, hr⟩) := by
      intro r
      induction r with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ r ih =>
        intro hr
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        have hadj : (lattice d L).Adj (rectPt hd a b c ⟨x, hx⟩ ⟨r, by omega⟩)
            (rectPt hd a b c ⟨x, hx⟩ ⟨r + 1, hr⟩) :=
          (rect_adj_iff hd a b c _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
        have hmem : s(rectPt hd a b c ⟨x, hx⟩ ⟨r, by omega⟩,
            rectPt hd a b c ⟨x, hx⟩ ⟨r + 1, hr⟩) ∈ rectA hd a b c := by
          refine Finset.mem_filter.mpr ⟨by simpa [bonds] using hadj, fun v hv => ?_⟩
          simp only [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact rectPt_mem_rectV hd a b c _ _
        have hedge : s(rectPt hd a b c ⟨x, hx⟩ ⟨r, by omega⟩,
            rectPt hd a b c ⟨x, hx⟩ ⟨r + 1, hr⟩) ∈ (graphOf (rectA hd a b c)).edgeSet := by
          rw [edgeSet_graphOf hsub]; exact hmem
        exact hedge
    exact (hx_step x hx).trans (hy_step y hy)
  intro u hu w hw
  rcases Finset.mem_image.mp hu with ⟨⟨x1, y1⟩, _, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨⟨x2, y2⟩, _, rfl⟩
  exact (h00 x1.val x1.isLt y1.val y1.isLt).symm.trans (h00 x2.val x2.isLt y2.val y2.isLt)

lemma rect_blocks_disjoint {d L : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    {c1 c2 : Fin d → Fin ((L - 2) / (max a b + 2))} (hne : c1 ≠ c2) :
    Disjoint (rectA hd a b c1 ∪ closedAround (rectV hd a b c1) (rectA hd a b c1))
      (rectA hd a b c2 ∪ closedAround (rectV hd a b c2) (rectA hd a b c2)) := by
  classical
  have hcoord : ∃ i : Fin d, c1 i ≠ c2 i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  have hsep : ∀ u ∈ rectV hd a b c1, ∀ w ∈ rectV hd a b c2,
      (u i).val + 2 < (w i).val ∨ (w i).val + 2 < (u i).val := by
    intro u hu w hw
    rcases Finset.mem_image.mp hu with ⟨⟨x1, y1⟩, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨⟨x2, y2⟩, _, rfl⟩
    let S := max a b + 2
    have hbound : ∀ (c : Fin d → Fin ((L - 2) / S)) (x : Fin a) (y : Fin b),
        S * (c i).val + 1 ≤ (rectPt hd a b c x y i).val ∧
        (rectPt hd a b c x y i).val + 2 ≤ S * ((c i).val + 1) := by
      intro c x y
      have hmul_eq : (max a b + 2) * ((c i).val + 1) = (max a b + 2) * (c i).val + (max a b + 2) := by ring
      dsimp only [S]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, rectPt_val_0]
        rw [hi_eq] at hmul_eq
        have := x.isLt; have := le_max_left a b; omega
      · by_cases hi1 : i.val = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi_eq, rectPt_val_1]
          rw [hi_eq] at hmul_eq
          have := y.isLt; have := le_max_right a b; omega
        · rw [rectPt_val_other hd a b c x y i hi0 hi1, hmul_eq]
          have := x.isLt; have := le_max_left a b; omega
    have hb1 := hbound c1 x1 y1
    have hb2 := hbound c2 x2 y2
    have hlt_or : (c1 i).val < (c2 i).val ∨ (c2 i).val < (c1 i).val :=
      lt_or_gt_of_ne (fun h => hi (Fin.ext h))
    rcases hlt_or with hlt | hgt
    · left
      have hmul : S * ((c1 i).val + 1) ≤ S * (c2 i).val := Nat.mul_le_mul_left S hlt
      dsimp only at *; omega
    · right
      have hmul : S * ((c2 i).val + 1) ≤ S * (c1 i).val := Nat.mul_le_mul_left S hgt
      dsimp only at *; omega
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hex1 : e ∈ bonds d L ∧ ∃ u ∈ rectV hd a b c1, u ∈ e := by
    rcases Finset.mem_union.mp he1 with hA | hCl
    · have hfl := Finset.mem_filter.mp hA
      rcases e with ⟨u, w⟩
      exact ⟨hfl.1, u, hfl.2 u (by simp), by simp⟩
    · have hfl := Finset.mem_filter.mp hCl
      exact ⟨hfl.1, hfl.2.1⟩
  have hex2 : ∃ w ∈ rectV hd a b c2, w ∈ e := by
    rcases Finset.mem_union.mp he2 with hA | hCl
    · have hfl := Finset.mem_filter.mp hA
      rcases e with ⟨u, w⟩
      exact ⟨u, hfl.2 u (by simp), by simp⟩
    · exact (Finset.mem_filter.mp hCl).2.1
  rcases e with ⟨p, q⟩
  have hadj : (lattice d L).Adj p q := by simpa [bonds] using hex1.1
  have hdiff : (p i).val ≤ (q i).val + 1 ∧ (q i).val ≤ (p i).val + 1 := by
    rcases hadj with ⟨j, hj, hrest⟩
    by_cases hij : i = j
    · subst hij; omega
    · have := hrest i hij; rw [this]; omega
  rcases hex1.2 with ⟨u, hu, hue⟩
  rcases hex2 with ⟨w, hw, hwe⟩
  have hsep_uw := hsep u hu w hw
  simp only [Sym2.mem_iff] at hue hwe
  rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl <;> omega

lemma one_sub_occurrence_le_exp_rect {d L : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (k : Kind) (size : ℕ → Prop)
    (hk : k.matches ((a - 1) * b + a * (b - 1) + 1 - a * b))
    (hsize : size (a * b)) :
    1 - eventProbability d L p (occurs k size) ≤
      Real.exp (- (((L - 2) / (max a b + 2) : ℕ) : ℝ) ^ d *
        (p ^ ((a - 1) * b + a * (b - 1)) *
          (1 - p) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))))) := by
  classical
  let S := max a b + 2
  let I : Finset (Fin d → Fin ((L - 2) / S)) := Finset.univ
  have hIcard : (I.card : ℝ) = (((L - 2) / S : ℕ) : ℝ) ^ d := by
    simp [I]
  have hle := one_sub_eventProbability_exists_blocks_le hp0 hp1 I
    (fun c => rectA hd a b c)
    (fun c => closedAround (rectV hd a b c) (rectA hd a b c))
    (fun c _ => ⟨Finset.filter_subset _ _, Finset.filter_subset _ _,
      Finset.disjoint_left.mpr fun e hA hCl => (Finset.mem_filter.mp hCl).2.2 hA⟩)
    (fun c1 _ c2 _ hne => rect_blocks_disjoint hd a b hne)
    (E := occurs k size)
    (fun c _ G hG ⟨hopen, hclosed⟩ => by
      let v₀ := rectPt hd a b c ⟨0, by omega⟩ ⟨0, by omega⟩
      have hv₀ : v₀ ∈ rectV hd a b c := rectPt_mem_rectV hd a b c _ _
      have hA_sub : rectA hd a b c ⊆ bonds d L := Finset.filter_subset _ _
      have hA_in : ∀ e ∈ rectA hd a b c, ∀ x ∈ e, x ∈ rectV hd a b c :=
        fun e he => (Finset.mem_filter.mp he).2
      have hiso := isolated_witness_component hG hA_sub hA_in (rectA_connected hd a b ha hb c)
        hopen hclosed hv₀
      refine ⟨v₀, ?_, ?_⟩
      · unfold rank
        rw [hiso.1]
        have hedge : (G.induce (rectV hd a b c : Set (Vertex d L))).edgeFinset.card =
            (rectA hd a b c).card := hiso.2
        rw [hedge, card_rectA hd a b ha hb c, card_rectV hd a b c]
        exact hk
      · rw [hiso.1, card_rectV hd a b c]
        exact hsize)
    (q := p ^ ((a - 1) * b + a * (b - 1)) *
      (1 - p) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))))
    (fun c _ => by
      have hA_sub : rectA hd a b c ⊆ bonds d L := Finset.filter_subset _ _
      have hA_in : ∀ e ∈ rectA hd a b c, ∀ x ∈ e, x ∈ rectV hd a b c :=
        fun e he => (Finset.mem_filter.mp he).2
      have hA_ind : ∀ u ∈ rectV hd a b c, ∀ w ∈ rectV hd a b c,
          (lattice d L).Adj u w → s(u, w) ∈ rectA hd a b c := by
        intro u hu w hw hadj
        refine Finset.mem_filter.mpr ⟨by simpa [bonds] using hadj, fun x hx => ?_⟩
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcl := card_closedAround_of_interior (by omega) (rectV_interior hd a b c)
        hA_sub hA_in hA_ind
      rw [hcl, card_rectA hd a b ha hb c, card_rectV hd a b c])
  rwa [hIcard] at hle

/-- Analytic helper: if `L^d * u(L)^e → ∞` and `w(L) → 1` and `((L - 2) / S)^d` scales as `L^d`,
then `exp(-((L - 2) / S)^d * u(L)^e * w(L)) → 0`, giving `occurrence → 1`. -/
lemma tendsto_one_of_exp_rect {d : ℕ} (hd : 2 ≤ d) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : ℕ → ℝ) (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (k : Kind) (size : ℕ → ℕ → Prop)
    (hk : k.matches ((a - 1) * b + a * (b - 1) + 1 - a * b))
    (hsize : ∀ᶠ L in atTop, size L (a * b))
    (hdiv : Tendsto (fun L : ℕ =>
      (L : ℝ) ^ d * (p L ^ ((a - 1) * b + a * (b - 1)) *
        (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))))) atTop atTop) :
    Tendsto (occurrence d p k size) atTop (𝓝 1) := by
  let S := max a b + 2
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  let c : ℝ := (1 / (2 * (S : ℝ))) ^ d
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hexp_tendsto : Tendsto (fun L : ℕ =>
      Real.exp (- ((((L - 2) / S : ℕ) : ℝ) ^ d) *
        (p L ^ ((a - 1) * b + a * (b - 1)) *
          (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1)))))) atTop (𝓝 0) := by
    have hprod_top : Tendsto (fun L : ℕ =>
        ((((L - 2) / S : ℕ) : ℝ) ^ d) *
          (p L ^ ((a - 1) * b + a * (b - 1)) *
            (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))))) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_ (hdiv.const_mul_atTop hc_pos)
      filter_upwards [Filter.eventually_ge_atTop (4 * S + 4)] with L hL
      have hdiv_ge : (L : ℝ) / (2 * (S : ℝ)) ≤ (((L - 2) / S : ℕ) : ℝ) := by
        have hnat : L ≤ 2 * S * ((L - 2) / S) := by
          have hmod := Nat.div_add_mod (L - 2) S
          have hS0 : 0 < S := by dsimp only [S]; omega
          have hlt := Nat.mod_lt (L - 2) hS0
          have hmul2 : 2 * S * ((L - 2) / S) = S * ((L - 2) / S) + S * ((L - 2) / S) := by ring
          have hge2 : 2 * S ≤ S * ((L - 2) / S) := by
            have : 2 ≤ (L - 2) / S := by
              rw [Nat.le_div_iff_mul_le hS0]; omega
            calc 2 * S = S * 2 := mul_comm 2 S
              _ ≤ S * ((L - 2) / S) := Nat.mul_le_mul_left S this
          omega
        rw [div_le_iff₀ (by positivity)]
        have : (L : ℝ) ≤ (2 * (S : ℝ)) * (((L - 2) / S : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_ge : c * (L : ℝ) ^ d ≤ ((((L - 2) / S : ℕ) : ℝ) ^ d) := by
        dsimp only [c]
        rw [← mul_pow]
        have : (1 / (2 * (S : ℝ))) * (L : ℝ) = (L : ℝ) / (2 * (S : ℝ)) := by ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hdiv_ge d
      have hq_nn : 0 ≤ p L ^ ((a - 1) * b + a * (b - 1)) *
          (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))) := by
        have h1 := (hp L).1
        have h2 : 0 ≤ 1 - p L := sub_nonneg.mpr (hp L).2
        positivity
      calc c * ((L : ℝ) ^ d * (p L ^ ((a - 1) * b + a * (b - 1)) *
              (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1)))))
          = (c * (L : ℝ) ^ d) * (p L ^ ((a - 1) * b + a * (b - 1)) *
              (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow_ge hq_nn
    have hneg : Tendsto (fun L : ℕ =>
        - ((((L - 2) / S : ℕ) : ℝ) ^ d) *
          (p L ^ ((a - 1) * b + a * (b - 1)) *
            (1 - p L) ^ (2 * d * (a * b) - 2 * ((a - 1) * b + a * (b - 1))))) atTop atBot := by
      have := Filter.tendsto_neg_atTop_atBot.comp hprod_top
      refine this.congr fun L => ?_
      simp only [Function.comp_apply, neg_mul]
    exact Real.tendsto_exp_atBot.comp hneg
  have hdiff : Tendsto (fun L => 1 - occurrence d p k size L) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hexp_tendsto
    · exact Filter.Eventually.of_forall fun L =>
        sub_nonneg.mpr (eventProbability_le_one (hp L).1 (hp L).2 (occurs k (size L)))
    · filter_upwards [hsize] with L hL
      exact one_sub_occurrence_le_exp_rect hd (hp L).1 (hp L).2 a b ha hb k (size L) hk hL
  have h1 : Tendsto (fun L => 1 - (1 - occurrence d p k size L)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiff
  simpa using h1

/-! ### 3. Closed-walk covering, lattice girth / `K_{2,3}`-freeness, and sparse subcritical limits -/

lemma exists_leaf_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} [DecidableRel K.Adj] (hK : K.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ l r : V, K.Adj l r ∧ ∀ u, K.Adj l u → u = r := by
  classical
  have hedge := hK.card_edgeFinset
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges K
  have hlt : ∑ u : V, K.degree u < ∑ _u : V, 2 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  obtain ⟨l, _, hdeg_lt⟩ := Finset.exists_lt_of_sum_lt hlt
  have hne_exists : ∃ x : V, x ≠ l := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {l} := fun x _ => Finset.mem_singleton.mpr (hall x)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_singleton] at hle; omega
  obtain ⟨x, hxl⟩ := hne_exists
  obtain ⟨p⟩ := hK.connected l x
  cases p with
  | nil => exact absurd rfl hxl
  | @cons _ r _ hlr _ =>
    refine ⟨l, r, hlr, fun u hlu => ?_⟩
    by_contra hur
    have hsub : ({r, u} : Finset V) ⊆ K.neighborFinset l := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl; exact hlr; exact hlu
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hur), SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

lemma not_mem_support_of_unique_adj {V : Type*} {K : SimpleGraph V} {l r : V}
    (huniq : ∀ u, K.Adj l u → u = r) :
    ∀ {a b : V} (p : K.Walk a b), p.IsPath → a ≠ l → b ≠ l → l ∉ p.support
  | _, _, .nil, _, ha, _, hmem => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem; exact ha hmem.symm
  | a, _, .cons (v := b) h_ab p', hpath, ha, hb, hmem => by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact ha rfl
      · by_cases hbl : b = l
        · subst hbl
          cases p' with
          | nil => exact hb rfl
          | @cons _ c _ h_lc p'' =>
            have har : a = r := huniq a h_ab.symm
            have hcr : c = r := huniq c h_lc
            have hnd := hpath.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr (by rw [har, ← hcr]; exact SimpleGraph.Walk.start_mem_support p''))
        · exact not_mem_support_of_unique_adj huniq p' hpath.of_cons hbl hb hmem'

lemma mem_support_append {V : Type*} {K : SimpleGraph V} :
    ∀ {a b c : V} (p : K.Walk a b) (q : K.Walk b c) (x : V),
      x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support
  | _, _, _, .nil, q, x => by
      simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact ⟨Or.inr, fun h => by rcases h with rfl | hq; exact SimpleGraph.Walk.start_mem_support q; exact hq⟩
  | a, _, _, .cons hab p', q, x => by
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons,
        mem_support_append p' q x]
      tauto

lemma walk_rotate {V : Type*} [DecidableEq V] {K : SimpleGraph V} {u a : V}
    (w : K.Walk u u) (ha : a ∈ w.support) :
    ∃ w' : K.Walk a a, w'.length = w.length ∧
      (∀ x ∈ w.support, x ∈ w'.support) ∧ (∀ e ∈ w.edges, e ∈ w'.edges) := by
  let p1 := w.takeUntil a ha
  let p2 := w.dropUntil a ha
  have happ : p1.append p2 = w := SimpleGraph.Walk.take_spec w ha
  refine ⟨p2.append p1, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, add_comm, ← SimpleGraph.Walk.length_append, happ]
  · intro x hx
    rw [← happ, mem_support_append] at hx
    rw [mem_support_append]
    exact hx.symm
  · intro e he
    rw [← happ, SimpleGraph.Walk.edges_append, List.mem_append] at he
    rw [SimpleGraph.Walk.edges_append, List.mem_append]
    exact he.symm

lemma connected_delete_cycle_edge {V : Type*} {K : SimpleGraph V} (hconn : K.Connected)
    {u v : V} (huv : K.Adj u v) (p : K.Walk v u) (hp : s(u, v) ∉ p.edges) :
    (K.deleteEdges {s(u, v)}).Connected := by
  have hlift : ∀ {a b : V} (q : K.Walk a b), s(u, v) ∉ q.edges →
      (K.deleteEdges {s(u, v)}).Reachable a b := by
    intro a b q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q' ih =>
      intro hnot
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      have hadj : (K.deleteEdges {s(u, v)}).Adj a b := ⟨hab, by simp [Ne.symm hnot.1]⟩
      exact hadj.reachable.trans (ih hnot.2)
  have hvu : (K.deleteEdges {s(u, v)}).Reachable v u := hlift p hp
  have huv_reach : (K.deleteEdges {s(u, v)}).Reachable u v := hvu.symm
  refine { preconnected := fun x y => ?_, nonempty := hconn.nonempty }
  obtain ⟨q⟩ := hconn x y
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    by_cases he : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_reach.trans ih
      · exact hvu.trans ih
    · have hadj : (K.deleteEdges {s(u, v)}).Adj a b := ⟨hab, by simp [he]⟩
      exact hadj.reachable.trans ih

lemma exists_closed_walk_covering_aux :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Connected → K.edgeFinset.card = m →
      ∃ (u : V) (w : K.Walk u u), w.length = 2 * m ∧
        (∀ x : V, x ∈ w.support) ∧ (∀ e ∈ K.edgeFinset, e ∈ w.edges)
  | 0, V, _, _, K, _, hconn, hm => by
    obtain ⟨u⟩ := hconn.nonempty
    refine ⟨u, .nil, by simp, fun x => ?_, fun e he => ?_⟩
    · obtain ⟨p⟩ := hconn u x
      cases p with
      | nil => simp
      | @cons _ b _ hub _ =>
        have hmem : s(u, b) ∈ K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hub
        have hpos : 0 < K.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
    · have hpos : 0 < K.edgeFinset.card := Finset.card_pos.mpr ⟨_, he⟩
      omega
  | m + 1, V, _, _, K, _, hconn, hm => by
    classical
    by_cases htree : K.IsTree
    · -- K is a tree with m + 1 ≥ 1 edges, so |V| = m + 2 ≥ 2 and K has a leaf l with unique neighbor r
      have hcardV : 2 ≤ Fintype.card V := by
        have := htree.card_edgeFinset; omega
      obtain ⟨l, r, hlr, huniq⟩ := exists_leaf_of_isTree htree hcardV
      have hrl : r ≠ l := (K.ne_of_adj hlr).symm
      let V' := {x : V // x ≠ l}
      let K' : SimpleGraph V' := K.induce {x : V | x ≠ l}
      have hK'_conn : K'.Connected := by
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨r, hrl⟩⟩ }
        obtain ⟨p⟩ := hconn a.1 b.1
        have hnotl := not_mem_support_of_unique_adj huniq p.toPath.1 p.toPath.2 a.2 b.2
        have hlift : ∀ {x y : V} (q : K.Walk x y), (∀ z ∈ q.support, z ≠ l) →
            ∀ (hx : x ≠ l) (hy : y ≠ l), K'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y q
          induction q with
          | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q' ihq =>
            intro hall hx hz
            have hy : y ≠ l := hall y (by simp [SimpleGraph.Walk.support_cons])
            have htail : ∀ w ∈ q'.support, w ≠ l := fun w hw =>
              hall w (by simp [SimpleGraph.Walk.support_cons, hw])
            have hadj : K'.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
            exact hadj.reachable.trans (ihq htail hy hz)
        exact hlift p.toPath.1 (fun z hz hzl => hnotl (hzl ▸ hz)) a.2 b.2
      -- Edges of K = insert s(l, r) (image of K'.edgeFinset)
      let ι : Sym2 V' → Sym2 V := Sym2.map Subtype.val
      have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
      have hnotmem : s(l, r) ∉ K'.edgeFinset.image ι := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨e', _, heq⟩
        rcases e' with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        change s(a, b) = s(l, r) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha h1
        · exact hb h2
      have hedge_eq : K.edgeFinset = insert s(l, r) (K'.edgeFinset.image ι) := by
        ext e
        simp only [Finset.mem_insert, Finset.mem_image, SimpleGraph.mem_edgeFinset]
        rcases e with ⟨a, b⟩
        constructor
        · intro hab
          by_cases ha : a = l
          · subst ha; left; rw [huniq b hab]
          · by_cases hb : b = l
            · subst hb; left; rw [huniq a hab.symm, Sym2.eq_swap]
            · right; exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
        · rintro (heq | ⟨e', he', heq⟩)
          · rw [heq]; exact hlr
          · rcases e' with ⟨⟨c, hc⟩, ⟨d', hd'⟩⟩
            change s(c, d') = s(a, b) at heq
            change s(a, b) ∈ K.edgeSet
            rw [← heq]; exact he'
      have hcardK' : K'.edgeFinset.card = m := by
        rw [hedge_eq, Finset.card_insert_of_notMem hnotmem,
          Finset.card_image_of_injective _ hι_inj] at hm
        omega
      obtain ⟨u', w', hw'_len, hw'_supp, hw'_edge⟩ :=
        exists_closed_walk_covering_aux m K' hK'_conn hcardK'
      obtain ⟨w1, hw1_len, hw1_supp, hw1_edge⟩ := walk_rotate w' (hw'_supp ⟨r, hrl⟩)
      let f : K' ↪g K := SimpleGraph.Embedding.induce _
      let w1K := w1.map f.toHom
      have hlr' : K.Adj l (f.toHom ⟨r, hrl⟩) := hlr
      let wFull : K.Walk (f.toHom ⟨r, hrl⟩) (f.toHom ⟨r, hrl⟩) :=
        .cons hlr'.symm (.cons hlr' w1K)
      refine ⟨f.toHom ⟨r, hrl⟩, wFull, ?_, ?_, ?_⟩
      · dsimp only [wFull, w1K]
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_map, hw1_len, hw'_len]
        omega
      · intro x
        by_cases hxl : x = l
        · subst hxl; simp [wFull, SimpleGraph.Walk.support_cons]
        · have hx1 : ⟨x, hxl⟩ ∈ w1.support := hw1_supp _ (hw'_supp ⟨x, hxl⟩)
          have hxK : f.toHom ⟨x, hxl⟩ ∈ w1K.support := by
            dsimp only [w1K]
            rw [SimpleGraph.Walk.support_map]
            exact List.mem_map.mpr ⟨⟨x, hxl⟩, hx1, rfl⟩
          have hfx : f.toHom ⟨x, hxl⟩ = x := rfl
          rw [hfx] at hxK
          simp [wFull, SimpleGraph.Walk.support_cons, hxK]
      · intro e he
        rw [hedge_eq, Finset.mem_insert] at he
        rcases he with rfl | he'
        · simp only [wFull, SimpleGraph.Walk.edges_cons, List.mem_cons]
          left
          exact Sym2.eq_swap
        · rcases Finset.mem_image.mp he' with ⟨e', he'_mem, rfl⟩
          have he1 : e' ∈ w1.edges := hw1_edge _ (hw'_edge e' he'_mem)
          have heK : e'.map f.toHom ∈ w1K.edges := by
            dsimp only [w1K]
            rw [SimpleGraph.Walk.edges_map]
            exact List.mem_map.mpr ⟨e', he1, rfl⟩
          have hι_eq : e'.map f.toHom = ι e' := rfl
          rw [hι_eq] at heK
          simp [wFull, SimpleGraph.Walk.edges_cons, heK]
    · -- K is not a tree, so K has a cycle; remove one cycle edge while preserving connectedness
      have hnot_acyc : ¬ K.IsAcyclic := fun hacyc => htree ⟨hconn, hacyc⟩
      unfold SimpleGraph.IsAcyclic at hnot_acyc
      push Not at hnot_acyc
      obtain ⟨a, c, hc⟩ := hnot_acyc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ b _ hab p =>
        have hnot_in_p : s(a, b) ∉ p.edges := by
          have hnd := hc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        let K' := K.deleteEdges {s(a, b)}
        have hK'_conn : K'.Connected := connected_delete_cycle_edge hconn hab p hnot_in_p
        have hedge_K' : K'.edgeFinset = K.edgeFinset.erase s(a, b) := by
          ext e
          simp only [K', Finset.mem_erase, SimpleGraph.mem_edgeFinset,
            SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have hmem_ab : s(a, b) ∈ K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        have hcardK' : K'.edgeFinset.card = m := by
          rw [hedge_K', Finset.card_erase_of_mem hmem_ab, hm]; omega
        obtain ⟨u', w', hw'_len, hw'_supp, hw'_edge⟩ :=
          exists_closed_walk_covering_aux m K' hK'_conn hcardK'
        obtain ⟨w1, hw1_len, hw1_supp, hw1_edge⟩ := walk_rotate w' (hw'_supp a)
        have hle : K' ≤ K := SimpleGraph.deleteEdges_le _
        let w1K : K.Walk a a := w1.map (SimpleGraph.Hom.ofLE hle)
        let wFull : K.Walk a a := .cons hab (.cons hab.symm w1K)
        refine ⟨a, wFull, ?_, ?_, ?_⟩
        · simp only [wFull, SimpleGraph.Walk.length_cons, w1K, SimpleGraph.Walk.length_map,
            hw1_len, hw'_len]; omega
        · intro x
          have hx1 : x ∈ w1.support := hw1_supp _ (hw'_supp x)
          have hxK : x ∈ w1K.support := by
            dsimp only [w1K]
            rw [SimpleGraph.Walk.support_map]
            exact List.mem_map.mpr ⟨x, hx1, rfl⟩
          simp [wFull, SimpleGraph.Walk.support_cons, hxK]
        · intro e he
          by_cases heq : e = s(a, b)
          · subst heq; simp [wFull, SimpleGraph.Walk.edges_cons]
          · have heK' : e ∈ K'.edgeFinset := by
              rw [hedge_K']; exact Finset.mem_erase.mpr ⟨heq, he⟩
            have he1 : e ∈ w1.edges := hw1_edge _ (hw'_edge e heK')
            have heK : e ∈ w1K.edges := by
              dsimp only [w1K]
              rw [SimpleGraph.Walk.edges_map]
              refine List.mem_map.mpr ⟨e, he1, ?_⟩
              rcases e with ⟨x, y⟩; rfl
            simp [wFull, SimpleGraph.Walk.edges_cons, heK]

lemma card_le_edgeFinset_add_one {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hconn : K.Connected) :
    Fintype.card V ≤ K.edgeFinset.card + 1 := by
  classical
  -- Direct corollary: deleting cycle edges keeps |V| fixed and reaches a tree with ≤ K.edgeFinset.card edges!
  suffices h : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.edgeFinset.card = m → Fintype.card V ≤ m + 1 from
    h K.edgeFinset.card K hconn rfl
  intro m
  induction m with
  | zero =>
    intro H _ hH hm0
    obtain ⟨u, w, hw_len, hw_supp, _⟩ := exists_closed_walk_covering_aux 0 H hH hm0
    have hsub : (Finset.univ : Finset V) ⊆ {u} := fun x _ => by
      have hx := hw_supp x
      cases w with
      | nil => simp at hx; exact Finset.mem_singleton.mpr hx
      | cons _ _ => simp at hw_len
    have hle := Finset.card_le_card hsub
    simpa using hle
  | succ m ih =>
    intro H _ hH hm
    by_cases htree : H.IsTree
    · have := htree.card_edgeFinset; omega
    · have hnot_acyc : ¬ H.IsAcyclic := fun hacyc => htree ⟨hH, hacyc⟩
      unfold SimpleGraph.IsAcyclic at hnot_acyc
      push Not at hnot_acyc
      obtain ⟨a, c, hc⟩ := hnot_acyc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ b _ hab p =>
        have hnot_in_p : s(a, b) ∉ p.edges := by
          have hnd := hc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        let H' := H.deleteEdges {s(a, b)}
        have hH'_conn : H'.Connected := connected_delete_cycle_edge hH hab p hnot_in_p
        have hedge_H' : H'.edgeFinset = H.edgeFinset.erase s(a, b) := by
          ext e
          simp only [H', Finset.mem_erase, SimpleGraph.mem_edgeFinset,
            SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have hmem_ab : s(a, b) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        have hcardH' : H'.edgeFinset.card = m := by
          rw [hedge_H', Finset.card_erase_of_mem hmem_ab, hm]; omega
        have := ih H' hH'_conn hcardH'
        omega

/-- Encoding lattice walks of length `n` as `(v₀, steps : Fin n → Fin d × Bool)`. -/
def stepVertex {d L : ℕ} (v : Vertex d L) (dir : Fin d × Bool) : Option (Vertex d L) :=
  if dir.2 then
    if h : (v dir.1).val + 1 < L then
      some (fun j => if j = dir.1 then ⟨(v dir.1).val + 1, h⟩ else v j)
    else none
  else
    if h : 0 < (v dir.1).val then
      some (fun j => if j = dir.1 then ⟨(v dir.1).val - 1, by omega⟩ else v j)
    else none

lemma stepVertex_adj {d L : ℕ} {v w : Vertex d L} {dir : Fin d × Bool}
    (h : stepVertex v dir = some w) : (lattice d L).Adj v w := by
  unfold stepVertex at h
  split_ifs at h with h1 h2 h3
  · injection h with hw
    subst hw
    refine ⟨dir.1, Or.inl (by simp), fun j hj => by simp [hj]⟩
  · injection h with hw
    subst hw
    refine ⟨dir.1, Or.inr (by simp; omega), fun j hj => by simp [hj]⟩

lemma exists_dir_of_lattice_adj {d L : ℕ} {v w : Vertex d L} (hadj : (lattice d L).Adj v w) :
    ∃ dir : Fin d × Bool, stepVertex v dir = some w := by
  rcases hadj with ⟨i, hi, hrest⟩
  rcases hi with hinc | hdec
  · refine ⟨(i, true), ?_⟩
    have hlt : (v i).val + 1 < L := by have := (w i).isLt; omega
    unfold stepVertex
    simp only [↓reduceIte, dif_pos hlt, Option.some.injEq]
    funext j
    by_cases hj : j = i
    · subst hj; exact Fin.ext (by simp [hinc])
    · simp [hj, hrest j hj]
  · refine ⟨(i, false), ?_⟩
    have hpos : 0 < (v i).val := by omega
    unfold stepVertex
    simp only [Bool.false_eq_true, ↓reduceIte, dif_pos hpos, Option.some.injEq]
    funext j
    by_cases hj : j = i
    · subst hj; exact Fin.ext (by simp; omega)
    · simp [hj, hrest j hj]

noncomputable def walkEdges {d L : ℕ} :
    ∀ {n : ℕ}, Vertex d L → (Fin n → Fin d × Bool) → Finset (Edge d L)
  | 0, _, _ => ∅
  | _ + 1, v, steps => by
      classical
      exact match stepVertex v (steps 0) with
      | none => ∅
      | some w => insert s(v, w) (walkEdges w (fun i => steps i.succ))

lemma walkEdges_subset_bonds {d L : ℕ} :
    ∀ {n : ℕ} (v : Vertex d L) (steps : Fin n → Fin d × Bool),
      walkEdges v steps ⊆ bonds d L
  | 0, _, _ => Finset.empty_subset _
  | _ + 1, v, steps => by
      classical
      unfold walkEdges
      cases h : stepVertex v (steps 0) with
      | none => exact Finset.empty_subset _
      | some w =>
        refine Finset.insert_subset ?_ (walkEdges_subset_bonds w (fun i => steps i.succ))
        have hadj := stepVertex_adj h
        simpa [bonds] using hadj

lemma mem_component_iff {d L : ℕ} {G : SimpleGraph (Vertex d L)} {v x : Vertex d L} :
    x ∈ component G v ↔ G.Reachable v x := by
  unfold component; simp

lemma exists_steps_of_walk {d L : ℕ} :
    ∀ {u v : Vertex d L} (w : (lattice d L).Walk u v),
      ∃ steps : Fin w.length → Fin d × Bool, walkEdges u steps = w.edges.toFinset
  | _, _, .nil => ⟨Fin.elim0, by simp [walkEdges]⟩
  | u, _, .cons (v := b) hub w' => by
      classical
      obtain ⟨dir, hdir⟩ := exists_dir_of_lattice_adj hub
      obtain ⟨steps', hsteps'⟩ := exists_steps_of_walk w'
      let steps : Fin (w'.length + 1) → Fin d × Bool := Fin.cases dir steps'
      refine ⟨steps, ?_⟩
      change (match stepVertex u (steps 0) with
        | none => ∅
        | some x => insert s(u, x) (walkEdges x (fun i => steps i.succ))) =
        (s(u, b) :: w'.edges).toFinset
      have h0 : steps 0 = dir := by simp [steps]
      have hsucc : (fun i : Fin w'.length => steps i.succ) = steps' := funext fun i => by simp [steps]
      rw [h0, hdir, hsucc]
      simp only [hsteps', List.toFinset_cons]

lemma eventProbability_comp_edges_eq_le {d L m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eventProbability d L p (fun G =>
      ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        (G.induce (component G v : Set (Vertex d L))).edgeFinset.card = m) ≤
      (L : ℝ) ^ d * ((2 * (d : ℝ)) ^ 2 * p) ^ m := by
  classical
  let Codes := (Finset.univ : Finset (Vertex d L × (Fin (2 * m) → Fin d × Bool))).filter
    (fun q => (walkEdges q.1 q.2).card = m)
  have hmono : eventProbability d L p (fun G =>
      ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        (G.induce (component G v : Set (Vertex d L))).edgeFinset.card = m) ≤
      eventProbability d L p (fun G => ∃ q ∈ Codes, ∀ e ∈ walkEdges q.1 q.2, e ∈ G.edgeSet) := by
    refine eventProbability_mono hp0 hp1 fun G hG ⟨v, hv⟩ => ?_
    let C := component G v
    let H := G.induce (C : Set (Vertex d L))
    have hH_conn : H.Connected := by
      have hvC : v ∈ C := mem_component_iff.mpr (SimpleGraph.Reachable.refl v)
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hvC⟩⟩ }
      have ha : G.Reachable v a.1 := mem_component_iff.mp a.2
      have hb : G.Reachable v b.1 := mem_component_iff.mp b.2
      obtain ⟨p⟩ := ha.symm.trans hb
      have hlift : ∀ {x y : Vertex d L} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ C) →
          ∀ (hx : x ∈ C) (hy : y ∈ C), H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q' ihq =>
          intro hall hx hz
          have hy : y ∈ C := hall y (by simp [SimpleGraph.Walk.support_cons])
          have htail : ∀ w ∈ q'.support, w ∈ C := fun w hw =>
            hall w (by simp [SimpleGraph.Walk.support_cons, hw])
          have hadj : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact hadj.reachable.trans (ihq htail hy hz)
      refine hlift p (fun z hz => ?_) a.2 b.2
      have hza : G.Reachable a.1 z := SimpleGraph.Walk.reachable (p.takeUntil z hz)
      exact mem_component_iff.mpr (ha.trans hza)
    obtain ⟨u, w, hw_len, _, hw_edges⟩ := exists_closed_walk_covering_aux m H hH_conn hv
    let fH : H →g lattice d L :=
      (SimpleGraph.Hom.ofLE hG).comp (SimpleGraph.Embedding.induce _).toHom
    let wL := w.map fH
    obtain ⟨steps, hsteps⟩ := exists_steps_of_walk wL
    have hwL_len : wL.length = 2 * m := by
      dsimp only [wL]; rw [SimpleGraph.Walk.length_map, hw_len]
    let steps' : Fin (2 * m) → Fin d × Bool := fun i => steps (i.cast hwL_len.symm)
    have hwalk_eq : walkEdges (fH u) steps' = wL.edges.toFinset := by
      have hcast : ∀ (n1 n2 : ℕ) (heq : n1 = n2) (s : Fin n1 → Fin d × Bool),
          walkEdges (fH u) (fun i : Fin n2 => s (i.cast heq.symm)) = walkEdges (fH u) s := by
        intro n1 n2 heq s; subst heq; rfl
      rw [hcast _ _ hwL_len steps, hsteps]
    let ι : Sym2 {x : Vertex d L // x ∈ C} → Edge d L := Sym2.map Subtype.val
    have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
    have hedge_img : wL.edges.toFinset = H.edgeFinset.image ι := by
      ext e
      simp only [List.mem_toFinset, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      dsimp only [wL]
      rw [SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨e', he', rfl⟩
        exact ⟨e', SimpleGraph.Walk.edges_subset_edgeSet w he', rfl⟩
      · rintro ⟨e', he', rfl⟩
        exact ⟨e', hw_edges e' (SimpleGraph.mem_edgeFinset.mpr he'), rfl⟩
    have hcard_walk : (walkEdges (fH u) steps').card = m := by
      rw [hwalk_eq, hedge_img, Finset.card_image_of_injective _ hι_inj, hv]
    refine ⟨(fH u, steps'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_walk⟩, fun e he => ?_⟩
    rw [hwalk_eq, hedge_img] at he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨⟨a, _⟩, ⟨b, _⟩⟩
    have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
    exact hadj
  have hunion := eventProbability_exists_le hp0 hp1 Codes
    (fun q G => ∀ e ∈ walkEdges q.1 q.2, e ∈ G.edgeSet)
  have hsum_eq : ∑ q ∈ Codes, eventProbability d L p (fun G => ∀ e ∈ walkEdges q.1 q.2, e ∈ G.edgeSet) =
      (Codes.card : ℝ) * p ^ m := by
    have hterm : ∀ q ∈ Codes,
        eventProbability d L p (fun G => ∀ e ∈ walkEdges q.1 q.2, e ∈ G.edgeSet) = p ^ m := by
      intro q hq
      rw [eventProbability_open_set p (walkEdges_subset_bonds q.1 q.2),
        (Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (Codes.card : ℝ) ≤ (L : ℝ) ^ d * (2 * (d : ℝ)) ^ (2 * m) := by
    have hnat : Codes.card ≤ L ^ d * (2 * d) ^ (2 * m) := by
      calc Codes.card ≤ (Finset.univ : Finset (Vertex d L × (Fin (2 * m) → Fin d × Bool))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = L ^ d * (2 * d) ^ (2 * m) := by
            simp [Fintype.card_prod, mul_comm]
    exact_mod_cast hnat
  have hp_pow : 0 ≤ p ^ m := pow_nonneg hp0 m
  calc eventProbability d L p _ ≤ (Codes.card : ℝ) * p ^ m := by linarith
    _ ≤ ((L : ℝ) ^ d * (2 * (d : ℝ)) ^ (2 * m)) * p ^ m :=
        mul_le_mul_of_nonneg_right hcard_le hp_pow
    _ = (L : ℝ) ^ d * ((2 * (d : ℝ)) ^ 2 * p) ^ m := by
        rw [mul_pow, pow_mul]; ring

lemma eventProbability_comp_edges_ge_le {d L m₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsmall : (2 * (d : ℝ)) ^ 2 * p ≤ 1 / 2) :
    eventProbability d L p (fun G =>
      ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        m₀ ≤ (G.induce (component G v : Set (Vertex d L))).edgeFinset.card) ≤
      2 * (2 * (d : ℝ)) ^ (2 * m₀) * ((L : ℝ) ^ d * p ^ m₀) := by
  classical
  let M := (bonds d L).card
  have hsub : eventProbability d L p (fun G =>
      ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        m₀ ≤ (G.induce (component G v : Set (Vertex d L))).edgeFinset.card) ≤
      eventProbability d L p (fun G => ∃ m ∈ Finset.Icc m₀ M,
        ∃ v : Vertex d L,
          letI := Classical.decRel G.Adj
          (G.induce (component G v : Set (Vertex d L))).edgeFinset.card = m) := by
    refine eventProbability_mono hp0 hp1 fun G hG ⟨v, hv⟩ => ?_
    let C := component G v
    let m := (G.induce (C : Set (Vertex d L))).edgeFinset.card
    have hm_le : m ≤ M := by
      let ι : Sym2 {x : Vertex d L // x ∈ C} → Edge d L := Sym2.map Subtype.val
      have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
      have hsub_b : (G.induce (C : Set (Vertex d L))).edgeFinset.image ι ⊆ bonds d L := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        rcases e' with ⟨⟨a, _⟩, ⟨b, _⟩⟩
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
        have hlat : (lattice d L).Adj a b := hG hadj
        change s(a, b) ∈ bonds d L
        simpa [bonds] using hlat
      calc m = ((G.induce (C : Set (Vertex d L))).edgeFinset.image ι).card :=
            (Finset.card_image_of_injective _ hι_inj).symm
        _ ≤ M := Finset.card_le_card hsub_b
    exact ⟨m, Finset.mem_Icc.mpr ⟨hv, hm_le⟩, v, rfl⟩
  have hunion := eventProbability_exists_le hp0 hp1 (Finset.Icc m₀ M)
    (fun m G => ∃ v : Vertex d L,
      letI := Classical.decRel G.Adj
      (G.induce (component G v : Set (Vertex d L))).edgeFinset.card = m)
  let r : ℝ := (2 * (d : ℝ)) ^ 2 * p
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hsum_le : ∑ m ∈ Finset.Icc m₀ M,
      eventProbability d L p (fun G => ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        (G.induce (component G v : Set (Vertex d L))).edgeFinset.card = m) ≤
      (L : ℝ) ^ d * ∑ m ∈ Finset.Icc m₀ M, r ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => eventProbability_comp_edges_eq_le hp0 hp1
  have hgeom : ∑ m ∈ Finset.Icc m₀ M, r ^ m ≤ 2 * r ^ m₀ := by
    by_cases hM : M < m₀
    · rw [Finset.Icc_eq_empty_of_lt hM, Finset.sum_empty]
      positivity
    · have hge : m₀ ≤ M := by omega
      have hshift : ∑ m ∈ Finset.Icc m₀ M, r ^ m = r ^ m₀ * ∑ j ∈ Finset.range (M - m₀ + 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun m => m - m₀) (fun j => j + m₀) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; omega
        · intro j _; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          rw [← pow_add, Nat.add_sub_of_le hm.1]
      rw [hshift]
      have hsum_range : ∑ j ∈ Finset.range (M - m₀ + 1), r ^ j ≤ 2 := by
        have h1 : (1 - r) * ∑ j ∈ Finset.range (M - m₀ + 1), r ^ j = 1 - r ^ (M - m₀ + 1) := by
          rw [mul_comm, geom_sum_mul_neg]
        have hr_pow : 0 ≤ r ^ (M - m₀ + 1) := pow_nonneg hr0 _
        nlinarith
      calc r ^ m₀ * ∑ j ∈ Finset.range (M - m₀ + 1), r ^ j
          ≤ r ^ m₀ * 2 := mul_le_mul_of_nonneg_left hsum_range (pow_nonneg hr0 m₀)
        _ = 2 * r ^ m₀ := mul_comm _ _
  have hfinal : (L : ℝ) ^ d * (2 * r ^ m₀) = 2 * (2 * (d : ℝ)) ^ (2 * m₀) * ((L : ℝ) ^ d * p ^ m₀) := by
    dsimp only [r]; rw [mul_pow, ← pow_mul]; ring
  have hLd0 : 0 ≤ (L : ℝ) ^ d := by positivity
  calc eventProbability d L p _ ≤ (L : ℝ) ^ d * ∑ m ∈ Finset.Icc m₀ M, r ^ m := le_trans hsub (le_trans hunion hsum_le)
    _ ≤ (L : ℝ) ^ d * (2 * r ^ m₀) := mul_le_mul_of_nonneg_left hgeom hLd0
    _ = 2 * (2 * (d : ℝ)) ^ (2 * m₀) * ((L : ℝ) ^ d * p ^ m₀) := hfinal

/-- Coordinate-sum parity witnesses that `lattice d L` is bipartite. -/
def parity {d L : ℕ} (v : Vertex d L) : ZMod 2 :=
  ∑ i : Fin d, ((v i).val : ZMod 2)

lemma parity_ne_of_lattice_adj {d L : ℕ} {u w : Vertex d L} (h : (lattice d L).Adj u w) :
    parity u ≠ parity w := by
  rcases h with ⟨i, hi, hrest⟩
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, ((u j).val : ZMod 2) =
      ∑ j ∈ Finset.univ.erase i, ((w j).val : ZMod 2) :=
    Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
  rw [hsum]
  intro heq
  have h1 : ((u i).val : ZMod 2) = ((w i).val : ZMod 2) := add_right_cancel heq
  rcases hi with hinc | hdec
  · rw [← hinc, Nat.cast_add, Nat.cast_one] at h1
    have h01 : (0 : ZMod 2) = 1 := by
      have := congrArg (fun x : ZMod 2 => x - ((u i).val : ZMod 2)) h1
      simp at this
    exact zero_ne_one h01
  · rw [← hdec, Nat.cast_add, Nat.cast_one] at h1
    have h10 : (1 : ZMod 2) = 0 := by
      have := congrArg (fun x : ZMod 2 => x - ((w i).val : ZMod 2)) h1
      simp at this
    exact one_ne_zero h10

lemma lattice_common_neighbors_le_two {d L : ℕ} {u w : Vertex d L} (hne : u ≠ w) :
    letI := Classical.decRel (lattice d L).Adj
    ((lattice d L).neighborFinset u ∩ (lattice d L).neighborFinset w).card ≤ 2 := by
  classical
  let diff := (Finset.univ : Finset (Fin d)).filter (fun i => u i ≠ w i)
  have hdiff_ne : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext i
    by_contra hi
    have : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  by_cases h1 : diff.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hsub : (lattice d L).neighborFinset u ∩ (lattice d L).neighborFinset w ⊆
        {fun j => if j = i₀ then ⟨((u i₀).val + (w i₀).val) / 2, by
          have := (u i₀).isLt; have := (w i₀).isLt; omega⟩ else u j} := by
      intro x hx
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      rcases hx.1 with ⟨i, hi, hrest_u⟩
      rcases hx.2 with ⟨j, hj, hrest_w⟩
      have hi_mem : i = i₀ := by
        by_contra hne_i
        have huw : u i = w i := by
          by_contra hneq
          have : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
          rw [hi₀, Finset.mem_singleton] at this; exact hne_i this
        have hj_eq : j = i := by
          by_contra hji
          have h1' := hrest_w i (Ne.symm hji)
          rw [← huw] at h1'
          rw [h1'] at hi; omega
        subst hj_eq
        have hxi0 : u i₀ = x i₀ := hrest_u i₀ (Ne.symm hne_i)
        have hwi0 : w i₀ = x i₀ := hrest_w i₀ (Ne.symm hne_i)
        have hi0_mem : i₀ ∈ diff := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hi0_mem).2 (hxi0.trans hwi0.symm)
      have hj_mem : j = i₀ := by
        by_contra hne_j
        have huw : u j = w j := by
          by_contra hneq
          have : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
          rw [hi₀, Finset.mem_singleton] at this; exact hne_j this
        have h1' := hrest_u j (by rw [hi_mem]; exact hne_j)
        rw [huw] at h1'
        rw [h1'] at hj; omega
      rw [hi_mem] at hi hrest_u
      rw [hj_mem] at hj hrest_w
      have hi0_in : i₀ ∈ diff := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi0_ne : u i₀ ≠ w i₀ := (Finset.mem_filter.mp hi0_in).2
      have hval_ne : (u i₀).val ≠ (w i₀).val := fun h => hi0_ne (Fin.ext h)
      rw [Finset.mem_singleton]
      funext k
      by_cases hk : k = i₀
      · rw [hk]; apply Fin.ext; simp only [↓reduceIte]; omega
      · simp only [if_neg hk]; exact (hrest_u k hk).symm
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · by_cases h2 : diff.card = 2
    · obtain ⟨i1, i2, h12, hdiff_eq⟩ := Finset.card_eq_two.mp h2
      let cand1 : Vertex d L := fun k => if k = i1 then w k else u k
      let cand2 : Vertex d L := fun k => if k = i2 then w k else u k
      have hsub : (lattice d L).neighborFinset u ∩ (lattice d L).neighborFinset w ⊆ {cand1, cand2} := by
        intro x hx
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
        rcases hx.1 with ⟨i, hi, hrest_u⟩
        rcases hx.2 with ⟨j, hj, hrest_w⟩
        have h_in_diff : ∀ k, k ≠ i → k ≠ j → k ∉ diff := fun k hki hkj hkd =>
          (Finset.mem_filter.mp hkd).2 ((hrest_u k hki).trans (hrest_w k hkj).symm)
        have hi_mem : i ∈ ({i1, i2} : Finset (Fin d)) := by
          by_contra hni
          have h1_in : i1 ∈ diff := by rw [hdiff_eq]; simp
          have h2_in : i2 ∈ diff := by rw [hdiff_eq]; simp
          have h1j : i1 = j := by by_contra h; exact h_in_diff i1 (fun h' => hni (by simp [h'])) h h1_in
          have h2j : i2 = j := by by_contra h; exact h_in_diff i2 (fun h' => hni (by simp [h'])) h h2_in
          exact h12 (h1j.trans h2j.symm)
        have hj_mem : j ∈ ({i1, i2} : Finset (Fin d)) := by
          by_contra hnj
          have h1_in : i1 ∈ diff := by rw [hdiff_eq]; simp
          have h2_in : i2 ∈ diff := by rw [hdiff_eq]; simp
          have h1i : i1 = i := by by_contra h; exact h_in_diff i1 h (fun h' => hnj (by simp [h'])) h1_in
          have h2i : i2 = i := by by_contra h; exact h_in_diff i2 h (fun h' => hnj (by simp [h'])) h2_in
          exact h12 (h1i.trans h2i.symm)
        have hij : i ≠ j := by
          rintro rfl
          have h1_in : i1 ∈ diff := by rw [hdiff_eq]; simp
          have h2_in : i2 ∈ diff := by rw [hdiff_eq]; simp
          have h1i : i1 = i := by by_contra h; exact h_in_diff i1 h h h1_in
          have h2i : i2 = i := by by_contra h; exact h_in_diff i2 h h h2_in
          exact h12 (h1i.trans h2i.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem ⊢
        rcases hi_mem with rfl | rfl
        · rcases hj_mem with rfl | rfl
          · exact absurd rfl hij
          · left
            funext k
            dsimp only [cand1]
            by_cases hk : k = i
            · rw [hk]; simp only [↓reduceIte]; exact (hrest_w i hij).symm
            · simp only [if_neg hk]; exact (hrest_u k hk).symm
        · rcases hj_mem with rfl | rfl
          · right
            funext k
            dsimp only [cand2]
            by_cases hk : k = i
            · rw [hk]; simp only [↓reduceIte]; exact (hrest_w i hij).symm
            · simp only [if_neg hk]; exact (hrest_u k hk).symm
          · exact absurd rfl hij
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    · -- diff.card ≥ 3: no common neighbors at all!
      have hge3 : 3 ≤ diff.card := by
        have hpos : 0 < diff.card := Finset.card_pos.mpr hdiff_ne
        omega
      have hemp : (lattice d L).neighborFinset u ∩ (lattice d L).neighborFinset w = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
        rcases hx.1 with ⟨i, _, hrest_u⟩
        rcases hx.2 with ⟨j, _, hrest_w⟩
        have hsub : diff ⊆ {i, j} := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot
          push Not at hnot
          exact (Finset.mem_filter.mp hk).2 ((hrest_u k hnot.1).trans (hrest_w k hnot.2).symm)
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_le_two (a := i) (b := j)
        omega
      rw [hemp, Finset.card_empty]; omega

/-- Upper bound on edges in a bipartite `K_{2,3}`-free subgraph of `lattice d L` on `≤ 6` vertices. -/
lemma lattice_subgraph_edges_le_of_card {d L : ℕ} {G : SimpleGraph (Vertex d L)} (hG : G ≤ lattice d L)
    (V : Finset (Vertex d L)) :
    letI := Classical.decRel G.Adj
    let E := (G.induce (V : Set (Vertex d L))).edgeFinset.card
    (V.card ≤ 3 → 1 ≤ V.card → E + 1 ≤ V.card) ∧
    (V.card = 4 → E ≤ 4) ∧
    (V.card = 5 → E ≤ 5) ∧
    (V.card = 6 → E ≤ 7) := by
  classical
  let H := G.induce (V : Set (Vertex d L))
  let A := V.filter (fun v => parity v = 0)
  let B := V.filter (fun v => parity v = 1)
  have hzmod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hpart : A.card + B.card = V.card := by
    dsimp only [A, B]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ v ∈ V, (if parity v = 0 then 1 else 0) + (if parity v = 1 then 1 else 0) = 1 := by
      intro v _
      rcases hzmod2 (parity v) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Every edge of H joins one vertex of A to one vertex of B, so E = ∑ a ∈ A, #(B ∩ N_G(a))
  let Pairs := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  have hE_eq_Pairs : H.edgeFinset.card = Pairs.card := by
    symm
    refine Finset.card_bij (fun p hp =>
      s(⟨p.1, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1⟩,
        ⟨p.2, (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1⟩))
      ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.mp hp).2
    · intro p1 hp1 p2 hp2 heq
      rw [Sym2.eq_iff] at heq
      have h1A := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).2
      have h2B := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2).2
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
      · exfalso
        have hval : p1.1 = p2.2 := congrArg Subtype.val ha
        have h01 : (0 : ZMod 2) = 1 := by
          rw [← h1A, hval, h2B]
        exact zero_ne_one h01
    · intro e he
      rcases e with ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp he
      have hne_p := parity_ne_of_lattice_adj (hG hadj)
      have hu01 := hzmod2 (parity u)
      have hw01 := hzmod2 (parity w)
      rcases hu01 with hu0 | hu1 <;> rcases hw01 with hw0 | hw1
      · exact absurd (hu0.trans hw0.symm) hne_p
      · exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hu, hu0⟩, Finset.mem_filter.mpr ⟨hw, hw1⟩⟩, hadj⟩, rfl⟩
      · exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hw, hw0⟩, Finset.mem_filter.mpr ⟨hu, hu1⟩⟩, hadj.symm⟩,
          Sym2.eq_swap⟩
      · exact absurd (hu1.trans hw1.symm) hne_p
  have hPairs_le_prod : Pairs.card ≤ A.card * B.card := by
    calc Pairs.card ≤ (A ×ˢ B).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = A.card * B.card := Finset.card_product A B
  -- Helper: any 2 distinct vertices in A have ≤ 2 common neighbors in B (and vice versa)
  have h2_bound : ∀ {X Y : Finset (Vertex d L)},
      X.card = 2 → ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card ≤ Y.card + 2 := by
    intro X Y hX2
    obtain ⟨x1, x2, hne, rfl⟩ := Finset.card_eq_two.mp hX2
    let N1 := Y.filter (fun y => G.Adj x1 y)
    let N2 := Y.filter (fun y => G.Adj x2 y)
    have hsum : (({x1, x2} ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card = N1.card + N2.card := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_pair hne]
      dsimp only [N1, N2]
      rw [Finset.card_filter, Finset.card_filter]
    have hinter_sub : N1 ∩ N2 ⊆ (lattice d L).neighborFinset x1 ∩ (lattice d L).neighborFinset x2 := by
      intro y hy
      simp only [N1, N2, Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy ⊢
      exact ⟨hG hy.1.2, hG hy.2.2⟩
    have hinter_le : (N1 ∩ N2).card ≤ 2 :=
      le_trans (Finset.card_le_card hinter_sub) (lattice_common_neighbors_le_two hne)
    have hunion_le : (N1 ∪ N2).card ≤ Y.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hinc := Finset.card_union_add_card_inter N1 N2
    omega
  have hPairs_symm : Pairs.card = ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
      rcases Finset.mem_product.mp hpAB with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩
    · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpBA, hadj⟩
      rcases Finset.mem_product.mp hpBA with ⟨h1, h2⟩
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩, rfl⟩
  dsimp only [H] at hE_eq_Pairs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hV3 hV1
    rw [hE_eq_Pairs]
    have hmul : A.card * B.card + 1 ≤ V.card := by
      have : A.card ≤ 3 := by omega
      interval_cases hA : A.card <;> omega
    omega
  · intro hV4
    rw [hE_eq_Pairs]
    have hmul : A.card * B.card ≤ 4 := by
      have : A.card ≤ 4 := by omega
      interval_cases hA : A.card <;> omega
    omega
  · intro hV5
    rw [hE_eq_Pairs]
    have : A.card ≤ 5 := by omega
    interval_cases hA : A.card
    · simp only [zero_mul] at hPairs_le_prod; omega
    · simp only [one_mul] at hPairs_le_prod; omega
    · have := h2_bound (X := A) (Y := B) hA; dsimp only [Pairs]; omega
    · have hB2 : B.card = 2 := by omega
      have := h2_bound (X := B) (Y := A) hB2; omega
    · have hB1 : B.card = 1 := by omega
      rw [hB1, mul_one] at hPairs_le_prod; omega
    · have hB0 : B.card = 0 := by omega
      rw [hB0, mul_zero] at hPairs_le_prod; omega
  · intro hV6
    rw [hE_eq_Pairs]
    have : A.card ≤ 6 := by omega
    interval_cases hA : A.card
    · simp only [zero_mul] at hPairs_le_prod; omega
    · simp only [one_mul] at hPairs_le_prod; omega
    · have := h2_bound (X := A) (Y := B) hA; dsimp only [Pairs]; omega
    · have hB3 : B.card = 3 := by omega
      by_contra hgt
      have hge8 : 8 ≤ Pairs.card := by omega
      have hsum : ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card = Pairs.card := by
        dsimp only [Pairs]; rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
      let Full := A.filter (fun a => (B.filter (fun b => G.Adj a b)).card = 3)
      have hFull_ge2 : 2 ≤ Full.card := by
        by_contra hlt2
        have hle1 : Full.card ≤ 1 := by omega
        have hbound : ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card ≤
            ∑ a ∈ A, (if a ∈ Full then 3 else 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hle3 : (B.filter (fun b => G.Adj a b)).card ≤ 3 :=
            hB3 ▸ Finset.card_le_card (Finset.filter_subset _ _)
          by_cases hF : a ∈ Full
          · rw [if_pos hF]; exact hle3
          · rw [if_neg hF]
            have hne3 : (B.filter (fun b => G.Adj a b)).card ≠ 3 :=
              fun h3 => hF (Finset.mem_filter.mpr ⟨ha, h3⟩)
            omega
        have hsum_ite : ∑ a ∈ A, (if a ∈ Full then 3 else 2) = 2 * A.card + Full.card := by
          have hsplit : ∀ a ∈ A, (if a ∈ Full then 3 else 2) = 2 + (if a ∈ Full then 1 else 0) :=
            fun a _ => by split_ifs <;> rfl
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one]
        omega
      obtain ⟨a1, ha1, a2, ha2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Full.card)
      have h1 : B.filter (fun b => G.Adj a1 b) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [(Finset.mem_filter.mp ha1).2, hB3])
      have h2 : B.filter (fun b => G.Adj a2 b) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [(Finset.mem_filter.mp ha2).2, hB3])
      have hB_sub : B ⊆ (lattice d L).neighborFinset a1 ∩ (lattice d L).neighborFinset a2 := by
        intro b hb
        have hb1 : b ∈ B.filter (fun y => G.Adj a1 y) := by rw [h1]; exact hb
        have hb2 : b ∈ B.filter (fun y => G.Adj a2 y) := by rw [h2]; exact hb
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hG (Finset.mem_filter.mp hb1).2),
           (SimpleGraph.mem_neighborFinset _ _ _).mpr (hG (Finset.mem_filter.mp hb2).2)⟩
      have hle := le_trans (Finset.card_le_card hB_sub) (lattice_common_neighbors_le_two hne)
      omega
    · have hB2 : B.card = 2 := by omega
      have := h2_bound (X := B) (Y := A) hB2; omega
    · have hB1 : B.card = 1 := by omega
      rw [hB1, mul_one] at hPairs_le_prod; omega
    · have hB0 : B.card = 0 := by omega
      rw [hB0, mul_zero] at hPairs_le_prod; omega

lemma component_edges_of_kind {d L : ℕ} {G : SimpleGraph (Vertex d L)} (hG : G ≤ lattice d L)
    (v : Vertex d L) :
    letI := Classical.decRel G.Adj
    let E := (G.induce (component G v : Set (Vertex d L))).edgeFinset.card
    (1 ≤ rank G v → 4 ≤ (component G v).card ∧ 4 ≤ E) ∧
    (2 ≤ rank G v → 6 ≤ (component G v).card ∧ 7 ≤ E) ∧
    (rank G v = 0 → E + 1 = (component G v).card) := by
  classical
  let C := component G v
  let H := G.induce (C : Set (Vertex d L))
  have hH_conn : H.Connected := by
    have hvC : v ∈ C := mem_component_iff.mpr (SimpleGraph.Reachable.refl v)
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hvC⟩⟩ }
    have ha : G.Reachable v a.1 := mem_component_iff.mp a.2
    have hb : G.Reachable v b.1 := mem_component_iff.mp b.2
    obtain ⟨p⟩ := ha.symm.trans hb
    have hlift : ∀ {x y : Vertex d L} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ C) →
        ∀ (hx : x ∈ C) (hy : y ∈ C), H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q
      induction q with
      | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q' ihq =>
        intro hall hx hz
        have hy : y ∈ C := hall y (by simp [SimpleGraph.Walk.support_cons])
        have htail : ∀ w ∈ q'.support, w ∈ C := fun w hw =>
          hall w (by simp [SimpleGraph.Walk.support_cons, hw])
        have hadj : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        exact hadj.reachable.trans (ihq htail hy hz)
    refine hlift p (fun z hz => ?_) a.2 b.2
    exact mem_component_iff.mpr (ha.trans (SimpleGraph.Walk.reachable (p.takeUntil z hz)))
  have hconn_lb : C.card ≤ H.edgeFinset.card + 1 := by
    have := card_le_edgeFinset_add_one H hH_conn
    simpa [Fintype.card_coe] using this
  have hbounds := lattice_subgraph_edges_le_of_card hG C
  have hpos : 0 < (component G v).card :=
    Finset.card_pos.mpr ⟨v, mem_component_iff.mpr (SimpleGraph.Reachable.refl v)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hr1
    unfold rank at hr1
    dsimp only [C, H] at hconn_lb hbounds ⊢
    have hge_V : (component G v).card ≤ (G.induce (component G v : Set (Vertex d L))).edgeFinset.card := by omega
    have hC4 : 4 ≤ (component G v).card := by
      by_contra hlt
      have := hbounds.1 (by omega) hpos
      omega
    exact ⟨hC4, by omega⟩
  · intro hr2
    unfold rank at hr2
    dsimp only [C, H] at hconn_lb hbounds ⊢
    have hge_V : (component G v).card + 1 ≤ (G.induce (component G v : Set (Vertex d L))).edgeFinset.card := by omega
    have hC6 : 6 ≤ (component G v).card := by
      by_contra hlt
      by_cases h3 : (component G v).card ≤ 3
      · have := hbounds.1 h3 hpos; omega
      · by_cases h4 : (component G v).card = 4
        · have := hbounds.2.1 h4; omega
        · have h5 : (component G v).card = 5 := by omega
          have := hbounds.2.2.1 h5; omega
    exact ⟨hC6, by omega⟩
  · intro hr0
    unfold rank at hr0
    dsimp only [C, H] at hconn_lb ⊢
    omega

/-! ### 4. Dense subcritical regime (`p → 1`): `GoodBoxes`, giant component, Loomis–Whitney, and union bound -/

/-- Symmetric distance on `ℕ`, native to `omega`. -/
def coordDist (a b : ℕ) : ℕ := (a - b) + (b - a)

lemma coordDist_symm (a b : ℕ) : coordDist a b = coordDist b a := by
  unfold coordDist; omega

lemma coordDist_self (a : ℕ) : coordDist a a = 0 := by
  unfold coordDist; omega

lemma coordDist_eq_zero {a b : ℕ} : coordDist a b = 0 ↔ a = b := by
  unfold coordDist; omega

abbrev BoxOrigin (d L : ℕ) := Fin d → Fin (L - 99)

def boxVerts {d L : ℕ} (a : BoxOrigin d L) : Finset (Vertex d L) :=
  Finset.univ.filter (fun v => ∀ i, (a i).val ≤ (v i).val ∧ (v i).val < (a i).val + 100)

noncomputable def boxBonds {d L : ℕ} (a : BoxOrigin d L) : Finset (Edge d L) := by
  classical exact (bonds d L).filter (fun e => ∀ v ∈ e, v ∈ boxVerts a)

lemma card_boxVerts_le {d L : ℕ} (a : BoxOrigin d L) :
    (boxVerts a).card ≤ 100 ^ d := by
  let f : Vertex d L → (Fin d → Fin 100) := fun v i =>
    if h : (v i).val - (a i).val < 100 then ⟨(v i).val - (a i).val, h⟩ else ⟨0, by decide⟩
  have hinj : Set.InjOn f (boxVerts a : Set (Vertex d L)) := by
    intro u hu w hw heq
    have hu' := (Finset.mem_filter.mp hu).2
    have hw' := (Finset.mem_filter.mp hw).2
    funext i
    have h1 : (u i).val - (a i).val < 100 := by have := hu' i; omega
    have h2 : (w i).val - (a i).val < 100 := by have := hw' i; omega
    have hfi := congrArg (fun g : Fin d → Fin 100 => (g i).val) heq
    simp only [f, dif_pos h1, dif_pos h2] at hfi
    have hu_ge := (hu' i).1
    have hw_ge := (hw' i).1
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

lemma card_boxBonds_le {d L : ℕ} (a : BoxOrigin d L) :
    (boxBonds a).card ≤ 100 ^ (2 * d) := by
  classical
  let img := (boxVerts a ×ˢ boxVerts a).image (fun p : Vertex d L × Vertex d L => s(p.1, p.2))
  have hsub : boxBonds a ⊆ img := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    rcases e with ⟨u, w⟩
    refine Finset.mem_image.mpr ⟨(u, w), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact he' u (by simp)
    · exact he' w (by simp)
  have hcard_v := card_boxVerts_le a
  calc (boxBonds a).card ≤ img.card := Finset.card_le_card hsub
    _ ≤ (boxVerts a ×ˢ boxVerts a).card := Finset.card_image_le
    _ = (boxVerts a).card * (boxVerts a).card := Finset.card_product _ _
    _ ≤ 100 ^ d * 100 ^ d := Nat.mul_le_mul hcard_v hcard_v
    _ = 100 ^ (2 * d) := by rw [← pow_add, two_mul]

/-- Every `100`-box has at most `E₀` closed bonds. -/
def GoodBoxes {d L : ℕ} (E₀ : ℕ) (G : SimpleGraph (Vertex d L)) : Prop :=
  ∀ a : BoxOrigin d L, ∀ T ∈ (boxBonds a).powersetCard (E₀ + 1), ¬ (∀ e ∈ T, e ∉ G.edgeSet)

lemma eventProbability_not_goodBoxes_le {d L E₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eventProbability d L p (fun G => ¬ GoodBoxes E₀ G) ≤
      ((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (L : ℝ) ^ d * (1 - p) ^ (E₀ + 1) := by
  classical
  have hmono : eventProbability d L p (fun G => ¬ GoodBoxes E₀ G) ≤
      eventProbability d L p (fun G =>
        ∃ a ∈ (Finset.univ : Finset (BoxOrigin d L)),
          ∃ T ∈ (boxBonds a).powersetCard (E₀ + 1), ∀ e ∈ T, e ∉ G.edgeSet) := by
    refine eventProbability_mono hp0 hp1 fun G _ hnot => ?_
    unfold GoodBoxes at hnot
    push Not at hnot
    obtain ⟨a, T, hT, hcl⟩ := hnot
    exact ⟨a, Finset.mem_univ a, T, hT, hcl⟩
  have h1 := eventProbability_exists_le hp0 hp1 (Finset.univ : Finset (BoxOrigin d L))
    (fun a G => ∃ T ∈ (boxBonds a).powersetCard (E₀ + 1), ∀ e ∈ T, e ∉ G.edgeSet)
  have h2 : ∀ a : BoxOrigin d L,
      eventProbability d L p (fun G => ∃ T ∈ (boxBonds a).powersetCard (E₀ + 1),
        ∀ e ∈ T, e ∉ G.edgeSet) ≤
      ((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (1 - p) ^ (E₀ + 1) := by
    intro a
    have hu := eventProbability_exists_le hp0 hp1 ((boxBonds a).powersetCard (E₀ + 1))
      (fun T G => ∀ e ∈ T, e ∉ G.edgeSet)
    have hterm : ∀ T ∈ (boxBonds a).powersetCard (E₀ + 1),
        eventProbability d L p (fun G => ∀ e ∈ T, e ∉ G.edgeSet) = (1 - p) ^ (E₀ + 1) := by
      intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hTb : T ⊆ bonds d L := Finset.Subset.trans hTsub (Finset.filter_subset _ _)
      rw [eventProbability_closed_set p hTb, hTcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard] at hu
    have hch : ((boxBonds a).card.choose (E₀ + 1) : ℝ) ≤ ((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (E₀ + 1) (card_boxBonds_le a)
    have hq0 : 0 ≤ (1 - p) ^ (E₀ + 1) := pow_nonneg (sub_nonneg.mpr hp1) _
    exact le_trans hu (mul_le_mul_of_nonneg_right hch hq0)
  have hsum : ∑ a : BoxOrigin d L,
      eventProbability d L p (fun G => ∃ T ∈ (boxBonds a).powersetCard (E₀ + 1),
        ∀ e ∈ T, e ∉ G.edgeSet) ≤
      ((L - 99 : ℕ) : ℝ) ^ d * (((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (1 - p) ^ (E₀ + 1)) := by
    calc ∑ a : BoxOrigin d L, _ ≤
          ∑ _a : BoxOrigin d L, (((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (1 - p) ^ (E₀ + 1)) :=
          Finset.sum_le_sum fun a _ => h2 a
      _ = ((Fintype.card (BoxOrigin d L) : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((L - 99 : ℕ) : ℝ) ^ d * _ := by
          simp [BoxOrigin]
  have hLle : ((L - 99 : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d := by
    have hnat : (L - 99) ^ d ≤ L ^ d := Nat.pow_le_pow_left (Nat.sub_le L 99) d
    exact_mod_cast hnat
  have hnn : 0 ≤ ((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (1 - p) ^ (E₀ + 1) := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  have hbound : eventProbability d L p (fun G => ¬ GoodBoxes E₀ G) ≤
      (L : ℝ) ^ d * (((100 ^ (2 * d)).choose (E₀ + 1) : ℝ) * (1 - p) ^ (E₀ + 1)) :=
    le_trans (le_trans hmono (le_trans h1 hsum)) (mul_le_mul_of_nonneg_right hLle hnn)
  linarith

lemma card_closed_boxBonds_le_of_goodBoxes {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    [DecidablePred (fun e : Edge d L => e ∉ G.edgeSet)]
    (hGood : GoodBoxes E₀ G) (a : BoxOrigin d L) :
    ((boxBonds a).filter (fun e => e ∉ G.edgeSet)).card ≤ E₀ := by
  by_contra hgt
  have hge : E₀ + 1 ≤ ((boxBonds a).filter (fun e => e ∉ G.edgeSet)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTmem : T ∈ (boxBonds a).powersetCard (E₀ + 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTsub (Finset.filter_subset _ _), hTcard⟩
  exact hGood a T hTmem fun e he => (Finset.mem_filter.mp (hTsub he)).2

def sliceVerts {d L : ℕ} (a : BoxOrigin d L) (i : Fin d) (c : Fin 100) : Finset (Vertex d L) :=
  (boxVerts a).filter (fun v => (v i).val = (a i).val + c.val)

def cleanSlice {d L : ℕ} (G : SimpleGraph (Vertex d L)) (a : BoxOrigin d L)
    (i : Fin d) (c : Fin 100) : Prop :=
  ∀ u ∈ sliceVerts a i c, ∀ w ∈ sliceVerts a i c, (lattice d L).Adj u w → G.Adj u w

lemma cleanSlice_reachable {d L : ℕ} {G : SimpleGraph (Vertex d L)} {a : BoxOrigin d L}
    {i : Fin d} {c : Fin 100} (hclean : cleanSlice G a i c)
    {u w : Vertex d L} (hu : u ∈ sliceVerts a i c) (hw : w ∈ sliceVerts a i c) :
    G.Reachable u w := by
  suffices h : ∀ (n : ℕ) (u : Vertex d L), u ∈ sliceVerts a i c →
      ∑ j : Fin d, coordDist (u j).val (w j).val = n → G.Reachable u w from
    h _ u hu rfl
  intro n
  induction n with
  | zero =>
    intro u _ hsum
    have hall : ∀ j : Fin d, coordDist (u j).val (w j).val = 0 := fun j =>
      (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    have heq : u = w := funext fun j => Fin.ext ((coordDist_eq_zero).mp (hall j))
    subst heq; exact SimpleGraph.Reachable.refl u
  | succ n ih =>
    intro u hu hsum
    have hex : ∃ j : Fin d, coordDist (u j).val (w j).val ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin d, coordDist (u j).val (w j).val = 0 :=
        Finset.sum_eq_zero fun j _ => hall j
      omega
    obtain ⟨j, hjne⟩ := hex
    have huv_ne : (u j).val ≠ (w j).val := fun h => hjne (coordDist_eq_zero.mpr h)
    have hji : j ≠ i := by
      intro hEq; subst hEq
      have hui := (Finset.mem_filter.mp hu).2
      have hwi := (Finset.mem_filter.mp hw).2
      omega
    have hu_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hw_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hlt_or : (u j).val < (w j).val ∨ (w j).val < (u j).val := by omega
    let nextVal : ℕ := if (u j).val < (w j).val then (u j).val + 1 else (u j).val - 1
    have hnext_lt : nextVal < L := by
      dsimp only [nextVal]
      have := (u j).isLt; have := (w j).isLt
      split_ifs <;> omega
    let u' : Vertex d L := fun k => if k = j then ⟨nextVal, hnext_lt⟩ else u k
    have hu'_slice : u' ∈ sliceVerts a i c := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u', fun k => ?_⟩, ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          have := hu_box k; have := hw_box k
          have hu'k : (u' k).val = nextVal := by dsimp only [u']; rw [if_pos rfl]
          rw [hu'k]; dsimp only [nextVal]; split_ifs <;> omega
        · dsimp only [u']; rw [if_neg hkj]; exact hu_box k
      · dsimp only [u']; rw [if_neg hji.symm]; exact (Finset.mem_filter.mp hu).2
    have hadj_lat : (lattice d L).Adj u u' := by
      refine ⟨j, ?_, fun k hkj => ?_⟩
      · have hu'j : (u' j).val = nextVal := by dsimp only [u']; rw [if_pos rfl]
        rw [hu'j]; dsimp only [nextVal]
        rcases hlt_or with hlt | hgt
        · rw [if_pos hlt]; left; rfl
        · rw [if_neg (by omega)]; right; omega
      · dsimp only [u']; rw [if_neg hkj]
    have hadj_G : G.Adj u u' := hclean u hu u' hu'_slice hadj_lat
    have hdist_dec : ∑ k : Fin d, coordDist (u' k).val (w k).val = n := by
      have hdiff_j : coordDist (u' j).val (w j).val + 1 = coordDist (u j).val (w j).val := by
        have hu'j : (u' j).val = nextVal := by dsimp only [u']; rw [if_pos rfl]
        rw [hu'j]; dsimp only [nextVal, coordDist]
        rcases hlt_or with hlt | hgt
        · rw [if_pos hlt]; omega
        · rw [if_neg (by omega)]; omega
      have hsum_u := Finset.add_sum_erase Finset.univ
        (fun k => coordDist (u k).val (w k).val) (Finset.mem_univ j)
      have hsum_u' := Finset.add_sum_erase Finset.univ
        (fun k => coordDist (u' k).val (w k).val) (Finset.mem_univ j)
      have hrest : ∑ k ∈ Finset.univ.erase j, coordDist (u' k).val (w k).val =
          ∑ k ∈ Finset.univ.erase j, coordDist (u k).val (w k).val :=
        Finset.sum_congr rfl fun k hk => by
          dsimp only [u']; rw [if_neg (Finset.mem_erase.mp hk).1]
      omega
    exact hadj_G.reachable.trans (ih u' hu'_slice hdist_dec)

lemma card_dirty_slices_le {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hGood : GoodBoxes E₀ G) (a : BoxOrigin d L) (i : Fin d)
    [DecidablePred (fun c : Fin 100 => ¬ cleanSlice G a i c)] :
    ((Finset.univ : Finset (Fin 100)).filter (fun c => ¬ cleanSlice G a i c)).card ≤ E₀ := by
  haveI : DecidablePred (fun e : Edge d L => e ∉ G.edgeSet) := Classical.decPred _
  let Dirty := (Finset.univ : Finset (Fin 100)).filter (fun c => ¬ cleanSlice G a i c)
  let Closed := (boxBonds a).filter (fun e => e ∉ G.edgeSet)
  have hex : ∀ c : Fin 100, c ∈ Dirty →
      ∃ e ∈ Closed, ∀ v ∈ e, (v i).val = (a i).val + c.val := by
    intro c hc
    have hnot := (Finset.mem_filter.mp hc).2
    unfold cleanSlice at hnot
    push Not at hnot
    obtain ⟨u, hu, w, hw, hlat, hnotG⟩ := hnot
    refine ⟨s(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [bonds] using hlat
    · intro v hv
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact (Finset.mem_filter.mp hu).1
      · exact (Finset.mem_filter.mp hw).1
    · exact hnotG
    · intro v hv
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hw).2
  choose f hf_mem hf_coord using hex
  let g : Fin 100 → Edge d L := fun c => if hc : c ∈ Dirty then f c hc else s(fun _ => ⟨0, by
    have := (a i).isLt; omega⟩, fun _ => ⟨0, by have := (a i).isLt; omega⟩)
  have hmap : Set.MapsTo g (Dirty : Set (Fin 100)) (Closed : Set (Edge d L)) := by
    intro c hc
    have hc' : c ∈ Dirty := hc
    dsimp only [g]; rw [dif_pos hc']; exact hf_mem c hc'
  have hinj : Set.InjOn g (Dirty : Set (Fin 100)) := by
    intro c1 hc1 c2 hc2 heq
    have hc1' : c1 ∈ Dirty := hc1
    have hc2' : c2 ∈ Dirty := hc2
    dsimp only [g] at heq
    rw [dif_pos hc1', dif_pos hc2'] at heq
    have hne : ∃ v, v ∈ f c1 hc1' := by
      rcases f c1 hc1' with ⟨x, y⟩; exact ⟨x, by simp⟩
    obtain ⟨v, hv⟩ := hne
    have h1 := hf_coord c1 hc1' v hv
    have h2 := hf_coord c2 hc2' v (heq ▸ hv)
    exact Fin.ext (by omega)
  have hle1 : Dirty.card ≤ Closed.card := Finset.card_le_card_of_injOn g hmap hinj
  have hle2 : Closed.card ≤ E₀ := card_closed_boxBonds_le_of_goodBoxes hGood a
  exact le_trans hle1 hle2

lemma exists_cleanSlice_in {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hGood : GoodBoxes E₀ G) (a : BoxOrigin d L) (i : Fin d)
    {S : Finset (Fin 100)} (hS : E₀ < S.card) :
    ∃ c ∈ S, cleanSlice G a i c := by
  classical
  by_contra hall
  push Not at hall
  have hsub : S ⊆ (Finset.univ : Finset (Fin 100)).filter (fun c => ¬ cleanSlice G a i c) :=
    fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, hall c hc⟩
  have hle := le_trans (Finset.card_le_card hsub) (card_dirty_slices_le hGood a i)
  omega

lemma clean_slices_reachable_of_ne {d L : ℕ} {G : SimpleGraph (Vertex d L)}
    {a : BoxOrigin d L} {i j : Fin d} (hij : i ≠ j) {c1 c2 : Fin 100}
    (hc1 : cleanSlice G a i c1) (hc2 : cleanSlice G a j c2)
    {u w : Vertex d L} (hu : u ∈ sliceVerts a i c1) (hw : w ∈ sliceVerts a j c2) :
    G.Reachable u w := by
  let z : Vertex d L := fun k =>
    if k = i then ⟨(a i).val + c1.val, by have := (a i).isLt; have := c1.isLt; omega⟩
    else if k = j then ⟨(a j).val + c2.val, by have := (a j).isLt; have := c2.isLt; omega⟩
    else ⟨(a k).val, by have := (a k).isLt; omega⟩
  have hz_box : z ∈ boxVerts a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun k => ?_⟩
    dsimp only [z]
    split_ifs with h1 h2
    · subst h1; dsimp only; have := c1.isLt; omega
    · subst h2; dsimp only; have := c2.isLt; omega
    · dsimp only; omega
  have hz1 : z ∈ sliceVerts a i c1 := by
    refine Finset.mem_filter.mpr ⟨hz_box, ?_⟩
    dsimp only [z]; rw [if_pos rfl]
  have hz2 : z ∈ sliceVerts a j c2 := by
    refine Finset.mem_filter.mpr ⟨hz_box, ?_⟩
    dsimp only [z]; rw [if_neg hij.symm, if_pos rfl]
  exact (cleanSlice_reachable hc1 hu hz1).trans (cleanSlice_reachable hc2 hz2 hw)

lemma clean_slices_reachable {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : 2 ≤ d) (hE : E₀ < 100) (hGood : GoodBoxes E₀ G) (a : BoxOrigin d L)
    {i j : Fin d} {c1 c2 : Fin 100}
    (hc1 : cleanSlice G a i c1) (hc2 : cleanSlice G a j c2)
    {u w : Vertex d L} (hu : u ∈ sliceVerts a i c1) (hw : w ∈ sliceVerts a j c2) :
    G.Reachable u w := by
  by_cases hij : i = j
  · subst hij
    let k : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hik : i ≠ k := by
      intro h; dsimp only [k] at h
      split_ifs at h with hi0
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    obtain ⟨c3, _, hc3⟩ := exists_cleanSlice_in hGood a k (S := Finset.univ) (by simp; omega)
    let z : Vertex d L := fun m =>
      if m = k then ⟨(a k).val + c3.val, by have := (a k).isLt; have := c3.isLt; omega⟩
      else ⟨(a m).val, by have := (a m).isLt; omega⟩
    have hz : z ∈ sliceVerts a k c3 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun m => ?_⟩, ?_⟩
      · dsimp only [z]; split_ifs with hm
        · subst hm; dsimp only; have := c3.isLt; omega
        · dsimp only; omega
      · dsimp only [z]; rw [if_pos rfl]
    exact (clean_slices_reachable_of_ne hik hc1 hc3 hu hz).trans
      (clean_slices_reachable_of_ne hik.symm hc3 hc2 hz hw)
  · exact clean_slices_reachable_of_ne hij hc1 hc2 hu hw

lemma clean_slices_reachable_step {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : 2 ≤ d) (hE : E₀ + 1 < 100) (hGood : GoodBoxes E₀ G)
    {a b : BoxOrigin d L} {i₀ : Fin d}
    (hstep : (b i₀).val = (a i₀).val + 1) (hrest : ∀ k, k ≠ i₀ → b k = a k)
    {i j : Fin d} {c1 c2 : Fin 100}
    (hc1 : cleanSlice G a i c1) (hc2 : cleanSlice G b j c2)
    {u w : Vertex d L} (hu : u ∈ sliceVerts a i c1) (hw : w ∈ sliceVerts b j c2) :
    G.Reachable u w := by
  let S1 : Finset (Fin 100) := Finset.univ.filter (fun c : Fin 100 => 1 ≤ c.val)
  have hS1_card : S1.card = 99 := by
    have hcomp : S1 = Finset.univ.erase (0 : Fin 100) := by
      ext c; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]; omega
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  obtain ⟨ca, hca_mem, hca_clean⟩ := exists_cleanSlice_in hGood a i₀ (S := S1) (by omega)
  have hca_ge1 : 1 ≤ ca.val := (Finset.mem_filter.mp hca_mem).2
  let j₀ : Fin d := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀_ne : j₀ ≠ i₀ := by
    intro h; dsimp only [j₀] at h
    split_ifs at h with h0
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; simp at this; omega
  obtain ⟨cb, _, hcb_clean⟩ := exists_cleanSlice_in hGood b j₀ (S := Finset.univ) (by simp; omega)
  let z : Vertex d L := fun k =>
    if k = i₀ then ⟨(a i₀).val + ca.val, by have := (a i₀).isLt; have := ca.isLt; omega⟩
    else if k = j₀ then ⟨(b j₀).val + cb.val, by have := (b j₀).isLt; have := cb.isLt; omega⟩
    else ⟨(a k).val, by have := (a k).isLt; omega⟩
  have hza : z ∈ sliceVerts a i₀ ca := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun k => ?_⟩, ?_⟩
    · dsimp only [z]
      split_ifs with h1 h2
      · subst h1; dsimp only; have := ca.isLt; omega
      · subst h2; dsimp only; rw [hrest j₀ hj₀_ne]; have := cb.isLt; omega
      · dsimp only; omega
    · dsimp only [z]; rw [if_pos rfl]
  have hzb : z ∈ sliceVerts b j₀ cb := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun k => ?_⟩, ?_⟩
    · dsimp only [z]
      split_ifs with h1 h2
      · subst h1; dsimp only; have := ca.isLt; omega
      · subst h2; dsimp only; have := cb.isLt; omega
      · dsimp only; rw [hrest k h1]; omega
    · dsimp only [z]; rw [if_neg hj₀_ne, if_pos rfl]
  exact (clean_slices_reachable hd (by omega) hGood a hc1 hca_clean hu hza).trans
    (clean_slices_reachable hd (by omega) hGood b hcb_clean hc2 hzb hw)

lemma clean_slices_all_reachable {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : 2 ≤ d) (hL : 100 ≤ L) (hE : E₀ + 1 < 100) (hGood : GoodBoxes E₀ G) :
    ∃ vGiant : Vertex d L,
      ∀ (a : BoxOrigin d L) (i : Fin d) (c : Fin 100),
        cleanSlice G a i c → ∀ u ∈ sliceVerts a i c, G.Reachable vGiant u := by
  let origin0 : BoxOrigin d L := fun _ => ⟨0, by omega⟩
  let i0 : Fin d := ⟨0, by omega⟩
  obtain ⟨c0, _, hc0⟩ := exists_cleanSlice_in hGood origin0 i0 (S := Finset.univ) (by simp; omega)
  let vGiant : Vertex d L := fun k =>
    if k = i0 then ⟨c0.val, by have := c0.isLt; omega⟩ else ⟨0, by omega⟩
  have hvGiant : vGiant ∈ sliceVerts origin0 i0 c0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ vGiant, fun k => ?_⟩, ?_⟩
    · dsimp only [vGiant, origin0]; split_ifs with hk
      · dsimp only; have := c0.isLt; omega
      · dsimp only; omega
    · dsimp only [vGiant, origin0]; rw [if_pos rfl]; simp
  refine ⟨vGiant, ?_⟩
  suffices h : ∀ (n : ℕ) (a : BoxOrigin d L), (∑ k : Fin d, (a k).val = n) →
      ∀ (i : Fin d) (c : Fin 100), cleanSlice G a i c → ∀ u ∈ sliceVerts a i c,
        G.Reachable vGiant u from
    fun a => h _ a rfl
  intro n
  induction n with
  | zero =>
    intro a hsum i c hc u hu
    have ha0 : a = origin0 := by
      funext k
      have hk := (Finset.sum_eq_zero_iff.mp hsum) k (Finset.mem_univ k)
      exact Fin.ext hk
    subst ha0
    exact clean_slices_reachable hd (by omega) hGood origin0 hc0 hc hvGiant hu
  | succ n ih =>
    intro a hsum i c hc u hu
    have hex : ∃ k : Fin d, 0 < (a k).val := by
      by_contra hall; push Not at hall
      have h0 : ∑ k : Fin d, (a k).val = 0 :=
        Finset.sum_eq_zero fun k _ => by have := hall k; omega
      omega
    obtain ⟨k0, hk0⟩ := hex
    let a' : BoxOrigin d L := fun k =>
      if k = k0 then ⟨(a k0).val - 1, by have := (a k0).isLt; omega⟩ else a k
    have hsum' : ∑ k : Fin d, (a' k).val = n := by
      have hs1 := Finset.add_sum_erase Finset.univ (fun k => (a k).val) (Finset.mem_univ k0)
      have hs2 := Finset.add_sum_erase Finset.univ (fun k => (a' k).val) (Finset.mem_univ k0)
      have hrest : ∑ k ∈ Finset.univ.erase k0, (a' k).val =
          ∑ k ∈ Finset.univ.erase k0, (a k).val :=
        Finset.sum_congr rfl fun k hk => by dsimp only [a']; rw [if_neg (Finset.mem_erase.mp hk).1]
      have ha'k0 : (a' k0).val = (a k0).val - 1 := by dsimp only [a']; rw [if_pos rfl]
      omega
    obtain ⟨c', _, hc'⟩ := exists_cleanSlice_in hGood a' i0 (S := Finset.univ) (by simp; omega)
    let w' : Vertex d L := fun k =>
      if k = i0 then ⟨(a' i0).val + c'.val, by have := (a' i0).isLt; have := c'.isLt; omega⟩
      else ⟨(a' k).val, by have := (a' k).isLt; omega⟩
    have hw' : w' ∈ sliceVerts a' i0 c' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w', fun k => ?_⟩, ?_⟩
      · dsimp only [w']; split_ifs with hk
        · subst hk; dsimp only; have := c'.isLt; omega
        · dsimp only; omega
      · dsimp only [w']; rw [if_pos rfl]
    have hreach1 : G.Reachable vGiant w' := ih a' hsum' i0 c' hc' w' hw'
    have hstep : (a k0).val = (a' k0).val + 1 := by
      have ha'k0 : (a' k0).val = (a k0).val - 1 := by dsimp only [a']; rw [if_pos rfl]
      omega
    have hrest : ∀ k, k ≠ k0 → a k = a' k := fun k hk => by dsimp only [a']; rw [if_neg hk]
    exact hreach1.trans (clean_slices_reachable_step hd hE hGood hstep hrest hc' hc hw' hu)

lemma card_sliceVerts {d L : ℕ} (_hd : 1 ≤ d) (a : BoxOrigin d L) (i : Fin d) (c : Fin 100) :
    (sliceVerts a i c).card = 100 ^ (d - 1) := by
  let g : ({j : Fin d // j ≠ i} → Fin 100) → Vertex d L := fun f j =>
    if h : j = i then ⟨(a i).val + c.val, by have := (a i).isLt; have := c.isLt; omega⟩
    else ⟨(a j).val + (f ⟨j, h⟩).val, by have := (a j).isLt; have := (f ⟨j, h⟩).isLt; omega⟩
  have hcard_dom : (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin 100)).card = 100 ^ (d - 1) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_unique]
  rw [← hcard_dom]
  symm
  refine Finset.card_bij (fun f _ => g f) ?_ ?_ ?_
  · intro f _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
    · dsimp only [g]; split_ifs with h
      · subst h; dsimp only; have := c.isLt; omega
      · dsimp only; have := (f ⟨j, h⟩).isLt; omega
    · dsimp only [g]; rw [dif_pos rfl]
  · intro f1 _ f2 _ heq
    funext ⟨j, hj⟩
    have h := congrArg (fun v : Vertex d L => (v j).val) heq
    dsimp only [g] at h
    rw [dif_neg hj, dif_neg hj] at h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro v hv
    have hv_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hv_i := (Finset.mem_filter.mp hv).2
    refine ⟨fun j => ⟨(v j.1).val - (a j.1).val, by have := hv_box j.1; omega⟩,
      Finset.mem_univ _, ?_⟩
    funext j
    dsimp only [g]
    split_ifs with h
    · subst h; exact Fin.ext (by dsimp only; omega)
    · have := (hv_box j).1; exact Fin.ext (by dsimp only; omega)

lemma giant_gt_half {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : d = 2 ∨ d = 3) (hL : 1000 ≤ L) (hE : E₀ ≤ 22) (hGood : GoodBoxes E₀ G) :
    ∃ vGiant : Vertex d L,
      L ^ d < 2 * (component G vGiant).card ∧
      ∀ (a : BoxOrigin d L) (i : Fin d) (c : Fin 100),
        cleanSlice G a i c → ∀ u ∈ sliceVerts a i c, u ∈ component G vGiant := by
  classical
  have hd2 : 2 ≤ d := by rcases hd with rfl | rfl <;> omega
  obtain ⟨vGiant, hvGiant⟩ := clean_slices_all_reachable hd2 (by omega) (by omega) hGood
  refine ⟨vGiant, ?_, fun a i c hc u hu => mem_component_iff.mpr (hvGiant a i c hc u hu)⟩
  let m := L / 100
  have hm_ge10 : 10 ≤ m := by dsimp only [m]; omega
  let i0 : Fin d := ⟨0, by omega⟩
  let orig : (Fin d → Fin m) → BoxOrigin d L := fun t k =>
    ⟨100 * (t k).val, by have := (t k).isLt; dsimp only [m] at *; omega⟩
  let piece : (Fin d → Fin m) → Finset (Vertex d L) := fun t =>
    ((Finset.univ : Finset (Fin 100)).filter (fun c => cleanSlice G (orig t) i0 c)).biUnion
      (fun c => sliceVerts (orig t) i0 c)
  have hpiece_sub : ∀ t, piece t ⊆ component G vGiant := by
    intro t u hu
    rcases Finset.mem_biUnion.mp hu with ⟨c, hc, hu_s⟩
    exact mem_component_iff.mpr (hvGiant (orig t) i0 c (Finset.mem_filter.mp hc).2 u hu_s)
  have hpiece_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Fin m)) piece := by
    intro t1 _ t2 _ hne
    change Disjoint (piece t1) (piece t2)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_biUnion.mp hu1 with ⟨c1, _, hu1'⟩
    rcases Finset.mem_biUnion.mp hu2 with ⟨c2, _, hu2'⟩
    have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1').1).2
    have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2').1).2
    apply hne
    funext k
    have h1 := hb1 k
    have h2 := hb2 k
    dsimp only [orig] at h1 h2
    exact Fin.ext (by omega)
  have hpiece_card : ∀ t, 78 * 100 ^ (d - 1) ≤ (piece t).card := by
    intro t
    have hdisj_c : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin 100)).filter (fun c => cleanSlice G (orig t) i0 c) : Set (Fin 100))
        (fun c => sliceVerts (orig t) i0 c) := by
      intro c1 _ c2 _ hne
      change Disjoint (sliceVerts (orig t) i0 c1) (sliceVerts (orig t) i0 c2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      exact hne (Fin.ext (by omega))
    rw [Finset.card_biUnion hdisj_c]
    have hconst : ∀ c ∈ (Finset.univ : Finset (Fin 100)).filter (fun c => cleanSlice G (orig t) i0 c),
        (sliceVerts (orig t) i0 c).card = 100 ^ (d - 1) :=
      fun c _ => card_sliceVerts (by omega) (orig t) i0 c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hclean_ge : 78 ≤ ((Finset.univ : Finset (Fin 100)).filter
        (fun c => cleanSlice G (orig t) i0 c)).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 100))) (p := fun c => cleanSlice G (orig t) i0 c)
      have hdirty := card_dirty_slices_le hGood (orig t) i0
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    exact Nat.mul_le_mul_right _ hclean_ge
  have hgiant_ge : m ^ d * (78 * 100 ^ (d - 1)) ≤ (component G vGiant).card := by
    have hunion_sub : (Finset.univ : Finset (Fin d → Fin m)).biUnion piece ⊆ component G vGiant :=
      Finset.biUnion_subset.mpr fun t _ => hpiece_sub t
    calc m ^ d * (78 * 100 ^ (d - 1))
        = ∑ _t : Fin d → Fin m, 78 * 100 ^ (d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ t : Fin d → Fin m, (piece t).card := Finset.sum_le_sum fun t _ => hpiece_card t
      _ = ((Finset.univ : Finset (Fin d → Fin m)).biUnion piece).card :=
            (Finset.card_biUnion hpiece_disj).symm
      _ ≤ (component G vGiant).card := Finset.card_le_card hunion_sub
  have hL_lt : L < 100 * (m + 1) := by dsimp only [m]; omega
  rcases hd with rfl | rfl
  · have hL2 : L ^ 2 < (100 * (m + 1)) ^ 2 := Nat.pow_lt_pow_left hL_lt (by norm_num)
    norm_num at hgiant_ge
    nlinarith
  · have hL3 : L ^ 3 < (100 * (m + 1)) ^ 3 := Nat.pow_lt_pow_left hL_lt (by norm_num)
    norm_num at hgiant_ge
    nlinarith

lemma firstExit {V : Type*} {G : SimpleGraph V} {B : Set V} :
    ∀ {x y : V} (p : G.Walk x y), x ∈ B → (∃ z ∈ p.support, z ∉ B) →
      ∃ u u', u ∈ B ∧ u' ∉ B ∧ G.Adj u u' ∧ ∃ q : G.Walk x u, ∀ z ∈ q.support, z ∈ B
  | _, _, .nil, hx, ⟨z, hz, hzB⟩ => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact absurd hx hzB
  | x, _, .cons (v := y) hxy p', hx, ⟨z, hz, hzB⟩ => by
      by_cases hy : y ∈ B
      · have hz' : ∃ z ∈ p'.support, z ∉ B := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hmem
          · exact absurd hx hzB
          · exact ⟨z, hmem, hzB⟩
        obtain ⟨u, u', hu, hu', hadj, q, hq⟩ := firstExit p' hy hz'
        exact ⟨u, u', hu, hu', hadj, .cons hxy q, fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hx
          · exact hq w hw'⟩
      · exact ⟨x, y, hx, hy, hxy, .nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          subst hw; exact hx⟩

lemma walk_coord_interval {d L : ℕ} {G : SimpleGraph (Vertex d L)} (hG : G ≤ lattice d L)
    (i : Fin d) :
    ∀ {x y : Vertex d L} (q : G.Walk x y) (t : ℕ),
      min (x i).val (y i).val ≤ t → t ≤ max (x i).val (y i).val →
      ∃ z ∈ q.support, (z i).val = t
  | x, _, .nil, t, hlo, hhi => by
      refine ⟨x, by simp, ?_⟩
      simp only [min_self, max_self] at hlo hhi; omega
  | x, zEnd, .cons (v := y) hxy q', t, hlo, hhi => by
      by_cases ht : t = (x i).val
      · exact ⟨x, by simp [SimpleGraph.Walk.support_cons], ht.symm⟩
      · have hstep : coordDist (x i).val (y i).val ≤ 1 := by
          rcases hG hxy with ⟨j, hj, hrest⟩
          by_cases hji : j = i
          · subst hji; unfold coordDist; rcases hj with h | h <;> omega
          · rw [hrest i (Ne.symm hji), coordDist_self]; omega
        unfold coordDist at hstep
        have hlo' : min (y i).val (zEnd i).val ≤ t := by omega
        have hhi' : t ≤ max (y i).val (zEnd i).val := by omega
        obtain ⟨z, hz, hzt⟩ := walk_coord_interval hG i q' t hlo' hhi'
        exact ⟨z, by simp [SimpleGraph.Walk.support_cons, hz], hzt⟩

lemma small_component_diam_le {d L E₀ : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : d = 2 ∨ d = 3) (hL : 1000 ≤ L) (hE : E₀ ≤ 22)
    (hG : G ≤ lattice d L) (hGood : GoodBoxes E₀ G)
    {v₀ : Vertex d L} (hsmall : 2 * (component G v₀).card ≤ L ^ d) :
    ∀ w ∈ component G v₀, ∀ i : Fin d, coordDist (w i).val (v₀ i).val ≤ E₀ := by
  classical
  obtain ⟨vGiant, hgiant_gt, hgiant_clean⟩ := giant_gt_half hd hL hE hGood
  have hnot_giant : ∀ w ∈ component G v₀, w ∉ component G vGiant := by
    intro w hw hwg
    have hr1 : G.Reachable v₀ w := mem_component_iff.mp hw
    have hr2 : G.Reachable vGiant w := mem_component_iff.mp hwg
    have heq : component G v₀ = component G vGiant := by
      ext x; rw [mem_component_iff, mem_component_iff]
      exact ⟨fun hx => (hr2.trans hr1.symm).trans hx, fun hx => (hr1.trans hr2.symm).trans hx⟩
    rw [heq] at hsmall
    omega
  -- Center a 100-box around v₀, clamped to [0, L - 100]
  let a : BoxOrigin d L := fun i =>
    ⟨min ((v₀ i).val - 50) (L - 100), by omega⟩
  have hv₀_in : v₀ ∈ boxVerts a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, fun i => ?_⟩
    dsimp only [a]; have := (v₀ i).isLt; omega
  have ha_lo : ∀ i : Fin d, 0 < (a i).val → (a i).val + 50 ≤ (v₀ i).val := by
    intro i hpos; dsimp only [a] at hpos ⊢; omega
  have ha_hi : ∀ i : Fin d, (a i).val + 100 < L → (v₀ i).val ≤ (a i).val + 50 := by
    intro i hlt; dsimp only [a] at hlt ⊢; omega
  -- Any walk from v₀ staying inside boxVerts a has coordinate span ≤ E₀
  have hwalk_dist : ∀ {u : Vertex d L} (q : G.Walk v₀ u),
      (∀ z ∈ q.support, z ∈ boxVerts a) →
      ∀ i : Fin d, coordDist (u i).val (v₀ i).val ≤ E₀ := by
    intro u q hq i
    let I := Finset.Icc (min (v₀ i).val (u i).val) (max (v₀ i).val (u i).val)
    let Dirty := (Finset.univ : Finset (Fin 100)).filter (fun c => ¬ cleanSlice G a i c)
    let f : ℕ → Fin 100 := fun t =>
      if h : t - (a i).val < 100 then ⟨t - (a i).val, h⟩ else ⟨0, by decide⟩
    have hmap : Set.MapsTo f (I : Set ℕ) (Dirty : Set (Fin 100)) := by
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      obtain ⟨z, hz_supp, hzt⟩ := walk_coord_interval hG i q t ht'.1 ht'.2
      have hz_box : z ∈ boxVerts a := hq z hz_supp
      have hz_bd := (Finset.mem_filter.mp hz_box).2 i
      have hlt : t - (a i).val < 100 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hclean => ?_⟩
      have hz_slice : z ∈ sliceVerts a i (f t) := by
        refine Finset.mem_filter.mpr ⟨hz_box, ?_⟩
        dsimp only [f]; rw [dif_pos hlt]; dsimp only; omega
      have hz_giant : z ∈ component G vGiant := hgiant_clean a i (f t) hclean z hz_slice
      have hz_comp : z ∈ component G v₀ :=
        mem_component_iff.mpr (SimpleGraph.Walk.reachable (q.takeUntil z hz_supp))
      exact hnot_giant z hz_comp hz_giant
    have hinj : Set.InjOn f (I : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have ht1' := Finset.mem_Icc.mp ht1
      have ht2' := Finset.mem_Icc.mp ht2
      obtain ⟨z1, hz1, hzt1⟩ := walk_coord_interval hG i q t1 ht1'.1 ht1'.2
      obtain ⟨z2, hz2, hzt2⟩ := walk_coord_interval hG i q t2 ht2'.1 ht2'.2
      have hb1 := (Finset.mem_filter.mp (hq z1 hz1)).2 i
      have hb2 := (Finset.mem_filter.mp (hq z2 hz2)).2 i
      have h1 : t1 - (a i).val < 100 := by omega
      have h2 : t2 - (a i).val < 100 := by omega
      dsimp only [f] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    have hcard_le : I.card ≤ E₀ :=
      le_trans (Finset.card_le_card_of_injOn f hmap hinj) (card_dirty_slices_le hGood a i)
    have hIcard : I.card = max (v₀ i).val (u i).val + 1 - min (v₀ i).val (u i).val := by
      dsimp only [I]; rw [Nat.card_Icc]
    unfold coordDist; omega
  -- No walk from v₀ in G can leave boxVerts a
  intro w hw i
  obtain ⟨p⟩ := mem_component_iff.mp hw
  have hstay : ∀ z ∈ p.support, z ∈ boxVerts a := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, u', hu, hu', hadj, q, hq⟩ :=
      firstExit (B := (boxVerts a : Set (Vertex d L))) p hv₀_in hnot
    have hnot_all : ¬ ∀ j : Fin d, (a j).val ≤ (u' j).val ∧ (u' j).val < (a j).val + 100 := by
      intro hall
      exact hu' (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hall⟩)
    push Not at hnot_all
    obtain ⟨j, hj⟩ := hnot_all
    have hu_j := (Finset.mem_filter.mp hu).2 j
    have hdist_u := hwalk_dist q hq j
    have hstep_j : coordDist (u j).val (u' j).val ≤ 1 := by
      rcases hG hadj with ⟨k, hk, hrest⟩
      by_cases hkj : k = j
      · subst hkj; unfold coordDist; rcases hk with h | h <;> omega
      · rw [hrest j (Ne.symm hkj), coordDist_self]; omega
    unfold coordDist at hdist_u hstep_j
    by_cases hlow : (u' j).val < (a j).val
    · have hpos : 0 < (a j).val := by omega
      have h50 := ha_lo j hpos
      omega
    · have hhi_u' : (a j).val + 100 ≤ (u' j).val := hj (by omega)
      have hlt_L : (a j).val + 100 < L := by have := (u' j).isLt; omega
      have h50 := ha_hi j hlt_L
      omega
  exact hwalk_dist p hstay i

noncomputable def bdry {d L : ℕ} (V : Finset (Vertex d L)) : Finset (Edge d L) := by
  classical exact (bonds d L).filter (fun e => ∃ u ∈ V, ∃ w ∉ V, e = s(u, w))

lemma bdry_closed_of_component {d L : ℕ} {G : SimpleGraph (Vertex d L)}
    (v₀ : Vertex d L) :
    ∀ e ∈ bdry (component G v₀), e ∉ G.edgeSet := by
  classical
  intro e he hmem
  rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, w, hw, rfl⟩
  have hadj : G.Adj u w := hmem
  exact hw (mem_component_iff.mpr ((mem_component_iff.mp hu).trans hadj.reachable))

def touchDir {d L : ℕ} (V : Finset (Vertex d L)) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ w ∈ V, (w i).val = 0 ∨ (w i).val + 1 = L)

def proj {d L : ℕ} (i : Fin d) (v : Vertex d L) : {j : Fin d // j ≠ i} → Fin L :=
  fun j => v j.1

def projSet {d L : ℕ} (i : Fin d) (V : Finset (Vertex d L)) :
    Finset ({j : Fin d // j ≠ i} → Fin L) :=
  V.image (proj i)

lemma card_projSet_pos {d L : ℕ} {V : Finset (Vertex d L)} (hV : V.Nonempty) (i : Fin d) :
    1 ≤ (projSet i V).card := by
  obtain ⟨v, hv⟩ := hV
  exact Finset.card_pos.mpr ⟨proj i v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

noncomputable def dirBdry {d L : ℕ} (V : Finset (Vertex d L)) (i : Fin d) : Finset (Edge d L) := by
  classical
  exact (bdry V).filter (fun e => ∃ u ∈ V, ∃ w ∉ V, e = s(u, w) ∧ ∀ j, j ≠ i → u j = w j)

lemma sym2_eq_of_mem_notMem {α : Type*} {V : Finset α} {u1 u2 w1 w2 : α}
    (hu1 : u1 ∈ V) (_hw1 : w1 ∉ V) (hu2 : u2 ∈ V) (hw2 : w2 ∉ V)
    (heq : s(u1, w1) = s(u2, w2)) : u1 = u2 ∧ w1 = w2 := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hu1 hw2

lemma card_bdry_ge_proj_sum {d L : ℕ} {V : Finset (Vertex d L)} {v₀ : Vertex d L}
    (hL : 1000 ≤ L) (hdiam : ∀ w ∈ V, ∀ i : Fin d, coordDist (w i).val (v₀ i).val ≤ 22) :
    ∑ i : Fin d, (if i ∈ touchDir V then (projSet i V).card else 2 * (projSet i V).card) ≤
      (bdry V).card := by
  classical
  -- Step 1: dirBdry V i are pairwise disjoint subsets of bdry V
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) (dirBdry V) := by
    intro i1 _ i2 _ hne
    change Disjoint (dirBdry V i1) (dirBdry V i2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (Finset.mem_filter.mp he1).2 with ⟨u1, hu1, w1, hw1, rfl, hrest1⟩
    rcases (Finset.mem_filter.mp he2).2 with ⟨u2, hu2, w2, hw2, heq, hrest2⟩
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
    have huw : u1 ≠ w1 := fun h => hw1 (h ▸ hu1)
    apply huw
    funext j
    by_cases hj : j = i1
    · subst hj; exact hrest2 j hne
    · exact hrest1 j hj
  have hsum_dir : ∑ i : Fin d, (dirBdry V i).card ≤ (bdry V).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
  -- Step 2: For each i, construct lower and upper fiber-exit edges
  have hfiber_lo : ∀ (i : Fin d), (∀ w ∈ V, 0 < (w i).val) →
      ∀ z ∈ projSet i V, ∃ u ∈ V, ∃ w ∉ V,
        proj i u = z ∧ (w i).val + 1 = (u i).val ∧ (∀ j, j ≠ i → w j = u j) ∧
        s(u, w) ∈ dirBdry V i := by
    intro i hpos z hz
    let F := (V.filter (fun v => proj i v = z)).image (fun v => (v i).val)
    have hFne : F.Nonempty := by
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact ⟨(v i).val, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩⟩
    let m := F.min' hFne
    have hm_mem : m ∈ F := Finset.min'_mem F hFne
    rcases Finset.mem_image.mp hm_mem with ⟨u, hu_f, hum⟩
    rcases Finset.mem_filter.mp hu_f with ⟨huV, huz⟩
    have hu_pos : 0 < (u i).val := hpos u huV
    let w : Vertex d L := fun j =>
      if j = i then ⟨(u i).val - 1, by have := (u i).isLt; omega⟩ else u j
    have hw_notV : w ∉ V := by
      intro hwV
      have hw_proj : proj i w = z := by
        funext ⟨j, hj⟩; dsimp only [proj, w]; rw [if_neg hj]; exact congrFun huz ⟨j, hj⟩
      have hwm_in : (w i).val ∈ F :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwV, hw_proj⟩, rfl⟩
      have hle := Finset.min'_le F (w i).val hwm_in
      have hwi : (w i).val = (u i).val - 1 := by dsimp only [w]; rw [if_pos rfl]
      omega
    have hlat : (lattice d L).Adj u w := by
      refine ⟨i, Or.inr ?_, fun j hj => ?_⟩
      · dsimp only [w]; rw [if_pos rfl]; dsimp only; omega
      · dsimp only [w]; rw [if_neg hj]
    have hmem_dir : s(u, w) ∈ dirBdry V i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [bonds] using hlat,
        ⟨u, huV, w, hw_notV, rfl⟩⟩, ⟨u, huV, w, hw_notV, rfl, fun j hj => by
          dsimp only [w]; rw [if_neg hj]⟩⟩
    refine ⟨u, huV, w, hw_notV, huz, ?_, fun j hj => ?_, hmem_dir⟩
    · dsimp only [w]; rw [if_pos rfl]; dsimp only; omega
    · dsimp only [w]; rw [if_neg hj]
  have hfiber_hi : ∀ (i : Fin d), (∀ w ∈ V, (w i).val + 1 < L) →
      ∀ z ∈ projSet i V, ∃ u ∈ V, ∃ w ∉ V,
        proj i u = z ∧ (u i).val + 1 = (w i).val ∧ (∀ j, j ≠ i → w j = u j) ∧
        s(u, w) ∈ dirBdry V i := by
    intro i hlt z hz
    let F := (V.filter (fun v => proj i v = z)).image (fun v => (v i).val)
    have hFne : F.Nonempty := by
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact ⟨(v i).val, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩⟩
    let m := F.max' hFne
    have hm_mem : m ∈ F := Finset.max'_mem F hFne
    rcases Finset.mem_image.mp hm_mem with ⟨u, hu_f, hum⟩
    rcases Finset.mem_filter.mp hu_f with ⟨huV, huz⟩
    have hu_lt : (u i).val + 1 < L := hlt u huV
    let w : Vertex d L := fun j =>
      if j = i then ⟨(u i).val + 1, hu_lt⟩ else u j
    have hw_notV : w ∉ V := by
      intro hwV
      have hw_proj : proj i w = z := by
        funext ⟨j, hj⟩; dsimp only [proj, w]; rw [if_neg hj]; exact congrFun huz ⟨j, hj⟩
      have hwm_in : (w i).val ∈ F :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwV, hw_proj⟩, rfl⟩
      have hle := Finset.le_max' F (w i).val hwm_in
      have hwi : (w i).val = (u i).val + 1 := by dsimp only [w]; rw [if_pos rfl]
      omega
    have hlat : (lattice d L).Adj u w := by
      refine ⟨i, Or.inl ?_, fun j hj => ?_⟩
      · dsimp only [w]; rw [if_pos rfl]
      · dsimp only [w]; rw [if_neg hj]
    have hmem_dir : s(u, w) ∈ dirBdry V i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [bonds] using hlat,
        ⟨u, huV, w, hw_notV, rfl⟩⟩, ⟨u, huV, w, hw_notV, rfl, fun j hj => by
          dsimp only [w]; rw [if_neg hj]⟩⟩
    refine ⟨u, huV, w, hw_notV, huz, ?_, fun j hj => ?_, hmem_dir⟩
    · dsimp only [w]; rw [if_pos rfl]
    · dsimp only [w]; rw [if_neg hj]
  -- Step 3: Per-coordinate lower bound
  have hper_dir : ∀ i : Fin d,
      (if i ∈ touchDir V then (projSet i V).card else 2 * (projSet i V).card) ≤
        (dirBdry V i).card := by
    intro i
    by_cases hi : i ∈ touchDir V
    · rw [if_pos hi]
      -- V cannot touch BOTH 0 and L-1 because diam ≤ 22 and L ≥ 1000
      have hnot_both : (∀ w ∈ V, 0 < (w i).val) ∨ (∀ w ∈ V, (w i).val + 1 < L) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨w1, hw1, h1⟩, ⟨w2, hw2, h2⟩⟩ := hboth
        have hd1 := hdiam w1 hw1 i
        have hd2 := hdiam w2 hw2 i
        unfold coordDist at hd1 hd2
        have := (w2 i).isLt
        omega
      rcases hnot_both with hpos | hlt
      · have hex : ∀ z, z ∈ projSet i V →
            ∃ e ∈ dirBdry V i, ∃ u ∈ V, ∃ w ∉ V, e = s(u, w) ∧ proj i u = z := by
          intro z hz
          obtain ⟨u, hu, w, hw, huz, _, _, hmem⟩ := hfiber_lo i hpos z hz
          exact ⟨s(u, w), hmem, u, hu, w, hw, rfl, huz⟩
        choose f hf_mem hf_u using hex
        let g : ({j : Fin d // j ≠ i} → Fin L) → Edge d L := fun z =>
          if hz : z ∈ projSet i V then f z hz else s(v₀, v₀)
        refine Finset.card_le_card_of_injOn g (fun z hz => by
          have hz' : z ∈ projSet i V := hz
          dsimp only [g]; rw [dif_pos hz']; exact hf_mem z hz') ?_
        intro z1 hz1 z2 hz2 heq
        have hz1' : z1 ∈ projSet i V := hz1
        have hz2' : z2 ∈ projSet i V := hz2
        dsimp only [g] at heq; rw [dif_pos hz1', dif_pos hz2'] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, hp1⟩ := hf_u z1 hz1'
        obtain ⟨u2, hu2, w2, hw2, he2, hp2⟩ := hf_u z2 hz2'
        rw [he1, he2] at heq
        obtain ⟨rfl, _⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        rw [← hp1, ← hp2]
      · have hex : ∀ z, z ∈ projSet i V →
            ∃ e ∈ dirBdry V i, ∃ u ∈ V, ∃ w ∉ V, e = s(u, w) ∧ proj i u = z := by
          intro z hz
          obtain ⟨u, hu, w, hw, huz, _, _, hmem⟩ := hfiber_hi i hlt z hz
          exact ⟨s(u, w), hmem, u, hu, w, hw, rfl, huz⟩
        choose f hf_mem hf_u using hex
        let g : ({j : Fin d // j ≠ i} → Fin L) → Edge d L := fun z =>
          if hz : z ∈ projSet i V then f z hz else s(v₀, v₀)
        refine Finset.card_le_card_of_injOn g (fun z hz => by
          have hz' : z ∈ projSet i V := hz
          dsimp only [g]; rw [dif_pos hz']; exact hf_mem z hz') ?_
        intro z1 hz1 z2 hz2 heq
        have hz1' : z1 ∈ projSet i V := hz1
        have hz2' : z2 ∈ projSet i V := hz2
        dsimp only [g] at heq; rw [dif_pos hz1', dif_pos hz2'] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, hp1⟩ := hf_u z1 hz1'
        obtain ⟨u2, hu2, w2, hw2, he2, hp2⟩ := hf_u z2 hz2'
        rw [he1, he2] at heq
        obtain ⟨rfl, _⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        rw [← hp1, ← hp2]
    · rw [if_neg hi]
      have hpos : ∀ w ∈ V, 0 < (w i).val := by
        intro w hw
        by_contra h0
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨w, hw, Or.inl (by omega)⟩⟩)
      have hlt : ∀ w ∈ V, (w i).val + 1 < L := by
        intro w hw
        by_contra h1
        have := (w i).isLt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨w, hw, Or.inr (by omega)⟩⟩)
      have hex_lo : ∀ z, z ∈ projSet i V →
          ∃ e ∈ dirBdry V i, ∃ u ∈ V, ∃ w ∉ V,
            e = s(u, w) ∧ proj i u = z ∧ (w i).val + 1 = (u i).val := by
        intro z hz
        obtain ⟨u, hu, w, hw, huz, hstep, _, hmem⟩ := hfiber_lo i hpos z hz
        exact ⟨s(u, w), hmem, u, hu, w, hw, rfl, huz, hstep⟩
      have hex_hi : ∀ z, z ∈ projSet i V →
          ∃ e ∈ dirBdry V i, ∃ u ∈ V, ∃ w ∉ V,
            e = s(u, w) ∧ proj i u = z ∧ (u i).val + 1 = (w i).val := by
        intro z hz
        obtain ⟨u, hu, w, hw, huz, hstep, _, hmem⟩ := hfiber_hi i hlt z hz
        exact ⟨s(u, w), hmem, u, hu, w, hw, rfl, huz, hstep⟩
      choose flo hflo_mem hflo_u using hex_lo
      choose fhi hfhi_mem hfhi_u using hex_hi
      let S := projSet i V ×ˢ (Finset.univ : Finset Bool)
      let g : ({j : Fin d // j ≠ i} → Fin L) × Bool → Edge d L := fun p =>
        if hz : p.1 ∈ projSet i V then (if p.2 then fhi p.1 hz else flo p.1 hz) else s(v₀, v₀)
      have hScard : S.card = 2 * (projSet i V).card := by
        dsimp only [S]; rw [Finset.card_product]; simp [mul_comm]
      rw [← hScard]
      refine Finset.card_le_card_of_injOn g (fun p hp => by
        have hz := (Finset.mem_product.mp hp).1
        dsimp only [g]; rw [dif_pos hz]; split_ifs
        · exact hfhi_mem p.1 hz
        · exact hflo_mem p.1 hz) ?_
      intro ⟨z1, b1⟩ hp1 ⟨z2, b2⟩ hp2 heq
      have hz1 := (Finset.mem_product.mp hp1).1
      have hz2 := (Finset.mem_product.mp hp2).1
      dsimp only [g] at heq
      rw [dif_pos hz1, dif_pos hz2] at heq
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, hpr1, _⟩ := hflo_u z1 hz1
        obtain ⟨u2, hu2, w2, hw2, he2, hpr2, _⟩ := hflo_u z2 hz2
        rw [he1, he2] at heq
        obtain ⟨rfl, _⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        exact Prod.ext (hpr1.symm.trans hpr2) rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, _, hs1⟩ := hflo_u z1 hz1
        obtain ⟨u2, hu2, w2, hw2, he2, _, hs2⟩ := hfhi_u z2 hz2
        rw [he1, he2] at heq
        obtain ⟨rfl, rfl⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, _, hs1⟩ := hfhi_u z1 hz1
        obtain ⟨u2, hu2, w2, hw2, he2, _, hs2⟩ := hflo_u z2 hz2
        rw [he1, he2] at heq
        obtain ⟨rfl, rfl⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        omega
      · simp only [↓reduceIte] at heq
        obtain ⟨u1, hu1, w1, hw1, he1, hpr1, _⟩ := hfhi_u z1 hz1
        obtain ⟨u2, hu2, w2, hw2, he2, hpr2, _⟩ := hfhi_u z2 hz2
        rw [he1, he2] at heq
        obtain ⟨rfl, _⟩ := sym2_eq_of_mem_notMem hu1 hw1 hu2 hw2 heq
        exact Prod.ext (hpr1.symm.trans hpr2) rfl
  exact le_trans (Finset.sum_le_sum fun i _ => hper_dir i) hsum_dir

lemma loomis_whitney_2d {L : ℕ} (V : Finset (Vertex 2 L)) :
    V.card ≤ (projSet (0 : Fin 2) V).card * (projSet (1 : Fin 2) V).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun v => (proj (0 : Fin 2) v, proj (1 : Fin 2) v))
    (fun v hv => Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩) ?_
  intro u _ w _ heq
  simp only [Prod.mk.injEq] at heq
  funext i
  fin_cases i
  · exact congrFun heq.2 ⟨0, by decide⟩
  · exact congrFun heq.1 ⟨1, by decide⟩

lemma loomis_whitney_3d {L : ℕ} (V : Finset (Vertex 3 L)) :
    V.card ^ 2 ≤ (projSet (0 : Fin 3) V).card * (projSet (1 : Fin 3) V).card *
      (projSet (2 : Fin 3) V).card := by
  classical
  -- Transport to Fin L × Fin L × Fin L for clean Cauchy–Schwarz
  let to3 : Vertex 3 L → Fin L × Fin L × Fin L := fun v => (v 0, v 1, v 2)
  have hto3_inj : Function.Injective to3 := by
    intro u w h
    simp only [to3, Prod.mk.injEq] at h
    funext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let S := V.image to3
  have hScard : S.card = V.card := Finset.card_image_of_injective V hto3_inj
  let Pyz := S.image (fun p => (p.2.1, p.2.2))
  let Pxz := S.image (fun p => (p.1, p.2.2))
  let Pxy := S.image (fun p => (p.1, p.2.1))
  have hPyz_le : Pyz.card ≤ (projSet (0 : Fin 3) V).card := by
    let f : ({j : Fin 3 // j ≠ 0} → Fin L) → Fin L × Fin L :=
      fun g => (g ⟨1, by decide⟩, g ⟨2, by decide⟩)
    have hsub : Pyz ⊆ (projSet (0 : Fin 3) V).image f := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact Finset.mem_image.mpr ⟨proj 0 v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hPxz_le : Pxz.card ≤ (projSet (1 : Fin 3) V).card := by
    let f : ({j : Fin 3 // j ≠ 1} → Fin L) → Fin L × Fin L :=
      fun g => (g ⟨0, by decide⟩, g ⟨2, by decide⟩)
    have hsub : Pxz ⊆ (projSet (1 : Fin 3) V).image f := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact Finset.mem_image.mpr ⟨proj 1 v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hPxy_le : Pxy.card ≤ (projSet (2 : Fin 3) V).card := by
    let f : ({j : Fin 3 // j ≠ 2} → Fin L) → Fin L × Fin L :=
      fun g => (g ⟨0, by decide⟩, g ⟨1, by decide⟩)
    have hsub : Pxy ⊆ (projSet (2 : Fin 3) V).image f := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact Finset.mem_image.mpr ⟨proj 2 v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- Prove (S.card : ℝ)^2 ≤ Pyz.card * Pxz.card * Pxy.card via two applications of Cauchy–Schwarz
  let ay : Fin L → ℝ := fun y => ∑ z : Fin L, if (y, z) ∈ Pyz then (1 : ℝ) else 0
  let bx : Fin L → ℝ := fun x => ∑ z : Fin L, if (x, z) ∈ Pxz then (1 : ℝ) else 0
  have hay_nn : ∀ y, 0 ≤ ay y := fun y =>
    Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
  have hbx_nn : ∀ x, 0 ≤ bx x := fun x =>
    Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
  have hsum_ay : ∑ y : Fin L, ay y = (Pyz.card : ℝ) := by
    dsimp only [ay]
    rw [← Finset.sum_product']
    have hprod : (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)) = Finset.univ :=
      Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p; simp
  have hsum_bx : ∑ x : Fin L, bx x = (Pxz.card : ℝ) := by
    dsimp only [bx]
    rw [← Finset.sum_product']
    have hprod : (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)) = Finset.univ :=
      Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p; simp
  have hfiber_le : ∀ p : Fin L × Fin L,
      (∑ z : Fin L, if (p.1, p.2, z) ∈ S then (1 : ℝ) else 0) ≤ Real.sqrt (ay p.2 * bx p.1) := by
    intro ⟨x, y⟩
    have hle1 : (∑ z : Fin L, if (x, y, z) ∈ S then (1 : ℝ) else 0) ≤
        ∑ z : Fin L, (if (y, z) ∈ Pyz then (1 : ℝ) else 0) * (if (x, z) ∈ Pxz then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hmem : (x, y, z) ∈ S
      · have hyz : (y, z) ∈ Pyz := Finset.mem_image.mpr ⟨(x, y, z), hmem, rfl⟩
        have hxz : (x, z) ∈ Pxz := Finset.mem_image.mpr ⟨(x, y, z), hmem, rfl⟩
        simp [hmem, hyz, hxz]
      · rw [if_neg hmem]; positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun z => if (y, z) ∈ Pyz then (1 : ℝ) else 0)
      (fun z => if (x, z) ∈ Pxz then (1 : ℝ) else 0)
    have hsq_a : ∑ z : Fin L, (if (y, z) ∈ Pyz then (1 : ℝ) else 0) ^ 2 = ay y :=
      Finset.sum_congr rfl fun z _ => by split_ifs <;> norm_num
    have hsq_b : ∑ z : Fin L, (if (x, z) ∈ Pxz then (1 : ℝ) else 0) ^ 2 = bx x :=
      Finset.sum_congr rfl fun z _ => by split_ifs <;> norm_num
    rw [hsq_a, hsq_b] at hcs
    have hnn_lhs : 0 ≤ ∑ z : Fin L, if (x, y, z) ∈ S then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
    have hsq_le : (∑ z : Fin L, if (x, y, z) ∈ S then (1 : ℝ) else 0) ^ 2 ≤ ay y * bx x := by
      have hsq1 : (∑ z : Fin L, if (x, y, z) ∈ S then (1 : ℝ) else 0) ^ 2 ≤
          (∑ z : Fin L, (if (y, z) ∈ Pyz then (1 : ℝ) else 0) *
            (if (x, z) ∈ Pxz then (1 : ℝ) else 0)) ^ 2 :=
        pow_le_pow_left₀ hnn_lhs hle1 2
      exact le_trans hsq1 hcs
    exact (Real.le_sqrt hnn_lhs (mul_nonneg (hay_nn y) (hbx_nn x))).mpr hsq_le
  have hScard_sum : (S.card : ℝ) = ∑ p ∈ Pxy, ∑ z : Fin L, if (p.1, p.2, z) ∈ S then (1 : ℝ) else 0 := by
    have hall : (S.card : ℝ) = ∑ p : Fin L × Fin L, ∑ z : Fin L, if (p.1, p.2, z) ∈ S then (1 : ℝ) else 0 := by
      rw [← Finset.sum_product']
      have heq : (∑ q ∈ (Finset.univ : Finset (Fin L × Fin L)) ×ˢ (Finset.univ : Finset (Fin L)),
          if (q.1.1, q.1.2, q.2) ∈ S then (1 : ℝ) else 0) =
          ∑ r : Fin L × Fin L × Fin L, if r ∈ S then (1 : ℝ) else 0 := by
        refine Finset.sum_nbij' (fun q => (q.1.1, q.1.2, q.2)) (fun r => ((r.1, r.2.1), r.2.2))
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext r; simp
    rw [hall]
    symm
    refine Finset.sum_subset (Finset.subset_univ Pxy) fun p _ hp => ?_
    refine Finset.sum_eq_zero fun z _ => ?_
    have hnot : (p.1, p.2, z) ∉ S := fun hmem =>
      hp (Finset.mem_image.mpr ⟨(p.1, p.2, z), hmem, rfl⟩)
    rw [if_neg hnot]
  have hreal : ((S.card : ℝ)) ^ 2 ≤ (Pyz.card : ℝ) * (Pxz.card : ℝ) * (Pxy.card : ℝ) := by
    have hle_sqrt : (S.card : ℝ) ≤ ∑ p ∈ Pxy, Real.sqrt (ay p.2 * bx p.1) := by
      rw [hScard_sum]
      exact Finset.sum_le_sum fun p _ => hfiber_le p
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Pxy
      (fun _ => (1 : ℝ)) (fun p => Real.sqrt (ay p.2 * bx p.1))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
    have hsq_sqrt : ∑ p ∈ Pxy, (Real.sqrt (ay p.2 * bx p.1)) ^ 2 =
        ∑ p ∈ Pxy, ay p.2 * bx p.1 :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (hay_nn p.2) (hbx_nn p.1))
    rw [hsq_sqrt] at hcs2
    have hsum_le : ∑ p ∈ Pxy, ay p.2 * bx p.1 ≤ (Pyz.card : ℝ) * (Pxz.card : ℝ) := by
      calc ∑ p ∈ Pxy, ay p.2 * bx p.1
          ≤ ∑ p : Fin L × Fin L, ay p.2 * bx p.1 :=
            Finset.sum_le_univ_sum_of_nonneg fun p => mul_nonneg (hay_nn p.2) (hbx_nn p.1)
        _ = ∑ x : Fin L, ∑ y : Fin L, ay y * bx x := by
            rw [← Finset.sum_product', Finset.univ_product_univ]
        _ = (∑ y : Fin L, ay y) * (∑ x : Fin L, bx x) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = (Pyz.card : ℝ) * (Pxz.card : ℝ) := by rw [hsum_ay, hsum_bx]
    have hsq_le : ((S.card : ℝ)) ^ 2 ≤ (Pxy.card : ℝ) * ∑ p ∈ Pxy, ay p.2 * bx p.1 :=
      le_trans (pow_le_pow_left₀ (by positivity) hle_sqrt 2) hcs2
    calc ((S.card : ℝ)) ^ 2
        ≤ (Pxy.card : ℝ) * ∑ p ∈ Pxy, ay p.2 * bx p.1 := hsq_le
      _ ≤ (Pxy.card : ℝ) * ((Pyz.card : ℝ) * (Pxz.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Pyz.card : ℝ) * (Pxz.card : ℝ) * (Pxy.card : ℝ) := by ring
  have hnat : S.card ^ 2 ≤ Pyz.card * Pxz.card * Pxy.card := by exact_mod_cast hreal
  rw [hScard] at hnat
  calc V.card ^ 2 ≤ Pyz.card * Pxz.card * Pxy.card := hnat
    _ ≤ (projSet (0 : Fin 3) V).card * (projSet (1 : Fin 3) V).card *
        (projSet (2 : Fin 3) V).card :=
      Nat.mul_le_mul (Nat.mul_le_mul hPyz_le hPxz_le) hPxy_le

lemma card_bdry_ge_of_deg {d L : ℕ} (V : Finset (Vertex d L)) :
    letI := Classical.decRel (lattice d L).Adj
    ∑ v ∈ V, (lattice d L).degree v ≤
      2 * ((lattice d L).induce (V : Set (Vertex d L))).edgeFinset.card + (bdry V).card := by
  classical
  let H := (lattice d L).induce (V : Set (Vertex d L))
  let Nin : Vertex d L → Finset (Vertex d L) := fun v =>
    ((lattice d L).neighborFinset v).filter (fun w => w ∈ V)
  let Nout : Vertex d L → Finset (Vertex d L) := fun v =>
    ((lattice d L).neighborFinset v).filter (fun w => w ∉ V)
  have hdeg_split : ∀ v ∈ V, (lattice d L).degree v = (Nin v).card + (Nout v).card := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_filter_add_card_filter_not (p := fun w => w ∈ V)).symm
  rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
  have hsum_in : ∑ v ∈ V, (Nin v).card = 2 * H.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    have hattach : ∑ v ∈ V, (Nin v).card = ∑ v : {x : Vertex d L // x ∈ V}, (Nin v.1).card := by
      rw [← Finset.sum_coe_sort V (fun v => (Nin v).card)]
    rw [hattach]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      have hadj : (lattice d L).Adj v.1 w.1 := (SimpleGraph.mem_neighborFinset H v w).mp hw
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwN, hwV⟩
      have hadj : (lattice d L).Adj v.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
      exact ⟨⟨w, hwV⟩, (SimpleGraph.mem_neighborFinset H v ⟨w, hwV⟩).mpr hadj, rfl⟩
  have hsum_out : ∑ v ∈ V, (Nout v).card ≤ (bdry V).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p : Σ _ : Vertex d L, Vertex d L => s(p.1, p.2)) ?_ ?_
    · intro ⟨v, w⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hvV, hwN⟩
      rcases Finset.mem_filter.mp hwN with ⟨hwAdj, hwNotV⟩
      have hadj : (lattice d L).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwAdj
      exact Finset.mem_filter.mpr ⟨by simpa [bonds] using hadj, ⟨v, hvV, w, hwNotV, rfl⟩⟩
    · intro ⟨v1, w1⟩ hp1 ⟨v2, w2⟩ hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨hv1, hw1⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hv2, hw2⟩
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_mem_notMem hv1 (Finset.mem_filter.mp hw1).2
        hv2 (Finset.mem_filter.mp hw2).2 heq
      rfl
  dsimp only [H] at hsum_in
  omega

lemma lattice_degree_ge {d L : ℕ} (hL : 2 ≤ L) {V : Finset (Vertex d L)} {v : Vertex d L}
    (hv : v ∈ V) :
    letI := Classical.decRel (lattice d L).Adj
    2 * d - (touchDir V).card ≤ (lattice d L).degree v := by
  classical
  let Dirs := (Finset.univ : Finset (Fin d × Bool)).filter
    (fun p => if p.2 then (v p.1).val + 1 < L else 0 < (v p.1).val)
  let mkNbr : Fin d × Bool → Vertex d L := fun p j =>
    if j = p.1 then
      if p.2 then
        if h : (v p.1).val + 1 < L then ⟨(v p.1).val + 1, h⟩ else v p.1
      else
        ⟨(v p.1).val - 1, by have := (v p.1).isLt; omega⟩
    else v j
  have hcard_le : Dirs.card ≤ (lattice d L).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn mkNbr ?_ ?_
    · intro ⟨i, b⟩ hp
      have hcond := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      refine ⟨i, ?_, fun j hj => by dsimp only [mkNbr]; rw [if_neg hj]⟩
      dsimp only [mkNbr]; rw [if_pos rfl]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢; right; omega
      · simp only [↓reduceIte] at hcond ⊢; rw [dif_pos hcond]; left; rfl
    · intro ⟨i1, b1⟩ hp1 ⟨i2, b2⟩ hp2 heq
      have hc1 := (Finset.mem_filter.mp hp1).2
      have hc2 := (Finset.mem_filter.mp hp2).2
      have hne1 : mkNbr (i1, b1) i1 ≠ v i1 := by
        dsimp only [mkNbr]; rw [if_pos rfl]
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
          intro h; have := congrArg Fin.val h; simp at this; omega
        · simp only [↓reduceIte] at hc1 ⊢; rw [dif_pos hc1]
          intro h; have := congrArg Fin.val h; simp at this
      have hi : i1 = i2 := by
        by_contra hne
        have h2 : mkNbr (i2, b2) i1 = v i1 := by dsimp only [mkNbr]; rw [if_neg hne]
        exact hne1 ((congrFun heq i1).trans h2)
      subst hi
      have hb : b1 = b2 := by
        have hv1 := congrArg Fin.val (congrFun heq i1)
        dsimp only [mkNbr] at hv1; rw [if_pos rfl, if_pos rfl] at hv1
        cases b1 <;> cases b2
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hv1
          rw [dif_pos hc2] at hv1; simp at hv1
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hv1
          rw [dif_pos hc1] at hv1; simp at hv1; omega
        · rfl
      subst hb; rfl
  have hDirs_ge : 2 * d - (touchDir V).card ≤ Dirs.card := by
    have hsum : Dirs.card = ∑ i : Fin d,
        ((if (v i).val + 1 < L then 1 else 0) + (if 0 < (v i).val then 1 else 0)) := by
      dsimp only [Dirs]
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp
    rw [hsum]
    have hper : ∀ i : Fin d, (if i ∈ touchDir V then 1 else 2) ≤
        (if (v i).val + 1 < L then 1 else 0) + (if 0 < (v i).val then 1 else 0) := by
      intro i
      by_cases hi : i ∈ touchDir V
      · rw [if_pos hi]; split_ifs <;> omega
      · rw [if_neg hi]
        have hpos : 0 < (v i).val := by
          by_contra h0
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, hv, Or.inl (by omega)⟩⟩)
        have hlt : (v i).val + 1 < L := by
          by_contra h1
          have := (v i).isLt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, hv, Or.inr (by omega)⟩⟩)
        rw [if_pos hlt, if_pos hpos]
    have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    have hsum_lhs : ∑ i : Fin d, (if i ∈ touchDir V then 1 else 2) = 2 * d - (touchDir V).card := by
      have hadd : ∑ i : Fin d, (if i ∈ touchDir V then 1 else 2) + (touchDir V).card = 2 * d := by
        have h1 : (touchDir V).card = ∑ i : Fin d, if i ∈ touchDir V then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext i; simp
        rw [h1, ← Finset.sum_add_distrib]
        have h2 : ∀ i : Fin d, (if i ∈ touchDir V then 1 else 2) + (if i ∈ touchDir V then 1 else 0) = 2 :=
          fun i => by split_ifs <;> rfl
        simp [h2, mul_comm]
      omega
    omega
  exact le_trans hDirs_ge hcard_le

lemma am_gm_3 (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hreal : (27 : ℝ) * (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ ((a : ℝ) + (b : ℝ) + (c : ℝ)) ^ 3 := by
    have ha : (0 : ℝ) ≤ (a : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hc : (0 : ℝ) ≤ (c : ℝ) := by positivity
    have h1 : 0 ≤ ((a : ℝ) + (b : ℝ) + (c : ℝ)) *
        (((a : ℝ) - (b : ℝ)) ^ 2 + ((b : ℝ) - (c : ℝ)) ^ 2 + ((c : ℝ) - (a : ℝ)) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ (a : ℝ) * ((b : ℝ) - (c : ℝ)) ^ 2 := mul_nonneg ha (sq_nonneg _)
    have h3 : 0 ≤ (b : ℝ) * ((c : ℝ) - (a : ℝ)) ^ 2 := mul_nonneg hb (sq_nonneg _)
    have h4 : 0 ≤ (c : ℝ) * ((a : ℝ) - (b : ℝ)) ^ 2 := mul_nonneg hc (sq_nonneg _)
    nlinarith
  exact_mod_cast hreal

def denseBdryMin (d : ℕ) (k : Kind) (r : ℕ) : ℕ :=
  if d = 2 then
    match k with
    | .tree => 4 - r
    | .unicycle => if r = 0 then 8 else if r = 1 then 6 else 4
    | .multicycle => if r = 0 then 10 else if r = 1 then 7 else 5
  else
    match k with
    | .tree => 6 - r
    | .unicycle => if r = 0 then 16 else if r = 1 then 12 else if r = 2 then 8 else 4
    | .multicycle => if r = 0 then 22 else if r = 1 then 16 else if r = 2 then 10 else 4

lemma card_bdry_ge_denseBdryMin {d L : ℕ} {G : SimpleGraph (Vertex d L)}
    (hd : d = 2 ∨ d = 3) (hL : 1000 ≤ L) (hG : G ≤ lattice d L)
    (v₀ : Vertex d L) (k : Kind) (hk : k.matches (rank G v₀))
    (hdiam : ∀ w ∈ component G v₀, ∀ i : Fin d, coordDist (w i).val (v₀ i).val ≤ 22) :
    denseBdryMin d k (touchDir (component G v₀)).card ≤ (bdry (component G v₀)).card := by
  classical
  let V := component G v₀
  change denseBdryMin d k (touchDir V).card ≤ (bdry V).card
  have hv₀ : v₀ ∈ V := mem_component_iff.mpr (SimpleGraph.Reachable.refl v₀)
  have hVne : V.Nonempty := ⟨v₀, hv₀⟩
  have hproj := card_bdry_ge_proj_sum (V := V) (v₀ := v₀) hL hdiam
  have hcomp := component_edges_of_kind hG v₀
  rcases hd with rfl | rfl
  · -- d = 2
    have hlw := loomis_whitney_2d V
    have hp0 : 1 ≤ (projSet (0 : Fin 2) V).card := card_projSet_pos hVne 0
    have hp1 : 1 ≤ (projSet (1 : Fin 2) V).card := card_projSet_pos hVne 1
    rw [Fin.sum_univ_two] at hproj
    have hr_def : (touchDir V).card =
        (if (0 : Fin 2) ∈ touchDir V then 1 else 0) +
        (if (1 : Fin 2) ∈ touchDir V then 1 else 0) := by
      have h1 : (touchDir V).card = ∑ i : Fin 2, if i ∈ touchDir V then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp
      rw [h1, Fin.sum_univ_two]
    cases k with
    | tree =>
      unfold denseBdryMin; simp only [↓reduceIte]
      by_cases h0 : (0 : Fin 2) ∈ touchDir V <;> by_cases h1 : (1 : Fin 2) ∈ touchDir V <;>
        simp only [h0, h1, ↓reduceIte] at hproj hr_def ⊢ <;> omega
    | unicycle =>
      unfold denseBdryMin; simp only [↓reduceIte]
      have hV4 : 4 ≤ V.card := (hcomp.1 (by simp [Kind.matches] at hk; omega)).1
      have hprod : 4 ≤ (projSet (0 : Fin 2) V).card * (projSet (1 : Fin 2) V).card :=
        le_trans hV4 hlw
      by_cases h0 : (0 : Fin 2) ∈ touchDir V <;> by_cases h1 : (1 : Fin 2) ∈ touchDir V <;>
        simp only [h0, h1, ↓reduceIte] at hproj hr_def ⊢
      · rw [hr_def]; simp only [↓reduceIte, Nat.reduceEqDiff]
        by_contra hlt; have : (projSet 0 V).card ≤ 3 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
      · rw [hr_def]; simp only [Nat.add_zero, one_ne_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 1 V).card ≤ 2 := by omega
        interval_cases h : (projSet 1 V).card <;> omega
      · rw [hr_def]; simp only [zero_add, one_ne_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 0 V).card ≤ 2 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
      · rw [hr_def]; simp only [add_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 0 V).card ≤ 3 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
    | multicycle =>
      unfold denseBdryMin; simp only [↓reduceIte]
      have hV6 : 6 ≤ V.card := (hcomp.2.1 (by simp [Kind.matches] at hk; omega)).1
      have hprod : 6 ≤ (projSet (0 : Fin 2) V).card * (projSet (1 : Fin 2) V).card :=
        le_trans hV6 hlw
      by_cases h0 : (0 : Fin 2) ∈ touchDir V <;> by_cases h1 : (1 : Fin 2) ∈ touchDir V <;>
        simp only [h0, h1, ↓reduceIte] at hproj hr_def ⊢
      · rw [hr_def]; simp only [↓reduceIte, Nat.reduceEqDiff]
        by_contra hlt; have : (projSet 0 V).card ≤ 4 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
      · rw [hr_def]; simp only [Nat.add_zero, one_ne_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 1 V).card ≤ 3 := by omega
        interval_cases h : (projSet 1 V).card <;> omega
      · rw [hr_def]; simp only [zero_add, one_ne_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 0 V).card ≤ 3 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
      · rw [hr_def]; simp only [add_zero, ↓reduceIte]
        by_contra hlt; have : (projSet 0 V).card ≤ 4 := by omega
        interval_cases h : (projSet 0 V).card <;> omega
  · -- d = 3
    have hlw := loomis_whitney_3d V
    have hp0 : 1 ≤ (projSet (0 : Fin 3) V).card := card_projSet_pos hVne 0
    have hp1 : 1 ≤ (projSet (1 : Fin 3) V).card := card_projSet_pos hVne 1
    have hp2 : 1 ≤ (projSet (2 : Fin 3) V).card := card_projSet_pos hVne 2
    rw [Fin.sum_univ_three] at hproj
    let w0 := if (0 : Fin 3) ∈ touchDir V then 1 else 2
    let w1 := if (1 : Fin 3) ∈ touchDir V then 1 else 2
    let w2 := if (2 : Fin 3) ∈ touchDir V then 1 else 2
    have hproj_w : w0 * (projSet (0 : Fin 3) V).card + w1 * (projSet (1 : Fin 3) V).card +
        w2 * (projSet (2 : Fin 3) V).card ≤ (bdry V).card := by
      dsimp only [w0, w1, w2]
      by_cases h0 : (0 : Fin 3) ∈ touchDir V <;> by_cases h1 : (1 : Fin 3) ∈ touchDir V <;>
        by_cases h2 : (2 : Fin 3) ∈ touchDir V <;>
        simp only [h0, h1, h2, ↓reduceIte, one_mul] at hproj ⊢ <;> omega
    have hr_def : (touchDir V).card =
        (if (0 : Fin 3) ∈ touchDir V then 1 else 0) +
        (if (1 : Fin 3) ∈ touchDir V then 1 else 0) +
        (if (2 : Fin 3) ∈ touchDir V then 1 else 0) := by
      have h1 : (touchDir V).card = ∑ i : Fin 3, if i ∈ touchDir V then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp
      rw [h1, Fin.sum_univ_three]
    have hw_sum : w0 + w1 + w2 = 6 - (touchDir V).card := by
      dsimp only [w0, w1, w2]; rw [hr_def]
      by_cases h0 : (0 : Fin 3) ∈ touchDir V <;> by_cases h1 : (1 : Fin 3) ∈ touchDir V <;>
        by_cases h2 : (2 : Fin 3) ∈ touchDir V <;> simp only [h0, h1, h2, ↓reduceIte]
    have hw_prod : w0 * w1 * w2 = 2 ^ (3 - (touchDir V).card) := by
      dsimp only [w0, w1, w2]; rw [hr_def]
      by_cases h0 : (0 : Fin 3) ∈ touchDir V <;> by_cases h1 : (1 : Fin 3) ∈ touchDir V <;>
        by_cases h2 : (2 : Fin 3) ∈ touchDir V <;> simp only [h0, h1, h2, ↓reduceIte] <;> decide
    have hr_le3 : (touchDir V).card ≤ 3 := by
      have := Finset.card_le_univ (touchDir V); simpa using this
    have ham := am_gm_3 (w0 * (projSet (0 : Fin 3) V).card)
      (w1 * (projSet (1 : Fin 3) V).card) (w2 * (projSet (2 : Fin 3) V).card)
    have hcube : 27 * 2 ^ (3 - (touchDir V).card) * V.card ^ 2 ≤ (bdry V).card ^ 3 := by
      calc 27 * 2 ^ (3 - (touchDir V).card) * V.card ^ 2
          ≤ 27 * (w0 * w1 * w2) * ((projSet (0 : Fin 3) V).card *
              (projSet (1 : Fin 3) V).card * (projSet (2 : Fin 3) V).card) := by
            rw [← hw_prod]; exact Nat.mul_le_mul_left _ hlw
        _ = 27 * (w0 * (projSet (0 : Fin 3) V).card) *
              (w1 * (projSet (1 : Fin 3) V).card) * (w2 * (projSet (2 : Fin 3) V).card) := by ring
        _ ≤ (w0 * (projSet (0 : Fin 3) V).card + w1 * (projSet (1 : Fin 3) V).card +
              w2 * (projSet (2 : Fin 3) V).card) ^ 3 := ham
        _ ≤ (bdry V).card ^ 3 := Nat.pow_le_pow_left hproj_w 3
    have hdeg_bd : V.card * (6 - (touchDir V).card) ≤
        2 * ((lattice 3 L).induce (V : Set (Vertex 3 L))).edgeFinset.card + (bdry V).card := by
      have h1 := card_bdry_ge_of_deg V
      have h2 : V.card * (6 - (touchDir V).card) ≤ ∑ v ∈ V, (lattice 3 L).degree v := by
        calc V.card * (6 - (touchDir V).card)
            = ∑ _v ∈ V, (2 * 3 - (touchDir V).card) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ V, (lattice 3 L).degree v :=
              Finset.sum_le_sum fun v hv => lattice_degree_ge (by omega) hv
      exact le_trans h2 h1
    have hlat_edges := lattice_subgraph_edges_le_of_card (le_refl (lattice 3 L)) V
    cases k with
    | tree =>
      unfold denseBdryMin; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : w0 ≤ w0 * (projSet (0 : Fin 3) V).card := Nat.le_mul_of_pos_right _ hp0
      have h2 : w1 ≤ w1 * (projSet (1 : Fin 3) V).card := Nat.le_mul_of_pos_right _ hp1
      have h3 : w2 ≤ w2 * (projSet (2 : Fin 3) V).card := Nat.le_mul_of_pos_right _ hp2
      omega
    | unicycle =>
      unfold denseBdryMin; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have hV4 : 4 ≤ V.card := (hcomp.1 (by simp [Kind.matches] at hk; omega)).1
      by_cases hEq4 : V.card = 4
      · have hE4 := hlat_edges.2.1 hEq4
        rw [hEq4] at hdeg_bd
        interval_cases hr : (touchDir V).card <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero,
          one_ne_zero, Nat.reduceEqDiff] <;> omega
      · have hV5 : 5 ≤ V.card := by omega
        have hV2 : 25 ≤ V.card ^ 2 := by nlinarith
        interval_cases hr : (touchDir V).card
        · simp only [↓reduceIte]
          have h1 : 5400 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 5400 ≤ 27 * 2 ^ (3 - 0) * 25)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 15 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [one_ne_zero, ↓reduceIte]
          have h1 : 2700 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 2700 ≤ 27 * 2 ^ (3 - 1) * 25)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : 1350 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 1350 ≤ 27 * 2 ^ (3 - 2) * 25)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : 675 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 675 ≤ 27 * 2 ^ (3 - 3) * 25)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
    | multicycle =>
      unfold denseBdryMin; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have hV6 : 6 ≤ V.card := (hcomp.2.1 (by simp [Kind.matches] at hk; omega)).1
      by_cases hEq6 : V.card = 6
      · have hE7 := hlat_edges.2.2.2 hEq6
        rw [hEq6] at hdeg_bd
        interval_cases hr : (touchDir V).card <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero,
          one_ne_zero, Nat.reduceEqDiff] <;> omega
      · have hV7 : 7 ≤ V.card := by omega
        have hV2 : 49 ≤ V.card ^ 2 := by nlinarith
        interval_cases hr : (touchDir V).card
        · simp only [↓reduceIte]
          have h1 : 10584 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 10584 ≤ 27 * 2 ^ (3 - 0) * 49)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 21 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [one_ne_zero, ↓reduceIte]
          have h1 : 5292 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 5292 ≤ 27 * 2 ^ (3 - 1) * 49)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 15 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : 2646 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 2646 ≤ 27 * 2 ^ (3 - 2) * 49)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : 1323 ≤ (bdry V).card ^ 3 :=
            le_trans (by norm_num : 1323 ≤ 27 * 2 ^ (3 - 3) * 49)
              (le_trans (Nat.mul_le_mul_left _ hV2) hcube)
          by_contra hlt; have : (bdry V).card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega

lemma denseBdryMin_exp {d : ℕ} (hd : d = 2 ∨ d = 3) (k : Kind) {r : ℕ} (hr : r ≤ d) :
    (r = 0 ∧ denseBdryMin d k r = denseExponent d k) ∨
    (1 ≤ r ∧ (d - r) * denseExponent d k < d * denseBdryMin d k r) := by
  rcases hd with rfl | rfl <;> cases k <;> interval_cases r <;>
    simp [denseBdryMin, denseExponent]

lemma tendsto_zero_of_scale_and_exp {d E₀ r c : ℕ} (_hd : 1 ≤ d) (hr : r ≤ d)
    {q : ℕ → ℝ} (hq0 : ∀ L, 0 ≤ q L) (hq_zero : Tendsto q atTop (𝓝 0))
    (hscale : Tendsto (fun L : ℕ => (L : ℝ) ^ d * q L ^ E₀) atTop (𝓝 0))
    (hexp : (r = 0 ∧ c = E₀) ∨ (1 ≤ r ∧ (d - r) * E₀ < d * c)) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ (d - r) * q L ^ c) atTop (𝓝 0) := by
  rcases hexp with ⟨rfl, rfl⟩ | ⟨hr1, hlt⟩
  · simpa using hscale
  · have hpow_tendsto : Tendsto (fun L : ℕ => ((L : ℝ) ^ (d - r) * q L ^ c) ^ d) atTop (𝓝 0) := by
      have hfactor : ∀ L : ℕ, ((L : ℝ) ^ (d - r) * q L ^ c) ^ d =
          ((L : ℝ) ^ d * q L ^ E₀) ^ (d - r) * q L ^ (d * c - (d - r) * E₀) := by
        intro L
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
        have h1 : (d - r) * d = d * (d - r) := mul_comm _ _
        have h2 : c * d = E₀ * (d - r) + (d * c - (d - r) * E₀) := by
          have : E₀ * (d - r) = (d - r) * E₀ := mul_comm _ _
          have : c * d = d * c := mul_comm _ _
          omega
        rw [h1, h2]
      simp_rw [hfactor]
      have hpart1 : Tendsto (fun L : ℕ => ((L : ℝ) ^ d * q L ^ E₀) ^ (d - r)) atTop (𝓝 (0 ^ (d - r))) :=
        hscale.pow (d - r)
      have hpos_exp : 0 < d * c - (d - r) * E₀ := by omega
      have hpart2 : Tendsto (fun L : ℕ => q L ^ (d * c - (d - r) * E₀)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d * c - (d - r) * E₀ ≠ 0)] using
          hq_zero.pow (d * c - (d - r) * E₀)
      simpa using hpart1.mul hpart2
    rw [Metric.tendsto_atTop] at hpow_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpow_tendsto (ε ^ d) (pow_pos hε d)
    refine ⟨N, fun L hL => ?_⟩
    have hL' := hN L hL
    have hnn : 0 ≤ (L : ℝ) ^ (d - r) * q L ^ c := mul_nonneg (by positivity) (pow_nonneg (hq0 L) c)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn d)] at hL'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    by_contra hge
    push Not at hge
    have hpow_ge : ε ^ d ≤ ((L : ℝ) ^ (d - r) * q L ^ c) ^ d :=
      pow_le_pow_left₀ (le_of_lt hε) hge d
    linarith

lemma dense_subcritical_tendsto_zero {d : ℕ} (hd : d = 2 ∨ d = 3)
    (p : ℕ → ℝ) (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (hp1 : Tendsto p atTop (𝓝 1)) (k : Kind)
    (hscale : Tendsto (fun L : ℕ => (L : ℝ) ^ d * (1 - p L) ^ (denseExponent d k)) atTop (𝓝 0)) :
    Tendsto (occurrence d p k (fun L sz => 2 * sz ≤ L ^ d)) atTop (𝓝 0) := by
  classical
  let E₀ := denseExponent d k
  have hE₀_le : E₀ ≤ 22 := by
    dsimp only [E₀]; rcases hd with rfl | rfl <;> cases k <;> decide
  let q : ℕ → ℝ := fun L => 1 - p L
  have hq0 : ∀ L, 0 ≤ q L := fun L => sub_nonneg.mpr (hp L).2
  have hq1 : ∀ L, q L ≤ 1 := fun L => by dsimp only [q]; linarith [(hp L).1]
  have hq_zero : Tendsto q atTop (𝓝 0) := by
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp1
  let Cbox : ℝ := ((100 ^ (2 * d)).choose (E₀ + 1) : ℝ)
  let upper : ℕ → ℝ := fun L =>
    Cbox * (L : ℝ) ^ d * q L ^ (E₀ + 1) +
    ∑ I : Finset (Fin d),
      (46 : ℝ) ^ I.card * (2 : ℝ) ^ (45 ^ d) *
        ((L : ℝ) ^ (d - I.card) * q L ^ (denseBdryMin d k I.card))
  have hupper_tendsto : Tendsto upper atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => Cbox * (L : ℝ) ^ d * q L ^ (E₀ + 1)) atTop (𝓝 0) := by
      have heq : (fun L : ℕ => Cbox * (L : ℝ) ^ d * q L ^ (E₀ + 1)) =
          fun L : ℕ => Cbox * (((L : ℝ) ^ d * q L ^ E₀) * q L) := by
        funext L; rw [pow_succ]; ring
      rw [heq]
      simpa using (hscale.mul hq_zero).const_mul Cbox
    have h2 : Tendsto (fun L : ℕ => ∑ I : Finset (Fin d),
        (46 : ℝ) ^ I.card * (2 : ℝ) ^ (45 ^ d) *
          ((L : ℝ) ^ (d - I.card) * q L ^ (denseBdryMin d k I.card))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _I : Finset (Fin d), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun I _ => ?_
      have hIr : I.card ≤ d := by
        have := Finset.card_le_univ I; simpa using this
      have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
      have ht := tendsto_zero_of_scale_and_exp hd1 hIr hq0 hq_zero hscale
        (denseBdryMin_exp hd k hIr)
      simpa using ht.const_mul ((46 : ℝ) ^ I.card * (2 : ℝ) ^ (45 ^ d))
    simpa [upper] using h1.add h2
  refine squeeze_zero' ?_ ?_ hupper_tendsto
  · exact Filter.Eventually.of_forall fun L =>
      eventProbability_nonneg (hp L).1 (hp L).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1000] with L hL
    unfold occurrence
    have hpL0 := (hp L).1
    have hpL1 := (hp L).2
    -- Split occurrence into ¬ GoodBoxes and (GoodBoxes ∧ occurs)
    have hsplit : eventProbability d L (p L) (occurs k (fun sz => 2 * sz ≤ L ^ d)) ≤
        eventProbability d L (p L) (fun G => ¬ GoodBoxes E₀ G) +
        eventProbability d L (p L) (fun G => GoodBoxes E₀ G ∧ occurs k (fun sz => 2 * sz ≤ L ^ d) G) := by
      calc eventProbability d L (p L) (occurs k (fun sz => 2 * sz ≤ L ^ d))
          ≤ eventProbability d L (p L) (fun G =>
              (¬ GoodBoxes E₀ G) ∨ (GoodBoxes E₀ G ∧ occurs k (fun sz => 2 * sz ≤ L ^ d) G)) :=
            eventProbability_mono hpL0 hpL1 fun G _ hocc => by
              by_cases hG : GoodBoxes E₀ G
              · exact Or.inr ⟨hG, hocc⟩
              · exact Or.inl hG
        _ ≤ _ := eventProbability_or_le hpL0 hpL1 _ _
    have hpart1 : eventProbability d L (p L) (fun G => ¬ GoodBoxes E₀ G) ≤
        Cbox * (L : ℝ) ^ d * q L ^ (E₀ + 1) :=
      eventProbability_not_goodBoxes_le hpL0 hpL1
    -- Union bound for GoodBoxes ∧ occurs over (I, v₀, V)
    let Anchor : Finset (Fin d) → Finset (Vertex d L) := fun I =>
      Finset.univ.filter (fun v => ∀ i ∈ I, (v i).val ≤ 22 ∨ L - 23 ≤ (v i).val)
    let Ball22 : Vertex d L → Finset (Vertex d L) := fun v₀ =>
      Finset.univ.filter (fun w => ∀ i : Fin d, coordDist (w i).val (v₀ i).val ≤ 22)
    let GoodSets : Finset (Fin d) → Vertex d L → Finset (Finset (Vertex d L)) := fun I v₀ =>
      (Ball22 v₀).powerset.filter (fun V => denseBdryMin d k I.card ≤ (bdry V).card)
    have hAnchor_card : ∀ I : Finset (Fin d), (Anchor I).card ≤ 46 ^ I.card * L ^ (d - I.card) := by
      intro I
      let EndSet : Finset (Fin L) :=
        Finset.univ.filter (fun x : Fin L => x.val ≤ 22 ∨ L - 23 ≤ x.val)
      have hEnd_le : EndSet.card ≤ 46 := by
        have hsub : EndSet ⊆ Finset.univ.filter (fun x : Fin L => x.val ≤ 22) ∪
            Finset.univ.filter (fun x : Fin L => L - 23 ≤ x.val) := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩)
        have h1 : (Finset.univ.filter (fun x : Fin L => x.val ≤ 22)).card ≤ 23 := by
          have := Finset.card_le_card_of_injOn (fun x : Fin L => x.val)
            (s := Finset.univ.filter (fun x : Fin L => x.val ≤ 22)) (t := Finset.range 23)
            (fun x hx => by
              have hle : x.val ≤ 22 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega)))
            (fun x1 _ x2 _ h => Fin.ext h)
          simpa using this
        have h2 : (Finset.univ.filter (fun x : Fin L => L - 23 ≤ x.val)).card ≤ 23 := by
          have := Finset.card_le_card_of_injOn (fun x : Fin L => x.val - (L - 23))
            (s := Finset.univ.filter (fun x : Fin L => L - 23 ≤ x.val)) (t := Finset.range 23)
            (fun x hx => by
              have hge : L - 23 ≤ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
              have hlt := x.isLt
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega)))
            (fun x1 hx1 x2 hx2 h => by
              have h1' : L - 23 ≤ x1.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx1)).2
              have h2' : L - 23 ≤ x2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx2)).2
              dsimp only at h
              exact Fin.ext (by omega))
          simpa using this
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
      let Box := Fintype.piFinset (fun i : Fin d => if i ∈ I then EndSet else Finset.univ)
      have hsub : Anchor I ⊆ Box := by
        intro v hv
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · rw [if_pos hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2 i hi⟩
        · rw [if_neg hi]; exact Finset.mem_univ _
      have hBox_card : Box.card = ∏ i : Fin d, (if i ∈ I then EndSet.card else L) := by
        dsimp only [Box]; rw [Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      have hprod_le : ∏ i : Fin d, (if i ∈ I then EndSet.card else L) ≤
          46 ^ I.card * L ^ (d - I.card) := by
        calc ∏ i : Fin d, (if i ∈ I then EndSet.card else L)
            ≤ ∏ i : Fin d, (if i ∈ I then 46 else L) :=
              Finset.prod_le_prod' fun i _ => by split_ifs; exact hEnd_le; exact le_rfl
          _ = (∏ _i ∈ I, 46) * (∏ _i ∈ Finset.univ \ I, L) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
              congr 1
              · have hfeq : Finset.univ.filter (fun i : Fin d => i ∈ I) = I := by ext i; simp
                rw [hfeq]; exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
              · have hfeq : Finset.univ.filter (fun i : Fin d => i ∉ I) = Finset.univ \ I := by
                  ext i; simp
                rw [hfeq]; exact Finset.prod_congr rfl fun i hi => by
                  rw [if_neg (Finset.mem_sdiff.mp hi).2]
          _ = 46 ^ I.card * L ^ (d - I.card) := by
              rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ I)]
              simp
      exact le_trans (Finset.card_le_card hsub) (hBox_card ▸ hprod_le)
    have hBall_card : ∀ v₀ : Vertex d L, (Ball22 v₀).card ≤ 45 ^ d := by
      intro v₀
      let f : Vertex d L → (Fin d → Fin 45) := fun w i =>
        if h : (w i).val + 22 - (v₀ i).val < 45 then ⟨(w i).val + 22 - (v₀ i).val, h⟩
        else ⟨0, by decide⟩
      have hinj : Set.InjOn f (Ball22 v₀ : Set (Vertex d L)) := by
        intro w1 hw1 w2 hw2 heq
        have hd1 := (Finset.mem_filter.mp hw1).2
        have hd2 := (Finset.mem_filter.mp hw2).2
        funext i
        have h1 := hd1 i; have h2 := hd2 i
        unfold coordDist at h1 h2
        have hl1 : (w1 i).val + 22 - (v₀ i).val < 45 := by omega
        have hl2 : (w2 i).val + 22 - (v₀ i).val < 45 := by omega
        have hfi := congrArg (fun g : Fin d → Fin 45 => (g i).val) heq
        simp only [f, dif_pos hl1, dif_pos hl2] at hfi
        exact Fin.ext (by omega)
      have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa using hle
    have hGoodSets_card : ∀ I v₀, (GoodSets I v₀).card ≤ 2 ^ (45 ^ d) := by
      intro I v₀
      calc (GoodSets I v₀).card ≤ (Ball22 v₀).powerset.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (Ball22 v₀).card := Finset.card_powerset _
        _ ≤ 2 ^ (45 ^ d) := Nat.pow_le_pow_right (by norm_num) (hBall_card v₀)
    have hpart2 : eventProbability d L (p L) (fun G =>
        GoodBoxes E₀ G ∧ occurs k (fun sz => 2 * sz ≤ L ^ d) G) ≤
        ∑ I : Finset (Fin d),
          (46 : ℝ) ^ I.card * (2 : ℝ) ^ (45 ^ d) *
            ((L : ℝ) ^ (d - I.card) * q L ^ (denseBdryMin d k I.card)) := by
      have hmono : eventProbability d L (p L) (fun G =>
          GoodBoxes E₀ G ∧ occurs k (fun sz => 2 * sz ≤ L ^ d) G) ≤
          eventProbability d L (p L) (fun G =>
            ∃ I ∈ (Finset.univ : Finset (Finset (Fin d))),
              ∃ v₀ ∈ Anchor I, ∃ V ∈ GoodSets I v₀, ∀ e ∈ bdry V, e ∉ G.edgeSet) := by
        refine eventProbability_mono hpL0 hpL1 fun G hG ⟨hGood, v₀, hk, hsmall⟩ => ?_
        let V := component G v₀
        let I := touchDir V
        have hdiam : ∀ w ∈ V, ∀ i : Fin d, coordDist (w i).val (v₀ i).val ≤ 22 := by
          intro w hw i
          exact le_trans (small_component_diam_le hd hL hE₀_le hG hGood hsmall w hw i) hE₀_le
        have hv₀_anc : v₀ ∈ Anchor I := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, fun i hi => ?_⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨w, hw, hw_edge⟩
          have hd_w := hdiam w hw i
          unfold coordDist at hd_w
          rcases hw_edge with h0 | hL1 <;> omega
        have hV_sub : V ⊆ Ball22 v₀ := fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdiam w hw⟩
        have hbdry_ge : denseBdryMin d k I.card ≤ (bdry V).card :=
          card_bdry_ge_denseBdryMin hd hL hG v₀ k hk hdiam
        have hV_good : V ∈ GoodSets I v₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV_sub, hbdry_ge⟩
        exact ⟨I, Finset.mem_univ I, v₀, hv₀_anc, V, hV_good, bdry_closed_of_component v₀⟩
      have h1 := eventProbability_exists_le hpL0 hpL1 (Finset.univ : Finset (Finset (Fin d)))
        (fun I G => ∃ v₀ ∈ Anchor I, ∃ V ∈ GoodSets I v₀, ∀ e ∈ bdry V, e ∉ G.edgeSet)
      refine le_trans hmono (le_trans h1 (Finset.sum_le_sum fun I _ => ?_))
      have h2 := eventProbability_exists_le hpL0 hpL1 (Anchor I)
        (fun v₀ G => ∃ V ∈ GoodSets I v₀, ∀ e ∈ bdry V, e ∉ G.edgeSet)
      have h3 : ∀ v₀ ∈ Anchor I,
          eventProbability d L (p L) (fun G => ∃ V ∈ GoodSets I v₀, ∀ e ∈ bdry V, e ∉ G.edgeSet) ≤
            (2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card) := by
        intro v₀ _
        have hu := eventProbability_exists_le hpL0 hpL1 (GoodSets I v₀)
          (fun V G => ∀ e ∈ bdry V, e ∉ G.edgeSet)
        have hterm : ∀ V ∈ GoodSets I v₀,
            eventProbability d L (p L) (fun G => ∀ e ∈ bdry V, e ∉ G.edgeSet) ≤
              q L ^ (denseBdryMin d k I.card) := by
          intro V hV
          have hsub_b : bdry V ⊆ bonds d L := Finset.filter_subset _ _
          rw [eventProbability_closed_set (p L) hsub_b]
          exact pow_le_pow_of_le_one (hq0 L) (hq1 L) (Finset.mem_filter.mp hV).2
        have hsum_le : ∑ V ∈ GoodSets I v₀,
            eventProbability d L (p L) (fun G => ∀ e ∈ bdry V, e ∉ G.edgeSet) ≤
            ((GoodSets I v₀).card : ℝ) * q L ^ (denseBdryMin d k I.card) := by
          calc ∑ V ∈ GoodSets I v₀, _
              ≤ ∑ _V ∈ GoodSets I v₀, q L ^ (denseBdryMin d k I.card) := Finset.sum_le_sum hterm
            _ = ((GoodSets I v₀).card : ℝ) * q L ^ (denseBdryMin d k I.card) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hGS : ((GoodSets I v₀).card : ℝ) ≤ (2 : ℝ) ^ (45 ^ d) := by
          exact_mod_cast hGoodSets_card I v₀
        exact le_trans hu (le_trans hsum_le
          (mul_le_mul_of_nonneg_right hGS (pow_nonneg (hq0 L) _)))
      have hsum_v₀ : ∑ v₀ ∈ Anchor I,
          eventProbability d L (p L) (fun G => ∃ V ∈ GoodSets I v₀, ∀ e ∈ bdry V, e ∉ G.edgeSet) ≤
          ((Anchor I).card : ℝ) * ((2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card)) := by
        calc ∑ v₀ ∈ Anchor I, _
            ≤ ∑ _v₀ ∈ Anchor I, ((2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card)) :=
              Finset.sum_le_sum h3
          _ = ((Anchor I).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hAnc_real : ((Anchor I).card : ℝ) ≤ (46 : ℝ) ^ I.card * (L : ℝ) ^ (d - I.card) := by
        exact_mod_cast hAnchor_card I
      have hnn : 0 ≤ (2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card) :=
        mul_nonneg (by positivity) (pow_nonneg (hq0 L) _)
      calc eventProbability d L (p L) _
          ≤ ((Anchor I).card : ℝ) * ((2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card)) :=
            le_trans h2 hsum_v₀
        _ ≤ ((46 : ℝ) ^ I.card * (L : ℝ) ^ (d - I.card)) *
              ((2 : ℝ) ^ (45 ^ d) * q L ^ (denseBdryMin d k I.card)) :=
            mul_le_mul_of_nonneg_right hAnc_real hnn
        _ = (46 : ℝ) ^ I.card * (2 : ℝ) ^ (45 ^ d) *
              ((L : ℝ) ^ (d - I.card) * q L ^ (denseBdryMin d k I.card)) := by ring
    exact le_trans hsplit (add_le_add hpart1 hpart2)

/-! ### 5. Final assembly of all sparse, dense, and bounded-away regimes -/

lemma tendsto_zero_of_sparse_edges {d m₀ : ℕ} (p : ℕ → ℝ) (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (hp0 : Tendsto p atTop (𝓝 0))
    (hscale : Tendsto (fun L : ℕ => (L : ℝ) ^ d * p L ^ m₀) atTop (𝓝 0))
    (k : Kind) (size : ℕ → ℕ → Prop)
    (himp : ∀ L (G : SimpleGraph (Vertex d L)), G ≤ lattice d L →
      occurs k (size L) G →
      ∃ v : Vertex d L,
        letI := Classical.decRel G.Adj
        m₀ ≤ (G.induce (component G v : Set (Vertex d L))).edgeFinset.card) :
    Tendsto (occurrence d p k size) atTop (𝓝 0) := by
  have hbound_tendsto : Tendsto (fun L : ℕ =>
      2 * (2 * (d : ℝ)) ^ (2 * m₀) * ((L : ℝ) ^ d * p L ^ m₀)) atTop (𝓝 0) := by
    simpa using hscale.const_mul (2 * (2 * (d : ℝ)) ^ (2 * m₀))
  refine squeeze_zero' ?_ ?_ hbound_tendsto
  · exact Filter.Eventually.of_forall fun L => eventProbability_nonneg (hp L).1 (hp L).2 _
  · have hsmall : ∀ᶠ L in atTop, (2 * (d : ℝ)) ^ 2 * p L ≤ 1 / 2 := by
      have hprod : Tendsto (fun L : ℕ => (2 * (d : ℝ)) ^ 2 * p L) atTop (𝓝 0) := by
        simpa using hp0.const_mul ((2 * (d : ℝ)) ^ 2)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprod (1 / 2) (by norm_num)
      refine Filter.eventually_atTop.mpr ⟨N, fun L hL => ?_⟩
      have hL' := hN L hL
      rw [Real.dist_eq, sub_zero] at hL'
      linarith [(abs_le.mp (le_of_lt hL')).2]
    filter_upwards [hsmall] with L hL
    unfold occurrence
    exact le_trans (eventProbability_mono (hp L).1 (hp L).2 (himp L))
      (eventProbability_comp_edges_ge_le (hp L).1 (hp L).2 hL)

lemma tendsto_atTop_mul_const_pos {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun L => f L * g L) atTop atTop := by
  have hhalf : ∀ᶠ L in atTop, c / 2 ≤ g L := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (c / 2) (half_pos hc)
    refine Filter.eventually_atTop.mpr ⟨N, fun L hL => ?_⟩
    have hL' := hN L hL
    rw [Real.dist_eq] at hL'
    linarith [(abs_lt.mp hL').1]
  have hf_pos : ∀ᶠ L in atTop, 0 ≤ f L :=
    (Filter.tendsto_atTop.mp hf 0).mono fun _ h => h
  have hmul : Tendsto (fun L => (c / 2) * f L) atTop atTop :=
    hf.const_mul_atTop (half_pos hc)
  refine Filter.tendsto_atTop_mono' atTop ?_ hmul
  filter_upwards [hhalf, hf_pos] with L hgL hfL
  nlinarith

theorem main_proof : ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ p : ℕ → ℝ, (∀ L, 0 ≤ p L ∧ p L ≤ 1) →
    (Tendsto p atTop (𝓝 0) →
      (∀ k : Kind, k ≠ .tree →
        threshold d p (sparseExponent k) (occurrence d p k (fun _ _ => True))) ∧
      (∀ t : ℕ, 2 ≤ t →
        threshold d p (t - 1) (occurrence d p .tree (fun _ size => size = t)))) ∧
    (Tendsto p atTop (𝓝 1) → ∀ k : Kind,
      threshold d (fun L => 1 - p L) (denseExponent d k)
        (occurrence d p k (fun L size => 2 * size ≤ L ^ d))) ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L in atTop, ε ≤ p L ∧ p L ≤ 1 - ε) →
      ∀ k : Kind, Tendsto (occurrence d p k (fun L size => 2 * size ≤ L ^ d)) atTop (𝓝 1)) := by
  intro d hd p hp
  have hd2 : 2 ≤ d := by rcases hd with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Sparse regime: p → 0
    intro hp0
    have h1p_one : Tendsto (fun L => 1 - p L) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hp0
    refine ⟨?_, ?_⟩
    · intro k hk_ne
      cases k with
      | tree => exact absurd rfl hk_ne
      | unicycle =>
        constructor
        · intro hscale
          refine tendsto_zero_of_sparse_edges p hp hp0 hscale .unicycle (fun _ _ => True)
            fun L G hG ⟨v, hkv, _⟩ => ⟨v, ?_⟩
          have hr1 : 1 ≤ rank G v := by simp [Kind.matches] at hkv; omega
          exact (component_edges_of_kind hG v).1 hr1 |>.2
        · intro hdiv
          refine tendsto_one_of_exp_rect hd2 2 2 (by omega) (by omega) p hp .unicycle
            (fun _ _ => True) (by simp [Kind.matches]) (Filter.Eventually.of_forall fun _ => trivial) ?_
          have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((2 - 1) * 2 + 2 * (2 - 1)) *
              (1 - p L) ^ (2 * d * (2 * 2) - 2 * ((2 - 1) * 2 + 2 * (2 - 1))))) =
              fun L : ℕ => ((L : ℝ) ^ d * p L ^ 4) * (1 - p L) ^ (2 * d * 4 - 8) := by
            funext L; norm_num; ring
          rw [hrew]
          exact tendsto_atTop_mul_const_pos one_pos hdiv
            (by simpa using h1p_one.pow (2 * d * 4 - 8))
      | multicycle =>
        constructor
        · intro hscale
          refine tendsto_zero_of_sparse_edges p hp hp0 hscale .multicycle (fun _ _ => True)
            fun L G hG ⟨v, hkv, _⟩ => ⟨v, ?_⟩
          have hr2 : 2 ≤ rank G v := by simp [Kind.matches] at hkv; omega
          exact (component_edges_of_kind hG v).2.1 hr2 |>.2
        · intro hdiv
          refine tendsto_one_of_exp_rect hd2 2 3 (by omega) (by omega) p hp .multicycle
            (fun _ _ => True) (by simp [Kind.matches]) (Filter.Eventually.of_forall fun _ => trivial) ?_
          have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((2 - 1) * 3 + 2 * (3 - 1)) *
              (1 - p L) ^ (2 * d * (2 * 3) - 2 * ((2 - 1) * 3 + 2 * (3 - 1))))) =
              fun L : ℕ => ((L : ℝ) ^ d * p L ^ 7) * (1 - p L) ^ (2 * d * 6 - 14) := by
            funext L; norm_num; ring
          rw [hrew]
          exact tendsto_atTop_mul_const_pos one_pos hdiv
            (by simpa using h1p_one.pow (2 * d * 6 - 14))
    · intro t ht
      constructor
      · intro hscale
        refine tendsto_zero_of_sparse_edges p hp hp0 hscale .tree (fun _ sz => sz = t)
          fun L G hG ⟨v, hkv, hsz⟩ => ⟨v, ?_⟩
        have hr0 : rank G v = 0 := hkv
        have heq := (component_edges_of_kind hG v).2.2 hr0
        dsimp only at heq hsz
        omega
      · intro hdiv
        refine tendsto_one_of_exp_rect hd2 1 t (by omega) (by omega) p hp .tree
          (fun _ sz => sz = t) (by simp [Kind.matches]; omega)
          (Filter.Eventually.of_forall fun _ => by omega) ?_
        have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((1 - 1) * t + 1 * (t - 1)) *
            (1 - p L) ^ (2 * d * (1 * t) - 2 * ((1 - 1) * t + 1 * (t - 1))))) =
            fun L : ℕ => ((L : ℝ) ^ d * p L ^ (t - 1)) * (1 - p L) ^ (2 * d * t - 2 * (t - 1)) := by
          funext L; simp; ring
        rw [hrew]
        exact tendsto_atTop_mul_const_pos one_pos hdiv
          (by simpa using h1p_one.pow (2 * d * t - 2 * (t - 1)))
  · -- 2. Dense regime: p → 1
    intro hp1 k
    constructor
    · exact dense_subcritical_tendsto_zero hd p hp hp1 k
    · intro hdiv
      cases k with
      | tree =>
        have hexp : 2 * d * (1 * 1) - 2 * ((1 - 1) * 1 + 1 * (1 - 1)) = denseExponent d .tree := by
          rcases hd with rfl | rfl <;> decide
        refine tendsto_one_of_exp_rect hd2 1 1 (by omega) (by omega) p hp .tree
          (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
          have := Nat.pow_le_pow_left hL d
          rcases hd with rfl | rfl <;> omega
        · have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((1 - 1) * 1 + 1 * (1 - 1)) *
              (1 - p L) ^ (2 * d * (1 * 1) - 2 * ((1 - 1) * 1 + 1 * (1 - 1))))) =
              fun L : ℕ => (L : ℝ) ^ d * (1 - p L) ^ (denseExponent d .tree) := by
            funext L; rw [hexp]; simp
          rw [hrew]; exact hdiv
      | unicycle =>
        have hexp : 2 * d * (2 * 2) - 2 * ((2 - 1) * 2 + 2 * (2 - 1)) = denseExponent d .unicycle := by
          rcases hd with rfl | rfl <;> decide
        refine tendsto_one_of_exp_rect hd2 2 2 (by omega) (by omega) p hp .unicycle
          (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 3] with L hL
          have := Nat.pow_le_pow_left hL d
          rcases hd with rfl | rfl <;> omega
        · have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((2 - 1) * 2 + 2 * (2 - 1)) *
              (1 - p L) ^ (2 * d * (2 * 2) - 2 * ((2 - 1) * 2 + 2 * (2 - 1))))) =
              fun L : ℕ => ((L : ℝ) ^ d * (1 - p L) ^ (denseExponent d .unicycle)) * p L ^ 4 := by
            funext L; rw [hexp]; norm_num; ring
          rw [hrew]
          exact tendsto_atTop_mul_const_pos one_pos hdiv (by simpa using hp1.pow 4)
      | multicycle =>
        have hexp : 2 * d * (2 * 3) - 2 * ((2 - 1) * 3 + 2 * (3 - 1)) = denseExponent d .multicycle := by
          rcases hd with rfl | rfl <;> decide
        refine tendsto_one_of_exp_rect hd2 2 3 (by omega) (by omega) p hp .multicycle
          (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 4] with L hL
          have := Nat.pow_le_pow_left hL d
          rcases hd with rfl | rfl <;> omega
        · have hrew : (fun L : ℕ => (L : ℝ) ^ d * (p L ^ ((2 - 1) * 3 + 2 * (3 - 1)) *
              (1 - p L) ^ (2 * d * (2 * 3) - 2 * ((2 - 1) * 3 + 2 * (3 - 1))))) =
              fun L : ℕ => ((L : ℝ) ^ d * (1 - p L) ^ (denseExponent d .multicycle)) * p L ^ 7 := by
            funext L; rw [hexp]; norm_num; ring
          rw [hrew]
          exact tendsto_atTop_mul_const_pos one_pos hdiv (by simpa using hp1.pow 7)
  · -- 3. Bounded-away regime: ε ≤ p L ≤ 1 - ε eventually
    rintro ⟨ε, hε, hband⟩ k
    have hLd_top : Tendsto (fun L : ℕ => (L : ℝ) ^ d) atTop atTop := by
      have h1 : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hd_pos : 0 < d := by omega
      exact (tendsto_pow_atTop (by omega : d ≠ 0)).comp h1
    have hdiv_of : ∀ (e1 e2 : ℕ),
        Tendsto (fun L : ℕ => (L : ℝ) ^ d * (p L ^ e1 * (1 - p L) ^ e2)) atTop atTop := by
      intro e1 e2
      have hc : 0 < ε ^ e1 * ε ^ e2 := by positivity
      refine Filter.tendsto_atTop_mono' atTop ?_ (hLd_top.const_mul_atTop hc)
      filter_upwards [hband] with L ⟨hlo, hhi⟩
      have h1 : ε ^ e1 ≤ p L ^ e1 := pow_le_pow_left₀ (le_of_lt hε) hlo e1
      have h2 : ε ^ e2 ≤ (1 - p L) ^ e2 := pow_le_pow_left₀ (le_of_lt hε) (by linarith) e2
      have hprod : ε ^ e1 * ε ^ e2 ≤ p L ^ e1 * (1 - p L) ^ e2 :=
        mul_le_mul h1 h2 (by positivity) (pow_nonneg (hp L).1 e1)
      calc ε ^ e1 * ε ^ e2 * (L : ℝ) ^ d = (L : ℝ) ^ d * (ε ^ e1 * ε ^ e2) := mul_comm _ _
        _ ≤ (L : ℝ) ^ d * (p L ^ e1 * (1 - p L) ^ e2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    cases k with
    | tree =>
      refine tendsto_one_of_exp_rect hd2 1 1 (by omega) (by omega) p hp .tree
        (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ (hdiv_of _ _)
      filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have := Nat.pow_le_pow_left hL d
      rcases hd with rfl | rfl <;> omega
    | unicycle =>
      refine tendsto_one_of_exp_rect hd2 2 2 (by omega) (by omega) p hp .unicycle
        (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ (hdiv_of _ _)
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      have := Nat.pow_le_pow_left hL d
      rcases hd with rfl | rfl <;> omega
    | multicycle =>
      refine tendsto_one_of_exp_rect hd2 2 3 (by omega) (by omega) p hp .multicycle
        (fun L sz => 2 * sz ≤ L ^ d) (by simp [Kind.matches]) ?_ (hdiv_of _ _)
      filter_upwards [Filter.eventually_ge_atTop 4] with L hL
      have := Nat.pow_le_pow_left hL d
      rcases hd with rfl | rfl <;> omega

end OMA.P_mo_108265

theorem OMA.solution : type_of% @OMA.S_mo_108265.main :=
  OMA.P_mo_108265.main_proof

