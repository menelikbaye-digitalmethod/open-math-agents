import OMAStatements.S_arxiv_2609_07728
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace OMA.R_arxiv_2609_07728_R1

open Classical
open OMA.S_arxiv_2609_07728
open scoped BigOperators

/-- Forward direction of the simple-graph Equivalence Conjecture
(Kirillov-Nenashev-Shapiro-Vaintrob, arXiv:2609.07728, Conjecture 8.1):
for simple graphs on the same vertex set `Fin n` (`n ≥ 3`) with the same number of edges,
equality of loopy polynomials implies equality of Noble-Welsh `U`-polynomials. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    3 ≤ n → (edges G).card = (edges H).card →
    loopy G = loopy H → uPolynomial G = uPolynomial H

/-- Reverse direction of the simple-graph Equivalence Conjecture / simple-graph Merino-Noble
specialization (Kirillov-Nenashev-Shapiro-Vaintrob, arXiv:2609.07728, Conjecture 8.1 and Section 8.3):
for simple graphs on the same vertex set `Fin n` (`n ≥ 3`) with the same number of edges,
equality of Noble-Welsh `U`-polynomials implies equality of loopy polynomials. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    3 ≤ n → (edges G).card = (edges H).card →
    uPolynomial G = uPolynomial H → loopy G = loopy H

/-! ### Section 1: Basic properties of edges, spanningGraph, edgeKey, and components -/

lemma mem_edges_iff {n : ℕ} {G : SimpleGraph (Fin n)} {e : Edge n} :
    e ∈ edges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  unfold edges
  simp

lemma edge_lt_of_mem_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Edge n} (he : e ∈ edges G) :
    e.1 < e.2 :=
  (mem_edges_iff.mp he).1

lemma edge_ne_of_mem_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Edge n} (he : e ∈ edges G) :
    e.1 ≠ e.2 :=
  ne_of_lt (edge_lt_of_mem_edges he)

lemma spanningGraph_adj {n : ℕ} {F : Finset (Edge n)} {u v : Fin n} :
    (spanningGraph F).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F) := by
  unfold spanningGraph
  simp [SimpleGraph.fromRel_adj]

lemma spanningGraph_mono {n : ℕ} {F₁ F₂ : Finset (Edge n)} (h : F₁ ⊆ F₂) :
    spanningGraph F₁ ≤ spanningGraph F₂ := by
  intro u v hadj
  rw [spanningGraph_adj] at hadj ⊢
  rcases hadj with ⟨hne, h1 | h2⟩
  · exact ⟨hne, Or.inl (h h1)⟩
  · exact ⟨hne, Or.inr (h h2)⟩

lemma spanningGraph_empty {n : ℕ} : spanningGraph (∅ : Finset (Edge n)) = ⊥ := by
  ext u v
  simp [spanningGraph_adj]

lemma spanningGraph_insert {n : ℕ} {F : Finset (Edge n)} {e : Edge n} (hne : e.1 ≠ e.2) :
    spanningGraph (insert e F) = spanningGraph F ⊔ SimpleGraph.edge e.1 e.2 := by
  ext u v
  rw [spanningGraph_adj, SimpleGraph.sup_adj, spanningGraph_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨huv, h1 | h2⟩
    · rw [Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · right; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · left; exact ⟨huv, Or.inl h1⟩
    · rw [Finset.mem_insert] at h2
      rcases h2 with heq | h2
      · cases heq
        right; exact ⟨Or.inr ⟨rfl, rfl⟩, huv⟩
      · left; exact ⟨huv, Or.inr h2⟩
  · rintro (⟨huv, hF⟩ | ⟨hsym, huv⟩)
    · refine ⟨huv, ?_⟩
      rcases hF with h1 | h2
      · exact Or.inl (Finset.mem_insert_of_mem h1)
      · exact Or.inr (Finset.mem_insert_of_mem h2)
    · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, Or.inl (Finset.mem_insert_self _ _)⟩
      · exact ⟨hne.symm, Or.inr (Finset.mem_insert_self _ _)⟩

lemma edgeKey_inj {n : ℕ} {e₁ e₂ : Edge n} : edgeKey e₁ = edgeKey e₂ ↔ e₁ = e₂ := by
  constructor
  · intro h
    unfold edgeKey at h
    have h1a : e₁.2.val < n := e₁.2.isLt
    have h2a : e₂.2.val < n := e₂.2.isLt
    have hf : e₁.1.val = e₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (e₁.1.val + 1) * n ≤ e₂.1.val * n := Nat.mul_le_mul_right n hlt
        have : e₁.1.val * n + n ≤ e₂.1.val * n := by simpa [Nat.add_mul] using hle
        omega
      · have hle : (e₂.1.val + 1) * n ≤ e₁.1.val * n := Nat.mul_le_mul_right n hgt
        have : e₂.1.val * n + n ≤ e₁.1.val * n := by simpa [Nat.add_mul] using hle
        omega
    have hs : e₁.2.val = e₂.2.val := by
      rw [hf] at h
      omega
    exact Prod.ext (Fin.ext hf) (Fin.ext hs)
  · rintro rfl; rfl

lemma components_eq_ofSetoid_parts {n : ℕ} (F : Finset (Edge n)) :
    let s : Setoid (Fin n) :=
      ⟨(spanningGraph F).Reachable,
        SimpleGraph.Reachable.refl,
        fun h => h.symm,
        fun h1 h2 => h1.trans h2⟩
    components F = (Finpartition.ofSetoid s).parts := by
  intro s
  unfold components Finpartition.ofSetoid Finpartition.ofSetSetoid
  rfl

lemma components_eq_of_reachable_eq {n : ℕ} {F₁ F₂ : Finset (Edge n)}
    (h : (spanningGraph F₁).Reachable = (spanningGraph F₂).Reachable) :
    components F₁ = components F₂ := by
  unfold components
  simp [h]

lemma sum_card_components {n : ℕ} (F : Finset (Edge n)) :
    ∑ B ∈ components F, B.card = n := by
  let s : Setoid (Fin n) :=
    ⟨(spanningGraph F).Reachable,
      SimpleGraph.Reachable.refl,
      fun h => h.symm,
      fun h1 h2 => h1.trans h2⟩
  have hc : components F = (Finpartition.ofSetoid s).parts := components_eq_ofSetoid_parts F
  rw [hc]
  simpa using (Finpartition.ofSetoid s).sum_card_parts

lemma card_pos_of_mem_components {n : ℕ} {F : Finset (Edge n)} {B : Finset (Fin n)}
    (hB : B ∈ components F) : 1 ≤ B.card := by
  let s : Setoid (Fin n) :=
    ⟨(spanningGraph F).Reachable,
      SimpleGraph.Reachable.refl,
      fun h => h.symm,
      fun h1 h2 => h1.trans h2⟩
  have hc : components F = (Finpartition.ofSetoid s).parts := components_eq_ofSetoid_parts F
  rw [hc] at hB
  exact Finset.Nonempty.card_pos ((Finpartition.ofSetoid s).nonempty_of_mem_parts hB)

lemma components_card_le {n : ℕ} (F : Finset (Edge n)) : (components F).card ≤ n := by
  let s : Setoid (Fin n) :=
    ⟨(spanningGraph F).Reachable,
      SimpleGraph.Reachable.refl,
      fun h => h.symm,
      fun h1 h2 => h1.trans h2⟩
  have hc : components F = (Finpartition.ofSetoid s).parts := components_eq_ofSetoid_parts F
  rw [hc]
  simpa using (Finpartition.ofSetoid s).card_parts_le_card

lemma components_empty_card {n : ℕ} : (components (∅ : Finset (Edge n))).card = n := by
  unfold components
  rw [spanningGraph_empty]
  have himg : (Finset.univ.image fun u : Fin n =>
      Finset.univ.filter fun v : Fin n => (⊥ : SimpleGraph (Fin n)).Reachable u v) =
      Finset.univ.image (fun u : Fin n => ({u} : Finset (Fin n))) := by
    refine Finset.image_congr fun u _ => ?_
    ext v
    simp [SimpleGraph.reachable_bot, eq_comm]
  rw [himg, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
    Fintype.card_fin]

lemma sup_edge_reachable_iff {V : Type*} (H : SimpleGraph V) (a b u v : V) :
    (H ⊔ SimpleGraph.edge a b).Reachable u v ↔
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable b v) ∨
        (H.Reachable u b ∧ H.Reachable a v) := by
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => left; exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
      rcases hadj with hH | ⟨hsym, _⟩
      · have hxyR : H.Reachable x y := hH.reachable
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hxyR.trans h1
        · right; left; exact ⟨hxyR.trans h1, h2⟩
        · right; right; exact ⟨hxyR.trans h1, h2⟩
      · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · left; exact h1.symm.trans h2
          · left; exact h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨h1, h2⟩
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · left; exact h2
          · left; exact h1.symm.trans h2
  · have hle : H ≤ H ⊔ SimpleGraph.edge a b := le_sup_left
    rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h1.mono hle
    · by_cases hab : a = b
      · subst hab; exact (h1.trans h2).mono hle
      · have hadj : (H ⊔ SimpleGraph.edge a b).Adj a b := by
          rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
        exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))
    · by_cases hab : a = b
      · subst hab; exact (h1.trans h2).mono hle
      · have hadj : (H ⊔ SimpleGraph.edge a b).Adj b a := by
          rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hab⟩
        exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))

lemma components_insert_of_not_reachable {n : ℕ} {F : Finset (Edge n)} {e : Edge n}
    (hne : e.1 ≠ e.2) (hnr : ¬ (spanningGraph F).Reachable e.1 e.2) :
    (components (insert e F)).card + 1 = (components F).card := by
  let compF (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun v => (spanningGraph F).Reachable u v
  let compI (u : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v => (spanningGraph (insert e F)).Reachable u v
  let C₁ := compF e.1
  let C₂ := compF e.2
  have hC₁ : C₁ ∈ components F := Finset.mem_image_of_mem compF (Finset.mem_univ e.1)
  have hC₂ : C₂ ∈ components F := Finset.mem_image_of_mem compF (Finset.mem_univ e.2)
  have hC12_ne : C₁ ≠ C₂ := by
    intro heq
    have he2 : e.2 ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    rw [← heq] at he2
    exact hnr (Finset.mem_filter.mp he2).2
  have hcompI_eq : ∀ u : Fin n,
      compI u = if (spanningGraph F).Reachable u e.1 ∨ (spanningGraph F).Reachable u e.2 then
        C₁ ∪ C₂ else compF u := by
    intro u
    ext v
    simp only [compI, compF, C₁, C₂, spanningGraph_insert hne, sup_edge_reachable_iff]
    split_ifs with h
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h with hu1 | hu2
      · constructor
        · rintro (huv | ⟨_, h2v⟩ | ⟨hub, _⟩)
          · exact Or.inl (hu1.symm.trans huv)
          · exact Or.inr h2v
          · exact False.elim (hnr (hu1.symm.trans hub))
        · rintro (h1v | h2v)
          · exact Or.inl (hu1.trans h1v)
          · exact Or.inr (Or.inl ⟨hu1, h2v⟩)
      · constructor
        · rintro (huv | ⟨hua, _⟩ | ⟨_, h1v⟩)
          · exact Or.inr (hu2.symm.trans huv)
          · exact False.elim (hnr (hua.symm.trans hu2))
          · exact Or.inl h1v
        · rintro (h1v | h2v)
          · exact Or.inr (Or.inr ⟨hu2, h1v⟩)
          · exact Or.inl (hu2.trans h2v)
    · push Not at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (huv | ⟨hu1, _⟩ | ⟨hu2, _⟩)
        · exact huv
        · exact False.elim (h.1 hu1)
        · exact False.elim (h.2 hu2)
      · intro huv; exact Or.inl huv
  have hset : components (insert e F) = insert (C₁ ∪ C₂) ((components F).erase C₁ |>.erase C₂) := by
    ext B
    simp only [components, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨u, rfl⟩
      change (compI u = C₁ ∪ C₂) ∨ _
      rw [hcompI_eq u]
      split_ifs with h
      · exact Or.inl rfl
      · have hcomp_eq : compF u = compI u := ((hcompI_eq u).trans (if_neg h)).symm
        push Not at h
        right
        refine ⟨?_, ?_, u, hcomp_eq⟩
        · intro heq
          have hu : u ∈ compI u := by
            rw [← hcomp_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
          change u ∈ Finset.univ.filter (fun v => (spanningGraph (insert e F)).Reachable u v) at hu
          rw [heq] at hu
          exact h.2 (Finset.mem_filter.mp hu).2.symm
        · intro heq
          have hu : u ∈ compI u := by
            rw [← hcomp_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
          change u ∈ Finset.univ.filter (fun v => (spanningGraph (insert e F)).Reachable u v) at hu
          rw [heq] at hu
          exact h.1 (Finset.mem_filter.mp hu).2.symm
    · rintro (rfl | ⟨hne2, hne1, u, rfl⟩)
      · refine ⟨e.1, ?_⟩
        change compI e.1 = C₁ ∪ C₂
        rw [hcompI_eq e.1, if_pos (Or.inl (SimpleGraph.Reachable.refl _))]
      · refine ⟨u, ?_⟩
        change compI u = compF u
        have hnot : ¬ ((spanningGraph F).Reachable u e.1 ∨ (spanningGraph F).Reachable u e.2) := by
          rintro (hu1 | hu2)
          · apply hne1
            ext v; simp only [compF, C₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hu1.symm.trans h, fun h => hu1.trans h⟩
          · apply hne2
            ext v; simp only [compF, C₂, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hu2.symm.trans h, fun h => hu2.trans h⟩
        exact (hcompI_eq u).trans (if_neg hnot)
  have hnotMem : C₁ ∪ C₂ ∉ ((components F).erase C₁ |>.erase C₂) := by
    simp only [Finset.mem_erase, components, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨_, hne1, u, hu⟩
    change compF u = C₁ ∪ C₂ at hu
    have he1 : e.1 ∈ C₁ ∪ C₂ :=
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩)
    rw [← hu] at he1
    have hu1 : (spanningGraph F).Reachable u e.1 := (Finset.mem_filter.mp he1).2
    apply hne1
    rw [← hu]
    ext v; simp only [compF, C₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hu1.symm.trans h, fun h => hu1.trans h⟩
  have hC₂_mem : C₂ ∈ (components F).erase C₁ := Finset.mem_erase.mpr ⟨hC12_ne.symm, hC₂⟩
  rw [hset, Finset.card_insert_of_notMem hnotMem]
  have hc1 := Finset.card_erase_add_one hC₂_mem
  have hc2 := Finset.card_erase_add_one hC₁
  omega

lemma forest_card_add_components_card {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Edge n)}
    (hFG : F ⊆ edges G) (hAcyc : (spanningGraph F).IsAcyclic) :
    F.card + (components F).card = n := by
  induction F using Finset.induction with
  | empty =>
    simp [components_empty_card]
  | @insert e F heNotMem ih =>
    have heG : e ∈ edges G := hFG (Finset.mem_insert_self e F)
    have hFG' : F ⊆ edges G := (Finset.subset_insert e F).trans hFG
    have hlt : e.1 < e.2 := edge_lt_of_mem_edges heG
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    have hnadj : ¬ (spanningGraph F).Adj e.1 e.2 := by
      rw [spanningGraph_adj]
      rintro ⟨_, h1 | h2⟩
      · exact heNotMem h1
      · have hlt2 := edge_lt_of_mem_edges (hFG' h2)
        exact lt_asymm hlt hlt2
    rw [spanningGraph_insert hne, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff] at hAcyc
    rcases hAcyc with ⟨hAcycF, hreach⟩
    have hnr : ¬ (spanningGraph F).Reachable e.1 e.2 := by
      intro hr
      rcases hreach hr with heq | hadj
      · exact hne heq
      · exact hnadj hadj
    have hcomp := components_insert_of_not_reachable hne hnr
    have hih := ih hFG' hAcycF
    rw [Finset.card_insert_of_notMem heNotMem]
    omega

lemma forest_card_eq_sum_pred {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Edge n)}
    (hF : F ∈ forests G) :
    F.card = ∑ B ∈ components F, (B.card - 1) := by
  unfold forests at hF
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  have h1 := forest_card_add_components_card hF.1 hF.2
  have h2 := sum_card_components F
  have h3 : ∑ B ∈ components F, (B.card - 1) + (components F).card = ∑ B ∈ components F, B.card := by
    rw [Finset.card_eq_sum_ones (components F), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hpos := card_pos_of_mem_components hB
    omega
  omega

/-! ### Section 2: Activity-interval bijection and Noble-Welsh / Stanley equivalence -/

lemma sum_powerset_pow {R : Type*} [CommSemiring R] {α : Type*} [DecidableEq α]
    (S : Finset α) (x : R) :
    ∑ J ∈ S.powerset, x ^ J.card = (1 + x) ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha, pow_succ]
    · have himg : ∑ J ∈ s.powerset.image (insert a), x ^ J.card =
          x * ∑ J ∈ s.powerset, x ^ J.card := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun J hJ => ?_
          have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
          rw [Finset.card_insert_of_notMem haJ, pow_succ']
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
          have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
          have h := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h
      rw [himg, ih]
      ring
    · rw [Finset.disjoint_left]
      intro J hJ₁ hJ₂
      rw [Finset.mem_image] at hJ₂
      rcases hJ₂ with ⟨K, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hJ₁ (Finset.mem_insert_self a K))

lemma phi_step {n : ℕ} {A : Finset (Edge n)} {e : Edge n}
    (he : e ∈ A) (hmin : ∀ f ∈ A, edgeKey e ≤ edgeKey f) :
    let phi (S : Finset (Edge n)) :=
      S.filter fun x => ¬ (spanningGraph (S.filter fun y => edgeKey x < edgeKey y)).Reachable x.1 x.2
    let A' := A.erase e
    phi A = if (spanningGraph A').Reachable e.1 e.2 then phi A' else insert e (phi A') := by
  intro phi A'
  have hlt : ∀ f ∈ A', edgeKey e < edgeKey f := by
    intro f hf
    have hfA : f ∈ A := Finset.mem_of_mem_erase hf
    have hne : f ≠ e := Finset.ne_of_mem_erase hf
    have hle := hmin f hfA
    have hkne : edgeKey e ≠ edgeKey f := fun hk => hne (edgeKey_inj.mp hk).symm
    omega
  have hfilt_e : (A.filter fun y => edgeKey e < edgeKey y) = A' := by
    ext y
    simp only [A', Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hyA, hky⟩
      exact ⟨fun hye => by subst hye; exact lt_irrefl _ hky, hyA⟩
    · rintro ⟨hne, hyA⟩
      exact ⟨hyA, hlt y (Finset.mem_erase.mpr ⟨hne, hyA⟩)⟩
  have hfilt_other : ∀ f ∈ A',
      (A.filter fun y => edgeKey f < edgeKey y) = (A'.filter fun y => edgeKey f < edgeKey y) := by
    intro f hf
    have hef : edgeKey e < edgeKey f := hlt f hf
    ext y
    simp only [A', Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hyA, hfy⟩
      refine ⟨⟨?_, hyA⟩, hfy⟩
      rintro rfl
      omega
    · rintro ⟨⟨_, hyA⟩, hfy⟩
      exact ⟨hyA, hfy⟩
  split_ifs with hr
  · ext x
    simp only [phi, Finset.mem_filter]
    constructor
    · rintro ⟨hxA, hnx⟩
      have hxe : x ≠ e := by
        rintro rfl
        rw [hfilt_e] at hnx
        exact hnx hr
      have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hxe, hxA⟩
      rw [hfilt_other x hxA'] at hnx
      exact ⟨hxA', hnx⟩
    · rintro ⟨hxA', hnx⟩
      rw [← hfilt_other x hxA'] at hnx
      exact ⟨Finset.mem_of_mem_erase hxA', hnx⟩
  · ext x
    simp only [phi, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hxA, hnx⟩
      by_cases hxe : x = e
      · exact Or.inl hxe
      · have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hxe, hxA⟩
        rw [hfilt_other x hxA'] at hnx
        exact Or.inr ⟨hxA', hnx⟩
    · rintro (rfl | ⟨hxA', hnx⟩)
      · rw [hfilt_e]
        exact ⟨he, hr⟩
      · rw [← hfilt_other x hxA'] at hnx
        exact ⟨Finset.mem_of_mem_erase hxA', hnx⟩

lemma phi_acyclic_and_reachable {n : ℕ} {G : SimpleGraph (Fin n)} :
    let phi (S : Finset (Edge n)) :=
      S.filter fun x => ¬ (spanningGraph (S.filter fun y => edgeKey x < edgeKey y)).Reachable x.1 x.2
    ∀ (k : ℕ) (A : Finset (Edge n)), A ⊆ edges G → A.card = k →
      (spanningGraph (phi A)).IsAcyclic ∧
        (spanningGraph (phi A)).Reachable = (spanningGraph A).Reachable := by
  intro phi k
  induction k with
  | zero =>
    intro A _ hcard
    rw [Finset.card_eq_zero.mp hcard]
    have hp : phi ∅ = ∅ := by simp [phi]
    rw [hp, spanningGraph_empty]
    exact ⟨SimpleGraph.isAcyclic_bot, rfl⟩
  | succ k ih =>
    intro A hAG hcard
    have hneA : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, heA, hmin⟩ := A.exists_min_image edgeKey hneA
    let A' := A.erase e
    have hA'G : A' ⊆ edges G := (Finset.erase_subset e A).trans hAG
    have hA'card : A'.card = k := by
      have hc : A'.card + 1 = A.card := Finset.card_erase_add_one heA
      omega
    obtain ⟨hAcyc', hReach'⟩ := ih A' hA'G hA'card
    have hstep : phi A = if (spanningGraph A').Reachable e.1 e.2 then phi A' else insert e (phi A') :=
      phi_step heA hmin
    have hene : e.1 ≠ e.2 := edge_ne_of_mem_edges (hAG heA)
    have hA_ins : A = insert e A' := (Finset.insert_erase heA).symm
    have hReachA_eq : ∀ (H₁ H₂ : SimpleGraph (Fin n)),
        H₁.Reachable = H₂.Reachable →
        (H₁ ⊔ SimpleGraph.edge e.1 e.2).Reachable = (H₂ ⊔ SimpleGraph.edge e.1 e.2).Reachable := by
      intro H₁ H₂ hEq
      ext u v
      simp [sup_edge_reachable_iff, hEq]
    rw [hstep]
    split_ifs with hr
    · refine ⟨hAcyc', ?_⟩
      rw [hReach', hA_ins, spanningGraph_insert hene]
      ext u v
      rw [sup_edge_reachable_iff]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact h1.trans (hr.trans h2)
        · exact h1.trans (hr.symm.trans h2)
    · have hr_phi : ¬ (spanningGraph (phi A')).Reachable e.1 e.2 := by
        rwa [hReach']
      rw [spanningGraph_insert hene]
      refine ⟨hAcyc'.sup_edge_of_not_reachable hr_phi, ?_⟩
      rw [hA_ins, spanningGraph_insert hene]
      exact hReachA_eq _ _ hReach'

lemma phi_sdiff_subset_active {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)}
    (hAG : A ⊆ edges G) :
    let phi (S : Finset (Edge n)) :=
      S.filter fun x => ¬ (spanningGraph (S.filter fun y => edgeKey x < edgeKey y)).Reachable x.1 x.2
    A \ phi A ⊆ activeEdges G (phi A) := by
  intro phi e he
  rw [Finset.mem_sdiff] at he
  rcases he with ⟨heA, heNotPhi⟩
  have hreachA : (spanningGraph (A.filter fun y => edgeKey e < edgeKey y)).Reachable e.1 e.2 := by
    by_contra hnr
    exact heNotPhi (Finset.mem_filter.mpr ⟨heA, hnr⟩)
  let Ak := A.filter fun y => edgeKey e < edgeKey y
  have hAkG : Ak ⊆ edges G := (Finset.filter_subset _ A).trans hAG
  have hphi_comm : phi Ak = (phi A).filter fun y => edgeKey e < edgeKey y := by
    ext x
    simp only [phi, Ak, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, hex⟩, hnx⟩
      refine ⟨⟨hxA, ?_⟩, hex⟩
      have heq : (A.filter fun y => edgeKey e < edgeKey y).filter (fun y => edgeKey x < edgeKey y) =
          A.filter (fun y => edgeKey x < edgeKey y) := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, _⟩, hxy⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨⟨hy, lt_trans hex hxy⟩, hxy⟩⟩
      rwa [heq] at hnx
    · rintro ⟨⟨hxA, hnx⟩, hex⟩
      refine ⟨⟨hxA, hex⟩, ?_⟩
      have heq : (A.filter fun y => edgeKey e < edgeKey y).filter (fun y => edgeKey x < edgeKey y) =
          A.filter (fun y => edgeKey x < edgeKey y) := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, _⟩, hxy⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨⟨hy, lt_trans hex hxy⟩, hxy⟩⟩
      rwa [heq]
  have hEqReach := (phi_acyclic_and_reachable Ak.card Ak hAkG rfl).2
  unfold activeEdges
  rw [Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨⟨hAG heA, heNotPhi⟩, ?_⟩
  rw [← hphi_comm, hEqReach]
  exact hreachA

lemma phi_eq_of_interval {n : ℕ} {G : SimpleGraph (Fin n)} {F A : Finset (Edge n)}
    (hF : F ∈ forests G) (hFA : F ⊆ A) (hAF : A \ F ⊆ activeEdges G F) :
    (A.filter fun x => ¬ (spanningGraph (A.filter fun y => edgeKey x < edgeKey y)).Reachable x.1 x.2) = F := by
  unfold forests at hF
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  rcases hF with ⟨hFG, hAcyc⟩
  have hReach_k : ∀ k : ℕ,
      (spanningGraph (A.filter fun y => k < edgeKey y)).Reachable =
        (spanningGraph (F.filter fun y => k < edgeKey y)).Reachable := by
    intro k
    ext u v
    constructor
    · intro hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih =>
        have hxy : (spanningGraph (F.filter fun g => k < edgeKey g)).Reachable x y := by
          rw [spanningGraph_adj] at hadj
          rcases hadj with ⟨hne, h1 | h2⟩
          · rw [Finset.mem_filter] at h1
            rcases h1 with ⟨h1A, hk1⟩
            by_cases h1F : (x, y) ∈ F
            · exact (spanningGraph_adj.mpr ⟨hne, Or.inl (Finset.mem_filter.mpr ⟨h1F, hk1⟩)⟩).reachable
            · have hact : (x, y) ∈ activeEdges G F := hAF (Finset.mem_sdiff.mpr ⟨h1A, h1F⟩)
              unfold activeEdges at hact
              rw [Finset.mem_filter] at hact
              refine hact.2.mono (spanningGraph_mono fun g hg => ?_)
              rw [Finset.mem_filter] at hg ⊢
              exact ⟨hg.1, lt_trans hk1 hg.2⟩
          · rw [Finset.mem_filter] at h2
            rcases h2 with ⟨h2A, hk2⟩
            by_cases h2F : (y, x) ∈ F
            · exact (spanningGraph_adj.mpr ⟨hne, Or.inr (Finset.mem_filter.mpr ⟨h2F, hk2⟩)⟩).reachable
            · have hact : (y, x) ∈ activeEdges G F := hAF (Finset.mem_sdiff.mpr ⟨h2A, h2F⟩)
              unfold activeEdges at hact
              rw [Finset.mem_filter] at hact
              refine (hact.2.mono (spanningGraph_mono fun g hg => ?_)).symm
              rw [Finset.mem_filter] at hg ⊢
              exact ⟨hg.1, lt_trans hk2 hg.2⟩
        exact hxy.trans ih
    · intro hr
      exact hr.mono (spanningGraph_mono (Finset.filter_subset_filter _ hFA))
  ext e
  simp only [Finset.mem_filter]
  rw [hReach_k (edgeKey e)]
  constructor
  · rintro ⟨heA, hnr⟩
    by_contra heNotF
    have hact : e ∈ activeEdges G F := hAF (Finset.mem_sdiff.mpr ⟨heA, heNotF⟩)
    unfold activeEdges at hact
    rw [Finset.mem_filter] at hact
    exact hnr hact.2
  · intro heF
    refine ⟨hFA heF, ?_⟩
    have heG : e ∈ edges G := hFG heF
    have hlt : e.1 < e.2 := edge_lt_of_mem_edges heG
    have hadjF : (spanningGraph F).Adj e.1 e.2 :=
      spanningGraph_adj.mpr ⟨ne_of_lt hlt, Or.inl heF⟩
    have hbr : (spanningGraph F).IsBridge s(e.1, e.2) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcyc hadjF
    rw [SimpleGraph.isBridge_iff] at hbr
    intro hr
    apply hbr
    refine hr.mono ?_
    intro u v huv
    rw [spanningGraph_adj] at huv
    rw [SimpleGraph.deleteEdges_adj, spanningGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    rcases huv with ⟨huv_ne, h1 | h2⟩
    · rw [Finset.mem_filter] at h1
      rcases h1 with ⟨h1F, hk1⟩
      refine ⟨⟨huv_ne, Or.inl h1F⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact lt_irrefl _ hk1
      · exact lt_asymm hlt (edge_lt_of_mem_edges (hFG h1F))
    · rw [Finset.mem_filter] at h2
      rcases h2 with ⟨h2F, hk2⟩
      refine ⟨⟨huv_ne, Or.inr h2F⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact lt_asymm hlt (edge_lt_of_mem_edges (hFG h2F))
      · exact lt_irrefl _ hk2

theorem tutteSymmetric_eq_aeval_uPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) :
    tutteSymmetric G =
      MvPolynomial.aeval
        (fun o : Option ℕ =>
          match o with
          | none => 1 + MvPolynomial.X none
          | some s => MvPolynomial.X none ^ (s - 1) * MvPolynomial.X (some s))
        (uPolynomial G) := by
  let phi (S : Finset (Edge n)) :=
    S.filter fun x => ¬ (spanningGraph (S.filter fun y => edgeKey x < edgeKey y)).Reachable x.1 x.2
  unfold tutteSymmetric uPolynomial
  rw [map_sum]
  have hbij : ∑ A ∈ (edges G).powerset,
        MvPolynomial.X none ^ A.card * ∏ B ∈ components A, MvPolynomial.X (some B.card) =
      ∑ p ∈ (forests G).sigma (fun F => (activeEdges G F).powerset),
        (MvPolynomial.X none ^ (p.1 ∪ p.2).card *
          ∏ B ∈ components (p.1 ∪ p.2), MvPolynomial.X (some B.card) : GraphPolynomial) := by
    refine (Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_powerset] at hp
      rcases hp with ⟨hpF, hpJ⟩
      unfold forests at hpF
      rw [Finset.mem_filter, Finset.mem_powerset] at hpF
      have hactG : activeEdges G p.1 ⊆ edges G := by
        unfold activeEdges
        exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      exact Finset.mem_powerset.mpr (Finset.union_subset hpF.1 (hpJ.trans hactG))
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hdisj₁ : Disjoint p₁.1 p₁.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxact := hp₁.2 hx2
        unfold activeEdges at hxact
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxact).1).2 hx1
      have hdisj₂ : Disjoint p₂.1 p₂.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxact := hp₂.2 hx2
        unfold activeEdges at hxact
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxact).1).2 hx1
      have hs₁ : (p₁.1 ∪ p₁.2) \ p₁.1 = p₁.2 := Finset.union_sdiff_cancel_left hdisj₁
      have hs₂ : (p₂.1 ∪ p₂.2) \ p₂.1 = p₂.2 := Finset.union_sdiff_cancel_left hdisj₂
      have hphi₁ : phi (p₁.1 ∪ p₁.2) = p₁.1 :=
        phi_eq_of_interval hp₁.1 Finset.subset_union_left (by rw [hs₁]; exact hp₁.2)
      have hphi₂ : phi (p₂.1 ∪ p₂.2) = p₂.1 :=
        phi_eq_of_interval hp₂.1 Finset.subset_union_left (by rw [hs₂]; exact hp₂.2)
      have hf_eq : p₁.1 = p₂.1 := by rw [← hphi₁, heq, hphi₂]
      refine Sigma.ext hf_eq (heq_of_eq ?_)
      rw [← hs₁, heq, hf_eq, hs₂]
    · intro A hA
      rw [Finset.mem_powerset] at hA
      refine ⟨⟨phi A, A \ phi A⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powerset]
        refine ⟨?_, phi_sdiff_subset_active hA⟩
        unfold forests
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨(Finset.filter_subset _ A).trans hA, (phi_acyclic_and_reachable A.card A hA rfl).1⟩
      · exact Finset.union_sdiff_of_subset (Finset.filter_subset _ A)
    · intro p _; rfl
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun F hF => ?_
  simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_X]
  have hsumJ : ∑ J ∈ (activeEdges G F).powerset,
      (MvPolynomial.X none ^ (F ∪ J).card *
        ∏ B ∈ components (F ∪ J), MvPolynomial.X (some B.card) : GraphPolynomial) =
      (∑ J ∈ (activeEdges G F).powerset, (MvPolynomial.X none : GraphPolynomial) ^ J.card) *
        (MvPolynomial.X none ^ F.card * ∏ B ∈ components F, MvPolynomial.X (some B.card)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_powerset] at hJ
    have hdisj : Disjoint F J := by
      rw [Finset.disjoint_left]
      intro x hxF hxJ
      have hxact := hJ hxJ
      unfold activeEdges at hxact
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxact).1).2 hxF
    have hs : (F ∪ J) \ F = J := Finset.union_sdiff_cancel_left hdisj
    have hphiFJ : phi (F ∪ J) = F :=
      phi_eq_of_interval hF Finset.subset_union_left (by rw [hs]; exact hJ)
    have hFG : F ⊆ edges G := by
      unfold forests at hF
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hFJ_G : F ∪ J ⊆ edges G := by
      refine Finset.union_subset hFG (hJ.trans ?_)
      unfold activeEdges
      exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hReachFJ : (spanningGraph (F ∪ J)).Reachable = (spanningGraph F).Reachable := by
      have hr : (spanningGraph (phi (F ∪ J))).Reachable = (spanningGraph (F ∪ J)).Reachable :=
        (phi_acyclic_and_reachable (F ∪ J).card (F ∪ J) hFJ_G rfl).2
      rw [hphiFJ] at hr
      exact hr.symm
    rw [components_eq_of_reachable_eq hReachFJ, Finset.card_union_of_disjoint hdisj, pow_add]
    ring
  rw [hsumJ, sum_powerset_pow]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← forest_card_eq_sum_pred hF]

lemma aeval_u_to_tutte_injective :
    Function.Injective
      (MvPolynomial.aeval
        (fun o : Option ℕ =>
          match o with
          | none => 1 + MvPolynomial.X none
          | some s => MvPolynomial.X none ^ (s - 1) * MvPolynomial.X (some s)) :
        GraphPolynomial →ₐ[ℤ] GraphPolynomial) := by
  let φ : GraphPolynomial →ₐ[ℤ] GraphPolynomial :=
    MvPolynomial.aeval fun o : Option ℕ =>
      match o with
      | none => 1 + MvPolynomial.X none
      | some s => MvPolynomial.X none ^ (s - 1) * MvPolynomial.X (some s)
  let E := MvPolynomial.optionEquivRight ℤ ℕ
  let ψ : MvPolynomial ℕ (Polynomial ℤ) →+* MvPolynomial ℕ (Polynomial ℤ) :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (Polynomial.compRingHom (1 + Polynomial.X)))
      (fun s => MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.X s)
  have hcomm : ψ.comp (E : GraphPolynomial →+* MvPolynomial ℕ (Polynomial ℤ)) =
      (E : GraphPolynomial →+* MvPolynomial ℕ (Polynomial ℤ)).comp (φ : GraphPolynomial →+* GraphPolynomial) := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp [ψ, E, φ]
    · rintro (_ | s)
      · simp [ψ, E, φ]
      · simp [ψ, E, φ]
  have hψ_mon : ∀ (μ : ℕ →₀ ℕ) (p : Polynomial ℤ),
      ψ (MvPolynomial.monomial μ p) =
        MvPolynomial.monomial μ
          (p.comp (1 + Polynomial.X) * μ.prod (fun s k => Polynomial.X ^ ((s - 1) * k))) := by
    intro μ p
    simp only [ψ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.coe_comp,
      Function.comp_apply, Polynomial.coe_compRingHom]
    have hprod : (μ.prod fun s k =>
          (MvPolynomial.C (Polynomial.X ^ (s - 1)) * (MvPolynomial.X s : MvPolynomial ℕ (Polynomial ℤ))) ^ k) =
        MvPolynomial.C (μ.prod fun s k => Polynomial.X ^ ((s - 1) * k)) *
          (MvPolynomial.monomial μ 1 : MvPolynomial ℕ (Polynomial ℤ)) := by
      have h1 : (μ.prod fun s k =>
            (MvPolynomial.C (Polynomial.X ^ (s - 1)) * (MvPolynomial.X s : MvPolynomial ℕ (Polynomial ℤ))) ^ k) =
          (μ.prod fun s k => (MvPolynomial.C (Polynomial.X ^ ((s - 1) * k)) : MvPolynomial ℕ (Polynomial ℤ))) *
            (μ.prod fun s k => (MvPolynomial.X s : MvPolynomial ℕ (Polynomial ℤ)) ^ k) := by
        rw [← Finsupp.prod_mul]
        refine Finsupp.prod_congr fun s _ => ?_
        rw [mul_pow, ← MvPolynomial.C_pow, pow_mul]
      have hCprod : (μ.prod fun s k => (MvPolynomial.C (Polynomial.X ^ ((s - 1) * k)) : MvPolynomial ℕ (Polynomial ℤ))) =
          MvPolynomial.C (μ.prod fun s k => Polynomial.X ^ ((s - 1) * k)) := by
        rw [Finsupp.prod, Finsupp.prod, map_prod]
      have hXprod : (μ.prod fun s k => (MvPolynomial.X s : MvPolynomial ℕ (Polynomial ℤ)) ^ k) =
          MvPolynomial.monomial μ 1 := by
        rw [Finsupp.prod, MvPolynomial.prod_X_pow_eq_monomial]
      rw [h1, hCprod, hXprod]
    rw [hprod, ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    ext μ
    rw [MvPolynomial.coeff_zero]
    have hQ_sum : Q = ∑ m ∈ Q.support, MvPolynomial.monomial m (MvPolynomial.coeff m Q) :=
      (MvPolynomial.support_sum_monomial_coeff Q).symm
    have h0 : MvPolynomial.coeff μ (ψ Q) = 0 := by rw [hQ, MvPolynomial.coeff_zero]
    rw [hQ_sum, map_sum, MvPolynomial.coeff_sum] at h0
    have hterm : ∑ m ∈ Q.support, MvPolynomial.coeff μ (ψ (MvPolynomial.monomial m (MvPolynomial.coeff m Q))) =
        (MvPolynomial.coeff μ Q).comp (1 + Polynomial.X) *
          μ.prod (fun s k => Polynomial.X ^ ((s - 1) * k)) := by
      simp_rw [hψ_mon, MvPolynomial.coeff_monomial]
      by_cases hμ : μ ∈ Q.support
      · rw [Finset.sum_ite_eq' Q.support μ, if_pos hμ]
      · rw [Finset.sum_ite_eq' Q.support μ, if_neg hμ]
        have hc0 : MvPolynomial.coeff μ Q = 0 := MvPolynomial.notMem_support_iff.mp hμ
        simp [hc0]
    rw [hterm] at h0
    have hpow_ne : (μ.prod fun s k => (Polynomial.X : Polynomial ℤ) ^ ((s - 1) * k)) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ Polynomial.X_ne_zero
    have hcomp0 : (MvPolynomial.coeff μ Q).comp (1 + Polynomial.X) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hpow_ne
    have hinv : ((MvPolynomial.coeff μ Q).comp (1 + Polynomial.X)).comp (Polynomial.X - 1) =
        MvPolynomial.coeff μ Q := by
      rw [Polynomial.comp_assoc]
      have hx : (1 + Polynomial.X : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      rw [hx, Polynomial.comp_X]
    rw [← hinv, hcomp0, Polynomial.zero_comp]
  intro P₁ P₂ hP
  have hEP : ψ (E P₁) = ψ (E P₂) := by
    have h1 : ψ (E P₁) = E (φ P₁) := RingHom.congr_fun hcomm P₁
    have h2 : ψ (E P₂) = E (φ P₂) := RingHom.congr_fun hcomm P₂
    rw [h1, h2]
    exact congrArg E hP
  exact E.injective (hψ_inj hEP)

theorem uPolynomial_eq_iff_tutteSymmetric_eq {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    uPolynomial G = uPolynomial H ↔ tutteSymmetric G = tutteSymmetric H := by
  rw [tutteSymmetric_eq_aeval_uPolynomial G, tutteSymmetric_eq_aeval_uPolynomial H]
  exact ⟨fun h => congrArg _ h, fun h => aeval_u_to_tutte_injective h⟩

/-! ### Section 3: Coloring expansion and Sarmiento / Merino-Noble equivalence -/

lemma sum_single_apply {α : Type*} (S : Finset α) (u : α → ℕ) (s : ℕ) :
    (∑ x ∈ S, Finsupp.single (u x) (1 : ℕ)) s = (S.filter fun x => u x = s).card := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.card_filter]

lemma prod_X_pow_eq_monomial_sum_single {R : Type*} [CommSemiring R] {α : Type*}
    (S : Finset α) (u : α → ℕ) (e : α → ℕ) :
    ∏ x ∈ S, (MvPolynomial.X (u x) : MvPolynomial ℕ R) ^ (e x) =
      MvPolynomial.monomial (∑ x ∈ S, Finsupp.single (u x) (e x)) 1 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]

lemma prod_X_eq_monomial_sum_single {R : Type*} [CommSemiring R] {α : Type*}
    (S : Finset α) (u : α → ℕ) :
    ∏ x ∈ S, (MvPolynomial.X (u x) : MvPolynomial ℕ R) =
      MvPolynomial.monomial (∑ x ∈ S, Finsupp.single (u x) 1) 1 := by
  simpa using prod_X_pow_eq_monomial_sum_single (R := R) S u (fun _ => 1)

lemma exists_weight_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ (k : ℕ) (P : Finset α) (Q : Finset β) (u : α → ℕ) (v : β → ℕ),
      P.card = k →
      (∀ s : ℕ, (P.filter fun x => u x = s).card = (Q.filter fun y => v y = s).card) →
      ∃ e : P ≃ Q, ∀ x : P, v (e x).1 = u x.1 := by
  intro k
  induction k with
  | zero =>
    intro P Q u v hP hcard
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    have hQe : Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hyf : y ∈ Q.filter (fun z => v z = v y) := Finset.mem_filter.mpr ⟨hy, rfl⟩
      have hpos : 1 ≤ (Q.filter (fun z => v z = v y)).card := Finset.card_pos.mpr ⟨y, hyf⟩
      have h0 : (P.filter (fun x => u x = v y)).card = 0 := by simp [hPe]
      have := hcard (v y)
      omega
    subst hPe hQe
    exact ⟨Equiv.equivOfIsEmpty _ _, fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  | succ k ih =>
    intro P Q u v hP hcard
    obtain ⟨a, haP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have haf : a ∈ P.filter (fun x => u x = u a) := Finset.mem_filter.mpr ⟨haP, rfl⟩
    have hQpos : 0 < (Q.filter (fun y => v y = u a)).card := by
      rw [← hcard (u a)]
      exact Finset.card_pos.mpr ⟨a, haf⟩
    obtain ⟨b, hb_filt⟩ := Finset.card_pos.mp hQpos
    rcases Finset.mem_filter.mp hb_filt with ⟨hbQ, hvb⟩
    let P' := P.erase a
    let Q' := Q.erase b
    have hP'card : P'.card = k := by
      have hc : P'.card + 1 = P.card := Finset.card_erase_add_one haP
      omega
    have hcard' : ∀ s : ℕ, (P'.filter fun x => u x = s).card = (Q'.filter fun y => v y = s).card := by
      intro s
      have hp_eq : P'.filter (fun x => u x = s) = (P.filter fun x => u x = s).erase a := by
        ext x; simp only [P', Finset.mem_filter, Finset.mem_erase]; tauto
      have hq_eq : Q'.filter (fun y => v y = s) = (Q.filter fun y => v y = s).erase b := by
        ext y; simp only [Q', Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hp_eq, hq_eq]
      by_cases hs : u a = s
      · have ha_in : a ∈ P.filter (fun x => u x = s) := Finset.mem_filter.mpr ⟨haP, hs⟩
        have hb_in : b ∈ Q.filter (fun y => v y = s) := Finset.mem_filter.mpr ⟨hbQ, hvb.trans hs⟩
        have c1 := Finset.card_erase_add_one ha_in
        have c2 := Finset.card_erase_add_one hb_in
        have c3 := hcard s
        omega
      · have ha_not : a ∉ P.filter (fun x => u x = s) := fun h => hs (Finset.mem_filter.mp h).2
        have hb_not : b ∉ Q.filter (fun y => v y = s) := fun h => hs (hvb.symm.trans (Finset.mem_filter.mp h).2)
        rw [Finset.erase_eq_of_notMem ha_not, Finset.erase_eq_of_notMem hb_not, hcard s]
    obtain ⟨e', he'⟩ := ih P' Q' u v hP'card hcard'
    refine ⟨{
      toFun := fun x =>
        if hx : x.1 = a then ⟨b, hbQ⟩
        else ⟨(e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
          Finset.mem_of_mem_erase (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
      invFun := fun y =>
        if hy : y.1 = b then ⟨a, haP⟩
        else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
          Finset.mem_of_mem_erase (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      left_inv := fun x => by
        ext
        by_cases hx : x.1 = a
        · simp [hx]
        · have hne : (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 ≠ b :=
            Finset.ne_of_mem_erase (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2
          simp [hx, hne]
      right_inv := fun y => by
        ext
        by_cases hy : y.1 = b
        · simp [hy]
        · have hne : (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a :=
            Finset.ne_of_mem_erase (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2
          simp [hy, hne]
    }, ?_⟩
    intro x
    by_cases hx : x.1 = a
    · simp [hx, hvb]
    · simp [hx, he' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩]

lemma finsupp_exists_fin_sum_single :
    ∀ (k : ℕ) (μ : ℕ →₀ ℕ), μ 0 = 0 → (μ.sum fun _ r => r) = k →
      ∃ w : Fin k → ℕ, (∀ j : Fin k, 1 ≤ w j) ∧ μ = ∑ j : Fin k, Finsupp.single (w j) 1 := by
  intro k
  induction k with
  | zero =>
    intro μ _ hsum
    have hμ0 : μ = 0 := by
      ext s
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hmem : s ∈ μ.support := Finsupp.mem_support_iff.mpr hne
      have hle : μ s ≤ μ.sum (fun _ r => r) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    subst hμ0
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  | succ k ih =>
    intro μ h0 hsum
    have hne : μ.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      subst hempty
      simp at hsum
    obtain ⟨s₀, hs₀⟩ := hne
    have hs₀_pos : 1 ≤ μ s₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs₀)
    have hs₀_ne0 : 1 ≤ s₀ := by
      by_contra hle
      have : s₀ = 0 := by omega
      subst this
      omega
    let μ' : ℕ →₀ ℕ := μ - Finsupp.single s₀ 1
    have hμ_eq : μ = Finsupp.single s₀ 1 + μ' := by
      ext s
      simp only [μ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hs : s₀ = s
      · subst hs; simp; omega
      · simp [hs]
    have hμ'0 : μ' 0 = 0 := by
      have := congrArg (fun f : ℕ →₀ ℕ => f 0) hμ_eq
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at this
      have hne0 : s₀ ≠ 0 := by omega
      simp [hne0, h0] at this
      exact this.symm
    have hsum_add : (Finsupp.single s₀ 1 + μ').sum (fun _ r => r) =
        1 + μ'.sum (fun _ r => r) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    have hμ'sum : (μ'.sum fun _ r => r) = k := by
      rw [← hμ_eq] at hsum_add
      omega
    obtain ⟨w', hw'1, hw'eq⟩ := ih μ' hμ'0 hμ'sum
    refine ⟨Fin.cases s₀ w', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hs₀_ne0
      · intro i; exact hw'1 i
    · simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, ← hw'eq, ← hμ_eq]

lemma eval_tutteSymmetric_colorings {n N : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial.aeval
      (fun o : Option ℕ =>
        match o with
        | none => MvPolynomial.X none - 1
        | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
      (tutteSymmetric G) =
    ∑ κ : Fin n → Fin N,
      (MvPolynomial.X none : GraphPolynomial) ^ ((edges G).filter fun e => κ e.1 = κ e.2).card *
        ∏ v : Fin n, MvPolynomial.X (some (κ v).val) := by
  unfold tutteSymmetric
  rw [map_sum]
  have hinner : ∀ A ∈ (edges G).powerset,
      (∏ B ∈ components A,
        ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ B.card) =
      ∑ κ ∈ (Finset.univ : Finset (Fin n → Fin N)).filter (fun κ => ∀ e ∈ A, κ e.1 = κ e.2),
        ∏ v : Fin n, (MvPolynomial.X (some (κ v).val) : GraphPolynomial) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    let s : Setoid (Fin n) :=
      ⟨(spanningGraph A).Reachable,
        SimpleGraph.Reachable.refl,
        fun h => h.symm,
        fun h1 h2 => h1.trans h2⟩
    let P := Finpartition.ofSetoid s
    have hc : components A = P.parts := components_eq_ofSetoid_parts A
    rw [hc]
    have hrange : ∀ B : Finset (Fin n),
        (∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ B.card) =
        ∑ c : Fin N, (MvPolynomial.X (some c.val) : GraphPolynomial) ^ B.card := by
      intro B
      exact (Fin.sum_univ_eq_sum_range (fun i => (MvPolynomial.X (some i) : GraphPolynomial) ^ B.card) N).symm
    simp_rw [hrange]
    rw [← Finset.prod_coe_sort P.parts, Fintype.prod_sum]
    have hconst_iff : ∀ κ : Fin n → Fin N,
        (∀ e ∈ A, κ e.1 = κ e.2) ↔ (∀ u v : Fin n, (spanningGraph A).Reachable u v → κ u = κ v) := by
      intro κ
      constructor
      · intro hκ u v hr
        obtain ⟨w⟩ := hr
        induction w with
        | nil => rfl
        | @cons x y z hadj _ ih =>
          rw [spanningGraph_adj] at hadj
          rcases hadj with ⟨_, h1 | h2⟩
          · exact (hκ _ h1).trans ih
          · exact (hκ _ h2).symm.trans ih
      · intro hκ e he
        have hne : e.1 ≠ e.2 := edge_ne_of_mem_edges (hA he)
        exact hκ e.1 e.2 (spanningGraph_adj.mpr ⟨hne, Or.inl he⟩).reachable
    have hpart_rel : ∀ u v : Fin n, P.part u = P.part v ↔ (spanningGraph A).Reachable u v := by
      intro u v
      have hm : v ∈ P.part u ↔ (spanningGraph A).Reachable u v :=
        Finpartition.mem_part_ofSetoid_iff_rel (s := s)
      rw [← hm, eq_comm]
      exact (P.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).symm
    refine Finset.sum_bij
      (fun (f : P.parts → Fin N) _ (v : Fin n) => f ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩)
      ?_ ?_ ?_ ?_
    · intro f _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        (hconst_iff (fun v => f ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩)).mpr fun u v hr => ?_⟩
      have hp : P.part u = P.part v := (hpart_rel u v).mpr hr
      exact congrArg f (Subtype.ext hp)
    · intro f₁ _ f₂ _ heq
      funext B
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts B.2
      have hp : P.part v = B.1 := P.part_eq_of_mem B.2 hv
      have hv_eq := congrFun heq v
      have hsub : (⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩ : P.parts) = B := Subtype.ext hp
      rwa [hsub] at hv_eq
    · intro κ hκ
      rw [Finset.mem_filter] at hκ
      have hκ_rel := (hconst_iff κ).mp hκ.2
      refine ⟨fun B => κ (P.nonempty_of_mem_parts B.2).choose, Finset.mem_univ _, ?_⟩
      funext v
      have hmem : (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v))).choose ∈ P.part v :=
        (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v))).choose_spec
      have hr : (spanningGraph A).Reachable v
          (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v))).choose :=
        Finpartition.mem_part_ofSetoid_iff_rel (s := s) |>.mp hmem
      exact (hκ_rel _ _ hr).symm
    · intro f _
      have hbi : ∏ v ∈ P.parts.biUnion id,
            (MvPolynomial.X (some (f ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩).val) : GraphPolynomial) =
          ∏ v ∈ (Finset.univ : Finset (Fin n)),
            (MvPolynomial.X (some (f ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩).val) : GraphPolynomial) := by
        rw [P.biUnion_parts]
      have hcoe : (∏ i : P.parts, (MvPolynomial.X (some (f i).val) : GraphPolynomial) ^ i.1.card) =
          ∏ i ∈ P.parts.attach, (MvPolynomial.X (some (f i).val) : GraphPolynomial) ^ i.1.card := rfl
      rw [hcoe, ← hbi, Finset.prod_biUnion P.disjoint, ← P.parts.prod_attach]
      refine Finset.prod_congr rfl fun B _ => ?_
      have hB_prod : ∏ v ∈ B.1, (MvPolynomial.X (some (f ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩).val) : GraphPolynomial) =
          ∏ _v ∈ B.1, (MvPolynomial.X (some (f B).val) : GraphPolynomial) := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hp : P.part v = B.1 := P.part_eq_of_mem B.2 hv
        have hsub : (⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩ : P.parts) = B := Subtype.ext hp
        rw [hsub]
      rw [id, hB_prod, Finset.prod_const]
  have hstep1 : ∑ A ∈ (edges G).powerset,
      MvPolynomial.aeval
        (fun o : Option ℕ =>
          match o with
          | none => MvPolynomial.X none - 1
          | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
        (MvPolynomial.X none ^ A.card * ∏ B ∈ components A, MvPolynomial.X (some B.card) : GraphPolynomial) =
      ∑ A ∈ (edges G).powerset,
        ∑ κ ∈ (Finset.univ : Finset (Fin n → Fin N)).filter (fun κ => ∀ e ∈ A, κ e.1 = κ e.2),
          ((MvPolynomial.X none - 1 : GraphPolynomial) ^ A.card *
            ∏ v : Fin n, MvPolynomial.X (some (κ v).val)) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_X]
    rw [hinner A hA, Finset.mul_sum]
  rw [hstep1]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hpow_filt : ∑ A ∈ (edges G).powerset,
      (if ∀ e ∈ A, κ e.1 = κ e.2 then
        (MvPolynomial.X none - 1 : GraphPolynomial) ^ A.card *
          ∏ v : Fin n, MvPolynomial.X (some (κ v).val)
       else 0) =
      (∑ A ∈ ((edges G).filter fun e => κ e.1 = κ e.2).powerset,
        (MvPolynomial.X none - 1 : GraphPolynomial) ^ A.card) *
        ∏ v : Fin n, MvPolynomial.X (some (κ v).val) := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
    constructor
    · rintro ⟨hAG, hκA⟩ e he
      exact ⟨hAG he, hκA e he⟩
    · rintro h
      exact ⟨fun e he => (h he).1, fun e he => (h he).2⟩
  rw [hpow_filt, sum_powerset_pow]
  have hadd : (1 + (MvPolynomial.X none - 1) : GraphPolynomial) = MvPolynomial.X none := by ring
  rw [hadd]

lemma kerPart_colorings_card_eq {n N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (χ : ℕ →₀ ℕ) (hχN : ∀ i ∈ χ.support, i < N) :
    ((Finset.univ : Finset (Fin n → Fin N)).filter fun κ =>
      Finpartition.ofSetoid (Setoid.ker κ) = P ∧
        (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ).card =
    ((Finset.univ : Finset (P.parts → Fin N)).filter fun ι =>
      Function.Injective ι ∧
        (∀ B : P.parts, χ (ι B).val = B.1.card) ∧
        (∀ i : Fin N, χ i.val ≠ 0 → ∃ B : P.parts, ι B = i)).card := by
  refine Finset.card_bij
    (fun κ _ (B : P.parts) => κ (P.nonempty_of_mem_parts B.2).choose)
    ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    rcases hκ with ⟨_, hker, hprof⟩
    have hrel : ∀ u v : Fin n, κ u = κ v ↔ P.part u = P.part v := by
      intro u v
      rw [← hker]
      have hm : v ∈ (Finpartition.ofSetoid (Setoid.ker κ)).part u ↔ κ u = κ v :=
        Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker κ)
      rw [← hm, eq_comm]
      exact (Finpartition.ofSetoid (Setoid.ker κ)).mem_part_iff_part_eq_part
        (Finset.mem_univ v) (Finset.mem_univ u)
    have hval_on_B : ∀ (B : P.parts) (v : Fin n), v ∈ B.1 →
        κ v = κ (P.nonempty_of_mem_parts B.2).choose := by
      intro B v hv
      have hc_mem : (P.nonempty_of_mem_parts B.2).choose ∈ B.1 :=
        (P.nonempty_of_mem_parts B.2).choose_spec
      rw [hrel, P.part_eq_of_mem B.2 hv, P.part_eq_of_mem B.2 hc_mem]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro B₁ B₂ heq
      have h1 := (P.nonempty_of_mem_parts B₁.2).choose_spec
      have h2 := (P.nonempty_of_mem_parts B₂.2).choose_spec
      have hp := (hrel _ _).mp heq
      rw [P.part_eq_of_mem B₁.2 h1, P.part_eq_of_mem B₂.2 h2] at hp
      exact Subtype.ext hp
    · intro B
      rw [← hprof, sum_single_apply]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff.symm]
      constructor
      · intro hkv
        have hc_mem := (P.nonempty_of_mem_parts B.2).choose_spec
        have hp := (hrel _ _).mp hkv
        rw [P.part_eq_of_mem B.2 hc_mem] at hp
        exact (P.part_eq_iff_mem B.2).mp hp
      · intro hv
        exact hval_on_B B v hv
    · intro i hi
      rw [← hprof, sum_single_apply] at hi
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
      rw [Finset.mem_filter] at hv
      have hkv : κ v = i := Fin.ext hv.2
      let B : P.parts := ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
      refine ⟨B, ?_⟩
      have hvB : v ∈ B.1 := P.mem_part (Finset.mem_univ v)
      exact (hval_on_B B v hvB).symm.trans hkv
  · intro κ₁ hκ₁ κ₂ hκ₂ heq
    rw [Finset.mem_filter] at hκ₁ hκ₂
    have hrel₁ : ∀ u v : Fin n, κ₁ u = κ₁ v ↔ P.part u = P.part v := by
      intro u v; rw [← hκ₁.2.1]
      have hm : v ∈ (Finpartition.ofSetoid (Setoid.ker κ₁)).part u ↔ κ₁ u = κ₁ v :=
        Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker κ₁)
      rw [← hm, eq_comm]
      exact (Finpartition.ofSetoid (Setoid.ker κ₁)).mem_part_iff_part_eq_part
        (Finset.mem_univ v) (Finset.mem_univ u)
    have hrel₂ : ∀ u v : Fin n, κ₂ u = κ₂ v ↔ P.part u = P.part v := by
      intro u v; rw [← hκ₂.2.1]
      have hm : v ∈ (Finpartition.ofSetoid (Setoid.ker κ₂)).part u ↔ κ₂ u = κ₂ v :=
        Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker κ₂)
      rw [← hm, eq_comm]
      exact (Finpartition.ofSetoid (Setoid.ker κ₂)).mem_part_iff_part_eq_part
        (Finset.mem_univ v) (Finset.mem_univ u)
    funext v
    let B : P.parts := ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
    have hvB : v ∈ B.1 := P.mem_part (Finset.mem_univ v)
    have hcB : (P.nonempty_of_mem_parts B.2).choose ∈ B.1 := (P.nonempty_of_mem_parts B.2).choose_spec
    have hp : P.part v = P.part (P.nonempty_of_mem_parts B.2).choose := by
      rw [P.part_eq_of_mem B.2 hvB, P.part_eq_of_mem B.2 hcB]
    have h1 : κ₁ v = κ₁ (P.nonempty_of_mem_parts B.2).choose := (hrel₁ _ _).mpr hp
    have h2 : κ₂ v = κ₂ (P.nonempty_of_mem_parts B.2).choose := (hrel₂ _ _).mpr hp
    exact h1.trans ((congrFun heq B).trans h2.symm)
  · intro ι hι
    rw [Finset.mem_filter] at hι
    rcases hι with ⟨_, hinj, hcardB, hsurj⟩
    let κ (v : Fin n) : Fin N := ι ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
    refine ⟨κ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · ext B
        simp only [Finpartition.ofSetoid, Finpartition.ofSetSetoid, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨u, rfl⟩
          have heqB : (Finset.univ.filter fun v => (Setoid.ker κ).r u v) = P.part u := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Setoid.ker_def, κ]
            rw [hinj.eq_iff, Subtype.ext_iff]
            dsimp only
            rw [eq_comm]
            exact (P.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).symm
          rw [heqB]
          exact P.part_mem.mpr (Finset.mem_univ u)
        · intro hB
          obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hB
          refine ⟨u, ?_⟩
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Setoid.ker_def, κ]
          rw [hinj.eq_iff, Subtype.ext_iff]
          dsimp only
          rw [P.part_eq_of_mem hB hu, eq_comm]
          exact P.part_eq_iff_mem hB
      · ext m
        rw [sum_single_apply]
        by_cases hmN : m < N
        · let i : Fin N := ⟨m, hmN⟩
          by_cases hχm : χ m = 0
          · rw [hχm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _ hvm
            have hc := hcardB ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
            have hpos : 1 ≤ (P.part v).card :=
              Finset.Nonempty.card_pos (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v)))
            change χ (κ v).val = (P.part v).card at hc
            rw [hvm] at hc
            omega
          · obtain ⟨B, hBι⟩ := hsurj i hχm
            have hfilt_eq : (Finset.univ.filter fun v : Fin n => (κ v).val = m) = B.1 := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, κ]
              have hiff : (ι ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩).val = m ↔
                  ι ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩ = i :=
                ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
              rw [hiff, ← hBι, hinj.eq_iff, Subtype.ext_iff]
              dsimp only
              exact P.part_eq_iff_mem B.2
            rw [hfilt_eq, ← hcardB B, hBι]
        · have hχm : χ m = 0 := by
            by_contra hne
            exact hmN (hχN m (Finsupp.mem_support_iff.mpr hne))
          rw [hχm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hvm
          have := (κ v).isLt
          omega
    · funext B
      have hc := (P.nonempty_of_mem_parts B.2).choose_spec
      simp only [κ]
      congr 1
      exact Subtype.ext (P.part_eq_of_mem B.2 hc)

lemma inj_color_assign_card {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → ℕ) (hw : ∀ x ∈ S, 1 ≤ w x)
    (N : ℕ) (χ : ℕ →₀ ℕ) :
    let S₀ : Finset (Fin N) := Finset.univ.filter fun i => χ i.val ≠ 0
    let ν : ℕ →₀ ℕ := ∑ i ∈ S₀, Finsupp.single (χ i.val) 1
    ((Finset.univ : Finset (S → Fin N)).filter fun ι =>
      Function.Injective ι ∧
        (∀ x : S, χ (ι x).val = w x.1) ∧
        (∀ i : Fin N, χ i.val ≠ 0 → ∃ x : S, ι x = i)).card =
      if (∑ x ∈ S, Finsupp.single (w x) 1) = ν then
        ((Finset.univ : Finset (S₀ → Fin N)).filter fun ι =>
          Function.Injective ι ∧
            (∀ x : S₀, χ (ι x).val = χ x.1.val) ∧
            (∀ i : Fin N, χ i.val ≠ 0 → ∃ x : S₀, ι x = i)).card
      else 0 := by
  intro S₀ ν
  split_ifs with hprof
  · have hcard_fib : ∀ s : ℕ,
        (S.filter fun x => w x = s).card = (S₀.filter fun i => χ i.val = s).card := by
      intro s
      have h1 := sum_single_apply S w s
      have h2 := sum_single_apply S₀ (fun i : Fin N => χ i.val) s
      rw [← h1, hprof, ← h2]
    obtain ⟨e, he⟩ := exists_weight_equiv S.card S S₀ w (fun i => χ i.val) rfl hcard_fib
    refine Finset.card_bij (fun (ι : S → Fin N) _ => ι ∘ e.symm) ?_ ?_ ?_
    · intro ι hι
      rw [Finset.mem_filter] at hι ⊢
      rcases hι with ⟨_, hinj, hcw, hsurj⟩
      refine ⟨Finset.mem_univ _, hinj.comp e.symm.injective, ?_, ?_⟩
      · intro y
        dsimp only [Function.comp_apply]
        rw [hcw (e.symm y)]
        exact (he (e.symm y)).symm.trans (by simp)
      · intro i hi
        obtain ⟨x, hx⟩ := hsurj i hi
        exact ⟨e x, by simp [hx]⟩
    · intro ι₁ _ ι₂ _ heq
      funext x
      have h := congrFun heq (e x)
      simpa using h
    · intro ι₀ hι₀
      rw [Finset.mem_filter] at hι₀
      rcases hι₀ with ⟨_, hinj, hcw, hsurj⟩
      refine ⟨ι₀ ∘ e, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hinj.comp e.injective, ?_, ?_⟩
        · intro x
          dsimp only [Function.comp_apply]
          rw [hcw (e x), he x]
        · intro i hi
          obtain ⟨y, hy⟩ := hsurj i hi
          exact ⟨e.symm y, by simp [hy]⟩
      · funext y; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ι _ hcond
    rcases hcond with ⟨hinj, hcw, hsurj⟩
    apply hprof
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_bij (fun (x : S) _ => ι x) ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcw x]
      have := hw x.1 x.2
      omega
    · intro x₁ _ x₂ _ heq
      exact hinj heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨x, hx⟩ := hsurj i hi.2
      exact ⟨x, Finset.mem_univ _, hx⟩
    · intro x _
      rw [hcw x]

lemma coeff_E_tau_tutteSymmetric {n N : ℕ} (G : SimpleGraph (Fin n))
    (χ : ℕ →₀ ℕ) (hχN : ∀ i ∈ χ.support, i < N) :
    let E := MvPolynomial.optionEquivRight ℤ ℕ
    let τ := MvPolynomial.aeval fun o : Option ℕ =>
      match o with
      | none => MvPolynomial.X none - 1
      | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s
    let S₀ : Finset (Fin N) := Finset.univ.filter fun i => χ i.val ≠ 0
    let ν : ℕ →₀ ℕ := ∑ i ∈ S₀, Finsupp.single (χ i.val) 1
    let mult : ℕ := ((Finset.univ : Finset (S₀ → Fin N)).filter fun ι =>
      Function.Injective ι ∧
        (∀ x : S₀, χ (ι x).val = χ x.1.val) ∧
        (∀ i : Fin N, χ i.val ≠ 0 → ∃ x : S₀, ι x = i)).card
    MvPolynomial.coeff χ (E (τ (tutteSymmetric G))) =
      (mult : Polynomial ℤ) * MvPolynomial.coeff ν (E (polychromate G)) := by
  intro E τ S₀ ν mult
  rw [eval_tutteSymmetric_colorings G, map_sum, MvPolynomial.coeff_sum]
  have hterm_col : ∀ κ : Fin n → Fin N,
      E ((MvPolynomial.X none : GraphPolynomial) ^ ((edges G).filter fun e => κ e.1 = κ e.2).card *
          ∏ v : Fin n, MvPolynomial.X (some (κ v).val)) =
      MvPolynomial.monomial (∑ v : Fin n, Finsupp.single (κ v).val 1)
        (Polynomial.X ^ ((edges G).filter fun e => κ e.1 = κ e.2).card) := by
    intro κ
    rw [map_mul, map_pow, map_prod]
    have hxnone : E (MvPolynomial.X none : GraphPolynomial) = MvPolynomial.C Polynomial.X :=
      MvPolynomial.optionEquivRight_X_none ℤ ℕ
    have hxsome : ∀ v : Fin n,
        E (MvPolynomial.X (some (κ v).val) : GraphPolynomial) = MvPolynomial.X (κ v).val :=
      fun v => MvPolynomial.optionEquivRight_X_some ℤ ℕ (κ v).val
    rw [hxnone, ← MvPolynomial.C_pow]
    simp_rw [hxsome]
    rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm_col, MvPolynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin N)).filter
      (fun κ => (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ))
    (t := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))))
    (g := fun κ => Finpartition.ofSetoid (Setoid.ker κ))
    (fun _ _ => Finset.mem_univ _)
    (fun κ => (Polynomial.X : Polynomial ℤ) ^ ((edges G).filter fun e => κ e.1 = κ e.2).card)
  rw [← hfib]
  have hpoly_E : MvPolynomial.coeff ν (E (polychromate G)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        if (∑ B ∈ P.parts, Finsupp.single B.card 1) = ν then
          (Polynomial.X : Polynomial ℤ) ^
            ((edges G).filter fun e => ∃ B ∈ P.parts, e.1 ∈ B ∧ e.2 ∈ B).card
        else 0 := by
    unfold polychromate
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_mul, map_pow, map_prod]
    have hxnone : E (MvPolynomial.X none : GraphPolynomial) = MvPolynomial.C Polynomial.X :=
      MvPolynomial.optionEquivRight_X_none ℤ ℕ
    have hxsome : ∀ B : Finset (Fin n),
        E (MvPolynomial.X (some B.card) : GraphPolynomial) = MvPolynomial.X B.card :=
      fun B => MvPolynomial.optionEquivRight_X_some ℤ ℕ B.card
    rw [hxnone, ← MvPolynomial.C_pow]
    simp_rw [hxsome]
    rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
  rw [hpoly_E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hfilt_swap : ((Finset.univ.filter fun κ : Fin n → Fin N =>
        (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ).filter fun κ =>
          Finpartition.ofSetoid (Setoid.ker κ) = P) =
      (Finset.univ.filter fun κ : Fin n → Fin N =>
        Finpartition.ofSetoid (Setoid.ker κ) = P ∧
          (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ) := by
    ext κ; simp [and_comm]
  rw [hfilt_swap]
  have hedges_ker : ∀ κ ∈ (Finset.univ : Finset (Fin n → Fin N)).filter (fun κ =>
      Finpartition.ofSetoid (Setoid.ker κ) = P ∧
        (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ),
      ((edges G).filter fun e => κ e.1 = κ e.2) =
      ((edges G).filter fun e => ∃ B ∈ P.parts, e.1 ∈ B ∧ e.2 ∈ B) := by
    intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hker := hκ.2.1
    ext e
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [← hker]
    simp only [Finpartition.ofSetoid, Finpartition.ofSetSetoid, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro h12
      refine ⟨Finset.univ.filter fun v => (Setoid.ker κ).r e.1 v, ⟨e.1, rfl⟩, ?_, ?_⟩
      · simp [Setoid.ker_def]
      · simp [Setoid.ker_def, h12]
    · rintro ⟨B, ⟨u, rfl⟩, he1, he2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Setoid.ker_def] at he1 he2
      exact he1.symm.trans he2
  have hsum_const : ∑ κ ∈ (Finset.univ : Finset (Fin n → Fin N)).filter (fun κ =>
        Finpartition.ofSetoid (Setoid.ker κ) = P ∧
          (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ),
        (Polynomial.X : Polynomial ℤ) ^ ((edges G).filter fun e => κ e.1 = κ e.2).card =
      (((Finset.univ : Finset (Fin n → Fin N)).filter (fun κ =>
        Finpartition.ofSetoid (Setoid.ker κ) = P ∧
          (∑ v : Fin n, Finsupp.single (κ v).val 1) = χ)).card : Polynomial ℤ) *
        (Polynomial.X : Polynomial ℤ) ^
          ((edges G).filter fun e => ∃ B ∈ P.parts, e.1 ∈ B ∧ e.2 ∈ B).card := by
    rw [Finset.sum_congr rfl fun κ hκ => by rw [hedges_ker κ hκ], Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const, kerPart_colorings_card_eq P χ hχN]
  have hwP : ∀ B ∈ P.parts, 1 ≤ B.card := fun B hB =>
    Finset.Nonempty.card_pos (P.nonempty_of_mem_parts hB)
  have hinj := inj_color_assign_card P.parts Finset.card hwP N χ
  change _ = (if (∑ x ∈ P.parts, Finsupp.single x.card 1) = ν then mult else 0) at hinj
  rw [hinj]
  split_ifs <;> simp

lemma mult_pos_of_chi {N : ℕ} (χ : ℕ →₀ ℕ) :
    let S₀ : Finset (Fin N) := Finset.univ.filter fun i => χ i.val ≠ 0
    1 ≤ ((Finset.univ : Finset (S₀ → Fin N)).filter fun ι =>
      Function.Injective ι ∧
        (∀ x : S₀, χ (ι x).val = χ x.1.val) ∧
        (∀ i : Fin N, χ i.val ≠ 0 → ∃ x : S₀, ι x = i)).card := by
  intro S₀
  refine Finset.card_pos.mpr ⟨Subtype.val, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Subtype.val_injective, fun _ => rfl, ?_⟩
  intro i hi
  exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩

lemma nat_cast_mul_eq_zero_polynomial {m : ℕ} {p : Polynomial ℤ}
    (hm : 1 ≤ m) (h : (m : Polynomial ℤ) * p = 0) : p = 0 := by
  ext d
  have hd := congrArg (fun q : Polynomial ℤ => q.coeff d) h
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_zero, mul_eq_zero, Nat.cast_eq_zero] at hd
  exact hd.resolve_left (by omega)

lemma forall_omega_eq_zero_imp_zero {Q : MvPolynomial ℕ (Polynomial ℤ)}
    (hQ0 : ∀ μ ∈ Q.support, μ 0 = 0)
    (hall : ∀ N : ℕ,
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun s => ∑ i ∈ Finset.range N, (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ s) Q = 0) :
    Q = 0 := by
  by_contra hQne
  have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  let deg1 (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun _ r => r
  obtain ⟨μ₀, hμ₀_supp, hμ₀_max⟩ := Q.support.exists_max_image deg1 hsupp_ne
  let N := deg1 μ₀
  obtain ⟨w₀, hw₀_pos, hμ₀_eq⟩ := finsupp_exists_fin_sum_single N μ₀ (hQ0 μ₀ hμ₀_supp) rfl
  let χ₀ : ℕ →₀ ℕ := ∑ j : Fin N, Finsupp.single j.val (w₀ j)
  have hχ₀_val : ∀ j : Fin N, χ₀ j.val = w₀ j := by
    intro j
    simp only [χ₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : b.val ≠ j.val := fun h => hbj (Fin.ext h)
      simp [hne]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let ω := MvPolynomial.eval₂Hom (MvPolynomial.C : Polynomial ℤ →+* MvPolynomial ℕ (Polynomial ℤ))
    (fun s => ∑ i ∈ Finset.range N, (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ s)
  have hω_expand_of_w : ∀ {k : ℕ} {μ : ℕ →₀ ℕ} (w : Fin k → ℕ) (p : Polynomial ℤ),
      μ = ∑ r : Fin k, Finsupp.single (w r) 1 →
      ω (MvPolynomial.monomial μ p) =
        ∑ f : Fin k → Fin N,
          MvPolynomial.monomial (∑ r : Fin k, Finsupp.single (f r).val (w r)) p := by
    intro k μ w p hμw
    have hmon_prod : MvPolynomial.monomial μ p =
        MvPolynomial.C p * ∏ r : Fin k, (MvPolynomial.X (w r) : MvPolynomial ℕ (Polynomial ℤ)) := by
      rw [prod_X_eq_monomial_sum_single, ← hμw, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon_prod, map_mul, map_prod]
    simp only [ω, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have hrange : ∀ r : Fin k,
        (∑ i ∈ Finset.range N, (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ (w r)) =
        ∑ c : Fin N, (MvPolynomial.X c.val : MvPolynomial ℕ (Polynomial ℤ)) ^ (w r) := by
      intro r
      exact (Fin.sum_univ_eq_sum_range (fun i => (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ (w r)) N).symm
    simp_rw [hrange]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [prod_X_pow_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one]
  have hω_mon : ∀ μ ∈ Q.support, ∀ p : Polynomial ℤ,
      MvPolynomial.coeff χ₀ (ω (MvPolynomial.monomial μ p)) =
        if μ = μ₀ then
          (((Finset.univ : Finset (Fin N → Fin N)).filter fun f =>
              (∑ j : Fin N, Finsupp.single (f j).val (w₀ j)) = χ₀).card : Polynomial ℤ) * p
        else 0 := by
    intro μ hμ p
    by_cases hμμ₀ : μ = μ₀
    · subst hμμ₀
      rw [if_pos rfl, hω_expand_of_w w₀ p hμ₀_eq, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hμμ₀]
      let k := deg1 μ
      have hk_le : k ≤ N := hμ₀_max μ hμ
      obtain ⟨w, _, hμ_eq⟩ := finsupp_exists_fin_sum_single k μ (hQ0 μ hμ) rfl
      rw [hω_expand_of_w w p hμ_eq, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hfeq
      have hf_surj : Function.Surjective f := by
        intro j
        by_contra hnj
        push Not at hnj
        have hj0 : (∑ r : Fin k, Finsupp.single (f r).val (w r)) j.val = 0 := by
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : (f r).val ≠ j.val := fun h => hnj r (Fin.ext h)
          rw [Finsupp.single_apply, if_neg hne]
        rw [hfeq, hχ₀_val j] at hj0
        have := hw₀_pos j
        omega
      have hN_le_k : N ≤ k := by
        simpa using Fintype.card_le_of_surjective f hf_surj
      have hk_eq_N : k = N := le_antisymm hk_le hN_le_k
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by simp [hk_eq_N]⟩
      let e : Fin k ≃ Fin N := Equiv.ofBijective f hbij
      have hwe : ∀ r : Fin k, w r = w₀ (e r) := by
        intro r
        have hval := congrArg (fun g : ℕ →₀ ℕ => g (e r).val) hfeq
        rw [hχ₀_val (e r), Finsupp.finsetSum_apply] at hval
        rw [Finset.sum_eq_single r] at hval
        · simpa [e] using hval
        · intro b _ hbr
          have hne : (f b).val ≠ (e r).val := fun h => hbr (hbij.1 (Fin.ext h))
          rw [Finsupp.single_apply, if_neg hne]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      apply hμμ₀
      rw [hμ_eq, hμ₀_eq]
      simp_rw [hwe]
      exact Equiv.sum_comp e (fun j => Finsupp.single (w₀ j) 1)
  have hQ_sum : Q = ∑ μ ∈ Q.support, MvPolynomial.monomial μ (MvPolynomial.coeff μ Q) :=
    (MvPolynomial.support_sum_monomial_coeff Q).symm
  have h0 : MvPolynomial.coeff χ₀ (ω Q) = 0 := by
    change MvPolynomial.coeff χ₀ (MvPolynomial.eval₂Hom MvPolynomial.C _ Q) = 0
    rw [hall N, MvPolynomial.coeff_zero]
  rw [hQ_sum, map_sum, MvPolynomial.coeff_sum] at h0
  have hsum_eval : ∑ μ ∈ Q.support, MvPolynomial.coeff χ₀ (ω (MvPolynomial.monomial μ (MvPolynomial.coeff μ Q))) =
      (((Finset.univ : Finset (Fin N → Fin N)).filter fun f =>
          (∑ j : Fin N, Finsupp.single (f j).val (w₀ j)) = χ₀).card : Polynomial ℤ) *
        MvPolynomial.coeff μ₀ Q := by
    rw [Finset.sum_congr rfl fun μ hμ => hω_mon μ hμ (MvPolynomial.coeff μ Q)]
    rw [Finset.sum_ite_eq' Q.support μ₀, if_pos hμ₀_supp]
  rw [hsum_eval] at h0
  have hf_pos : 1 ≤ ((Finset.univ : Finset (Fin N → Fin N)).filter fun f =>
      (∑ j : Fin N, Finsupp.single (f j).val (w₀ j)) = χ₀).card := by
    refine Finset.card_pos.mpr ⟨id, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hc0 := nat_cast_mul_eq_zero_polynomial hf_pos h0
  exact (MvPolynomial.mem_support_iff.mp hμ₀_supp) hc0

lemma exists_pos_mult_coeff_E_tau {N : ℕ} (χ : ℕ →₀ ℕ) (hχN : ∀ i ∈ χ.support, i < N) :
    ∃ mult : ℕ, 1 ≤ mult ∧ ∀ {k : ℕ} (K : SimpleGraph (Fin k)),
      MvPolynomial.coeff χ
        (MvPolynomial.optionEquivRight ℤ ℕ
          (MvPolynomial.aeval
            (fun o : Option ℕ =>
              match o with
              | none => MvPolynomial.X none - 1
              | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
            (tutteSymmetric K))) =
      (mult : Polynomial ℤ) *
        MvPolynomial.coeff
          (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => χ i.val ≠ 0),
            Finsupp.single (χ i.val) 1)
          (MvPolynomial.optionEquivRight ℤ ℕ (polychromate K)) := by
  refine ⟨_, mult_pos_of_chi χ, fun K => coeff_E_tau_tutteSymmetric K χ hχN⟩

lemma support_E_polychromate_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ μ ∈ (MvPolynomial.optionEquivRight ℤ ℕ (polychromate G)).support, μ 0 = 0 := by
  let E := MvPolynomial.optionEquivRight ℤ ℕ
  intro μ hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  by_contra hμ0
  apply hμ
  unfold polychromate
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [map_mul, map_pow, map_prod]
  have hxnone : E (MvPolynomial.X none : GraphPolynomial) = MvPolynomial.C Polynomial.X :=
    MvPolynomial.optionEquivRight_X_none ℤ ℕ
  have hxsome : ∀ B : Finset (Fin n),
      E (MvPolynomial.X (some B.card) : GraphPolynomial) = MvPolynomial.X B.card :=
    fun B => MvPolynomial.optionEquivRight_X_some ℤ ℕ B.card
  change MvPolynomial.coeff μ (E (MvPolynomial.X none) ^ _ * ∏ B ∈ P.parts, E (MvPolynomial.X (some B.card))) = 0
  rw [hxnone, ← MvPolynomial.C_pow]
  simp_rw [hxsome]
  rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, if_neg]
  intro heq
  apply hμ0
  rw [← heq, sum_single_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B hB hb0
  have := Finset.Nonempty.card_pos (P.nonempty_of_mem_parts hB)
  omega

lemma support_E_tutteSymmetric_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ μ ∈ (MvPolynomial.optionEquivRight ℤ ℕ (tutteSymmetric G)).support, μ 0 = 0 := by
  let E := MvPolynomial.optionEquivRight ℤ ℕ
  intro μ hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  by_contra hμ0
  apply hμ
  unfold tutteSymmetric
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [map_mul, map_pow, map_prod]
  have hxnone : E (MvPolynomial.X none : GraphPolynomial) = MvPolynomial.C Polynomial.X :=
    MvPolynomial.optionEquivRight_X_none ℤ ℕ
  have hxsome : ∀ B : Finset (Fin n),
      E (MvPolynomial.X (some B.card) : GraphPolynomial) = MvPolynomial.X B.card :=
    fun B => MvPolynomial.optionEquivRight_X_some ℤ ℕ B.card
  change MvPolynomial.coeff μ (E (MvPolynomial.X none) ^ _ * ∏ B ∈ components A, E (MvPolynomial.X (some B.card))) = 0
  rw [hxnone, ← MvPolynomial.C_pow]
  simp_rw [hxsome]
  rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, if_neg]
  intro heq
  apply hμ0
  rw [← heq, sum_single_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B hB hb0
  have := card_pos_of_mem_components hB
  omega

theorem polychromate_eq_iff_tutteSymmetric_eq {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    polychromate G = polychromate H ↔ tutteSymmetric G = tutteSymmetric H := by
  let E := MvPolynomial.optionEquivRight ℤ ℕ
  constructor
  · intro hpoly
    have htau_eq : ∀ N : ℕ,
        MvPolynomial.aeval
          (fun o : Option ℕ =>
            match o with
            | none => MvPolynomial.X none - 1
            | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
          (tutteSymmetric G) =
        MvPolynomial.aeval
          (fun o : Option ℕ =>
            match o with
            | none => MvPolynomial.X none - 1
            | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
          (tutteSymmetric H) := by
      intro N
      apply E.injective
      apply MvPolynomial.ext
      intro χ
      by_cases hχN : ∀ i ∈ χ.support, i < N
      · obtain ⟨mult, _, hK⟩ := exists_pos_mult_coeff_E_tau χ hχN
        change MvPolynomial.coeff χ (MvPolynomial.optionEquivRight ℤ ℕ _) =
          MvPolynomial.coeff χ (MvPolynomial.optionEquivRight ℤ ℕ _)
        rw [hK G, hK H, hpoly]
      · push Not at hχN
        rcases hχN with ⟨i₀, hi₀_supp, hi₀_ge⟩
        have hi₀_ne : χ i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_supp
        have hzero : ∀ {V : ℕ} (K : SimpleGraph (Fin V)),
            MvPolynomial.coeff χ
              (E (MvPolynomial.aeval
                (fun o : Option ℕ =>
                  match o with
                  | none => MvPolynomial.X none - 1
                  | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s)
                (tutteSymmetric K))) = 0 := by
          intro V K
          rw [eval_tutteSymmetric_colorings K, map_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun κ _ => ?_
          rw [map_mul, map_pow, map_prod]
          have hxnone : E (MvPolynomial.X none : GraphPolynomial) = MvPolynomial.C Polynomial.X :=
            MvPolynomial.optionEquivRight_X_none ℤ ℕ
          have hxsome : ∀ v : Fin V,
              E (MvPolynomial.X (some (κ v).val) : GraphPolynomial) = MvPolynomial.X (κ v).val :=
            fun v => MvPolynomial.optionEquivRight_X_some ℤ ℕ (κ v).val
          rw [hxnone, ← MvPolynomial.C_pow]
          simp_rw [hxsome]
          rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hi₀_ne
          rw [← heq, sum_single_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hv
          have := (κ v).isLt
          omega
        rw [hzero G, hzero H]
    let Q : MvPolynomial ℕ (Polynomial ℤ) := E (tutteSymmetric G - tutteSymmetric H)
    have hQ0 : ∀ μ ∈ Q.support, μ 0 = 0 := by
      intro μ hμ
      rw [MvPolynomial.mem_support_iff] at hμ
      have hsub : MvPolynomial.coeff μ Q =
          MvPolynomial.coeff μ (E (tutteSymmetric G)) - MvPolynomial.coeff μ (E (tutteSymmetric H)) := by
        simp [Q, map_sub, MvPolynomial.coeff_sub]
      by_cases hGμ : MvPolynomial.coeff μ (E (tutteSymmetric G)) = 0
      · have hHμ : MvPolynomial.coeff μ (E (tutteSymmetric H)) ≠ 0 := by
          intro hH0
          apply hμ
          rw [hsub, hGμ, hH0, sub_self]
        exact support_E_tutteSymmetric_zero H μ (MvPolynomial.mem_support_iff.mpr hHμ)
      · exact support_E_tutteSymmetric_zero G μ (MvPolynomial.mem_support_iff.mpr hGμ)
    have hall : ∀ N : ℕ,
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun s => ∑ i ∈ Finset.range N, (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ s) Q = 0 := by
      intro N
      let τ : GraphPolynomial →ₐ[ℤ] GraphPolynomial :=
        MvPolynomial.aeval fun o : Option ℕ =>
          match o with
          | none => MvPolynomial.X none - 1
          | some s => ∑ i ∈ Finset.range N, (MvPolynomial.X (some i) : GraphPolynomial) ^ s
      let σ : GraphPolynomial →ₐ[ℤ] GraphPolynomial :=
        MvPolynomial.aeval fun o : Option ℕ =>
          match o with
          | none => MvPolynomial.X none + 1
          | some i => MvPolynomial.X (some i)
      let ω : MvPolynomial ℕ (Polynomial ℤ) →+* MvPolynomial ℕ (Polynomial ℤ) :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun s => ∑ i ∈ Finset.range N, (MvPolynomial.X i : MvPolynomial ℕ (Polynomial ℤ)) ^ s)
      have hcomm : ω.comp (E : GraphPolynomial →+* MvPolynomial ℕ (Polynomial ℤ)) =
          (E : GraphPolynomial →+* MvPolynomial ℕ (Polynomial ℤ)).comp
            ((σ.comp τ : GraphPolynomial →ₐ[ℤ] GraphPolynomial) : GraphPolynomial →+* GraphPolynomial) := by
        apply MvPolynomial.ringHom_ext'
        · ext r; simp [ω, E, σ, τ]
        · rintro (_ | s)
          · simp [ω, E, σ, τ]
          · simp [ω, E, σ, τ, map_sum, map_pow]
      have hval : ω Q = E (σ (τ (tutteSymmetric G - tutteSymmetric H))) :=
        RingHom.congr_fun hcomm (tutteSymmetric G - tutteSymmetric H)
      change ω Q = 0
      rw [hval, map_sub, htau_eq N, sub_self, map_zero, map_zero]
    have hQ_zero := forall_omega_eq_zero_imp_zero hQ0 hall
    have hdiff : tutteSymmetric G - tutteSymmetric H = 0 :=
      E.injective (by simpa [Q] using hQ_zero)
    exact sub_eq_zero.mp hdiff
  · intro htutte
    apply E.injective
    apply MvPolynomial.ext
    intro μ
    by_cases hμ0 : μ 0 = 0
    · let N := μ.sum fun _ r => r
      obtain ⟨w, hw_pos, hμ_eq⟩ := finsupp_exists_fin_sum_single N μ hμ0 rfl
      let χ : ℕ →₀ ℕ := ∑ j : Fin N, Finsupp.single j.val (w j)
      have hχ_val : ∀ j : Fin N, χ j.val = w j := by
        intro j
        simp only [χ, Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj
          have hne : b.val ≠ j.val := fun h => hbj (Fin.ext h)
          simp [hne]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hχN : ∀ i ∈ χ.support, i < N := by
        intro i hi
        by_contra hge
        have hi0 : χ i = 0 := by
          simp only [χ, Finsupp.finsetSum_apply, Finsupp.single_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.val ≠ i := by have := j.isLt; omega
          simp [hne]
        exact (Finsupp.mem_support_iff.mp hi) hi0
      have hν_eq : (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => χ i.val ≠ 0),
          Finsupp.single (χ i.val) 1) = μ := by
        have hS0 : ((Finset.univ : Finset (Fin N)).filter fun i => χ i.val ≠ 0) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [hχ_val j]
          have := hw_pos j
          omega
        rw [hS0]
        simp_rw [hχ_val]
        exact hμ_eq.symm
      obtain ⟨mult, hmult_pos, hK⟩ := exists_pos_mult_coeff_E_tau χ hχN
      have hG := hK G
      have hH := hK H
      rw [hν_eq] at hG hH
      rw [htutte] at hG
      have hmul_eq : (mult : Polynomial ℤ) *
          (MvPolynomial.coeff μ (E (polychromate G)) - MvPolynomial.coeff μ (E (polychromate H))) = 0 := by
        change (mult : Polynomial ℤ) *
          (MvPolynomial.coeff μ (MvPolynomial.optionEquivRight ℤ ℕ (polychromate G)) -
           MvPolynomial.coeff μ (MvPolynomial.optionEquivRight ℤ ℕ (polychromate H))) = 0
        rw [mul_sub, ← hG, ← hH, sub_self]
      exact sub_eq_zero.mp (nat_cast_mul_eq_zero_polynomial hmult_pos hmul_eq)
    · have hG0 : MvPolynomial.coeff μ (E (polychromate G)) = 0 := by
        by_contra hne
        exact hμ0 (support_E_polychromate_zero G μ (MvPolynomial.mem_support_iff.mpr hne))
      have hH0 : MvPolynomial.coeff μ (E (polychromate H)) = 0 := by
        by_contra hne
        exact hμ0 (support_E_polychromate_zero H μ (MvPolynomial.mem_support_iff.mpr hne))
      rw [hG0, hH0]

theorem uPolynomial_eq_iff_polychromate_eq {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    uPolynomial G = uPolynomial H ↔ polychromate G = polychromate H :=
  (uPolynomial_eq_iff_tutteSymmetric_eq G H).trans
    (polychromate_eq_iff_tutteSymmetric_eq G H).symm

/-! ### Section 4: Order and edge-count recovery and main reduction theorem -/

lemma empty_mem_forests {n : ℕ} (G : SimpleGraph (Fin n)) : ∅ ∈ forests G := by
  unfold forests
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.empty_subset _, spanningGraph_empty ▸ SimpleGraph.isAcyclic_bot⟩

lemma natDegree_finset_sum_le {α : Type*} (S : Finset α) (f : α → Polynomial ℤ) (d : ℕ)
    (hf : ∀ x ∈ S, (f x).natDegree ≤ d) :
    (∑ x ∈ S, f x).natDegree ≤ d := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma natDegree_sum_forests_components {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ F ∈ forests G, (Polynomial.X : Polynomial ℤ) ^ (components F).card).natDegree = n := by
  apply le_antisymm
  · refine natDegree_finset_sum_le (forests G) _ n fun F _ => ?_
    rw [Polynomial.natDegree_X_pow]
    exact components_card_le F
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    rw [← Finset.sum_filter, Finset.sum_const]
    have hpos : 1 ≤ ((forests G).filter fun F => n = (components F).card).card := by
      refine Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_forests G, ?_⟩⟩
      exact components_empty_card.symm
    simp only [nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma loopy_order_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (h : loopy G = loopy H) : n = m := by
  let ev : GraphPolynomial →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun o =>
      match o with
      | none => 1
      | some _ => Polynomial.X
  have hev : ∀ {k : ℕ} (K : SimpleGraph (Fin k)),
      ev (loopy K) = ∑ F ∈ forests K, (Polynomial.X : Polynomial ℤ) ^ (components F).card := by
    intro k K
    unfold loopy
    rw [map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [ev, map_mul, map_pow, map_prod]
  have h1 := congrArg (fun p => (ev p).natDegree) h
  rw [hev G, hev H, natDegree_sum_forests_components G, natDegree_sum_forests_components H] at h1
  exact h1

lemma uPolynomial_order_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (h : uPolynomial G = uPolynomial H) : n = m := by
  let ev : GraphPolynomial →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun o =>
      match o with
      | none => 1
      | some _ => Polynomial.X
  have hev : ∀ {k : ℕ} (K : SimpleGraph (Fin k)),
      ev (uPolynomial K) = ∑ F ∈ forests K, (Polynomial.X : Polynomial ℤ) ^ (components F).card := by
    intro k K
    unfold uPolynomial
    rw [map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [ev, map_mul, map_pow, map_prod]
  have h1 := congrArg (fun p => (ev p).natDegree) h
  rw [hev G, hev H, natDegree_sum_forests_components G, natDegree_sum_forests_components H] at h1
  exact h1

lemma loopy_size_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (h : loopy G = loopy H) : (edges G).card = (edges H).card := by
  let ev : GraphPolynomial →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun o =>
      match o with
      | none => Polynomial.X
      | some k => if k = 0 then 1 else 0
  have hev : ∀ {k : ℕ} (K : SimpleGraph (Fin k)),
      ev (loopy K) = (Polynomial.X : Polynomial ℤ) ^ (edges K).card := by
    intro k K
    unfold loopy
    rw [map_sum]
    rw [Finset.sum_eq_single (∅ : Finset (Edge k))]
    · have hact0 : activeEdges K ∅ = ∅ := by
        unfold activeEdges
        rw [Finset.filter_eq_empty_iff]
        intro e he hr
        rw [Finset.mem_sdiff] at he
        have hlt := edge_lt_of_mem_edges he.1
        have hf0 : ((∅ : Finset (Edge k)).filter fun f => edgeKey e < edgeKey f) = ∅ := by simp
        rw [hf0, spanningGraph_empty, SimpleGraph.reachable_bot] at hr
        exact ne_of_lt hlt hr
      have hint0 : ∀ B ∈ components (∅ : Finset (Edge k)),
          internalEdges ∅ B = ∅ := by
        intro B _; unfold internalEdges; simp
      simp only [ev, hact0, Finset.card_empty, Nat.sub_zero, map_mul, map_pow, map_prod,
        MvPolynomial.eval₂Hom_X']
      have hprod1 : (∏ x ∈ components (∅ : Finset (Edge k)),
          (if (internalEdges ∅ x).card + (internalEdges ∅ x).card = 0 then (1 : Polynomial ℤ) else 0)) = 1 := by
        refine Finset.prod_eq_one fun B hB => ?_
        rw [hint0 B hB]
        simp
      rw [hprod1, mul_one]
    · intro F hF hFne
      obtain ⟨e, heF⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
      have hFK : F ⊆ edges K := by
        unfold forests at hF
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
      have heK : e ∈ edges K := hFK heF
      have hne : e.1 ≠ e.2 := edge_ne_of_mem_edges heK
      let B₀ : Finset (Fin k) := Finset.univ.filter fun v => (spanningGraph F).Reachable e.1 v
      have hB₀ : B₀ ∈ components F := Finset.mem_image_of_mem _ (Finset.mem_univ e.1)
      have heB₀ : e ∈ internalEdges F B₀ := by
        unfold internalEdges
        rw [Finset.mem_filter]
        refine ⟨heF, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (spanningGraph_adj.mpr ⟨hne, Or.inl heF⟩).reachable⟩
      have hpos : 1 ≤ (internalEdges F B₀).card := Finset.card_pos.mpr ⟨e, heB₀⟩
      simp only [ev, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_X']
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hB₀ ?_)
      rw [if_neg (by omega)]
    · intro hnot
      exact False.elim (hnot (empty_mem_forests K))
  have h1 := congrArg (fun p => (ev p).natDegree) h
  rw [hev G, hev H, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at h1
  exact h1

lemma tutteSymmetric_size_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (h : tutteSymmetric G = tutteSymmetric H) : (edges G).card = (edges H).card := by
  let ev : GraphPolynomial →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun o =>
      match o with
      | none => Polynomial.X
      | some _ => 1
  have hev_deg : ∀ {k : ℕ} (K : SimpleGraph (Fin k)),
      (ev (tutteSymmetric K)).natDegree = (edges K).card := by
    intro k K
    have hev : ev (tutteSymmetric K) =
        ∑ A ∈ (edges K).powerset, (Polynomial.X : Polynomial ℤ) ^ A.card := by
      unfold tutteSymmetric
      rw [map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [ev, map_mul, map_pow, map_prod]
    rw [hev]
    apply le_antisymm
    · refine natDegree_finset_sum_le _ _ _ fun A hA => ?_
      rw [Polynomial.natDegree_X_pow]
      exact Finset.card_le_card (Finset.mem_powerset.mp hA)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_X_pow]
      rw [← Finset.sum_filter, Finset.sum_const]
      have hpos : 1 ≤ ((edges K).powerset.filter fun A => (edges K).card = A.card).card := by
        refine Finset.card_pos.mpr ⟨edges K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩⟩
      simp only [nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.mpr (by omega)
  have h1 := congrArg (fun p => (ev p).natDegree) h
  rw [hev_deg G, hev_deg H] at h1
  exact h1

lemma eq_of_le_two_of_edges_card_eq {n : ℕ} (hn : n ≤ 2) {G H : SimpleGraph (Fin n)}
    (hcard : (edges G).card = (edges H).card) : G = H := by
  let U : Finset (Edge n) := Finset.univ.filter fun e => e.1 < e.2
  have hUG : edges G ⊆ U := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge_lt_of_mem_edges he⟩
  have hUH : edges H ⊆ U := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge_lt_of_mem_edges he⟩
  have hU_le : U.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro e₁ e₂ he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    have h1 : e₁.1.val < e₁.2.val := he₁.2
    have h2 : e₂.1.val < e₂.2.val := he₂.2
    have h1b : e₁.2.val < n := e₁.2.isLt
    have h2b : e₂.2.val < n := e₂.2.isLt
    ext <;> omega
  have hed : edges G = edges H := by
    have hG_le : (edges G).card ≤ U.card := Finset.card_le_card hUG
    by_cases hc0 : (edges G).card = 0
    · have hG0 : edges G = ∅ := Finset.card_eq_zero.mp hc0
      have hH0 : edges H = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans hc0)
      rw [hG0, hH0]
    · have hGU : edges G = U := Finset.eq_of_subset_of_card_le hUG (by omega)
      have hHU : edges H = U := Finset.eq_of_subset_of_card_le hUH (by omega)
      rw [hGU, hHU]
  ext u v
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hm : (u, v) ∈ edges G ↔ (u, v) ∈ edges H := by rw [hed]
    simpa [mem_edges_iff, hlt] using hm
  · simp
  · rw [G.adj_comm, H.adj_comm]
    have hm : (v, u) ∈ edges G ↔ (v, u) ∈ edges H := by rw [hed]
    simpa [mem_edges_iff, hgt] using hm

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_07728.main := by
  intro hH1 hH2 n m G H
  refine ⟨?_, uPolynomial_eq_iff_polychromate_eq G H, polychromate_eq_iff_tutteSymmetric_eq G H⟩
  constructor
  · intro hL
    have hnm : n = m := loopy_order_eq hL
    subst hnm
    have hsize : (edges G).card = (edges H).card := loopy_size_eq hL
    by_cases hn : 3 ≤ n
    · exact hH1 n G H hn hsize hL
    · rw [eq_of_le_two_of_edges_card_eq (by omega) hsize]
  · intro hU
    have hnm : n = m := uPolynomial_order_eq hU
    subst hnm
    have hsize : (edges G).card = (edges H).card :=
      tutteSymmetric_size_eq ((uPolynomial_eq_iff_tutteSymmetric_eq G H).mp hU)
    by_cases hn : 3 ≤ n
    · exact hH2 n G H hn hsize hU
    · rw [eq_of_le_two_of_edges_card_eq (by omega) hsize]

end OMA.R_arxiv_2609_07728_R1
