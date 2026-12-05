import FormalConjectures.ErdosProblems.«1033»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Genghua Fan, Degree sum for a triangle in a graph (1988).
https://doi.org/10.1002/jgt.3190120216

A packing of cliques and bowties leaves a triangle-free remainder. Peeling
edges from the remainder bounds its internal edges and its links to cliques
in terms of the size of the same independent set. -/

open Finset SimpleGraph
open scoped Classical

noncomputable section
namespace FanTriangle

variable {V : Type*} {G : SimpleGraph V} {A B T R : Finset V}

private lemma triangle {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) : G.IsNClique 3 {x, y, z} :=
  is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩

private inductive Block (G : SimpleGraph V) : Finset V → Prop
  | clique {B : Finset V} : 3 ≤ B.card → G.IsClique (B : Set V) → Block G B
  | bow {T R : Finset V} {z : V} :
      G.IsNClique 3 T → G.IsNClique 3 R → T ∩ R = {z} → Block G (T ∪ R)

private lemma Block.card_ge (h : Block G B) : 3 ≤ B.card := by
  cases h with
  | clique h _ => exact h
  | bow h _ _ => exact h.card_eq.ge.trans (card_le_card subset_union_left)

private lemma bow_size {z : V} (hT : G.IsNClique 3 T) (hR : G.IsNClique 3 R)
    (hi : T ∩ R = {z}) : (T ∪ R).card = 5 := by
  have h := card_union_add_card_inter T R
  rw [hi, card_singleton, hT.card_eq, hR.card_eq] at h
  omega

private lemma triBlock (h : G.IsNClique 3 B) : Block G B := .clique h.card_eq.ge h.isClique

private abbrev cover (P : Finset (Finset V)) : Finset V := P.biUnion id
private abbrev rest [Fintype V] (P : Finset (Finset V)) := univ \ cover P

variable {P Q : Finset (Finset V)}

private lemma inCover (h : B ∈ P) : B ⊆ cover P := subset_biUnion_of_mem id h

private def Pack (G : SimpleGraph V) (P : Finset (Finset V)) :=
  (P : Set (Finset V)).PairwiseDisjoint id ∧ ∀ B ∈ P, Block G B

private lemma Pack.subset (h : Pack G P) (hs : Q ⊆ P) : Pack G Q :=
  ⟨h.1.subset hs, fun B hB => h.2 B (hs hB)⟩

private lemma Pack.union (hP : Pack G P) (hQ : Pack G Q)
    (hd : Disjoint (cover P) (cover Q)) : Pack G (P ∪ Q) := by
  refine ⟨?_, fun B hB => (mem_union.mp hB).elim (hP.2 B) (hQ.2 B)⟩
  rw [coe_union, Set.pairwiseDisjoint_union]
  exact ⟨hP.1, hQ.1, fun _ hA _ hB _ => hd.mono (inCover hA) (inCover hB)⟩

private lemma singlePack (hB : Block G B) : Pack G {B} := by simp [Pack, hB]

private structure Optimal (G : SimpleGraph V) (P : Finset (Finset V)) : Prop where
  pack : Pack G P
  max : ∀ Q, Pack G Q → (cover Q).card ≤ (cover P).card

private lemma optimal_exists [Fintype V] (G : SimpleGraph V) : ∃ P, Optimal G P := by
  obtain ⟨P, hP, hm⟩ := exists_max_image (univ.filter (Pack G))
    (fun Q => (cover Q).card) ⟨∅, by simp [Pack]⟩
  simp only [mem_filter, mem_univ, true_and] at hP hm
  exact ⟨P, hP, hm⟩

section Exchanges
variable [Fintype V]

private lemma outside (hB : B ∈ P) {x : V} (hx : x ∈ rest P) : x ∉ B :=
  fun h => (mem_sdiff.mp hx).2 (inCover hB h)

variable (p : Optimal G P)
include p

-- Repack discarded blocks and any uncovered vertices.
private lemma Optimal.swap {S : Finset (Finset V)} (hs : S ⊆ P) (hQ : Pack G Q)
    (hq : cover Q ⊆ cover S ∪ rest P) : (cover Q).card ≤ (cover S).card := by
  have hd : Disjoint (cover (P \ S)) (cover S) := by
    rw [disjoint_biUnion_left]
    intro A hA
    rw [disjoint_biUnion_right]
    exact fun B hB => p.pack.1 (sdiff_subset hA) (hs hB)
      (fun e => (mem_sdiff.mp hA).2 (e ▸ hB))
  have hu : Disjoint (cover (P \ S)) (rest P) :=
    sdiff_disjoint.symm.mono_left (biUnion_subset_biUnion_of_subset_left id sdiff_subset)
  have hqdis := (disjoint_union_right.mpr ⟨hd, hu⟩).mono_right hq
  have hc : cover (P \ S) ∪ cover S = cover P := by
    rw [← union_biUnion, sdiff_union_of_subset hs]
  have h := p.max _ ((p.pack.subset sdiff_subset).union hQ hqdis)
  have he : cover (P \ S ∪ Q) = cover (P \ S) ∪ cover Q := union_biUnion
  rw [he, card_union_of_disjoint hqdis, ← hc, card_union_of_disjoint hd] at h
  omega

private lemma Optimal.one (hB : B ∈ P) (hT : Block G T)
    (hs : T ⊆ B ∪ rest P) : T.card ≤ B.card := by
  simpa using p.swap (singleton_subset_iff.mpr hB) (singlePack hT) (by simpa using hs)

private lemma Optimal.two (hB : B ∈ P) (hT : Block G T) (hR : Block G R)
    (hd : Disjoint T R) (hs : T ∪ R ⊆ B ∪ rest P) : T.card + R.card ≤ B.card := by
  have hp : Pack G ({T} ∪ {R}) := (singlePack hT).union (singlePack hR) (by simpa using hd)
  simpa [union_biUnion, card_union_of_disjoint hd] using
    p.swap (singleton_subset_iff.mpr hB) hp (by simpa [union_biUnion] using hs)

private lemma Optimal.triangle_free {x y z : V} (hx : x ∈ rest P) (hy : y ∈ rest P)
    (hz : z ∈ rest P) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have ht := triangle hxy hxz hyz
  have h : ({x, y, z} : Finset V).card ≤ 0 := by
    simpa using p.swap (empty_subset P) (singlePack (triBlock ht))
      (by simp [insert_subset_iff, hx, hy, hz])
  have := ht.card_eq
  omega

private lemma Optimal.triangle_swap (hB : B ∈ P) (hc : G.IsClique (B : Set V))
    (hT : G.IsNClique 3 T) (hs : T ⊆ B ∪ rest P) (hn : ¬ T ⊆ B) :
    (B \ T).card < 3 := by
  by_contra! hr
  have hd : Disjoint T (B \ T) := sdiff_disjoint.symm
  have h := p.two hB (triBlock hT) (.clique hr (hc.subset sdiff_subset)) hd
    (union_subset hs (sdiff_subset.trans subset_union_left))
  have hlt : B.card < (B ∪ T).card := card_lt_card (ssubset_of_subset_of_ne
    subset_union_left (fun e => hn (by rw [e]; exact subset_union_right)))
  have := card_sdiff_add_card B T
  omega

-- An edge outside the packing has no common neighbor in a clique block.
private lemma Optimal.no_common (hB : B ∈ P) (hc : G.IsClique (B : Set V))
    {x y z : V} (hx : x ∈ rest P) (hy : y ∈ rest P) (hz : z ∈ B)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have hxb := outside hB hx
  have hyb := outside hB hy
  let T : Finset V := {x, y, z}
  have hT : G.IsNClique 3 T := triangle hxy hxz hyz
  have hsub : T ⊆ B ∪ rest P := by simp [T, insert_subset_iff, mem_union, hx, hy, hz]
  have hi : B ∩ T = {z} := by
    ext w
    simp [T]
    grind
  have hs := p.triangle_swap hB hc hT hsub (fun h => hxb (h (by simp [T])))
  have hcard := card_sdiff_add_card_inter B T
  rw [hi, card_singleton] at hcard
  have hb := (p.pack.2 B hB).card_ge
  have hb3 : B.card = 3 := by omega
  have hl := p.one hB (.bow ⟨hc, hb3⟩ hT hi) (union_subset subset_union_left hsub)
  have := bow_size ⟨hc, hb3⟩ hT hi
  omega

private lemma Optimal.point_bound (hB : B ∈ P) (hc : G.IsClique (B : Set V))
    {x : V} (hx : x ∈ rest P) : 4 * (B.filter (G.Adj x)).card ≤ 3 * B.card := by
  let N := B.filter (G.Adj x)
  have hn : N ⊆ B := filter_subset _ _
  have hxb := outside hB hx
  have hcard := card_insert_of_notMem hxb
  have hb := (p.pack.2 B hB).card_ge
  have hlt : N.card < B.card := by
    apply card_lt_card (ssubset_of_subset_of_ne hn ?_)
    intro h
    have hcl : G.IsClique ((insert x B : Finset V) : Set V) := by
      rw [coe_insert, isClique_insert_of_notMem hxb]
      exact ⟨hc, fun z hz => (mem_filter.mp (show z ∈ N by rwa [h])).2⟩
    have hh := p.one hB (.clique (by omega) hcl)
      (by simp [insert_subset_iff, mem_union, hx])
    omega
  change 4 * N.card ≤ _
  by_cases hsmall : B.card ≤ 4
  · omega
  suffices N.card ≤ 1 by omega
  apply card_le_one_iff.mpr
  intro y z hy hz
  by_contra! hne
  obtain ⟨hyB, hxy⟩ := mem_filter.mp hy
  obtain ⟨hzB, hxz⟩ := mem_filter.mp hz
  have hT := triangle hxy hxz (hc hyB hzB hne)
  have h := p.triangle_swap hB hc hT
    (by simp [insert_subset_iff, mem_union, hx, hyB, hzB]) (fun h => hxb (h (by simp)))
  have hi : B ∩ ({x, y, z} : Finset V) = {y, z} := by
    ext w
    simp
    grind
  have hcard := card_sdiff_add_card_inter B {x, y, z}
  rw [hi, card_pair hne] at hcard
  omega

end Exchanges

private def weight (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

-- Count ordered adjacent pairs, including both orientations of internal edges.
private def edgesBetween (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, weight G x y

private lemma edges_comm (G : SimpleGraph V) (A B : Finset V) :
    edgesBetween G A B = edgesBetween G B A := by
  unfold edgesBetween
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [weight, weight, G.adj_comm]

private lemma edges_union (G : SimpleGraph V) {A B : Finset V} (C : Finset V)
    (h : Disjoint A B) : edgesBetween G (A ∪ B) C = edgesBetween G A C + edgesBetween G B C :=
  sum_union h

private lemma edges_single (G : SimpleGraph V) (x : V) (B : Finset V) :
    edgesBetween G {x} B = ((B.filter (G.Adj x)).card : ℝ) := by
  simp [edgesBetween, weight]

private lemma edges_bound {k : ℝ} (h : ∀ x ∈ A, edgesBetween G {x} B ≤ k) :
    edgesBetween G A B ≤ A.card * k := by
  simpa [edgesBetween] using sum_le_sum h

private lemma edges_pair {x y : V} (hne : x ≠ y) (B : Finset V)
    (h : ∀ z ∈ B, G.Adj x z → ¬ G.Adj y z) :
    edgesBetween G {x, y} B ≤ B.card := by
  unfold edgesBetween
  rw [sum_pair hne, ← sum_add_distrib]
  calc
    _ ≤ ∑ z ∈ B, (1 : ℝ) := by
      apply sum_le_sum
      intro z hz
      by_cases hx : G.Adj x z
      · simp [weight, hx, h z hz hx]
      · by_cases hy : G.Adj y z <;> simp [weight, hx, hy]
    _ = _ := by simp

private lemma bow_center {z : V} (hi : T ∩ R = {z}) : z ∈ T ∧ z ∈ R :=
  mem_inter.mp (by simp [hi])

private lemma triple_average {f : V → ℝ} {τ : ℝ} (B : Finset V) (hb : 3 ≤ B.card)
    (h : ∀ T ⊆ B, T.card = 3 → ∑ x ∈ T, f x ≤ τ) :
    ∑ x ∈ B, f x ≤ B.card * (τ / 3) := by
  induction B using Finset.eraseInduction with
  | _ B ih =>
    by_cases he : B.card = 3
    · rw [he, Nat.cast_ofNat]
      linarith only [h B Subset.rfl he]
    obtain ⟨x, hx, hm⟩ := exists_min_image B f (card_pos.mp (by omega))
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hb
    have hm' := sum_le_sum (s := T) fun y hy => hm y (ht hy)
    have hxτ : f x ≤ τ / 3 := by
      simp [hc, nsmul_eq_mul] at hm'
      linarith only [hm', h T ht hc]
    have hcard := card_erase_add_one hx
    have hh := ih x hx (by omega) fun S hs he =>
      h S (hs.trans (erase_subset _ _)) he
    have hc' : ((B.erase x).card : ℝ) + 1 = B.card := by exact_mod_cast hcard
    rw [← sum_erase_add _ f hx, ← hc', add_mul, one_mul]
    linarith only [hh, hxτ]

variable [Fintype V] (p : Optimal G P)

private abbrev degSum (G : SimpleGraph V) (A : Finset V) :=
  edgesBetween G A univ

private lemma degree_sum [DecidableRel G.Adj] (A : Finset V) :
    degSum G A = ∑ x ∈ A, (G.degree x : ℝ) := by
  unfold degSum edgesBetween
  apply sum_congr rfl
  intro x _
  have h := edges_single G x (univ : Finset V)
  simp only [edgesBetween, sum_singleton] at h
  rw [h, ← G.card_neighborFinset_eq_degree]
  congr 1
  congr 1
  ext y
  simp

include p in
-- Peel an edge of the remainder until the remaining vertices are independent.
private lemma remainder (W : Finset V) (hw : W ⊆ rest P) :
    ∃ s : ℝ, edgesBetween G W W ≤ (W.card : ℝ) ^ 2 / 2 - s ^ 2 / 2 ∧
      ∀ B ∈ P, G.IsClique (B : Set V) →
        edgesBetween G W B ≤ B.card * ((W.card : ℝ) / 2 + s / 4) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases ha : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := ha
      let E : Finset V := {x, y}
      let U := W \ E
      have hE : E ⊆ W := by simp [E, insert_subset_iff, hx, hy]
      have hUc : U.card + 2 = W.card := by
        simpa [U, E, card_pair hxy.ne] using card_sdiff_add_card_eq_card hE
      have hs : U ⊂ W := by
        refine ssubset_of_subset_of_ne sdiff_subset fun e => ?_
        have hx' : x ∈ U := by rwa [e]
        exact (mem_sdiff.mp hx').2 (by simp [E])
      obtain ⟨s, hr, hb⟩ := ih U hs (sdiff_subset.trans hw)
      have he : E ∪ U = W := union_sdiff_of_subset hE
      have hd : Disjoint E U := sdiff_disjoint.symm
      have hc : (U.card : ℝ) + 2 = W.card := by exact_mod_cast hUc
      have hpair (D : Finset V) (hD : D ⊆ W) : edgesBetween G E D ≤ D.card :=
        edges_pair hxy.ne D fun z hz hxz hyz =>
          p.triangle_free (hw hx) (hw hy) (hw (hD hz)) hxy hxz hyz
      refine ⟨s, ?_, fun B hB hcl => ?_⟩
      · have hEW := hpair W Subset.rfl
        have hEU := hpair U sdiff_subset
        have h₁ := edges_union G W hd
        have h₂ := edges_union G U hd
        rw [he] at h₁ h₂
        rw [edges_comm G W U] at h₂
        nlinarith only [h₁, h₂, hEW, hEU, hr, hc, congrArg (fun t : ℝ => t ^ 2) hc]
      · have hp := edges_pair hxy.ne B fun z hz hxz hyz =>
          p.no_common hB hcl (hw hx) (hw hy) hz hxy hxz hyz
        have hs := edges_union G B hd
        rw [he] at hs
        nlinarith only [hs, hp, hb B hB hcl, congrArg ((B.card : ℝ) * ·) hc]
    · push Not at ha
      refine ⟨W.card, ?_, fun B hB hcl => ?_⟩
      · rw [sub_self]
        exact le_of_eq (sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [weight, ha x hx y hy])
      · have h := edges_bound (G := G) (A := W) (B := B) (k := 3 * (B.card : ℝ) / 4) fun x hx => by
          rw [edges_single, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
          exact_mod_cast p.point_bound hB hcl (hw hx)
        convert h using 1; ring

include p in
private lemma Optimal.bow_outer {z x : V} (hB : T ∪ R ∈ P)
    (hT : G.IsNClique 3 T) (hR : G.IsNClique 3 R) (hi : T ∩ R = {z})
    (hx : x ∈ rest P) : edgesBetween G (T.erase z) {x} ≤ 1 := by
  have hz := (bow_center hi).1
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (by rw [card_erase_of_mem hz, hT.card_eq] :
    (T.erase z).card = 2)
  have hxb := outside hB hx
  rw [he]
  suffices h : ∀ y ∈ ({x} : Finset V), G.Adj a y → ¬ G.Adj b y by
    simpa using (edges_pair hab {x} h)
  intro y hy ha hb
  simp only [mem_singleton] at hy
  subst y
  have haT : a ∈ T := mem_of_mem_erase (show _ ∈ T.erase z by rw [he]; simp)
  have hbT : b ∈ T := mem_of_mem_erase (show _ ∈ T.erase z by rw [he]; simp)
  have ht : G.IsNClique 3 (insert x (T.erase z)) := by
    rw [he]
    exact triangle ha.symm hb.symm (hT.isClique haT hbT hab)
  have hi' : ∀ v ∈ T, v ∈ R → v = z := fun v hv hw =>
    mem_singleton.mp (hi ▸ mem_inter.mpr ⟨hv, hw⟩)
  have hd : Disjoint (insert x (T.erase z)) R := by
    rw [Finset.disjoint_left]
    intro v hv hr
    rcases mem_insert.mp hv with rfl | hv
    · exact hxb (mem_union_right _ hr)
    · exact (mem_erase.mp hv).1 (hi' v (mem_of_mem_erase hv) hr)
  have h := p.two hB (triBlock ht) (triBlock hR) hd
    (union_subset (insert_subset (mem_union_right _ hx)
      ((erase_subset _ _).trans (subset_union_left.trans subset_union_left)))
      (subset_union_right.trans subset_union_left))
  have := ht.card_eq
  have := hR.card_eq
  have := bow_size hT hR hi
  omega

-- The two triangles share a center, whose degree is counted in both.
include p in
private lemma bow_contribution {z : V} {δ τ : ℝ} (hB : T ∪ R ∈ P)
    (hT : G.IsNClique 3 T) (hR : G.IsNClique 3 R) (hi : T ∩ R = {z})
    (hδ : δ ≤ degSum G {z}) (hτ : ∀ B, G.IsNClique 3 B → degSum G B ≤ τ) :
    edgesBetween G (T ∪ R) (rest P) + degSum G (T ∪ R) ≤
      ((T ∪ R).card : ℝ) * ((rest P).card / 2 + (4 * τ - δ) / 10) := by
  let U := rest P
  have hz := bow_center hi
  have hr {A : Finset V} (h : ∀ x ∈ U, edgesBetween G A {x} ≤ 1) :
      edgesBetween G A U ≤ U.card := by
    rw [edges_comm G A U]
    simpa using edges_bound (G := G) (A := U) (B := A) (k := 1)
      (fun x hx => by rw [edges_comm G {x} A]; exact h x hx)
  have h₁ := hr (A := T.erase z) fun x hx => p.bow_outer hB hT hR hi hx
  have h₂ := hr (A := R.erase z) fun x hx =>
    p.bow_outer (by rwa [union_comm]) hR hT (by rwa [inter_comm]) hx
  have split (A : Finset V) (hz : z ∈ A) :
      edgesBetween G A U = edgesBetween G {z} U + edgesBetween G (A.erase z) U := by
    have h := edges_union G U (disjoint_singleton_left.mpr (notMem_erase z A))
    rwa [singleton_union, insert_erase hz] at h
  have unionCount (W : Finset V) : edgesBetween G (T ∪ R) W + edgesBetween G {z} W =
      edgesBetween G T W + edgesBetween G R W := by
    rw [← hi]
    exact sum_union_inter
  have hcenter : edgesBetween G {z} U ≤ U.card := by
    rw [edges_single, Nat.cast_le]
    exact card_le_card (filter_subset _ _)
  have hcenter' : edgesBetween G {z} U ≤ degSum G {z} := by
    change edgesBetween G {z} U ≤ edgesBetween G {z} univ
    rw [edges_single, edges_single, Nat.cast_le]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  rw [bow_size hT hR hi, Nat.cast_ofNat]
  change edgesBetween G (T ∪ R) U + degSum G (T ∪ R) ≤ _
  linarith only [h₁, h₂, split T hz.1, split R hz.2, unionCount U, unionCount univ,
    hcenter, hcenter', hδ, hτ T hT, hτ R hR]

private lemma clique_average {τ : ℝ} (hb : 3 ≤ B.card) (hc : G.IsClique (B : Set V))
    (hτ : ∀ T, G.IsNClique 3 T → degSum G T ≤ τ) :
    degSum G B ≤ B.card * (τ / 3) :=
  triple_average B hb fun T hs hc' => hτ T ⟨hc.subset hs, hc'⟩

-- Bound the three coefficients of the vertex counts by their maximum.
private lemma arithmetic {n e u s τ δ : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) (hpu : 0 ≤ n - u)
    (he : n ^ 2 < 4 * e) (hδ : e < n * δ) (hτ : 4 * n * τ ≤ 21 * e)
    (h : 2 * e ≤ u ^ 2 / 2 - s ^ 2 / 2 + (n - u) * (u / 2 + max (τ / 3 + s / 4) ((4 * τ - δ) / 10))) :
    False := by
  let k := max (n / 2) (max (τ / 3 + s / 4) ((4 * τ - δ) / 10))
  have hk : n * k < 2 * e + s ^ 2 / 2 := by
    simp only [k, mul_max_of_nonneg _ _ hn, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [he, sq_nonneg s]
    · nlinarith only [he, hτ, sq_nonneg n, sq_nonneg (s - n / 4)]
    · nlinarith only [hτ, hδ, sq_nonneg s]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (n / 2) (max (τ / 3 + s / 4) ((4 * τ - δ) / 10))) hu
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (n / 2) (max (τ / 3 + s / 4) ((4 * τ - δ) / 10))) hpu
  change u * (n / 2) ≤ u * k at h₁
  change (n - u) * _ ≤ (n - u) * k at h₂
  nlinarith only [hk, h₁, h₂, h, show u ^ 2 / 2 + (n - u) * (u / 2) = u * (n / 2) by ring]

private lemma packing_bound (G : SimpleGraph V) [DecidableRel G.Adj] {δ τ : ℝ}
    (he : (Fintype.card V : ℝ) ^ 2 < 4 * G.edgeFinset.card)
    (hδ : (G.edgeFinset.card : ℝ) < Fintype.card V * δ)
    (hmin : ∀ x, δ ≤ (G.degree x : ℝ))
    (hτ : 4 * (Fintype.card V : ℝ) * τ ≤ 21 * G.edgeFinset.card)
    (hb : ∀ B, G.IsNClique 3 B → degSum G B ≤ τ) : False := by
  obtain ⟨P, p⟩ := optimal_exists G
  let U := rest P
  obtain ⟨s, hU, hC⟩ := remainder p U Subset.rfl
  let k := (U.card : ℝ) / 2 + max (τ / 3 + s / 4) ((4 * τ - δ) / 10)
  have hk (B : Finset V) {r : ℝ} (h : r ≤ max (τ / 3 + s / 4) ((4 * τ - δ) / 10)) :
      (B.card : ℝ) * (U.card / 2 + r) ≤ B.card * k :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (Nat.cast_nonneg _)
  have hB : ∀ B ∈ P, edgesBetween G B U + degSum G B ≤ B.card * k := by
    intro B hBP
    cases p.pack.2 B hBP with
    | clique h3 hc =>
      rw [edges_comm G B U]
      nlinarith only [hC B hBP hc, clique_average h3 hc hb, hk B (le_max_left _ _)]
    | @bow T R z hT hR hi =>
      refine (bow_contribution p hBP hT hR hi ?_ hb).trans (hk _ (le_max_right _ _))
      simpa [degree_sum] using hmin z
  have hdis : Disjoint (cover P) U := sdiff_disjoint.symm
  have hsplit : cover P ∪ U = univ := union_sdiff_of_subset (subset_univ _)
  have hcard : ((cover P).card : ℝ) + U.card = Fintype.card V := by
    exact_mod_cast (show (cover P).card + U.card = Fintype.card V by
      rw [← card_union_of_disjoint hdis, hsplit, card_univ])
  have hsum := sum_le_sum hB
  have hcards : ∑ B ∈ P, B.card = (cover P).card := (card_biUnion p.pack.1).symm
  rw [← sum_mul, ← Nat.cast_sum, hcards, sum_add_distrib] at hsum
  change (∑ B ∈ P, edgesBetween G B U) + (∑ B ∈ P, edgesBetween G B univ) ≤
    (cover P).card * k at hsum
  have hcover (W : Finset V) : edgesBetween G (cover P) W = ∑ B ∈ P, edgesBetween G B W :=
    sum_biUnion p.pack.1
  rw [← hcover, ← hcover] at hsum
  have htotal : edgesBetween G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
    change degSum G univ = _
    rw [degree_sum]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h₁ := edges_union G univ hdis
  have h₂ := edges_union G U hdis
  rw [hsplit, htotal] at h₁
  rw [hsplit, edges_comm G univ U] at h₂
  have hp : (0 : ℝ) ≤ (Fintype.card V : ℝ) - U.card := by
    rw [← hcard, add_sub_cancel_right]
    positivity
  refine arithmetic (s := s) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp he hδ hτ ?_
  rw [← hcard, add_sub_cancel_right]
  change 2 * (G.edgeFinset.card : ℝ) ≤ (U.card : ℝ) ^ 2 / 2 - s ^ 2 / 2 + (cover P).card * k
  linarith only [h₁, h₂, hsum, hU]

universe u

private lemma two_vertices {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ^ 2 < 4 * G.edgeFinset.card) : 2 ≤ Fintype.card V := by
  have hcard := G.card_edgeFinset_le_card_choose_two
  by_contra! ht
  rw [Nat.choose_eq_zero_of_lt ht] at hcard
  omega

private lemma dense_core [DecidableRel G.Adj] (he : Fintype.card V ^ 2 < 4 * G.edgeFinset.card)
    (hmin : ∀ x, G.edgeFinset.card < Fintype.card V * G.degree x) :
    ∃ T, G.IsNClique 3 T ∧ 21 * G.edgeFinset.card ≤ 4 * Fintype.card V * ∑ x ∈ T, G.degree x := by
  have hn : 0 < Fintype.card V := by have := two_vertices G he; omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  let τ : ℝ := 21 * (G.edgeFinset.card : ℝ) / (4 * Fintype.card V)
  have hpos : 0 < 4 * (Fintype.card V : ℝ) := by positivity
  have ht : 4 * (Fintype.card V : ℝ) * τ = 21 * (G.edgeFinset.card : ℝ) := by
    dsimp [τ]
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  by_contra! h
  refine packing_bound G (δ := G.minDegree) (τ := τ) (by exact_mod_cast he)
    (by rw [hv]; exact_mod_cast hmin v)
    (fun w => by exact_mod_cast G.minDegree_le_degree w) ht.le fun T hT => ?_
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm, degree_sum]
  exact_mod_cast (h T hT).le

-- Deleting a vertex of degree at most e / n raises e / n and preserves density.
private lemma dense_triangle (n : ℕ) : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], Fintype.card V = n → n ^ 2 < 4 * G.edgeFinset.card →
    ∃ T, G.IsNClique 3 T ∧ 21 * G.edgeFinset.card ≤ 4 * n * ∑ x ∈ T, G.degree x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hn he
    have he' : Fintype.card V ^ 2 < 4 * G.edgeFinset.card := by rwa [hn]
    by_cases h : ∀ x, G.edgeFinset.card < Fintype.card V * G.degree x
    · simpa only [hn] using dense_core he' h
    push Not at h
    obtain ⟨x, hx⟩ := h
    let S : Set V := {x}ᶜ
    let H := G.induce S
    let k := Fintype.card S
    have hn₂ : 2 ≤ n := hn ▸ two_vertices G he'
    have hk : k + 1 = n := by
      have h1 : Fintype.card ({x} : Set V) = 1 := Fintype.card_unique
      dsimp [k, S]
      rw [Fintype.card_compl_set, h1, hn]
      omega
    have hk₁ : 0 < k := by omega
    have hd : H.edgeFinset.card + G.degree x = G.edgeFinset.card := by
      have hl := card_le_card (G.incidenceFinset_subset x)
      rw [G.card_incidenceFinset_eq_degree] at hl
      dsimp [H, S]
      rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
      omega
    rw [hn] at hx
    have hratio : k * G.edgeFinset.card ≤ n * H.edgeFinset.card := by
      nlinarith only [hx, congrArg (n * ·) hd, congrArg (· * G.edgeFinset.card) hk]
    have hH : k ^ 2 < 4 * H.edgeFinset.card := by
      by_contra! hbad
      nlinarith only [Nat.mul_le_mul_left n hbad, Nat.mul_le_mul_left 4 hratio,
        Nat.mul_lt_mul_of_pos_left he hk₁, Nat.mul_le_mul_left (k * n) (by omega : k ≤ n)]
    obtain ⟨T, hT, ht⟩ := ih k (by omega) H rfl hH
    let i : S ↪ V := Function.Embedding.subtype _
    refine ⟨T.map i, (isNClique_induce_iff (G := G) S T 3).mp hT, ?_⟩
    have hm : (∑ v ∈ T, H.degree v) ≤ ∑ v ∈ T.map i, G.degree v := by
      rw [sum_map]
      apply sum_le_sum
      intro v _
      have h := congrArg Finset.card (G.map_neighborFinset_induce (s := S) v)
      rw [card_map, card_neighborFinset_eq_degree] at h
      rw [h, ← card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    apply Nat.le_of_mul_le_mul_left _ hk₁
    nlinarith only [Nat.mul_le_mul_left 21 hratio, Nat.mul_le_mul_left n ht,
      Nat.mul_le_mul_left (4 * k * n) hm]

end FanTriangle
end

theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.fan := by
  intro n G _ hG
  obtain ⟨T, hT, h⟩ := FanTriangle.dense_triangle n G (Fintype.card_fin n) hG
  refine ⟨T, hT, ?_⟩
  by_contra! hh
  nlinarith only [h, Nat.mul_lt_mul_of_pos_left hG (by decide : 0 < 21), Nat.mul_le_mul_left n hh.le]
