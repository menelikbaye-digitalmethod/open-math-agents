import OMAReductions.R_erdos_585_R2
import Mathlib

/-!
The exact bucket certificate from the merged R2. For any left set A and any
right set B whose elements have at least four neighbors in A, the bucket
bounds imply 8 |B| ≤ 7 |A|. An equal-support edge-disjoint pair of cycles
would supply a nonempty balanced A,B.

The R2 construction and its counting outline are by @dogaozden. The
layered bipartite approach is from Pyber, Rödl and Szemerédi,
"Dense graphs without 3-regular subgraphs", JCTB 63 (1995), 41–54.
-/


open Finset SimpleGraph
open scoped Sym2

namespace BucketCertificate

private def bucketGraph {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) : SimpleGraph (Fin n) where
  Adj x y := ∃ a i, (x = u a ∧ y = v (f a i)) ∨ (y = u a ∧ x = v (f a i))
  symm := ⟨by
    intro x y h
    obtain ⟨a,i,h⟩ := h
    exact ⟨a,i,h.symm⟩⟩
  loopless := ⟨fun x ⟨a,i,h⟩ => hu a (f a i) (h.elim (fun h => h.1.symm.trans h.2)
    (fun h => h.1.symm.trans h.2))⟩

private theorem bucket_adj {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i) {a b} :
    (bucketGraph u v hu f).Adj (u a) (v b) ↔ f a (l b) = b := by
  constructor
  · rintro ⟨a', i, h | h⟩
    · obtain rfl := u.injective h.1
      have hb := v.injective h.2
      rw [hb, hl]
    · exact False.elim (hu _ _ h.1.symm)
  · intro h
    exact ⟨a, l b, Or.inl ⟨rfl, congrArg v h.symm⟩⟩

private theorem edge_count {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i) :
    (bucketGraph u v hu f).edgeSet.ncard = N*t := by
  classical
  let G := bucketGraph u v hu f
  have h (a : Fin N) (i : Fin t) : s(u a,v (f a i)) ∈ G.edgeSet :=
    (SimpleGraph.mem_edgeSet (G := G)).mpr ⟨a,i,Or.inl ⟨rfl,rfl⟩⟩
  let e : Fin N × Fin t → G.edgeSet := fun (a,i) => ⟨_, h a i⟩
  have hin : Function.Injective e := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h'
    have h'' := congrArg Subtype.val h'
    change s(u a,v (f a i)) = s(u b,v (f b j)) at h''
    rw [Sym2.eq_iff] at h''
    rcases h'' with ⟨ha,hij⟩ | ⟨hbad,_⟩
    · obtain rfl := u.injective ha
      have hf := congrArg l (v.injective hij)
      simp only [hl] at hf
      rw [hf]
    · exact False.elim (hu _ _ hbad)
  have hsur : Function.Surjective e := by
    rintro ⟨e',he'⟩
    induction e' using Sym2.ind with
    | _ x y =>
      obtain ⟨a,i,ha | ha⟩ := (SimpleGraph.mem_edgeSet (G := G)).mp he'
      · exact ⟨(a,i), Subtype.ext (by simp [e,ha.1,ha.2])⟩
      · exact ⟨(a,i), Subtype.ext (by simp [e,ha.1,ha.2,Sym2.eq_swap])⟩
  change Nat.card G.edgeSet = _
  rw [← Nat.card_congr (Equiv.ofBijective e ⟨hin,hsur⟩)]
  simp

/-- Right vertices with at least four neighbors use at most seven eighths of the left count. -/
theorem layered_capacity {N M t : ℕ} (f : Fin N → Fin t → Fin M)
    (l : Fin M → Fin t) {A : Finset (Fin N)} {B : Finset (Fin M)}
    (hdegree : ∀ b ∈ B, 4 ≤ (A.filter fun a => f a (l b) = b).card)
    (hbound : ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (l b).val < j ∧
        4 ≤ (A.filter fun a => f a (l b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (l b).val)).card ≤ A.card) :
    8 * B.card ≤ 7 * A.card := by
  classical
  obtain ⟨j,hlo,hhi⟩ := hbound
  let L := B.filter (fun b => (l b).val < j)
  let C := B.filter (fun b => (l b).val = j)
  let H := B.filter (fun b => j < (l b).val)
  have hL : 2*L.card ≤ A.card := (Nat.mul_le_mul_left 2 (card_le_card (by
    intro b hb
    obtain ⟨hb,hj⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_univ _,hj,hdegree b hb⟩))).trans hlo
  have hH : 8*H.card ≤ A.card := (Nat.mul_le_mul_left 8 (card_le_card (by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩))).trans hhi
  let I := C.biUnion (fun b => A.filter fun a => f a (l b) = b)
  have hI : I ⊆ A := by
    intro a ha
    obtain ⟨b,hb,ha⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp ha).1
  have hdisj : (C : Set (Fin M)).PairwiseDisjoint (fun b => A.filter fun a => f a (l b) = b) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have hl : l b = l c := Fin.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp ha').2
    rw [hl] at h1
    exact hbc (h1.symm.trans h2)
  have hC : 4*C.card ≤ A.card := by
    calc
      4*C.card = ∑ b ∈ C, 4 := by simp [mul_comm]
      _ ≤ ∑ b ∈ C, (A.filter fun a => f a (l b) = b).card :=
        sum_le_sum (fun b hb => hdegree b (mem_filter.mp hb).1)
      _ = I.card := (card_biUnion hdisj).symm
      _ ≤ A.card := card_le_card hI
  have hsplit : L.card + C.card + H.card = B.card := by
    have h : Disjoint L C := Finset.disjoint_left.mpr (fun b hb hc => by
      have h1 := (mem_filter.mp hb).2
      have h2 := (mem_filter.mp hc).2
      omega)
    have hh : Disjoint (L ∪ C) H := Finset.disjoint_left.mpr (fun b hb hh => by
      have h2 := (mem_filter.mp hh).2
      rcases mem_union.mp hb with h3 | h3
      · have := (mem_filter.mp h3).2
        omega
      · have := (mem_filter.mp h3).2
        omega)
    have hcover : (L ∪ C) ∪ H = B := by
      ext b
      simp only [L,C,H,mem_union,mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hb
        rcases lt_trichotomy (l b).val j with h | h | h
        · exact Or.inl (Or.inl ⟨hb,h⟩)
        · exact Or.inl (Or.inr ⟨hb,h⟩)
        · exact Or.inr ⟨hb,h⟩
    rw [←hcover, card_union_of_disjoint hh,card_union_of_disjoint h]
  omega

private theorem no_twins {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i)
    (hbound : ∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (l b).val < j ∧
        4 ≤ (A.filter fun a => f a (l b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (l b).val)).card ≤ A.card)
    {x y : Fin n} (p : (bucketGraph u v hu f).Walk x x) (q : (bucketGraph u v hu f).Walk y y)
    (hp : p.IsCycle) (hq : q.IsCycle)
    (heq : p.support.toFinset = q.support.toFinset) (hd : p.edges.Disjoint q.edges) : False := by
  classical
  let G := bucketGraph u v hu f
  let A : Finset (Fin N) := univ.filter fun a => u a ∈ p.support
  let B : Finset (Fin M) := univ.filter fun b => v b ∈ p.support
  have hA (a : Fin N) : a ∈ A ↔ u a ∈ p.support := by simp [A]
  have hB (b : Fin M) : b ∈ B ↔ v b ∈ p.support := by simp [B]
  have same (z : Fin n) : z ∈ p.support ↔ z ∈ q.support := by
    simpa using Finset.ext_iff.mp heq z
  have hn : A.Nonempty := by
    obtain ⟨a, i, h | h⟩ := p.toSubgraph.adj_sub (p.toSubgraph_adj_snd hp.not_nil)
    · exact ⟨a, (hA a).2 (h.1 ▸ (by simp : x ∈ p.support))⟩
    · exact ⟨a, (hA a).2 (h.1 ▸ p.getVert_mem_support 1)⟩
  let K := p.toSubgraph.spanningCoe
  let L := A.map u
  let R := B.map v
  have bi : K.IsBipartiteWith (L : Set (Fin n)) (R : Set (Fin n)) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hqz
      obtain ⟨a,ha,hza⟩ := mem_map.mp hz
      obtain ⟨b,hb,hzb⟩ := mem_map.mp hqz
      exact hu a b (hza.trans hzb.symm)
    · intro z w h
      change p.toSubgraph.Adj z w at h
      have hz := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h)
      have hw := p.mem_verts_toSubgraph.mp
        (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm h))
      obtain ⟨a,i,hx | hx⟩ := p.toSubgraph.adj_sub h
      · exact Or.inl ⟨mem_map.mpr ⟨a,(hA a).2 (hx.1 ▸ hz),hx.1.symm⟩,
          mem_map.mpr ⟨f a i, (hB _).2 (hx.2 ▸ hw),hx.2.symm⟩⟩
      · exact Or.inr ⟨mem_map.mpr ⟨f a i, (hB _).2 (hx.2 ▸ hz),hx.2.symm⟩,
          mem_map.mpr ⟨a,(hA a).2 (hx.1 ▸ hw),hx.1.symm⟩⟩
  have hdeg (z : Fin n) (hz : z ∈ p.support) : K.degree z = 2 := by
    rw [SimpleGraph.degree, neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    exact hp.ncard_neighborSet_toSubgraph_eq_two hz
  have hL : ∑ z ∈ L, K.degree z = 2*L.card := by
    rw [show (∑ z ∈ L, K.degree z) = ∑ _z ∈ L, 2 from sum_congr rfl (fun z hz => by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact hdeg _ ((hA a).mp ha))]
    simp [mul_comm]
  have hR : ∑ z ∈ R, K.degree z = 2*R.card := by
    rw [show (∑ z ∈ R, K.degree z) = ∑ _z ∈ R, 2 from sum_congr rfl (fun z hz => by
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
      exact hdeg _ ((hB b).mp hb))]
    simp [mul_comm]
  have bal : B.card = A.card := by
    have hb := isBipartiteWith_sum_degrees_eq bi
    rw [hL, hR, show L.card = A.card from card_map _, show R.card = B.card from card_map _] at hb
    omega
  have four (b : Fin M) (hb : b ∈ B) : 4 ≤ (A.filter fun a => f a (l b) = b).card := by
    let X := p.toSubgraph.neighborSet (v b)
    let Y := q.toSubgraph.neighborSet (v b)
    have hx : X.ncard = 2 := hp.ncard_neighborSet_toSubgraph_eq_two ((hB b).1 hb)
    have hy : Y.ncard = 2 := hq.ncard_neighborSet_toSubgraph_eq_two ((same _).1 ((hB b).1 hb))
    have hxy : Disjoint X Y := by
      apply Set.disjoint_left.mpr
      intro z hx hy
      exact hd (p.adj_toSubgraph_iff_mem_edges.mp hx) (q.adj_toSubgraph_iff_mem_edges.mp hy)
    let Z := A.filter fun a => f a (l b) = b
    have hleft (z : Fin n) (hz : z ∈ p.support) (hadj : G.Adj (v b) z) :
        z ∈ (u : Fin N → Fin n) '' (Z : Set (Fin N)) := by
      obtain ⟨a,i,h | h⟩ := hadj
      · exact False.elim (hu _ b h.1.symm)
      · refine ⟨a, mem_filter.mpr ⟨(hA _).2 (h.1 ▸ hz), ?_⟩, h.1.symm⟩
        apply (bucket_adj u v hu f l hl).mp
        exact ⟨a,i,Or.inl ⟨rfl,h.2⟩⟩
    have hsub : X ∪ Y ⊆ (u : Fin N → Fin n) '' (Z : Set (Fin N)) := by
      intro z hz
      rcases hz with hz | hz
      · exact hleft z (p.mem_verts_toSubgraph.mp
          (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm hz))) (p.toSubgraph.adj_sub hz)
      · exact hleft z ((same _).2 (q.mem_verts_toSubgraph.mp
          (q.toSubgraph.edge_vert (q.toSubgraph.adj_symm hz)))) (q.toSubgraph.adj_sub hz)
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hxy, hx, hy, Set.ncard_image_of_injective _ u.injective] at hh
    rw [Set.ncard_coe_finset] at hh
    exact hh
  have hc := layered_capacity f l four (hbound A hn)
  have hpos := card_pos.mpr hn
  omega

end BucketCertificate

theorem OMA.solution : OMA.R_erdos_585_R2.H1 := by
  classical
  intro n N M t u v hu f l hl hbound
  let G := BucketCertificate.bucketGraph u v hu f
  have hG : ¬ OMA.S_erdos_585.HasTwinCycles G := by
    rintro ⟨x,y,p,q,hp,hq,heq,hd⟩
    exact BucketCertificate.no_twins u v hu f l hl hbound p q hp hq heq hd
  unfold OMA.S_erdos_585.maxEdges
  apply le_csSup
  · refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨K,rfl,_⟩
    have h := Set.ncard_le_ncard (Set.subset_univ K.edgeSet)
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using h
  · exact ⟨G, BucketCertificate.edge_count u v hu f l hl, hG⟩
