import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! Reduce the mask to a weighted clique partition of a fixed disjointness graph. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2

open scoped Classical

private theorem combineBranches {α β : Type*} {C T : α → β → Prop}
    (h : ¬ ∃ a b, C a b ∧ T a b) (k : ¬ ∃ a b, C a b ∧ ¬ T a b) :
    ¬ ∃ a b, C a b := by
  rintro ⟨a,b,hc⟩
  by_cases ht : T a b
  · exact h ⟨a,b,hc,ht⟩
  · exact k ⟨a,b,hc,ht⟩

/- Number the sixteen nonedges of the exterior mask in lexicographic order.
Each four-point star represents a left line. Each two-point subset meeting
every star at most once represents a right line. -/
def H1 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  ∀ (M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool) (S : Finset (Fin 111)),
    (∀ r : Fin 72, (S.filter fun p => M (.inr r) p = true).card = 2) →
    (∀ p ∈ S, (Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 2) →
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) →
    (∃ e : Equiv.Perm (Fin 8),
      let pairs : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
      ((pairs.zipIdx.map fun ((a,b),i) =>
        if decide (b ≠ a ∧ ∃ x ∉ S, M (.inl (e a)) x = true ∧ M (.inl (e b)) x = true) = true
        then 2^i else 0).foldr Nat.lor 0) = 0x35a5807) →
    ∃ f : (Fin 8 ⊕ Fin 72) ≃ ↥V,
      (∀ l, (f l).val ∈ stars ↔ ∃ a, l = .inl a) ∧
      ∀ l m, Disjoint (f l).val (f m).val ↔ ¬ ∃ p ∈ S, M l p = true ∧ M m p = true

/- An exterior point gives a clique of disjoint inside supports. Each star
counts twice in its weight. The cliques partition the disjoint pairs. -/
/- Encode a support by the sum of its powers of two. The eight seed blocks
are the larger matchings of sector 212, tuple 0, in those coordinates. -/
def H2 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988},
    {240,257,516,3072,8194,53256},
    {20,264,5120,10305,17026,32800}}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

/- All partitions omitting one or more seed blocks. -/
def H3 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988},
    {240,257,516,3072,8194,53256},
    {20,264,5120,10305,17026,32800}}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    ¬ (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro chart noSeed noOther
  unfold H2 at noSeed
  unfold H3 at noOther
  dsimp only at noSeed noOther
  have impossible := combineBranches noSeed noOther
  rintro ⟨M,S,size,_,_,right,inside,weight,meet,_,_,triples,_,mask⟩
  obtain ⟨f, kind, overlap⟩ := chart M S right (fun p hp => (inside p hp).1) meet mask
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let A (p : Fin 111) := Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true
  let B (p : Fin 111) := Finset.univ.filter fun b : Fin 72 => M (.inr b) p = true
  let K (p : Fin 111) := ((A p).disjSum (B p)).map f.toEmbedding
  have memK p l : f l ∈ K p ↔ M l p = true := by
    cases l <;> simp [K,A,B]
  have countStars (p) : ((K p).filter fun v => v.val ∈ stars).card = (A p).card := by
    have starFilter : ((K p).filter fun v => v.val ∈ stars) = ((A p).map Function.Embedding.inl).map f.toEmbedding := by
      ext v
      obtain ⟨l,rfl⟩ := f.surjective v
      rw [Finset.mem_filter, memK, kind]
      cases l <;> simp [A]
    rw [starFilter, Finset.card_map, Finset.card_map]
  apply impossible
  refine ⟨Sᶜ,K,?_,?_,?_,?_⟩
  · simp [Finset.card_compl, size]
  · change (Finset.univ.filter fun p => p ∈ Sᶜ ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2
    simpa only [countStars, Finset.mem_compl, A] using triples
  · intro p hp
    have w : 2 * (A p).card + (B p).card = 8 := weight p (Finset.mem_compl.mp hp)
    change (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8
    rw [countStars]
    simp only [K, Finset.card_map, Finset.card_disjSum]
    omega
  · intro x y hxy
    obtain ⟨l,rfl⟩ := f.surjective x
    obtain ⟨m,rfl⟩ := f.surjective y
    simp only [memK, Finset.mem_compl, overlap]
    obtain ⟨p, hm, unique⟩ := meet l m (fun h => hxy (congrArg f h))
    have outside (q) (hq : q ∉ S) (hl : M l q = true) (hr : M m q = true) :
        ¬ ∃ z ∈ S, M l z = true ∧ M m z = true := by
      rintro ⟨z,hz,hit⟩
      exact hq (((unique q ⟨hl,hr⟩).trans (unique z hit).symm) ▸ hz)
    refine ⟨⟨fun h => ⟨p,⟨fun hp => h ⟨p,hp,hm⟩,hm⟩,fun q hq => unique q hq.2⟩, ?_⟩, outside⟩
    rintro ⟨q,⟨hq,hl,hr⟩,_⟩
    exact outside q hq hl hr

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
