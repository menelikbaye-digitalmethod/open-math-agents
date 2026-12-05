import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1

import Mathlib



/-!
Tight-order traceability for Graffiti.pc 199. For a maximum independent set
of size r with r - 1 complementary vertices, the induced-tree bound forces
r ≤ 2κ + 1. The proof counts intersections of full neighborhoods and weights
each missed deep row by its forced excess intersection. Bipartite closure
then produces an alternating Hamiltonian path.

The connector construction below is reused from the merged separator proof
of WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H1. The
predecessor construction for closure is adapted from the parent reduction.
-/

namespace Graph199
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1

section
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A walk crossing a level must visit its designated vertex if all ascending
edges cross one level and land on that vertex. -/
private theorem hit_rank {S : Set V} {d : ℕ} (rank : S → ℕ)
    (center : Fin (d+1) ↪ S)
    (hstep : ∀ x y : S, (G.induce S).Adj x y → rank x < rank y →
      rank y = rank x+1 ∧ ∃ j : Fin (d+1), rank y = j.val ∧ y = center j)
    {x y : S} (p : (G.induce S).Walk x y) (i : Fin (d+1))
    (hx : rank x < i.val) (hy : i.val ≤ rank y) : center i ∈ p.support := by
  induction p with
  | nil => omega
  | @cons a b c hab p ih =>
    by_cases hb : rank b < i.val
    · exact List.mem_cons_of_mem _ (ih hb hy)
    · have he : rank a < rank b := by omega
      obtain ⟨hne,j,hj,hbj⟩ := hstep a b hab he
      have hji : j = i := Fin.ext (by omega)
      subst j
      exact List.mem_cons_of_mem _ (hbj ▸ p.start_mem_support)

/-- An induced graph with mandatory level crossings has an induced path
through all designated vertices from its first to its last level. -/
theorem ranked_connector {S : Set V} {d : ℕ} (rank : S → ℕ)
    (center : Fin (d+1) ↪ S) (hc : ∀ i, rank (center i) = i.val)
    (hstep : ∀ x y : S, (G.induce S).Adj x y → rank x < rank y →
      rank y = rank x+1 ∧ ∃ j : Fin (d+1), rank y = j.val ∧ y = center j)
    (hreach : (G.induce S).Reachable (center 0) (center (Fin.last d))) :
    ∃ B : Finset V, (∀ x ∈ B, x ∈ S) ∧ (∀ i, (center i).val ∈ B) ∧
      d+1 ≤ B.card ∧ (G.induce (B : Set V)).IsTree := by
  classical
  obtain ⟨p,_,hpLen⟩ := hreach.exists_path_of_dist
  let B₀ := p.support.toFinset
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let B := B₀.map f
  have hmem (i : Fin (d+1)) : center i ∈ p.support := by
    by_cases h0 : i = 0
    · subst i
      exact p.start_mem_support
    · apply hit_rank rank center hstep p i
      · rw [hc]
        have hp : i.val ≠ 0 := fun he => h0 (Fin.ext he)
        change 0 < i.val
        omega
      · rw [hc]
        change i.val ≤ d
        omega
  have hSet (x : V) (hx : x ∈ B) : x ∈ S := by
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  have hcenter (i : Fin (d+1)) : (center i).val ∈ B :=
    mem_map.mpr ⟨center i,List.mem_toFinset.mpr (hmem i),rfl⟩
  have hcard : d+1 ≤ B.card := by
    have hsub : univ.map (center.trans f) ⊆ B := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact hcenter i
    simpa using card_le_card hsub
  have htree : ((G.induce S).induce (B₀ : Set S)).IsTree :=
    p.induce_support_isTree_of_length_eq_dist hpLen
  let g : ↥(B₀ : Set S) → ↥(B : Set V) := fun a => ⟨a.val.val,
    mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
  have hgi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥(B : Set V) => x.val) he))
  have hgs : Function.Surjective g := by
    intro a
    obtain ⟨x,hx,he⟩ := mem_map.mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let iso : (G.induce S).induce (B₀ : Set S) ≃g G.induce (B : Set V) :=
    ⟨Equiv.ofBijective g ⟨hgi,hgs⟩,by intro x y; rfl⟩
  exact ⟨B,hSet,hcenter,hcard,iso.isTree_iff.mp htree⟩
end

section
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Connect consecutive centers using disjoint intermediate vertex sets.
Each intermediate set can meet only its two incident centers. -/
theorem connector_of_ordered_blocks {d : ℕ}
    (center : Fin (d+1) ↪ V) (block : Fin d → Set V)
    (havoid : ∀ i j, center i ∉ block j)
    (hdis : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ block i, ∀ y ∈ block j, ¬ G.Adj x y)
    (hclose : ∀ i j, G.Adj (center i) (center j) →
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hincident : ∀ i j, ∀ x ∈ block j, G.Adj (center i) x →
      i.val = j.val ∨ i.val = j.val+1)
    (hconnect : ∀ j : Fin d, G.Adj (center j.castSucc) (center j.succ) ∨
      ((G.induce (block j)).Connected ∧
        (∃ x ∈ block j, G.Adj (center j.castSucc) x) ∧
        (∃ x ∈ block j, G.Adj (center j.succ) x))) :
    ∃ B : Finset V, (∀ x ∈ B, (∃ i, x = center i) ∨ (∃ j, x ∈ block j)) ∧
      (∀ i, center i ∈ B) ∧ d+1 ≤ B.card ∧
      (G.induce (B : Set V)).IsTree := by
  classical
  let S : Set V := {x | (∃ i, x = center i) ∨ (∃ j, x ∈ block j)}
  let c : Fin (d+1) ↪ S :=
    ⟨fun i => ⟨center i,Or.inl ⟨i,rfl⟩⟩, fun i j he => center.injective (congrArg Subtype.val he)⟩
  let index (x : V) (n : ℕ) :=
    (∃ i : Fin (d+1), x = center i ∧ n = i.val) ∨
    (∃ j : Fin d, x ∈ block j ∧ n = j.val)
  have hex (x : S) : ∃ n, index x.val n := by
    rcases x.property with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact ⟨i.val,Or.inl ⟨i,hi,rfl⟩⟩
    · exact ⟨j.val,Or.inr ⟨j,hj,rfl⟩⟩
  have huniq {x : V} {n m : ℕ} (hn : index x n) (hm : index x m) : n = m := by
    rcases hn with ⟨i,rfl,rfl⟩ | ⟨i,hi,rfl⟩
    · rcases hm with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · rw [center.injective hj]
      · exact False.elim (havoid i j hj)
    · rcases hm with ⟨j,rfl,rfl⟩ | ⟨j,hj,rfl⟩
      · exact False.elim (havoid j i hi)
      · by_cases he : i = j
        · rw [he]
        · exact False.elim (Set.disjoint_left.mp (hdis i j he) hi hj)
  let rank (x : S) : ℕ := (hex x).choose
  have hindex (x : S) : index x.val (rank x) := (hex x).choose_spec
  have hc (i : Fin (d+1)) : rank (c i) = i.val :=
    huniq (hindex (c i)) (Or.inl ⟨i,rfl,rfl⟩)
  have hs x y (he : (G.induce S).Adj x y) (hlt : rank x < rank y) :
      rank y = rank x+1 ∧ ∃ i : Fin (d+1), rank y = i.val ∧ y = c i := by
    have he' : G.Adj x.val y.val := he
    rcases hindex x with ⟨i,hi,hir⟩ | ⟨i,hi,hir⟩ <;>
      rcases hindex y with ⟨j,hj,hjr⟩ | ⟨j,hj,hjr⟩
    · have hh := hclose i j (hi ▸ hj ▸ he')
      exact ⟨by omega, j,hjr,Subtype.ext hj⟩
    · have hh := hincident i j y.val hj (hi ▸ he')
      omega
    · have hh := hincident j i x.val hi (hj ▸ he'.symm)
      exact ⟨by omega, j,hjr,Subtype.ext hj⟩
    · have hne : i ≠ j := by
        intro heq
        subst j
        omega
      exact False.elim (hcross i j hne x.val hi y.val hj he')
  have hreachStep (j : Fin d) : (G.induce S).Reachable (c j.castSucc) (c j.succ) := by
    rcases hconnect j with he | ⟨hj,⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
    · exact (show (G.induce S).Adj (c j.castSucc) (c j.succ) from he).reachable
    · let e : G.induce (block j) →g G.induce S :=
        ⟨fun x => ⟨x.val,Or.inr ⟨j,x.property⟩⟩, fun h => h⟩
      have hr := (hj ⟨a,ha⟩ ⟨b,hb⟩).map e
      have hae : (G.induce S).Adj (c j.castSucc) (e ⟨a,ha⟩) := hea
      have hbe : (G.induce S).Adj (c j.succ) (e ⟨b,hb⟩) := heb
      exact hae.reachable.trans (hr.trans hbe.symm.reachable)
  have huu (i : Fin (d+1)) : (G.induce S).Reachable (c 0) (c i) := by
    induction i using Fin.induction with
    | zero => exact ⟨Walk.nil⟩
    | succ i ih => exact ih.trans (hreachStep i)
  exact ranked_connector rank c hc hs (huu (Fin.last d))


/-- The centers and blocks in a closed interval of an ordered connector
contain an induced tree through all interval centers. -/
theorem connector_of_ordered_interval {d : ℕ}
    (center : Fin (d+1) ↪ V) (block : Fin d → Set V)
    (havoid : ∀ i j, center i ∉ block j)
    (hdis : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ block i, ∀ y ∈ block j, ¬ G.Adj x y)
    (hclose : ∀ i j, G.Adj (center i) (center j) →
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hincident : ∀ i j, ∀ x ∈ block j, G.Adj (center i) x →
      i.val = j.val ∨ i.val = j.val+1)
    (hconnect : ∀ j : Fin d, G.Adj (center j.castSucc) (center j.succ) ∨
      ((G.induce (block j)).Connected ∧
        (∃ x ∈ block j, G.Adj (center j.castSucc) x) ∧
        (∃ x ∈ block j, G.Adj (center j.succ) x)))
    (l n : ℕ) (hlt : l+n ≤ d) :
    ∃ B : Finset V,
      (∀ x ∈ B, (∃ i, l ≤ i.val ∧ i.val ≤ l+n ∧ x = center i) ∨
        (∃ j, l ≤ j.val ∧ j.val < l+n ∧ x ∈ block j)) ∧
      (∀ i, l ≤ i.val → i.val ≤ l+n → center i ∈ B) ∧
      n+1 ≤ B.card ∧ (G.induce (B : Set V)).IsTree := by
  let ci (i : Fin (n+1)) : Fin (d+1) := ⟨l+i.val, by have hi := i.isLt; omega⟩
  let bi (j : Fin n) : Fin d := ⟨l+j.val, by have hj := j.isLt; omega⟩
  let c : Fin (n+1) ↪ V :=
    ⟨fun i => center (ci i),fun i j he => Fin.ext (by
      have h := Fin.ext_iff.mp (center.injective he)
      change l+i.val = l+j.val at h
      omega)⟩
  let b (j : Fin n) := block (bi j)
  have hinjb : Function.Injective bi := by
    intro i j he
    apply Fin.ext
    have h := Fin.ext_iff.mp he
    change l+i.val = l+j.val at h
    omega
  have hc j : (bi j).castSucc = ci (Fin.castSucc j) := Fin.ext rfl
  have hs j : (bi j).succ = ci (Fin.succ j) := Fin.ext (by simp [ci,bi,Nat.add_assoc])
  have hbnd i j (he : G.Adj (c i) (c j)) :
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
    have h := hclose (ci i) (ci j) he
    change l+i.val ≤ l+j.val+1 ∧ l+j.val ≤ l+i.val+1 at h
    omega
  have hinc i j x (hm : x ∈ b j) (he : G.Adj (c i) x) :
      i.val = j.val ∨ i.val = j.val+1 := by
    have h := hincident (ci i) (bi j) x hm he
    change l+i.val = l+j.val ∨ l+i.val = l+j.val+1 at h
    omega
  have hcon (j : Fin n) : G.Adj (c j.castSucc) (c j.succ) ∨
      ((G.induce (b j)).Connected ∧
        (∃ x ∈ b j, G.Adj (c j.castSucc) x) ∧
        (∃ x ∈ b j, G.Adj (c j.succ) x)) := by
    have h := hconnect (bi j)
    rw [hc,hs] at h
    exact h
  obtain ⟨B,hB,hcent,hcard,htree⟩ := connector_of_ordered_blocks c b
    (fun i j => havoid (ci i) (bi j))
    (fun i j he => hdis (bi i) (bi j) (fun hh => he (hinjb hh)))
    (fun i j he => hcross (bi i) (bi j) (fun hh => he (hinjb hh)))
    hbnd hinc hcon
  refine ⟨B,?_,?_,hcard,htree⟩
  · intro x hx
    rcases hB x hx with ⟨i,hi⟩ | ⟨j,hj⟩
    · have he := i.isLt
      exact Or.inl ⟨ci i, by change l ≤ l+i.val; omega,
        by change l+i.val ≤ l+n; omega, hi⟩
    · have he := j.isLt
      exact Or.inr ⟨bi j, by change l ≤ l+j.val; omega,
        by change l+j.val < l+n; omega, hj⟩
  · intro i hl hr
    let j : Fin (n+1) := ⟨i.val-l,by omega⟩
    have he : ci j = i := Fin.ext (by change l+(i.val-l) = i.val; omega)
    simpa only [show c j = center (ci j) from rfl,he] using hcent j
end

section
/-- Choose the larger of keeping a center with its private leaves, and
replacing it with leaves from its overlap with the neighboring center. -/
def endpointKeeps {C : Type*} [DecidableEq C] (R N : Finset C) : Bool :=
  decide ((R ∩ N).card ≤ (R \ N).card + 1)

/-- The leaves chosen at one endpoint. -/
def endpointPool {C : Type*} [DecidableEq C] (R N : Finset C) : Finset C :=
  if endpointKeeps R N then R \ N else R ∩ N

/-- The number of vertices lost from the core when making the choice. -/
def endpointDrop {C : Type*} [DecidableEq C] (R N : Finset C) : ℕ :=
  if endpointKeeps R N then 0 else 1

theorem endpoint_pool_subset {C : Type*} [DecidableEq C] (R N : Finset C) :
    endpointPool R N ⊆ R := by
  unfold endpointPool
  split
  · exact sdiff_subset
  · exact inter_subset_left

/-- The endpoint choice retains at least half the endpoint row and center,
with a rounding gain when that total is odd. -/
theorem endpoint_pool_gain {C : Type*} [DecidableEq C] (R N : Finset C) :
    R.card + 1 + 2 * endpointDrop R N ≤ 2 * (endpointPool R N).card + 2 := by
  have h := card_sdiff_add_card_inter R N
  simp only [endpointPool,endpointDrop,endpointKeeps,decide_eq_true_eq]
  split <;> omega
end

section
open SimpleGraph Finset
variable {V I : Type*} {G : SimpleGraph V}

/-- On a chordless sequence of separator vertices, choose one bridging component
for each pair which is not an edge. Distinct bridges are separated, and the only
separator vertices with neighbors in a bridge are its two incident centers. -/
theorem chosen_bridging_blocks {d : ℕ} (c : Fin (d+1) ↪ V) (C : I → Set V)
    (R : Fin (d+1) → Finset I)
    (touch : ∀ i k, k ∈ R i ↔ ∃ x ∈ C k, G.Adj (c i) x)
    (outside : ∀ i k, c i ∉ C k)
    (separate : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (conn : ∀ k, (G.induce (C k)).Connected)
    (consec : ∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ R j.castSucc ∧ k ∈ R j.succ)
    (near : ∀ i j k, k ∈ R i → k ∈ R j →
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
    ∃ B : Fin d → Set V,
      (∀ i j, c i ∉ B j) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y) ∧
      (∀ i j, ∀ x ∈ B j, G.Adj (c i) x → i.val = j.val ∨ i.val = j.val+1) ∧
      (∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
        ((G.induce (B j)).Connected ∧ (∃ x ∈ B j, G.Adj (c j.castSucc) x) ∧
         (∃ x ∈ B j, G.Adj (c j.succ) x))) ∧
      (∀ j x, x ∈ B j → ∃ k, x ∈ C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ) := by
  classical
  have hex (j : Fin d) : ∃ S : Set V,
      (S = ∅ ∧ G.Adj (c j.castSucc) (c j.succ)) ∨
        ∃ k, S = C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ := by
    rcases consec j with e | ⟨k,h1,h2⟩
    · exact ⟨∅,Or.inl ⟨rfl,e⟩⟩
    · exact ⟨C k,Or.inr ⟨k,rfl,h1,h2⟩⟩
  choose B hB using hex
  have spec j x (hx : x ∈ B j) : ∃ k, x ∈ C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ := by
    rcases hB j with ⟨h,_⟩ | ⟨k,h,h1,h2⟩
    · simp [h] at hx
    · exact ⟨k,h ▸ hx,h1,h2⟩
  have apart {i j : Fin d} (hne : i ≠ j) {x y : V} (hx : x ∈ B i) (hy : y ∈ B j) :
      x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨k,hx,k1,k2⟩ := spec _ _ hx
    obtain ⟨l,hy,l1,l2⟩ := spec _ _ hy
    apply separate k l _ x hx y hy
    rintro rfl
    have h := near _ _ k k1 l2
    have h' := near _ _ k l1 k2
    simp only [Fin.val_castSucc,Fin.val_succ] at h h'
    exact hne (Fin.ext (by omega))
  refine ⟨B,?_,?_,?_,?_,?_,spec⟩
  · intro i j hx
    obtain ⟨k,hk,_⟩ := spec _ _ hx
    exact outside _ _ hk
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hx hy => (apart hij hx hy).1 rfl)
  · intro i j hij x hx y hy
    exact (apart hij hx hy).2
  · intro i j x hx hadj
    obtain ⟨k,hk,h1,h2⟩ := spec _ _ hx
    have h' := (touch i k).mpr ⟨x,hk,hadj⟩
    have c1 := near _ _ _ h' h1
    have c2 := near _ _ _ h' h2
    simp only [Fin.val_castSucc,Fin.val_succ] at c1 c2
    omega
  · intro j
    rcases hB j with ⟨_,e⟩ | ⟨k,e,h1,h2⟩
    · exact Or.inl e
    · rw [e]
      exact Or.inr ⟨conn k,(touch _ k).mp h1,(touch _ k).mp h2⟩
end

section
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {ι : Type*} [DecidableEq ι]

omit [Fintype V] [DecidableEq ι] in
private theorem choose_component_leaves (C : ι → Set V) (J : Finset ι) (u : V)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (hJ : ∀ i ∈ J, ∃ x ∈ C i, G.Adj x u) :
    ∃ S : Finset V, S.card = J.card ∧ G.IsIndepSet (S : Set V) ∧
      ∀ x ∈ S, G.Adj x u ∧ ∃ i ∈ J, x ∈ C i := by
  classical
  let pick (i : J) : V := Classical.choose (hJ i i.property)
  have hmem (i : J) : pick i ∈ C i := (Classical.choose_spec (hJ i i.property)).1
  have hadj (i : J) : G.Adj (pick i) u := (Classical.choose_spec (hJ i i.property)).2
  have hinj : Function.Injective pick := by
    intro i j h
    apply Subtype.ext
    by_contra hne
    exact (hsep i j hne (pick i) (hmem i) (pick j) (hmem j)).1 h
  let S := J.attach.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_attach]
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hij : (i : ι) ≠ j := fun h => hxy (congrArg pick (Subtype.ext h))
    exact (hsep i j hij _ (hmem i) _ (hmem j)).2
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨hadj i, i, i.property, hmem i⟩

/-- Attach one leaf from each of two disjoint pools of components to the designated
vertices of a core induced tree. The two designated vertices may coincide. -/
theorem component_leaf_pools_bound (B : Finset V) (C : ι → Set V) (J₁ J₂ : Finset ι)
    (u v : V) (hB : (G.induce (B : Set V)).IsTree) (hu : u ∈ B) (hv : v ∈ B)
    (hJ : Disjoint J₁ J₂)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (hdis : ∀ i ∈ J₁ ∪ J₂, Disjoint (C i) (B : Set V))
    (h₁ : ∀ i ∈ J₁, ∃ x ∈ C i, G.Adj x u)
    (h₂ : ∀ i ∈ J₂, ∃ x ∈ C i, G.Adj x v)
    (honly₁ : ∀ i ∈ J₁, ∀ x ∈ C i, ∀ y ∈ B, G.Adj x y → y = u)
    (honly₂ : ∀ i ∈ J₂, ∀ x ∈ C i, ∀ y ∈ B, G.Adj x y → y = v) :
    B.card + J₁.card + J₂.card ≤ largestInducedTreeSize G := by
  obtain ⟨S, hSc, hSind, hSmem⟩ := choose_component_leaves C J₁ u hsep h₁
  obtain ⟨T, hTc, hTind, hTmem⟩ := choose_component_leaves C J₂ v hsep h₂
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    exact Set.disjoint_left.mp (hdis i (mem_union.mpr (Or.inl hi))) hxi hb
  have hTB : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hxi⟩ := (hTmem x hx).2
    exact Set.disjoint_left.mp (hdis i (mem_union.mpr (Or.inr hi))) hxi hb
  have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    obtain ⟨j, hj, hyj⟩ := (hTmem y hy).2
    have hij : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hJ hi hj
    exact hsep i j hij x hxi y hyj
  rw [← hSc, ← hTc]
  apply leaf_sets_on_induced_tree B S T u v hB hu hv hSB hTB hSind hTind hST
    (fun x hx => (hSmem x hx).1) (fun y hy => (hTmem y hy).1)
  · intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    exact honly₁ i hi x hxi y hy hxy
  · intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := (hTmem x hx).2
    exact honly₂ i hi x hxi y hy hxy
end

section
open Finset SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq I] {G : SimpleGraph V}

/-- A sequence whose nonconsecutive centers neither see each other nor meet
the same component forces a large induced tree. At either end, the tree uses
either the endpoint and its private leaves or leaves from the shared components. -/
theorem large_tree_of_distant_rows {d : ℕ} (hd : 2 ≤ d)
    (c : Fin (d+1) ↪ V) (C : I → Set V) (R : Fin (d+1) → Finset I)
    (touch : ∀ i k, k ∈ R i ↔ ∃ x ∈ C k, G.Adj (c i) x)
    (outside : ∀ i k, c i ∉ C k)
    (separate : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (conn : ∀ k, (G.induce (C k)).Connected)
    (consec : ∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ R j.castSucc ∧ k ∈ R j.succ)
    (close : ∀ i j, G.Adj (c i) (c j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (near : ∀ i j k, k ∈ R i → k ∈ R j → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
    2*d + (R 0).card + (R (Fin.last d)).card ≤ 2 * largestInducedTreeSize G := by
  classical
  let a : Fin (d+1) := 0
  let b : Fin (d+1) := ⟨1,by omega⟩
  let y : Fin (d+1) := ⟨d-1,by omega⟩
  let z : Fin (d+1) := Fin.last d
  let JL := endpointPool (R a) (R b)
  let JR := endpointPool (R z) (R y)
  let l := endpointDrop (R a) (R b)
  let r := endpointDrop (R z) (R y)
  let n := d-l-r
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hy : y.val = d-1 := rfl
  have hz : z.val = d := rfl
  have hl (hk : endpointKeeps (R a) (R b) = true) : l = 0 := by simp [l,endpointDrop,hk]
  have hl' (hk : endpointKeeps (R a) (R b) = false) : l = 1 := by simp [l,endpointDrop,hk]
  have hr (hk : endpointKeeps (R z) (R y) = true) : r = 0 := by simp [r,endpointDrop,hk]
  have hr' (hk : endpointKeeps (R z) (R y) = false) : r = 1 := by simp [r,endpointDrop,hk]
  have hlb : l ≤ 1 := by cases h : endpointKeeps (R a) (R b) <;> simp [l,endpointDrop,h]
  have hrb : r ≤ 1 := by cases h : endpointKeeps (R z) (R y) <;> simp [r,endpointDrop,h]
  have hend : l+n = d-r := by dsimp [n]; omega
  let eL : Fin (d+1) := ⟨l,by omega⟩
  let eR : Fin (d+1) := ⟨d-r,by omega⟩
  have heL : eL.val = l := rfl
  have heR : eR.val = d-r := rfl
  have hLsub : JL ⊆ R a := endpoint_pool_subset _ _
  have hRsub : JR ⊆ R z := endpoint_pool_subset _ _
  have hJustL i k (hk : k ∈ JL) (hm : k ∈ R i) (hi : l ≤ i.val) :
      i = eL := by
    have h := near a i k (hLsub hk) hm
    apply Fin.ext
    rw [heL]
    cases hK : endpointKeeps (R a) (R b)
    · have := hl' hK
      omega
    · have hh : k ∉ R b := (mem_sdiff.mp (by simpa [JL,endpointPool,hK] using hk)).2
      have hne : i.val ≠ 1 := fun he => hh (Fin.ext (he.trans hb.symm) ▸ hm)
      have := hl hK
      omega
  have hJustR i k (hk : k ∈ JR) (hm : k ∈ R i) (hi : i.val ≤ l+n) :
      i = eR := by
    have h := near z i k (hRsub hk) hm
    apply Fin.ext
    rw [heR]
    cases hK : endpointKeeps (R z) (R y)
    · have := hr' hK
      omega
    · have hh : k ∉ R y := (mem_sdiff.mp (by simpa [JR,endpointPool,hK] using hk)).2
      have hne : i.val ≠ d-1 := fun he => hh (Fin.ext (he.trans hy.symm) ▸ hm)
      have := hr hK
      omega
  have hMeetL k (hk : k ∈ JL) : k ∈ R eL := by
    cases hK : endpointKeeps (R a) (R b)
    · have he : eL = b := Fin.ext (by rw [heL,hl' hK,hb])
      rw [he]
      exact (mem_inter.mp (by simpa [JL,endpointPool,hK] using hk)).2
    · have he : eL = a := Fin.ext (by rw [heL,hl hK,ha])
      rw [he]
      exact hLsub hk
  have hMeetR k (hk : k ∈ JR) : k ∈ R eR := by
    cases hK : endpointKeeps (R z) (R y)
    · have he : eR = y := Fin.ext (by rw [heR,hr' hK,hy])
      rw [he]
      exact (mem_inter.mp (by simpa [JR,endpointPool,hK] using hk)).2
    · have he : eR = z := Fin.ext (by rw [heR,hr hK,hz,Nat.sub_zero])
      rw [he]
      exact hRsub hk
  obtain ⟨B,hav,hdis,hcross,hinc,hcon,hBspec⟩ :=
    chosen_bridging_blocks c C R touch outside separate conn consec near
  obtain ⟨D,hD,hDcent,hDcard,hDtree⟩ :=
    connector_of_ordered_interval c B hav hdis hcross close hinc hcon l n (by omega)
  have hleft : c eL ∈ D := hDcent eL (by rw [heL]) (by rw [heL]; omega)
  have hright : c eR ∈ D := hDcent eR (by omega) (by rw [heR,hend])
  have hpool : Disjoint JL JR := by
    apply Finset.disjoint_left.mpr
    intro k hL hR
    have hh := near a z k (hLsub hL) (hRsub hR)
    omega
  have hblock (k : I) (hk : k ∈ JL ∨ k ∈ JR) (j : Fin d)
      (hlj : l ≤ j.val) (hrj : j.val < l+n)
      {x : V} (hx : x ∈ C k) {w : V} (hw : w ∈ B j) : x ≠ w ∧ ¬ G.Adj x w := by
    obtain ⟨t,ht,htL,htR⟩ := hBspec j w hw
    refine separate k t ?_ x hx w ht
    rintro rfl
    rcases hk with hk | hk
    · have e1 := congrArg Fin.val (hJustL _ _ hk htL (by simpa using hlj))
      have e2 := congrArg Fin.val (hJustL _ _ hk htR (by simp; omega))
      simp only [Fin.val_castSucc,Fin.val_succ] at e1 e2
      omega
    · have e1 := congrArg Fin.val (hJustR _ _ hk htL (by simp; omega))
      have e2 := congrArg Fin.val (hJustR _ _ hk htR (by simp; omega))
      simp only [Fin.val_castSucc,Fin.val_succ] at e1 e2
      omega
  have hOutside k (hk : k ∈ JL ∪ JR) : Disjoint (C k) (D : Set V) := by
    apply Set.disjoint_left.mpr
    intro x hx hxD
    rcases hD x hxD with ⟨i,_,_,rfl⟩ | ⟨j,hj,hj',hxB⟩
    · exact outside i k hx
    · exact (hblock k (mem_union.mp hk) j hj hj' hx hxB).1 rfl
  have hOnlyL k (hk : k ∈ JL) x (hx : x ∈ C k) w (hw : w ∈ D) (he : G.Adj x w) :
      w = c eL := by
    rcases hD w hw with ⟨i,hi,_,rfl⟩ | ⟨j,hj,hj',hwB⟩
    · rw [hJustL i k hk ((touch i k).mpr ⟨x,hx,he.symm⟩) hi]
    · exact False.elim ((hblock k (Or.inl hk) j hj hj' hx hwB).2 he)
  have hOnlyR k (hk : k ∈ JR) x (hx : x ∈ C k) w (hw : w ∈ D) (he : G.Adj x w) :
      w = c eR := by
    rcases hD w hw with ⟨i,_,hi,rfl⟩ | ⟨j,hj,hj',hwB⟩
    · rw [hJustR i k hk ((touch i k).mpr ⟨x,hx,he.symm⟩) hi]
    · exact False.elim ((hblock k (Or.inr hk) j hj hj' hx hwB).2 he)
  have ht := component_leaf_pools_bound D C JL JR (c eL) (c eR) hDtree
    hleft hright hpool separate hOutside (fun k hk => by
      obtain ⟨x,hx,he⟩ := (touch _ _).mp (hMeetL k hk)
      exact ⟨x,hx,he.symm⟩)
    (fun k hk => by
      obtain ⟨x,hx,he⟩ := (touch _ _).mp (hMeetR k hk)
      exact ⟨x,hx,he.symm⟩) hOnlyL hOnlyR
  have hGainL := endpoint_pool_gain (R a) (R b)
  have hGainR := endpoint_pool_gain (R z) (R y)
  change (R a).card + 1 + 2*l ≤ 2*JL.card + 2 at hGainL
  change (R z).card + 1 + 2*r ≤ 2*JR.card + 2 at hGainR
  change 2*d + (R a).card + (R z).card ≤ _
  omega
end

section
open SimpleGraph Finset

/-- A geodesic can be indexed by an embedding, with edges exactly at
consecutive indices. -/
theorem shortest_indexed_connector {U : Type*} {K : SimpleGraph U} {a b : U}
    (hr : K.Reachable a b) :
    ∃ d, ∃ center : Fin (d + 1) ↪ U, d = K.dist a b ∧
      center 0 = a ∧ center (Fin.last d) = b ∧
      (∀ i : Fin d, K.Adj (center i.castSucc) (center i.succ)) ∧
      (∀ i j : Fin (d+1), i.val + 1 < j.val → ¬ K.Adj (center i) (center j)) := by
  obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
  let d := p.length
  have hdist (i : Fin (d + 1)) : K.dist a (p.getVert i.val) = i.val := by
    have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i.val)
    have hi : i.val ≤ p.length := Nat.le_of_lt_succ i.isLt
    simpa [Walk.take_length, min_eq_left hi] using hsub.symm
  let center : Fin (d+1) ↪ U := ⟨fun i => p.getVert i.val, by
    intro i j he
    apply Fin.ext
    exact (hdist i).symm.trans <| (congrArg (K.dist a) he).trans (hdist j)⟩
  refine ⟨d, center, hp, ?_, ?_, ?_, ?_⟩
  · exact p.getVert_zero
  · exact p.getVert_length
  · intro i
    exact p.adj_getVert_succ i.isLt
  · intro i j hij he
    have hstep := he.diff_dist_adj (u := a)
    change K.Adj (p.getVert i.val) (p.getVert j.val) at he
    change K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) ∨
      K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) + 1 ∨
      K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) - 1 at hstep
    rw [hdist j, hdist i] at hstep
    omega

/-- Two reachable vertices with no edge and no common neighbor have a
geodesic of length at least three. -/
theorem connector_dist_ge_three {U : Type*} {K : SimpleGraph U} {a b : U}
    (hr : K.Reachable a b) (hne : a ≠ b) (hn : ¬ K.Adj a b)
    (hcommon : ∀ x, ¬ (K.Adj a x ∧ K.Adj x b)) : 3 ≤ K.dist a b := by
  by_contra! h
  rcases (show K.dist a b = 0 ∨ K.dist a b = 1 ∨ K.dist a b = 2 by omega) with hz | ho | ht
  · exact hne (hr.dist_eq_zero_iff.mp hz)
  · exact hn (dist_eq_one_iff_adj.mp ho)
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hlen : p.length = 2 := hp.trans ht
    have ha := p.adj_getVert_succ (i := 0) (by omega)
    have hb := p.adj_getVert_succ (i := 1) (by omega)
    have he := p.getVert_length
    rw [hlen] at he
    exact hcommon (p.getVert 1) ⟨by simpa using ha, by simpa [he] using hb⟩

/-- Distinct separator rows are compatible if their vertices are adjacent
or the rows name a common outside component. -/
def separatorCompatibility {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (K.Adj u v ∨ (R u ∩ R v).Nonempty)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with he | hi
    · exact Or.inl he.symm
    · exact Or.inr (by simpa only [inter_comm] using hi)⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

@[simp]
theorem separatorCompatibility_adj {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) (u v : U) :
    (separatorCompatibility K R).Adj u v ↔
      u ≠ v ∧ (K.Adj u v ∨ (R u ∩ R v).Nonempty) := Iff.rfl

/-- Nonconsecutive centers in a shortest compatibility path have no edge
and no common component label. -/
theorem separator_shortest_connector {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) {a b : U}
    (hr : (separatorCompatibility K R).Reachable a b) :
    ∃ d, ∃ center : Fin (d+1) ↪ U, d = (separatorCompatibility K R).dist a b ∧
      center 0 = a ∧ center (Fin.last d) = b ∧
      (∀ i : Fin d, K.Adj (center i.castSucc) (center i.succ) ∨
        (R (center i.castSucc) ∩ R (center i.succ)).Nonempty) ∧
      (∀ i j : Fin (d+1), i.val + 1 < j.val →
        ¬ K.Adj (center i) (center j) ∧ Disjoint (R (center i)) (R (center j))) := by
  obtain ⟨d, center, hd, ha, hb, hstep, hno⟩ := shortest_indexed_connector hr
  refine ⟨d,center,hd,ha,hb,fun i => (hstep i).2, ?_⟩
  intro i j hij
  have hne : center i ≠ center j := fun h => by
    have hv : i.val = j.val := congrArg Fin.val (center.injective h)
    omega
  refine ⟨fun h => hno i j hij ⟨hne,Or.inl h⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro c hc h'c
  exact hno i j hij ⟨hne,Or.inr ⟨c, Finset.mem_inter.mpr ⟨hc,h'c⟩⟩⟩
end

section
open SimpleGraph Finset

universe u

/-- Data extracted from a shortest compatibility connector between disjoint
full and almost-full separator rows. The outside sets are the actual
components of the graph left after deletion. -/
structure DistantRowConnector {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Set V) (R : U → Finset I) (d : ℕ) (center : Fin (d+1) ↪ U) : Prop where
  component_nonempty : ∀ i, (C i).Nonempty
  component_outside : ∀ i x, x ∈ C i → x ∉ U
  component_cover : ∀ x ∉ U, ∃ i, x ∈ C i
  component_separated : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j →
    x ≠ y ∧ ¬ G.Adj x y
  component_connected : ∀ i, (G.induce (C i)).Connected
  touches : ∀ u i, i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x
  column_bound : ∀ i, vertexConnectivity G ≤ (univ.filter fun u : U => i ∈ R u).card
  row_bound : ∀ u, (R u).card ≤ vertexConnectivity G + 1
  difference_bound : ∀ u v : U, u ≠ v →
    (G.Adj u.val v.val ∨ (R u ∩ R v).Nonempty) →
    ((R u \ R v) ∪ (R v \ R u)).card ≤ vertexConnectivity G
  length_bound : 3 ≤ d
  first_full : (R (center 0)).card = vertexConnectivity G + 1
  last_near_full : vertexConnectivity G ≤ (R (center (Fin.last d))).card
  endpoints_disjoint : Disjoint (R (center 0)) (R (center (Fin.last d)))
  consecutive : ∀ i : Fin d, G.Adj (center i.castSucc).val (center i.succ).val ∨
    (R (center i.castSucc) ∩ R (center i.succ)).Nonempty
  separated_centers : ∀ i j : Fin (d+1), i.val + 1 < j.val →
    ¬ G.Adj (center i).val (center j).val ∧ Disjoint (R (center i)) (R (center j))

private theorem compatible_size_bound {U I : Type*} [DecidableEq I]
    (R : U → Finset I) (K : SimpleGraph U) (k : ℕ)
    (hdist : ∀ u v, u ≠ v → (K.Adj u v ∨ (R u ∩ R v).Nonempty) →
      ((R u \ R v) ∪ (R v \ R u)).card ≤ k)
    {a b : U} (h : (separatorCompatibility K R).Adj a b) :
    (R a).card + (R b).card ≤ k + 2 * (R a ∩ R b).card := by
  have hb := hdist a b h.1 h.2
  have hdis : Disjoint (R a \ R b) (R b \ R a) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [card_union_of_disjoint hdis] at hb
  have ha := card_sdiff_add_card_inter (R a) (R b)
  have hc := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm (R b)] at hc
  omega

/-- Disjoint rows whose total size exceeds 2k have no compatibility edge
and no common compatibility neighbor. -/
theorem distant_rows_of_disjoint_large_sets {U I : Type*} [DecidableEq I]
    (R : U → Finset I) (K : SimpleGraph U) (k : ℕ)
    (hdist : ∀ u v, u ≠ v → (K.Adj u v ∨ (R u ∩ R v).Nonempty) →
      ((R u \ R v) ∪ (R v \ R u)).card ≤ k)
    {a b : U} (hdisj : Disjoint (R a) (R b)) (hlarge : 2*k < (R a).card + (R b).card) :
    a ≠ b ∧ ¬ (separatorCompatibility K R).Adj a b ∧
      ∀ w, ¬ ((separatorCompatibility K R).Adj a w ∧
        (separatorCompatibility K R).Adj w b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst b
    have hz : R a = ∅ := disjoint_self.mp hdisj
    simp [hz] at hlarge
  · intro he
    have hb := compatible_size_bound R K k hdist he
    have hz : R a ∩ R b = ∅ := disjoint_iff_inter_eq_empty.mp hdisj
    simp only [hz, card_empty, mul_zero, add_zero] at hb
    omega
  · intro w he
    have hl := compatible_size_bound R K k hdist he.1
    have hr := compatible_size_bound R K k hdist he.2
    have hlt : (R w).card < (R a ∩ R w).card + (R w ∩ R b).card := by omega
    obtain ⟨x,hx⟩ := inter_nonempty_of_card_lt_card_add_card inter_subset_right inter_subset_left hlt
    obtain ⟨hL,hR⟩ := mem_inter.mp hx
    exact Finset.disjoint_left.mp hdisj (mem_inter.mp hL).1 (mem_inter.mp hR).2

/-- In the ambient graph the distant-row profile gives an induced tree
with at least four more vertices than the vertex connectivity. -/
theorem large_tree_of_distant_row_profile {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Type u} [Fintype I] [DecidableEq I] {U : Finset V}
    {C : I → Set V} {R : U → Finset I} {d : ℕ} {center : Fin (d+1) ↪ U}
    (D : DistantRowConnector G U C R d center) :
    vertexConnectivity G + 4 ≤ largestInducedTreeSize G := by
  let c : Fin (d+1) ↪ V := center.trans ⟨Subtype.val,Subtype.val_injective⟩
  let S (i : Fin (d+1)) := R (center i)
  have ht (i : Fin (d+1)) (k : I) : k ∈ S i ↔ ∃ x ∈ C k, G.Adj (c i) x :=
    D.touches (center i) k
  have ho (i : Fin (d+1)) (k : I) : c i ∉ C k := by
    intro hi
    exact D.component_outside k _ hi (center i).property
  have hc (j : Fin d) : G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ S j.castSucc ∧ k ∈ S j.succ := by
    rcases D.consecutive j with h | ⟨k,hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,mem_inter.mp hk⟩
  have hclose (i j : Fin (d+1)) (h : G.Adj (c i) (c j)) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    constructor
    · by_contra! he
      exact (D.separated_centers j i he).1 h.symm
    · by_contra! he
      exact (D.separated_centers i j he).1 h
  have hnear (i j : Fin (d+1)) (k : I) (hi : k ∈ S i) (hj : k ∈ S j) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    constructor
    · by_contra! he
      exact Finset.disjoint_left.mp (D.separated_centers j i he).2 hj hi
    · by_contra! he
      exact Finset.disjoint_left.mp (D.separated_centers i j he).2 hi hj
  have htree := large_tree_of_distant_rows (G := G) (by have := D.length_bound; omega)
    c C S ht ho (fun _ _ he _ hx _ hy => D.component_separated he hx hy)
    D.component_connected hc hclose hnear
  change 2*d + (R (center 0)).card + (R (center (Fin.last d))).card ≤
    2 * largestInducedTreeSize G at htree
  rw [D.first_full] at htree
  have hl := D.last_near_full
  have hd := D.length_bound
  omega

end
end Graph199


/-! Intersection forcing for the incidence matrix of an independent set. -/
namespace TightRows
open Finset

theorem area {U I : Type*} [DecidableEq I] (F : Finset U) (R : U → Finset I)
    (T : Finset I) :
    ∑ u ∈ F, (R u ∩ T).card = ∑ x ∈ T, (F.filter fun u => x ∈ R u).card := by
  classical
  have hrow (u : U) : (R u ∩ T).card = ∑ x ∈ T, if x ∈ R u then 1 else 0 := by
    rw [← sum_filter]; simp [filter_mem_eq_inter, inter_comm]
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  simp

theorem missing_low {U I : Type*} [Fintype I] [DecidableEq I]
    (F N : Finset U) (row : U → Finset I) (S : Finset I)
    {a c k l L e : ℕ} (hac : c < a) (hl : 0 < l) (hL : l ≤ L)
    (hfc : F.card = k+L+e) (hq : N.card+l < k)
    (hsize : ∀ i ∈ F, (row i).card = a+c)
    (hff : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → a ≤ (row i ∩ row j).card)
    (hnf : ∀ i ∈ N, ∀ j ∈ F, c+1 ≤ (row i ∩ row j).card)
    (hcol : ∀ x, k ≤ (F.filter fun i => x ∈ row i).card + N.card + l)
    (hbudget : ∀ T : Finset I, (∑ i ∈ F, (row i ∩ T).card) +
      (∑ i ∈ N, (row i ∩ T).card) ≤ k*T.card+e)
    (hground : a+c+S.card < Fintype.card I) (hS : S.Nonempty)
    (hmiss : ∃ j ∈ F, Disjoint (row j) S) :
    ∃ i ∈ F, ¬Disjoint (row i) S ∧ (row i ∩ S).card < c := by
  classical
  by_contra hnone
  obtain ⟨j₀, hj₀, hd₀⟩ := hmiss
  let D := F.filter fun u => Disjoint (row u) S
  let T : Finset I := univ.filter fun x => ∀ j ∈ D, x ∈ row j
  have hDF : D ⊆ F := filter_subset _ _
  have hjD : j₀ ∈ D := mem_filter.mpr ⟨hj₀, hd₀⟩
  have hsub {j} (hj : j ∈ D) : T ⊆ row j := fun x hx => (mem_filter.mp hx).2 j hj
  have hcap {i} (hi : i ∈ F) (hmeet : ¬Disjoint (row i) S) :
      c ≤ (row i ∩ S).card := by
    by_contra! hh
    exact hnone ⟨i,hi,hmeet,hh⟩
  have heq {i j} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) (hj : j ∈ D) :
      (row i ∩ S).card = c ∧ row i ⊆ row j ∪ S := by
    have hd := (mem_filter.mp hj).2
    have hne : i ≠ j := by rintro rfl; exact hm hd
    have ha := hff i hi j (hDF hj) hne
    have hc := hcap hi hm
    have hsz := hsize i hi
    have hs : Disjoint (row i ∩ row j) (row i ∩ S) := hd.mono inter_subset_right inter_subset_right
    have hsu : (row i ∩ row j) ∪ (row i ∩ S) ⊆ row i := union_subset inter_subset_left inter_subset_left
    have hle := card_le_card hsu
    have hcard := card_union_of_disjoint hs
    have hids := eq_of_subset_of_card_le hsu (by omega)
    refine ⟨by omega, ?_⟩
    intro x hx
    rw [← hids] at hx
    rcases mem_union.mp hx with hh | hh
    · exact mem_union_left _ (mem_inter.mp hh).2
    · exact mem_union_right _ (mem_inter.mp hh).2
  have hleft {i} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) : row i \ S ⊆ row i ∩ T := by
    intro x hx
    obtain ⟨hxi, hxs⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨hxi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro j hj
    exact (mem_union.mp ((heq hi hm hj).2 hxi)).resolve_right hxs
  have hlarge {i} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) : a ≤ (row i ∩ T).card := by
    have h₁ := card_le_card (hleft hi hm)
    have h₂ := card_sdiff_add_card_inter (row i) S
    have h₃ := (heq hi hm hjD).1
    have h₄ := hsize i hi
    omega
  obtain ⟨x,hx⟩ := hS
  have hxdeg := hcol x
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F.filter fun i => x ∈ row i).card by omega)
  have hm : ¬Disjoint (row i) S := fun hh => disjoint_left.mp hh (mem_filter.mp hi).2 hx
  have hTlow := (hlarge (mem_filter.mp hi).1 hm).trans (card_le_card inter_subset_right)
  have hThi := (card_le_card (hsub hjD)).trans_eq (hsize j₀ hj₀)
  let z := T.card-a
  have hz : T.card = a+z := by dsimp [z]; omega
  have hzc : z ≤ c := by omega
  have hlen : (T ∪ S).card < Fintype.card I := lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨v,hv⟩ : ∃ v, v ∉ T ∪ S := by
    by_contra! hh
    have heqU := eq_univ_of_forall hh
    rw [heqU, card_univ] at hlen
    omega
  have hvT : v ∉ T := fun hh => hv (mem_union_left _ hh)
  have hvS : v ∉ S := fun hh => hv (mem_union_right _ hh)
  have vrows : F.filter (fun j => v ∈ row j) ⊆ D := by
    intro j hj
    obtain ⟨hjF,hvj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hjF, ?_⟩
    by_contra hmeet
    exact hvT (mem_inter.mp (hleft hjF hmeet (mem_sdiff.mpr ⟨hvj,hvS⟩))).2
  have hd : k ≤ D.card+N.card+l := by
    have h₁ := card_le_card vrows
    have h₂ := hcol v
    omega
  have hnear (j) (hj : j ∈ N) : z+1 ≤ (row j ∩ T).card := by
    have hdiff := card_sdiff_add_card_inter (row j₀) T
    rw [inter_eq_right.mpr (hsub hjD)] at hdiff
    have hp := hsize j₀ hj₀
    have hin : row j ∩ row j₀ ⊆ (row j ∩ T) ∪ (row j₀ \ T) := by
      intro x hx
      by_cases hxT : x ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxT⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxT⟩)
    have hle := (hnf j hj j₀ hj₀).trans ((card_le_card hin).trans (card_union_le _ _))
    omega
  have hFD : F.filter (fun j => j ∈ D) = D := by
    ext j
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hj => hDF hj)
  have hflows : F.card*a + D.card*z ≤ ∑ j ∈ F, (row j ∩ T).card := calc
    _ = ∑ j ∈ F, (a+(if j ∈ D then z else 0)) := by
      rw [sum_add_distrib, ← sum_filter, hFD]; simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      split_ifs with hjd
      · rw [inter_eq_right.mpr (hsub hjd),hz]
      · have hmj : ¬ Disjoint (row j) S := fun hdj => hjd (mem_filter.mpr ⟨hj,hdj⟩)
        simpa using hlarge hj hmj
  have hnlow : N.card*(z+1) ≤ ∑ j ∈ N, (row j ∩ T).card := calc
    _ = ∑ _j ∈ N, (z+1) := by simp
    _ ≤ _ := sum_le_sum hnear
  have hbound := (add_le_add hflows hnlow).trans (hbudget T)
  rw [hfc,hz] at hbound
  have hdz := Nat.mul_le_mul_right z hd
  have hlz := Nat.mul_le_mul_left l hzc
  have hlA := Nat.mul_le_mul_right a hL
  have heA := Nat.mul_le_mul_left e (show 1 ≤ a by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left hac hl
  nlinarith only [hbound,hdz,hlz,hlA,heA,hlt,Nat.zero_le N.card]

end TightRows

namespace TightClosure

/-- Even without a component-deletion assumption, (5) and (7) rule out
a single row with deficit at least k - 1. -/
theorem deficit_bound {k f h L e : ℕ} (hk : 3 ≤ k)
    (hf : f = k+L+e) (hfixed : k*(f+h)+h+2*L ≤ k*(2*k-1)) :
    L+2 ≤ k := by
  by_contra! hlarge
  have hL : k ≤ L+1 := by omega
  have hdeg : 2*k-1 ≤ f+h := by omega
  have hmul := Nat.mul_le_mul_left k hdeg
  omega

theorem min_row_size {k s L : ℕ} (hL : L+2 ≤ k) (hs : k ≤ s+L) : 2 ≤ s := by
  omega

/-- A closed balanced bipartite graph whose original rows satisfy the
proved deficit and minimum-degree bounds cannot have an incomplete row. -/
theorem no_incomplete {k j D : ℕ} (hk : 3 ≤ k) (hj : j ≤ k-2)
    (hD : D ≤ k) (hmin : j ≠ 1) (hcost : j*(k+1-j) ≤ D) : j = 0 := by
  by_contra hn
  have hj2 : 2 ≤ j := by omega
  let t := k-1-j
  have he : k = t+j+1 := by dsimp [t]; omega
  have hd : k+1-j = t+2 := by dsimp [t]; omega
  rw [hd] at hcost
  have hm := Nat.mul_le_mul_right t hj2
  nlinarith only [hD, hcost, he, hm, hj2, Nat.zero_le t]

end TightClosure

/-! Weighted double counting of missing full-row incidences. -/
namespace TightWeighted
open Finset

/-- If every missing incidence has row weight strictly larger than its column
multiplicity times its penalty, the total column weight-to-penalty ratio
strictly exceeds the number of full rows. -/
theorem exchange {A S : Type*} (F : Finset A) (H : Finset S)
    (missing : A → S → Prop) [DecidableRel missing] (weight penalty : S → ℚ)
    (hF : F.Nonempty) (hw : ∀ s ∈ H, 0 < weight s) (hp : ∀ s ∈ H, 0 < penalty s)
    (hne : ∀ i ∈ F, (H.filter (missing i)).Nonempty)
    (hstrict : ∀ i ∈ F, ∀ s ∈ H, missing i s →
      penalty s * ((F.filter (fun j => missing j s)).card : ℚ) <
      ∑ t ∈ H.filter (missing i), weight t) :
    (F.card : ℚ) < ∑ s ∈ H, weight s / penalty s := by
  classical
  let D (s : S) : ℚ := (F.filter fun i => missing i s).card
  let W (i : A) : ℚ := ∑ t ∈ H.filter (missing i), weight t
  let part (s : S) := weight s / (penalty s * D s)
  have hloc (i : A) (hi : i ∈ F) : 1 < ∑ s ∈ H.filter (missing i), part s := by
    obtain ⟨s, hs⟩ := hne i hi
    obtain ⟨hsh, hms⟩ := mem_filter.mp hs
    have hdpos (t : S) (ht : missing i t) : 0 < D t := by
      change (0 : ℚ) < ((F.filter fun j => missing j t).card : ℚ)
      exact_mod_cast card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, ht⟩⟩
    have hW : 0 < W i := lt_trans (mul_pos (hp s hsh) (hdpos s hms))
      (hstrict i hi s hsh hms)
    calc
      (1 : ℚ) = W i / W i := (div_self hW.ne').symm
      _ = ∑ t ∈ H.filter (missing i), weight t / W i := by
        rw [← sum_div]
      _ < _ := sum_lt_sum_of_nonempty (hne i hi) (fun t ht => by
        obtain ⟨hth, hm⟩ := mem_filter.mp ht
        exact div_lt_div_of_pos_left (hw t hth)
          (mul_pos (hp t hth) (hdpos t hm)) (hstrict i hi t hth hm))
  calc
    (F.card : ℚ) = ∑ _i ∈ F, (1 : ℚ) := by simp
    _ < ∑ i ∈ F, ∑ s ∈ H.filter (missing i), part s :=
      sum_lt_sum_of_nonempty hF hloc
    _ = ∑ s ∈ H, ∑ i ∈ F.filter (fun j => missing j s), part s := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ ∑ s ∈ H, weight s / penalty s := by
      apply sum_le_sum
      intro s hs
      simp only [sum_const, nsmul_eq_mul]
      change D s * (weight s / (penalty s * D s)) ≤ weight s / penalty s
      by_cases hz : D s = 0
      · simp [hz, le_of_lt (div_pos (hw s hs) (hp s hs))]
      · apply le_of_eq
        field_simp [hz, (hp s hs).ne']

end TightWeighted

/-! Rowwise excess bounds for the weighted exchange in the tight leaf. -/
namespace TightWeighted
open Finset

theorem weighted_impossible {A S : Type*} [DecidableEq A]
    (F : Finset A) (H : Finset S) (missing : A → S → Prop) [DecidableRel missing]
    (w p : S → ℚ) (extra : A → A → ℚ) (base star factor : ℚ)
    (hF : F.Nonempty) (hstar : 0 ≤ star) (hbase : star < base)
    (hw : ∀ s ∈ H, 0 < w s) (hp : ∀ s ∈ H, 0 < p s ∧ p s ≤ star)
    (hratio : ∀ s ∈ H, w s ≤ factor*p s)
    (hcount : factor * H.card ≤ F.card)
    (hnn : ∀ i ∈ F, ∀ j ∈ F.erase i, 0 ≤ extra i j)
    (hpair : ∀ i ∈ F, ∀ s ∈ H, missing i s →
      ∀ j ∈ F.erase i, missing j s → p s ≤ extra i j)
    (hbudget : ∀ i ∈ F, base + ∑ j ∈ F.erase i, extra i j ≤
      ∑ s ∈ H.filter (missing i), w s) : False := by
  classical
  have hn (i) (hi : i ∈ F) : 0 ≤ ∑ j ∈ F.erase i, extra i j :=
    sum_nonneg (hnn i hi)
  have hne (i) (hi : i ∈ F) : (H.filter (missing i)).Nonempty := by
    by_contra h
    have hh := not_nonempty_iff_eq_empty.mp h
    have hb := hbudget i hi
    rw [hh, sum_empty] at hb
    linarith [hn i hi]
  have hs (i) (hi : i ∈ F) (s) (hs : s ∈ H) (hm : missing i s) :
      p s * ((F.filter fun j => missing j s).card : ℚ) <
        ∑ t ∈ H.filter (missing i), w t := by
    let D := F.filter fun j => missing j s
    have hiD : i ∈ D := mem_filter.mpr ⟨hi,hm⟩
    have hsub : D.erase i ⊆ F.erase i := erase_subset_erase _ (filter_subset _ _)
    have hc : ((D.erase i).card : ℚ) + 1 = D.card := by
      exact_mod_cast card_erase_add_one hiD
    have hE : ((D.erase i).card : ℚ) * p s ≤ ∑ j ∈ F.erase i, extra i j := calc
      _ = ∑ _j ∈ D.erase i, p s := by simp
      _ ≤ ∑ j ∈ D.erase i, extra i j := sum_le_sum (fun j hj =>
        hpair i hi s hs hm j (hsub hj) (mem_filter.mp (mem_of_mem_erase hj)).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn i hi j hj)
    change p s * (D.card : ℚ) < _
    rw [← hc]
    nlinarith only [hE, (hp s hs).2, hbase, hbudget i hi]
  have hstrict := exchange F H missing w p hF hw (fun s h => (hp s h).1) hne hs
  have hupper : (∑ s ∈ H, w s / p s) ≤ factor * H.card := calc
    _ ≤ ∑ _s ∈ H, factor := sum_le_sum (fun s h =>
      (div_le_iff₀ (hp s h).1).mpr (hratio s h))
    _ = _ := by simp [mul_comm]
  linarith

end TightWeighted

/-! Parity bounds and the two polynomial signs in the weighted incidence argument. -/
namespace TightArithmetic

/-- Integer form of the even range restriction. -/
theorem even_range {c R l m h e : ℤ} (hc : 3 ≤ c) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hm : m ≤ l)
    (hn : h+2*l+2*m+e ≤ 2*c+R)
    (hb : (c+1)*R+3*c-e ≤ l+c*m) :
    7 ≤ c ∧ 3*R+11 ≤ 2*c := by
  have h15 : 12*c ≤ (c+1)*(2*c-3*R-h)-(c-3)*e := by
    nlinarith [mul_nonneg (show 0 ≤ c-1 by omega) (sub_nonneg.mpr hm),
      mul_nonneg (show 0 ≤ c+1 by omega) (sub_nonneg.mpr hn)]
  have hbase : 12*c ≤ (c+1)*(2*c-3*R) := by
    nlinarith [mul_nonneg (show 0 ≤ c+1 by omega) hh, mul_nonneg (sub_nonneg.mpr hc) he]
  have hc7 : 7 ≤ c := by
    by_contra! h
    have hsmall : c ≤ 6 := by omega
    nlinarith [mul_nonneg (show 0 ≤ c by omega) (sub_nonneg.mpr hsmall),
      mul_nonneg (show 0 ≤ c+1 by omega) (sub_nonneg.mpr hR)]
  refine ⟨hc7, ?_⟩
  by_contra! h
  have hh' : 2*c-3*R ≤ 10 := by omega
  have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ c+1 by omega)
  nlinarith

/-- Integer form of the odd range restriction. -/
theorem odd_range {c R l m h e : ℤ} (hc : 3 ≤ c) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hm : m ≤ l)
    (hn : h+2*l+3*m+e ≤ 2*c+1+R)
    (hb : (c+2)*R+5*c+2-e ≤ h+2*l+c*m) :
    12 ≤ c ∧ 2*R+10 ≤ c := by
  have h18 : 25*c+10 ≤ (c+2)*(2*c+1-4*R)-(c-3)*e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ h+2*(l-m) by omega),
      mul_nonneg (show 0 ≤ c+2 by omega) (sub_nonneg.mpr hn)]
  have hbase : 25*c+10 ≤ (c+2)*(2*c+1-4*R) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) he]
  have hc12 : 12 ≤ c := by
    by_contra! h
    have hsmall : c ≤ 11 := by omega
    nlinarith [mul_nonneg (show 0 ≤ c by omega) (sub_nonneg.mpr hsmall),
      mul_nonneg (show 0 ≤ c+2 by omega) (sub_nonneg.mpr hR)]
  refine ⟨hc12, ?_⟩
  by_contra! h
  have hh' : 2*c+1-4*R ≤ 19 := by omega
  have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ c+2 by omega)
  nlinarith

def evenP (c R : ℚ) := (6*c-8*R-2)*(2*c+(c+2)*R+3)-7*(c+1)*(2*c-2)
def oddP (c R : ℚ) := (10*c-12*R-3)*(4*c+6+(c+3)*R)-11*(c+2)*(2*c-1)

private theorem between {p : ℚ → ℚ} {R U a : ℚ} (h₁ : 1 ≤ R) (h₂ : R ≤ U)
    (ha : 0 ≤ a) (p₁ : 0 < p 1) (p₂ : 0 < p U)
    (ident : (U-1)*p R = (U-R)*p 1 + (R-1)*p U + a*(U-1)*(R-1)*(U-R)) :
    0 < p R := by
  rcases eq_or_lt_of_le h₁ with rfl | hr
  · exact p₁
  have hU : 0 < U-1 := by linarith
  have hpos : 0 < (U-1)*p R := by
    rw [ident]
    have ht := mul_pos (sub_pos.mpr hr) p₂
    have hA := mul_nonneg (sub_nonneg.mpr h₂) p₁.le
    have hB := mul_nonneg (mul_nonneg (mul_nonneg ha hU.le) (sub_nonneg.mpr h₁))
      (sub_nonneg.mpr h₂)
    linarith
  exact (mul_pos_iff_of_pos_left hU).mp hpos

theorem even_positive {c R : ℚ} (hc : 7 ≤ c) (hR : 1 ≤ R) (hb : 3*R+11 ≤ 2*c) :
    0 < evenP c R := by
  let U := (2*c-11)/3
  apply between (U := U) (a := 8*c+16) hR (by dsimp [U]; linarith) (by linarith)
  · rw [show evenP c 1 = 4*(c-3)*(c+3) by unfold evenP; ring]
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  · rw [show evenP c U = 4*(c+5)*(c*c+4*c-47)/9 by unfold evenP U; ring]
    have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ c by linarith)
    have hpoly : 0 < c*c+4*c-47 := by linarith
    positivity
  · unfold evenP U
    ring

theorem odd_positive {c R : ℚ} (hc : 12 ≤ c) (hR : 1 ≤ R) (hb : 2*R+10 ≤ c) :
    0 < oddP c R := by
  let U := (c-10)/2
  apply between (U := U) (a := 12*c+36) hR (by dsimp [U]; linarith) (by linarith)
  · let x := c-12
    have hx : 0 ≤ x := sub_nonneg.mpr hc
    rw [show oddP c 1 = 28*x^2+654*x+3703 by unfold oddP x; ring]
    positivity
  · let x := c-12
    have hx : 0 ≤ x := sub_nonneg.mpr hc
    rw [show oddP c U = (4*x^3+161*x^2+2055*x+7406)/2 by unfold oddP U x; ring]
    positivity
  · unfold oddP U
    ring

/-- The positive polynomial gives the strict lower bound required by the exchange. -/
theorem even_budget {c R C : ℚ} (hc : 7 ≤ c) (hR : 1 ≤ R) (hb : 3*R+11 ≤ 2*c)
    (hC : (c+1)*(4*c+R-1)-(2*c)^2+1
      - 7*(c+1)/(6*c-8*R-2)*(2*c-2) ≤ C) : c-R-3 < C := by
  have hd : 0 < 6*c-8*R-2 := by linarith
  have hpos := even_positive hc hR hb
  unfold evenP at hpos
  have hfrac : 7*(c+1)/(6*c-8*R-2)*(2*c-2) < 2*c+(c+2)*R+3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith only [hpos]
  nlinarith only [hfrac,hC]

theorem odd_budget {c R C : ℚ} (hc : 12 ≤ c) (hR : 1 ≤ R) (hb : 2*R+10 ≤ c)
    (hC : (c+2)*(4*c+R+1)-(2*c+1)^2+1
      - 11*(c+2)/(10*c-12*R-3)*(2*c-1) ≤ C) : c-R-4 < C := by
  have hd : 0 < 10*c-12*R-3 := by linarith
  have hpos := odd_positive hc hR hb
  unfold oddP at hpos
  have hfrac : 11*(c+2)/(10*c-12*R-3)*(2*c-1) < 4*c+6+(c+3)*R := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith only [hpos]
  nlinarith only [hfrac,hC]

end TightArithmetic

/-! Interfaces from row cardinalities and a fixed-row budget to the weighted contradiction. -/
namespace TightBudget
open Finset

/-- Two rows sharing a missing set must overlap in the remaining columns. -/
theorem shared_miss {I : Type*} [Fintype I] [DecidableEq I] (A B S : Finset I)
    (hA : Disjoint A S) (hB : Disjoint B S) :
    A.card+B.card+S.card ≤ Fintype.card I + (A ∩ B).card := by
  have hd : Disjoint (A ∪ B) S := disjoint_union_left.mpr ⟨hA,hB⟩
  have hb := card_le_univ ((A ∪ B) ∪ S)
  rw [card_union_of_disjoint hd] at hb
  have hi := card_union_add_card_inter A B
  omega

/-- Charge a chosen row weight against either an actual intersection or a
missing selected pair. The unretained rows have weight zero in the application. -/
theorem retained_budget {U S : Type*} [DecidableEq U] [DecidableEq S]
    (F : Finset U) (L H : Finset S) (missing : U → S → Prop) [DecidableRel missing]
    (w : S → ℚ) (full : U → U → ℚ) (low : U → S → ℚ) (a near cap : ℚ)
    (hH : H ⊆ L)
    (hnn : ∀ i ∈ F, ∀ s ∈ L, 0 ≤ low i s)
    (hpay : ∀ i ∈ F, ∀ s ∈ L, (s ∉ H ∨ ¬missing i s) → w s ≤ low i s)
    (hcap : ∀ i ∈ F, (∑ j ∈ F.erase i, full i j) + near + (∑ s ∈ L, low i s) ≤ cap)
    (i : U) (hi : i ∈ F) :
    (((F.card : ℚ)-1)*a+near+(∑ s ∈ L, w s)-cap) + (∑ j ∈ F.erase i, (full i j-a)) ≤
      ∑ s ∈ H.filter (missing i), w s := by
  classical
  have hfilter : L.filter (fun s => s ∈ H ∧ missing i s) = H.filter (missing i) := by
    ext s
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hH h.1,h⟩⟩
  have hw : ∑ s ∈ L, w s ≤ ∑ s ∈ L, (low i s + if s ∈ H ∧ missing i s then w s else 0) := by
    apply sum_le_sum
    intro s hs
    split_ifs with h
    · linarith [hnn i hi s hs]
    · simpa using hpay i hi s hs (not_and_or.mp h)
  rw [sum_add_distrib, ← sum_filter, hfilter] at hw
  have hc : ((F.erase i).card : ℚ)+1 = F.card := by exact_mod_cast card_erase_add_one hi
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  nlinarith only [hw,hcap i hi,congrArg (fun x : ℚ => x*a) hc]

theorem even_ceiling {s δ c : ℕ} (hk : s+δ=2*c) (hd : 1 ≤ δ) :
    c+1 ≤ (s+2)/2+δ ∧ 2*((s+2)/2)+δ ≤ 2*c+2 := by omega

theorem odd_ceiling {s δ c : ℕ} (hk : s+δ=2*c+1) (hd : 1 ≤ δ) :
    c+2 ≤ (s+2)/2+δ ∧ 2*((s+2)/2)+δ ≤ 2*c+3 := by omega

/-- Cap the loss of each actual retained or discarded even-parity row. -/
theorem even_loss {c R δ b : ℚ} (keep : Prop) [Decidable keep]
    (hc : 7 ≤ c) (hR : 1 ≤ R) (hr : 3*R+11 ≤ 2*c) (hd : 1 ≤ δ)
    (hlow : c+1-b ≤ δ) (hhigh : 2*b+δ ≤ 2*c+2)
    (hdiscard : ¬keep → 4*(c-R-δ) < b) :
    c+1-(if keep then b else 0) ≤ 7*(c+1)/(6*c-8*R-2)*δ := by
  have hden : 0 < 6*c-8*R-2 := by linarith
  have hrate : 1 ≤ 7*(c+1)/(6*c-8*R-2) := (le_div_iff₀ hden).mpr (by linarith)
  by_cases hh : keep
  · rw [if_pos hh]
    have hm := mul_le_mul_of_nonneg_right hrate (show 0 ≤ δ by linarith)
    linarith
  · rw [if_neg hh, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hden]
    have hb : 6*c-8*R-2 ≤ 7*δ := by linarith [hdiscard hh]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ c+1 by linarith)]

/-- Cap the loss of each actual retained or discarded odd-parity row. -/
theorem odd_loss {c R δ b : ℚ} (keep : Prop) [Decidable keep]
    (hc : 12 ≤ c) (hR : 1 ≤ R) (hr : 2*R+10 ≤ c) (hd : 1 ≤ δ)
    (hlow : c+2-b ≤ δ) (hhigh : 2*b+δ ≤ 2*c+3)
    (hdiscard : ¬keep → 6*(c-R-δ) < b) :
    c+2-(if keep then b else 0) ≤ 11*(c+2)/(10*c-12*R-3)*δ := by
  have hden : 0 < 10*c-12*R-3 := by linarith
  have hrate : 1 ≤ 11*(c+2)/(10*c-12*R-3) := (le_div_iff₀ hden).mpr (by linarith)
  by_cases hh : keep
  · rw [if_pos hh]
    have hm := mul_le_mul_of_nonneg_right hrate (show 0 ≤ δ by linarith)
    linarith
  · rw [if_neg hh, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hden]
    have hb : 10*c-12*R-3 ≤ 11*δ := by linarith [hdiscard hh]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ c+2 by linarith)]

/-- The exact retained-weight baseline bounds the expression in (27). -/
theorem total_loss {S : Type*} (Low : Finset S) (w δ : S → ℚ)
    {a b ρ f h r e k : ℚ}
    (hr : f+h+Low.card=r-1) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hne : a-b ≤ 1) (hrate : 1 ≤ ρ) (hbound : (∑ s ∈ Low, δ s)+e+h ≤ k-2)
    (hloss : ∀ s ∈ Low, a-w s ≤ ρ*δ s) :
    a*(r-2)-k^2+1-ρ*(k-2) ≤ (f-1)*a+h*b+(∑ s ∈ Low, w s)-(k^2-1)-e := by
  have hl := sum_le_sum hloss
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hl
  have hm := mul_le_mul_of_nonneg_right hne hh
  have hrh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ ρ by linarith)
  have heh := mul_le_mul_of_nonneg_right hrate (add_nonneg he hh)
  nlinarith only [hl, hm, hrh, heh, congrArg (fun x : ℚ => x*a) hr]

end TightBudget

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

structure Profile (row : U → Finset I) (k r : ℕ) where
  F : Finset U
  N : Finset U
  Lo : Finset U
  e : ℕ
  L : ℕ
  full : ∀ i, i ∈ F ↔ (row i).card=k+1
  near : ∀ i, i ∈ N ↔ (row i).card=k
  low : ∀ i, i ∈ Lo ↔ (row i).card<k
  counts : F.card+N.card+Lo.card+1=r
  full_count : F.card=k+L+e
  deficit : (∑ i ∈ Lo, (k-(row i).card))=L
  total_deficit : (∑ i, (k+1-(row i).card)) + k+1+e = r
  fixed : ∀ i ∈ F, (∑ j ∈ F.erase i, (row i ∩ row j).card) +
    N.card*(k/2+1) + (∑ j ∈ Lo, (row i ∩ row j).card) + 1 ≤ k*k+e
  full_cover : ∀ x, k ≤ (F.filter fun i => x ∈ row i).card + N.card + Lo.card
  area : ∀ T : Finset I, (∑ i ∈ F, (row i ∩ T).card) +
      (∑ i ∈ N, (row i ∩ T).card) ≤ k*T.card+e

/-- Partition rows by their degree and account for the fixed full-row budget. -/
theorem exists_profile (row : U → Finset I) (k r : ℕ)
    (hI : Fintype.card I=r) (hU : Fintype.card U+1=r)
    (hcol : ∀ x, k ≤ (univ.filter fun i => x ∈ row i).card)
    (hrow : ∀ i, (row i).card ≤ k+1)
    (hnear : ∀ i j, (row i).card=k+1 → (row j).card=k →
      k/2+1 ≤ (row i ∩ row j).card) : Nonempty (Profile row k r) := by
  classical
  let F := univ.filter fun i => (row i).card=k+1
  let N := univ.filter fun i => (row i).card=k
  let Lo := univ.filter fun i => (row i).card<k
  let d (x : I) := (univ.filter fun i => x ∈ row i).card
  let e := ∑ x, (d x-k)
  let L := ∑ i ∈ Lo, (k-(row i).card)
  have hF (i) : i ∈ F ↔ (row i).card=k+1 := by simp [F]
  have hN (i) : i ∈ N ↔ (row i).card=k := by simp [N]
  have hLo (i) : i ∈ Lo ↔ (row i).card<k := by simp [Lo]
  have hpart (g : U → ℕ) :
      (∑ i ∈ F, g i)+(∑ i ∈ N, g i)+(∑ i ∈ Lo, g i)=∑ i, g i := by
    simp only [F,N,Lo,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hh := hrow i
    split_ifs <;> omega
  have hpartc : F.card+N.card+Lo.card=Fintype.card U := by simpa using hpart (fun _ => 1)
  have hcoll (x : I) : k+(d x-k)=d x := by have := hcol x; change k ≤ d x at this; omega
  have hsumcol : ∑ x, d x = r*k+e := by
    calc _ = ∑ x, (k+(d x-k)) := sum_congr rfl (fun x _ => (hcoll x).symm)
         _ = _ := by simp [sum_add_distrib,e,hI]
  have htot : ∑ i, (row i).card = r*k+e := by
    have eq := TightRows.area (univ : Finset U) row (univ : Finset I)
    simpa [d,hsumcol] using eq.trans (show (∑ x, d x)=r*k+e from hsumcol)
  have hlo : (∑ i ∈ Lo, (row i).card)+L=Lo.card*k := calc
    _ = ∑ i ∈ Lo, ((row i).card+(k-(row i).card)) := (sum_add_distrib ..).symm
    _ = ∑ _i ∈ Lo, k := sum_congr rfl (fun i hi => by have := (hLo i).mp hi; omega)
    _ = _ := by simp
  have hsumF : (∑ i ∈ F, (row i).card)=F.card*(k+1) := by
    calc
      _ = ∑ _i ∈ F, (k+1) := sum_congr rfl (fun i hi => (hF i).mp hi)
      _ = _ := by simp
  have hsumN : (∑ i ∈ N, (row i).card)=N.card*k := by
    calc
      _ = ∑ _i ∈ N, k := sum_congr rfl (fun i hi => (hN i).mp hi)
      _ = _ := by simp
  have hdegtot := hpart (fun i => (row i).card)
  rw [hsumF,hsumN,htot] at hdegtot
  have hc : F.card+N.card+Lo.card+1 = r := by omega
  have hfc : F.card=k+L+e := by
    nlinarith only [hlo,hdegtot,congrArg (fun t : ℕ => t*k) hc]
  have hD : (∑ i, (k+1-(row i).card)) + (∑ i, (row i).card) = Fintype.card U*(k+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : U, (k+1) := sum_congr rfl (fun i _ => by have := hrow i; omega)
      _ = _ := by simp
  have ha (T : Finset I) : ∑ i, (row i ∩ T).card ≤ k*T.card+e := by
    rw [TightRows.area]
    change (∑ x ∈ T, d x) ≤ _
    calc
      _ = ∑ x ∈ T, (k+(d x-k)) := sum_congr rfl (fun x _ => (hcoll x).symm)
      _ = T.card*k + ∑ x ∈ T, (d x-k) := by simp [sum_add_distrib]
      _ ≤ _ := by
        rw [mul_comm]
        exact Nat.add_le_add_left (sum_le_univ_sum_of_nonneg (fun x => Nat.zero_le (d x-k))) _
  refine ⟨⟨F,N,Lo,e,L,hF,hN,hLo,hc,hfc,rfl,?_,?_,?_,?_⟩⟩
  · rw [htot] at hD
    nlinarith only [hD,hU,congrArg (fun t : ℕ => t*k) hU]
  · intro i hi
    have ht := ha (row i)
    have eq := hpart (fun j => (row j ∩ row i).card)
    rw [← eq,← add_sum_erase F _ hi] at ht
    have hne : N.card*(k/2+1) ≤ ∑ j ∈ N, (row i ∩ row j).card := calc
      _ = ∑ _j ∈ N, (k/2+1) := by simp
      _ ≤ _ := sum_le_sum (fun j hj => hnear i j ((hF i).mp hi) ((hN j).mp hj))
    simp only [inter_self, inter_comm _ (row i), (hF i).mp hi] at ht
    nlinarith only [ht,hne]
  · intro x
    have hcounts (Z : Finset U) : (∑ i ∈ Z, if x ∈ row i then 1 else 0) =
        (Z.filter fun i => x ∈ row i).card := by rw [← sum_filter]; simp
    have hx := hpart (fun i => if x ∈ row i then 1 else 0)
    simp only [hcounts] at hx
    have hn := card_filter_le N (fun i => x ∈ row i)
    have hl := card_filter_le Lo (fun i => x ∈ row i)
    have hd := hcol x
    omega
  · intro T
    have hh := hpart (fun j => (row j ∩ T).card)
    have hbound := ha T
    omega

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

structure Metrics (P : Profile row k r) : Prop where
  low_count : P.Lo.card ≤ P.L
  row_budget : k*(P.F.card+P.N.card)+P.N.card+2*P.L ≤ k*(2*k-1)
  nonfull : P.N.card+P.Lo.card+2 ≤ k
  low_budget : 0<P.L → P.L+P.e+P.N.card+2 ≤ k
  min_size : ∀ i, 2 ≤ (row i).card

theorem metrics (P : Profile row k r) (hk : 3 ≤ k)
    (hff : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-k/2 ≤ (row i ∩ row j).card) : Metrics P := by
  have hlow : P.Lo.card ≤ P.L := calc
    _ = ∑ _i ∈ P.Lo, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ P.Lo, (k-(row i).card) := sum_le_sum (fun i hi => by have := (P.low i).mp hi; omega)
    _ = _ := P.deficit
  have hf := P.full_count
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
  have hffb : (P.F.erase i).card*(k+1-k/2) ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.F.erase i, (k+1-k/2) := by simp
    _ ≤ _ := sum_le_sum (fun j hj => hff i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  have hx := P.fixed i hi
  have hc := card_erase_add_one hi
  have h2a := Nat.mul_le_mul_left (P.F.erase i).card (show k+2≤2*(k+1-k/2) by omega)
  have h2b := Nat.mul_le_mul_left P.N.card (show k+1≤2*(k/2+1) by omega)
  have hk2 : 2*k-1+1=2*k := by omega
  have h7 : k*(P.F.card+P.N.card)+P.N.card+2*P.L ≤ k*(2*k-1) := by
    nlinarith only [hffb, hx, hf, hc, h2a, h2b, congrArg (fun t : ℕ => k*t) hc,
      congrArg (fun t : ℕ => k*t) hk2, Nat.zero_le (∑ j ∈ P.Lo, (row i ∩ row j).card)]
  have hq : P.N.card+P.Lo.card+2 ≤ k := by
    by_contra! hh
    have hsum : 2*k-1 ≤ P.F.card+P.N.card := by omega
    have hm := Nat.mul_le_mul_left k hsum
    omega
  have hbl (hl : 0<P.L) : P.L+P.e+P.N.card+2 ≤ k := by
    by_contra! hh
    have hsum : 2*k-1 ≤ P.F.card+P.N.card := by omega
    have hm := Nat.mul_le_mul_left k hsum
    omega
  refine ⟨hlow,h7,hq,hbl,?_⟩
  intro j
  by_cases hj : j ∈ P.Lo
  · have hd := single_le_sum (f := fun i => k-(row i).card) (fun i _ => Nat.zero_le _) hj
    rw [P.deficit] at hd
    have hL := TightClosure.deficit_bound hk hf h7
    omega
  · have hh := (P.low j).not.mp hj
    omega

/-- Equations (14) and (17) and the corresponding deficit upper bounds. -/
theorem parity_counts (P : Profile row k r) (c R : ℕ) (hR : r=2*k+R+1)
    (hfull : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-c ≤ (row i ∩ row j).card)
    (hsh : ∀ i ∈ P.F, ∀ j ∈ P.Lo, 2*c ≤ (row j).card+2 → c ≤ (row i ∩ row j).card)
    (hk : 3 ≤ k) (hc : c=k/2)
    (M : Finset U) (hM : M=P.Lo.filter (fun j => (row j).card+2<2*c)) :
    (k=2*c → ((c+1)*R+3*c ≤ P.Lo.card+c*M.card+P.e ∧
        P.N.card+2*P.Lo.card+2*M.card+P.e ≤ 2*c+R)) ∧
    (k=2*c+1 → ((c+2)*R+5*c+2 ≤ P.N.card+2*P.Lo.card+c*M.card+P.e ∧
        P.N.card+2*P.Lo.card+3*M.card+P.e ≤ 2*c+1+R)) := by
  have hf := P.full_count
  have hcounts := P.counts
  have hs : M ⊆ P.Lo := hM ▸ filter_subset _ _
  have hp := card_sdiff_add_card_eq_card hs
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
  have hb := P.fixed i hi
  have hffb : (P.F.erase i).card*(k+1-c) ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.F.erase i, (k+1-c) := by simp
    _ ≤ _ := sum_le_sum (fun j hj => hfull i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  have hshb : (P.Lo \ M).card*c ≤ ∑ j ∈ P.Lo, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.Lo \ M, c := by simp
    _ ≤ ∑ j ∈ P.Lo \ M, (row i ∩ row j).card := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjL,hn⟩ := mem_sdiff.mp hj
      have h : ¬((row j).card+2<2*c) := fun hlt => hn (by rw [hM]; exact mem_filter.mpr ⟨hjL,hlt⟩)
      exact hsh i hi j hjL (le_of_not_gt h)
    _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have he := card_erase_add_one hi
  have hcs : (P.F.erase i).card+P.N.card+(P.Lo \ M).card+M.card+1=2*k+R := by omega
  have hde (v : ℕ) (hd : ∀ j ∈ M, v+1 ≤ k-(row j).card) : P.Lo.card+v*M.card ≤ P.L := by
    have hpart (j : U) (hj : j ∈ P.Lo) : 1+(if j ∈ M then v else 0) ≤ k-(row j).card := by
      split_ifs with h
      · have := hd j h; omega
      · have := (P.low j).mp hj; omega
    have hsum := sum_le_sum hpart
    have hflt : P.Lo.filter (fun j => j ∈ M) = M := by ext j; simp [and_iff_right_of_imp (fun hj => hs hj)]
    rw [sum_add_distrib, ← sum_filter, hflt, P.deficit] at hsum
    simpa [mul_comm] using hsum
  constructor
  · intro hpar
    have hd := hde 2 (fun j hj => by have hj' := (mem_filter.mp (hM ▸ hj)).2; omega)
    have ha : k+1-c=c+1 := by omega
    rw [ha] at hffb
    rw [← hc] at hb
    refine ⟨?_,by omega⟩
    rw [show 2*k+R=4*c+R by omega] at hcs
    rw [show k*k=(2*c)*(2*c) by rw [hpar]] at hb
    have hx := congrArg (fun t : ℕ => c*t) hcs
    nlinarith only [hffb,hshb,hb,hcs,hx,hp,he]
  · intro hpar
    have hd := hde 3 (fun j hj => by have hj' := (mem_filter.mp (hM ▸ hj)).2; omega)
    have ha : k+1-c=c+2 := by omega
    rw [ha] at hffb
    rw [← hc] at hb
    refine ⟨?_,by omega⟩
    rw [show 2*k+R=4*c+2+R by omega] at hcs
    rw [show k*k=(2*c+1)*(2*c+1) by rw [hpar]] at hb
    have hx := congrArg (fun t : ℕ => c*t) hcs
    nlinarith only [hffb,hshb,hb,hcs,hx,hp,he]

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

/-- The uniform contradiction, from the cardinalities of the actual row sets.
Only the one-variable rate estimate and endpoint calculation vary by parity. -/
theorem weighted_finish (P : Profile row k r) (c R a factor cut : ℕ) (ρ : ℚ) (M : Finset U)
    (hk : 3 ≤ k) (hI : Fintype.card I=r) (hr : r=2*k+R+1) (ha : a+c=k+1)
    (hab : a≤k/2+2) (hM : M⊆P.Lo)
    (hff : ∀ i ∈ P.F, ∀ j ∈ P.F, i≠j → a≤(row i ∩ row j).card)
    (hmeet : ∀ i ∈ P.F, ∀ j ∈ P.Lo, ¬Disjoint (row i) (row j) →
      ((row j).card+2)/2 ≤ (row i ∩ row j).card)
    (hsh : ∀ i ∈ P.F, ∀ j ∈ P.Lo, j ∉ M → ¬Disjoint (row i) (row j))
    (hcut : ∀ j ∈ M, cut ≤ k-(row j).card)
    (hbl : P.L+P.e+P.N.card+2 ≤ k) (hcount : factor*M.card ≤ P.F.card)
    (hfact : 0<factor) (hstar : R+cut ≤ c) (hrate : 1≤ρ)
    (hloss : ∀ (s δ : ℕ), s+δ=k → 1≤δ → ∀ (keep : Prop) [Decidable keep],
      (¬keep → (factor : ℚ)*((c:ℚ)-R-δ) < (((s+2)/2 : ℕ) : ℚ)) →
      (a:ℚ) - (if keep then (((s+2)/2 : ℕ):ℚ) else 0) ≤ ρ*δ)
    (hpoly : ∀ C : ℚ, (a:ℚ)*((r:ℚ)-2)-(k:ℚ)^2+1-ρ*((k:ℚ)-2) ≤ C →
      (c:ℚ)-R-cut < C) : False := by
  classical
  let d (s : U) := k-(row s).card
  let w₀ (s : U) : ℚ := (((row s).card+2)/2 : ℕ)
  let p (s : U) : ℚ := (c:ℚ)-R-d s
  let keep (s : U) := s ∉ M ∨ w₀ s ≤ factor*p s
  let H := M.filter fun s => w₀ s ≤ factor*p s
  let w (s : U) : ℚ := if keep s then w₀ s else 0
  let O (i j : U) : ℚ := (row i ∩ row j).card
  let miss (i j : U) := Disjoint (row i) (row j)
  let b : ℚ := (k/2+1 : ℕ)
  let near : ℚ := P.N.card*b
  let cap : ℚ := (k:ℚ)^2-1+P.e
  let C := ((P.F.card:ℚ)-1)*a+near+(∑ s ∈ P.Lo, w s)-cap
  have hff' (i : U) (hi : i ∈ P.F) (j : U) (hj : j ∈ P.F) (hij : i ≠ j) :
      (a:ℚ) ≤ O i j := by dsimp only [O]; exact_mod_cast hff i hi j hj hij
  have hH : H ⊆ M := filter_subset _ _
  have hHL : H ⊆ P.Lo := hH.trans hM
  have hW (s) (hs : s ∈ H) : w s = w₀ s := if_pos (Or.inr (mem_filter.mp hs).2)
  have hw₀ (s) : 0<w₀ s := by
    change (0:ℚ) < (((row s).card+2)/2 : ℕ)
    exact_mod_cast (show 0<((row s).card+2)/2 by omega)
  have hpay (i) (hi : i ∈ P.F) (s) (hs : s ∈ P.Lo) (hh : s ∉ H ∨ ¬miss i s) : w s ≤ O i s := by
    by_cases h : keep s
    · change (if keep s then w₀ s else 0) ≤ _
      rw [if_pos h]
      have hm : ¬miss i s := by
        rcases hh with hn | hn
        · apply hsh i hi s hs
          intro hm
          exact hn (mem_filter.mpr ⟨hm,h.resolve_left (not_not.mpr hm)⟩)
        · exact hn
      dsimp only [w₀,O]
      exact_mod_cast hmeet i hi s hs hm
    · change (if keep s then w₀ s else 0) ≤ _
      rw [if_neg h]; exact Nat.cast_nonneg _
  have hcap (i) (hi : i ∈ P.F) : (∑ j ∈ P.F.erase i, O i j)+near+(∑ j ∈ P.Lo, O i j) ≤ cap := by
    have ht : (∑ j ∈ P.F.erase i, O i j)+near+(∑ j ∈ P.Lo, O i j)+1 ≤
        (k:ℚ)*k+P.e := by
      dsimp [O,near,b]
      exact_mod_cast P.fixed i hi
    dsimp [cap]
    linarith only [ht, show (k:ℚ)^2=k*k by ring]
  have hbas : (a:ℚ)*((r:ℚ)-2)-(k:ℚ)^2+1-ρ*((k:ℚ)-2) ≤ C := by
    have hsums : (∑ s ∈ P.Lo, (d s:ℚ))=P.L := by exact_mod_cast P.deficit
    have hcounts : (P.F.card:ℚ)+P.N.card+P.Lo.card+1=r := by exact_mod_cast P.counts
    have hnt : (a:ℚ) ≤ b+1 := by dsimp [b]; exact_mod_cast hab
    have hbl' : (P.L:ℚ)+P.e+P.N.card+2≤k := by exact_mod_cast hbl
    dsimp only [C,near,cap]
    convert TightBudget.total_loss P.Lo w (fun s => (d s:ℚ))
      (a := (a:ℚ)) (b := b) (ρ := ρ) (f := P.F.card) (h := P.N.card)
      (r := r) (e := P.e) (k := k) (by linarith only [hcounts]) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by linarith only [hnt]) hrate (by rw [hsums]; linarith only [hbl']) ?_ using 1 <;> try ring
    intro s hs
    have hh := (P.low s).mp hs
    have he : (row s).card+d s=k := by dsimp [d]; omega
    have hd : 1≤d s := by dsimp [d]; omega
    exact hloss (row s).card (d s) he hd (keep s) (fun hn =>
      lt_of_not_ge (fun hp => hn (Or.inr hp)))
  have hpbound (s) (hs : s ∈ H) : 0 < p s ∧ p s ≤ (c:ℚ)-R-cut := by
    have hf := (mem_filter.mp hs).2
    have hfac : 0<(factor:ℚ) := by exact_mod_cast hfact
    have hd : (cut:ℚ) ≤ d s := by exact_mod_cast hcut s (hH hs)
    exact ⟨(mul_pos_iff_of_pos_left hfac).mp ((hw₀ s).trans_le hf), by dsimp [p]; linarith⟩
  have hbase := hpoly C hbas
  have hfpos := P.full_count
  apply TightWeighted.weighted_impossible P.F H miss w p (fun i j => O i j-a)
    C ((c:ℚ)-R-cut) factor (card_pos.mp (by omega)) (by
      have hr' : (R:ℚ)+cut≤c := by exact_mod_cast hstar
      linarith only [hr']) hbase
    (fun s hs => hW s hs ▸ hw₀ s) hpbound (fun s hs => hW s hs ▸ (mem_filter.mp hs).2)
  · exact_mod_cast (Nat.mul_le_mul_left factor (card_le_card hH)).trans hcount
  · intro i hi j hj
    exact sub_nonneg.mpr (hff' i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  · intro i hi s hs hm j hj hjm
    have hdis := TightBudget.shared_miss (row i) (row j) (row s) hm hjm
    rw [(P.full i).mp hi, (P.full j).mp (mem_of_mem_erase hj),hI] at hdis
    have hslo := (P.low s).mp (hHL hs)
    have hd : (row s).card+d s=k := by dsimp [d]; omega
    have hnat : a+c ≤ (row i ∩ row j).card + R+d s := by omega
    have hrat : (a:ℚ)+c ≤ O i j + R+d s := by dsimp only [O]; exact_mod_cast hnat
    dsimp only [p]; linarith only [hrat]
  · exact TightBudget.retained_budget P.F P.Lo H miss w O O a near cap hHL
      (fun _ _ _ _ => Nat.cast_nonneg _) hpay hcap

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

theorem independent_bound (P : Profile row k r) (hk : 3≤k) (hI : Fintype.card I=r)
    (hov : ∀ i j, i≠j → (row i).card=k+1 →
      (k≤(row j).card ∨ ¬Disjoint (row i) (row j)) → ((row j).card+2)/2≤(row i ∩ row j).card) :
    r ≤ 2*k+1 := by
  classical
  let c := k/2
  let a := k+1-c
  have hac : a+c=k+1 := by dsimp [a,c]; omega
  have hff (i) (hi : i∈P.F) (j) (hj : j∈P.F) (hne : i≠j) : a≤(row i ∩ row j).card := by
    have hj' := (P.full j).mp hj
    have hh := hov i j hne ((P.full i).mp hi) (Or.inl (by omega))
    dsimp [a,c]; omega
  have hnear (i) (hi : i∈P.N) (j) (hj : j∈P.F) : c+1 ≤ (row i ∩ row j).card := by
    have h₁ := (P.near i).mp hi
    have h₂ := (P.full j).mp hj
    have hn : i≠j := fun he => by subst j; omega
    have hh := hov j i hn.symm h₂ (Or.inl (by omega))
    rw [inter_comm] at hh
    dsimp [c]; omega
  have hmeet (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hm : ¬Disjoint (row i) (row j)) :
      ((row j).card+2)/2 ≤ (row i ∩ row j).card := by
    have h₁ := (P.full i).mp hi
    have h₂ := (P.low j).mp hj
    exact hov i j (fun h => by subst j; omega) h₁ (Or.inr hm)
  have B := metrics P hk hff
  have hl := B.low_count
  have hb := B.row_budget
  have hq := B.nonfull
  have hf := P.full_count
  have hc := P.counts
  by_contra! hlarge
  let R := r-(2*k+1)
  have hR : r=2*k+R+1 := by dsimp [R]; omega
  have hRp : 1≤R := by dsimp [R]; omega
  have hLo : 0<P.Lo.card := by
    by_contra! hzero
    have hn : 2*k-1<P.F.card+P.N.card := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hn (show 0<k by omega)
    omega
  have hbl := B.low_budget (show 0<P.L by omega)
  have hlr : R+2≤P.Lo.card := by omega
  have hk6 : 6≤k := by
    by_contra! h
    have hk5 : k=5 := by omega
    have he : P.e=0 := by omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
    have h7 : 7 ≤ (P.F.erase i).card := by have := card_erase_add_one hi; omega
    have ha : a=4 := by dsimp [a,c]; omega
    have hx : (P.F.erase i).card*4 ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
      _ = ∑ _j ∈ P.F.erase i, 4 := by simp
      _ ≤ _ := sum_le_sum (fun j hj => ha ▸ hff i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
    have hf' := P.fixed i hi
    rw [show k*k=25 by rw [hk5]] at hf'
    omega
  have hc3 : 3≤c := by dsimp [c]; omega
  let M := P.Lo.filter fun j => (row j).card+2<2*c
  have hM : M⊆P.Lo := filter_subset _ _
  have hmcard := card_le_card hM
  have hsh (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hnot : j∉M) : ¬Disjoint (row i) (row j) := by
    have hh : 2*c≤(row j).card+2 := le_of_not_gt (fun hl => hnot (mem_filter.mpr ⟨hj,hl⟩))
    intro hmiss
    have hsj := (P.low j).mp hj
    have hmin := B.min_size j
    obtain ⟨v,hv,hm,hs⟩ := TightRows.missing_low P.F P.N row (row j)
      (a:=a) (c:=c) (k:=k) (l:=P.Lo.card) (L:=P.L) (e:=P.e)
      (by dsimp [a,c]; omega) hLo hl hf (by omega)
      (fun i hi => ((P.full i).mp hi).trans hac.symm) hff hnear P.full_cover P.area
      (by omega) (card_pos.mp (by omega)) ⟨i,hi,hmiss⟩
    have hvt := hmeet v hv j hj hm
    omega
  have hsc (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hs : 2*c≤(row j).card+2) : c≤(row i ∩ row j).card := by
    have hn : j∉M := fun h => (not_lt_of_ge hs) (mem_filter.mp h).2
    have h := hmeet i hi j hj (hsh i hi j hj hn)
    omega
  have H := parity_counts P c R hR hff hsc hk rfl M rfl
  have hdeep (j) (hj : j∈M) : (row j).card+2<2*c := (mem_filter.mp hj).2
  have hdef (v : ℕ) (hd : ∀ j∈M, v ≤ k-(row j).card) : v*M.card ≤ P.L := calc
    _ = ∑ _j ∈ M, v := by simp [mul_comm]
    _ ≤ ∑ j ∈ M, (k-(row j).card) := sum_le_sum hd
    _ ≤ ∑ j ∈ P.Lo, (k-(row j).card) := sum_le_sum_of_subset hM
    _ = _ := P.deficit
  have hRq : (1:ℚ)≤R := by exact_mod_cast hRp
  by_cases heven : k=2*c
  · obtain ⟨hE,hn⟩ := H.1 heven
    have hE' : ((c:ℤ)+1)*R+3*c ≤ P.Lo.card+(c:ℤ)*M.card+P.e := by exact_mod_cast hE
    have ⟨h7,hur⟩ := TightArithmetic.even_range (c:=(c:ℤ)) (R:=(R:ℤ))
      (l:=(P.Lo.card:ℤ)) (m:=(M.card:ℤ)) (h:=(P.N.card:ℤ)) (e:=(P.e:ℤ))
      (by exact_mod_cast hc3) (by exact_mod_cast hRp) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast hmcard) (by exact_mod_cast hn) (by linarith only [hE'])
    have h7q : (7:ℚ)≤c := by exact_mod_cast h7
    have hurq : 3*(R:ℚ)+11 ≤ 2*c := by exact_mod_cast hur
    have hurn : 3*R+11≤2*c := by exact_mod_cast hur
    have hd (j) (hj:j∈M) : 3≤k-(row j).card := by have := hdeep j hj; omega
    have h3m := hdef 3 hd
    have ha : a=c+1 := by omega
    let ρ : ℚ := 7*((c:ℚ)+1)/(6*c-8*R-2)
    apply weighted_finish P c R (c+1) 4 3 ρ M hk hI hR (by omega) (by dsimp [c]; omega)
      hM (fun i hi j hj h => ha ▸ hff i hi j hj h) hmeet hsh hd hbl (by omega)
      (by decide) (by omega)
    · dsimp [ρ]
      exact (le_div_iff₀ (by linarith : 0<6*(c:ℚ)-8*R-2)).mpr (by linarith)
    · intro s δ hsd hδ keep _ hdisc
      have he := TightBudget.even_ceiling (c:=c) (s:=s) (δ:=δ) (hsd.trans heven) hδ
      have hlq : (c:ℚ)+1 ≤ (((s+2)/2 : ℕ):ℚ)+δ := by exact_mod_cast he.1
      push_cast
      exact TightBudget.even_loss keep h7q hRq hurq (by exact_mod_cast hδ)
        (by linarith only [hlq]) (by exact_mod_cast he.2) hdisc
    · intro C hC
      have hkc : (k:ℚ)=2*c := by exact_mod_cast heven
      have hrc : (r:ℚ)=4*c+R+1 := by exact_mod_cast (show r=4*c+R+1 by omega)
      push_cast at hC ⊢
      rw [hkc,hrc] at hC
      apply TightArithmetic.even_budget h7q hRq hurq
      convert hC using 1 <;> dsimp [ρ] <;> ring
  · have hodd : k=2*c+1 := by dsimp [c] at *; omega
    obtain ⟨hO,hn⟩ := H.2 hodd
    have hO' : ((c:ℤ)+2)*R+5*c+2 ≤ P.N.card+2*(P.Lo.card:ℤ)+(c:ℤ)*M.card+P.e := by exact_mod_cast hO
    have ⟨h12,hur⟩ := TightArithmetic.odd_range (c:=(c:ℤ)) (R:=(R:ℤ))
      (l:=(P.Lo.card:ℤ)) (m:=(M.card:ℤ)) (h:=(P.N.card:ℤ)) (e:=(P.e:ℤ))
      (by exact_mod_cast hc3) (by exact_mod_cast hRp) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast hmcard) (by exact_mod_cast hn) (by linarith only [hO'])
    have h12q : (12:ℚ)≤c := by exact_mod_cast h12
    have hurq : 2*(R:ℚ)+10 ≤ c := by exact_mod_cast hur
    have hurn : 2*R+10≤c := by exact_mod_cast hur
    have hd (j) (hj:j∈M) : 4≤k-(row j).card := by have := hdeep j hj; omega
    have h4m := hdef 4 hd
    have ha : a=c+2 := by omega
    let ρ : ℚ := 11*((c:ℚ)+2)/(10*c-12*R-3)
    apply weighted_finish P c R (c+2) 6 4 ρ M hk hI hR (by omega) (by dsimp [c]; omega)
      hM (fun i hi j hj h => ha ▸ hff i hi j hj h) hmeet hsh hd hbl (by omega)
      (by decide) (by omega)
    · dsimp [ρ]
      exact (le_div_iff₀ (by linarith : 0<10*(c:ℚ)-12*R-3)).mpr (by linarith)
    · intro s δ hsd hδ keep _ hdisc
      have he := TightBudget.odd_ceiling (c:=c) (s:=s) (δ:=δ) (hsd.trans hodd) hδ
      have hlq : (c:ℚ)+2 ≤ (((s+2)/2 : ℕ):ℚ)+δ := by exact_mod_cast he.1
      push_cast
      exact TightBudget.odd_loss keep h12q hRq hurq (by exact_mod_cast hδ)
        (by linarith only [hlq]) (by exact_mod_cast he.2) hdisc
    · intro C hC
      have hkc : (k:ℚ)=2*c+1 := by exact_mod_cast hodd
      have hrc : (r:ℚ)=4*c+R+3 := by exact_mod_cast (show r=4*c+R+3 by omega)
      push_cast at hC ⊢
      rw [hkc,hrc] at hC
      apply TightArithmetic.odd_budget h12q hRq hurq
      convert hC using 1 <;> dsimp [ρ] <;> ring

end TightIncidence

namespace TightBipartite
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/- The predecessor construction comes from the parent reduction's proof of
the tight small-independence case. -/
private theorem chain_predecessors (L : List V) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (S : Finset V) (hS : ∀ y ∈ S, y ∈ L ∧ L.head? ≠ some y) :
    ∃ R : Finset V, R.card = S.card ∧
      ∀ x ∈ R, ∃ y ∈ S, G.Adj x y ∧ ∃ P Q : List V, L = P ++ x :: y :: Q := by
  classical
  have hpred (y : S) : ∃ x, ∃ P Q : List V, L = P ++ x :: y.val :: Q := by
    obtain ⟨P, Q, hL⟩ := List.append_of_mem (hS y.val y.property).1
    rcases P.eq_nil_or_concat' with h | ⟨P', x, h⟩
    · exact ((hS y.val y.property).2 (by simp [hL, h])).elim
    · exact ⟨x, P', Q, by simp [hL, h, List.append_assoc]⟩
  choose f P Q h using hpred
  have hindex (y : S) : L.idxOf y.val = L.idxOf (f y) + 1 := by
    have hn' := List.nodup_append.mp (h y ▸ hn : (P y ++ f y :: y.val :: Q y).Nodup)
    have hx : f y ∉ P y := fun hx => hn'.2.2 _ hx _ (by simp) rfl
    have hy : y.val ∉ P y := fun hy => hn'.2.2 _ hy _ (by simp) rfl
    have hxy : y.val ≠ f y := by
      intro e
      exact (List.nodup_cons.mp hn'.2.1).1 (by simp [e])
    rw [h y, List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
    simp [List.idxOf_cons_ne _ hxy.symm]
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hidx : L.idxOf x.val = L.idxOf y.val := by rw [hindex, hindex, hxy]
    have hx := List.getElem?_idxOf (hS x.val x.property).1
    have hy := List.getElem?_idxOf (hS y.val y.property).1
    rw [hidx, hy] at hx
    exact (Option.some.inj hx).symm
  refine ⟨S.attach.image f, by simp [card_image_of_injective _ hfi], ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hx
  have hc' : (P y ++ f y :: y.val :: Q y).IsChain G.Adj := h y ▸ hc
  exact ⟨y.val, y.property, List.isChain_cons_cons.mp hc'.right_of_append |>.1, P y, Q y, h y⟩
variable [Fintype V] [DecidableRel G.Adj]

/-- Close an original spanning path when its opposite endpoints satisfy
the bipartite degree-sum threshold. -/
theorem close_path (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hsize : 3 ≤ Fintype.card V) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hsum : A.card < (G.neighborFinset a).card + (G.neighborFinset b).card)
    (p : G.Walk a b) (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  classical
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have hdS : p.support.head? = some a := by rw [List.head?_eq_some_head p.support_ne_nil]; simp
  have hdT : p.support.getLast? = some b := by rw [List.getLast?_eq_some_getLast p.support_ne_nil]; simp
  obtain ⟨R,hR,hpred⟩ := chain_predecessors p.support hp.isPath.support_nodup
    p.isChain_adj_support S (fun y hy => ⟨hp.mem_support y, fun h =>
      ((G.mem_neighborFinset a y).mp hy).ne (Option.some.inj (hdS.symm.trans h))⟩)
  have hRA : R ⊆ A := by
    intro x hx
    obtain ⟨y,hy,hxy,_⟩ := hpred x hx
    exact hAB.symm.mem_of_mem_adj (hAB.mem_of_mem_adj ha ((G.mem_neighborFinset a y).mp hy)) hxy.symm
  have hTA : T ⊆ A := fun x hx => hAB.symm.mem_of_mem_adj hb ((G.mem_neighborFinset b x).mp hx)
  have hint : ¬Disjoint R T := by
    intro hh
    have hc := card_le_card (union_subset hRA hTA)
    rw [card_union_of_disjoint hh, hR] at hc
    exact (not_lt_of_ge hc) hsum
  obtain ⟨x,hxR,hxT⟩ := not_disjoint_iff.mp hint
  obtain ⟨y,hyS,hxy,P,Q,hsplit⟩ := hpred x hxR
  let U := P ++ [x]
  let W := y :: Q
  have hs : p.support = U ++ W := by simpa [U,W] using hsplit
  have hUne : U ≠ [] := by simp [U]
  have hWne : W ≠ [] := by simp [W]
  rw [hs, List.head?_append_of_ne_nil _ hUne] at hdS
  rw [hs, List.getLast?_append_of_ne_nil _ hWne] at hdT
  have hc : (U ++ W).IsChain G.Adj := hs ▸ p.isChain_adj_support
  have hwc : W.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hc.right_of_append.imp fun _ _ h => h.symm)
  let M := U ++ W.reverse
  have hm : M.IsChain G.Adj := by
    apply hc.left_of_append.append hwc
    intro z hz v hv
    have hz' : x = z := by simpa [U] using hz
    have hv' : b = v := by simpa [List.head?_reverse, hdT] using hv
    rw [← hz',← hv']
    exact ((G.mem_neighborFinset b x).mp hxT).symm
  have hper : M.Perm p.support := hs ▸ (List.reverse_perm W).append_left U
  have hmne : M ≠ [] := by simp [M,U]
  have hmh : M.head hmne = a := by
    have h : M.head? = some a := (List.head?_append_of_ne_nil _ hUne).trans hdS
    exact Option.some.inj ((List.head?_eq_some_head hmne).symm.trans h)
  have hme : M.getLast hmne = y := by
    have h : M.getLast? = some y := by simp [M,W]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hmne).symm.trans h)
  let w := Walk.ofSupport M hmne hm
  have hws : w.support=M := Walk.support_ofSupport _ _
  have hwn : w.IsPath := Walk.IsPath.mk' (hws.symm ▸ hper.nodup_iff.mpr hp.isPath.support_nodup)
  have hwh : w.IsHamiltonian := hwn.isHamiltonian_of_mem (fun z => hws.symm ▸ hper.mem_iff.mpr (hp.mem_support z))
  have hclose : G.Adj (M.getLast hmne) (M.head hmne) := by
    rw [hme,hmh]
    exact ((G.mem_neighborFinset a y).mp hyS).symm
  intro _
  refine ⟨_, Walk.cons hclose w, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · refine (Walk.cons_isCycle_iff w hclose).mpr ⟨hwn,fun he => ?_⟩
    have hl := hwn.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    have hn := hwh.length_eq
    omega
  · rw [Walk.length_cons,hwh.length_eq]
    omega


open scoped Sym2 in
/-- Reverse a single bipartite closure addition, expressed by containment
of every edge of the larger graph except the specified pair. -/
theorem undo_edge (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hsize : 3 ≤ Fintype.card V) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hsum : A.card < (G.neighborFinset a).card + (G.neighborFinset b).card)
    {H : SimpleGraph V} (hold : ∀ e ∈ H.edgeSet, e ≠ s(a,b) → e ∈ G.edgeSet)
    (hH : H.IsHamiltonian) : G.IsHamiltonian := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,hp⟩ := hH.exists_isHamiltonianCycle a
  have use_first (w : H.Walk a a) (hw : w.IsHamiltonianCycle) (hsnd : w.snd = b) :
      G.IsHamiltonian := by
    have hnd : (s(a,w.snd)::w.tail.edges).Nodup := by
      rw [← Walk.edges_cons (w.adj_snd hw.not_nil) w.tail, Walk.cons_tail_eq _ hw.not_nil]
      exact hw.isCycle.isTrail.edges_nodup
    have hkeep (e) (he : e ∈ w.tail.reverse.edges) : e ∈ G.edgeSet := by
      have he' : e ∈ w.tail.edges := by simpa using he
      apply hold e (w.tail.edges_subset_edgeSet he')
      rintro rfl
      exact (List.nodup_cons.mp hnd).1 (hsnd.symm ▸ he')
    let t := w.tail.reverse.transfer G hkeep
    have ht : t.IsHamiltonian := by
      intro x
      change (w.tail.reverse.transfer G hkeep).support.count x = 1
      rw [Walk.support_transfer, Walk.support_reverse, List.count_reverse]
      exact hw.isHamiltonian_tail x
    exact close_path (a := a) (b := w.snd) A B hAB hsize ha (by simpa only [hsnd] using hb)
      (hsnd.symm ▸ hsum) t ht
  by_cases hmem : s(a,b) ∈ p.edges
  · have hn : b ∈ p.toSubgraph.neighborSet a := Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
    rw [hp.isCycle.neighborSet_toSubgraph_endpoint] at hn
    rcases (show b=p.snd ∨ b=p.penultimate from hn) with hs | hs
    · exact use_first p hp hs.symm
    · apply use_first p.reverse (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hp.isCycle.reverse, by simpa using hp.length_eq⟩)
      simpa using hs.symm
  · have hedge (e) (he : e ∈ p.edges) : e ∈ G.edgeSet :=
      hold e (p.edges_subset_edgeSet he) (fun h => hmem (h ▸ he))
    intro _
    refine ⟨a,p.transfer G hedge,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
    · exact hp.isCycle.transfer hedge
    · simpa using hp.length_eq

end TightBipartite

namespace TightMatrix
open SimpleGraph Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def graph (R : X → Finset Y) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x,.inr y | .inr y,.inl x => y ∈ R x
    | _,_ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro v; cases v <;> exact id⟩

def leftSide (X Y : Type*) [Fintype X] : Finset (X ⊕ Y) := univ.map .inl
def rightSide (X Y : Type*) [Fintype Y] : Finset (X ⊕ Y) := univ.map .inr

private theorem bipart (R : X → Finset Y) :
    (graph R).IsBipartiteWith (leftSide X Y : Set (X ⊕ Y)) (rightSide X Y : Set (X ⊕ Y)) := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro (x|y) <;> simp [leftSide,rightSide, Function.Embedding.inl_apply,Function.Embedding.inr_apply]
  · rintro (x|y) (x'|y') <;> simp [graph,leftSide,rightSide,Function.Embedding.inl_apply,Function.Embedding.inr_apply]

def col (R : X → Finset Y) (y : Y) := (univ.filter fun x => y ∈ R x).card

private theorem row_degree (R : X → Finset Y) [DecidableRel (graph R).Adj] (x : X) :
    ((graph R).neighborFinset (.inl x)).card=(R x).card := by
  classical
  have h : (graph R).neighborFinset (.inl x)=(R x).map .inr := by
    ext z; rw [SimpleGraph.mem_neighborFinset]; cases z <;> simp [graph,Function.Embedding.inr_apply]
  rw [h,card_map]

private theorem col_degree (R : X → Finset Y) [DecidableRel (graph R).Adj] (y : Y) :
    ((graph R).neighborFinset (.inr y)).card=col R y := by
  classical
  have h : (graph R).neighborFinset (.inr y)=(univ.filter fun x => y ∈ R x).map .inl := by
    ext z; rw [SimpleGraph.mem_neighborFinset]; cases z <;> simp [graph,Function.Embedding.inl_apply]
  rw [h,card_map]; rfl

private def blocks (e : X ≃ Y) (l : List X) : List (X ⊕ Y) :=
  l.flatMap (fun z => [Sum.inr (e z), Sum.inl z])

private theorem left_blocks (e : X ≃ Y) (l : List X) (x : X) :
    Sum.inl x ∈ blocks e l ↔ x ∈ l := by simp [blocks]

private theorem right_blocks (e : X ≃ Y) (l : List X) (x : X) :
    Sum.inr (e x) ∈ blocks e l ↔ x ∈ l := by simp [blocks,eq_comm]

private theorem nodup_blocks (e : X ≃ Y) {l : List X} (h : l.Nodup) : (blocks e l).Nodup := by
  induction l with
  | nil => simp [blocks]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    change (Sum.inr (e x) :: Sum.inl x :: blocks e l).Nodup
    simp [List.nodup_cons,left_blocks,right_blocks,hx,ih ht]

/-- The explicit alternating cycle of the complete balanced matrix. -/
theorem complete (heq : Fintype.card X=Fintype.card Y) (hsz : 2≤Fintype.card X)
    (R : X → Finset Y) (hfull : ∀ x, R x=univ) : (graph R).IsHamiltonian := by
  classical
  let e := Fintype.equivOfCardEq heq
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card X by omega)
  let l := (univ.erase z).toList
  let M := Sum.inl z :: (blocks e l ++ [Sum.inr (e z)])
  have hchain (a : X) (t : List X) :
      (Sum.inl a :: (blocks e t ++ [Sum.inr (e z)])).IsChain (graph R).Adj := by
    induction t generalizing a with
    | nil => simp [blocks,graph,hfull]
    | cons u t ih =>
      change (Sum.inl a :: Sum.inr (e u) :: Sum.inl u :: (blocks e t ++ [Sum.inr (e z)])).IsChain _
      exact List.isChain_cons_cons.mpr ⟨by simp [graph,hfull],
        List.isChain_cons_cons.mpr ⟨by simp [graph,hfull], ih u⟩⟩
  have hzn : z∉l := by simp [l]
  have hnod : M.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [left_blocks,hzn], List.nodup_append.mpr ⟨nodup_blocks e (nodup_toList _),
      by simp,?_⟩⟩
    intro x hx y hy he
    have hy' : y=Sum.inr (e z) := by simpa using hy
    rw [he,hy'] at hx
    exact hzn ((right_blocks e l z).mp hx)
  have hall (v : X ⊕ Y) : v ∈ M := by
    rcases v with x|y
    · by_cases hx : x=z <;> simp [M,left_blocks,l,hx]
    · obtain ⟨x,rfl⟩ := e.surjective y
      by_cases hx : x=z <;> simp [M,right_blocks,l,hx]
  have hne : M ≠ [] := by simp [M]
  let p := Walk.ofSupport M hne (hchain z l)
  have hp : p.IsHamiltonian := (Walk.IsPath.mk' (by
    simpa only [p,Walk.support_ofSupport] using hnod)).isHamiltonian_of_mem (fun x => by
      simpa only [p,Walk.support_ofSupport] using hall x)
  have hhd : M.head hne=Sum.inl z := by simp [M]
  have htl : M.getLast hne=Sum.inr (e z) := by simp [M]
  apply TightBipartite.close_path (leftSide X Y) (rightSide X Y) (bipart R)
    (by rw [Fintype.card_sum]; omega) (a := M.head hne) (b := M.getLast hne)
    (by rw [hhd]; simp [leftSide,Function.Embedding.inl_apply])
    (by rw [htl]; simp [rightSide,Function.Embedding.inr_apply]) ?_ p hp
  rw [hhd,htl,row_degree,col_degree,hfull]
  simp [leftSide,col,hfull]
  omega

open scoped Sym2 in
/-- Saturate the one-edge rule using a maximal nonhamiltonian supermatrix. -/
theorem of_closed (R : X → Finset Y) (heq : Fintype.card X=Fintype.card Y)
    (hsz : 2≤Fintype.card X)
    (h : ∀ T : X → Finset Y, (∀ i, R i ⊆ T i) →
      (∀ i j, j ∉ T i → (T i).card+col T j ≤ Fintype.card X) →
      ∀ i, T i=univ) : (graph R).IsHamiltonian := by
  classical
  by_contra hn
  let cand := (univ : Finset (X → Finset Y)).filter
    fun T => (∀ i, R i ⊆ T i) ∧ ¬ (graph T).IsHamiltonian
  have hR : R ∈ cand := mem_filter.mpr ⟨mem_univ _, fun _ => Subset.rfl,hn⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image cand (fun T => ∑ x, (T x).card) ⟨R,hR⟩
  obtain ⟨hsup,hbad⟩ := (mem_filter.mp ht).2
  apply hbad (complete heq hsz T (h T hsup ?_))
  intro i j hmiss
  by_contra! hqual
  let T' := Function.update T i (insert j (T i))
  have hplus : ∀ x, T x ⊆ T' x := by
    intro x; by_cases hx : x=i
    · subst x; simpa [T'] using (subset_insert j (T i))
    · simp [T',Function.update_of_ne hx] <;> tauto
  have hg : (graph T').IsHamiltonian := by
    by_contra hh
    have hm := hmax T' (mem_filter.mpr ⟨mem_univ _,fun x => (hsup x).trans (hplus x), hh⟩)
    have hs : ∑ x, (T x).card < ∑ x, (T' x).card := by
      apply sum_lt_sum (fun x _ => card_le_card (hplus x))
      exact ⟨i,mem_univ _,by simp [T',hmiss]⟩
    omega
  apply hbad
  apply TightBipartite.undo_edge (leftSide X Y) (rightSide X Y) (bipart T)
    (by rw [Fintype.card_sum]; omega) (a := Sum.inl i) (b := Sum.inr j)
    (by simp [leftSide,Function.Embedding.inl_apply]) (by simp [rightSide,Function.Embedding.inr_apply])
    (by simpa only [row_degree,col_degree,leftSide,card_map,card_univ] using hqual) ?_ hg
  intro edge
  induction edge using Sym2.inductionOn with
  | _ z v =>
    rcases z with x|y <;> rcases v with x'|y'
    · simp [graph]
    · change y' ∈ T' x → _ → y' ∈ T x
      by_cases hx : x=i
      · subst x
        simp only [T',Function.update_self,mem_insert]
        rintro (rfl|hy) hh
        · exact (hh rfl).elim
        · exact hy
      · simp [T',Function.update_of_ne hx] <;> tauto
    · change y ∈ T' x' → _ → y ∈ T x'
      by_cases hx : x'=i
      · subst x'
        simp only [T',Function.update_self,mem_insert]
        rintro (rfl|hy) hh
        · exact (hh Sym2.eq_swap).elim
        · exact hy
      · simp [T',Function.update_of_ne hx] <;> tauto
    · simp [graph]

end TightMatrix

namespace TightMatrix
open SimpleGraph Finset TightIncidence
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

def augment (row : U → Finset I) : Option U → Finset I
  | none => univ
  | some u => row u

private def someEmb (U : Type*) : U ↪ Option U := ⟨some, fun _ _ => Option.some.inj⟩

private theorem someEmb_apply (u : U) : someEmb U u = some u := rfl

private theorem aug_col (row : U → Finset I) (x : I) :
    col (augment row) x = col row x+1 := by
  classical
  let F := (univ.filter fun i : U => x ∈ row i)
  have he : (univ.filter fun i : Option U => x ∈ augment row i) =
      insert none (F.map (someEmb U)) := by
    ext i
    simp only [F,mem_filter,mem_univ,true_and,mem_insert,mem_map,someEmb_apply]
    cases i <;> simp [augment]
  have hnone : none ∉ F.map (someEmb U) := by simp [someEmb_apply]
  change (univ.filter fun i : Option U => x ∈ augment row i).card = F.card+1
  rw [he,card_insert_of_notMem hnone,card_map]

/-- Fill all rows in any closed supermatrix of the augmented graph. -/
theorem augmented_hamiltonian (row : U → Finset I) (k r : ℕ) (hk : 3≤k)
    (hI : Fintype.card I=r) (hU : Fintype.card U+1=r)
    (P : Profile row k r) (B : Metrics P)
    (hcol : ∀ x, k≤col row x) (hr : r≤2*k+1) :
    (graph (augment row)).IsHamiltonian := by
  classical
  have hf := P.full_count
  have hc := P.counts
  have hkq := B.nonfull
  have hX : Fintype.card (Option U)=r := by simpa using hU
  apply of_closed _ (hX.trans hI.symm) (by omega)
  intro T hsup hclosed
  have hnone : T none=univ := eq_univ_of_forall (fun y => hsup none (mem_univ y))
  have hdcol (x : I) : k+1≤col T x := by
    have hsub : (univ.filter fun i => x ∈ augment row i) ⊆ (univ.filter fun i => x ∈ T i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, hsup i (mem_filter.mp hi).2⟩
    calc
      k+1 ≤ col row x+1 := by have := hcol x; omega
      _ = col (augment row) x := (aug_col row x).symm
      _ ≤ col T x := card_le_card hsub
  have hfull (i) (hi : i ∈ P.F) : T (some i)=univ := by
    apply eq_univ_of_forall
    intro y
    by_contra hy
    have hcl := hclosed (some i) y hy
    have hdeg : (row i).card ≤ (T (some i)).card := card_le_card (hsup (some i))
    have hF := (P.full i).mp hi
    have hdc := hdcol y
    omega
  let J := univ.filter fun i : U => T (some i) ≠ univ
  have hJ (i) : i ∈ J ↔ T (some i) ≠ univ := by simp [J]
  have hsub : J ⊆ univ \ P.F := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (hJ i).mp hi (hfull i hh)⟩
  have hjmax : J.card ≤ k-2 := by
    have hcut := card_sdiff_add_card_eq_card (subset_univ P.F)
    rw [card_univ] at hcut
    have hle := card_le_card hsub
    omega
  have hcover (y : I) : r ≤ col T y + J.card := by
    have hdis : (univ : Finset (Option U)) ⊆
        (univ.filter fun i => y ∈ T i) ∪ J.map (someEmb U) := by
      intro i _
      cases i with
      | none => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hnone.symm ▸ mem_univ y⟩)
      | some i =>
        by_cases h : y ∈ T (some i)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
        · exact mem_union_right _ (mem_map.mpr ⟨i,(hJ i).mpr (fun he => h (he.symm ▸ mem_univ y)),rfl⟩)
    have hc' := (card_le_card hdis).trans (card_union_le _ _)
    rw [card_univ,card_map,hX] at hc'
    exact hc'
  have hsmall (i) (hi : i ∈ J) : (row i).card ≤ J.card := by
    obtain ⟨y,hy⟩ : ∃ y, y ∉ T (some i) := by
      by_contra! hh; exact (hJ i).mp hi (eq_univ_of_forall hh)
    have hcl := hclosed (some i) y hy
    have hcov := hcover y
    have hi' : (row i).card ≤ (T (some i)).card := card_le_card (hsup (some i))
    omega
  have hcost : J.card*(k+1-J.card) ≤ ∑ i, (k+1-(row i).card) := calc
    _ = ∑ _i ∈ J, (k+1-J.card) := by simp
    _ ≤ ∑ i ∈ J, (k+1-(row i).card) := sum_le_sum (fun i hi => by have := hsmall i hi; omega)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h1 : J.card ≠ 1 := by
    intro hh
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
    have hs := hsmall i hi
    have hb := B.min_size i
    omega
  have hD := P.total_deficit
  have hz := TightClosure.no_incomplete hk hjmax (show (∑ i, (k+1-(row i).card)) ≤ k by omega) h1 hcost
  rintro (_|i)
  · exact hnone
  · by_contra hn
    have hpos := card_pos.mpr (show J.Nonempty from ⟨i,(hJ i).mpr hn⟩)
    omega

end TightMatrix

namespace TightMatrix
open SimpleGraph Finset

/-- Remove the dummy vertex from an actual spanning cycle. -/
theorem remove_dummy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (I U : Finset V) (hU : U=Iᶜ) (row : U → Finset I)
    (htouch : ∀ u i, i ∈ row u ↔ G.Adj u.val i.val)
    [Nontrivial (Option U ⊕ I)] (hham : (graph (augment row)).IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let Z := Option U ⊕ I
  let dummy : Z := Sum.inl none
  let K := graph (augment row)
  obtain ⟨p,hp⟩ := hham.exists_isHamiltonianCycle dummy
  let L := p.tail.support.dropLast
  have heq : L ++ [dummy] = p.tail.support := Walk.dropLast_support_concat _
  have hnd : (L ++ [dummy]).Nodup := heq.symm ▸ hp.isHamiltonian_tail.isPath.support_nodup
  have hd : dummy ∉ L := fun hh => (List.nodup_append.mp hnd).2.2 dummy hh dummy (by simp) rfl
  have hn := hnd.of_append_left
  have hch : L.IsChain K.Adj := (show (L ++ [dummy]).IsChain K.Adj from
    heq.symm ▸ p.tail.isChain_adj_support).left_of_append
  have hall (z : Z) (hz : z≠dummy) : z∈L := by
    have hm := hp.isHamiltonian_tail.mem_support z
    rw [← heq, List.mem_append] at hm
    exact hm.resolve_right (by simpa using hz)
  let f : Z → V
    | .inl none => Classical.choice inferInstance
    | .inl (some u) => u.val
    | .inr j => j.val
  have hdis {u : U} {i : I} (eq : u.val=i.val) : False := by
    have hu := (Finset.ext_iff.mp hU u.val).mp u.property
    exact (mem_compl.mp hu) (eq.symm ▸ i.property)
  have hi : (L.map f).Nodup := hn.map_on (by
    rintro (_|j) hx (_|j') hy hh
    · rename_i ox oy
      rcases ox with _|u <;> rcases oy with _|v
      · rfl
      · exact (hd hx).elim
      · exact (hd hy).elim
      · exact congrArg (fun u : U => Sum.inl (some u)) (Subtype.ext hh)
    · rename_i ox
      cases ox with
      | none => exact (hd hx).elim
      | some u => exact (hdis (u:=u) (i:=j') hh).elim
    · rename_i oy
      cases oy with
      | none => exact (hd hy).elim
      | some v => exact (hdis (u:=v) (i:=j) hh.symm).elim
    · exact congrArg Sum.inr (Subtype.ext hh))
  have hMc : (L.map f).IsChain G.Adj := (List.isChain_map f).mpr (hch.imp_of_mem_imp (by
    rintro (_|j) (_|i) hx hy he
    · exact False.elim he
    · rename_i u
      cases u with
      | none => exact (hd hx).elim
      | some u => exact (htouch u i).mp he
    · rename_i u
      cases u with
      | none => exact (hd hy).elim
      | some u => exact ((htouch u j).mp he).symm
    · exact False.elim he))
  have hMm (v : V) : v∈L.map f := by
    by_cases hv : v∈I
    · exact List.mem_map.mpr ⟨Sum.inr ⟨v,hv⟩,hall _ (by simp [dummy]),rfl⟩
    · have hu : v∈U := by simpa [hU] using hv
      exact List.mem_map.mpr ⟨Sum.inl (some ⟨v,hu⟩),hall _ (fun h => Option.some_ne_none _ (Sum.inl.inj h)),rfl⟩
  have hne : L.map f ≠ [] := fun h => by simpa [h] using hMm (Classical.choice inferInstance)
  let q := Walk.ofSupport (L.map f) hne hMc
  have hs : q.support=L.map f := Walk.support_ofSupport _ _
  refine ⟨_,_,q,(Walk.IsPath.mk' (hs.symm ▸ hi)).isHamiltonian_of_mem (fun z => hs.symm ▸ hMm z)⟩

end TightMatrix

namespace TightGraph
open SimpleGraph Finset Graph199
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

/-- Actual neighborhoods of the independent set satisfy the overlap bounds.
The compatibility construction is specialized from the merged separator proof. -/
theorem extract {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (J U : Finset V) [Nontrivial J] (hU : U=Jᶜ)
    (hind : G.IsIndepSet (J : Set V)) (hG : G.Connected)
    (hk : 0<vertexConnectivity G) (ht : largestInducedTreeSize G-2 ≤ vertexConnectivity G) :
    ∃ R : U → Finset J, (∀ u i, i ∈ R u ↔ G.Adj u.val i.val) ∧
      (∀ x, vertexConnectivity G ≤ (univ.filter fun i => x ∈ R i).card) ∧
      (∀ u, (R u).card ≤ vertexConnectivity G+1) ∧
      (∀ u v, u ≠ v → (R u).card=vertexConnectivity G+1 →
        (vertexConnectivity G≤(R v).card ∨ ¬Disjoint (R u) (R v)) →
        ((R v).card+2)/2 ≤ (R u ∩ R v).card) := by
  classical
  let C (i : J) : Set V := {i.val}
  have hCn (i : J) : (C i).Nonempty := ⟨i.val,rfl⟩
  have hCo (i : J) (x : V) (hx : x ∈ C i) : x ∉ U := by
    rw [hU]
    have he : x=i.val := hx
    simpa [he] using i.property
  have hCc (x : V) (hx : x ∉ U) : ∃ i, x ∈ C i := by
    have h : x ∈ J := by simpa [hU] using hx
    exact ⟨⟨x,h⟩,rfl⟩
  have hCs {i j : J} {x y : V} (hij : i ≠ j) (hx : x ∈ C i) (hy : y ∈ C j) :
      x ≠ y ∧ ¬ G.Adj x y := by
    have he : x=i.val := hx
    have he' : y=j.val := hy
    rw [he,he']
    have hne : i.val≠j.val := fun h => hij (Subtype.ext h)
    exact ⟨hne, hind i.property j.property hne⟩
  have hconn (i : J) : (G.induce (C i)).Connected := SimpleGraph.Connected.of_subsingleton
  obtain ⟨R,hR,hcol,hrow,hdist⟩ := separator_incidence_partial U C hCn hCo hCc
    (fun he hx hy => hCs he hx hy) ht
  let Ksep := G.induce (U : Set V)
  let H := separatorCompatibility Ksep R
  have hcompat (u v : U) (huv : u ≠ v) (h : Ksep.Adj u v ∨ (R u ∩ R v).Nonempty) :
      ((R u \ R v) ∪ (R v \ R u)).card ≤ vertexConnectivity G := by
    apply hdist u v huv
    rcases h with h | ⟨i,hi⟩
    · exact Or.inl h
    · obtain ⟨hu,hv⟩ := mem_inter.mp hi
      exact Or.inr ⟨i,hconn i,(hR u i).mp hu,(hR v i).mp hv⟩
  have hlabel (x : V) : ∃ u : U, (x ∈ U → u.val = x) ∧
      (∀ i, x ∈ C i → i ∈ R u) := by
    by_cases hxu : x ∈ U
    · exact ⟨⟨x,hxu⟩,fun _ => rfl,fun i h => (hCo i x h hxu).elim⟩
    · obtain ⟨i,hi⟩ := hCc x hxu
      have hpos := hk.trans_le (hcol i)
      obtain ⟨u,hu⟩ := card_pos.mp hpos
      have hu' := (mem_filter.mp hu).2
      refine ⟨u,fun h => (hxu h).elim,?_⟩
      intro j hj
      have he : i = j := by
        by_contra h
        exact (hCs h hi hj).1 rfl
      exact he ▸ hu'
  choose f hf using hlabel
  have hedge (x y : V) (he : G.Adj x y) :
      Ksep.Adj (f x) (f y) ∨ (R (f x) ∩ R (f y)).Nonempty := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · exact Or.inl (by change G.Adj (f x).val (f y).val; rwa [(hf x).1 hx,(hf y).1 hy])
      · obtain ⟨i,hi⟩ := hCc y hy
        have hm := (hf y).2 i hi
        have hn : i ∈ R (f x) := (hR _ _).mpr ⟨y,hi,by rwa [(hf x).1 hx]⟩
        exact Or.inr ⟨i,mem_inter.mpr ⟨hn,hm⟩⟩
    · obtain ⟨i,hi⟩ := hCc x hx
      have hm := (hf x).2 i hi
      by_cases hy : y ∈ U
      · have hn : i ∈ R (f y) := (hR _ _).mpr ⟨x,hi,by rw [(hf y).1 hy]; exact he.symm⟩
        exact Or.inr ⟨i,mem_inter.mpr ⟨hm,hn⟩⟩
      · obtain ⟨j,hj⟩ := hCc y hy
        have hij : i = j := by
          by_contra hn
          exact (hCs hn hi hj).2 he
        subst j
        exact Or.inr ⟨i,mem_inter.mpr ⟨hm,(hf y).2 i hj⟩⟩
  have hreach (u v : U) : H.Reachable u v := by
    have hf' (x : U) : f x.val = x := Subtype.ext ((hf x.val).1 x.property)
    have hh {x y : V} (h : Relation.ReflTransGen G.Adj x y) :
        H.Reachable (f x) (f y) := by
      induction h with
      | refl => exact Reachable.rfl
      | @tail a b _ hab ih =>
        by_cases he : f a = f b
        · exact he ▸ ih
        · exact ih.trans (show H.Adj (f a) (f b) from ⟨he,hedge a b hab⟩).reachable
    have h := hh ((G.reachable_iff_reflTransGen _ _).mp (hG u.val v.val))
    rwa [hf',hf'] at h
  have hoverlap (a b : U) (ha : (R a).card = vertexConnectivity G + 1)
      (hb : vertexConnectivity G ≤ (R b).card) : (R a ∩ R b).Nonempty := by
    by_contra! hn
    have hdisj : Disjoint (R a) (R b) := disjoint_iff_inter_eq_empty.mpr hn
    have hlarge : 2 * vertexConnectivity G < (R a).card + (R b).card := by omega
    obtain ⟨hne, hnot, hno2⟩ :=
      distant_rows_of_disjoint_large_sets R Ksep _ hcompat hdisj hlarge
    have hdl := connector_dist_ge_three (hreach a b) hne hnot hno2
    obtain ⟨d, center, hde, hf, hl, hstep, hgap⟩ :=
      separator_shortest_connector Ksep R (hreach a b)
    have hd : 3 ≤ d := hde.symm ▸ hdl
    have profile : DistantRowConnector G U C R d center :=
      ⟨hCn, hCo, hCc, @hCs, hconn, hR, hcol, hrow, hcompat, hd,
       hf.symm ▸ ha, hl.symm ▸ hb, hf.symm ▸ hl.symm ▸ hdisj, hstep, hgap⟩
    have ht' := large_tree_of_distant_row_profile profile
    omega
  refine ⟨R,fun u i => ?_,hcol,hrow,?_⟩
  · simpa [C] using hR u i
  · intro u v huv hfull hhigh
    have hn : (R u ∩ R v).Nonempty := by
      rcases hhigh with h | h
      · exact hoverlap u v hfull h
      · exact not_disjoint_iff_nonempty_inter.mp h
    have hb := hcompat u v huv (Or.inr hn)
    have hdis : Disjoint (R u \ R v) (R v \ R u) :=
      disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
    rw [card_union_of_disjoint hdis] at hb
    have h₁ := card_sdiff_add_card_inter (R u) (R v)
    have h₂ := card_sdiff_add_card_inter (R v) (R u)
    rw [inter_comm (R v)] at h₂
    omega

end TightGraph

open SimpleGraph Finset

/-- The tight-order Hamiltonian path in the exact reduction target. -/
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G hG _ hk hr ht _ _ horder _
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  let U : Finset V := Iᶜ
  have hi := hI.card_eq
  have hc : U.card+I.card=Fintype.card V := card_compl_add_card I
  have hU : Fintype.card U+1=G.indepNum := by rw [Fintype.card_coe]; omega
  have hIc : Fintype.card I=G.indepNum := by simpa using hi
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨row,hrow,hcol,hmax,hov⟩ := TightGraph.extract G I U rfl hI.isIndepSet hG (by omega) ht
  obtain ⟨P⟩ := TightIncidence.exists_profile row (vertexConnectivity G) G.indepNum hIc hU hcol hmax
    (fun i j hi hj => by
      have hne : i≠j := fun he => by subst j; omega
      have hb := hov i j hne hi (Or.inl hj.ge)
      omega)
  have hm := TightIncidence.metrics P hk (by
    intro i hi j hj hn
    have hi' := (P.full i).mp hi
    have hj' := (P.full j).mp hj
    have h := hov i j hn hi' (Or.inl (by omega))
    omega)
  have hrange := TightIncidence.independent_bound P hk hIc hov
  have ham := TightMatrix.augmented_hamiltonian row _ _ hk hIc hU P hm hcol hrange
  have : Nontrivial (Option U ⊕ I) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_sum,Fintype.card_option]; omega)
  exact TightMatrix.remove_dummy G I U rfl row hrow ham
