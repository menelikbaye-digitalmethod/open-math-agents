import OMAReductions.R_oeis_a354387_R1

/-!
# Ford's arch-counting bijection

Deleting the short upper arch at positions 1 and 2 joins its two lower partners.
The remaining upper and lower matchings rotate together through m+1 positions,
putting the two short lower arches in the center. Reversing the rotation and
reinserting the deleted upper arch gives the inverse.

Source: Roger Ford, OEIS A354387 and A339179.
Credit: @lozeio
-/

namespace OMA.FordBijection

open OMA.S_oeis_a354387 OMA.S_oeis_a354387.Forest

abbrev Within (I : ℕ → Prop) (E : Set (ℕ × ℕ)) : Prop :=
  ∀ x y, I x → I y → Path E x y

private theorem path_map {E F : Set (ℕ × ℕ)} (f : ℕ → ℕ)
    (hedge : ∀ x y, (x,y) ∈ E → Path F (f x) (f y))
    {x y : ℕ} (h : Path E x y) : Path F (f x) (f y) := by
  induction h with
  | rel x y e => exact hedge x y e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Replacing a single edge by a path through two fresh vertices preserves connectivity. -/
theorem contract (I : ℕ → Prop) (E : Set (ℕ × ℕ)) {L R a b : ℕ}
    (hL : ¬ I L) (hR : ¬ I R) (hne : L ≠ R) (ha : I a) (hb : I b)
    (support : ∀ x y, (x,y) ∈ E → I x ∧ I y) :
    Within (fun x => I x ∨ x = L ∨ x = R) (E ∪ {(L,a), (b,R), (L,R)}) ↔
      Within I (E ∪ {(a,b)}) := by
  classical
  let f (x : ℕ) := if x = L then a else if x = R then b else x
  have fi (x : ℕ) (hx : I x) : f x = x := by
    have hxl : x ≠ L := fun h => hL (h ▸ hx)
    have hxr : x ≠ R := fun h => hR (h ▸ hx)
    simp [f, hxl, hxr]
  have fl : f L = a := by simp [f]
  have fr : f R = b := by simp [f, Ne.symm hne]
  let small := E ∪ {(a,b)}
  let large := E ∪ {(L,a), (b,R), (L,R)}
  have la : Path large L a := .rel _ _ (by simp [large])
  have br : Path large b R := .rel _ _ (by simp [large])
  have lr : Path large L R := .rel _ _ (by simp [large])
  have ab : Path small a b := .rel _ _ (by simp [small])
  have lift (x y : ℕ) (he : (x,y) ∈ small) : Path large x y := by
    rcases he with he | he
    · exact .rel _ _ (Or.inl he)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact .trans _ _ _ (.symm _ _ la) (.trans _ _ _ lr (.symm _ _ br))
  have drop (x y : ℕ) (he : (x,y) ∈ large) : Path small (f x) (f y) := by
    simp only [large, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at he
    rcases he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [fi x (support x y he).1, fi y (support x y he).2]
      exact .rel _ _ (Or.inl he)
    · rw [fl, fi _ ha]; exact .refl _
    · rw [fi _ hb, fr]; exact .refl _
    · rw [fl, fr]; exact ab
  have link (x : ℕ) (hx : I x ∨ x = L ∨ x = R) : I (f x) ∧ Path large x (f x) := by
    rcases hx with hx | rfl | rfl
    · rw [fi x hx]; exact ⟨hx, .refl _⟩
    · rw [fl]; exact ⟨ha, la⟩
    · rw [fr]; exact ⟨hb, .symm _ _ br⟩
  constructor
  · intro h x y hx hy
    have hh := path_map f drop (h x y (.inl hx) (.inl hy))
    simpa only [fi x hx, fi y hy] using hh
  · intro h x y hx hy
    have hx' := link x hx
    have hy' := link y hy
    have mid := path_map id lift (h (f x) (f y) hx'.1 hy'.1)
    exact .trans _ _ _ hx'.2 (.trans _ _ _ mid (.symm _ _ hy'.2))

private theorem roots_fromRoots (s : List Forest) : (fromRoots s).roots = s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [fromRoots, roots, ih]

private theorem fromRoots_roots (t : Forest) : fromRoots t.roots = t := by
  induction t with
  | nil => rfl
  | node t r _ ihr => simp [roots, fromRoots, ihr]

@[simp] private theorem weight_nil : weight [] = 0 := rfl
@[simp] private theorem weight_cons (t : Forest) (s : List Forest) :
    weight (t :: s) = t.size + 1 + weight s := rfl

@[simp] private theorem weight_append (s r : List Forest) : weight (s ++ r) = weight s + weight r := by
  simp [weight]

@[simp] private theorem size_fromRoots (s : List Forest) : (fromRoots s).size = weight s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp only [fromRoots, size, ih, weight_cons]; omega

@[simp] private theorem weight_roots (t : Forest) : weight t.roots = t.size := by
  rw [← size_fromRoots, fromRoots_roots]

@[simp] private theorem edges_nil (o : ℕ) : edges [] o = ∅ := rfl
private theorem edges_cons (t : Forest) (s : List Forest) (o : ℕ) :
    edges (t :: s) o =
    {(o, o + 2*t.size + 1)} ∪ topEdges t (o+1) ∪ edges s (o + 2*t.size + 2) := rfl

@[simp] private theorem edges_roots (t : Forest) (o : ℕ) : edges t.roots o = topEdges t o := by
  simp [edges, fromRoots_roots]

@[simp] private theorem top_fromRoots (s : List Forest) (o : ℕ) :
    topEdges (fromRoots s) o = edges s o := rfl

private theorem edges_append (s r : List Forest) (o : ℕ) :
    edges (s ++ r) o = edges s o ∪ edges r (o + 2 * weight s) := by
  induction s generalizing o with
  | nil => simp
  | cons t s ih =>
    simp only [List.cons_append, edges_cons, ih, weight_cons]
    rw [show o + 2*t.size + 2 + 2*weight s = o + 2*(t.size+1+weight s) by ring]
    ac_rfl

private theorem top_support (t : Forest) (o : ℕ) {x y : ℕ} (h : (x,y) ∈ topEdges t o) :
    o ≤ x ∧ x < y ∧ y < o + 2*t.size := by
  induction t generalizing o with
  | nil => simp [topEdges] at h
  | node t r iht ihr =>
    simp only [topEdges, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h
    simp only [size]
    rcases h with (⟨rfl,rfl⟩ | ht) | hr
    · omega
    · have := iht _ ht
      omega
    · have := ihr _ hr
      omega

private theorem edges_support {s : List Forest} {o x y : ℕ} (h : (x,y) ∈ edges s o) :
    interval o (weight s) x ∧ interval o (weight s) y := by
  have hh := top_support (fromRoots s) o h
  rw [size_fromRoots] at hh
  dsimp [interval]
  omega

private theorem rainbow_outer (o k : ℕ) :
    rainbow o (k+1) = rainbow (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem twoShort_outer (o k : ℕ) (hk : 2 ≤ k) :
    twoShort o (k+1) = twoShort (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [twoShort, rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

abbrev Link (E : Set (ℕ × ℕ)) (x y : ℕ) := (x,y) ∈ E ∨ (y,x) ∈ E

abbrev MapsEdges (f : ℕ → ℕ) (E F : Set (ℕ × ℕ)) := ∀ x y, (x,y) ∈ E → Link F (f x) (f y)

private theorem within_surj {I J : ℕ → Prop} {E F : Set (ℕ × ℕ)} (f : ℕ → ℕ)
    (hm : MapsEdges f E F) (hs : ∀ y, J y → ∃ x, I x ∧ f x = y) :
    Within I E → Within J F := by
  intro h x y hx hy
  obtain ⟨a,ha,rfl⟩ := hs x hx
  obtain ⟨b,hb,rfl⟩ := hs y hy
  apply path_map f _ (h a b ha hb)
  intro u v he
  rcases hm u v he with h | h
  · exact .rel _ _ h
  · exact .symm _ _ (.rel _ _ h)

private theorem maps_union {f : ℕ → ℕ} {A B C D : Set (ℕ × ℕ)}
    (h : MapsEdges f A C) (g : MapsEdges f B D) : MapsEdges f (A∪B) (C∪D) := by
  intro x y hxy
  rcases hxy with hxy | hxy
  · rcases h x y hxy with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases g x y hxy with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

def mapEdgeSet (f : ℕ → ℕ) (E : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  (fun p => (f p.1, f p.2)) '' E

@[simp] private theorem mapEdge_union (f : ℕ → ℕ) (A B : Set (ℕ × ℕ)) :
    mapEdgeSet f (A∪B) = mapEdgeSet f A ∪ mapEdgeSet f B := Set.image_union ..

private theorem top_shift (t : Forest) (o d : ℕ) :
    mapEdgeSet (fun x => x+d) (topEdges t o) = topEdges t (o+d) := by
  induction t generalizing o with
  | nil => simp [topEdges, mapEdgeSet]
  | node t r iht ihr =>
    simp only [topEdges, mapEdge_union, iht, ihr]
    simp only [mapEdgeSet, Set.image_singleton]
    ring_nf

private theorem edges_shift (s : List Forest) (o d : ℕ) :
    mapEdgeSet (fun x => x+d) (edges s o) = edges s (o+d) := top_shift _ _ _

def rotL : List Forest → List Forest
  | [] => []
  | u :: r => u.roots ++ [fromRoots r]

def rotR (s : List Forest) : List Forest :=
  if h : s = [] then [] else fromRoots s.dropLast :: (s.getLast h).roots

@[simp] private theorem weight_rotL (s : List Forest) : weight (rotL s) = weight s := by
  cases s <;> simp [rotL] <;> omega

@[simp] private theorem rotR_rotL (s : List Forest) : rotR (rotL s) = s := by
  cases s with
  | nil => simp [rotL,rotR]
  | cons u r => simp [rotL,rotR,fromRoots_roots,roots_fromRoots]

@[simp] private theorem rotL_rotR (s : List Forest) : rotL (rotR s) = s := by
  by_cases h : s = []
  · simp [h,rotL,rotR]
  · simp [rotR,h,rotL,roots_fromRoots,fromRoots_roots]
    exact List.dropLast_concat_getLast h

@[simp] private theorem weight_rotR (s : List Forest) : weight (rotR s) = weight s := by
  exact (weight_rotL (rotR s)).symm.trans (congrArg weight (rotL_rotR s))

def rotPointL (M x : ℕ) : ℕ := if x = 0 then 2*M-1 else x-1
def rotPointR (M x : ℕ) : ℕ := if x + 1 = 2*M then 0 else x+1

private theorem rotPoint_inverses {M : ℕ} (hM : 0 < M) {x : ℕ} (hx : x < 2*M) :
    rotPointL M (rotPointR M x) = x ∧ rotPointR M (rotPointL M x) = x ∧
    rotPointL M x < 2*M ∧ rotPointR M x < 2*M := by
  have e1 : 2*M-1+1=2*M := by omega
  have e2 : 1 ≠ 2*M := by omega
  by_cases h0 : x=0
  · subst x
    simp [rotPointL, rotPointR, e1, e2] <;> omega
  · have e3 : x-1+1 ≠ 2*M := by omega
    by_cases hlast : x+1=2*M
    · simp [rotPointL,rotPointR,h0,hlast,e3,e1] <;> omega
    · simp [rotPointL,rotPointR,h0,hlast,e3,e1] <;> omega

private theorem rotation_decomp (s : List Forest) (hs : s ≠ []) :
    ∃ a : ℕ, ∃ E : Set (ℕ × ℕ),
      a < 2*weight s-1 ∧
      (∀ x y, (x,y) ∈ E → x < 2*weight s-1 ∧ y < 2*weight s-1) ∧
      edges s 0 = mapEdgeSet (fun x => x+1) E ∪ {(0,a+1)} ∧
      edges (rotL s) 0 = E ∪ {(a,2*weight s-1)} := by
  cases s with
  | nil => contradiction
  | cons t r =>
    let a := 2*t.size
    let E := topEdges t 0 ∪ edges r (a+1)
    refine ⟨a,E,?_,?_,?_,?_⟩
    · dsimp [a]; omega
    · intro x y h
      rw [weight_cons]
      rcases h with h | h
      · have := top_support t 0 h
        omega
      · have hh := edges_support h
        dsimp [interval,a] at hh
        omega
    · simp only [E, mapEdge_union, top_shift, top_fromRoots, edges_cons, Nat.zero_add, a]
      ring_nf
      ac_rfl
    · simp only [rotL, edges_append, edges_roots, weight_roots, Nat.zero_add, edges_cons,
        edges_nil, Set.union_empty, top_fromRoots, size_fromRoots, weight_cons,a,E]
      rw [show 2*(t.size+1+weight r)-1 = 2*t.size+2*weight r+1 by omega]
      ac_rfl

private theorem maps_rotation (s : List Forest) (hs : s ≠ []) :
    MapsEdges (rotPointL (weight s)) (edges s 0) (edges (rotL s) 0) ∧
    MapsEdges (rotPointR (weight s)) (edges (rotL s) 0) (edges s 0) := by
  obtain ⟨a,E,ha,hE,hOld,hNew⟩ := rotation_decomp s hs
  rw [hOld,hNew]
  constructor
  · intro x y h
    rcases h with h | h
    · obtain ⟨⟨u,v⟩,h,eq⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      left; left
      simpa [rotPointL] using h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      right; right; simp [rotPointL]
  · intro x y h
    rcases h with h | h
    · have hh := hE x y h
      have hx : x+1 ≠ 2*weight s := by omega
      have hy : y+1 ≠ 2*weight s := by omega
      left; left
      exact ⟨(x,y),h,by simp [rotPointR,hx,hy]⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      right; right
      have h1 : x+1 ≠ 2*weight s := by omega
      have h2 : 2*weight s-1+1 = 2*weight s := by omega
      simp [rotPointR,h1,h2]

abbrev Paired (s l : List Forest) :=
  Within (interval 0 (weight s)) (edges s 0 ∪ edges l 0)

private theorem paired_rotate (s l : List Forest) (hs : 0 < weight s) (hw : weight l = weight s) :
    Paired (rotL s) (rotL l) ↔ Paired s l := by
  have hs' : s ≠ [] := by rintro rfl; simp at hs
  have hl' : l ≠ [] := by rintro rfl; simp at hw; omega
  obtain ⟨sL,sR⟩ := maps_rotation s hs'
  obtain ⟨lL,lR⟩ := maps_rotation l hl'
  rw [hw] at lL lR
  dsimp [Paired]
  rw [weight_rotL]
  constructor
  · apply within_surj _ (maps_union sR lR)
    intro x hx
    have h := rotPoint_inverses (x:=x) hs (by simpa using hx.2)
    exact ⟨rotPointL (weight s) x, ⟨Nat.zero_le _, by simpa using h.2.2.1⟩, h.2.1⟩
  · apply within_surj _ (maps_union sL lL)
    intro x hx
    have h := rotPoint_inverses (x:=x) hs (by simpa using hx.2)
    exact ⟨rotPointR (weight s) x, ⟨Nat.zero_le _, by simpa using h.2.2.2⟩, h.1⟩

private theorem paired_iter (s l : List Forest) (k : ℕ) (hs : 0 < weight s) (hw : weight l = weight s) :
    Paired (rotL^[k] s) (rotL^[k] l) ↔ Paired s l := by
  induction k generalizing s l with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih _ _ (by simpa using hs) (by simpa using hw)).trans (paired_rotate s l hs hw)

def wrap (s : List Forest) : List Forest := [fromRoots s]

def chain : ℕ → List Forest
  | 0 => []
  | n+1 => wrap (chain n)

def shortLower (m : ℕ) : List Forest := wrap^[m] [.nil,.nil]
def preLower (m : ℕ) : List Forest := wrap (chain m ++ [.nil])

@[simp] private theorem weight_wrap (s : List Forest) : weight (wrap s) = weight s + 1 := by
  simp [wrap]

@[simp] private theorem weight_chain (n : ℕ) : weight (chain n) = n := by
  induction n <;> simp [chain, *]

@[simp] private theorem weight_wraps (s : List Forest) (n : ℕ) :
    weight (wrap^[n] s) = weight s + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', weight_wrap, ih]; omega

@[simp] private theorem weight_shortLower (m : ℕ) : weight (shortLower m) = m+2 := by
  simp [shortLower, size]; omega

@[simp] private theorem weight_preLower (m : ℕ) : weight (preLower m) = m+2 := by
  simp [preLower, size]

private theorem edges_wrap (s : List Forest) (o : ℕ) :
    edges (wrap s) o = {(o,o+2*weight s+1)} ∪ edges s (o+1) := by
  simp [wrap,edges_cons]

private theorem edges_chain (m o : ℕ) : edges (chain m) o = rainbow o m := by
  induction m generalizing o with
  | zero =>
    ext ⟨x,y⟩
    simp [chain,rainbow]
    omega
  | succ m ih =>
    rw [chain,edges_wrap,weight_chain,ih,rainbow_outer]
    exact Set.union_comm _ _

private theorem edges_shortLower (m o : ℕ) : edges (shortLower m) o = twoShort o (m+2) := by
  induction m generalizing o with
  | zero =>
    ext ⟨x,y⟩
    simp [shortLower,edges,fromRoots,topEdges,size,twoShort,rainbow]
    omega
  | succ m ih =>
    rw [show shortLower (m+1) = wrap (shortLower m) from Function.iterate_succ_apply' wrap m _]
    change edges (wrap (shortLower m)) o = twoShort o ((m+2)+1)
    rw [edges_wrap, weight_shortLower, ih,twoShort_outer o (m+2) (by omega)]
    exact Set.union_comm _ _

private theorem rotate_chain (k : ℕ) (s : List Forest) :
    rotL^[k] (chain k ++ s) = wrap^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simpa only [chain,wrap,List.singleton_append,rotL,roots_fromRoots] using ih (wrap s)

private theorem rotate_preLower (m : ℕ) : rotL^[m+1] (preLower m) = shortLower m := by
  rw [Function.iterate_succ_apply]
  simpa [preLower,shortLower,wrap,rotL,roots_fromRoots,List.append_assoc,fromRoots] using
    rotate_chain m [.nil,.nil]

private def lowerCore (m : ℕ) : Set (ℕ × ℕ) := {(0,2*m+3)} ∪ rainbow 1 m

private theorem edges_preLower (m : ℕ) :
    edges (preLower m) 0 = lowerCore m ∪ {(2*m+1,2*m+2)} := by
  simp only [preLower,edges_wrap,weight_append,weight_chain,weight_cons,weight_nil,size,
    edges_append,edges_chain,edges_cons,topEdges,edges_nil,Set.union_empty, Nat.zero_add,
    lowerCore]
  ring_nf
  ac_rfl

private theorem insert_form (t : Forest) (r : List Forest) :
    secondShort (.node .nil t :: r) = 1 := by
  rfl

private theorem short_form {s : List Forest} (h : secondShort s = 1) :
    ∃ t r, s = .node .nil t :: r := by
  cases s with
  | nil => simp [secondShort] at h
  | cons u r =>
    cases u with
    | nil => simp [secondShort,roots,firstShort] at h
    | node c t =>
      cases c with
      | nil => exact ⟨t,r,rfl⟩
      | node c d => simp [secondShort,roots,firstShort,rootLeaf] at h

def insertShort : List Forest → List Forest
  | [] => []
  | t::r => .node .nil t :: r

def removeShort : List Forest → List Forest
  | .node .nil t :: r => t::r
  | _ => []

private theorem insert_remove {s : List Forest} (h : secondShort s = 1) :
    insertShort (removeShort s) = s := by
  obtain ⟨t,r,rfl⟩ := short_form h
  rfl

private theorem remove_insert (s : List Forest) : removeShort (insertShort s) = s := by
  cases s <;> rfl

private theorem weight_insert {s : List Forest} (h : s ≠ []) :
    weight (insertShort s) = weight s+1 := by
  cases s <;> simp_all [insertShort,size] <;> omega

/-- Put back positions 1 and 2, leaving the first boundary position fixed. -/
private def gap (x : ℕ) : ℕ := if x = 0 then 0 else x+2
private def ungap (x : ℕ) : ℕ := x-2

@[simp] private theorem ungap_gap (x : ℕ) : ungap (gap x) = x := by
  by_cases h : x = 0 <;> simp [gap,ungap,h]

@[simp] private theorem mapEdge_singleton (f : ℕ → ℕ) (a b : ℕ) :
    mapEdgeSet f {(a,b)} = {(f a,f b)} := Set.image_singleton

private theorem map_gap_pos {E : Set (ℕ × ℕ)}
    (hp : ∀ x y, (x,y) ∈ E → 0 < x ∧ 0 < y) :
    mapEdgeSet gap E = mapEdgeSet (fun x => x+2) E := by
  apply Set.image_congr
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy⟩ := hp x y he
  simp [gap, Nat.ne_of_gt hx, Nat.ne_of_gt hy]

private theorem gap_top (t : Forest) (o : ℕ) (ho : 0 < o) :
    mapEdgeSet gap (topEdges t o) = topEdges t (o+2) := by
  rw [map_gap_pos, top_shift]
  intro x y h
  have := top_support t o h
  omega

private theorem gap_edges (s : List Forest) (o : ℕ) (ho : 0 < o) :
    mapEdgeSet gap (edges s o) = edges s (o+2) := gap_top _ _ ho

private theorem gap_insert (s : List Forest) (hs : s ≠ []) :
    edges (insertShort s) 0 = mapEdgeSet gap (edges s 0) ∪ {(1,2)} := by
  cases s with
  | nil => contradiction
  | cons t r =>
    simp only [insertShort, edges_cons,Nat.zero_add, mapEdge_union, mapEdge_singleton,
      gap_top t 1 (by decide), gap_edges r (2 * size t + 2) (by omega), topEdges, size, Set.union_empty]
    simp only [gap, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte]
    ring_nf
    ac_rfl

private theorem gap_core (m : ℕ) :
    mapEdgeSet gap (lowerCore m) = {(0,2*m+5)} ∪ rainbow 3 m := by
  rw [lowerCore, mapEdge_union, mapEdge_singleton, ← edges_chain m 1, gap_edges _ _ (by decide), edges_chain]
  simp [gap]

private theorem rainbow_expanded (m : ℕ) :
    rainbow 0 (m+3) = mapEdgeSet gap (lowerCore m) ∪ {(1,2*m+4),(2,2*m+3)} := by
  rw [gap_core]
  ext ⟨x,y⟩
  simp only [rainbow,Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem within_map {I : ℕ → Prop} {E : Set (ℕ × ℕ)} (f g : ℕ → ℕ)
    (hgf : Function.LeftInverse g f) :
    Within (fun y => ∃ x, I x ∧ f x = y) (mapEdgeSet f E) ↔ Within I E := by
  constructor
  · apply within_surj g
    · intro a b he
      obtain ⟨⟨x,y⟩,h,eq⟩ := he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      left
      simpa only [hgf x, hgf y] using h
    · intro x hx
      exact ⟨f x, ⟨x,hx,rfl⟩, hgf x⟩
  · apply within_surj f
    · intro a b h
      exact Or.inl ⟨(a,b),h,rfl⟩
    · exact fun _ hy => hy

private theorem within_links {I : ℕ → Prop} {E F : Set (ℕ × ℕ)}
    (h : ∀ x y, Link E x y ↔ Link F x y) : Within I E ↔ Within I F := by
  constructor
  · exact within_surj id (fun x y he => (h x y).mp (Or.inl he)) (fun y hy => ⟨y,hy,rfl⟩)
  · exact within_surj id (fun x y he => (h x y).mpr (Or.inl he)) (fun y hy => ⟨y,hy,rfl⟩)

private theorem gap_image (m y : ℕ) :
    (∃ x, interval 0 (m+2) x ∧ gap x = y) ↔ y=0 ∨ (3 ≤ y ∧ y < 2*m+6) := by
  constructor
  · rintro ⟨x,h,rfl⟩
    dsimp [gap,interval] at *
    split_ifs <;> omega
  · rintro (rfl | ⟨hy1,hy2⟩)
    · exact ⟨0, by simp [interval], by simp [gap]⟩
    · refine ⟨y-2,?_,?_⟩
      · dsimp [interval]; omega
      · dsimp [gap]; split_ifs <;> omega

private theorem surgery (m : ℕ) (s : List Forest) (hw : weight s = m+2) :
    connectedAt (insertShort s) 0 ↔ Paired s (preLower m) := by
  have hs : s ≠ [] := by rintro rfl; simp at hw
  let J := interval 0 (m+2)
  let I : ℕ → Prop := fun y => ∃ x, J x ∧ gap x = y
  let S := edges s 0 ∪ lowerCore m
  let E := mapEdgeSet gap S
  have hI (y : ℕ) : I y ↔ y=0 ∨ (3≤y ∧ y<2*m+6) := gap_image m y
  have hInt : interval 0 (m+3) = (fun y => I y ∨ y=1 ∨ y=2) := by
    funext y
    apply propext
    rw [hI]
    dsimp [interval]; omega
  have hsup (x y : ℕ) (h : (x,y) ∈ E) : I x ∧ I y := by
    obtain ⟨⟨u,v⟩, he, eq⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have huv : J u ∧ J v := by
      rcases he with ht | hl
      · simpa only [hw,J] using edges_support ht
      · have hc : (u,v) ∈ edges (preLower m) 0 := by rw [edges_preLower]; exact Or.inl hl
        simpa only [weight_preLower,J] using edges_support hc
    exact ⟨⟨u,huv.1,rfl⟩,⟨v,huv.2,rfl⟩⟩
  have hc := contract I E (L:=1) (R:=2) (a:=2*m+4) (b:=2*m+3)
    (by rw [hI]; omega) (by rw [hI]; omega) (by decide)
    (by rw [hI]; omega) (by rw [hI]; omega) hsup
  have hold : edges (insertShort s) 0 ∪ rainbow 0 (weight (insertShort s)) =
      E ∪ {(1,2*m+4),(2,2*m+3),(1,2)} := by
    rw [gap_insert _ hs, weight_insert hs, hw, rainbow_expanded]
    dsimp [E,S]; rw [mapEdge_union]
    ext z
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  have hnew : mapEdgeSet gap (edges s 0 ∪ edges (preLower m) 0) = E ∪ {(2*m+3,2*m+4)} := by
    rw [edges_preLower, ← Set.union_assoc, mapEdge_union, mapEdge_singleton]
    simp only [gap, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte]
    rfl
  change Within (interval 0 (weight (insertShort s))) _ ↔ Within (interval 0 (weight s)) _
  rw [hold, weight_insert hs, hw, hInt]
  change _ ↔ Within J _
  rw [← within_map (I:=J) (E:=edges s 0 ∪ edges (preLower m) 0) gap ungap ungap_gap, hnew]
  exact Iff.trans (within_links (by
    intro x y
    simp only [Link,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    tauto)) (hc.trans (within_links (by
      intro x y
      simp only [Link,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq]
      tauto)))

@[simp] private theorem iter_lr (k : ℕ) (s : List Forest) :
    rotL^[k] (rotR^[k] s) = s :=
  Function.LeftInverse.iterate rotL_rotR k s

@[simp] private theorem iter_rl (k : ℕ) (s : List Forest) :
    rotR^[k] (rotL^[k] s) = s :=
  Function.LeftInverse.iterate rotR_rotL k s

@[simp] private theorem weight_rotLs (k : ℕ) (s : List Forest) :
    weight (rotL^[k] s) = weight s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', weight_rotL, ih]

@[simp] private theorem weight_rotRs (k : ℕ) (s : List Forest) :
    weight (rotR^[k] s) = weight s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', weight_rotR, ih]

private theorem moved (m : ℕ) (s : List Forest) (hw : weight s = m+2) :
    connectedAt (insertShort s) 0 ↔ connectedWith twoShort (rotL^[m+1] s) 0 := by
  apply (surgery m s hw).trans
  apply (paired_iter s (preLower m) (m+1) (by omega) (by simpa using hw.symm)).symm.trans
  rw [rotate_preLower]
  unfold Paired connectedWith Within
  rw [edges_shortLower, weight_rotLs, hw]

private theorem inserted_short {s : List Forest} (hs : s ≠ []) :
    secondShort (insertShort s) = 1 := by
  cases s with
  | nil => contradiction
  | cons t r => exact insert_form t r

private theorem removed_weight (m : ℕ) (t : List Forest)
    (hw : weight t = m+3) (hf : secondShort t = 1) :
    weight (removeShort t) = m+2 := by
  obtain ⟨u,r,rfl⟩ := short_form hf
  change weight (u::r) = _
  simp only [weight_cons,size] at *
  omega

/-- Rotate the two short lower arches into position, then insert the short upper arch. -/
theorem ford_bijection (m : ℕ) : Nonempty
    ({s : List Forest // weight s = m+2 ∧ connectedWith twoShort s 0} ≃
     {s : List Forest // weight s = m+3 ∧ connectedAt s 0 ∧ secondShort s = 1}) := by
  refine ⟨{
    toFun := fun a => ⟨insertShort (rotR^[m+1] a.val), ?_⟩
    invFun := fun b => ⟨rotL^[m+1] (removeShort b.val), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · have hw : weight (rotR^[m+1] a.val) = m+2 := by simp [a.property.1]
    have hs : rotR^[m+1] a.val ≠ [] := by
      intro he
      rw [he, weight_nil] at hw
      omega
    refine ⟨by rw [weight_insert hs, hw], (moved m _ hw).mpr ?_, inserted_short hs⟩
    simpa only [iter_lr] using a.property.2
  · have hw := removed_weight m b.val b.property.1 b.property.2.2
    refine ⟨by simpa only [weight_rotLs] using hw, (moved m _ hw).mp ?_⟩
    simpa only [insert_remove b.property.2.2] using b.property.2.1
  · intro a
    apply Subtype.ext
    exact (congrArg (rotL^[m+1]) (remove_insert _)).trans (iter_lr _ _)
  · intro b
    apply Subtype.ext
    exact (congrArg insertShort (iter_rl _ _)).trans (insert_remove b.property.2.2)


end OMA.FordBijection

theorem OMA.solution : OMA.R_oeis_a354387_R1.H3 := OMA.FordBijection.ford_bijection
