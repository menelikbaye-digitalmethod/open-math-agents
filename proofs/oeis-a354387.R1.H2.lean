import OMAReductions.R_oeis_a354387_R1

/-!
# Enumeration by reversible exterior splitting

Removing the two boundary vertices and joining their upper partners preserves
components. The same contraction applied to the lower template restricts it
to the shifted, smaller template. The unique connected starting row then
determines every subsequent generation.

Source: Roger Ford, OEIS A354387 and A339179.
Credit: @lozeio
-/

namespace OMA.FordDoubled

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

@[simp] private theorem cut_weight (c : Cut) : weight c.child = weight c.parent + 1 := by
  cases c with
  | mk l t r => simp [Cut.child, Cut.parent]; omega

private theorem cut_edges (c : Cut) (o : ℕ) :
    ∃ a b : ℕ, ∃ E : Set (ℕ × ℕ),
      edges c.child o = E ∪ {(o,a), (b,o+2*weight c.parent+1)} ∧
      edges c.parent (o+1) = E ∪ {(a,b)} := by
  rcases c with ⟨l,t,r⟩
  let a := o + 2 * weight l + 1
  let b := a + 2 * t.size + 1
  let E := edges l (o + 1) ∪ topEdges t (a + 1) ∪ edges r (b + 1)
  refine ⟨a,b,E,?_,?_⟩
  · simp only [Cut.child, Cut.parent, edges_cons, edges_append, edges_nil, edges_roots,
      top_fromRoots, size_fromRoots, weight_append, weight_cons, weight_roots, Set.union_empty,
      a,b,E]
    ring_nf
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · simp only [Cut.parent, edges_append, edges_cons, a,b,E]
    ring_nf
    ext z
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
abbrev Template := ℕ → ℕ → Set (ℕ × ℕ)

private theorem twoShort_outer (o k : ℕ) (hk : 2 ≤ k) :
    twoShort o (k+1) = twoShort (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [twoShort, rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem twoShort_support {o k x y : ℕ} (h : (x,y) ∈ twoShort o k) :
    interval o k x ∧ interval o k y := by
  simp only [twoShort, rainbow, Set.mem_ofPred_eq, interval] at *
  omega

private theorem outer_interval (o k : ℕ) :
    interval o (k+1) = fun x => interval (o+1) k x ∨ x=o ∨ x=o+2*k+1 := by
  funext x
  apply propext
  dsimp [interval]
  omega

private theorem cut_connected (T : Template) (c : Cut) (o : ℕ)
    (houter : T o (weight c.parent + 1) =
      T (o+1) (weight c.parent) ∪ {(o,o+2*weight c.parent+1)})
    (hsupp : ∀ x y, (x,y) ∈ T (o+1) (weight c.parent) →
      interval (o+1) (weight c.parent) x ∧ interval (o+1) (weight c.parent) y) :
    connectedWith T c.child o ↔ connectedWith T c.parent (o+1) := by
  obtain ⟨a,b,E,hbig,hsmall⟩ := cut_edges c o
  have hin : (a,b) ∈ edges c.parent (o+1) := by rw [hsmall]; simp
  have hab := edges_support hin
  have supp (x y : ℕ) (h : (x,y) ∈ E ∪ T (o+1) (weight c.parent)) :
      interval (o+1) (weight c.parent) x ∧ interval (o+1) (weight c.parent) y := by
    rcases h with h | h
    · apply edges_support
      rw [hsmall]
      exact Or.inl h
    · exact hsupp x y h
  change Within (interval o (weight c.child)) _ ↔ Within (interval (o+1) (weight c.parent)) _
  rw [cut_weight, outer_interval, hbig, hsmall, houter]
  have hc := contract (interval (o+1) (weight c.parent)) (E ∪ T (o+1) (weight c.parent))
    (L := o) (R := o+2*weight c.parent+1) (by simp [interval])
    (by dsimp [interval]; omega) (by omega) hab.1 hab.2 supp
  have h1 : (E ∪ {(o,a), (b,o+2*weight c.parent+1)}) ∪
      (T (o+1) (weight c.parent) ∪ {(o,o+2*weight c.parent+1)}) =
      (E ∪ T (o+1) (weight c.parent)) ∪ {(o,a), (b,o+2*weight c.parent+1), (o,o+2*weight c.parent+1)} := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h2 : (E ∪ {(a,b)}) ∪ T (o+1) (weight c.parent) = (E ∪ T (o+1) (weight c.parent)) ∪ {(a,b)} := by
    ac_rfl
  rw [h1,h2]
  exact hc

private theorem path_invariant {E : Set (ℕ × ℕ)} (P : ℕ → Prop)
    (hedge : ∀ x y, (x,y) ∈ E → (P x ↔ P y))
    {x y : ℕ} (h : Path E x y) : P x ↔ P y := by
  induction h with
  | rel x y e => exact hedge x y e
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem singleton_disconnected (T : Template) (t : Forest) (o : ℕ) (ht : 1 ≤ t.size)
    (houter : T o (t.size+1) = T (o+1) t.size ∪ {(o,o+2*t.size+1)})
    (hsupp : ∀ x y, (x,y) ∈ T (o+1) t.size → interval (o+1) t.size x ∧ interval (o+1) t.size y) :
    ¬ connectedWith T [t] o := by
  let R := o+2*t.size+1
  let P (x : ℕ) := x = o ∨ x = R
  have hedge (x y : ℕ) (h : (x,y) ∈ edges [t] o ∪ T o (weight [t])) : P x ↔ P y := by
    simp only [weight_cons, weight_nil, Nat.add_zero, houter, edges_cons, edges_nil,
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with (⟨rfl,rfl⟩ | h) | (h | ⟨rfl,rfl⟩)
    · simp [P, R]
    · have := top_support t (o+1) h
      dsimp [P,R]; omega
    · have := hsupp x y h
      dsimp [P,R,interval] at *
      omega
    · simp [P,R]
  intro hconn
  have hp := hconn o (o+1) (by simp [interval]) (by simp [interval]; omega)
  have bad := (path_invariant P hedge hp).mp (Or.inl rfl)
  dsimp [P,R] at bad
  omega
private theorem cut_mem_parent (c : Cut) : c ∈ cuts c.parent := by
  rcases c with ⟨l, t, r⟩
  induction l with
  | nil => simp [cuts, Cut.parent]
  | cons u l ih =>
    change { left := u::l, middle := t, right := r } ∈ cuts (u :: (l ++ t :: r))
    rw [cuts]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨⟨l, t, r⟩, ih, rfl⟩

private theorem parent_of_cut {s : List Forest} {c : Cut} (h : c ∈ cuts s) : c.parent = s := by
  induction s generalizing c with
  | nil => simp [cuts] at h
  | cons t s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      simpa [Cut.parent] using congrArg (List.cons t) (ih hb)

private theorem cut_of_length {s : List Forest} (hs : 2 ≤ s.length) : ∃ c : Cut, c.child = s := by
  cases s with
  | nil => simp at hs
  | cons u rest =>
    have hr : rest ≠ [] := by rintro rfl; simp at hs
    refine ⟨⟨u.roots, fromRoots rest.dropLast, (rest.getLast hr).roots⟩, ?_⟩
    simp [Cut.child, fromRoots_roots, roots_fromRoots]
    exact List.dropLast_concat_getLast hr

private theorem enumerate (T : Template) (rows : ℕ → List (List Forest)) (k₀ : ℕ)
    (hk₀ : 1 ≤ k₀)
    (next : ∀ n, rows (n+1) = (rows n).flatMap fun row => (cuts row).map Cut.child)
    (layer : ∀ o k, k₀ ≤ k → T o (k+1) = T (o+1) k ∪ {(o,o+2*k+1)})
    (supp : ∀ o k x y, (x,y) ∈ T o k → interval o k x ∧ interval o k y)
    (base : ∀ s o, s ∈ rows 0 ↔ weight s = k₀ ∧ connectedWith T s o) :
    ∀ n s o, s ∈ rows n ↔ weight s = n + k₀ ∧ connectedWith T s o := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro s o
    constructor
    · intro h
      rw [next] at h
      obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp h
      obtain ⟨c, hcut, rfl⟩ := List.mem_map.mp hout
      obtain rfl := (parent_of_cut hcut).symm
      obtain ⟨hw, hc⟩ := (ih _ (o+1)).mp hrow
      exact ⟨by rw [cut_weight,hw]; omega,
        (cut_connected T c o (layer o _ (by omega)) (supp _ _)).mpr hc⟩
    · rintro ⟨hw, hc⟩
      have hlen : 2 ≤ s.length := by
        cases s with
        | nil => simp at hw; omega
        | cons t r =>
          cases r with
          | nil =>
            simp only [weight_cons, weight_nil, Nat.add_zero] at hw
            exact False.elim (singleton_disconnected T t o (by omega)
              (layer o _ (by omega)) (supp _ _) hc)
          | cons u r => simp
      obtain ⟨c, rfl⟩ := cut_of_length hlen
      rw [cut_weight] at hw
      have hrow : c.parent ∈ rows n := (ih _ (o+1)).mpr ⟨by omega,
        (cut_connected T c o (layer o _ (by omega)) (supp _ _)).mp hc⟩
      rw [next]
      exact List.mem_flatMap.mpr ⟨c.parent, hrow, List.mem_map.mpr ⟨c, cut_mem_parent c, rfl⟩⟩

private theorem size_zero {t : Forest} (h : t.size = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node t r => simp [size] at h

private theorem size_one {t : Forest} (h : t.size = 1) : t = .node .nil .nil := by
  cases t with
  | nil => simp [size] at h
  | node t r =>
    simp only [size] at h
    rw [size_zero (by omega : t.size = 0), size_zero (by omega : r.size = 0)]

private theorem weight_zero {s : List Forest} (h : weight s = 0) : s = [] := by
  cases s with
  | nil => rfl
  | cons t r => simp at h

private theorem weight_one {s : List Forest} (h : weight s = 1) : s = [.nil] := by
  cases s with
  | nil => simp at h
  | cons t r =>
    rw [weight_cons] at h
    rw [size_zero (by omega : t.size = 0), weight_zero (by omega : weight r = 0)]

private theorem weight_two {s : List Forest} (h : weight s = 2) :
    s = [.nil, .nil] ∨ s = [.node .nil .nil] := by
  cases s with
  | nil => simp at h
  | cons t r =>
    rw [weight_cons] at h
    by_cases h0 : weight r = 0
    · right
      rw [weight_zero h0, size_one (by omega : t.size = 1)]
    · left
      rw [weight_one (by omega : weight r = 1), size_zero (by omega : t.size = 0)]
private theorem nested_connected (o : ℕ) : connectedWith twoShort [.node .nil .nil] o := by
  let E := edges [.node .nil .nil] o ∪ twoShort o (weight [.node .nil .nil])
  have h01 : Path E o (o+1) := .rel _ _ (by
    right; simp [twoShort, weight, size])
  have h12 : Path E (o+1) (o+2) := .rel _ _ (by
    left; simp [edges, fromRoots, topEdges, size])
  have h03 : Path E o (o+3) := .rel _ _ (by
    left; simp [edges, fromRoots, topEdges, size])
  have hs (x : ℕ) (hx : interval o (weight [.node .nil .nil]) x) : Path E o x := by
    simp only [weight_cons, weight_nil, size, interval] at hx
    rcases (by omega : x=o ∨ x=o+1 ∨ x=o+2 ∨ x=o+3) with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact h01
    · exact .trans _ _ _ h01 h12
    · exact h03
  intro x y hx hy
  exact .trans _ _ _ (.symm _ _ (hs x hx)) (hs y hy)

private theorem adjacent_disconnected (o : ℕ) : ¬ connectedWith twoShort [.nil,.nil] o := by
  intro hc
  let P (x : ℕ) := x=o ∨ x=o+1
  have hedge (x y : ℕ) (h : (x,y) ∈ edges [.nil,.nil] o ∪ twoShort o (weight [.nil,.nil])) :
      P x ↔ P y := by
    simp [edges, fromRoots, topEdges, size, weight, twoShort, rainbow] at h
    dsimp [P]
    omega
  have hp := hc o (o+2) (by simp [interval, size]) (by simp [interval,size])
  have hbad := (path_invariant P hedge hp).mp (Or.inl rfl)
  dsimp [P] at hbad
  omega

theorem doubled_enumeration (n : ℕ) (s : List Forest) (o : ℕ) :
    s ∈ doubled n ↔ weight s = n+2 ∧ connectedWith twoShort s o := by
  apply enumerate twoShort doubled 2 (by decide) (fun _ => rfl) twoShort_outer
    (fun _ _ _ _ => twoShort_support) _ n s o
  intro s o
  constructor
  · simp only [doubled, List.mem_singleton]
    rintro rfl
    exact ⟨rfl, nested_connected o⟩
  · rintro ⟨hw,hc⟩
    rcases weight_two hw with rfl | rfl
    · exact False.elim (adjacent_disconnected o hc)
    · simp [doubled]


end OMA.FordDoubled

theorem OMA.solution : OMA.R_oeis_a354387_R1.H2 :=
  fun m s => OMA.FordDoubled.doubled_enumeration m s 0
