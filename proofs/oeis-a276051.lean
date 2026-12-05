import OMAStatements.S_oeis_a276051
import Mathlib

namespace OMA.A276051Proof

open OMA.S_oeis_a276051
open OMA.S_oeis_a276051.Forest

-- =====================================================================
-- Part 1: Forest / List Forest roundtrip, size, weight
-- =====================================================================

private lemma roots_fromRoots : ∀ L : List Forest, (fromRoots L).roots = L
  | [] => rfl
  | t :: r => by simp [fromRoots, roots, roots_fromRoots r]

private lemma fromRoots_roots : ∀ f : Forest, fromRoots f.roots = f
  | .nil => rfl
  | .node t r => by simp [roots, fromRoots, fromRoots_roots r]

private lemma size_fromRoots : ∀ L : List Forest, (fromRoots L).size = weight L
  | [] => rfl
  | t :: r => by
    simp only [fromRoots, Forest.size, weight, List.map_cons, List.sum_cons, size_fromRoots r]
    omega

private lemma weight_roots (f : Forest) : weight f.roots = f.size := by
  rw [← size_fromRoots, fromRoots_roots]

private lemma weight_append (L R : List Forest) : weight (L ++ R) = weight L + weight R := by
  simp [weight, List.map_append, List.sum_append]

private lemma weight_child (c : Cut) : weight c.child = weight c.parent + 1 := by
  simp only [Cut.child, Cut.parent, weight, List.map_cons, List.map_append, List.sum_cons,
    List.sum_append, List.map_nil, List.sum_nil]
  have h1 : (fromRoots c.left).size = weight c.left := size_fromRoots c.left
  have h2 : (fromRoots c.right).size = weight c.right := size_fromRoots c.right
  have h3 : (c.middle.roots.map fun f => f.size + 1).sum = c.middle.size := weight_roots c.middle
  simp only [weight] at h1 h2
  omega

-- =====================================================================
-- Part 2: Injectivity of Cut.child, characterization of cuts, Nodup
-- =====================================================================

private lemma child_injective : Function.Injective Cut.child := by
  intro c₁ c₂ h
  simp only [Cut.child, List.cons.injEq] at h
  rcases h with ⟨hL, hMR⟩
  have hleft : c₁.left = c₂.left := by
    have := congr_arg Forest.roots hL
    simpa [roots_fromRoots] using this
  have hlen : c₁.middle.roots.length = c₂.middle.roots.length := by
    have := congr_arg List.length hMR
    simp at this
    exact this
  have happ := List.append_inj hMR hlen
  have hmid : c₁.middle = c₂.middle := by
    have := congr_arg Forest.fromRoots happ.1
    simpa [fromRoots_roots] using this
  have hright : c₁.right = c₂.right := by
    have hr : fromRoots c₁.right = fromRoots c₂.right := by
      simpa using happ.2
    have := congr_arg Forest.roots hr
    simpa [roots_fromRoots] using this
  cases c₁; cases c₂
  simp_all

private lemma mem_cuts_iff : ∀ (s : List Forest) (c : Cut), c ∈ cuts s ↔ c.parent = s
  | [], c => by
    simp only [cuts, List.not_mem_nil, false_iff, Cut.parent]
    intro h
    have := congr_arg List.length h
    simp at this
  | t :: r, c => by
    simp only [cuts, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨c', hc', rfl⟩)
      · rfl
      · have hp := (mem_cuts_iff r c').mp hc'
        simpa [Cut.parent] using hp
    · intro hp
      cases hL : c.left with
      | nil =>
        left
        simp only [Cut.parent, hL, List.nil_append, List.cons.injEq] at hp
        rcases c with ⟨left, mid, right⟩
        simp only at hL hp
        subst hL; rcases hp with ⟨rfl, rfl⟩; rfl
      | cons a rest =>
        right
        simp only [Cut.parent, hL, List.cons_append, List.cons.injEq] at hp
        rcases hp with ⟨rfl, hrest⟩
        refine ⟨⟨rest, c.middle, c.right⟩, (mem_cuts_iff r _).mpr hrest, ?_⟩
        cases c
        simp only at hL
        subst hL
        rfl

private lemma cuts_nodup : ∀ s : List Forest, (cuts s).Nodup
  | [] => by simp [cuts]
  | t :: r => by
    simp only [cuts, List.nodup_cons, List.mem_map]
    constructor
    · rintro ⟨c, _, hc⟩
      have := congr_arg Cut.left hc
      simp at this
    · refine (cuts_nodup r).map ?_
      intro c₁ c₂ h
      cases c₁; cases c₂
      simp_all

private lemma layouts_nodup : ∀ n : ℕ, (layouts n).Nodup
  | 0 => by simp [layouts]
  | n + 1 => by
    simp only [layouts, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro s _
      exact (cuts_nodup s).map child_injective
    · exact (layouts_nodup n).pairwise_of_forall_ne fun s₁ _ s₂ _ hne => by
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨c₁, hc₁, rfl⟩
        rcases hx₂ with ⟨c₂, hc₂, hEq⟩
        have hce : c₂ = c₁ := child_injective hEq
        subst hce
        have hp₁ := (mem_cuts_iff s₁ c₂).mp hc₁
        have hp₂ := (mem_cuts_iff s₂ c₂).mp hc₂
        exact hne (hp₁.symm.trans hp₂)

-- =====================================================================
-- Part 3: Connectivity equivalence and characterization of layouts
-- =====================================================================

private lemma edges_append : ∀ (L R : List Forest) (o : ℕ),
    edges (L ++ R) o = edges L o ∪ edges R (o + 2 * weight L)
  | [], R, o => by simp [edges, fromRoots, topEdges, weight]
  | t :: r, R, o => by
    simp only [List.cons_append, edges, fromRoots, topEdges, weight, List.map_cons, List.sum_cons]
    have ih := edges_append r R (o + 2 * t.size + 2)
    simp only [edges] at ih
    rw [ih]
    have harith : o + 2 * t.size + 2 + 2 * weight r = o + 2 * (t.size + 1 + (r.map fun f => f.size + 1).sum) := by
      simp only [weight]; omega
    rw [harith]
    ext p; simp only [Set.mem_union]; tauto

private lemma topEdges_bounds : ∀ (f : Forest) (o : ℕ) (p : ℕ × ℕ),
    p ∈ topEdges f o → o ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < o + 2 * f.size
  | .nil, _, _, hp => by simp [topEdges] at hp
  | .node t r, o, p, hp => by
    simp only [topEdges, Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with (rfl | ht) | hr
    · simp only [Forest.size]; omega
    · have h := topEdges_bounds t (o + 1) p ht
      simp only [Forest.size]; omega
    · have h := topEdges_bounds r (o + 2 * t.size + 2) p hr
      simp only [Forest.size]; omega

private lemma edges_bounds (s : List Forest) (o : ℕ) (p : ℕ × ℕ) (hp : p ∈ edges s o) :
    o ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < o + 2 * weight s := by
  have h := topEdges_bounds (fromRoots s) o p hp
  rwa [size_fromRoots] at h

private lemma rainbow_succ (o K : ℕ) :
    rainbow o (K + 1) = {(o, o + 2 * K + 1)} ∪ rainbow (o + 1) K := by
  ext ⟨a, b⟩
  simp only [rainbow, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hb, hsum⟩
    by_cases h0 : a = o
    · left; exact ⟨h0, by omega⟩
    · right; exact ⟨by omega, hab, by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hab, hb, hsum⟩)
    · exact ⟨le_rfl, by omega, by omega, by omega⟩
    · exact ⟨by omega, hab, by omega, by omega⟩

private lemma edges_parent_decomp (c : Cut) (o : ℕ) :
    let u := o + 2 * weight c.left + 1
    let v := u + 2 * c.middle.size + 1
    edges c.parent (o + 1) =
      {(u, v)} ∪ (edges c.left (o + 1) ∪ topEdges c.middle (u + 1) ∪ edges c.right (v + 1)) := by
  dsimp only [Cut.parent]
  rw [edges_append c.left (c.middle :: c.right) (o + 1)]
  have hu : o + 1 + 2 * weight c.left = o + 2 * weight c.left + 1 := by omega
  rw [hu]
  change edges c.left (o + 1) ∪
      ({(o + 2 * weight c.left + 1, o + 2 * weight c.left + 1 + 2 * c.middle.size + 1)} ∪
        topEdges c.middle (o + 2 * weight c.left + 1 + 1) ∪
        edges c.right (o + 2 * weight c.left + 1 + 2 * c.middle.size + 2)) = _
  have hv : o + 2 * weight c.left + 1 + 2 * c.middle.size + 2 =
      o + 2 * weight c.left + 1 + 2 * c.middle.size + 1 + 1 := by omega
  rw [hv]
  ext p
  simp only [Set.mem_union, Set.mem_singleton_iff]
  tauto

private lemma edges_child_decomp (c : Cut) (o : ℕ) :
    let u := o + 2 * weight c.left + 1
    let v := u + 2 * c.middle.size + 1
    let b := o + 2 * weight c.parent + 1
    edges c.child o =
      {(o, u), (v, b)} ∪ (edges c.left (o + 1) ∪ topEdges c.middle (u + 1) ∪ edges c.right (v + 1)) := by
  dsimp only [Cut.child]
  change ({(o, o + 2 * (fromRoots c.left).size + 1)} ∪ topEdges (fromRoots c.left) (o + 1) ∪
      edges (c.middle.roots ++ [fromRoots c.right]) (o + 2 * (fromRoots c.left).size + 2)) = _
  rw [size_fromRoots, edges_append c.middle.roots [fromRoots c.right]]
  have hmr : edges c.middle.roots (o + 2 * weight c.left + 2) =
      topEdges c.middle (o + 2 * weight c.left + 1 + 1) := by
    simp only [edges, fromRoots_roots]
  rw [hmr, weight_roots]
  have hsingle : edges [fromRoots c.right] (o + 2 * weight c.left + 2 + 2 * c.middle.size) =
      {(o + 2 * weight c.left + 1 + 2 * c.middle.size + 1,
        o + 2 * weight c.parent + 1)} ∪
      edges c.right (o + 2 * weight c.left + 1 + 2 * c.middle.size + 1 + 1) := by
    simp only [edges, fromRoots, topEdges, Set.union_empty, size_fromRoots]
    have hwp : weight c.parent = weight c.left + c.middle.size + 1 + weight c.right := by
      simp only [Cut.parent, weight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
    have h1 : o + 2 * weight c.left + 2 + 2 * c.middle.size =
        o + 2 * weight c.left + 1 + 2 * c.middle.size + 1 := by omega
    have h2 : o + 2 * weight c.left + 1 + 2 * c.middle.size + 1 + 2 * weight c.right + 1 =
        o + 2 * weight c.parent + 1 := by omega
    have h3 : o + 2 * weight c.left + 2 + 2 * c.middle.size + 1 =
        o + 2 * weight c.left + 1 + 2 * c.middle.size + 1 + 1 := by omega
    rw [h3, h1, h2]
  rw [hsingle]
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma path_contract (E_inner : Set (ℕ × ℕ)) (o b u v : ℕ)
    (hob : o ≠ b) (huo : u ≠ o) (hub : u ≠ b) (hvo : v ≠ o) (hvb : v ≠ b)
    (hinner : ∀ p ∈ E_inner, p.1 ≠ o ∧ p.1 ≠ b ∧ p.2 ≠ o ∧ p.2 ≠ b) :
    let E_par := {(u, v)} ∪ E_inner
    let E_chi := {(o, u), (v, b), (o, b)} ∪ E_inner
    (∀ x y, Path E_par x y → Path E_chi x y) ∧
    (∀ x y, x ≠ o → x ≠ b → y ≠ o → y ≠ b → Path E_chi x y → Path E_par x y) := by
  intro E_par E_chi
  constructor
  · intro x y h
    induction h with
    | rel a d had =>
      rcases had with hsing | hin
      · rcases Prod.mk.inj (Set.mem_singleton_iff.mp hsing) with ⟨ha, hd⟩
        rw [ha, hd]
        have h1 : OMA.S_oeis_a276051.Path E_chi u o :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel o u (by simp [E_chi]))
        have h2 : OMA.S_oeis_a276051.Path E_chi o b :=
          Relation.EqvGen.rel o b (by simp [E_chi])
        have h3 : OMA.S_oeis_a276051.Path E_chi b v :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel v b (by simp [E_chi]))
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
      · exact Relation.EqvGen.rel a d (Set.mem_union_right _ hin)
    | refl a => exact Relation.EqvGen.refl a
    | symm a d _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a d e _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · let π : ℕ → ℕ := fun z => if z = o then u else if z = b then v else z
    have hπ : ∀ x y, OMA.S_oeis_a276051.Path E_chi x y → OMA.S_oeis_a276051.Path E_par (π x) (π y) := by
      intro x y h
      induction h with
      | rel a d had =>
        rcases had with htri | hin
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htri
          rcases htri with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩
          · rw [ha, hd]; simp only [π, ↓reduceIte, huo, hub]; exact Relation.EqvGen.refl u
          · rw [ha, hd]; simp only [π, hvo, hvb, hob.symm, ↓reduceIte]; exact Relation.EqvGen.refl v
          · rw [ha, hd]; simp only [π, ↓reduceIte, hob.symm]
            exact Relation.EqvGen.rel u v (by simp [E_par])
        · obtain ⟨h1, h2, h3, h4⟩ := hinner (a, d) hin
          simp only [π, h1, h2, h3, h4, ↓reduceIte]
          exact Relation.EqvGen.rel a d (Set.mem_union_right _ hin)
      | refl a => exact Relation.EqvGen.refl _
      | symm a d _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a d e _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    intro x y hxo hxb hyo hyb h
    have := hπ x y h
    simpa [π, hxo, hxb, hyo, hyb] using this

private lemma connectedAt_child_iff (c : Cut) (o : ℕ) :
    connectedAt c.child o ↔ connectedAt c.parent (o + 1) := by
  set K := weight c.parent
  set u := o + 2 * weight c.left + 1
  set v := u + 2 * c.middle.size + 1
  set b := o + 2 * K + 1
  have hK : K = weight c.left + c.middle.size + 1 + weight c.right := by
    simp only [K, Cut.parent, weight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  have hwc : weight c.child = K + 1 := weight_child c
  set E_inner :=
    (edges c.left (o + 1) ∪ topEdges c.middle (u + 1) ∪ edges c.right (v + 1)) ∪ rainbow (o + 1) K
  have hEpar : edges c.parent (o + 1) ∪ rainbow (o + 1) K = {(u, v)} ∪ E_inner := by
    rw [edges_parent_decomp c o]
    ext p; simp only [E_inner, Set.mem_union, Set.mem_singleton_iff]; tauto
  have hEchi : edges c.child o ∪ rainbow o (weight c.child) = {(o, u), (v, b), (o, b)} ∪ E_inner := by
    rw [hwc, edges_child_decomp c o, rainbow_succ o K]
    ext p; simp only [E_inner, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hinner_bounds : ∀ p ∈ E_inner, p.1 ≠ o ∧ p.1 ≠ b ∧ p.2 ≠ o ∧ p.2 ≠ b := by
    intro p hp
    rcases hp with ((hL | hM) | hR) | hRb
    · have h := edges_bounds c.left (o + 1) p hL; omega
    · have h := topEdges_bounds c.middle (u + 1) p hM; omega
    · have h := edges_bounds c.right (v + 1) p hR; omega
    · rcases hRb with ⟨h1, h2, h3, _⟩; omega
  have hcon := path_contract E_inner o b u v (by omega) (by omega) (by omega) (by omega) (by omega)
    hinner_bounds
  rw [← hEpar, ← hEchi] at hcon
  constructor
  · intro hchi x y hx hy
    have hx' : interval o (weight c.child) x := by
      simp only [interval] at hx ⊢; omega
    have hy' : interval o (weight c.child) y := by
      simp only [interval] at hy ⊢; omega
    exact hcon.2 x y (by simp [interval] at hx; omega) (by simp [interval] at hx; omega)
      (by simp [interval] at hy; omega) (by simp [interval] at hy; omega) (hchi x y hx' hy')
  · intro hpar x y hx hy
    have hto_u : ∀ z, interval o (weight c.child) z → Path (edges c.child o ∪ rainbow o (weight c.child)) z u := by
      intro z hz
      simp only [interval] at hz
      by_cases hzo : z = o
      · rw [hzo]
        exact Relation.EqvGen.rel o u (by rw [hEchi]; simp)
      · by_cases hzb : z = b
        · rw [hzb]
          have h1 : Path (edges c.child o ∪ rainbow o (weight c.child)) b v :=
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel v b (by rw [hEchi]; simp))
          have h2 : Path (edges c.child o ∪ rainbow o (weight c.child)) v u :=
            hcon.1 v u (hpar v u ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
          exact Relation.EqvGen.trans _ _ _ h1 h2
        · exact hcon.1 z u (hpar z u ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    exact Relation.EqvGen.trans _ _ _ (hto_u x hx) (Relation.EqvGen.symm _ _ (hto_u y hy))

private lemma not_connectedAt_singleton (f : Forest) (hf : 0 < f.size) (o : ℕ) :
    ¬ connectedAt [f] o := by
  intro hconn
  set b := o + 2 * f.size + 1
  have hw : weight [f] = f.size + 1 := by simp [weight]
  have hpath := hconn o (o + 1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  have hinv : ∀ x y, Path (edges [f] o ∪ rainbow o (weight [f])) x y →
      ((x = o ∨ x = b) ↔ (y = o ∨ y = b)) := by
    intro x y hp
    induction hp with
    | rel a d had =>
      rw [hw, rainbow_succ o f.size] at had
      have hedges : edges [f] o = {(o, b)} ∪ topEdges f (o + 1) := by
        simp [edges, fromRoots, topEdges, b]
      rw [hedges] at had
      rcases had with (h1 | h2) | (h3 | h4)
      · rcases Set.mem_singleton_iff.mp h1 with hEq
        have ha : a = o := congr_arg Prod.fst hEq
        have hd : d = b := congr_arg Prod.snd hEq
        simp [ha, hd]
      · have h := topEdges_bounds f (o + 1) (a, d) h2
        have ha1 : a ≠ o := by omega
        have ha2 : a ≠ b := by omega
        have hd1 : d ≠ o := by omega
        have hd2 : d ≠ b := by omega
        simp [ha1, ha2, hd1, hd2]
      · rcases Set.mem_singleton_iff.mp h3 with hEq
        have ha : a = o := congr_arg Prod.fst hEq
        have hd : d = b := congr_arg Prod.snd hEq
        simp [ha, hd]
      · rcases h4 with ⟨h1, h2, h3, _⟩
        have ha1 : a ≠ o := by omega
        have ha2 : a ≠ b := by omega
        have hd1 : d ≠ o := by omega
        have hd2 : d ≠ b := by omega
        simp [ha1, ha2, hd1, hd2]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hbad := (hinv o (o + 1) hpath).mp (Or.inl rfl)
  omega

private lemma mem_layouts_iff : ∀ (n : ℕ) (s : List Forest) (o : ℕ),
    s ∈ layouts n ↔ weight s = n + 1 ∧ connectedAt s o
  | 0, s, o => by
    simp only [layouts, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨by simp [weight, Forest.size], ?_⟩
      intro x y hx hy
      simp only [interval, weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Forest.size] at hx hy
      have h01 : Path (edges [.nil] o ∪ rainbow o (weight [.nil])) o (o + 1) :=
        Relation.EqvGen.rel o (o + 1) (Or.inl (by simp [edges, fromRoots, topEdges, Forest.size]))
      have hx' : x = o ∨ x = o + 1 := by omega
      have hy' : y = o ∨ y = o + 1 := by omega
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact h01
      · exact Relation.EqvGen.symm _ _ h01
      · exact Relation.EqvGen.refl _
    · rintro ⟨hw, _⟩
      cases s with
      | nil => simp [weight] at hw
      | cons t r =>
        cases r with
        | nil =>
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
          cases t with
          | nil => rfl
          | node a b => simp [Forest.size] at hw
        | cons u v =>
          simp only [weight, List.map_cons, List.sum_cons] at hw
          omega
  | n + 1, s, o => by
    simp only [layouts, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨p, hp, c, hc, rfl⟩
      have ih := (mem_layouts_iff n p (o + 1)).mp hp
      have hpar := (mem_cuts_iff p c).mp hc
      refine ⟨?_, ?_⟩
      · rw [weight_child, hpar, ih.1]
      · rw [connectedAt_child_iff, hpar]
        exact ih.2
    · rintro ⟨hw, hconn⟩
      cases s with
      | nil => simp [weight] at hw
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
          exact absurd hconn (not_connectedAt_singleton a (by omega) o)
        | cons b tail =>
          have hne : (b :: tail) ≠ [] := List.cons_ne_nil b tail
          set init := (b :: tail).dropLast
          set z := (b :: tail).getLast hne
          have hdecomp : b :: tail = init ++ [z] := (List.dropLast_append_getLast hne).symm
          let c : Cut := ⟨a.roots, fromRoots init, z.roots⟩
          have hchild : c.child = a :: b :: tail := by
            simp only [c, Cut.child, fromRoots_roots, roots_fromRoots, ← hdecomp]
          have hwp : weight c.parent = n + 1 := by
            have := weight_child c
            rw [hchild] at this
            omega
          have hcp : connectedAt c.parent (o + 1) := by
            rw [← connectedAt_child_iff, hchild]
            exact hconn
          exact ⟨c.parent, (mem_layouts_iff n c.parent (o + 1)).mpr ⟨hwp, hcp⟩,
            c, (mem_cuts_iff c.parent c).mpr rfl, hchild⟩

-- =====================================================================
-- Part 4: Leaf-count identity (Conjunct 3)
-- =====================================================================

private lemma leaves_fromRoots : ∀ L : List Forest, (fromRoots L).leaves = leafCount L
  | [] => rfl
  | t :: r => by
    simp only [fromRoots, Forest.leaves, leafCount, rootLeaf, List.map_cons, List.sum_cons,
      leaves_fromRoots r]
    omega

private lemma leafCount_roots (f : Forest) : leafCount f.roots = f.leaves := by
  rw [← leaves_fromRoots, fromRoots_roots]

private lemma leafCount_append (L R : List Forest) :
    leafCount (L ++ R) = leafCount L + leafCount R := by
  simp [leafCount, List.map_append, List.sum_append]

private lemma rootLeaf_fromRoots (L : List Forest) :
    rootLeaf (fromRoots L) = if L = [] then 1 else 0 := by
  cases L <;> simp [fromRoots, rootLeaf]

private lemma leafCount_child (c : Cut) :
    (leafCount c.child : ℤ) =
      (leafCount c.parent : ℤ) - (rootLeaf c.middle : ℤ) +
        (if c.left = [] then 1 else 0) + (if c.right = [] then 1 else 0) := by
  have h1 : leafCount c.child =
      leafCount c.left + rootLeaf (fromRoots c.left) + c.middle.leaves +
        leafCount c.right + rootLeaf (fromRoots c.right) := by
    simp only [Cut.child, leafCount, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, List.map_nil, List.sum_nil, leaves_fromRoots]
    have hmr : (c.middle.roots.map fun f => f.leaves + f.rootLeaf).sum = c.middle.leaves :=
      leafCount_roots c.middle
    rw [hmr]
    omega
  have h2 : leafCount c.parent =
      leafCount c.left + c.middle.leaves + rootLeaf c.middle + leafCount c.right := by
    simp only [Cut.parent, leafCount, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  rw [h1, rootLeaf_fromRoots, rootLeaf_fromRoots]
  have h2z : (leafCount c.parent : ℤ) =
      (leafCount c.left : ℤ) + (c.middle.leaves : ℤ) + (rootLeaf c.middle : ℤ) + (leafCount c.right : ℤ) := by
    exact_mod_cast h2
  split_ifs <;> omega

private lemma sum_cuts_middle (s : List Forest) :
    ((cuts s).map fun c => rootLeaf c.middle).sum = shortRoots s := by
  induction s with
  | nil => rfl
  | cons t r ih =>
    simp [cuts, shortRoots, List.map_map, Function.comp_def, ih]

private lemma sum_cuts_left_empty (s : List Forest) (hs : s ≠ []) :
    ((cuts s).map fun c => if c.left = [] then (1 : ℕ) else 0).sum = 1 := by
  cases s with
  | nil => exact absurd rfl hs
  | cons t r =>
    simp only [cuts, List.map_cons, List.sum_cons, ↓reduceIte, List.map_map, Function.comp_def]
    have h0 : ∀ c : Cut, (if t :: c.left = [] then (1 : ℕ) else 0) = 0 := fun _ => by simp
    simp [h0]

private lemma sum_cuts_right_empty : ∀ (s : List Forest), s ≠ [] →
    ((cuts s).map fun c => if c.right = [] then (1 : ℕ) else 0).sum = 1
  | [], hs => absurd rfl hs
  | [t], _ => by simp [cuts]
  | t :: u :: r, _ => by
    have ih := sum_cuts_right_empty (u :: r) (List.cons_ne_nil u r)
    rw [cuts, List.map_cons, List.sum_cons]
    simp only [List.cons_ne_nil, ↓reduceIte, zero_add, List.map_map, Function.comp_def]
    exact ih

private lemma list_sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma length_cuts : ∀ s : List Forest, (cuts s).length = s.length
  | [] => rfl
  | _ :: r => by simp [cuts, length_cuts r]

private lemma sum_cuts_leafCount_child (s : List Forest) (hs : s ≠ []) :
    (((cuts s).map fun c => leafCount c.child).sum : ℤ) =
      (s.length : ℤ) * (leafCount s : ℤ) - (shortRoots s : ℤ) + 2 := by
  have hcast : (((cuts s).map fun c => leafCount c.child).sum : ℤ) =
      ((cuts s).map fun c => (leafCount c.child : ℤ)).sum := by
    simp [List.map_map, Function.comp_def]
  rw [hcast]
  have hmap : ((cuts s).map fun c => (leafCount c.child : ℤ)) =
      (cuts s).map fun c =>
        (leafCount s : ℤ) - (rootLeaf c.middle : ℤ) +
          (if c.left = [] then (1 : ℤ) else 0) + (if c.right = [] then (1 : ℤ) else 0) := by
    refine List.map_congr_left fun c hc => ?_
    have hp := (mem_cuts_iff s c).mp hc
    rw [leafCount_child, hp]
  rw [hmap]
  have hsum_add : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  have hsum_sub : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
    intro α l f g; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  rw [hsum_add, hsum_add, hsum_sub]
  have h1 : ((cuts s).map fun _ => (leafCount s : ℤ)).sum = (s.length : ℤ) * (leafCount s : ℤ) := by
    rw [List.map_const', List.sum_replicate, length_cuts, nsmul_eq_mul]
  have h2 : ((cuts s).map fun c => (rootLeaf c.middle : ℤ)).sum = (shortRoots s : ℤ) := by
    have := congr_arg (Nat.cast (R := ℤ)) (sum_cuts_middle s)
    simpa [List.map_map, Function.comp_def] using this
  have h3 : ((cuts s).map fun c => if c.left = [] then (1 : ℤ) else 0).sum = 1 := by
    have := congr_arg (Nat.cast (R := ℤ)) (sum_cuts_left_empty s hs)
    simpa [List.map_map, Function.comp_def, apply_ite] using this
  have h4 : ((cuts s).map fun c => if c.right = [] then (1 : ℤ) else 0).sum = 1 := by
    have := congr_arg (Nat.cast (R := ℤ)) (sum_cuts_right_empty s hs)
    simpa [List.map_map, Function.comp_def, apply_ite] using this
  rw [h1, h2, h3, h4]
  omega

private lemma firstShort_child (c : Cut) :
    firstShort c.child = if c.left = [] then 1 else 0 := by
  simp [Cut.child, firstShort, rootLeaf_fromRoots]

private lemma lastShort_child (c : Cut) :
    lastShort c.child = if c.right = [] then 1 else 0 := by
  simp [Cut.child, lastShort, firstShort, rootLeaf_fromRoots]

private lemma shortRoots_decomp (s : List Forest) (hs : 2 ≤ s.length) :
    shortRoots s = firstShort s + internalShort s + lastShort s := by
  cases s with
  | nil => simp at hs
  | cons a rest =>
    cases rest with
    | nil => simp at hs
    | cons b tail =>
      have hne : (b :: tail) ≠ [] := List.cons_ne_nil b tail
      have hdecomp : b :: tail = (b :: tail).dropLast ++ [(b :: tail).getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      have hsr : shortRoots (a :: b :: tail) =
          rootLeaf a + shortRoots (b :: tail).dropLast + rootLeaf ((b :: tail).getLast hne) := by
        conv_lhs => rw [hdecomp]
        simp [shortRoots, List.map_append, List.sum_append, Nat.add_assoc]
      have hfs : firstShort (a :: b :: tail) = rootLeaf a := rfl
      have his : internalShort (a :: b :: tail) = shortRoots (b :: tail).dropLast := rfl
      have hls : lastShort (a :: b :: tail) = rootLeaf ((b :: tail).getLast hne) := by
        simp only [lastShort]
        conv_lhs => rw [hdecomp]
        simp [firstShort]
      omega

private lemma layouts_ne_nil (n : ℕ) (s : List Forest) (hs : s ∈ layouts n) : s ≠ [] := by
  intro hnil
  have hw := ((mem_layouts_iff n s 0).mp hs).1
  rw [hnil] at hw
  simp [weight] at hw

private lemma layouts_succ_len_ge_two (n : ℕ) (s : List Forest) (hs : s ∈ layouts (n + 1)) :
    2 ≤ s.length := by
  simp only [layouts, List.mem_flatMap, List.mem_map] at hs
  rcases hs with ⟨_, _, c, _, rfl⟩
  simp [Cut.child]

private lemma sum_firstShort_layouts_succ (n : ℕ) :
    ((layouts (n + 1)).map firstShort).sum = (layouts n).length := by
  simp only [layouts, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  have hcongr : ((layouts n).map fun s => ((cuts s).map fun c => firstShort c.child).sum) =
      (layouts n).map fun _ => 1 := by
    refine List.map_congr_left fun s hs => ?_
    have hne := layouts_ne_nil n s hs
    have := sum_cuts_left_empty s hne
    simpa [firstShort_child] using this
  rw [hcongr, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

private lemma sum_lastShort_layouts_succ (n : ℕ) :
    ((layouts (n + 1)).map lastShort).sum = (layouts n).length := by
  simp only [layouts, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  have hcongr : ((layouts n).map fun s => ((cuts s).map fun c => lastShort c.child).sum) =
      (layouts n).map fun _ => 1 := by
    refine List.map_congr_left fun s hs => ?_
    have hne := layouts_ne_nil n s hs
    have := sum_cuts_right_empty s hne
    simpa [lastShort_child] using this
  rw [hcongr, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

private lemma H_recurrence (n : ℕ) (hn : 3 ≤ n) :
    (H (n + 1) : ℤ) =
      ((layouts (n - 1)).map (fun s => (s.length : ℤ) * leafCount s - internalShort s)).sum +
        2 * M n - 2 * M (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm1 : m + 3 - 1 = m + 2 := by omega
  rw [hm1]
  simp only [H, M]
  have hH : (((layouts (m + 3)).map leafCount).sum : ℤ) =
      ((layouts (m + 2)).map fun s =>
        (s.length : ℤ) * (leafCount s : ℤ) - (shortRoots s : ℤ) + 2).sum := by
    change (((((layouts (m + 2)).flatMap fun s => (cuts s).map Cut.child).map leafCount).sum : ℕ) : ℤ) = _
    rw [List.map_flatMap, list_sum_flatMap]
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
    refine congr_arg List.sum (List.map_congr_left fun s hs => ?_)
    have h := sum_cuts_leafCount_child s (layouts_ne_nil (m + 2) s hs)
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using h
  rw [hH]
  have hstep : ((layouts (m + 2)).map fun s =>
        (s.length : ℤ) * (leafCount s : ℤ) - (shortRoots s : ℤ) + 2) =
      (layouts (m + 2)).map fun s =>
        ((s.length : ℤ) * (leafCount s : ℤ) - (internalShort s : ℤ)) +
          (2 - (firstShort s : ℤ) - (lastShort s : ℤ)) := by
    refine List.map_congr_left fun s hs => ?_
    have hlen := layouts_succ_len_ge_two (m + 1) s hs
    have hdec := shortRoots_decomp s hlen
    have hdecz : (shortRoots s : ℤ) = (firstShort s : ℤ) + (internalShort s : ℤ) + (lastShort s : ℤ) := by
      exact_mod_cast hdec
    omega
  rw [hstep]
  have hsum_add : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  have hsum_sub : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
    intro α l f g; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  rw [hsum_add]
  have hrem : ((layouts (m + 2)).map fun s => 2 - (firstShort s : ℤ) - (lastShort s : ℤ)).sum =
      2 * ((layouts (m + 2)).length : ℤ) - 2 * ((layouts (m + 1)).length : ℤ) := by
    rw [hsum_sub, hsum_sub]
    have hc2 : ((layouts (m + 2)).map fun _ => (2 : ℤ)).sum = 2 * ((layouts (m + 2)).length : ℤ) := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring
    have hfs : ((layouts (m + 2)).map fun s => (firstShort s : ℤ)).sum = ((layouts (m + 1)).length : ℤ) := by
      have := congr_arg (Nat.cast (R := ℤ)) (sum_firstShort_layouts_succ (m + 1))
      simpa [List.map_map, Function.comp_def] using this
    have hls : ((layouts (m + 2)).map fun s => (lastShort s : ℤ)).sum = ((layouts (m + 1)).length : ℤ) := by
      have := congr_arg (Nat.cast (R := ℤ)) (sum_lastShort_layouts_succ (m + 1))
      simpa [List.map_map, Function.comp_def] using this
    rw [hc2, hfs, hls]
    omega
  rw [hrem]
  omega

theorem result : type_of% @OMA.S_oeis_a276051.main :=
  ⟨layouts_nodup, mem_layouts_iff, H_recurrence⟩

end OMA.A276051Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276051.main :=
  OMA.A276051Proof.result
