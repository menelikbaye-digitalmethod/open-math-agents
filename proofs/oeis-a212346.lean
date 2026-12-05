import OMAStatements.S_oeis_a212346

/-!
Split a 132-avoiding permutation at its maximum. The left part consists of the
larger remaining entries, so an entry on the right has the whole left part and
the maximum as earlier greater entries. This gives a counting recurrence with a
smaller bound on the right. At bound four, its successive differences reduce
to the formulas for bounds one, two and three.
-/

namespace OMA.Avoiding132

open OMA.S_oeis_a212346
open scoped List

def Avoid (w : List ℕ) : Prop := ∀ a b c, [a,b,c] <+ w → ¬ (a < c ∧ c < b)

def Bounded (k : ℕ) (w : List ℕ) : Prop :=
  ∀ p c q, w = p ++ c :: q → (p.filter (fun x => decide (c < x))).length < k

def Good (k : ℕ) (w : List ℕ) : Prop := Avoid w ∧ Bounded k w

lemma avoid_map_add (w : List ℕ) (j : ℕ) : Avoid (w.map (·+j)) ↔ Avoid w := by
  constructor
  · intro h a b c sub step
    have sub' := sub.map (·+j)
    exact h (a+j) (b+j) (c+j) sub' ⟨by omega,by omega⟩
  · intro h a b c sub step
    obtain ⟨vs,sub',he⟩ := List.sublist_map_iff.mp sub
    rcases vs with _|⟨a',vs⟩
    · simp at he
    rcases vs with _|⟨b',vs⟩
    · simp at he
    rcases vs with _|⟨c',vs⟩
    · simp at he
    simp only [List.map_cons,List.cons.injEq] at he
    have ha := he.1
    have hb := he.2.1
    have hc := he.2.2.1
    have e : vs = [] := List.map_eq_nil_iff.mp he.2.2.2.symm
    subst vs a b c
    exact h a' b' c' sub' ⟨by omega,by omega⟩

lemma filter_shift (w : List ℕ) (c j : ℕ) :
    ((w.map (·+j)).filter (fun x => decide (c+j < x))).length =
      (w.filter (fun x => decide (c < x))).length := by
  rw [List.filter_map]
  simp [Function.comp_def]

lemma bound_map_add (k : ℕ) (w : List ℕ) (j : ℕ) :
    Bounded k (w.map (·+j)) ↔ Bounded k w := by
  constructor
  · intro h p c q e
    have eq := congrArg (List.map (·+j)) e
    simpa only [filter_shift] using
      h (p.map (·+j)) (c+j) (q.map (·+j)) (by simpa using eq)
  · intro h p c q e
    have hp : p.length < w.length := by
      have l := congrArg List.length e
      simp at l
      omega
    have eq : w = w.take p.length ++ w[p.length] :: w.drop (p.length+1) := by
      rw [← List.drop_eq_getElem_cons hp,List.take_append_drop]
    have maps := congrArg (List.map (·+j)) eq
    simp only [List.map_append,List.map_cons] at maps
    have hlen : ((w.take p.length).map (·+j)).length = p.length := by simp [Nat.min_eq_left hp.le]
    have ⟨hp',hc⟩ := List.append_eq_append_iff_of_size_eq_left hlen |>.mp (maps.symm.trans e)
    obtain ⟨he,_⟩ := List.cons.inj hc
    rw [←hp',←he,filter_shift]
    exact h _ _ _ eq

lemma bound_short {k : ℕ} {w : List ℕ} (hlen : w.length ≤ k) : Bounded k w := by
  intro p c q e
  have h := congrArg List.length e
  simp at h
  have hf := List.length_filter_le (p := fun x => decide (c < x)) p
  omega

-- The maximum separates the permutation. If values on its left are all
-- greater than those on its right, every 132 pattern lies in just one side.
lemma avoid_pivot {l r : List ℕ} {m : ℕ}
    (left : ∀ x ∈ l, x < m) (right : ∀ x ∈ r, x < m)
    (cross : ∀ x ∈ l, ∀ y ∈ r, y < x) :
    Avoid (l ++ m :: r) ↔ Avoid l ∧ Avoid r := by
  constructor
  · intro h
    exact ⟨fun a b c hs => h a b c (hs.trans (List.sublist_append_left _ _)),
      fun a b c hs => h a b c ((hs.cons m).trans (List.sublist_append_right _ _))⟩
  · rintro ⟨hl,hr⟩ a b c hs ⟨ha,hb⟩
    obtain ⟨u,v,e,hu,hv⟩ := List.sublist_append_iff.mp hs
    cases u with
    | nil =>
      simp only [List.nil_append] at e
      subst v
      rcases List.sublist_cons_iff.mp hv with h | ⟨vs,e,rest⟩
      · exact hr a b c h ⟨ha,hb⟩
      · rcases List.cons.inj e with ⟨he,rfl⟩
        have hc := right c (rest.subset (by simp))
        omega
    | cons x u =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      cases u with
      | nil =>
        simp only [List.nil_append] at e
        subst v
        rcases List.sublist_cons_iff.mp hv with h | ⟨vs,e,h⟩
        · exact (not_lt_of_ge (cross _ (hu.subset (by simp)) _ (h.subset (by simp))).le) ha
        · have ⟨_,rfl⟩ := List.cons.inj e
          exact (not_lt_of_ge (cross _ (hu.subset (by simp)) _ (h.subset (by simp))).le) ha
      | cons x u =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,e⟩ := e
        cases u with
        | nil =>
          simp only [List.nil_append] at e
          subst v
          rcases List.sublist_cons_iff.mp hv with h | ⟨vs,e,h⟩
          · exact (not_lt_of_ge (cross _ (hu.subset (by simp)) _ (h.subset (by simp))).le) ha
          · have eq := (List.cons.inj e).1
            have hb' := left b (hu.subset (by simp))
            omega
        | cons x u =>
          simp only [List.cons_append,List.cons.injEq] at e
          obtain ⟨rfl,e⟩ := e
          obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
          exact hl a b c hu ⟨ha,hb⟩

lemma cross_of_avoid {l r : List ℕ} {m : ℕ} (h : Avoid (l ++ m :: r))
    (hm : ∀ y ∈ r, y < m) (hne : ∀ x ∈ l, ∀ y ∈ r, x≠y) :
    ∀ x ∈ l, ∀ y ∈ r, y < x := by
  intro x hx y hy
  have sub₁ : [x] <+ l := List.singleton_sublist.mpr hx
  have sub₂ : [y] <+ r := List.singleton_sublist.mpr hy
  have sub : [x,m,y] <+ l++m::r := sub₁.append (sub₂.cons_cons m)
  have := h x m y sub
  have := hm y hy
  have := hne x hx y hy
  omega

lemma bound_pivot {k m : ℕ} {l r : List ℕ}
    (left : ∀ x ∈ l, x < m) (right : ∀ x ∈ r, x < m)
    (cross : ∀ x ∈ l, ∀ y ∈ r, y < x) :
    Bounded k (l ++ m :: r) ↔ Bounded k l ∧ 0 < k ∧ Bounded (k-(l.length+1)) r := by
  have filtered (c : ℕ) (hc : c ∈ r) (p : List ℕ) :
      ((l ++ m :: p).filter (fun x => decide (c < x))).length =
        l.length+1+(p.filter (fun x => decide (c < x))).length := by
    have all : l.filter (fun x => decide (c < x)) = l := List.filter_eq_self.mpr
      (fun x hx => decide_eq_true (cross x hx c hc))
    simp [all,right c hc]
    omega
  have none : (l.filter (fun x => decide (m < x))) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h => (not_lt_of_ge (left x hx).le) (of_decide_eq_true h)
  constructor
  · intro h
    refine ⟨fun p c q e => h p c (q++m::r) (by simp [e,List.append_assoc]),?_,?_⟩
    · simpa [none] using h l m r rfl
    · intro p c q e
      have hc : c ∈ r := by simp [e]
      have hb := h (l++m::p) c q (by simp [e,List.append_assoc])
      rw [filtered c hc] at hb
      omega
  · rintro ⟨hl,hk,hr⟩ p c q e
    rcases List.append_eq_append_iff.mp e with ⟨s,hp,hs⟩ | ⟨s,he,hs⟩
    · cases s with
      | nil =>
        simp at hp
        obtain ⟨rfl,rfl⟩ := List.cons.inj hs
        simpa [hp,none] using hk
      | cons b s =>
        obtain ⟨rfl,hr'⟩ := List.cons.inj hs
        rw [hp]
        have hc : c ∈ r := by simp [hr']
        have hb := hr s c q hr'
        rw [filtered c hc]
        omega
    · cases s with
      | nil =>
        simp at he
        obtain ⟨rfl,rfl⟩ := List.cons.inj hs
        simpa [←he,none] using hk
      | cons b s =>
        obtain ⟨rfl,_⟩ := List.cons.inj hs
        exact hl p c s he

private abbrev IsPerm (n : ℕ) (l : List ℕ) := l.Perm (List.range n)

private lemma perm_size {n : ℕ} {l : List ℕ} (h : IsPerm n l) : l.length=n := by
  simpa using h.length_eq

private lemma perm_mem {n : ℕ} {l : List ℕ} (h : IsPerm n l) {x : ℕ} :
    x ∈ l ↔ x < n := h.mem_iff.trans List.mem_range

private lemma perm_of_bounds {n : ℕ} {l : List ℕ} (nd : l.Nodup) (hl : l.length=n)
    (hh : ∀ x ∈ l, x < n) : IsPerm n l := by
  classical
  have hs : l.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using hh
  have eq : l.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le hs
    simp [List.toFinset_card_of_nodup nd,hl]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  simpa using show x ∈ l.toFinset ↔ x ∈ Finset.range n by rw [eq]

private lemma parts_perm {n : ℕ} {l r : List ℕ} (hp : IsPerm (n+1) (l++n::r))
    (cross : ∀ x ∈ l, ∀ y ∈ r, y < x) :
    IsPerm r.length r ∧ IsPerm l.length (l.map (·-r.length)) ∧
      l = (l.map (·-r.length)).map (·+r.length) := by
  classical
  have hlr : l.length+r.length=n := by
    have eq := perm_size hp
    simp at eq
    omega
  have nd : (l++n::r).Nodup := hp.nodup_iff.mpr List.nodup_range
  have rn : r.Nodup := (List.nodup_cons.mp nd.of_append_right).2
  have ln : l.Nodup := nd.of_append_left
  have notMax (x : ℕ) (hx : x ∈ r) : x < n := by
    have hb := (perm_mem hp).mp (show x ∈ l++n::r by simp [hx])
    have hne : x≠n := fun eq => (List.nodup_cons.mp nd.of_append_right).1 (eq ▸ hx)
    omega
  have rlower {y : ℕ} (hy : y ∈ r) {x : ℕ} (hxy : x≤y) : x ∈ r := by
    have hx : x ∈ l++n::r := (perm_mem hp).mpr (by have := notMax y hy; omega)
    rcases List.mem_append.mp hx with hx | hx
    · have := cross x hx y hy
      omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · have := notMax y hy
        omega
      · exact hx
  have hr : IsPerm r.length r := by
    apply perm_of_bounds rn rfl
    intro y hy
    have sub : Finset.range (y+1) ⊆ r.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (rlower hy (by simpa using (Finset.mem_range.mp hx)))
    have := Finset.card_le_card sub
    simp [List.toFinset_card_of_nodup rn] at this
    omega
  have lb {x : ℕ} (hx : x ∈ l) : r.length≤x := by
    by_contra! h
    have inR := (perm_mem hr).mpr h
    have hh := (List.disjoint_of_nodup_append nd) hx
    exact hh (List.mem_cons_of_mem n inR)
  have lu {x : ℕ} (hx : x ∈ l) : x < n := by
    have h := (perm_mem hp).mp (List.mem_append_left _ hx)
    have hne : x ≠ n := fun eq => (List.disjoint_of_nodup_append nd) hx (by simp [eq])
    omega
  have back : (l.map (·-r.length)).map (·+r.length) = l := by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id l]
    apply List.map_congr_left
    intro x hx
    exact Nat.sub_add_cancel (lb hx)
  refine ⟨hr,?_,back.symm⟩
  apply perm_of_bounds
  · have hnd : ((l.map (·-r.length)).map (·+r.length)).Nodup := back.symm ▸ ln
    exact List.Nodup.of_map _ hnd
  · simp
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := lu hy
    have := lb hy
    omega

private lemma combine_perm {i j : ℕ} {l r : List ℕ}
    (hl : IsPerm i l) (hr : IsPerm j r) :
    IsPerm (i+j+1) (l.map (·+j) ++ (i+j)::r) := by
  apply perm_of_bounds
  · rw [List.nodup_append]
    refine ⟨(hl.nodup_iff.mpr List.nodup_range).map (fun _ _ e => by omega),?_,?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨fun h => ?_,hr.nodup_iff.mpr List.nodup_range⟩
      have := (perm_mem hr).mp h
      omega
    · intro x hx z hz heq
      subst z
      obtain ⟨y,hym,rfl⟩ := List.mem_map.mp hx
      have hyl := (perm_mem hl).mp hym
      rcases List.mem_cons.mp hz with e | h
      · omega
      · have := (perm_mem hr).mp h
        omega
  · simp [perm_size hl,perm_size hr]; omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have := (perm_mem hl).mp hy
      omega
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := (perm_mem hr).mp h
        omega

private lemma split_good {k n : ℕ} {l r : List ℕ}
    (hp : IsPerm (n+1) (l++n::r)) (hg : Good k (l++n::r)) :
    IsPerm r.length r ∧ IsPerm l.length (l.map (·-r.length)) ∧
      Good k (l.map (·-r.length)) ∧ Good (k-(l.length+1)) r ∧
      l = (l.map (·-r.length)).map (·+r.length) := by
  have hd := hp.nodup_iff.mpr List.nodup_range
  have disj {a : ℕ} (ha : a ∈ l) (hb : a ∈ n::r) : False :=
    List.disjoint_of_nodup_append hd ha hb
  have hN : n ∉ r := (List.nodup_cons.mp hd.of_append_right).1
  have left (x : ℕ) (hx : x ∈ l) : x < n := by
    have := (perm_mem hp).mp (List.mem_append_left _ hx)
    have hne : x ≠ n := fun eq => disj hx (by simp [eq])
    omega
  have right (x : ℕ) (hx : x ∈ r) : x < n := by
    have := (perm_mem hp).mp (List.mem_append_right l (List.mem_cons_of_mem n hx))
    have hne : x ≠ n := fun eq => hN (eq ▸ hx)
    omega
  have hc := cross_of_avoid hg.1 right (fun x hx y hy he => disj hx
    (List.mem_cons_of_mem n (he.symm ▸ hy)))
  obtain ⟨rperm,lperm,back⟩ := parts_perm hp hc
  have ⟨avl,avr⟩ := (avoid_pivot left right hc).mp hg.1
  have ⟨bl,_,br⟩ := (bound_pivot left right hc).mp hg.2
  refine ⟨rperm,lperm,⟨?_,?_⟩,⟨avr,br⟩,back⟩
  · rw [back] at avl
    exact (avoid_map_add _ _).mp avl
  · rw [back] at bl
    exact (bound_map_add _ _ _).mp bl

private lemma combine_good {k i j : ℕ} (hk : 0 < k) {l r : List ℕ}
    (hl : IsPerm i l) (hr : IsPerm j r) (hgl : Good k l) (hgr : Good (k-(i+1)) r) :
    Good k (l.map (·+j) ++ (i+j)::r) := by
  have left (x : ℕ) (hx : x ∈ l.map (·+j)) : x < i+j := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.add_lt_add_right ((perm_mem hl).mp hy) _
  have right (x : ℕ) (hx : x ∈ r) : x < i+j := by
    have := (perm_mem hr).mp hx
    omega
  have cross (x : ℕ) (hx : x ∈ l.map (·+j)) (y : ℕ) (hy : y ∈ r) : y < x := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    have := (perm_mem hr).mp hy
    omega
  refine ⟨(avoid_pivot left right cross).mpr ⟨(avoid_map_add _ _).mpr hgl.1,hgr.1⟩,
    (bound_pivot left right cross).mpr ⟨(bound_map_add _ _ _).mpr hgl.2,hk,?_⟩⟩
  simpa [perm_size hl] using hgr.2



open Classical in
private noncomputable def valid (k n : ℕ) : Finset (List ℕ) :=
  (List.range n).permutations.toFinset.filter (Good k)

private lemma mem_valid {k n : ℕ} {l : List ℕ} :
    l ∈ valid k n ↔ IsPerm n l ∧ Good k l := by
  classical
  simp [valid,List.mem_permutations]

private noncomputable def count (k n : ℕ) : ℕ := (valid k n).card

private lemma good_nil (k : ℕ) : Good k [] := by
  constructor
  · intro a b c h
    simp at h
  · intro p c q h
    have := congrArg List.length h
    simp at this

private lemma count_zero (k : ℕ) : count k 0 = 1 := by
  have eq : valid k 0 = {[]} := by
    ext w
    simp only [mem_valid,Finset.mem_singleton]
    constructor
    · intro h
      simpa using perm_size h.1
    · rintro rfl
      exact ⟨List.Perm.nil,good_nil k⟩
  simp [count,eq]

private lemma count_no_budget (n : ℕ) : count 0 (n+1) = 0 := by
  have eq : valid 0 (n+1) = ∅ := by
    ext w
    simp only [mem_valid,Finset.notMem_empty,iff_false]
    rintro ⟨perm,_,h⟩
    cases w with
    | nil => have eq := perm_size perm; simp at eq
    | cons x w => have hh := h [] x w rfl; omega
  simp [count,eq]

private def combine (i j : ℕ) (l r : List ℕ) : List ℕ :=
  l.map (·+j) ++ (i+j)::r

private noncomputable def tagged (k n : ℕ) : Finset (ℕ × (List ℕ × List ℕ)) :=
  open Classical in
  (Finset.range (n+1)).biUnion fun i =>
    ((valid k i).product (valid (k-(i+1)) (n-i))).image (fun lr => (i,lr))

private lemma mem_tagged {k n i : ℕ} {l r : List ℕ} :
    (i,l,r) ∈ tagged k n ↔ i ≤ n ∧ l ∈ valid k i ∧ r ∈ valid (k-(i+1)) (n-i) := by
  classical
  simp [tagged,Prod.ext_iff]

private lemma count_split {k n : ℕ} (hk : 0 < k) :
    count k (n+1) = ∑ i ∈ Finset.range (n+1), count k i * count (k-(i+1)) (n-i) := by
  classical
  have htag : (tagged k n).card = ∑ i ∈ Finset.range (n+1),
      count k i * count (k-(i+1)) (n-i) := by
    unfold tagged
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
      exact Finset.card_product _ _
    · intro i _ j _ hn
      apply Finset.disjoint_left.mpr
      rintro v hi hj
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨u',_,e⟩ := Finset.mem_image.mp hj
      exact hn (Prod.mk.inj e).1.symm
  rw [←htag]
  symm
  apply Finset.card_bij (fun x _ => combine x.1 (n-x.1) x.2.1 x.2.2)
  · rintro ⟨i,l,r⟩ h
    obtain ⟨hi,hl,hr⟩ := mem_tagged.mp h
    obtain ⟨hp,hgl⟩ := mem_valid.mp hl
    obtain ⟨hq,hgr⟩ := mem_valid.mp hr
    apply mem_valid.mpr
    have eq : i+(n-i)=n := Nat.add_sub_of_le hi
    exact ⟨by simpa only [combine,eq] using combine_perm hp hq,combine_good hk hp hq hgl hgr⟩
  · rintro ⟨i,l,r⟩ h ⟨j,l',r'⟩ h' e
    obtain ⟨hi,hl,hr⟩ := mem_tagged.mp h
    obtain ⟨hj,hl',hr'⟩ := mem_tagged.mp h'
    have pl := (mem_valid.mp hl).1
    have pr := (mem_valid.mp hr).1
    have pl' := (mem_valid.mp hl').1
    have pr' := (mem_valid.mp hr').1
    change combine i (n-i) l r = combine j (n-j) l' r' at e
    simp only [combine,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] at e
    have leftBound {a b : ℕ} {w : List ℕ} (ha : IsPerm a w) :
        ∀ x ∈ w.map (·+b), x < a+b := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact Nat.add_lt_add_right ((perm_mem ha).mp hz) _
    have line :
        l.map (·+(n-i)) = l'.map (·+(n-j)) ∧ r=r' := by
      rcases List.append_eq_append_iff.mp e with ⟨s,he,hs⟩ | ⟨s,he,hs⟩
      · cases s with
        | nil => exact ⟨by simpa using he.symm,(by simpa using hs)⟩
        | cons x xs =>
          have ex := (List.cons.inj hs).1
          have hmem : x ∈ l'.map (·+(n-j)) := by simp [he]
          have ht := leftBound pl' x hmem
          omega
      · cases s with
        | nil => exact ⟨by simpa using he,(by simpa using hs.symm)⟩
        | cons x xs =>
          have ex := (List.cons.inj hs).1
          have hmem : x ∈ l.map (·+(n-i)) := by simp [he]
          have ht := leftBound pl x hmem
          omega
    have same : i=j := by
      have eq := congrArg List.length line.1
      simpa [perm_size pl,perm_size pl'] using eq
    subst j
    have left : l=l' := by
      simpa [List.map_map,Function.comp_def] using congrArg (List.map (·-(n-i))) line.1
    simp only [left,line.2]
  · intro w hw
    obtain ⟨hp,hg⟩ := mem_valid.mp hw
    have maxIn : n ∈ w := (perm_mem hp).mpr (by omega)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem maxIn
    have hlr : l.length+r.length=n := by have e := perm_size hp; simp at e; omega
    obtain ⟨hr,hl,hgl,hgr,back⟩ := split_good hp hg
    have hi : l.length ≤ n := by omega
    have hj : n-l.length=r.length := by omega
    refine ⟨(l.length,l.map (·-r.length),r),mem_tagged.mpr ⟨hi,mem_valid.mpr ⟨hl,hgl⟩,?_⟩,?_⟩
    · rw [hj]
      exact mem_valid.mpr ⟨hr,hgr⟩
    · change combine l.length (n-l.length) (l.map (·-r.length)) r = l++n::r
      rw [hj,combine,hlr,←back]



private def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private lemma perm_word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (permWord σ) := by
  apply perm_of_bounds
  · rw [permWord,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (fun a b h => σ.injective (Fin.val_injective h))
  · simp [permWord]
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (σ i).isLt

private lemma perm_word_injective (n : ℕ) : Function.Injective (@permWord n) := by
  intro a b h
  have e := List.ofFn_injective h
  ext i
  exact congrFun e i

private lemma perm_word_exists {n : ℕ} {l : List ℕ} (hl : IsPerm n l) :
    ∃ σ : Equiv.Perm (Fin n), permWord σ=l := by
  classical
  have len := perm_size hl
  let idx (i : Fin n) : Fin l.length := Fin.cast len.symm i
  let f (i : Fin n) : Fin n :=
    ⟨l.get (idx i),(perm_mem hl).mp (List.get_mem _ _)⟩
  have inject : Function.Injective f := by
    intro i j eq
    have h := (hl.nodup_iff.mpr List.nodup_range).get_inj_iff.mp (congrArg Fin.val eq :
      l.get (idx i)=l.get (idx j))
    exact Fin.val_injective (congrArg (fun x : Fin l.length => x.val) h)
  let σ := Equiv.ofBijective f inject.bijective_of_finite
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [permWord,len]
  · intro i hi hj
    simp only [permWord,List.getElem_ofFn]
    rfl

private lemma triple_indices {n : ℕ} (f : Fin n → ℕ) (a b c : ℕ) :
    [a,b,c] <+ List.ofFn f ↔ ∃ i j k : Fin n, i<j ∧ j<k ∧
      f i=a ∧ f j=b ∧ f k=c := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨m,eq⟩
    let cast (i : Fin (List.ofFn f).length) : Fin n :=
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    exact ⟨cast (m 0),cast (m 1),cast (m 2),m.strictMono (show (0 : Fin 3) < 1 by decide),
      m.strictMono (show (1 : Fin 3) < 2 by decide),by simpa [cast] using (eq 0).symm,
      by simpa [cast] using (eq 1).symm,by simpa [cast] using (eq 2).symm⟩
  · rintro ⟨i,j,k,hij,hjk,hi,hj,hk⟩
    let v : Fin 3 → Fin n := ![i,j,k]
    have hv : StrictMono v := Fin.strictMono_iff_lt_succ.mpr (by
      intro a
      fin_cases a
      · exact hij
      · exact hjk)
    let cast : Fin n → Fin (List.ofFn f).length := Fin.cast (by simp)
    have strict : StrictMono (cast ∘ v) :=
      (Fin.cast_strictMono _).comp hv
    refine ⟨OrderEmbedding.ofStrictMono (cast ∘ v) strict,?_⟩
    intro a
    fin_cases a
    · simpa [cast,v] using hi.symm
    · simpa [cast,v] using hj.symm
    · simpa [cast,v] using hk.symm

private lemma word_avoid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Avoid (permWord σ) ↔ Avoids132 σ := by
  constructor
  · intro h i j k hij hjk bad
    have hs : [(σ i).val,(σ j).val,(σ k).val] <+ permWord σ :=
      (triple_indices _ _ _ _).mpr ⟨i,j,k,hij,hjk,rfl,rfl,rfl⟩
    exact h _ _ _ hs bad
  · intro h a b c hs bad
    obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := (triple_indices _ _ _ _).mp hs
    apply h i j k hij hjk
    change (σ i).val < (σ k).val ∧ (σ k).val < (σ j).val
    rwa [hi,hj,hk]

private def before {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i<j ∧ σ j < σ i).card

private lemma prefix_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (((permWord σ).take j.val).filter fun x => decide ((σ j).val < x)).length = before σ j := by
  let cast : Fin j.val → Fin n := Fin.castLE j.isLt.le
  let p (i : Fin j.val) : Bool := decide (σ j < σ (cast i))
  have htake : (permWord σ).take j.val = (List.finRange j.val).map (fun i => (σ (cast i)).val) := by
    rw [permWord,←Fin.ofFn_take_eq_take_ofFn j.isLt.le,List.ofFn_eq_map]
    rfl
  rw [htake,List.filter_map,List.length_map]
  change ((List.finRange j.val).filter p).length = _
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p),←List.filter_toFinset,List.toFinset_finRange]
  unfold before
  apply Finset.card_bij (fun i _ => cast i)
  · intro i hi
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, h⟩
  · intro i _ k _ h
    exact Fin.val_injective (congrArg (fun j : Fin n => j.val) h)
  · intro i hi
    obtain ⟨_,hl,h⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i.val,hl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private lemma word_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Bounded k (permWord σ) ↔ ∀ j, before σ j < k := by
  have atIndex (j : Fin n) :
      permWord σ = (permWord σ).take j.val ++ (σ j).val :: (permWord σ).drop (j.val+1) := by
    have hj : j.val < (permWord σ).length := by simp [permWord]
    have hget : (permWord σ)[j.val] = (σ j).val := by simp [permWord]
    rw [←hget,←List.drop_eq_getElem_cons hj,List.take_append_drop]
  constructor
  · intro h j
    rw [←prefix_count]
    exact h _ _ _ (atIndex j)
  · intro h p c q eq
    have hlen := congrArg List.length eq
    simp [permWord] at hlen
    let j : Fin n := ⟨p.length,by omega⟩
    have pre : (permWord σ).take j.val = p := by
      change (permWord σ).take p.length = p
      rw [eq,List.take_left]
    have hcons : (σ j).val = c := by
      have e := (atIndex j).symm.trans eq
      rw [pre] at e
      simp only [List.append_cancel_left_eq,List.cons.injEq] at e
      exact e.1
    rw [←pre,←hcons,prefix_count]
    exact h j

private lemma coeff_as_count (n : ℕ) : A212346 n = count 4 n := by
  classical
  have hb (σ : Equiv.Perm (Fin n)) : mmp0400 σ = 0 ↔ ∀ j, before σ j < 4 := by
    unfold mmp0400 before
    simp
  have eval : A212346 n =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ => Avoids132 σ ∧ ∀ j, before σ j < 4).card := by
    unfold A212346 Q132_0400
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,eq_comm (a := (0:ℕ))]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_filter,Finset.sum_const,smul_eq_mul,mul_one,hb]
  rw [eval]
  unfold count
  apply Finset.card_bij (fun σ _ => permWord σ)
  · intro σ h
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp h
    exact mem_valid.mpr ⟨perm_word_perm σ,(word_avoid σ).mpr ha,(word_bound σ 4).mpr hb⟩
  · intro a _ b _ h
    exact perm_word_injective n h
  · intro w hw
    obtain ⟨hp,ha,hb⟩ := mem_valid.mp hw
    obtain ⟨σ,rfl⟩ := perm_word_exists hp
    exact ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(word_avoid σ).mp ha,(word_bound σ 4).mp hb⟩,rfl⟩



private lemma count_step {k n : ℕ} (hk : 0 < k) (hn : k-1 ≤ n) :
    count k (n+1) = count k n + ∑ i ∈ Finset.range (k-1), count k i * count (k-(i+1)) (n-i) := by
  rw [count_split hk,Finset.sum_range_succ]
  simp only [Nat.sub_self,count_zero,mul_one]
  rw [add_comm]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i hi ho
  have hi' := Finset.mem_range.mp hi
  have hbudget : k-(i+1)=0 := by
    have ho' : k-1 ≤ i := by simpa using ho
    omega
  have hlen : n-i = (n-i-1)+1 := by omega
  rw [hbudget,hlen,count_no_budget,mul_zero]

private lemma count_single {k : ℕ} (hk : 0 < k) : count k 1 = 1 := by
  simpa [count_zero] using count_split (n := 0) hk

private lemma count_pair {k : ℕ} (hk : 2 ≤ k) : count k 2 = 2 := by
  rw [count_split (n := 1) (by omega : 0<k)]
  norm_num [Finset.sum_range_succ,count_single (by omega : 0<k),count_single (by omega : 0<k-1),count_zero]

private lemma count_one (n : ℕ) : count 1 n = 1 := by
  induction n with
  | zero => exact count_zero _
  | succ n ih =>
    rw [count_step (k := 1) (by decide) (by omega)]
    simpa using ih

private lemma count_two (n : ℕ) (hn : 1 ≤ n) : count 2 n = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact count_single (by decide)
    | succ n =>
      rw [count_step (k := 2) (by decide) (by omega), ih (by omega)]
      norm_num [Finset.sum_range_succ,count_zero,count_one]

private lemma count_three (n : ℕ) (hn : 2 ≤ n) :
    2*(count 3 n : ℤ) = (n:ℤ)*(n+1)-2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=1
    · subst n
      rw [count_pair (by decide : 2 ≤ 3)]
      norm_num
    · have hn' : 2≤n := by omega
      rw [count_step (k := 3) (by decide) (by omega)]
      norm_num [Finset.sum_range_succ,count_zero,count_single (by decide : 0<3),count_one,count_two n (by omega)]
      linear_combination ih hn'

private lemma count_four (n : ℕ) (hn : 3 ≤ n) :
    6*(count 4 n : ℤ) = ((n:ℤ)+3)*((n:ℤ)^2-4) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=2
    · subst n
      rw [count_split (n := 2) (by decide : 0<4)]
      norm_num [Finset.sum_range_succ,count_zero,count_single (by decide : 0<4),
        count_single (by decide : 0<2),count_pair (by decide : 2≤4),count_pair (by decide : 2≤3)]
    · have hn' : 3≤n := by omega
      rw [count_step (k := 4) (by decide) (by omega)]
      norm_num [Finset.sum_range_succ,count_zero,count_single (by decide : 0<4),
        count_pair (by decide : 2≤4),count_one,count_two (n-1) (by omega)]
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      linear_combination ih hn' + 3*count_three n (by omega)

private lemma closedForm (n : ℕ) (hn : 3 ≤ n) :
    A212346 n = (n+3)*(n^2-4)/6 := by
  rw [coeff_as_count]
  have h := count_four n hn
  have hn' : 4 ≤ n^2 := by nlinarith
  have e : 6*count 4 n = (n+3)*(n^2-4) := by
    exact_mod_cast (by rw [Nat.cast_sub hn']; exact h :
      (6 : ℤ)*(count 4 n : ℤ) = ((n:ℤ)+3)*((n^2-4:ℕ):ℤ))
  omega

private lemma recurrence (n : ℕ) (hn : 6 < n) :
    (A212346 n : ℤ) = 4*(A212346 (n-1):ℤ)-6*(A212346 (n-2):ℤ)+
      4*(A212346 (n-3):ℤ)-(A212346 (n-4):ℤ) := by
  simp only [coeff_as_count]
  have h0 := count_four n (by omega)
  have h1 := count_four (n-1) (by omega)
  have h2 := count_four (n-2) (by omega)
  have h3 := count_four (n-3) (by omega)
  have h4 := count_four (n-4) (by omega)
  rw [Nat.cast_sub (by omega : 1≤n)] at h1
  rw [Nat.cast_sub (by omega : 2≤n)] at h2
  rw [Nat.cast_sub (by omega : 3≤n)] at h3
  rw [Nat.cast_sub (by omega : 4≤n)] at h4
  have difference : 6 * ((count 4 n : ℤ) - 4*count 4 (n-1) + 6*count 4 (n-2) -
      4*count 4 (n-3) + count 4 (n-4)) = 0 := by
    linear_combination h0-4*h1+6*h2-4*h3+h4
  omega

open PowerSeries

private lemma generating :
    ((X-(1:PowerSeries ℤ))^4*gfA212346) =
      2*X^6-5*X^5+3*X^4-X^3+4*X^2-3*X+1 := by
  have left :
      ((X-(1:PowerSeries ℤ))^4*gfA212346) =
        X^4*gfA212346 - PowerSeries.C 4*(X^3*gfA212346) +
        PowerSeries.C 6*(X^2*gfA212346) - PowerSeries.C 4*(X^1*gfA212346) +
        gfA212346 := by simp only [map_ofNat]; ring
  have right : (2*X^6-5*X^5+3*X^4-X^3+4*X^2-3*X+1 : PowerSeries ℤ) =
      PowerSeries.C 2*X^6-PowerSeries.C 5*X^5+PowerSeries.C 3*X^4-X^3+
        PowerSeries.C 4*X^2-PowerSeries.C 3*X+1 := by simp only [map_ofNat]
  rw [left,right]
  apply PowerSeries.ext
  intro n
  by_cases h : 6 < n
  · have hne : ∀ k ≤ 6, n ≠ k := by intro k hk; omega
    simp only [map_add,map_sub,PowerSeries.coeff_X_pow_mul',if_pos (show 4≤n by omega),
      if_pos (show 3≤n by omega),if_pos (show 2≤n by omega),if_pos (show 1≤n by omega),
      PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,PowerSeries.coeff_X,
      PowerSeries.coeff_one,if_neg (hne 6 (by decide)),if_neg (hne 5 (by decide)),
      if_neg (hne 4 (by decide)),if_neg (hne 3 (by decide)),if_neg (hne 2 (by decide)),
      if_neg (hne 1 (by decide)),if_neg (hne 0 (by decide)),mul_zero,add_zero,sub_zero,
      gfA212346,PowerSeries.coeff_mk]
    rw [recurrence n h]
    ring
  · have a0 : A212346 0 = 1 := by rw [coeff_as_count,count_zero]
    have a1 : A212346 1 = 1 := by rw [coeff_as_count,count_single (by decide : 0<4)]
    have a2 : A212346 2 = 2 := by rw [coeff_as_count,count_pair (by decide : 2≤4)]
    have a3 : A212346 3 = 5 := closedForm 3 (by decide)
    have a4 : A212346 4 = 14 := closedForm 4 (by decide)
    have a5 : A212346 5 = 28 := closedForm 5 (by decide)
    have a6 : A212346 6 = 48 := closedForm 6 (by decide)
    simp only [map_add,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow,PowerSeries.coeff_X,PowerSeries.coeff_one,
      gfA212346,PowerSeries.coeff_mk]
    interval_cases n <;> norm_num [a0,a1,a2,a3,a4,a5,a6]

end OMA.Avoiding132

open OMA.Avoiding132 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212346.main :=
  ⟨closedForm,recurrence,generating⟩
