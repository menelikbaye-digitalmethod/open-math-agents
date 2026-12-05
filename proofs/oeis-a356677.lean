import OMAStatements.S_oeis_a356677
-- OEIS A356677 (Sudharsan Rajendiran); formalization after Berera et al., arXiv:2210.00508.
namespace OMA.S_oeis_a356677

namespace UnitedLeft
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_mono (k : ℕ) (w : List ℕ) (h : EndsSq w) : EndsSq (k::w) := by
  obtain ⟨l,hl,hw,he⟩ := h
  refine ⟨l, hl, by simp; omega, ?_⟩
  simp only [List.length_cons]
  rw [show w.length + 1 - l = (w.length - l)+1 by omega,
    show w.length + 1 - 2*l = (w.length - 2*l)+1 by omega]
  simpa using he
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_new (k : ℕ) (w : List ℕ) (h : EndsSq (k::w)) (hw : ¬ EndsSq w) :
    ∃ l, 0 < l ∧ 2*l = w.length+1 ∧ w.drop (l-1) = (k::w).take l := by
  obtain ⟨l,hl,hn,he⟩ := h
  simp only [List.length_cons] at hn he
  by_cases ha : 2*l ≤ w.length
  · exfalso; apply hw; refine ⟨l,hl,ha,?_⟩
    rw [show w.length+1-l = (w.length-l)+1 by omega,
      show w.length+1-2*l = (w.length-2*l)+1 by omega] at he
    simpa using he
  · refine ⟨l,hl,by omega,?_⟩
    rw [show w.length+1-l = (l-1)+1 by omega, show w.length+1-2*l=0 by omega] at he
    simpa using he
def Good (k : ℕ) (w : List ℕ) : Prop := ∀ j, w[j]? = some k → w[j+1]? ≠ some 1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem safe_prepend {k : ℕ} {w : List ℕ} (hk : 2 < k) (h1 : w[0]? = some 1) (hg : Good k w) (hs : ¬ EndsSq w) : ¬ EndsSq (k::w) := by
  intro h
  obtain ⟨l,hl,_,he⟩ := ends_new k w h hs
  have ha := congrArg (fun z : List ℕ => z[0]?) he
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hl, List.getElem?_cons_zero] at ha
  have hl2 : 1 < l := by
    by_contra! hn
    have : l=1 := by omega
    subst l; simp at ha; rw [h1] at ha; simp at ha; omega
  have hb := congrArg (fun z : List ℕ => z[1]?) he
  simp only [List.getElem?_drop, List.getElem?_take_of_lt hl2, List.getElem?_cons_succ] at hb
  exact hg _ ha (hb.trans h1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem next_ok (w : List ℕ) : ¬ EndsSq (w ++ [next w]) := by
  apply Nat.sInf_mem (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
  refine ⟨w.sum + 1, ?_⟩
  intro ⟨l, hl, hn, he⟩
  simp only [List.length_append, List.length_singleton] at he hn
  have e := congrArg (fun t : List ℕ => t[l-1]?) he
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at e
  rw [show w.length+1-l+(l-1)=w.length by omega, List.getElem?_append_right (by omega), Nat.sub_self] at e
  rw [List.getElem?_append_left (by omega)] at e
  simp only [List.getElem?_cons_zero] at e
  have hh := List.mem_of_getElem? e.symm
  have := List.le_sum_of_mem hh
  omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem next_cons_eq {w : List ℕ} {k : ℕ} (hs : ¬ EndsSq (k::(w ++ [next w]))) : next (k::w) = next w := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {m : ℕ | ¬ EndsSq ((k::w) ++ [m])}) hs
  · apply Nat.sInf_le (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
    intro he; exact next_ok (k::w) (ends_mono k _ he)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem len_one (n : ℕ) : (word [1] n).length = n+1 := by
  induction n with | zero => rfl | succ n ih => simp [word, ih]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem first_one (n : ℕ) : (word [1] n)[0]? = some 1 := by
  induction n with | zero => rfl | succ n ih => rw [word, List.getElem?_append_left (show 0 < (word [1] n).length by rw [len_one]; omega)]; exact ih
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem of_good (HG : ∀ k, 2 < k → ∀ n, Good k (word [1] n)) : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
  intro k hk
  have he : ∀ n, word [k,1] n = k :: word [1] n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have h := safe_prepend hk (first_one (n+1)) (HG _ hk _) (next_ok (word [1] n))
      simp only [word, ih, next_cons_eq h, List.cons_append]
  intro i
  simp only [s, he, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [word, List.getElem?_append_left (by rw [len_one]; omega)]

def scan : ℕ → List ℕ → Bool
  | _, [] => true
  | p, x::w => (!(decide (2 < p) && decide (x = 1))) && scan x w
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scan_cat {u v : List ℕ} {p : ℕ} (hu : scan p u) (hv : ∀ q, scan q v) : scan p (u++v) := by
  induction u generalizing p with
  | nil => exact hv p
  | cons a u ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hu ⊢; exact ⟨hu.1, ih hu.2⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scan_good {u : List ℕ} {p k : ℕ} (hs : scan p u) (hk : 2 < k) : Good k u := by
  induction u generalizing p with
  | nil => simp [Good]
  | cons a w ih =>
    simp only [scan, Bool.and_eq_true] at hs
    intro j hj; cases j with
    | zero => simp at hj; subst a; cases w with
              | nil => simp
              | cons b w => simp [scan, hk] at hs; simpa using hs.2.1
    | succ j => exact ih hs.2 j hj
def pairs : List ℕ → List ℕ
  | [] => []
  | x::xs => 0::(x+1)::pairs xs
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scan_pairs (p) (xs) : scan p (pairs xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simpa [pairs, scan] using ih (x+1)
def liftLast (xs : List ℕ) := xs.modifyLast (·+1)
def ruler : ℕ → List ℕ
  | 0 => [0]
  | n+1 => pairs (ruler n)
def positiveCode (b : List ℕ) : ℕ → List ℕ
  | 0 => let h := b ++ ruler 3; h ++ [0,1,2,0,1] ++ h
  | n+1 => let h := liftLast (positiveCode b n) ++ ruler (n+4); h ++ [0,1,2,0,1] ++ h
def morph (z b : List ℕ) : ℕ → List ℕ
  | 0 => z
  | n+1 => pairs (positiveCode b n)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scan_morphic (p) (z b u : List ℕ) (hz : ∀ q, scan q z) : scan p (u.flatMap (morph z b)) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons]; apply scan_cat _ ih
    cases a with
    | zero => exact hz p
    | succ n => exact scan_pairs p _
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scan_of_prefix {a b : List ℕ} {p} (h : a <+: b) (hs : scan p b) : scan p a := by
  obtain ⟨t,rfl⟩ := h
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hs ⊢; exact ⟨hs.1, ih hs.2⟩

def Peak (w : List ℕ) (m : ℕ) := ∃ u, w = u ++ [m] ∧ ∀ x ∈ u, x ≤ m
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_mem {w m} (h : Peak w m) : ∀ x ∈ w, x ≤ m := by
  obtain ⟨u,rfl,hu⟩ := h
  intro x hx; simp at hx; rcases hx with hx | rfl; exact hu _ hx; rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_app {u v : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) (hv : Peak v m) : Peak (u++v) m := by
  obtain ⟨t,rfl,ht⟩ := hv
  exact ⟨u++t, by simp, by intro x hx; exact (List.mem_append.mp hx).elim (hu x) (ht x)⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pairs_app (u v : List ℕ) : pairs (u++v) = pairs u ++ pairs v := by
  induction u with | nil => rfl | cons x xs ih => simp [pairs,ih]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pairs_le {u : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) : ∀ x ∈ pairs u, x ≤ m+1 := by
  induction u with
  | nil => simp [pairs]
  | cons x xs ih => simp only [List.mem_cons, forall_eq_or_imp] at hu; simpa [pairs] using And.intro hu.1 (ih hu.2)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_pairs {u m} (h : Peak u m) : Peak (pairs u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨pairs v ++ [0], ?_, ?_⟩
  · simp [pairs_app,pairs]
  · intro x hx; simp at hx; rcases hx with hx | rfl; exact pairs_le hv _ hx; omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_ruler (n) : Peak (ruler n) n := by
  induction n with | zero => exact ⟨[], rfl, by simp⟩ | succ n ih => exact pk_pairs ih
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_lift {u m} (h : Peak u m) : Peak (liftLast u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨v, ?_, fun x hx => Nat.le_succ_of_le (hv x hx)⟩
  exact List.modifyLast_concat _ _ _
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_code {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (n) : Peak (positiveCode b n) (n+3) := by
  induction n with
  | zero =>
    have hh := pk_app hb (pk_ruler 3)
    apply pk_app _ hh
    intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact pk_mem hh _ hx
    · simp at hx; omega
  | succ n ih =>
    have hh := pk_app (pk_mem (pk_lift ih)) (pk_ruler (n+4))
    apply pk_app _ hh
    simp only [List.mem_append, forall_eq_or_imp, List.mem_cons,List.not_mem_nil, or_false]
    intro x hx
    rcases hx with hx | hx
    · exact pk_mem hh x (List.mem_append.mpr hx)
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pk_morph {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (z n) : Peak (morph z b (n+1)) (n+4) := pk_pairs (pk_code hb n)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lift_cat (u v : List ℕ) (h : v ≠ []) : liftLast (u ++ v) = u ++ liftLast v := List.modifyLast_append_of_right_ne_nil _ _ _ h
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lift_pairs (w : List ℕ) : liftLast (pairs w) = pairs (liftLast w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    rw [pairs_app, lift_cat _ _ (by simp [pairs]), show liftLast (u ++ [x]) = u ++ [x+1] from List.modifyLast_concat _ _ _, pairs_app]; rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ruler_double (n : ℕ) : ruler (n+1) = ruler n ++ liftLast (ruler n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (ruler (n+1)) = _
    conv_lhs => rw [ih, pairs_app, ← lift_pairs]
    rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ruler_ne (n : ℕ) : ruler n ≠ [] := by
  obtain ⟨t,h,_⟩ := pk_ruler n; simp [h]
def big (b : List ℕ) (n : ℕ) := pairs (positiveCode b n)
def center : List ℕ := [0,1,0,2,0,3,0,1,0,2]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem big_step (b n) : big b (n+1) = (liftLast (big b n) ++ ruler (n+5)) ++ center ++ (liftLast (big b n) ++ ruler (n+5)) := by
  simp only [big, positiveCode,pairs_app, lift_pairs]; rfl
def rot : List ℕ := [0,1,0,2,0,1]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem border_all {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ v) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem border_base (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [2,0,1,0,3]) 0) = u ++ v := by
  let b := d ++ [2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨(h ++ center) ++ pairs d, pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_twice (p t : List ℕ) (h : t ≠ []) : EndsSq (p ++ t ++ t) := by
  refine ⟨t.length, by have := List.length_pos_iff.mpr h; omega, by simp; omega, ?_⟩
  simp only [List.length_append]
  rw [show p.length+t.length+t.length-t.length = (p++t).length by simp, List.drop_left,
    show p.length+t.length+t.length-2*t.length = p.length by omega, List.append_assoc,List.drop_left,List.take_left]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem blocked_rot (d : List ℕ) (n : ℕ) : EndsSq ((liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) ++ rot) := by
  obtain ⟨u,v,hr,hb⟩ := border_all (border_base d) n
  rw [hr,hb]; simpa only [List.append_assoc] using ends_twice u (v++rot) (by simp [rot])

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem border_sharp {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ (2::v)) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ (2::v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem base_sharp (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [1,2,0,1,0,3]) 0) = u ++ (2::v) := by
  let b := d ++ [1,2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨((h ++ center) ++ pairs d) ++ [0], pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc,pairs]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem not_suffix (d : List ℕ) (n : ℕ) : ¬ ruler (n+5) <:+ liftLast (big (d++[1,2,0,1,0,3]) n) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  rintro ⟨p,he⟩
  rw [hr,hb] at he
  have e : (p ++ rot) ++ v = (u ++ [2]) ++ v := by simpa [List.append_assoc] using he
  have hh := congrArg List.getLast? (List.append_cancel_right e)
  simp [rot] at hh

def NoSq (w : List ℕ) := ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → False
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cross37 {u v : List ℕ} (hu : NoSq u) (hv : NoSq v) {a p : ℕ}
    (hp : 0 < p) (hb : a+2*p ≤ (u++v).length)
    (h : ∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) : a < u.length ∧ u.length < a+2*p := by
  simp only [List.length_append] at hb
  constructor
  · by_contra! ha
    apply hv (a-u.length) p hp (by omega)
    intro i hi hj
    have e := h (u.length+i) (by omega) (by omega)
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
    simpa [Nat.add_assoc] using e
  · by_contra! ha
    apply hu a p hp ha
    intro i hi hj
    simpa only [List.getElem?_append_left (show i < u.length by omega),List.getElem?_append_left (show i+p < u.length by omega)] using h i hi hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem paired37 {w : List ℕ} {a p j : ℕ} (hp : 0 < p) (hj : a ≤ j) (hk : j < a+2*p)
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
    ∃ i, a ≤ i ∧ i < a+2*p ∧ (i+p=j ∨ j+p=i) ∧ w[i]? = w[j]? := by
  by_cases e : j < a+p
  · exact ⟨j+p,by omega,by omega,Or.inr rfl,(h j hj e).symm⟩
  · refine ⟨j-p,by omega,by omega,Or.inl (by omega),?_⟩
    simpa only [Nat.sub_add_cancel (show p ≤ j by omega)] using h (j-p) (by omega) (by omega)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem marker_join {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (eu : u.length ≠ 0) (ev : v.length ≠ 0)
    (endU : (u++v)[u.length-1]? = some m)
    (onlyM : ∀ i, (u++v)[i]? = some m → i+1=u.length ∨ i+1=u.length+v.length)
    (hn : ¬ v <:+ u) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨j,hj,hk,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  have he := onlyM j (eq.trans endU)
  simp only [List.length_append] at hb
  have per : p=v.length := by omega
  have mid : a+p=u.length := by omega
  apply hn
  have aux : u.drop a = v := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < p
    · have e := h (a+i) (by omega) (by omega)
      rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show a+i+p-u.length=i by omega] at e
      simpa only [List.getElem?_drop] using e
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  exact aux ▸ List.drop_suffix a u

def TopEnd (w : List ℕ) (m : ℕ) := ∃ t, w=t++[m] ∧ ∀ x ∈ t, x < m
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem top_at {w m} (h : TopEnd w m) : w[w.length-1]? = some m := by
  obtain ⟨t,rfl,_⟩ := h; simp
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem top_only {w m} (h : TopEnd w m) {i : ℕ} (e : w[i]? = some m) : i+1=w.length := by
  obtain ⟨t,rfl,ht⟩ := h
  by_cases hi : i<t.length
  · rw [List.getElem?_append_left hi] at e
    exact False.elim ((Nat.lt_irrefl _) (ht _ (List.mem_of_getElem? e)))
  · by_contra hn
    simp only [List.length_append,List.length_singleton] at hn
    rw [List.getElem?_eq_none (by simp; omega)] at e; contradiction
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem top_ruler (n : ℕ) : TopEnd (ruler n) n := by
  induction n with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := ih
    rw [ruler_double,ht,show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    refine ⟨(t++[n])++t,by simp,?_⟩
    intro x hx; simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|rfl)|h <;> first | omega | exact Nat.lt_succ_of_lt (hh _ h)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem single_join {u v : List ℕ} {m} (hu : NoSq u) (hv : NoSq v) (top : TopEnd u m) (absent : m ∉ v) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨i,_,_,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  rw [List.getElem?_append_left (show u.length-1 < u.length by omega),top_at top] at eq
  by_cases hi : i<u.length
  · rw [List.getElem?_append_left hi] at eq; have := top_only top eq; omega
  · rw [List.getElem?_append_right (by omega)] at eq; exact absent (List.mem_of_getElem? eq)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem raise_safe {t : List ℕ} {m : ℕ} (h : NoSq (t++[m])) (hn : m+1 ∉ t) : NoSq (t++[m+1]) := by
  intro a p hp hb eq
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ t.length
  · apply h a p hp (by simp; omega)
    intro i ha hi
    simpa only [List.getElem?_append_left (show i<t.length by omega),List.getElem?_append_left (show i+p<t.length by omega)] using eq i ha hi
  · have hh := eq (t.length-p) (by omega) (by omega)
    rw [show t.length-p+p=t.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at hh
    simp at hh; exact hn (List.mem_of_getElem? hh)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ruler_safe (n : ℕ) : NoSq (ruler n) := by
  induction n with
  | zero => intro a p hp hb; change a+2*p ≤ 1 at hb; omega
  | succ n ih =>
    rw [ruler_double]
    refine single_join ih ?_ (top_ruler n) ?_
    all_goals obtain ⟨t,ht,hh⟩ := top_ruler n; rw [ht, show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    · rw [ht] at ih; apply raise_safe ih; intro hm; have := hh _ hm; omega
    · simp; intro hm; exact (Nat.lt_irrefl _) (hh _ hm)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem join_tops {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (ht : TopEnd u m) (hs : TopEnd v m) (hn : ¬ v <:+ u) : NoSq (u++v) := by
  have eu : u.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := ht; simp
  have ev : v.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := hs; simp
  refine marker_join (m:=m) hu hv eu ev ?_ ?_ hn
  · rw [List.getElem?_append_left (by omega),top_at ht]
  · intro i hi; by_cases e : i < u.length
    · rw [List.getElem?_append_left e] at hi; exact Or.inl (top_only ht hi)
    · rw [List.getElem?_append_right (by omega)] at hi; have := top_only hs hi; right; omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem stepOne37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq ((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) := by
  refine join_tops ih (ruler_safe _) ?_ (top_ruler _) ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h; omega
    · have := ht x h; omega
  · obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
    rintro ⟨p,he⟩; rw [hr,hb] at he
    have e : (p ++ rot) ++ v = ((center ++ u) ++ [2]) ++ v := by simpa [List.append_assoc] using he
    have hh := congrArg List.getLast? (List.append_cancel_right e); simp [rot] at hh

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem two_defects {w : List ℕ} {a p j t : ℕ}
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
    (m1 : a ≤ j) (m2 : j < a+p) (before : t ≤ j) (after : j ≤ t+p)
    (d1 : w[t]? ≠ w[t+p]?) (d2 : w[t+p]? ≠ w[t+p+p]?) : False := by
  by_cases e : a ≤ t
  · exact d1 (h t e (by omega))
  · exact d2 (h (t+p) (by omega) (by omega))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem extend37 {u v c : List ℕ} {m t : ℕ} (hs : NoSq (u++v)) (hc : NoSq c)
    (ht : TopEnd u m) (hv : TopEnd v m) (hn : m ∉ c)
    (before : t < u.length) (after : u.length ≤ t+v.length+1)
    (d1 : ((u++v)++c)[t]? ≠ ((u++v)++c)[t+v.length]?)
    (d2 : ((u++v)++c)[t+v.length]? ≠ ((u++v)++c)[t+v.length+v.length]?) : NoSq ((u++v)++c) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hs hc hp hb h
  let b := (u++v).length-1
  have ve : 0 < v.length := by obtain ⟨q,rfl,_⟩ := hv; simp
  have be : b+1=u.length+v.length := by simp [b];omega
  have atb : ((u++v)++c)[b]? = some m := by
    rw [List.getElem?_append_left (by dsimp [b];omega),List.getElem?_append_right (by omega),show b-u.length=v.length-1 by omega,top_at hv]
  obtain ⟨i,ha,hi,dist,eq⟩ := paired37 (j:=b) hp (by dsimp [b];omega) (by dsimp [b];omega) h
  have em := eq.trans atb
  have ei : i < (u++v).length := by
    by_contra! e; rw [List.getElem?_append_right e] at em; exact hn (List.mem_of_getElem? em)
  rw [List.getElem?_append_left ei] at em
  by_cases e : i < u.length
  · rw [List.getElem?_append_left e] at em; have hm := top_only ht em
    have ep : p=v.length := by omega
    subst p
    apply two_defects (j:=i) h ha (by omega) (by omega) (by omega) d1 d2
  · rw [List.getElem?_append_right (by omega)] at em; have hm := top_only hv em; omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem center_safe : NoSq center := by
  intro a p hp hb h
  change a+2*p ≤ 10 at hb
  have ha : a ≤ 8 := by omega
  have hp' : p ≤ 5 := by omega
  interval_cases a <;> interval_cases p <;> first | omega | exact absurd (h 0 (by decide) (by decide)) (by decide) | exact absurd (h 1 (by decide) (by decide)) (by decide) | exact absurd (h 2 (by decide) (by decide)) (by decide) | exact absurd (h 3 (by decide) (by decide)) (by decide) | exact absurd (h 4 (by decide) (by decide)) (by decide) | exact absurd (h 5 (by decide) (by decide)) (by decide) | exact absurd (h 6 (by decide) (by decide)) (by decide) | exact absurd (h 7 (by decide) (by decide)) (by decide) | exact absurd (h 8 (by decide) (by decide)) (by decide) | exact absurd (h 9 (by decide) (by decide)) (by decide) 

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem stepTwo37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) ++ center) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  refine extend37 (t:=(center++u).length) (stepOne37 d n hB ih) center_safe ?_ (top_ruler _) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h <;> omega
    · have := ht x h <;> omega
  · simp [center] <;> omega
  · rw [hb]; simp <;> omega
  · rw [hb,hr]; simp [rot] <;> omega
  all_goals
    rw [hb,hr]
    let q := center++u
    have ep : (rot++v).length=6+v.length := by simp [rot] <;> omega
    have ea : center ++ (u ++ 2::v) = q ++ (2::v) := by simp [q]
    rw [ea,ep]
    have e0 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length]? = some 2 := by simp [List.getElem?_append_left,List.getElem?_append_right]
    have e1 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)]? = some 1 := by
      rw [List.getElem?_append_left (by simp [rot] <;> omega),List.getElem?_append_right (by simp <;> omega),show q.length+(6+v.length)-(q++2::v).length=5 by simp <;> omega,List.getElem?_append_left (by decide : 5 < rot.length)];rfl
    have e2 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)+(6+v.length)]? = some 3 := by
      rw [List.getElem?_append_right (by simp [rot] <;> omega),show q.length+(6+v.length)+(6+v.length)-((q++2::v)++(rot++v)).length=5 by simp [rot] <;> omega];rfl
    first | rw [e0,e1]; decide | rw [e1,e2]; decide

def BadPair (w : List ℕ) (j p : ℕ) := ∃ t z,
  t ≤ j ∧ j ≤ z ∧ z ≤ t+p ∧ w[t]? ≠ w[t+p]? ∧ w[z]? ≠ w[z+p]?
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem no_bad_half {w a p j} (h : ∀ i : ℕ, a ≤ i → i < a+p → (w : List ℕ)[i]? = w[i+p]?)
    (e : a ≤ j) (f : j < a+p) (q : BadPair w j p) : False := by
  obtain ⟨t,z,ht,hz,hp,d1,d2⟩ := q
  by_cases k : a ≤ t
  · exact d1 (h t k (by omega))
  · exact d2 (h z (by omega) (by omega))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem three_markers {w : List ℕ} {j k l m : ℕ} (jk : j < k) (kl : k < l)
    (short : w.length < 2*(l-j))
    (marks : ∀ i, w[i]? = some m ↔ i=j ∨ i=k ∨ i=l)
    (def1 : BadPair w j (k-j)) (def2 : BadPair w k (l-k))
    (seg : ∀ a p, 0 < p → a+2*p ≤ w.length →
      (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m) : NoSq w := by
  intro a p hp hb h
  obtain ⟨i,ha,hi,hm⟩ := seg a p hp hb h
  obtain ⟨i',ha',hi',dist,eq⟩ := paired37 hp ha hi h
  have mm := (marks i').mp (eq.trans hm)
  have ii := (marks i).mp hm
  have f1 : p=k-j → a ≤ j → j < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def1
  have f2 : p=l-k → a ≤ k → k < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def2
  rcases ii with he|he|he <;> rcases mm with he'|he'|he' <;> first | omega | (apply f1 <;> omega) | (apply f2 <;> omega)

def Marked (w : List ℕ) (m : ℕ) := ∀ a p, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem marked_sf {w m} (hs : NoSq w) : Marked w m := fun _ _ hp hb h => (hs _ _ hp hb h).elim
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem marked_cat {u v m} (hu : Marked u m) (hv : Marked v m)
    (endM : u[u.length-1]? = some m) : Marked (u++v) m := by
  intro a p hp hb h
  simp only [List.length_append] at hb
  by_cases hl : a+2*p ≤ u.length
  · obtain ⟨i,ha,hi,hm⟩ := hu a p hp hl (fun i e f => by simpa only [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)] using h i e f)
    exact ⟨i,ha,hi,by rw [List.getElem?_append_left (by omega),hm]⟩
  by_cases hr : u.length ≤ a
  · obtain ⟨i,ha,hi,hm⟩ := hv (a-u.length) p hp (by omega) (by
      intro j e f; have eq := h (u.length+j) (by omega) (by omega)
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at eq
      simpa [Nat.add_assoc] using eq)
    exact ⟨u.length+i,by omega,by omega,by simpa [List.getElem?_append_right] using hm⟩
  · exact ⟨u.length-1,by omega,by omega,by rw [List.getElem?_append_left (by omega),endM]⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noSq_prefix {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
  intro a p hp hb he; apply h a p hp (by simp; omega)
  intro i hi hj; rw [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)]; exact he i hi hj

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem top_loc {w : List ℕ} {m i} (t : TopEnd w m) : w[i]? = some m ↔ i+1=w.length := by
  refine ⟨top_only t,fun e => ?_⟩; rw [show i=w.length-1 by omega];exact top_at t
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last_cat_at {u v : List ℕ} {m} (hv : TopEnd v m) : (u++v)[(u++v).length-1]?=some m := by
  have e : 0<v.length := by obtain ⟨q,rfl,_⟩ := hv;simp
  rw [List.getElem?_append_right (by simp;omega), show (u++v).length-1-u.length=v.length-1 by simp;omega];exact top_at hv
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem triple_join {A B C : List ℕ} {m : ℕ} (a : NoSq A) (b : NoSq B) (c : NoSq C)
    (ta : TopEnd A m) (tb : TopEnd B m) (nc : m ∉ C) (len : C.length < B.length)
    (d1 : BadPair (((A++B)++A)++C) (A.length-1) B.length)
    (d2 : BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length) : NoSq (((A++B)++A)++C) := by
  have ea : 0<A.length := by obtain ⟨q,rfl,_⟩ := ta;simp
  have eb : 0<B.length := by omega
  let j:=A.length-1
  let k:=A.length+B.length-1
  let l:=A.length+B.length+A.length-1
  refine three_markers (m:=m) (j:=j) (k:=k) (l:=l) (by dsimp [j,k];omega) (by dsimp [k,l];omega) (by simp [j,l];omega) ?_ (by simpa only [show k-j=B.length by dsimp [j,k];omega] using d1) (by simpa only [show l-k=A.length by dsimp [k,l];omega] using d2) ?_
  · intro i; dsimp [j,k,l]
    by_cases h1 : i < ((A++B)++A).length
    · rw [List.getElem?_append_left h1];simp only [List.length_append] at h1
      by_cases h2 : i < (A++B).length
      · rw [List.getElem?_append_left h2];simp only [List.length_append] at h2
        by_cases h3 : i < A.length
        · rw [List.getElem?_append_left h3,top_loc ta];omega
        · rw [List.getElem?_append_right (by omega),top_loc tb];omega
      · rw [List.getElem?_append_right (by omega),top_loc ta];simp only [List.length_append] at *;omega
    · rw [List.getElem?_append_right (by omega)];simp only [List.length_append] at h1
      constructor
      · intro h;exact (nc (List.mem_of_getElem? h)).elim
      · omega
  · exact marked_cat (marked_cat (marked_cat (marked_sf a) (marked_sf b) (top_at ta)) (marked_sf a) (last_cat_at tb)) (marked_sf c) (last_cat_at ta)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem pair_defects {A B C u v : List ℕ}
    (ha : A=(center++u)++2::v) (hb : B=rot++v) (hc : C[5]?=some 1) :
    BadPair (((A++B)++A)++C) (A.length-1) B.length ∧
    BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length := by
  let w:=((A++B)++A)++C
  let a:=A.length
  let b:=B.length
  let t:=(center++u).length
  have al : a=t+1+v.length := by simp [a,t,ha] <;> omega
  have bl : b=6+v.length := by simp [b,hb,rot] <;> omega
  have tl : 10 ≤ t := by simp [t,center]
  have at0 : A[t]? = some 2 := by rw [ha,List.getElem?_append_right (show (center++u).length ≤ t from Nat.le_refl _ )];simp [t]
  have at5 : A[5]?=some 3 := by rw [ha,List.getElem?_append_left (by change 5<t <;> omega),List.getElem?_append_left (by decide : 5<center.length)];rfl
  have bt5 : B[5]?=some 1 := by rw [hb,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  have la : A.length=a := rfl
  have lb : B.length=b := rfl
  have w1 : w[t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by omega),at0]
  have w2 : w[a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by omega),show a+5-A.length=5 by omega,bt5]
  have w3 : w[a+b+5]?=some 3 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+5-(A++B).length=5 by simp [la,lb],at5]
  have w4 : w[a+b+t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+t-(A++B).length=t by simp [la,lb],at0]
  have w5 : w[a+b+a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+a+5-((A++B)++A).length=5 by simp [la,lb] <;> omega,hc]
  change BadPair w (a-1) b ∧ BadPair w (a+b-1) a
  constructor
  · refine ⟨t,a+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w1,show t+b=a+5 by omega,w2];decide
    · rw [w2,show a+5+b=a+b+5 by omega,w3];decide
  · refine ⟨a+5,a+b+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w2,show a+5+a=a+b+t by omega,w4];decide
    · rw [w3,show a+b+5+a=a+b+a+5 by omega,w5];decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem append_fresh37 {w : List ℕ} {x} (h : NoSq w) (hn : x ∉ w) : NoSq (w++[x]) := by
  intro a p hp hb he
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ w.length
  · apply h a p hp e;intro i ha hi
    simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using he i ha hi
  · have eq := he (w.length-p) (by omega) (by omega)
    rw [show w.length-p+p=w.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at eq
    simp at eq;exact hn (List.mem_of_getElem? eq)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ruler_len37 (n : ℕ) : 32 ≤ (ruler (n+5)).length := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,List.length_append];omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem induction37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) (n+1))) := by
  let D:=d++[1,2,0,1,0,3]; let A:=center++liftLast (big D n);let B:=ruler (n+5)
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  have ha : A=(center++u)++2::v := by simp [A,D,hb]
  obtain ⟨preB,hc,ltc⟩ := top_ruler (n+5)
  change B=preB++[n+5] at hc
  have tc : TopEnd A (n+5) := by
    obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big D n = _ at e
    unfold A;rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h;omega
    · have := ht x h; omega
  have le : 5 < preB.length := by have hh := ruler_len37 n;change 32 ≤ B.length at hh;rw [hc,List.length_append,List.length_singleton] at hh;omega
  have fifth : preB[5]?=some 1 := by
    rw [← List.getElem?_append_left (l₂:=[n+5]) le,←hc];change (ruler (n+5))[5]? = _
    rw [hr,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  obtain ⟨d1,d2⟩ := pair_defects ha hr fifth
  have sb : NoSq B := ruler_safe _
  have sc : NoSq preB := noSq_prefix (hc ▸ sb)
  have st := triple_join ih sb sc tc (top_ruler _) (fun h => (Nat.lt_irrefl _) (ltc _ h)) (show preB.length < B.length by simp [hc]) d1 d2
  have bound : ∀ x ∈ A, x ≤ n+5 := by obtain ⟨t,ht,hh⟩ := tc;rw [ht];intro x h;rcases List.mem_append.mp h with h|h;exact (hh x h).le;simpa using (List.mem_singleton.mp h).le
  have nb : n+6 ∉ B := by intro h;have := pk_mem (pk_ruler (n+5)) _ h;omega
  have na : n+6 ∉ A := fun h => by have := bound _ h;omega
  have nc : n+6 ∉ preB := fun h => by have := ltc _ h;omega
  change NoSq (((A++B)++A)++preB) at st
  have res := append_fresh37 st (x:=n+6) (by simpa [List.mem_append,na,nb,nc])
  change NoSq (center++liftLast (big D (n+1)))
  rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
  change NoSq (center ++ (((liftLast (big D n) ++ B) ++ center) ++ (liftLast (big D n) ++ liftLast B)))
  have el : liftLast B=preB++[n+6] := by rw [hc];exact List.modifyLast_concat _ _ _
  rw [el];simpa only [A,List.append_assoc] using res

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem end_guard38 {u v : List ℕ} {m p₀ : ℕ}
 (hpre : ∀ a p : ℕ, 0 < p → a+2*p < (u++v).length → (∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) → False)
 (hv : NoSq v) (cut : ℕ) (huv : u.length < v.length + 2*cut) (absent : ∀ i, i < u.length → u.length ≤ i+cut → u[i]? ≠ some m) (ht : v[v.length-1]? = some m)
 (hmark : ∀ i, v[i]? = some m → i+1=v.length ∨ i+1+p₀=v.length)
 (hshort : 2*p₀ ≤ v.length) : NoSq (u++v) := by
 intro a p hp hb hs
 by_cases endp : a+2*p = (u++v).length
 · simp only [List.length_append] at endp
   have hm := hs (a+p-1) (by omega) (by omega)
   have pos : v.length > 0 := by
     by_contra! e
     have el : v=[] := List.length_eq_zero_iff.mp (by omega)
     simp [el] at ht
   rw [List.getElem?_append_right (show u.length ≤ a+p-1+p by omega),show a+p-1+p-u.length=v.length-1 by omega,ht] at hm
   have rightp : u.length ≤ a+p-1 := by
     by_contra! hh
     rw [List.getElem?_append_left hh] at hm
     exact absent _ hh (by omega) hm
   rw [List.getElem?_append_right rightp] at hm
   obtain hh | hh := hmark _ hm
   · omega
   · have ep : p=p₀ := by omega
     apply hv (a-u.length) p hp (by omega)
     intro i hi hj
     have e:=hs (u.length+i) (by omega) (by omega)
     rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
     simpa [Nat.add_assoc] using e
 · exact hpre a p hp (by omega) hs

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem suffix38 {u v : List ℕ} (h : NoSq (u++v)) : NoSq v := by
 intro a p hp hb hs
 apply h (u.length+a) p hp (by simp;omega)
 intro i hi hj
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show i+p-u.length=i-u.length+p by omega];apply hs <;> omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem unraise38 {q : List ℕ} {m : ℕ} (h : NoSq (q++[m+1])) :
 ∀ a p : ℕ, 0 < p → a+2*p < (q++[m]).length → (∀ i, a ≤ i → i < a+p → (q++[m])[i]? = (q++[m])[i+p]?) → False := by
 intro a p hp hb hs
 simp only [List.length_append,List.length_singleton] at hb
 apply noSq_prefix h a p hp (by omega)
 intro i hi hj
 simpa only [List.getElem?_append_left (show i<q.length by omega),List.getElem?_append_left (show i+p<q.length by omega)] using hs i hi hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem double38 {A B : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (hh : NoSq (A++B))
 (hr : NoSq (liftLast (((A++B)++center)++(A++B)))) : NoSq (((A++B)++center)++(A++B)) := by
 let H := A++B
 change NoSq ((H++center)++H)
 apply end_guard38 (m:=m) (p₀:=B.length) _ hh 10 (by simp [center,H];omega) _ (last_cat_at tb) _ (by simp [H];omega)
 · obtain ⟨b,eb,_⟩ := tb
   have eq : ((H++center)++H) = (((H++center)++A)++b)++[m] := by simp [H,eb]
   change NoSq (liftLast ((H++center)++H)) at hr
   rw [eq,show liftLast ((((H++center)++A)++b)++[m]) = (((H++center)++A)++b)++[m+1] from List.modifyLast_concat _ _ _] at hr
   rw [eq];exact unraise38 hr
 · intro i _ hi
   have le : H.length ≤ i := by simp only [List.length_append] at hi;change H.length+10 ≤ i+10 at hi;omega
   rw [List.getElem?_append_right le];intro e;exact hm (List.mem_of_getElem? e)
 · intro i e
   change (A++B)[i]? = _ at e
   simp only [H,List.length_append]
   by_cases e1 : i<A.length
   · rw [List.getElem?_append_left e1] at e;right;have := top_only ta e;omega
   · rw [List.getElem?_append_right (by omega)] at e;left;have := top_only tb e;omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lift_len38 (w : List ℕ) : (liftLast w).length = w.length := by
 induction w using List.reverseRecOn with
 | nil => rfl
 | append_singleton u x => rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _];simp
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ruler_le38 (b : List ℕ) (base : 32 ≤ (big b 0).length) (n : ℕ) :
 (ruler (n+5)).length ≤ (liftLast (big b n)).length := by
 induction n with
 | zero => rw [lift_len38];exact base
 | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,lift_len38,big_step];simp only [List.length_append,lift_len38];omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem unraisedSucc38 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
 NoSq (big (d++[1,2,0,1,0,3]) (n+1)) := by
 let b := d++[1,2,0,1,0,3]
 have hs := suffix38 (induction37 d n hB ih)
 rw [big_step] at hs ⊢
 apply double38 (m:=n+5) _ (top_ruler _) (ruler_le38 b base n) (by simp [center]) _ hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x h => by have := ht x h;omega⟩
 · apply suffix38 (u:=center)
   simpa only [List.append_assoc] using stepOne37 d n hB ih

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem odd_guard39 {u : List ℕ} {m : ℕ} (hv : NoSq (u++[m])) (odd : u.length % 2 = 1)
 (hpre : NoSq ((2::u)++[m+1])) : NoSq (2::(u++[m])) := by
 intro a p hp hb hs
 by_cases e : a=0
 · subst a
   simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add] at hb
   have lt : 2*p < ((2::u)++[m]).length := by simp;omega
   exact unraise38 hpre 0 p hp (by simpa using lt) hs
 · apply hv (a-1) p hp (by simp only [List.length_cons] at hb;omega)
   intro i hi hj
   have hh:=hs (i+1) (by omega) (by omega)
   simpa only [List.getElem?_cons_succ,show i+1+p=i+p+1 by omega] using hh
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem twoBig39 {b : List ℕ} (n : ℕ) (hb : ∀ x ∈ b, x ≤ 3)
 (hs : NoSq (big b n)) (raised : NoSq (center++liftLast (big b n))) : NoSq (2::big b n) := by
 obtain ⟨t,e,_⟩ := pk_pairs (pk_code hb n)
 change big b n = t++[n+3+1] at e
 have even (w : List ℕ) : (pairs w).length=2*w.length := by
   induction w with | nil => rfl | cons x xs ih => simp [pairs,ih];omega
 have he := even (positiveCode b n)
 change (big b n).length = _ at he
 rw [e,List.length_append,List.length_singleton] at he
 rw [e] at hs raised ⊢
 apply odd_guard39 hs (by omega)
 rw [show liftLast (t++[n+3+1]) = t++[n+3+1+1] from List.modifyLast_concat _ _ _] at raised
 exact suffix38 (u:=[0,1,0,2,0,3,0,1,0]) (by simpa [center] using raised)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem grounded39 (w : List ℕ) (j : ℕ) : (pairs w)[j]? = some 1 → (pairs w)[j+1]? ≠ some 2 := by
 induction w generalizing j with
 | nil => simp [pairs]
 | cons x w ih => cases j with
                  | zero => simp [pairs]
                  | succ j => cases j with
                              | zero => cases w <;> simp [pairs]
                              | succ j => exact ih j

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem stable39 {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) {k i : ℕ} (base : k < (big b i).length) (n : ℕ) :
 (big b (i+n)).take k = (big b i).take k ∧ k < (big b (i+n)).length := by
 induction n with
 | zero => exact ⟨rfl,base⟩
 | succ n ih =>
   rw [show i+(n+1)=i+n+1 by omega,big_step]
   obtain ⟨t,et,_⟩ := pk_pairs (pk_code hb (i+n))
   change big b (i+n) = _ at et
   rw [et] at ih ⊢
   rw [show liftLast (t++[i+n+3+1]) = t++[i+n+3+1+1] from List.modifyLast_concat _ _ _]
   simp only [List.length_append,List.length_singleton] at ih ⊢
   constructor
   · rw [← ih.1];simp only [List.append_assoc];rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
   · omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem left39 {q v : List ℕ} (hv : NoSq (2::v))
 (ground : ∀ j, v[j]? = some 1 → v[j+1]? ≠ some 2)
 (small : NoSq ((q++[1,2])++v.take (2*(q.length+2)))) : NoSq ((q++[1,2])++v) := by
 let z:=q++[1,2]
 have zl : z.length=q.length+2 := by simp [z]
 intro a p hp hb hs
 change a+2*p ≤ (z++v).length at hb
 change ∀ i, a ≤ i → i<a+p → (z++v)[i]?=(z++v)[i+p]? at hs
 simp only [List.length_append] at hb
 by_cases inside : q.length+1 ≤ a
 · have e : z++v = (q++[1])++(2::v) := by simp [z]
   rw [e] at hs
   apply hv (a-(q.length+1)) p hp (by simp;omega)
   intro j hj hk
   have hh:=hs ((q++[1]).length+j) (by simp;omega) (by simp;omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at hh
   simp only [List.length_append,List.length_singleton] at hh
   convert hh using 2 <;> omega
 by_cases sh : p ≤ z.length
 · change NoSq (z++v.take (2*(q.length+2))) at small
   apply small a p hp (by simp;omega)
   intro i hi hj
   have eq (j : ℕ) (h : j<a+2*p) : (z++v.take (2*(q.length+2)))[j]?=(z++v)[j]? := by
     by_cases c : j<z.length
     · rw [List.getElem?_append_left c,List.getElem?_append_left c]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs _ hi hj
 · have e1:=hs q.length (by omega) (by omega)
   have e2:=hs (q.length+1) (by omega) (by omega)
   rw [List.getElem?_append_left (l₁:=z) (by omega),List.getElem?_append_right (l₁:=z) (by omega)] at e1 e2
   have q1 : z[q.length]?=some 1 := by simp [z]
   have q2 : z[q.length+1]?=some 2 := by simp [z]
   apply ground (q.length+p-z.length) (e1.symm.trans q1)
   rw [show q.length+p-z.length+1=q.length+1+p-z.length by omega];exact e2.symm.trans q2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem large39 (d q : List ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (raised : ∀ n, NoSq (center++liftLast (big (d++[1,2,0,1,0,3]) n)))
 (len : 2*(q.length+2) < (big (d++[1,2,0,1,0,3]) 2).length)
 (finite : NoSq ((q++[1,2])++(big (d++[1,2,0,1,0,3]) 2).take (2*(q.length+2)))) (n : ℕ) :
 NoSq ((q++[1,2])++big (d++[1,2,0,1,0,3]) (2+n)) := by
 apply left39
 · apply twoBig39 _ hB _ (raised _)
   rw [show 2+n=(1+n)+1 by omega];exact unraisedSucc38 d _ hB base (raised _)
 · apply grounded39
 · rw [(stable39 hB len n).1];exact finite

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem prefix_two39 (b : List ℕ) :
    (big b 2).take ((big b 1).length+6) = liftLast (big b 1) ++ rot := by
  let u := liftLast (big b 1)
  have h : (big b 2) = u ++ (ruler 6 ++ (center ++ (u ++ ruler 6))) := by
    rw [big_step b 1]; simp only [u,List.append_assoc]
  rw [h, ← lift_len38 (big b 1)]
  change (u ++ _).take (u.length+6) = _
  rw [List.take_append]; simp only [Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by omega : u.length ≤ u.length+6)]
  have e : (ruler 6 ++ (center ++ (u ++ ruler 6))).take 6 = rot := by rfl
  rw [e]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lift_succ39 (b : List ℕ) (n : ℕ) :
    liftLast (big b (n+1)) = ((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ (liftLast (big b n) ++ liftLast (ruler (n+5))) := by
  rw [big_step, lift_cat _ _ (by simp [ruler_ne]), lift_cat _ _ (ruler_ne _)]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lift_zero39 (b : List ℕ) :
    liftLast (big b 0) = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ liftLast (ruler 4)) := by
  have h : big b 0 = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ ruler 4) := by
    simp only [big,positiveCode,pairs_app]; rfl
  rw [h,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]

def spread37 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 0 else x
  | d+1, n => let z := spread37 x d (n/2); (z ||| (z >>> (n/2))) ||| (if n%2=1 then x >>> (n-1) else 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem spread_sound {x : ℕ} (d n i : ℕ) (h : ∀ t, t<n → x.testBit (i+t) = false) :
    (spread37 x d n).testBit i = false := by
  induction d generalizing n i with
  | zero => by_cases e : n=0
            · simp [spread37,e]
            · simpa [spread37,e] using h 0 (by omega)
  | succ d ih =>
    simp only [spread37,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [ih (n/2) i (by intro t ht;apply h;omega), ih (n/2) (n/2+i) (by
      intro t ht;rw [show n/2+i+t=i+(n/2+t) by omega];apply h;omega)]
    by_cases e : n%2=1
    · simp only [e,if_true,Nat.testBit_shiftRight,Bool.false_or];rw [Nat.add_comm];apply h;omega
    · simp [e]

def plane (k : ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => 2*plane k xs + (if x.testBit k then 1 else 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem plane_bit (k : ℕ) (w : List ℕ) (i : ℕ) :
 (plane k w).testBit i = (w[i]?.getD 0).testBit k := by
 induction w generalizing i with
 | nil => simp [plane]
 | cons x xs ih =>
   cases i with
   | zero => simp only [plane,Nat.testBit_zero,List.getElem?_cons_zero,Option.getD_some]; cases e : x.testBit k <;> simp [e]
   | succ i => simp only [plane,Nat.testBit_succ,List.getElem?_cons_succ]; rw [← ih]; congr 1; split <;> omega
def diff37 (x p : ℕ) := x ^^^ (x >>> p)
def mask37 (x y z p : ℕ) := diff37 x p ||| diff37 y p ||| diff37 z p
def check37 (x y z len p : ℕ) : Bool :=
 let m := ((1 : ℕ) <<< (len-2*p+1))-1
 decide ((spread37 (mask37 x y z p) 12 p &&& m) = m)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem finite_sound (w : List ℕ) (hc : ∀ p, 0 < p → 2*p ≤ w.length → check37 (plane 0 w) (plane 1 w) (plane 2 w) w.length p) :
 ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → (∀ i, a ≤ i → i < a+p → w[i]?=w[i+p]?) → False := by
 intro a p hp hb he
 have hm := of_decide_eq_true (hc p hp (by omega))
 have eq := congrArg (fun x : ℕ => x.testBit a) hm
 simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (show a<w.length-2*p+1 by omega),Bool.and_true] at eq
 have h := spread_sound (x:=mask37 (plane 0 w) (plane 1 w) (plane 2 w) p) 12 p a (by
   intro t ht
   have hd (k : ℕ) : (diff37 (plane k w) p).testBit (a+t) = false := by
     simp only [diff37,Nat.testBit_xor,Nat.testBit_shiftRight,plane_bit,Nat.add_comm p (a+t),he (a+t) (by omega) (by omega),Bool.xor_self]
   simp [mask37,hd])
 simp [h] at eq

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem plane_cat (k : ℕ) (u v : List ℕ) : plane k (u++v) = plane k u + 2^u.length*plane k v := by
 induction u with
 | nil => simp [plane]
 | cons a u ih => simp only [List.cons_append,plane,ih,List.length_cons,pow_succ];ring
def period (x y z n : ℕ) (p : ℕ) := check37 x y z n (p+1)
theorem chunkPass (f : ℕ → Bool) (a l : ℕ) (h : (List.range l).all (fun i => f (a+i))) : ∀ j, a≤j → j<a+l → f j := by
 intro j hj he;simpa only [show a+(j-a)=j by omega] using List.all_eq_true.mp h (j-a) (List.mem_range.mpr (by omega))
theorem chunkJoin {f : ℕ → Bool} {a b c : ℕ} (h : ∀ j, a≤j → j<b → f j) (k : ∀ j, b≤j → j<c → f j) : ∀ j, a≤j → j<c → f j := by
 intro j hj he;by_cases h' : j<b;exact h _ hj h';exact k _ (by omega) he
theorem periodRepair {M0 M1 M2 n p : ℕ} (hp : 0<p) (h : period M0 M1 M2 n (p-1)) : check37 M0 M1 M2 n p := by simpa only [period,show p-1+1=p by omega] using h
inductive Code where
 | leaf (w : List ℕ)
 | cat (a b : Code)
def Code.word : Code → List ℕ
 | .leaf w => w
 | .cat a b => a.word ++ b.word
def Code.size : Code → ℕ
 | .leaf w => w.length
 | .cat a b => a.size+b.size
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sized (c : Code) : c.word.length=c.size := by induction c with | leaf => rfl | cat a b ha hb => simp only [Code.word,List.length_append,ha,hb,Code.size]
def Code.bits (k : ℕ) : Code → ℕ
 | .leaf w => plane k w
 | .cat a b => a.bits k + (b.bits k <<< a.size)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem bitEq (k) (c : Code) : plane k c.word=c.bits k := by induction c with | leaf => rfl | cat a b ha hb => simp only [Code.word,plane_cat,ha,hb,sized,Code.bits,Nat.shiftLeft_eq,Nat.mul_comm]
def W0 : Code := .leaf [0,1,0,2,0,3,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W1 : Code := .leaf [0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0]
def W2 : Code := .cat W0 W1
def W3 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1]
def W4 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1]
def W5 : Code := .cat W3 W4
def W6 : Code := .cat W2 W5
def W7 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3]
def W8 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W9 : Code := .cat W7 W8
def W10 : Code := .leaf [0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0]
def W11 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1]
def W12 : Code := .cat W10 W11
def W13 : Code := .cat W9 W12
def W14 : Code := .cat W6 W13
def W15 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1]
def W16 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0]
def W17 : Code := .cat W15 W16
def W18 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0]
def W19 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1]
def W20 : Code := .cat W18 W19
def W21 : Code := .cat W17 W20
def W22 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0]
def W23 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W24 : Code := .cat W22 W23
def W25 : Code := .leaf [1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1]
def W26 : Code := .leaf [0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2]
def W27 : Code := .cat W25 W26
def W28 : Code := .cat W24 W27
def W29 : Code := .cat W21 W28
def W30 : Code := .cat W14 W29
def W31 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0]
def W32 : Code := .leaf [3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0]
def W33 : Code := .cat W31 W32
def W34 : Code := .leaf [1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W35 : Code := .cat W23 W34
def W36 : Code := .cat W33 W35
def W37 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W38 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0]
def W39 : Code := .cat W37 W38
def W40 : Code := .leaf [3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0]
def W41 : Code := .leaf [1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W42 : Code := .cat W40 W41
def W43 : Code := .cat W39 W42
def W44 : Code := .cat W36 W43
def W45 : Code := .leaf [0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0]
def W46 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W47 : Code := .cat W45 W46
def W48 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2]
def W49 : Code := .leaf [0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0]
def W50 : Code := .cat W48 W49
def W51 : Code := .cat W47 W50
def W52 : Code := .leaf [2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W53 : Code := .leaf [0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W54 : Code := .cat W52 W53
def W55 : Code := .leaf [0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W56 : Code := .leaf [3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0]
def W57 : Code := .cat W55 W56
def W58 : Code := .cat W54 W57
def W59 : Code := .cat W51 W58
def W60 : Code := .cat W44 W59
def W61 : Code := .cat W30 W60
def W62 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0]
def W63 : Code := .cat W62 W23
def W64 : Code := .leaf [1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W65 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0]
def W66 : Code := .cat W64 W65
def W67 : Code := .cat W63 W66
def W68 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0]
def W69 : Code := .cat W68 W40
def W70 : Code := .leaf [0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W71 : Code := .cat W41 W70
def W72 : Code := .cat W69 W71
def W73 : Code := .cat W67 W72
def W74 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W75 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W76 : Code := .cat W74 W75
def W77 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0]
def W78 : Code := .leaf [2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W79 : Code := .cat W77 W78
def W80 : Code := .cat W76 W79
def W81 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3]
def W82 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2]
def W83 : Code := .cat W81 W82
def W84 : Code := .leaf [0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W85 : Code := .leaf [0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0]
def W86 : Code := .cat W84 W85
def W87 : Code := .cat W83 W86
def W88 : Code := .cat W80 W87
def W89 : Code := .cat W73 W88
def W90 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W91 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3]
def W92 : Code := .cat W90 W91
def W93 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0]
def W94 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1]
def W95 : Code := .cat W93 W94
def W96 : Code := .cat W92 W95
def W97 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1]
def W98 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W99 : Code := .cat W97 W98
def W100 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0]
def W101 : Code := .leaf [1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2]
def W102 : Code := .cat W100 W101
def W103 : Code := .cat W99 W102
def W104 : Code := .cat W96 W103
def W105 : Code := .leaf [1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W106 : Code := .leaf [0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1]
def W107 : Code := .cat W105 W106
def W108 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0]
def W109 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0]
def W110 : Code := .cat W108 W109
def W111 : Code := .cat W107 W110
def W112 : Code := .leaf [1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3]
def W113 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0]
def W114 : Code := .cat W112 W113
def W115 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0]
def W116 : Code := .leaf [2,1,0,1,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W117 : Code := .cat W115 W116
def W118 : Code := .cat W114 W117
def W119 : Code := .cat W111 W118
def W120 : Code := .cat W104 W119
def W121 : Code := .cat W89 W120
def W122 : Code := .cat W61 W121
def W123 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W124 : Code := .leaf [0,3,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W125 : Code := .cat W123 W124
def W126 : Code := .leaf [0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0]
def W127 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W128 : Code := .cat W126 W127
def W129 : Code := .cat W125 W128
def W130 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0]
def W131 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0]
def W132 : Code := .cat W130 W131
def W133 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W134 : Code := .leaf [0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0]
def W135 : Code := .cat W133 W134
def W136 : Code := .cat W132 W135
def W137 : Code := .cat W129 W136
def W138 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W139 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0]
def W140 : Code := .cat W138 W139
def W141 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W142 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W143 : Code := .cat W141 W142
def W144 : Code := .cat W140 W143
def W145 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W146 : Code := .cat W145 W48
def W147 : Code := .leaf [2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W148 : Code := .cat W49 W147
def W149 : Code := .cat W146 W148
def W150 : Code := .cat W144 W149
def W151 : Code := .cat W137 W150
def W152 : Code := .leaf [0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0]
def W153 : Code := .cat W152 W3
def W154 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2]
def W155 : Code := .cat W154 W49
def W156 : Code := .cat W153 W155
def W157 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0]
def W158 : Code := .cat W157 W115
def W159 : Code := .cat W11 W22
def W160 : Code := .cat W158 W159
def W161 : Code := .cat W156 W160
def W162 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1]
def W163 : Code := .leaf [2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0]
def W164 : Code := .cat W162 W163
def W165 : Code := .leaf [1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0]
def W166 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0]
def W167 : Code := .cat W165 W166
def W168 : Code := .cat W164 W167
def W169 : Code := .cat W32 W23
def W170 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2]
def W171 : Code := .cat W34 W170
def W172 : Code := .cat W169 W171
def W173 : Code := .cat W168 W172
def W174 : Code := .cat W161 W173
def W175 : Code := .cat W151 W174
def W176 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1,2,0,1]
def W177 : Code := .cat W176 W154
def W178 : Code := .leaf [2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1]
def W179 : Code := .cat W49 W178
def W180 : Code := .cat W177 W179
def W181 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0]
def W182 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1]
def W183 : Code := .cat W181 W182
def W184 : Code := .cat W183 W24
def W185 : Code := .cat W180 W184
def W186 : Code := .leaf [1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W187 : Code := .leaf [0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W188 : Code := .cat W186 W187
def W189 : Code := .leaf [0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W190 : Code := .leaf [1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0]
def W191 : Code := .cat W189 W190
def W192 : Code := .cat W188 W191
def W193 : Code := .leaf [1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1]
def W194 : Code := .cat W193 W108
def W195 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0]
def W196 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3]
def W197 : Code := .cat W195 W196
def W198 : Code := .cat W194 W197
def W199 : Code := .cat W192 W198
def W200 : Code := .cat W185 W199
def W201 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W202 : Code := .cat W201 W64
def W203 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0]
def W204 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1]
def W205 : Code := .cat W203 W204
def W206 : Code := .cat W202 W205
def W207 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W208 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W209 : Code := .cat W207 W208
def W210 : Code := .cat W70 W81
def W211 : Code := .cat W209 W210
def W212 : Code := .cat W206 W211
def W213 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0]
def W214 : Code := .leaf [1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W215 : Code := .cat W213 W214
def W216 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W217 : Code := .cat W41 W216
def W218 : Code := .cat W215 W217
def W219 : Code := .cat W91 W93
def W220 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0]
def W221 : Code := .cat W94 W220
def W222 : Code := .cat W219 W221
def W223 : Code := .cat W218 W222
def W224 : Code := .cat W212 W223
def W225 : Code := .cat W200 W224
def W226 : Code := .cat W175 W225
def W227 : Code := .cat W122 W226
def W228 : Code := .leaf [1,2]
def W229 : Code := .cat W227 W228
def W230 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0]
def W231 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3]
def W232 : Code := .cat W230 W231
def W233 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W234 : Code := .leaf [3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W235 : Code := .cat W233 W234
def W236 : Code := .cat W232 W235
def W237 : Code := .leaf [1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W238 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W239 : Code := .cat W237 W238
def W240 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W241 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0]
def W242 : Code := .cat W240 W241
def W243 : Code := .cat W239 W242
def W244 : Code := .cat W236 W243
def W245 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2]
def W246 : Code := .leaf [0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W247 : Code := .cat W245 W246
def W248 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0]
def W249 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W250 : Code := .cat W248 W249
def W251 : Code := .cat W247 W250
def W252 : Code := .leaf [1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2]
def W253 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1]
def W254 : Code := .cat W252 W253
def W255 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0]
def W256 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W257 : Code := .cat W255 W256
def W258 : Code := .cat W254 W257
def W259 : Code := .cat W251 W258
def W260 : Code := .cat W244 W259
def W261 : Code := .leaf [1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3]
def W262 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W263 : Code := .cat W261 W262
def W264 : Code := .leaf [1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1]
def W265 : Code := .leaf [0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1]
def W266 : Code := .cat W264 W265
def W267 : Code := .cat W263 W266
def W268 : Code := .leaf [0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0]
def W269 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W270 : Code := .cat W268 W269
def W271 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,3,0,4,0,1]
def W272 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W273 : Code := .cat W271 W272
def W274 : Code := .cat W270 W273
def W275 : Code := .cat W267 W274
def W276 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W277 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0]
def W278 : Code := .cat W276 W277
def W279 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W280 : Code := .leaf [0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3]
def W281 : Code := .cat W279 W280
def W282 : Code := .cat W278 W281
def W283 : Code := .leaf [0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0]
def W284 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0]
def W285 : Code := .cat W283 W284
def W286 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3]
def W287 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W288 : Code := .cat W286 W287
def W289 : Code := .cat W285 W288
def W290 : Code := .cat W282 W289
def W291 : Code := .cat W275 W290
def W292 : Code := .cat W260 W291
def W293 : Code := .cat W189 W237
def W294 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0]
def W295 : Code := .cat W248 W294
def W296 : Code := .cat W293 W295
def W297 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W298 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W299 : Code := .cat W297 W298
def W300 : Code := .leaf [0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W301 : Code := .leaf [4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0]
def W302 : Code := .cat W300 W301
def W303 : Code := .cat W299 W302
def W304 : Code := .cat W296 W303
def W305 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W306 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4]
def W307 : Code := .cat W305 W306
def W308 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0]
def W309 : Code := .cat W230 W308
def W310 : Code := .cat W307 W309
def W311 : Code := .leaf [0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W312 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W313 : Code := .cat W311 W312
def W314 : Code := .cat W281 W313
def W315 : Code := .cat W310 W314
def W316 : Code := .cat W304 W315
def W317 : Code := .leaf [0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0]
def W318 : Code := .cat W170 W317
def W319 : Code := .cat W318 W247
def W320 : Code := .cat W250 W254
def W321 : Code := .cat W319 W320
def W322 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2]
def W323 : Code := .cat W261 W322
def W324 : Code := .cat W257 W323
def W325 : Code := .leaf [0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0]
def W326 : Code := .leaf [1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0]
def W327 : Code := .cat W325 W326
def W328 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1]
def W329 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,4]
def W330 : Code := .cat W328 W329
def W331 : Code := .cat W327 W330
def W332 : Code := .cat W324 W331
def W333 : Code := .cat W321 W332
def W334 : Code := .cat W316 W333
def W335 : Code := .cat W292 W334
def W336 : Code := .leaf [0,1,0,2,0,3,0,1,0,2]
def W337 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W338 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,5]
def W339 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,5]
def W340 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,6]
def W341 : Code := .leaf [0,1,0,2,0,1]
def W342 : Code := .cat W335 W337
def W343 : Code := .cat W342 W336
def W344 : Code := .cat W335 W338
def W345 : Code := .cat W343 W344
def W346 : Code := .cat W345 W339
def W347 : Code := .cat W346 W336
def W348 : Code := .cat W345 W340
def W349 : Code := .cat W347 W348
def W350 : Code := .cat W349 W341
def W351 : Code := .cat W229 W350
def W352 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1]
def W353 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1]
def W354 : Code := .cat W352 W353
def W355 : Code := .cat W163 W165
def W356 : Code := .cat W354 W355
def W357 : Code := .cat W21 W356
def W358 : Code := .cat W14 W357
def W359 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3]
def W360 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1]
def W361 : Code := .cat W359 W360
def W362 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W363 : Code := .cat W353 W362
def W364 : Code := .cat W361 W363
def W365 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W366 : Code := .cat W365 W91
def W367 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1]
def W368 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W369 : Code := .cat W367 W368
def W370 : Code := .cat W366 W369
def W371 : Code := .cat W364 W370
def W372 : Code := .leaf [2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2]
def W373 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W374 : Code := .cat W372 W373
def W375 : Code := .cat W374 W102
def W376 : Code := .leaf [2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W377 : Code := .cat W368 W376
def W378 : Code := .leaf [2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W379 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1]
def W380 : Code := .cat W378 W379
def W381 : Code := .cat W377 W380
def W382 : Code := .cat W375 W381
def W383 : Code := .cat W371 W382
def W384 : Code := .cat W358 W383
def W385 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1]
def W386 : Code := .cat W385 W353
def W387 : Code := .leaf [2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W388 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1]
def W389 : Code := .cat W387 W388
def W390 : Code := .cat W386 W389
def W391 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3]
def W392 : Code := .cat W391 W367
def W393 : Code := .leaf [2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W394 : Code := .cat W368 W393
def W395 : Code := .cat W392 W394
def W396 : Code := .cat W390 W395
def W397 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3]
def W398 : Code := .leaf [0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W399 : Code := .cat W397 W398
def W400 : Code := .leaf [3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2]
def W401 : Code := .leaf [1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W402 : Code := .cat W400 W401
def W403 : Code := .cat W399 W402
def W404 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0]
def W405 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0]
def W406 : Code := .cat W404 W405
def W407 : Code := .cat W214 W41
def W408 : Code := .cat W406 W407
def W409 : Code := .cat W403 W408
def W410 : Code := .cat W396 W409
def W411 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2]
def W412 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0]
def W413 : Code := .cat W411 W412
def W414 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2]
def W415 : Code := .cat W414 W230
def W416 : Code := .cat W413 W415
def W417 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2]
def W418 : Code := .leaf [0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2]
def W419 : Code := .cat W417 W418
def W420 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1]
def W421 : Code := .leaf [0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1]
def W422 : Code := .cat W420 W421
def W423 : Code := .cat W419 W422
def W424 : Code := .cat W416 W423
def W425 : Code := .leaf [0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W426 : Code := .leaf [2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W427 : Code := .cat W425 W426
def W428 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W429 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1]
def W430 : Code := .cat W428 W429
def W431 : Code := .cat W427 W430
def W432 : Code := .leaf [0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0]
def W433 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3]
def W434 : Code := .cat W432 W433
def W435 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2]
def W436 : Code := .leaf [1,0,1,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0]
def W437 : Code := .cat W435 W436
def W438 : Code := .cat W434 W437
def W439 : Code := .cat W431 W438
def W440 : Code := .cat W424 W439
def W441 : Code := .cat W410 W440
def W442 : Code := .cat W384 W441
def W443 : Code := .leaf [3,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0]
def W444 : Code := .cat W157 W443
def W445 : Code := .cat W52 W216
def W446 : Code := .cat W444 W445
def W447 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1]
def W448 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2]
def W449 : Code := .cat W447 W448
def W450 : Code := .cat W449 W179
def W451 : Code := .cat W446 W450
def W452 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2]
def W453 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1]
def W454 : Code := .cat W452 W453
def W455 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W456 : Code := .cat W276 W455
def W457 : Code := .cat W454 W456
def W458 : Code := .leaf [1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2]
def W459 : Code := .cat W458 W420
def W460 : Code := .leaf [0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W461 : Code := .cat W421 W460
def W462 : Code := .cat W459 W461
def W463 : Code := .cat W457 W462
def W464 : Code := .cat W451 W463
def W465 : Code := .leaf [0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W466 : Code := .cat W465 W428
def W467 : Code := .cat W429 W432
def W468 : Code := .cat W466 W467
def W469 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0]
def W470 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1]
def W471 : Code := .cat W469 W470
def W472 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W473 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0]
def W474 : Code := .cat W472 W473
def W475 : Code := .cat W471 W474
def W476 : Code := .cat W468 W475
def W477 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0]
def W478 : Code := .cat W477 W147
def W479 : Code := .leaf [0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W480 : Code := .cat W479 W404
def W481 : Code := .cat W478 W480
def W482 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0]
def W483 : Code := .cat W482 W133
def W484 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0]
def W485 : Code := .cat W484 W362
def W486 : Code := .cat W483 W485
def W487 : Code := .cat W481 W486
def W488 : Code := .cat W476 W487
def W489 : Code := .cat W464 W488
def W490 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1,2,0,1,0,2]
def W491 : Code := .cat W490 W429
def W492 : Code := .cat W421 W85
def W493 : Code := .cat W491 W492
def W494 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W495 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W496 : Code := .cat W494 W495
def W497 : Code := .cat W473 W133
def W498 : Code := .cat W496 W497
def W499 : Code := .cat W493 W498
def W500 : Code := .leaf [0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W501 : Code := .cat W500 W53
def W502 : Code := .leaf [3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W503 : Code := .cat W55 W502
def W504 : Code := .cat W501 W503
def W505 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1]
def W506 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1]
def W507 : Code := .cat W505 W506
def W508 : Code := .cat W128 W507
def W509 : Code := .cat W504 W508
def W510 : Code := .cat W499 W509
def W511 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W512 : Code := .cat W511 W134
def W513 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W514 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3]
def W515 : Code := .cat W513 W514
def W516 : Code := .cat W512 W515
def W517 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W518 : Code := .cat W517 W142
def W519 : Code := .cat W1 W3
def W520 : Code := .cat W518 W519
def W521 : Code := .cat W516 W520
def W522 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0]
def W523 : Code := .cat W522 W196
def W524 : Code := .cat W8 W10
def W525 : Code := .cat W523 W524
def W526 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0]
def W527 : Code := .cat W11 W526
def W528 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2]
def W529 : Code := .cat W245 W528
def W530 : Code := .cat W527 W529
def W531 : Code := .cat W525 W530
def W532 : Code := .cat W521 W531
def W533 : Code := .cat W510 W532
def W534 : Code := .cat W489 W533
def W535 : Code := .cat W442 W534
def W536 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2]
def W537 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0]
def W538 : Code := .cat W536 W537
def W539 : Code := .leaf [1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W540 : Code := .cat W539 W55
def W541 : Code := .cat W538 W540
def W542 : Code := .leaf [3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0]
def W543 : Code := .cat W542 W433
def W544 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0]
def W545 : Code := .leaf [1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1]
def W546 : Code := .cat W544 W545
def W547 : Code := .cat W543 W546
def W548 : Code := .cat W541 W547
def W549 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1]
def W550 : Code := .leaf [0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W551 : Code := .cat W549 W550
def W552 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0]
def W553 : Code := .cat W245 W552
def W554 : Code := .cat W551 W553
def W555 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W556 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W557 : Code := .cat W555 W556
def W558 : Code := .leaf [2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W559 : Code := .cat W558 W113
def W560 : Code := .cat W557 W559
def W561 : Code := .cat W554 W560
def W562 : Code := .cat W548 W561
def W563 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0]
def W564 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2]
def W565 : Code := .cat W563 W564
def W566 : Code := .leaf [0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0]
def W567 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1]
def W568 : Code := .cat W566 W567
def W569 : Code := .cat W565 W568
def W570 : Code := .leaf [0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W571 : Code := .cat W570 W484
def W572 : Code := .cat W571 W559
def W573 : Code := .cat W569 W572
def W574 : Code := .leaf [4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3]
def W575 : Code := .cat W157 W574
def W576 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0]
def W577 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3]
def W578 : Code := .cat W576 W577
def W579 : Code := .cat W575 W578
def W580 : Code := .leaf [3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1]
def W581 : Code := .cat W55 W580
def W582 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W583 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1]
def W584 : Code := .cat W582 W583
def W585 : Code := .cat W581 W584
def W586 : Code := .cat W579 W585
def W587 : Code := .cat W573 W586
def W588 : Code := .cat W562 W587
def W589 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1]
def W590 : Code := .leaf [0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W591 : Code := .cat W589 W590
def W592 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0]
def W593 : Code := .cat W378 W592
def W594 : Code := .cat W591 W593
def W595 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0]
def W596 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W597 : Code := .cat W595 W596
def W598 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0]
def W599 : Code := .cat W598 W305
def W600 : Code := .cat W597 W599
def W601 : Code := .cat W594 W600
def W602 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1]
def W603 : Code := .cat W602 W16
def W604 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1]
def W605 : Code := .cat W604 W590
def W606 : Code := .cat W603 W605
def W607 : Code := .leaf [0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0]
def W608 : Code := .cat W378 W607
def W609 : Code := .cat W433 W544
def W610 : Code := .cat W608 W609
def W611 : Code := .cat W606 W610
def W612 : Code := .cat W601 W611
def W613 : Code := .leaf [1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W614 : Code := .cat W613 W583
def W615 : Code := .cat W550 W245
def W616 : Code := .cat W614 W615
def W617 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2]
def W618 : Code := .leaf [0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W619 : Code := .cat W617 W618
def W620 : Code := .leaf [0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0]
def W621 : Code := .cat W75 W620
def W622 : Code := .cat W619 W621
def W623 : Code := .cat W616 W622
def W624 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3]
def W625 : Code := .cat W469 W624
def W626 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0]
def W627 : Code := .leaf [1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1]
def W628 : Code := .cat W626 W627
def W629 : Code := .cat W625 W628
def W630 : Code := .leaf [0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0]
def W631 : Code := .leaf [2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W632 : Code := .cat W630 W631
def W633 : Code := .leaf [0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W634 : Code := .leaf [4,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W635 : Code := .cat W633 W634
def W636 : Code := .cat W632 W635
def W637 : Code := .cat W629 W636
def W638 : Code := .cat W623 W637
def W639 : Code := .cat W612 W638
def W640 : Code := .cat W588 W639
def W641 : Code := .leaf [0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W642 : Code := .cat W641 W592
def W643 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W644 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0]
def W645 : Code := .cat W643 W644
def W646 : Code := .cat W642 W645
def W647 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W648 : Code := .cat W647 W261
def W649 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W650 : Code := .cat W283 W649
def W651 : Code := .cat W648 W650
def W652 : Code := .cat W646 W651
def W653 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1]
def W654 : Code := .cat W653 W590
def W655 : Code := .cat W654 W608
def W656 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0]
def W657 : Code := .cat W433 W656
def W658 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3]
def W659 : Code := .cat W658 W398
def W660 : Code := .cat W657 W659
def W661 : Code := .cat W655 W660
def W662 : Code := .cat W652 W661
def W663 : Code := .leaf [3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W664 : Code := .cat W663 W264
def W665 : Code := .leaf [0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W666 : Code := .leaf [2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2]
def W667 : Code := .cat W665 W666
def W668 : Code := .cat W664 W667
def W669 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W670 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0]
def W671 : Code := .cat W669 W670
def W672 : Code := .cat W671 W659
def W673 : Code := .cat W668 W672
def W674 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W675 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W676 : Code := .cat W674 W675
def W677 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W678 : Code := .cat W240 W677
def W679 : Code := .cat W676 W678
def W680 : Code := .leaf [1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W681 : Code := .cat W16 W680
def W682 : Code := .cat W113 W649
def W683 : Code := .cat W681 W682
def W684 : Code := .cat W679 W683
def W685 : Code := .cat W673 W684
def W686 : Code := .cat W662 W685
def W687 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3]
def W688 : Code := .cat W687 W576
def W689 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W690 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W691 : Code := .cat W689 W690
def W692 : Code := .cat W688 W691
def W693 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0]
def W694 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4]
def W695 : Code := .cat W693 W694
def W696 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0]
def W697 : Code := .cat W696 W297
def W698 : Code := .cat W695 W697
def W699 : Code := .cat W692 W698
def W700 : Code := .leaf [0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2]
def W701 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W702 : Code := .cat W700 W701
def W703 : Code := .cat W574 W576
def W704 : Code := .cat W702 W703
def W705 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1]
def W706 : Code := .leaf [0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W707 : Code := .cat W705 W706
def W708 : Code := .cat W261 W283
def W709 : Code := .cat W707 W708
def W710 : Code := .cat W704 W709
def W711 : Code := .cat W699 W710
def W712 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1]
def W713 : Code := .cat W157 W712
def W714 : Code := .cat W590 W378
def W715 : Code := .cat W713 W714
def W716 : Code := .cat W607 W433
def W717 : Code := .cat W656 W658
def W718 : Code := .cat W716 W717
def W719 : Code := .cat W715 W718
def W720 : Code := .leaf [0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3]
def W721 : Code := .cat W720 W262
def W722 : Code := .cat W264 W665
def W723 : Code := .cat W721 W722
def W724 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W725 : Code := .cat W666 W724
def W726 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,0,5,0,1,0,2,0,1,0,3,0,1,0,2]
def W727 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,5,0,1,0,2,0]
def W728 : Code := .cat W726 W727
def W729 : Code := .cat W725 W728
def W730 : Code := .cat W723 W729
def W731 : Code := .cat W719 W730
def W732 : Code := .cat W711 W731
def W733 : Code := .cat W686 W732
def W734 : Code := .cat W640 W733
def W735 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2]
def W736 : Code := .cat W157 W735
def W737 : Code := .cat W618 W75
def W738 : Code := .cat W736 W737
def W739 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W740 : Code := .cat W739 W690
def W741 : Code := .cat W740 W318
def W742 : Code := .cat W738 W741
def W743 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0]
def W744 : Code := .cat W743 W680
def W745 : Code := .cat W744 W682
def W746 : Code := .cat W592 W643
def W747 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W748 : Code := .leaf [2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2]
def W749 : Code := .cat W747 W748
def W750 : Code := .cat W746 W749
def W751 : Code := .cat W745 W750
def W752 : Code := .cat W742 W751
def W753 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1]
def W754 : Code := .cat W753 W582
def W755 : Code := .leaf [4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4]
def W756 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0]
def W757 : Code := .cat W755 W756
def W758 : Code := .cat W754 W757
def W759 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W760 : Code := .cat W759 W378
def W761 : Code := .leaf [0,2,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W762 : Code := .cat W761 W748
def W763 : Code := .cat W760 W762
def W764 : Code := .cat W758 W763
def W765 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2]
def W766 : Code := .leaf [0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W767 : Code := .cat W765 W766
def W768 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0]
def W769 : Code := .cat W94 W768
def W770 : Code := .cat W767 W769
def W771 : Code := .leaf [2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W772 : Code := .cat W771 W556
def W773 : Code := .leaf [2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1]
def W774 : Code := .cat W773 W16
def W775 : Code := .cat W772 W774
def W776 : Code := .cat W770 W775
def W777 : Code := .cat W764 W776
def W778 : Code := .cat W752 W777
def W779 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0]
def W780 : Code := .cat W779 W658
def W781 : Code := .leaf [3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1]
def W782 : Code := .cat W398 W781
def W783 : Code := .cat W780 W782
def W784 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1]
def W785 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0]
def W786 : Code := .cat W784 W785
def W787 : Code := .leaf [1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1]
def W788 : Code := .leaf [0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0]
def W789 : Code := .cat W787 W788
def W790 : Code := .cat W786 W789
def W791 : Code := .cat W783 W790
def W792 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0]
def W793 : Code := .leaf [1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3]
def W794 : Code := .cat W792 W793
def W795 : Code := .cat W794 W717
def W796 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W797 : Code := .cat W398 W796
def W798 : Code := .cat W690 W170
def W799 : Code := .cat W797 W798
def W800 : Code := .cat W795 W799
def W801 : Code := .cat W791 W800
def W802 : Code := .leaf [0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W803 : Code := .cat W802 W16
def W804 : Code := .cat W680 W113
def W805 : Code := .cat W803 W804
def W806 : Code := .cat W576 W689
def W807 : Code := .cat W575 W806
def W808 : Code := .cat W805 W807
def W809 : Code := .leaf [0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W810 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0]
def W811 : Code := .cat W809 W810
def W812 : Code := .cat W694 W696
def W813 : Code := .cat W811 W812
def W814 : Code := .leaf [0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W815 : Code := .cat W297 W814
def W816 : Code := .leaf [2,0,1,0,2,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W817 : Code := .leaf [0,2,0,1,0,4,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W818 : Code := .cat W816 W817
def W819 : Code := .cat W815 W818
def W820 : Code := .cat W813 W819
def W821 : Code := .cat W808 W820
def W822 : Code := .cat W801 W821
def W823 : Code := .cat W778 W822
def W824 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W825 : Code := .cat W824 W781
def W826 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0]
def W827 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4]
def W828 : Code := .cat W826 W827
def W829 : Code := .cat W825 W828
def W830 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W831 : Code := .cat W830 W276
def W832 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2]
def W833 : Code := .cat W832 W701
def W834 : Code := .cat W831 W833
def W835 : Code := .cat W829 W834
def W836 : Code := .leaf [2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0]
def W837 : Code := .cat W836 W658
def W838 : Code := .cat W837 W797
def W839 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4]
def W840 : Code := .cat W690 W839
def W841 : Code := .cat W756 W141
def W842 : Code := .cat W840 W841
def W843 : Code := .cat W838 W842
def W844 : Code := .cat W835 W843
def W845 : Code := .leaf [0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W846 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0]
def W847 : Code := .cat W845 W846
def W848 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W849 : Code := .cat W848 W598
def W850 : Code := .cat W847 W849
def W851 : Code := .leaf [3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,3,0,4]
def W852 : Code := .cat W595 W851
def W853 : Code := .cat W852 W841
def W854 : Code := .cat W850 W853
def W855 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3]
def W856 : Code := .cat W855 W233
def W857 : Code := .leaf [3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W858 : Code := .leaf [0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0]
def W859 : Code := .cat W857 W858
def W860 : Code := .cat W856 W859
def W861 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W862 : Code := .cat W433 W861
def W863 : Code := .cat W748 W701
def W864 : Code := .cat W862 W863
def W865 : Code := .cat W860 W864
def W866 : Code := .cat W854 W865
def W867 : Code := .cat W844 W866
def W868 : Code := .leaf [2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W869 : Code := .cat W868 W94
def W870 : Code := .cat W255 W279
def W871 : Code := .cat W869 W870
def W872 : Code := .leaf [0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W873 : Code := .cat W872 W592
def W874 : Code := .leaf [3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3]
def W875 : Code := .cat W874 W262
def W876 : Code := .cat W873 W875
def W877 : Code := .cat W871 W876
def W878 : Code := .leaf [1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0]
def W879 : Code := .cat W878 W261
def W880 : Code := .leaf [0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W881 : Code := .cat W880 W94
def W882 : Code := .cat W879 W881
def W883 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0]
def W884 : Code := .cat W883 W297
def W885 : Code := .cat W276 W832
def W886 : Code := .cat W884 W885
def W887 : Code := .cat W882 W886
def W888 : Code := .cat W877 W887
def W889 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0]
def W890 : Code := .cat W765 W889
def W891 : Code := .cat W890 W659
def W892 : Code := .cat W796 W690
def W893 : Code := .cat W839 W756
def W894 : Code := .cat W892 W893
def W895 : Code := .cat W891 W894
def W896 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W897 : Code := .leaf [1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W898 : Code := .cat W896 W897
def W899 : Code := .cat W846 W848
def W900 : Code := .cat W898 W899
def W901 : Code := .cat W598 W643
def W902 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,5,0,1,0,2,0,1,0]
def W903 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,5]
def W904 : Code := .cat W902 W903
def W905 : Code := .cat W901 W904
def W906 : Code := .cat W900 W905
def W907 : Code := .cat W895 W906
def W908 : Code := .cat W888 W907
def W909 : Code := .cat W867 W908
def W910 : Code := .cat W823 W909
def W911 : Code := .cat W734 W910
def W912 : Code := .cat W535 W911
def W913 : Code := .cat W912 W535
def W914 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0]
def W915 : Code := .leaf [1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2]
def W916 : Code := .cat W914 W915
def W917 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W918 : Code := .leaf [0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1]
def W919 : Code := .cat W917 W918
def W920 : Code := .cat W916 W919
def W921 : Code := .leaf [0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0]
def W922 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W923 : Code := .cat W921 W922
def W924 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1]
def W925 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W926 : Code := .cat W924 W925
def W927 : Code := .cat W923 W926
def W928 : Code := .cat W920 W927
def W929 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0]
def W930 : Code := .leaf [3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W931 : Code := .cat W929 W930
def W932 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W933 : Code := .leaf [0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1]
def W934 : Code := .cat W932 W933
def W935 : Code := .cat W931 W934
def W936 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,4,0]
def W937 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1]
def W938 : Code := .cat W936 W937
def W939 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1]
def W940 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2]
def W941 : Code := .cat W939 W940
def W942 : Code := .cat W938 W941
def W943 : Code := .cat W935 W942
def W944 : Code := .cat W928 W943
def W945 : Code := .leaf [1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2]
def W946 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0]
def W947 : Code := .cat W945 W946
def W948 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W949 : Code := .leaf [0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1]
def W950 : Code := .cat W948 W949
def W951 : Code := .cat W947 W950
def W952 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W953 : Code := .leaf [3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W954 : Code := .cat W952 W953
def W955 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0]
def W956 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W957 : Code := .cat W955 W956
def W958 : Code := .cat W954 W957
def W959 : Code := .cat W951 W958
def W960 : Code := .leaf [1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0]
def W961 : Code := .leaf [1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W962 : Code := .cat W960 W961
def W963 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0]
def W964 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1]
def W965 : Code := .cat W963 W964
def W966 : Code := .cat W962 W965
def W967 : Code := .leaf [0,1,2,0,2,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,2,0,2,1,0]
def W968 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W969 : Code := .cat W967 W968
def W970 : Code := .leaf [0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,2]
def W971 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W972 : Code := .cat W970 W971
def W973 : Code := .cat W969 W972
def W974 : Code := .cat W966 W973
def W975 : Code := .cat W959 W974
def W976 : Code := .cat W944 W975
def W977 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0]
def W978 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0]
def W979 : Code := .cat W977 W978
def W980 : Code := .leaf [3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W981 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0]
def W982 : Code := .cat W980 W981
def W983 : Code := .cat W979 W982
def W984 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W985 : Code := .leaf [0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0]
def W986 : Code := .cat W984 W985
def W987 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0]
def W988 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def W989 : Code := .cat W987 W988
def W990 : Code := .cat W986 W989
def W991 : Code := .cat W983 W990
def W992 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2]
def W993 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0]
def W994 : Code := .cat W992 W993
def W995 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0]
def W996 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W997 : Code := .cat W995 W996
def W998 : Code := .cat W994 W997
def W999 : Code := .leaf [0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0]
def W1000 : Code := .leaf [2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0]
def W1001 : Code := .cat W999 W1000
def W1002 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W1003 : Code := .cat W922 W1002
def W1004 : Code := .cat W1001 W1003
def W1005 : Code := .cat W998 W1004
def W1006 : Code := .cat W991 W1005
def W1007 : Code := .leaf [1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W1008 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1,2,0,1,0,2,0,1,2]
def W1009 : Code := .cat W1007 W1008
def W1010 : Code := .leaf [0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W1011 : Code := .cat W1010 W918
def W1012 : Code := .cat W1009 W1011
def W1013 : Code := .cat W1012 W927
def W1014 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0]
def W1015 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0]
def W1016 : Code := .cat W1014 W1015
def W1017 : Code := .leaf [2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W1018 : Code := .leaf [0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3]
def W1019 : Code := .cat W1017 W1018
def W1020 : Code := .cat W1016 W1019
def W1021 : Code := .cat W935 W1020
def W1022 : Code := .cat W1013 W1021
def W1023 : Code := .cat W1006 W1022
def W1024 : Code := .cat W976 W1023
def W1025 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2]
def W1026 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1]
def W1027 : Code := .cat W1025 W1026
def W1028 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1]
def W1029 : Code := .leaf [2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1]
def W1030 : Code := .cat W1028 W1029
def W1031 : Code := .cat W1027 W1030
def W1032 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0]
def W1033 : Code := .leaf [1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2]
def W1034 : Code := .cat W1032 W1033
def W1035 : Code := .cat W1034 W969
def W1036 : Code := .cat W1031 W1035
def W1037 : Code := .leaf [0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,2,0]
def W1038 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0]
def W1039 : Code := .cat W1037 W1038
def W1040 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1]
def W1041 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3]
def W1042 : Code := .cat W1040 W1041
def W1043 : Code := .cat W1039 W1042
def W1044 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W1045 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1]
def W1046 : Code := .cat W1044 W1045
def W1047 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2]
def W1048 : Code := .cat W1047 W985
def W1049 : Code := .cat W1046 W1048
def W1050 : Code := .cat W1043 W1049
def W1051 : Code := .cat W1036 W1050
def W1052 : Code := .cat W989 W994
def W1053 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W1054 : Code := .cat W995 W1053
def W1055 : Code := .leaf [2,0,1,0,4,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1]
def W1056 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3]
def W1057 : Code := .cat W1055 W1056
def W1058 : Code := .cat W1054 W1057
def W1059 : Code := .cat W1052 W1058
def W1060 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0]
def W1061 : Code := .leaf [3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1]
def W1062 : Code := .cat W1060 W1061
def W1063 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1]
def W1064 : Code := .leaf [2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1]
def W1065 : Code := .cat W1063 W1064
def W1066 : Code := .cat W1062 W1065
def W1067 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1068 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0]
def W1069 : Code := .cat W1067 W1068
def W1070 : Code := .leaf [1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0]
def W1071 : Code := .leaf [1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W1072 : Code := .cat W1070 W1071
def W1073 : Code := .cat W1069 W1072
def W1074 : Code := .cat W1066 W1073
def W1075 : Code := .cat W1059 W1074
def W1076 : Code := .cat W1051 W1075
def W1077 : Code := .leaf [0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3]
def W1078 : Code := .leaf [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W1079 : Code := .cat W1077 W1078
def W1080 : Code := .leaf [2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W1081 : Code := .leaf [2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W1082 : Code := .cat W1080 W1081
def W1083 : Code := .cat W1079 W1082
def W1084 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1]
def W1085 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0]
def W1086 : Code := .cat W1084 W1085
def W1087 : Code := .leaf [2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W1088 : Code := .leaf [2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1]
def W1089 : Code := .cat W1087 W1088
def W1090 : Code := .cat W1086 W1089
def W1091 : Code := .cat W1083 W1090
def W1092 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W1093 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W1094 : Code := .cat W1092 W1093
def W1095 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2]
def W1096 : Code := .leaf [0,1,0,3,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1]
def W1097 : Code := .cat W1095 W1096
def W1098 : Code := .cat W1094 W1097
def W1099 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2]
def W1100 : Code := .leaf [1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W1101 : Code := .cat W1099 W1100
def W1102 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0]
def W1103 : Code := .cat W1088 W1102
def W1104 : Code := .cat W1101 W1103
def W1105 : Code := .cat W1098 W1104
def W1106 : Code := .cat W1091 W1105
def W1107 : Code := .leaf [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W1108 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]
def W1109 : Code := .cat W1107 W1108
def W1110 : Code := .leaf [0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0]
def W1111 : Code := .leaf [1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1]
def W1112 : Code := .cat W1110 W1111
def W1113 : Code := .cat W1109 W1112
def W1114 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1]
def W1115 : Code := .leaf [0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0]
def W1116 : Code := .cat W1114 W1115
def W1117 : Code := .leaf [2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2]
def W1118 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W1119 : Code := .cat W1117 W1118
def W1120 : Code := .cat W1116 W1119
def W1121 : Code := .cat W1113 W1120
def W1122 : Code := .leaf [0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1]
def W1123 : Code := .leaf [2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0]
def W1124 : Code := .cat W1122 W1123
def W1125 : Code := .leaf [1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1]
def W1126 : Code := .leaf [0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2]
def W1127 : Code := .cat W1125 W1126
def W1128 : Code := .cat W1124 W1127
def W1129 : Code := .leaf [0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0]
def W1130 : Code := .leaf [1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W1131 : Code := .cat W1129 W1130
def W1132 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,3,0,1,0,2,0,1,0,3,0,1,3,0,2]
def W1133 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W1134 : Code := .cat W1132 W1133
def W1135 : Code := .cat W1131 W1134
def W1136 : Code := .cat W1128 W1135
def W1137 : Code := .cat W1121 W1136
def W1138 : Code := .cat W1106 W1137
def W1139 : Code := .cat W1076 W1138
def W1140 : Code := .cat W1024 W1139
def W1141 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W1142 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2]
def W1143 : Code := .cat W1141 W1142
def W1144 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1145 : Code := .cat W1141 W1144
def W1146 : Code := .cat W1143 W1145
def W1147 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1]
def W1148 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0]
def W1149 : Code := .cat W1147 W1148
def W1150 : Code := .leaf [2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W1151 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W1152 : Code := .cat W1150 W1151
def W1153 : Code := .cat W1149 W1152
def W1154 : Code := .cat W1146 W1153
def W1155 : Code := .leaf [0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0]
def W1156 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3]
def W1157 : Code := .cat W1155 W1156
def W1158 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0]
def W1159 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0]
def W1160 : Code := .cat W1158 W1159
def W1161 : Code := .cat W1157 W1160
def W1162 : Code := .leaf [3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W1163 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0]
def W1164 : Code := .cat W1162 W1163
def W1165 : Code := .leaf [1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3]
def W1166 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1]
def W1167 : Code := .cat W1165 W1166
def W1168 : Code := .cat W1164 W1167
def W1169 : Code := .cat W1161 W1168
def W1170 : Code := .cat W1154 W1169
def W1171 : Code := .leaf [0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W1172 : Code := .leaf [3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1]
def W1173 : Code := .cat W1171 W1172
def W1174 : Code := .leaf [0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W1175 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W1176 : Code := .cat W1174 W1175
def W1177 : Code := .cat W1173 W1176
def W1178 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W1179 : Code := .cat W1178 W1155
def W1180 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2]
def W1181 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W1182 : Code := .cat W1180 W1181
def W1183 : Code := .cat W1179 W1182
def W1184 : Code := .cat W1177 W1183
def W1185 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W1186 : Code := .leaf [4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2]
def W1187 : Code := .cat W1185 W1186
def W1188 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0]
def W1189 : Code := .leaf [1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0]
def W1190 : Code := .cat W1188 W1189
def W1191 : Code := .cat W1187 W1190
def W1192 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3]
def W1193 : Code := .cat W1192 W1158
def W1194 : Code := .leaf [2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W1195 : Code := .leaf [0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3]
def W1196 : Code := .cat W1194 W1195
def W1197 : Code := .cat W1193 W1196
def W1198 : Code := .cat W1191 W1197
def W1199 : Code := .cat W1184 W1198
def W1200 : Code := .cat W1170 W1199
def W1201 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0]
def W1202 : Code := .leaf [2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W1203 : Code := .cat W1201 W1202
def W1204 : Code := .leaf [0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0]
def W1205 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W1206 : Code := .cat W1204 W1205
def W1207 : Code := .cat W1203 W1206
def W1208 : Code := .leaf [0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W1209 : Code := .cat W1172 W1208
def W1210 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1]
def W1211 : Code := .leaf [0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W1212 : Code := .cat W1210 W1211
def W1213 : Code := .cat W1209 W1212
def W1214 : Code := .cat W1207 W1213
def W1215 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W1216 : Code := .leaf [2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2]
def W1217 : Code := .cat W1215 W1216
def W1218 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0]
def W1219 : Code := .leaf [3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W1220 : Code := .cat W1218 W1219
def W1221 : Code := .cat W1217 W1220
def W1222 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1]
def W1223 : Code := .cat W1222 W1174
def W1224 : Code := .leaf [0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1]
def W1225 : Code := .cat W1222 W1224
def W1226 : Code := .cat W1223 W1225
def W1227 : Code := .cat W1221 W1226
def W1228 : Code := .cat W1214 W1227
def W1229 : Code := .leaf [0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0]
def W1230 : Code := .leaf [1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2]
def W1231 : Code := .cat W1229 W1230
def W1232 : Code := .leaf [0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0]
def W1233 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,3,0,1,0,2,0]
def W1234 : Code := .cat W1232 W1233
def W1235 : Code := .cat W1231 W1234
def W1236 : Code := .leaf [0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W1237 : Code := .cat W1222 W1236
def W1238 : Code := .cat W1223 W1237
def W1239 : Code := .cat W1235 W1238
def W1240 : Code := .cat W1155 W1180
def W1241 : Code := .leaf [0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0]
def W1242 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W1243 : Code := .cat W1241 W1242
def W1244 : Code := .cat W1240 W1243
def W1245 : Code := .leaf [0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3]
def W1246 : Code := .cat W1186 W1245
def W1247 : Code := .cat W1246 W1160
def W1248 : Code := .cat W1244 W1247
def W1249 : Code := .cat W1239 W1248
def W1250 : Code := .cat W1228 W1249
def W1251 : Code := .cat W1200 W1250
def W1252 : Code := .cat W1140 W535
def W1253 : Code := .cat W1252 W1251
def W1254 : Code := .cat W233 W857
def W1255 : Code := .cat W232 W1254
def W1256 : Code := .leaf [0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W1257 : Code := .leaf [4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2]
def W1258 : Code := .cat W1256 W1257
def W1259 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3]
def W1260 : Code := .cat W484 W1259
def W1261 : Code := .cat W1258 W1260
def W1262 : Code := .cat W1255 W1261
def W1263 : Code := .leaf [3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1]
def W1264 : Code := .cat W576 W1263
def W1265 : Code := .cat W1264 W828
def W1266 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1267 : Code := .cat W1266 W312
def W1268 : Code := .cat W841 W1267
def W1269 : Code := .cat W1265 W1268
def W1270 : Code := .cat W1262 W1269
def W1271 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1]
def W1272 : Code := .cat W1271 W582
def W1273 : Code := .cat W1272 W757
def W1274 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W1275 : Code := .cat W1274 W55
def W1276 : Code := .leaf [3,0,2,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0,2,0,1,0,3,0,1]
def W1277 : Code := .leaf [0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3]
def W1278 : Code := .cat W1276 W1277
def W1279 : Code := .cat W1275 W1278
def W1280 : Code := .cat W1273 W1279
def W1281 : Code := .leaf [3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W1282 : Code := .cat W55 W1281
def W1283 : Code := .leaf [3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3]
def W1284 : Code := .cat W113 W1283
def W1285 : Code := .cat W1282 W1284
def W1286 : Code := .leaf [0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0]
def W1287 : Code := .cat W1286 W141
def W1288 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0]
def W1289 : Code := .cat W766 W1288
def W1290 : Code := .cat W1287 W1289
def W1291 : Code := .cat W1285 W1290
def W1292 : Code := .cat W1280 W1291
def W1293 : Code := .cat W1270 W1292
def W1294 : Code := .cat W827 W756
def W1295 : Code := .cat W141 W1266
def W1296 : Code := .cat W1294 W1295
def W1297 : Code := .cat W675 W810
def W1298 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4]
def W1299 : Code := .cat W694 W1298
def W1300 : Code := .cat W1297 W1299
def W1301 : Code := .cat W1296 W1300
def W1302 : Code := .cat W756 W1274
def W1303 : Code := .leaf [3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1]
def W1304 : Code := .cat W55 W1303
def W1305 : Code := .cat W1302 W1304
def W1306 : Code := .leaf [1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2]
def W1307 : Code := .cat W16 W1306
def W1308 : Code := .leaf [3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0]
def W1309 : Code := .cat W618 W1308
def W1310 : Code := .cat W1307 W1309
def W1311 : Code := .cat W1305 W1310
def W1312 : Code := .cat W1301 W1311
def W1313 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1]
def W1314 : Code := .cat W1313 W240
def W1315 : Code := .leaf [1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1]
def W1316 : Code := .cat W1315 W706
def W1317 : Code := .cat W1314 W1316
def W1318 : Code := .cat W261 W311
def W1319 : Code := .leaf [0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4]
def W1320 : Code := .cat W675 W1319
def W1321 : Code := .cat W1318 W1320
def W1322 : Code := .cat W1317 W1321
def W1323 : Code := .leaf [4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3]
def W1324 : Code := .cat W300 W1323
def W1325 : Code := .cat W841 W1324
def W1326 : Code := .leaf [0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1327 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1]
def W1328 : Code := .cat W1326 W1327
def W1329 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0]
def W1330 : Code := .cat W16 W1329
def W1331 : Code := .cat W1328 W1330
def W1332 : Code := .cat W1325 W1331
def W1333 : Code := .cat W1322 W1332
def W1334 : Code := .cat W1312 W1333
def W1335 : Code := .cat W1293 W1334
def W1336 : Code := .leaf [0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,4,0,1,0]
def W1337 : Code := .cat W649 W1336
def W1338 : Code := .cat W1337 W557
def W1339 : Code := .leaf [2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1]
def W1340 : Code := .cat W1339 W590
def W1341 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0]
def W1342 : Code := .cat W378 W1341
def W1343 : Code := .cat W1340 W1342
def W1344 : Code := .cat W1338 W1343
def W1345 : Code := .leaf [0,2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1346 : Code := .cat W94 W1345
def W1347 : Code := .cat W675 W240
def W1348 : Code := .cat W1346 W1347
def W1349 : Code := .cat W252 W230
def W1350 : Code := .cat W231 W287
def W1351 : Code := .cat W1349 W1350
def W1352 : Code := .cat W1348 W1351
def W1353 : Code := .cat W1344 W1352
def W1354 : Code := .leaf [1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1]
def W1355 : Code := .cat W189 W1354
def W1356 : Code := .leaf [0,3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0]
def W1357 : Code := .leaf [3,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2]
def W1358 : Code := .cat W1356 W1357
def W1359 : Code := .cat W1355 W1358
def W1360 : Code := .cat W325 W75
def W1361 : Code := .leaf [1,0,3,0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0]
def W1362 : Code := .cat W670 W1361
def W1363 : Code := .cat W1360 W1362
def W1364 : Code := .cat W1359 W1363
def W1365 : Code := .leaf [0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0]
def W1366 : Code := .cat W75 W1365
def W1367 : Code := .cat W1366 W863
def W1368 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2]
def W1369 : Code := .cat W1368 W230
def W1370 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1]
def W1371 : Code := .cat W1370 W238
def W1372 : Code := .cat W1369 W1371
def W1373 : Code := .cat W1367 W1372
def W1374 : Code := .cat W1364 W1373
def W1375 : Code := .cat W1353 W1374
def W1376 : Code := .cat W240 W252
def W1377 : Code := .cat W1376 W232
def W1378 : Code := .leaf [3,0,1,0,4,0,1,0,2,0,1,0,4,0,1,0,3,0,1,0,2,0,1,0]
def W1379 : Code := .cat W592 W1378
def W1380 : Code := .cat W1254 W1379
def W1381 : Code := .cat W1377 W1380
def W1382 : Code := .cat W1357 W325
def W1383 : Code := .cat W1382 W621
def W1384 : Code := .cat W433 W113
def W1385 : Code := .leaf [0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1]
def W1386 : Code := .cat W574 W1385
def W1387 : Code := .cat W1384 W1386
def W1388 : Code := .cat W1383 W1387
def W1389 : Code := .cat W1381 W1388
def W1390 : Code := .leaf [0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,3,0,1,0,2,0,1,0]
def W1391 : Code := .cat W1390 W857
def W1392 : Code := .leaf [0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,4,0]
def W1393 : Code := .cat W1392 W297
def W1394 : Code := .cat W1391 W1393
def W1395 : Code := .leaf [1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,4,0,1,0,2,0,1,0,3]
def W1396 : Code := .cat W276 W1395
def W1397 : Code := .cat W1396 W235
def W1398 : Code := .cat W1394 W1397
def W1399 : Code := .leaf [1,0,3,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4,0,1,0,2]
def W1400 : Code := .cat W1399 W230
def W1401 : Code := .leaf [2,0,1,0,3,0,1,0,2,0,3,0,1,0,4,0,1,0,2,0,1,0,3,0,1]
def W1402 : Code := .leaf [0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0]
def W1403 : Code := .cat W1401 W1402
def W1404 : Code := .cat W1400 W1403
def W1405 : Code := .leaf [4,0,1,0,3,0,1,0,2,0,1,0,3,0,1,0,4,0,1,0,2,0,1,0,3]
def W1406 : Code := .cat W1405 W626
def W1407 : Code := .leaf [0,1,0,2,0,1,0,4,0,1,0,2,0,1,0,3,0,1,0,2,0,1,0,4]
def W1408 : Code := .cat W793 W1407
def W1409 : Code := .cat W1406 W1408
def W1410 : Code := .cat W1404 W1409
def W1411 : Code := .cat W1398 W1410
def W1412 : Code := .cat W1389 W1411
def W1413 : Code := .cat W1375 W1412
def W1414 : Code := .cat W1335 W1413
def W1415 : Code := .cat W535 W1414
def W1416 : Code := .cat W1415 W535
def t227x := W227.word
def t228x := W228.word
def g2 := t227x ++ t228x
def t334x := W335.word
def t335x := W336.word
def t336x := W337.word
def t337x := W338.word
def t338x := W339.word
def t339x := W340.word
def t340x := W341.word
def g10 := t334x ++ t336x
def g11 := g10 ++ t335x
def g12 := t334x ++ t337x
def g13 := g11 ++ g12
def g14 := g13 ++ t338x
def g15 := g14 ++ t335x
def g16 := g13 ++ t339x
def g17 := g15 ++ g16
def g18 := g17 ++ t340x
def target := g2 ++ g18
def rep := W351
def M0 := 0x2222a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b0 : rep.bits 0=M0 := by decide
def M1 := 0x888880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a222808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b1 : rep.bits 1=M1 := by decide
def M2 := 0x800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b2 : rep.bits 2=M2 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sizeEq : rep.size = 9678 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def tst := period M0 M1 M2 9678
theorem p0 : ∀ j, 0≤j → j<96 → tst j := chunkPass tst 0 96 (by decide)
theorem p96 : ∀ j, 96≤j → j<192 → tst j := chunkPass tst 96 96 (by decide)
theorem p192 : ∀ j, 192≤j → j<288 → tst j := chunkPass tst 192 96 (by decide)
theorem p288 : ∀ j, 288≤j → j<384 → tst j := chunkPass tst 288 96 (by decide)
theorem p384 : ∀ j, 384≤j → j<480 → tst j := chunkPass tst 384 96 (by decide)
theorem p480 : ∀ j, 480≤j → j<576 → tst j := chunkPass tst 480 96 (by decide)
theorem p576 : ∀ j, 576≤j → j<672 → tst j := chunkPass tst 576 96 (by decide)
theorem p672 : ∀ j, 672≤j → j<768 → tst j := chunkPass tst 672 96 (by decide)
theorem p768 : ∀ j, 768≤j → j<864 → tst j := chunkPass tst 768 96 (by decide)
theorem p864 : ∀ j, 864≤j → j<960 → tst j := chunkPass tst 864 96 (by decide)
theorem p960 : ∀ j, 960≤j → j<1056 → tst j := chunkPass tst 960 96 (by decide)
theorem p1056 : ∀ j, 1056≤j → j<1152 → tst j := chunkPass tst 1056 96 (by decide)
theorem p1152 : ∀ j, 1152≤j → j<1248 → tst j := chunkPass tst 1152 96 (by decide)
theorem p1248 : ∀ j, 1248≤j → j<1344 → tst j := chunkPass tst 1248 96 (by decide)
theorem p1344 : ∀ j, 1344≤j → j<1440 → tst j := chunkPass tst 1344 96 (by decide)
theorem p1440 : ∀ j, 1440≤j → j<1536 → tst j := chunkPass tst 1440 96 (by decide)
theorem p1536 : ∀ j, 1536≤j → j<1632 → tst j := chunkPass tst 1536 96 (by decide)
theorem p1632 : ∀ j, 1632≤j → j<1728 → tst j := chunkPass tst 1632 96 (by decide)
theorem p1728 : ∀ j, 1728≤j → j<1824 → tst j := chunkPass tst 1728 96 (by decide)
theorem p1824 : ∀ j, 1824≤j → j<1920 → tst j := chunkPass tst 1824 96 (by decide)
theorem p1920 : ∀ j, 1920≤j → j<2016 → tst j := chunkPass tst 1920 96 (by decide)
theorem p2016 : ∀ j, 2016≤j → j<2112 → tst j := chunkPass tst 2016 96 (by decide)
theorem p2112 : ∀ j, 2112≤j → j<2208 → tst j := chunkPass tst 2112 96 (by decide)
theorem p2208 : ∀ j, 2208≤j → j<2304 → tst j := chunkPass tst 2208 96 (by decide)
theorem p2304 : ∀ j, 2304≤j → j<2400 → tst j := chunkPass tst 2304 96 (by decide)
theorem p2400 : ∀ j, 2400≤j → j<2496 → tst j := chunkPass tst 2400 96 (by decide)
theorem p2496 : ∀ j, 2496≤j → j<2592 → tst j := chunkPass tst 2496 96 (by decide)
theorem p2592 : ∀ j, 2592≤j → j<2688 → tst j := chunkPass tst 2592 96 (by decide)
theorem p2688 : ∀ j, 2688≤j → j<2784 → tst j := chunkPass tst 2688 96 (by decide)
theorem p2784 : ∀ j, 2784≤j → j<2880 → tst j := chunkPass tst 2784 96 (by decide)
theorem p2880 : ∀ j, 2880≤j → j<2976 → tst j := chunkPass tst 2880 96 (by decide)
theorem p2976 : ∀ j, 2976≤j → j<3072 → tst j := chunkPass tst 2976 96 (by decide)
theorem p3072 : ∀ j, 3072≤j → j<3168 → tst j := chunkPass tst 3072 96 (by decide)
theorem p3168 : ∀ j, 3168≤j → j<3264 → tst j := chunkPass tst 3168 96 (by decide)
theorem p3264 : ∀ j, 3264≤j → j<3360 → tst j := chunkPass tst 3264 96 (by decide)
theorem p3360 : ∀ j, 3360≤j → j<3456 → tst j := chunkPass tst 3360 96 (by decide)
theorem p3456 : ∀ j, 3456≤j → j<3552 → tst j := chunkPass tst 3456 96 (by decide)
theorem p3552 : ∀ j, 3552≤j → j<3648 → tst j := chunkPass tst 3552 96 (by decide)
theorem p3648 : ∀ j, 3648≤j → j<3744 → tst j := chunkPass tst 3648 96 (by decide)
theorem p3744 : ∀ j, 3744≤j → j<3840 → tst j := chunkPass tst 3744 96 (by decide)
theorem p3840 : ∀ j, 3840≤j → j<3936 → tst j := chunkPass tst 3840 96 (by decide)
theorem p3936 : ∀ j, 3936≤j → j<4032 → tst j := chunkPass tst 3936 96 (by decide)
theorem p4032 : ∀ j, 4032≤j → j<4128 → tst j := chunkPass tst 4032 96 (by decide)
theorem p4128 : ∀ j, 4128≤j → j<4224 → tst j := chunkPass tst 4128 96 (by decide)
theorem p4224 : ∀ j, 4224≤j → j<4320 → tst j := chunkPass tst 4224 96 (by decide)
theorem p4320 : ∀ j, 4320≤j → j<4416 → tst j := chunkPass tst 4320 96 (by decide)
theorem p4416 : ∀ j, 4416≤j → j<4512 → tst j := chunkPass tst 4416 96 (by decide)
theorem p4512 : ∀ j, 4512≤j → j<4608 → tst j := chunkPass tst 4512 96 (by decide)
theorem p4608 : ∀ j, 4608≤j → j<4704 → tst j := chunkPass tst 4608 96 (by decide)
theorem p4704 : ∀ j, 4704≤j → j<4800 → tst j := chunkPass tst 4704 96 (by decide)
theorem p4800 : ∀ j, 4800≤j → j<4839 → tst j := chunkPass tst 4800 39 (by decide)
theorem allOK : ∀ j, 0≤j → j<4839 → tst j := (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p0 p96) (chunkJoin p192 p288)) (chunkJoin (chunkJoin p384 p480) (chunkJoin p576 p672))) (chunkJoin (chunkJoin (chunkJoin p768 p864) (chunkJoin p960 p1056)) (chunkJoin (chunkJoin p1152 p1248) (chunkJoin p1344 p1440)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin p1536 p1632) (chunkJoin p1728 p1824)) (chunkJoin (chunkJoin p1920 p2016) (chunkJoin p2112 p2208))) (chunkJoin (chunkJoin (chunkJoin p2304 p2400) (chunkJoin p2496 p2592)) (chunkJoin (chunkJoin p2688 p2784) (chunkJoin p2880 p2976))))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p3072 p3168) (chunkJoin p3264 p3360)) (chunkJoin (chunkJoin p3456 p3552) (chunkJoin p3648 p3744))) (chunkJoin (chunkJoin (chunkJoin p3840 p3936) (chunkJoin p4032 p4128)) (chunkJoin (chunkJoin p4224 p4320) (chunkJoin p4416 p4512)))) (chunkJoin (chunkJoin p4608 p4704) p4800)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cert : NoSq target := by
 change NoSq rep.word
 apply finite_sound;intro p hp hb
 simp only [bitEq,sized,sizeEq,b0,b1,b2] at *
 exact periodRepair hp (allOK (p-1) (by omega) (by omega))
def Q := t227x
def Z := Q++[1,2]
def D : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]
def B := D++[1,2,0,1,0,3]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem shape39 : Z ++ (big B 2).take ((big B 1).length+6) = target := by
 rw [prefix_two39,lift_succ39,lift_zero39]
 have ep : pairs B = t334x := by rfl
 rw [ep]
 rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem concreteLeft39 (raised : ∀ n, NoSq (center ++ liftLast (big B n))) (n : ℕ) : NoSq (Z ++ big B (2+n)) := by
 have bnd : ∀ x ∈ B, x ≤ 3 := by
   have e : B.all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp e x hx)
 have l0 : (big B 0).length=3186 := by decide
 have l1 : (big B 1).length=6446 := by rw [big_step B 0];simp only [List.length_append,lift_len38,l0];decide
 have l2 : (big B 2).length=13030 := by rw [big_step B 1];simp only [List.length_append,lift_len38,l1];decide
 have ql : Q.length=3224 := by decide
 apply large39 D Q bnd _ raised _ _ n
 · change 32 ≤ (big B 0).length;omega
 · change 2*(Q.length+2)<(big B 2).length;omega
 · change NoSq (Z ++ (big B 2).take (2*(Q.length+2)))
   rw [show 2*(Q.length+2)=(big B 1).length+6 by omega,shape39];exact cert

def c0 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]

def c1 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]

def c2 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]

def c3 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]

def c4 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]

def c5 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]

def c6 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]

def c7 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]

def c8 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]

def c9 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]

def c10 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]

def c11 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]

def c12 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]

def c13 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]

def c14 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]

def c15 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]

def c16 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]

def c17 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]

def c18 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]

def c19 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]

def c20 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]

def c21 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]

def c22 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]

def c23 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]

def c24 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]

def c25 : List ℕ := [1, 2, 0, 1, 0, 3]

def baseD := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25

def baseWord := center ++ liftLast (big baseD 0)

def bits0 : ℕ := 78493872667496064115791582487945532951493301732603015465572907271917313767726847992559606029222139328160843139331029045608789302626442419024121798494949168740682065937515110445401807649250791212237092106784378080634723665869302870357898582359507504561502571172740522131685471168690266990428487486011763211233292198440307663481803571414902270902252875883835077823207358253070492373924137054800954174840772621769868400093404830567383958524218272326818087686774590341596560530181485140501687135174062808323254609398332305158582366844872772618391330808948989211206670393337088331333166910165258786141314644181606316385756872889137665288953974101505561715728939862569665336924824830541916694392066184511977343112315589367650356512350344704659006497866020087285014305188363580278264463717944238742011856619244503449225961589982401034842606867843895180777024569917705638185040465229360451964301346943929751731013886449402688318869419847775706623091746335924537304590498

def bits1 : ℕ := 4117613250220617082882252514194675340180183458440552329997146188280930984351283696098887084730429107527407333754719034949539566843830716220428200011164864129450899107003807806282241944535942586682108116189306111886651326402075326977097937262117989120145633912612910868004840474906288891322224400873193835330816291180131557225359840518951273285264101171057813817648524295288019674422717913449875149242236645642200982894102597306906686260354400821264369963191497797950182470673459864201500604116014204016186105551948233920557552025936168316694124259172494576165443964877955651083438385369904530547479666515131621348780937300849535984182505852729064810139110932613648593832916631707284890417405519463965230725526272190548264342591954380501553528662499955525054189003086121613213847829911316826619776379817897379363287682054067724383791507491437771224345834564552894111006453823147329566594585444522868352524750513749718285555985293166419939261129202316257910202920

def bits2 : ℕ := 61779270130673477546428949763907905848011863175122291364405787967934651175546232999467303849876350467544925536249042469752782747880047776020008452940240387929071956814836497832261470820779883184295411997326641858320284174196274388594805808178459047794787198238340440123585628420084103248551908868202007800952572225638459119641444145150028775917963690000567088328560342697425177441952484798467769016432471128911872736246128828460052229906026702944635616545483933479166728519929312089474818029228779404720179754552951171573598287227534537485834689428103668611081839111954285082151515167692686269210360096648680954924954466005710509403876740766783564122863834136895603593516748163019452656886662304519139867579208790739259986437739949788733216993333682535349285580690024244605616276257665498307668379883024892556515854384708564743414193732306572613982255891703224125033424915204794397995920241952514079468079846422210661613440812742870922828954921070021888473825280

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem shape37 : baseWord = center ++ (((pairs baseD ++ pairs (ruler 3)) ++ pairs [0,1,2,0,1]) ++ (pairs baseD ++ pairs (liftLast (ruler 3)))) := by
  unfold baseWord big positiveCode;rw [lift_pairs,lift_cat _ _ (by simp [show ruler 3 ≠ [] by decide]),lift_cat _ _ (by decide)];simp only [pairs_app]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def baseTree : Code := (.cat (.leaf (pairs c0)) (.cat (.leaf (pairs c1)) (.cat (.leaf (pairs c2)) (.cat (.leaf (pairs c3)) (.cat (.leaf (pairs c4)) (.cat (.leaf (pairs c5)) (.cat (.leaf (pairs c6)) (.cat (.leaf (pairs c7)) (.cat (.leaf (pairs c8)) (.cat (.leaf (pairs c9)) (.cat (.leaf (pairs c10)) (.cat (.leaf (pairs c11)) (.cat (.leaf (pairs c12)) (.cat (.leaf (pairs c13)) (.cat (.leaf (pairs c14)) (.cat (.leaf (pairs c15)) (.cat (.leaf (pairs c16)) (.cat (.leaf (pairs c17)) (.cat (.leaf (pairs c18)) (.cat (.leaf (pairs c19)) (.cat (.leaf (pairs c20)) (.cat (.leaf (pairs c21)) (.cat (.leaf (pairs c22)) (.cat (.leaf (pairs c23)) (.cat (.leaf (pairs c24)) (.leaf (pairs c25)))))))))))))))))))))))))))
theorem tree_generic (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 : List ℕ) : ((.cat (.leaf (pairs c0)) (.cat (.leaf (pairs c1)) (.cat (.leaf (pairs c2)) (.cat (.leaf (pairs c3)) (.cat (.leaf (pairs c4)) (.cat (.leaf (pairs c5)) (.cat (.leaf (pairs c6)) (.cat (.leaf (pairs c7)) (.cat (.leaf (pairs c8)) (.cat (.leaf (pairs c9)) (.cat (.leaf (pairs c10)) (.cat (.leaf (pairs c11)) (.cat (.leaf (pairs c12)) (.cat (.leaf (pairs c13)) (.cat (.leaf (pairs c14)) (.cat (.leaf (pairs c15)) (.cat (.leaf (pairs c16)) (.cat (.leaf (pairs c17)) (.cat (.leaf (pairs c18)) (.cat (.leaf (pairs c19)) (.cat (.leaf (pairs c20)) (.cat (.leaf (pairs c21)) (.cat (.leaf (pairs c22)) (.cat (.leaf (pairs c23)) (.cat (.leaf (pairs c24)) (.leaf (pairs c25))))))))))))))))))))))))))) : Code).word = pairs (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25) := by simp only [Code.word,pairs_app,List.append_assoc]
theorem baseTree_word : baseTree.word = pairs baseD := tree_generic c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25
def wholeTree : Code := .cat (.leaf center) (.cat (.cat (.cat baseTree (.leaf (pairs (ruler 3)))) (.leaf (pairs [0,1,2,0,1]))) (.cat baseTree (.leaf (pairs (liftLast (ruler 3))))))
theorem wholeTree_word : wholeTree.word=baseWord := by rw [shape37]; simp only [wholeTree,Code.word,baseTree_word]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem datum0 : baseWord.length = 3196 := by rw [←wholeTree_word,sized]; exact (of_decide_eq_true rfl : wholeTree.size=3196)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem datum1 : plane 0 baseWord = bits0 := by rw [←wholeTree_word,bitEq]; exact (of_decide_eq_true rfl : wholeTree.bits 0=bits0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem datum2 : plane 1 baseWord = bits1 := by rw [←wholeTree_word,bitEq]; exact (of_decide_eq_true rfl : wholeTree.bits 1=bits1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem datum3 : plane 2 baseWord = bits2 := by rw [←wholeTree_word,bitEq]; exact (of_decide_eq_true rfl : wholeTree.bits 2=bits2)
def okPer (p : ℕ) := check37 bits0 bits1 bits2 3196 p

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per0 : ((List.range 32).all (fun t => okPer (1+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per32 : ((List.range 32).all (fun t => okPer (33+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per64 : ((List.range 32).all (fun t => okPer (65+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per96 : ((List.range 32).all (fun t => okPer (97+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per128 : ((List.range 32).all (fun t => okPer (129+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per160 : ((List.range 32).all (fun t => okPer (161+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per192 : ((List.range 32).all (fun t => okPer (193+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per224 : ((List.range 32).all (fun t => okPer (225+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per256 : ((List.range 32).all (fun t => okPer (257+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per288 : ((List.range 32).all (fun t => okPer (289+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per320 : ((List.range 32).all (fun t => okPer (321+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per352 : ((List.range 32).all (fun t => okPer (353+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per384 : ((List.range 32).all (fun t => okPer (385+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per416 : ((List.range 32).all (fun t => okPer (417+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per448 : ((List.range 32).all (fun t => okPer (449+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per480 : ((List.range 32).all (fun t => okPer (481+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per512 : ((List.range 32).all (fun t => okPer (513+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per544 : ((List.range 32).all (fun t => okPer (545+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per576 : ((List.range 32).all (fun t => okPer (577+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per608 : ((List.range 32).all (fun t => okPer (609+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per640 : ((List.range 32).all (fun t => okPer (641+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per672 : ((List.range 32).all (fun t => okPer (673+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per704 : ((List.range 32).all (fun t => okPer (705+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per736 : ((List.range 32).all (fun t => okPer (737+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per768 : ((List.range 32).all (fun t => okPer (769+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per800 : ((List.range 32).all (fun t => okPer (801+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per832 : ((List.range 32).all (fun t => okPer (833+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per864 : ((List.range 32).all (fun t => okPer (865+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per896 : ((List.range 32).all (fun t => okPer (897+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per928 : ((List.range 32).all (fun t => okPer (929+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per960 : ((List.range 32).all (fun t => okPer (961+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per992 : ((List.range 32).all (fun t => okPer (993+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1024 : ((List.range 32).all (fun t => okPer (1025+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1056 : ((List.range 32).all (fun t => okPer (1057+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1088 : ((List.range 32).all (fun t => okPer (1089+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1120 : ((List.range 32).all (fun t => okPer (1121+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1152 : ((List.range 32).all (fun t => okPer (1153+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1184 : ((List.range 32).all (fun t => okPer (1185+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1216 : ((List.range 32).all (fun t => okPer (1217+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1248 : ((List.range 32).all (fun t => okPer (1249+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1280 : ((List.range 32).all (fun t => okPer (1281+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1312 : ((List.range 32).all (fun t => okPer (1313+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1344 : ((List.range 32).all (fun t => okPer (1345+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1376 : ((List.range 32).all (fun t => okPer (1377+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1408 : ((List.range 32).all (fun t => okPer (1409+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1440 : ((List.range 32).all (fun t => okPer (1441+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1472 : ((List.range 32).all (fun t => okPer (1473+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1504 : ((List.range 32).all (fun t => okPer (1505+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1536 : ((List.range 32).all (fun t => okPer (1537+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem per1568 : ((List.range 30).all (fun t => okPer (1569+t))) = true := by decide

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem allPer (p : ℕ) (hp : 0<p) (hl : p≤1598) : okPer p := by
  by_cases e0 : p ≤ 32
  · simpa only [show 1+(p-1)=p by omega] using List.all_eq_true.mp per0 (p-1) (List.mem_range.mpr (by omega))
  by_cases e32 : p ≤ 64
  · simpa only [show 33+(p-33)=p by omega] using List.all_eq_true.mp per32 (p-33) (List.mem_range.mpr (by omega))
  by_cases e64 : p ≤ 96
  · simpa only [show 65+(p-65)=p by omega] using List.all_eq_true.mp per64 (p-65) (List.mem_range.mpr (by omega))
  by_cases e96 : p ≤ 128
  · simpa only [show 97+(p-97)=p by omega] using List.all_eq_true.mp per96 (p-97) (List.mem_range.mpr (by omega))
  by_cases e128 : p ≤ 160
  · simpa only [show 129+(p-129)=p by omega] using List.all_eq_true.mp per128 (p-129) (List.mem_range.mpr (by omega))
  by_cases e160 : p ≤ 192
  · simpa only [show 161+(p-161)=p by omega] using List.all_eq_true.mp per160 (p-161) (List.mem_range.mpr (by omega))
  by_cases e192 : p ≤ 224
  · simpa only [show 193+(p-193)=p by omega] using List.all_eq_true.mp per192 (p-193) (List.mem_range.mpr (by omega))
  by_cases e224 : p ≤ 256
  · simpa only [show 225+(p-225)=p by omega] using List.all_eq_true.mp per224 (p-225) (List.mem_range.mpr (by omega))
  by_cases e256 : p ≤ 288
  · simpa only [show 257+(p-257)=p by omega] using List.all_eq_true.mp per256 (p-257) (List.mem_range.mpr (by omega))
  by_cases e288 : p ≤ 320
  · simpa only [show 289+(p-289)=p by omega] using List.all_eq_true.mp per288 (p-289) (List.mem_range.mpr (by omega))
  by_cases e320 : p ≤ 352
  · simpa only [show 321+(p-321)=p by omega] using List.all_eq_true.mp per320 (p-321) (List.mem_range.mpr (by omega))
  by_cases e352 : p ≤ 384
  · simpa only [show 353+(p-353)=p by omega] using List.all_eq_true.mp per352 (p-353) (List.mem_range.mpr (by omega))
  by_cases e384 : p ≤ 416
  · simpa only [show 385+(p-385)=p by omega] using List.all_eq_true.mp per384 (p-385) (List.mem_range.mpr (by omega))
  by_cases e416 : p ≤ 448
  · simpa only [show 417+(p-417)=p by omega] using List.all_eq_true.mp per416 (p-417) (List.mem_range.mpr (by omega))
  by_cases e448 : p ≤ 480
  · simpa only [show 449+(p-449)=p by omega] using List.all_eq_true.mp per448 (p-449) (List.mem_range.mpr (by omega))
  by_cases e480 : p ≤ 512
  · simpa only [show 481+(p-481)=p by omega] using List.all_eq_true.mp per480 (p-481) (List.mem_range.mpr (by omega))
  by_cases e512 : p ≤ 544
  · simpa only [show 513+(p-513)=p by omega] using List.all_eq_true.mp per512 (p-513) (List.mem_range.mpr (by omega))
  by_cases e544 : p ≤ 576
  · simpa only [show 545+(p-545)=p by omega] using List.all_eq_true.mp per544 (p-545) (List.mem_range.mpr (by omega))
  by_cases e576 : p ≤ 608
  · simpa only [show 577+(p-577)=p by omega] using List.all_eq_true.mp per576 (p-577) (List.mem_range.mpr (by omega))
  by_cases e608 : p ≤ 640
  · simpa only [show 609+(p-609)=p by omega] using List.all_eq_true.mp per608 (p-609) (List.mem_range.mpr (by omega))
  by_cases e640 : p ≤ 672
  · simpa only [show 641+(p-641)=p by omega] using List.all_eq_true.mp per640 (p-641) (List.mem_range.mpr (by omega))
  by_cases e672 : p ≤ 704
  · simpa only [show 673+(p-673)=p by omega] using List.all_eq_true.mp per672 (p-673) (List.mem_range.mpr (by omega))
  by_cases e704 : p ≤ 736
  · simpa only [show 705+(p-705)=p by omega] using List.all_eq_true.mp per704 (p-705) (List.mem_range.mpr (by omega))
  by_cases e736 : p ≤ 768
  · simpa only [show 737+(p-737)=p by omega] using List.all_eq_true.mp per736 (p-737) (List.mem_range.mpr (by omega))
  by_cases e768 : p ≤ 800
  · simpa only [show 769+(p-769)=p by omega] using List.all_eq_true.mp per768 (p-769) (List.mem_range.mpr (by omega))
  by_cases e800 : p ≤ 832
  · simpa only [show 801+(p-801)=p by omega] using List.all_eq_true.mp per800 (p-801) (List.mem_range.mpr (by omega))
  by_cases e832 : p ≤ 864
  · simpa only [show 833+(p-833)=p by omega] using List.all_eq_true.mp per832 (p-833) (List.mem_range.mpr (by omega))
  by_cases e864 : p ≤ 896
  · simpa only [show 865+(p-865)=p by omega] using List.all_eq_true.mp per864 (p-865) (List.mem_range.mpr (by omega))
  by_cases e896 : p ≤ 928
  · simpa only [show 897+(p-897)=p by omega] using List.all_eq_true.mp per896 (p-897) (List.mem_range.mpr (by omega))
  by_cases e928 : p ≤ 960
  · simpa only [show 929+(p-929)=p by omega] using List.all_eq_true.mp per928 (p-929) (List.mem_range.mpr (by omega))
  by_cases e960 : p ≤ 992
  · simpa only [show 961+(p-961)=p by omega] using List.all_eq_true.mp per960 (p-961) (List.mem_range.mpr (by omega))
  by_cases e992 : p ≤ 1024
  · simpa only [show 993+(p-993)=p by omega] using List.all_eq_true.mp per992 (p-993) (List.mem_range.mpr (by omega))
  by_cases e1024 : p ≤ 1056
  · simpa only [show 1025+(p-1025)=p by omega] using List.all_eq_true.mp per1024 (p-1025) (List.mem_range.mpr (by omega))
  by_cases e1056 : p ≤ 1088
  · simpa only [show 1057+(p-1057)=p by omega] using List.all_eq_true.mp per1056 (p-1057) (List.mem_range.mpr (by omega))
  by_cases e1088 : p ≤ 1120
  · simpa only [show 1089+(p-1089)=p by omega] using List.all_eq_true.mp per1088 (p-1089) (List.mem_range.mpr (by omega))
  by_cases e1120 : p ≤ 1152
  · simpa only [show 1121+(p-1121)=p by omega] using List.all_eq_true.mp per1120 (p-1121) (List.mem_range.mpr (by omega))
  by_cases e1152 : p ≤ 1184
  · simpa only [show 1153+(p-1153)=p by omega] using List.all_eq_true.mp per1152 (p-1153) (List.mem_range.mpr (by omega))
  by_cases e1184 : p ≤ 1216
  · simpa only [show 1185+(p-1185)=p by omega] using List.all_eq_true.mp per1184 (p-1185) (List.mem_range.mpr (by omega))
  by_cases e1216 : p ≤ 1248
  · simpa only [show 1217+(p-1217)=p by omega] using List.all_eq_true.mp per1216 (p-1217) (List.mem_range.mpr (by omega))
  by_cases e1248 : p ≤ 1280
  · simpa only [show 1249+(p-1249)=p by omega] using List.all_eq_true.mp per1248 (p-1249) (List.mem_range.mpr (by omega))
  by_cases e1280 : p ≤ 1312
  · simpa only [show 1281+(p-1281)=p by omega] using List.all_eq_true.mp per1280 (p-1281) (List.mem_range.mpr (by omega))
  by_cases e1312 : p ≤ 1344
  · simpa only [show 1313+(p-1313)=p by omega] using List.all_eq_true.mp per1312 (p-1313) (List.mem_range.mpr (by omega))
  by_cases e1344 : p ≤ 1376
  · simpa only [show 1345+(p-1345)=p by omega] using List.all_eq_true.mp per1344 (p-1345) (List.mem_range.mpr (by omega))
  by_cases e1376 : p ≤ 1408
  · simpa only [show 1377+(p-1377)=p by omega] using List.all_eq_true.mp per1376 (p-1377) (List.mem_range.mpr (by omega))
  by_cases e1408 : p ≤ 1440
  · simpa only [show 1409+(p-1409)=p by omega] using List.all_eq_true.mp per1408 (p-1409) (List.mem_range.mpr (by omega))
  by_cases e1440 : p ≤ 1472
  · simpa only [show 1441+(p-1441)=p by omega] using List.all_eq_true.mp per1440 (p-1441) (List.mem_range.mpr (by omega))
  by_cases e1472 : p ≤ 1504
  · simpa only [show 1473+(p-1473)=p by omega] using List.all_eq_true.mp per1472 (p-1473) (List.mem_range.mpr (by omega))
  by_cases e1504 : p ≤ 1536
  · simpa only [show 1505+(p-1505)=p by omega] using List.all_eq_true.mp per1504 (p-1505) (List.mem_range.mpr (by omega))
  by_cases e1536 : p ≤ 1568
  · simpa only [show 1537+(p-1537)=p by omega] using List.all_eq_true.mp per1536 (p-1537) (List.mem_range.mpr (by omega))
  by_cases e1568 : p ≤ 1598
  · simpa only [show 1569+(p-1569)=p by omega] using List.all_eq_true.mp per1568 (p-1569) (List.mem_range.mpr (by omega))
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem actualBase37 : NoSq baseWord := by
  apply finite_sound;intro p hp hb;rw [datum1,datum2,datum3,datum0];rw [datum0] at hb;apply allPer p hp;omega

def Forced (p : List ℕ) : List ℕ → Prop
  | [] => True
  | c::cs => (∀ b < c, EndsSq (p ++ [b])) ∧ Forced (p ++ [c]) cs

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noSq_ends {w : List ℕ} (h : NoSq w) : ¬ EndsSq w := by
 intro ⟨p,hp,hb,he⟩;apply h (w.length-2*p) p hp (by omega);intro i ha hi
 let t:=i-(w.length-2*p)
 have ht : t<p := by dsimp [t];omega
 have e:=congrArg (fun l : List ℕ => l[t]?) he
 simp only [List.getElem?_drop,List.getElem?_take_of_lt ht] at e
 rw [show w.length-p+t=i+p by dsimp [t];omega,show w.length-2*p+t=i by dsimp [t];omega] at e
 exact e.symm

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noSq_pre {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
 intro a p hp hb he;apply h a p hp (by simp; omega);intro i ha hi
 simpa only [List.getElem?_append_left (show i<u.length by omega), List.getElem?_append_left (show i+p<u.length by omega)] using he i ha hi

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem greedy_steps {init : List ℕ} (m : ℕ) (v : List ℕ) (hf : Forced (word init m) v) (hs : NoSq (word init m ++ v)) : word init (m+v.length) = word init m ++ v := by
 induction v generalizing m with
 | nil => simp
 | cons c cs ih =>
   have hc : NoSq ((word init m ++ [c]) ++ cs) := by simpa using hs
   have e : next (word init m) = c := le_antisymm (Nat.sInf_le (s:={b : ℕ | ¬ EndsSq (word init m ++ [b])}) (noSq_ends (noSq_pre hc))) (by by_contra! h;exact next_ok _ (hf.1 _ h))
   have ee : word init (m+1) = word init m ++ [c] := by simp only [word,e]
   have out:=ih (m+1) (ee ▸ hf.2) (ee ▸ hc)
   rw [ee] at out;simpa [Nat.add_assoc,Nat.add_comm 1] using out

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_pad (p w : List ℕ) (h : EndsSq w) : EndsSq (p++w) := by
  induction p with | nil => exact h | cons k t ih => exact ends_mono k _ ih

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_center (p : List ℕ) (hb : EndsSq (p ++ rot)) : Forced p center := by
  simp only [center, Forced, Nat.not_lt_zero, false_implies, implies_true, forall_const, true_and,List.append_assoc,List.cons_append,List.nil_append] 
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | apply ends_pad p _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩ | exact ⟨4,by decide,by decide,by decide⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lemma42 (d : List ℕ) (n : ℕ) : Forced (liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) center := force_center _ (blocked_rot d n)

def gHead : List ℕ := [0,1,0,2,0,3,0,1]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem gBlocked (d : List ℕ) (n : ℕ) (p : List ℕ) :
    Forced ((p ++ [2]) ++ big (d++[2,0,1,0,3]) (n+1)) (gHead ++ [2]) := by
  let h := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
  rw [big_step]; change Forced ((p ++ [2]) ++ ((h ++ center) ++ h)) (gHead ++ [2])
  let ctx := (p ++ [2]) ++ ((h ++ center) ++ h)
  have hb : EndsSq (ctx ++ rot) := by
    change EndsSq (((p ++ [2]) ++ ((h ++ center) ++ h)) ++ rot)
    have he : EndsSq (h ++ rot) := blocked_rot d n
    have he2 : EndsSq (((p ++ [2]) ++ (h ++ center)) ++ (h ++ rot)) := ends_pad _ _ he
    simpa only [List.append_assoc] using he2
  have hz : EndsSq (ctx ++ (gHead ++ [0])) := by
    let t := [2] ++ h ++ (gHead ++ [0])
    have hh := ends_twice p t (by simp [t])
    simpa only [t,ctx,gHead,center,List.append_assoc,List.cons_append,List.nil_append] using hh
  change Forced ctx (gHead ++ [2])
  simp only [gHead, List.cons_append,List.nil_append, Forced, Nat.not_lt_zero, false_implies, implies_true, true_and,List.append_assoc]
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | exact hz | apply ends_pad ctx _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_decompose {w : List ℕ} (h : EndsSq w) : ∃ p t, t ≠ [] ∧ w = p ++ t ++ t := by
  obtain ⟨l,hl,hn,he⟩ := h
  let p := w.take (w.length-2*l)
  let t := (w.drop (w.length-2*l)).take l
  have split : w = p ++ w.drop (w.length-2*l) := (List.take_append_drop ..).symm
  have ed : (w.drop (w.length-2*l)).drop l = t := by rw [List.drop_drop,show w.length-2*l+l=w.length-l by omega]; exact he
  have et : w.drop (w.length-2*l) = t ++ t := by
    conv_rhs => rhs; rw [← ed]
    exact (List.take_append_drop l _).symm
  refine ⟨p,t,?_,by simpa only [List.append_assoc] using split.trans (congrArg (p++·) et)⟩
  intro ht; have hh := congrArg List.length ht; simp [t] at hh; omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ends_pairs {w : List ℕ} (h : EndsSq w) : EndsSq (pairs w) := by
  obtain ⟨p,t,ht,rfl⟩ := ends_decompose h
  rw [pairs_app,pairs_app]; apply ends_twice; cases t with | nil => contradiction | cons _ _ => simp [pairs]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_pairs {p v} (h : Forced p v) : Forced (pairs p) (pairs v) := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := h
    change (_ ∧ _ ∧ _)
    refine ⟨by omega, ?_, ?_⟩
    · intro b hb; cases b with
      | zero => simpa only [List.append_assoc,List.cons_append,List.nil_append] using ends_twice (pairs p) [0] (by decide)
      | succ b => simpa [pairs_app,pairs,List.append_assoc] using ends_pairs (hx b (by omega))
    · simpa [pairs_app,pairs,List.append_assoc] using ih ht

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_ruler (n : ℕ) : Forced [] (ruler n) := by
  induction n with
  | zero => exact ⟨by omega, trivial⟩
  | succ n ih => exact force_pairs ih

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_pad {p v} (h : Forced p v) (u) : Forced (u++p) v := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨fun b hb => by simpa only [List.append_assoc] using ends_pad u _ (h.1 b hb), by simpa only [List.append_assoc] using ih h.2⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_cat {p u v} : Forced p (u++v) ↔ Forced p u ∧ Forced (p++u) v := by
  induction u generalizing p with
  | nil => simp [Forced]
  | cons x xs ih => simp only [List.cons_append, Forced, ih,List.append_assoc,List.cons_append,List.nil_append,and_assoc]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem force_raise {p u : List ℕ} {m} (hf : Forced p (u++[m])) (he : EndsSq (p++u++[m])) : Forced p (u++[m+1]) := by
  obtain ⟨hu, hm⟩ := force_cat.mp hf
  refine force_cat.mpr ⟨hu, fun b hb => ?_, trivial⟩
  by_cases e : b=m
  · simpa [e] using he
  · exact hm.1 b (by omega)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem raised_double {p v : List ℕ} (h : Forced p v) (hp : EndsSq (p++v)) : Forced p (liftLast v) := by
  induction v using List.reverseRecOn with
  | nil => trivial
  | append_singleton u x ih =>
    rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _]
    exact force_raise h (by simpa only [List.append_assoc] using hp)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem lemma43_ind (d : List ℕ) (base : Forced center (liftLast (big (d++[2,0,1,0,3]) 0))) (n : ℕ) : Forced center (liftLast (big (d++[2,0,1,0,3]) n)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let v := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
    have hv : Forced center v := force_cat.mpr ⟨ih, by simpa using force_pad (force_ruler (n+5)) (center ++ liftLast (big (d++[2,0,1,0,3]) n))⟩
    have hc : Forced (center++v) center := force_pad (lemma42 d n) center
    have hv2 : Forced ((center++v)++center) v := force_pad hv (center++v)
    rw [big_step]; change Forced center (liftLast ((v ++ center) ++ v)); apply raised_double
    · exact force_cat.mpr ⟨force_cat.mpr ⟨hv,hc⟩, by simpa only [List.append_assoc] using hv2⟩
    · have hh := ends_twice [] (center ++ v) (by simp [center])
      simpa only [List.nil_append,List.append_assoc] using hh

def certRow (w : List ℕ) (m : ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => (decide (0 < k ∧ (((m::w).drop k).take k).length = k) && decide ((m::w).take k = ((m::w).drop k).take k)) && certRow w (m+1) ks

def certBlock (w : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | ks::rs => certRow w 0 ks && certBlock (ks.length :: w) rs

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sq_rev {p : List ℕ} {k} (hk : 0 < k ∧ 2*k ≤ p.length) (he : p.take k = (p.drop k).take k) : EndsSq p.reverse := by
  let t := p.take k
  have e : p = t ++ t ++ p.drop (k+k) := by
    conv_rhs => lhs; rhs; change p.take k; rw [he]
    simp [t,List.append_assoc,← List.drop_drop]
  have hn : t.reverse ≠ [] := by intro h; have hh := congrArg List.length h; simp only [List.length_reverse,t,List.length_take,List.length_nil] at hh; omega
  have eqr := congrArg List.reverse e
  simp only [List.reverse_append] at eqr
  rw [eqr, ← List.append_assoc]; exact ends_twice _ _ hn

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem row_sound {w a ks} (h : certRow w a ks) : ∀ b, a ≤ b → b < a+ks.length → EndsSq ((b::w).reverse) := by
  induction ks generalizing a with
  | nil => intro b hab hlt; simp at hlt; omega
  | cons k ks ih =>
    simp only [certRow,Bool.and_eq_true,decide_eq_true_eq] at h
    intro b hab hlt; by_cases he : b=a
    · subst b; apply sq_rev _ h.1.2
      have hz := h.1.1.2
      simp only [List.length_take,List.length_drop] at hz
      exact ⟨h.1.1.1, by omega⟩
    · apply ih h.2 b <;> simp_all <;> omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem block_sound {w rs} (h : certBlock w rs) : Forced w.reverse (rs.map List.length) := by
  induction rs generalizing w with
  | nil => trivial
  | cons ks rs ih =>
    simp only [certBlock,Bool.and_eq_true] at h
    refine ⟨fun b hb => ?_, ?_⟩
    · simpa using row_sound h.1 b (Nat.zero_le _) (by simpa using hb)
    · simpa using ih h.2

def d43 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]

def w0 : List ℕ := [0,1,2,0,1]

def u0 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]

def ks0 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

def w1 := w0 ++ u0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv0 : Forced w0 u0 := by
  have h : certBlock (w0.reverse) ks0 := by decide
  have e : ks0.map List.length = u0 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u1 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]

def ks1 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]

def w2 := w1 ++ u1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv1 : Forced w1 u1 := by
  have h : certBlock (w1.reverse) ks1 := by decide
  have e : ks1.map List.length = u1 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u2 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]

def ks2 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]

def w3 := w2 ++ u2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv2 : Forced w2 u2 := by
  have h : certBlock (w2.reverse) ks2 := by decide
  have e : ks2.map List.length = u2 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u3 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]

def ks3 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]

def w4 := w3 ++ u3

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv3 : Forced w3 u3 := by
  have h : certBlock (w3.reverse) ks3 := by decide
  have e : ks3.map List.length = u3 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u4 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]

def ks4 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

def w5 := w4 ++ u4

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv4 : Forced w4 u4 := by
  have h : certBlock (w4.reverse) ks4 := by decide
  have e : ks4.map List.length = u4 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u5 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]

def ks5 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], []]

def w6 := w5 ++ u5

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv5 : Forced w5 u5 := by
  have h : certBlock (w5.reverse) ks5 := by decide
  have e : ks5.map List.length = u5 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u6 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]

def ks6 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], []]

def w7 := w6 ++ u6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv6 : Forced w6 u6 := by
  have h : certBlock (w6.reverse) ks6 := by decide
  have e : ks6.map List.length = u6 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u7 : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]

def ks7 : List (List ℕ) := [[1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]

def w8 := w7 ++ u7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv7 : Forced w7 u7 := by
  have h : certBlock (w7.reverse) ks7 := by decide
  have e : ks7.map List.length = u7 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u8 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0]

def ks8 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], []]

def w9 := w8 ++ u8

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv8 : Forced w8 u8 := by
  have h : certBlock (w8.reverse) ks8 := by decide
  have e : ks8.map List.length = u8 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u9 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

def ks9 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w10 := w9 ++ u9

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv9 : Forced w9 u9 := by
  have h : certBlock (w9.reverse) ks9 := by decide
  have e : ks9.map List.length = u9 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u10 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]

def ks10 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

def w11 := w10 ++ u10

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv10 : Forced w10 u10 := by
  have h : certBlock (w10.reverse) ks10 := by decide
  have e : ks10.map List.length = u10 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u11 : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]

def ks11 : List (List ℕ) := [[1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

def w12 := w11 ++ u11

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv11 : Forced w11 u11 := by
  have h : certBlock (w11.reverse) ks11 := by decide
  have e : ks11.map List.length = u11 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u12 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]

def ks12 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1]]

def w13 := w12 ++ u12

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv12 : Forced w12 u12 := by
  have h : certBlock (w12.reverse) ks12 := by decide
  have e : ks12.map List.length = u12 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u13 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

def ks13 : List (List ℕ) := [[26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w14 := w13 ++ u13

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv13 : Forced w13 u13 := by
  have h : certBlock (w13.reverse) ks13 := by decide
  have e : ks13.map List.length = u13 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u14 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]

def ks14 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

def w15 := w14 ++ u14

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv14 : Forced w14 u14 := by
  have h : certBlock (w14.reverse) ks14 := by decide
  have e : ks14.map List.length = u14 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u15 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]

def ks15 : List (List ℕ) := [[1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

def w16 := w15 ++ u15

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv15 : Forced w15 u15 := by
  have h : certBlock (w15.reverse) ks15 := by decide
  have e : ks15.map List.length = u15 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u16 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]

def ks16 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1]]

def w17 := w16 ++ u16

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv16 : Forced w16 u16 := by
  have h : certBlock (w16.reverse) ks16 := by decide
  have e : ks16.map List.length = u16 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u17 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

def ks17 : List (List ℕ) := [[8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w18 := w17 ++ u17

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv17 : Forced w17 u17 := by
  have h : certBlock (w17.reverse) ks17 := by decide
  have e : ks17.map List.length = u17 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u18 : List ℕ := [0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]

def ks18 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], []]

def w19 := w18 ++ u18

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv18 : Forced w18 u18 := by
  have h : certBlock (w18.reverse) ks18 := by decide
  have e : ks18.map List.length = u18 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u19 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]

def ks19 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1]]

def w20 := w19 ++ u19

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv19 : Forced w19 u19 := by
  have h : certBlock (w19.reverse) ks19 := by decide
  have e : ks19.map List.length = u19 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u20 : List ℕ := [2, 0, 1, 0, 3]

def ks20 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2, 255]]

def w21 := w20 ++ u20

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv20 : Forced w20 u20 := by
  have h : certBlock (w20.reverse) ks20 := by decide
  have e : ks20.map List.length = u20 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u21 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3]

def ks21 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

def w22 := w21 ++ u21

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv21 : Forced w21 u21 := by
  have h : certBlock (w21.reverse) ks21 := by decide
  have e : ks21.map List.length = u21 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u22 : List ℕ := [0, 1, 2, 0, 1]

def ks22 : List (List ℕ) := [[], [1], [8, 1], [], [1]]

def w23 := w22 ++ u22

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv22 : Forced w22 u22 := by
  have h : certBlock (w22.reverse) ks22 := by decide
  have e : ks22.map List.length = u22 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks23 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

def w24 := w23 ++ u0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv23 : Forced w23 u0 := by
  have h : certBlock (w23.reverse) ks23 := by decide
  have e : ks23.map List.length = u0 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks24 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]

def w25 := w24 ++ u1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv24 : Forced w24 u1 := by
  have h : certBlock (w24.reverse) ks24 := by decide
  have e : ks24.map List.length = u1 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks25 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]

def w26 := w25 ++ u2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv25 : Forced w25 u2 := by
  have h : certBlock (w25.reverse) ks25 := by decide
  have e : ks25.map List.length = u2 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks26 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]

def w27 := w26 ++ u3

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv26 : Forced w26 u3 := by
  have h : certBlock (w26.reverse) ks26 := by decide
  have e : ks26.map List.length = u3 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks27 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

def w28 := w27 ++ u4

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv27 : Forced w27 u4 := by
  have h : certBlock (w27.reverse) ks27 := by decide
  have e : ks27.map List.length = u4 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks28 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], []]

def w29 := w28 ++ u5

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv28 : Forced w28 u5 := by
  have h : certBlock (w28.reverse) ks28 := by decide
  have e : ks28.map List.length = u5 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks29 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], []]

def w30 := w29 ++ u6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv29 : Forced w29 u6 := by
  have h : certBlock (w29.reverse) ks29 := by decide
  have e : ks29.map List.length = u6 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks30 : List (List ℕ) := [[1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]

def w31 := w30 ++ u7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv30 : Forced w30 u7 := by
  have h : certBlock (w30.reverse) ks30 := by decide
  have e : ks30.map List.length = u7 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks31 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], []]

def w32 := w31 ++ u8

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv31 : Forced w31 u8 := by
  have h : certBlock (w31.reverse) ks31 := by decide
  have e : ks31.map List.length = u8 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks32 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w33 := w32 ++ u9

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv32 : Forced w32 u9 := by
  have h : certBlock (w32.reverse) ks32 := by decide
  have e : ks32.map List.length = u9 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks33 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

def w34 := w33 ++ u10

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv33 : Forced w33 u10 := by
  have h : certBlock (w33.reverse) ks33 := by decide
  have e : ks33.map List.length = u10 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks34 : List (List ℕ) := [[1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

def w35 := w34 ++ u11

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv34 : Forced w34 u11 := by
  have h : certBlock (w34.reverse) ks34 := by decide
  have e : ks34.map List.length = u11 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks35 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1]]

def w36 := w35 ++ u12

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv35 : Forced w35 u12 := by
  have h : certBlock (w35.reverse) ks35 := by decide
  have e : ks35.map List.length = u12 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks36 : List (List ℕ) := [[26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w37 := w36 ++ u13

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv36 : Forced w36 u13 := by
  have h : certBlock (w36.reverse) ks36 := by decide
  have e : ks36.map List.length = u13 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks37 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

def w38 := w37 ++ u14

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv37 : Forced w37 u14 := by
  have h : certBlock (w37.reverse) ks37 := by decide
  have e : ks37.map List.length = u14 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks38 : List (List ℕ) := [[1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

def w39 := w38 ++ u15

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv38 : Forced w38 u15 := by
  have h : certBlock (w38.reverse) ks38 := by decide
  have e : ks38.map List.length = u15 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks39 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1]]

def w40 := w39 ++ u16

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv39 : Forced w39 u16 := by
  have h : certBlock (w39.reverse) ks39 := by decide
  have e : ks39.map List.length = u16 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks40 : List (List ℕ) := [[8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

def w41 := w40 ++ u17

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv40 : Forced w40 u17 := by
  have h : certBlock (w40.reverse) ks40 := by decide
  have e : ks40.map List.length = u17 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks41 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], []]

def w42 := w41 ++ u18

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv41 : Forced w41 u18 := by
  have h : certBlock (w41.reverse) ks41 := by decide
  have e : ks41.map List.length = u18 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks42 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1]]

def w43 := w42 ++ u19

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv42 : Forced w42 u19 := by
  have h : certBlock (w42.reverse) ks42 := by decide
  have e : ks42.map List.length = u19 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def ks43 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2, 255]]

def w44 := w43 ++ u20

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv43 : Forced w43 u20 := by
  have h : certBlock (w43.reverse) ks43 := by decide
  have e : ks43.map List.length = u20 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

def u44 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4]

def ks44 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4, 799]]

def w45 := w44 ++ u44

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fv44 : Forced w44 u44 := by
  have h : certBlock (w44.reverse) ks44 := by decide
  have e : ks44.map List.length = u44 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last44 : Forced w44 u44 := fv44

def end43 := u20 ++ u44

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last43 : Forced w43 end43 := force_cat.mpr ⟨fv43,last44⟩

def end42 := u19 ++ end43

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last42 : Forced w42 end42 := force_cat.mpr ⟨fv42,last43⟩

def end41 := u18 ++ end42

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last41 : Forced w41 end41 := force_cat.mpr ⟨fv41,last42⟩

def end40 := u17 ++ end41

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last40 : Forced w40 end40 := force_cat.mpr ⟨fv40,last41⟩

def end39 := u16 ++ end40

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last39 : Forced w39 end39 := force_cat.mpr ⟨fv39,last40⟩

def end38 := u15 ++ end39

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last38 : Forced w38 end38 := force_cat.mpr ⟨fv38,last39⟩

def end37 := u14 ++ end38

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last37 : Forced w37 end37 := force_cat.mpr ⟨fv37,last38⟩

def end36 := u13 ++ end37

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last36 : Forced w36 end36 := force_cat.mpr ⟨fv36,last37⟩

def end35 := u12 ++ end36

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last35 : Forced w35 end35 := force_cat.mpr ⟨fv35,last36⟩

def end34 := u11 ++ end35

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last34 : Forced w34 end34 := force_cat.mpr ⟨fv34,last35⟩

def end33 := u10 ++ end34

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last33 : Forced w33 end33 := force_cat.mpr ⟨fv33,last34⟩

def end32 := u9 ++ end33

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last32 : Forced w32 end32 := force_cat.mpr ⟨fv32,last33⟩

def end31 := u8 ++ end32

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last31 : Forced w31 end31 := force_cat.mpr ⟨fv31,last32⟩

def end30 := u7 ++ end31

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last30 : Forced w30 end30 := force_cat.mpr ⟨fv30,last31⟩

def end29 := u6 ++ end30

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last29 : Forced w29 end29 := force_cat.mpr ⟨fv29,last30⟩

def end28 := u5 ++ end29

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last28 : Forced w28 end28 := force_cat.mpr ⟨fv28,last29⟩

def end27 := u4 ++ end28

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last27 : Forced w27 end27 := force_cat.mpr ⟨fv27,last28⟩

def end26 := u3 ++ end27

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last26 : Forced w26 end26 := force_cat.mpr ⟨fv26,last27⟩

def end25 := u2 ++ end26

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last25 : Forced w25 end25 := force_cat.mpr ⟨fv25,last26⟩

def end24 := u1 ++ end25

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last24 : Forced w24 end24 := force_cat.mpr ⟨fv24,last25⟩

def end23 := u0 ++ end24

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last23 : Forced w23 end23 := force_cat.mpr ⟨fv23,last24⟩

def end22 := u22 ++ end23

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last22 : Forced w22 end22 := force_cat.mpr ⟨fv22,last23⟩

def end21 := u21 ++ end22

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last21 : Forced w21 end21 := force_cat.mpr ⟨fv21,last22⟩

def end20 := u20 ++ end21

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last20 : Forced w20 end20 := force_cat.mpr ⟨fv20,last21⟩

def end19 := u19 ++ end20

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last19 : Forced w19 end19 := force_cat.mpr ⟨fv19,last20⟩

def end18 := u18 ++ end19

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last18 : Forced w18 end18 := force_cat.mpr ⟨fv18,last19⟩

def end17 := u17 ++ end18

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last17 : Forced w17 end17 := force_cat.mpr ⟨fv17,last18⟩

def end16 := u16 ++ end17

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last16 : Forced w16 end16 := force_cat.mpr ⟨fv16,last17⟩

def end15 := u15 ++ end16

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last15 : Forced w15 end15 := force_cat.mpr ⟨fv15,last16⟩

def end14 := u14 ++ end15

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last14 : Forced w14 end14 := force_cat.mpr ⟨fv14,last15⟩

def end13 := u13 ++ end14

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last13 : Forced w13 end13 := force_cat.mpr ⟨fv13,last14⟩

def end12 := u12 ++ end13

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last12 : Forced w12 end12 := force_cat.mpr ⟨fv12,last13⟩

def end11 := u11 ++ end12

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last11 : Forced w11 end11 := force_cat.mpr ⟨fv11,last12⟩

def end10 := u10 ++ end11

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last10 : Forced w10 end10 := force_cat.mpr ⟨fv10,last11⟩

def end9 := u9 ++ end10

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last9 : Forced w9 end9 := force_cat.mpr ⟨fv9,last10⟩

def end8 := u8 ++ end9

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last8 : Forced w8 end8 := force_cat.mpr ⟨fv8,last9⟩

def end7 := u7 ++ end8

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last7 : Forced w7 end7 := force_cat.mpr ⟨fv7,last8⟩

def end6 := u6 ++ end7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last6 : Forced w6 end6 := force_cat.mpr ⟨fv6,last7⟩

def end5 := u5 ++ end6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last5 : Forced w5 end5 := force_cat.mpr ⟨fv5,last6⟩

def end4 := u4 ++ end5

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last4 : Forced w4 end4 := force_cat.mpr ⟨fv4,last5⟩

def end3 := u3 ++ end4

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last3 : Forced w3 end3 := force_cat.mpr ⟨fv3,last4⟩

def end2 := u2 ++ end3

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last2 : Forced w2 end2 := force_cat.mpr ⟨fv2,last3⟩

def end1 := u1 ++ end2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last1 : Forced w1 end1 := force_cat.mpr ⟨fv1,last2⟩

def end0 := u0 ++ end1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem last0 : Forced w0 end0 := force_cat.mpr ⟨fv0,last1⟩

def actualD := (u0 ++ u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6 ++ u7 ++ u8 ++ u9 ++ u10 ++ u11 ++ u12 ++ u13 ++ u14 ++ u15 ++ u16 ++ u17 ++ u18 ++ u19)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem tailCat (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 tail : List ℕ) : u0 ++ (u1 ++ (u2 ++ (u3 ++ (u4 ++ (u5 ++ (u6 ++ (u7 ++ (u8 ++ (u9 ++ (u10 ++ (u11 ++ (u12 ++ (u13 ++ (u14 ++ (u15 ++ (u16 ++ (u17 ++ (u18 ++ (u19 ++ tail))))))))))))))))))) = u0 ++ u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6 ++ u7 ++ u8 ++ u9 ++ u10 ++ u11 ++ u12 ++ u13 ++ u14 ++ u15 ++ u16 ++ u17 ++ u18 ++ u19 ++ tail := by simp only [List.append_assoc]
theorem fit43 : liftLast (positiveCode (actualD ++ [2,0,1,0,3]) 0) = end0 := by
 have f0 : end0 = actualD ++ end20 := tailCat u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 end20
 have f1 : end23 = actualD ++ end43 := tailCat u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 end43
 rw [f0,end20,end21,end22,f1,end43]
 generalize actualD = d
 unfold positiveCode
 rw [lift_cat _ _ (by simp [show ruler 3 ≠ [] by decide]),lift_cat _ _ (by decide : ruler 3 ≠ [])]
 simp only [List.append_assoc]; rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem real43 (n : ℕ) : Forced center (liftLast (big (actualD++[2,0,1,0,3]) n)) := by
  apply lemma43_ind; unfold big; rw [lift_pairs,fit43]; exact force_pairs (p := w0) last0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem forced45 (n : ℕ) : let b := actualD++[2,0,1,0,3]; let p := liftLast (big b n); Forced p (ruler (n+5) ++ center ++ (p ++ ruler (n+5))) := by
  dsimp only
  let b := actualD ++ [2,0,1,0,3]
  let p := liftLast (big b n)
  let r := ruler (n+5)
  change Forced p ((r ++ center) ++ (p ++ r))
  have hr : ∀ u, Forced u r := fun u => by simpa using force_pad (force_ruler (n+5)) u
  have hc : Forced (p++r) center := lemma42 actualD n
  have hp : Forced ((p++r)++center) p := force_pad (real43 n) (p++r)
  exact force_cat.mpr ⟨force_cat.mpr ⟨hr _,hc⟩, by rw [← List.append_assoc]; exact force_cat.mpr ⟨hp,hr _⟩⟩

def frontD := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem bd37 : baseD = frontD ++ [1,2,0,1,0,3] := by change baseD = frontD ++ c25;unfold baseD frontD;simp only [List.append_assoc]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem allRaised37 (n : ℕ) : NoSq (center ++ liftLast (big baseD n)) := by
  induction n with
  | zero => exact actualBase37
  | succ n ih =>
    rw [bd37] at ih ⊢;apply induction37 _ _ _ ih; intro x hx;have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h x hx)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem everyLeft (n : ℕ) : NoSq (Z ++ big B (2+n)) := by
 apply concreteLeft39 _ n
 have e : B = baseD := by rfl
 rw [e];exact allRaised37
end UnitedLeft

namespace TagPositions
open UnitedLeft (Z)
def tag : List ℕ := [0,1,0,2,0,3,0,1,2]
def checkTag (j : ℕ) : List ℕ → Bool
 | [] => true
 | a::l => (!tag.isPrefixOf (a::l) || (j == 0 || j == 1634)) && checkTag (j+1) l
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem checkTag_sound (j i : ℕ) (l : List ℕ) (h : checkTag j l)
 (e : tag.isPrefixOf (l.drop i)) : j+i=0 ∨ j+i=1634 := by
 induction l generalizing j i with
 | nil => simp [tag] at e
 | cons a l ih =>
   simp only [checkTag,Bool.and_eq_true] at h
   cases i with
   | zero => simp only [List.drop_zero] at e;simpa [e] using h.1
   | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) i h.2 (by simpa using e)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem tagPositions (i : ℕ) (e : tag.isPrefixOf (Z.drop i)) : i=0 ∨ i=1634 := by
 simpa using checkTag_sound 0 i Z (by decide) e
end TagPositions

namespace SeamTag
open TagPositions (tag)
open UnitedLeft (Z)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem seamTagTable : ∀ i : Fin 8,
    Z.drop (3226-(i.val+1)) ≠ tag.take (i.val+1) ∧
    Z.take (9-(i.val+1)) ≠ tag.drop (i.val+1) := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noStraddlingTag (k : ℕ) (hk : 0<k) (hk' : k<9) :
    Z.drop (Z.length-k) ≠ tag.take k ∧ Z.take (9-k) ≠ tag.drop k := by
 have len : Z.length=3226 := by decide
 have h := seamTagTable ⟨k-1,by omega⟩
 simpa only [len,show k-1+1=k by omega] using h
end SeamTag

namespace TagLocal
open TagPositions (tag tagPositions)
open UnitedLeft (Z B big positiveCode grounded39)
open SeamTag (noStraddlingTag)

def AtTag (w : List ℕ) (i : ℕ) := ∀ j<9, w[i+j]?=tag[j]?
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem tagZloc (i : ℕ) (h : AtTag Z i) : i=0 ∨ i=1634 := by
 apply tagPositions i
 apply List.isPrefixOf_iff_prefix.mpr
 apply List.prefix_iff_eq_take.mpr
 apply List.ext_getElem?;intro j
 change tag[j]?=((Z.drop i).take 9)[j]?
 rw [List.getElem?_take,List.getElem?_drop]
 split
 next hj => exact (h _ hj).symm
 next hj => apply List.getElem?_eq_none;change 9 ≤ j;omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem notPositive (n i : ℕ) (h : AtTag (big B n) i) : False := by
 have e := h 7 (by decide);have f:=h 8 (by decide)
 exact grounded39 (positiveCode B n) (i+7) e f
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem rightStraddle (w : List ℕ) (i : ℕ) (hi : i<Z.length) (endp : Z.length < i+9) (h : AtTag (Z++w) i) : False := by
 let k:=Z.length-i
 apply (noStraddlingTag k (by dsimp [k];omega) (by dsimp [k];omega)).1
 rw [show Z.length-k=i by dsimp [k];omega];apply List.ext_getElem?;intro j
 rw [List.getElem?_take,List.getElem?_drop];split
 next hj => have e:=h j (by dsimp [k] at hj;omega);rwa [List.getElem?_append_left (by dsimp [k] at hj;omega)] at e
 next hj => apply List.getElem?_eq_none;dsimp [k] at hj;omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem leftStraddle (v w : List ℕ) (i : ℕ) (hi : i<v.length) (endp : v.length < i+9) (h : AtTag (v++(Z++w)) i) : False := by
 let k:=v.length-i
 have hk : k<9 := by dsimp [k];omega
 have zl : 9 ≤ Z.length := by decide
 apply (noStraddlingTag k (by dsimp [k];omega) hk).2
 apply List.ext_getElem?;intro j;rw [List.getElem?_take,List.getElem?_drop];split
 next hj =>
   have e:=h (k+j) (by omega)
   rw [show i+(k+j)=v.length+j by dsimp [k];omega,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)] at e
   exact e
 next hj => symm;apply List.getElem?_eq_none;change 9 ≤ k+j;omega
end TagLocal

namespace PeriodAlias
open UnitedLeft (Z B big)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem periodAlias (w : List ℕ) (a u : ℕ) (ha : a ≤ u) (he : u+3226 ≤ a+3268)
 (left : a < u → w[u-1]? ≠ w[u+1633]?) (right : w[u+1633]? ≠ w[u+3267]?) :
 ¬ (∀ i, a ≤ i → i < a+1634 → w[i]? = w[i+1634]?) := by
 intro h
 by_cases e : a=u
 · subst a; apply right; simpa only [show u+1633+1634=u+3267 by omega] using h (u+1633) (by omega) (by omega)
 · apply left (by omega); simpa only [show u-1+1634=u+1633 by omega] using h (u-1) (by omega) (by omega)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem actualAlias (l r : List ℕ) (a : ℕ) (ha : a ≤ l.length) (he : l.length+3226 ≤ a+3268)
 (left : a < l.length → l[l.length-1]? ≠ some 2) (right : r[41]? ≠ some 2) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (l++(Z++r))[i]? = (l++(Z++r))[i+1634]?) := by
 have len : Z.length=3226 := by decide
 have atZ : (l++(Z++r))[l.length+1633]?=some 2 := by
   rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)];decide
 apply periodAlias _ a l.length ha he
 · intro h; rw [atZ,List.getElem?_append_left (by omega)];exact left h
 · rw [atZ,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),len];exact Ne.symm right
end PeriodAlias

namespace PositiveAlias
open UnitedLeft (Z B big big_step stable39 ruler top_ruler last_cat_at)
open PeriodAlias (actualAlias)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem after41 (n : ℕ) : (big B n)[41]? = some 4 := by
 have h:= (stable39 (b:=B) (by
   intro x hx
   have hb : B.all (· ≤ 3) := by decide
   exact of_decide_eq_true (List.all_eq_true.mp hb x hx)) (k:=42) (i:=0) (by decide) n).1
 simp only [Nat.zero_add] at h
 have e := congrArg (fun t : List ℕ => t[41]?) h
 simp only [List.getElem?_take_of_lt (by decide : 41<42)] at e
 exact e.trans (by decide)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem beforeLast (n : ℕ) : (big B n)[(big B n).length-1]? = some (n+4) := by
 cases n with
 | zero => decide
 | succ n =>
   rw [big_step,← List.append_assoc];exact last_cat_at (top_ruler (n+5))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem positiveAlias (m n a : ℕ) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+3268) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (big B m++(Z++big B n))[i]? = (big B m++(Z++big B n))[i+1634]?) := by
 apply actualAlias _ _ _ ha he
 · intro _;rw [beforeLast];simp
 · rw [after41];decide
end PositiveAlias

namespace TwinWindow
def sameAt (w : List ℕ) (x y k : ℕ) := ∀ j < k, w[x+j]?  = w[y+j]? 

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem twinWindow (w : List ℕ) (a p x y k : ℕ) (hp : 0<p) (ax : a ≤ x)
 (xy : x+k ≤ y) (ye : y+k ≤ a+2*p)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? =w[i+p]? ) :
 ∃ z t, (z=x ∨ z=y) ∧ a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
 have copy (z) (az : a ≤ z) (ze : z+k ≤ a+2*p) (side : z+k ≤ a+p ∨ a+p ≤ z) :
     ∃ t, a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
   rcases side with l|r
   · refine ⟨z+p,by omega,by omega,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,by omega,by omega,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+k ≤ a+p ∨ a+p ≤ x
 · obtain ⟨t,ht⟩:=copy x ax (by omega) h; exact ⟨x,t,Or.inl rfl,ht⟩
 · obtain ⟨t,ht⟩:=copy y (by omega) ye (Or.inr (by omega)); exact ⟨y,t,Or.inr rfl,ht⟩
end TwinWindow

namespace MiddlePZP
open TagLocal (AtTag tagZloc notPositive rightStraddle leftStraddle)
open UnitedLeft (Z B big)
open TagPositions (tag)
open TwinWindow (twinWindow sameAt)
open PositiveAlias (positiveAlias)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem locPZP (m n i : ℕ) (h : AtTag (big B m ++ (Z ++ big B n)) i) :
 i=(big B m).length ∨ i=(big B m).length+1634 := by
 let l:=big B m;let r:=big B n
 change AtTag (l++(Z++r)) i at h
 by_cases hl : i<l.length
 · by_cases e : i+9 ≤ l.length
   · exfalso;apply notPositive m i; intro j hj; have v:=h j hj; rwa [List.getElem?_append_left (by omega)] at v
   · exact (leftStraddle l r i hl (by omega) h).elim
 · let d:=i-l.length
   have ih : AtTag (Z++r) d := by
     intro j hj;have v:=h j hj; rw [List.getElem?_append_right (by omega),show i+j-l.length=d+j by dsimp [d];omega] at v;exact v
   by_cases hz : d < Z.length
   · by_cases e : d+9 ≤ Z.length
     · have zz:= tagZloc d (by intro j hj;have v:=ih j hj;rwa [List.getElem?_append_left (by omega)] at v)
       change i=l.length ∨ i=l.length+1634;dsimp [d] at zz;omega
     · exact (rightStraddle r d hz (by omega) ih).elim
   · exfalso;apply notPositive n (d-Z.length);intro j hj; have v:=ih j hj
     rwa [List.getElem?_append_right (by omega),show d+j-Z.length=d-Z.length+j by omega] at v
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem tagAtBoth (i : ℕ) (hi : i=0 ∨ i=1634) : AtTag Z i := by
 rcases hi with rfl|rfl <;> intro j hj <;> interval_cases j <;> decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem middlePZP (m n a p : ℕ) (hp : 0<p) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+2*p) :
 ¬ (∀ i, a ≤ i → i<a+p → (big B m++(Z++big B n))[i]?=(big B m++(Z++big B n))[i+p]?) := by
 let l:=big B m;let r:=big B n;let w:=l++(Z++r)
 change a ≤ l.length at ha;change l.length+3226 ≤ a+2*p at he
 intro sq
 obtain ⟨z,t,which,_,_,dist,eq⟩:=twinWindow w a p l.length (l.length+1634) 9 hp ha (by omega) (by omega) sq
 have marker (d) (hd : d=0 ∨ d=1634) : AtTag w (l.length+d) := by
   have zl : Z.length=3226 := by decide
   intro j hj;change (l++(Z++r))[l.length+d+j]?=tag[j]?
   rw [List.getElem?_append_right (by omega),show l.length+d+j-l.length=d+j by omega,List.getElem?_append_left (by omega)];exact tagAtBoth d hd j hj
 have hz : AtTag w z := by
   rcases which with h|h
   · simpa [h] using marker 0 (Or.inl rfl)
   · simpa [h] using marker 1634 (Or.inr rfl)
 have ht := locPZP m n t (by intro j hj;exact (eq j hj).symm.trans (hz j hj))
 change t=l.length ∨ t=l.length+1634 at ht
 have per : p=1634 := by omega
 subst p;exact positiveAlias m n a ha he sq
end MiddlePZP

namespace AlignChunk
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem alignChunk (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 have copy (z k : ℕ) (az : a≤z) (ze : z+k≤a+2*p) (side : z+k≤a+p ∨ a+p≤z) :
     ∃ t, (t+p=z ∨ z+p=t) ∧ ∀ j<k, w[z+j]?=w[t+j]? := by
   rcases side with l|r
   · refine ⟨z+p,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+1634≤a+p ∨ a+p≤x
 · obtain ⟨t,ht,he⟩:=copy x 1634 ax (by omega) h
   exact ⟨t,first t he,ht⟩
 · obtain ⟨t,ht,he⟩:=copy (x+1633) 10 (by omega) (by omega) (Or.inr (by omega))
   obtain ⟨y,hy,ety⟩:=second t he
   exact ⟨y,hy,by omega⟩
end AlignChunk

namespace AlignMarked
open AlignChunk (alignChunk)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem alignMarked (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 apply alignChunk w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
end AlignMarked

namespace ChainLoc
open TagLocal (AtTag tagZloc notPositive rightStraddle leftStraddle)
open UnitedLeft (Z B big)
def chain : List ℕ → List ℕ
 | [] => Z
 | n::ns => Z ++ (big B n ++ chain ns)
def starts : List ℕ → ℕ → Prop
 | [],y => y=0
 | n::ns,y => y=0 ∨ ∃ t, starts ns t ∧ y=Z.length+(big B n).length+t
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem tailFrom (ns) : ∃ v, chain ns=Z++v := by cases ns <;> simp [chain]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem locChain (ns : List ℕ) (i) (h : AtTag (chain ns) i) :
 ∃ y, starts ns y ∧ (i=y ∨ i=y+1634) := by
 induction ns generalizing i with
 | nil => exact ⟨0,rfl,tagZloc i h⟩
 | cons n ns ih =>
   let p:=big B n
   change AtTag (Z++(p++chain ns)) i at h
   by_cases hz : i < Z.length
   · by_cases he : i+9 ≤ Z.length
     · refine ⟨0,Or.inl rfl,tagZloc i ?_⟩; intro j hj;have e:=h j hj;rwa [List.getElem?_append_left (by omega)] at e
     · exact (rightStraddle _ i hz (by omega) h).elim
   · let d:=i-Z.length
     have h' : AtTag (p++chain ns) d := by
       intro j hj;have e:=h j hj;rwa [List.getElem?_append_right (by omega),show i+j-Z.length=d+j by dsimp [d];omega] at e
     by_cases hd : d<p.length
     · by_cases he : d+9 ≤ p.length
       · exfalso;apply notPositive n d;intro j hj;have e:=h' j hj;rwa [List.getElem?_append_left (by omega)] at e
       · obtain ⟨v,hv⟩:=tailFrom ns;rw [hv] at h';exact (leftStraddle p v d hd (by omega) h').elim
     · have tail : AtTag (chain ns) (d-p.length) := by
         intro j hj;have e:=h' j hj;rwa [List.getElem?_append_right (by omega),show d+j-p.length=d-p.length+j by omega] at e
       obtain ⟨t,ht,hor⟩:=ih _ tail
       refine ⟨Z.length+p.length+t,Or.inr ⟨t,ht,rfl⟩,?_⟩;dsimp [d] at *;omega
end ChainLoc

namespace ChainAlignment
open ChainLoc (chain starts locChain)
open TagLocal (AtTag)
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast after41)
open MiddlePZP (tagAtBoth)
open AlignMarked (alignMarked)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem marksChain (ns : List ℕ) (y : ℕ) (hy : starts ns y) :
 (∀ j < 3226, (chain ns)[y+j]?=Z[j]?) ∧ (chain ns)[y+3267]? ≠ some 2 ∧ (∀ u, y=u+1 → (chain ns)[u]? ≠ some 2) := by
 have zl : Z.length=3226 := by decide
 induction ns generalizing y with
 | nil =>
   change y=0 at hy;subst y
   refine ⟨by simp [chain],?_,by omega⟩
   change Z[3267]? ≠ some 2;rw [List.getElem?_eq_none (by omega)];decide
 | cons n ns ih =>
   let p:=big B n
   change _ ∧ (Z++(p++chain ns))[y+3267]? ≠ some 2 ∧ _
   rcases hy with h|⟨t,ht,h⟩
   · subst y; refine ⟨?_,?_,by omega⟩
     · intro j hj;change (Z++(p++chain ns))[0+j]?=Z[j]?;rw [Nat.zero_add,List.getElem?_append_left (by omega)]
     · rw [List.getElem?_append_right (by omega),zl];change (p++chain ns)[41]? ≠ some 2
       have e:=after41 n;change p[41]?=some 4 at e
       have bound : 41<p.length := by by_contra! bad;rw [List.getElem?_eq_none bad] at e;contradiction
       rw [List.getElem?_append_left bound,e];decide
   · change y=Z.length+p.length+t at h
     obtain ⟨hz,hr,hl⟩:=ih _ ht
     have shift (j) : (chain (n::ns))[y+j]? = (chain ns)[t+j]? := by
       change (Z++(p++chain ns))[y+j]?=_
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y+j-Z.length-p.length=t+j by omega]
     refine ⟨fun j hj => (shift j).trans (hz j hj),?_,?_⟩
     · change (chain (n::ns))[y+3267]? ≠ some 2;rw [shift];exact hr
     · intro u hu;cases t with
       | zero =>
         have e:=beforeLast n;change p[p.length-1]?=some (n+4) at e
         have pos : 0<p.length := by by_contra! bad;rw [List.getElem?_eq_none (by omega)] at e;contradiction
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show u-Z.length=p.length-1 by omega,e];simp
       | succ v =>
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u-Z.length-p.length=v by omega];exact hl v rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainAlignment (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ y, starts ns y ∧ (y+p=x ∨ x+p=y) := by
 apply alignMarked (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
end ChainAlignment

namespace NoThreeTag
open ChainLoc (starts chain locChain)
open UnitedLeft (Z B big)
open ChainAlignment (marksChain)
open TagLocal (AtTag)
open PositiveAlias (beforeLast)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem beforeThree (ns : List ℕ) (x) (hx : starts ns (x+1)) : (chain ns)[x]? ≠ some 3 := by
 induction ns generalizing x with
 | nil => change x+1=0 at hx;omega
 | cons n ns ih =>
   let u := big B n
   rcases hx with h|⟨t,ht,he⟩
   · omega
   · change x+1=Z.length+u.length+t at he
     change (Z++(u++chain ns))[x]? ≠ some 3
     cases t with
     | zero =>
       have h:=beforeLast n;change u[u.length-1]?=some (n+4) at h
       have pos : 0<u.length := by by_contra! h';rw [List.getElem?_eq_none (by omega)] at h;contradiction
       rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show x-Z.length=u.length-1 by omega,h];simp
     | succ t =>
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show x-Z.length-u.length=t by omega];exact ih t ht
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noThreeTag (ns : List ℕ) (i) (ht : AtTag (chain ns) (i+1)) : (chain ns)[i]? ≠ some 3 := by
 obtain ⟨y,hy,h|h⟩:=locChain ns (i+1) ht
 · exact beforeThree _ _ (h.symm ▸ hy)
 · have e:=(marksChain ns y hy).1 1633 (by decide)
   rw [show i=y+1633 by omega,e];decide
end NoThreeTag

namespace SeedBound
open UnitedLeft (Z B big NoSq)
open ChainLoc (chain)
open TagLocal (AtTag)
open TagPositions (tag)
open NoThreeTag (noThreeTag)
open ChainAlignment (marksChain)
open MiddlePZP (tagAtBoth)
open ChainLoc (starts)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem seedBound (y : List ℕ) (last : y[y.length-1]?=some 3) (ns : List ℕ)
 (a p : ℕ) (cross : a<y.length) (sq : ∀ i, a ≤ i → i < a+p → (y++chain ns)[i]?=(y++chain ns)[i+p]?) : a+2*p ≤ 2*y.length+16 := by
 by_contra! bad
 have mid : y.length+9 ≤ a+p := by omega
 have starts0 : starts ns 0 := by cases ns <;> simp [starts]
 have tags (j) (hj:j<9) : (chain ns)[j]?=tag[j]? := ((by simpa using (marksChain ns 0 starts0).1 j (by omega)) : (chain ns)[j]?=Z[j]?).trans (by simpa using tagAtBoth 0 (Or.inl rfl) j hj)
 have ht : AtTag (chain ns) ((p-1)+1) := by
   intro j hj
   have e:=sq (y.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y.length+j-y.length=j by omega,show y.length+j+p-y.length=p-1+1+j by omega] at e
   exact e.symm.trans (tags j hj)
 apply noThreeTag ns (p-1) ht
 have e:=sq (y.length-1) (by omega) (by omega)
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show y.length-1+p-y.length=p-1 by omega,last] at e;exact e.symm
end SeedBound

namespace SeedShortCore
open UnitedLeft
def t226x := W1140.word
def t460x := W535.word
def t571x := W1251.word
def target := t226x ++ t460x ++ t571x
def rep := W1253
def M0 := 0x111515144545444544115151445454445441514454545114545454511515111510454545115151115115151445454511151114454544454445445454445444544515144545444544545451151511151045454511515111510545115151445151515144545444544115151445454445445454511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151151514454544454445445454445444544515144545444544545451151511151045454511515111510545115151445151515144545444544115151445454445445454511515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a225112a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225115151445454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451128894545115151446a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a2222a222d11288a8b444a2222a2228a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d1128888a888b444a22a2d1128888a888a225112a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a2222a222d11288a8b444a2222a2228a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d1128888a888b444a22a2d1128888a888a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a225
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b0 : rep.bits 0=M0 := by decide
def M1 := 0x411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145111404440451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451440404404440444040440444051114514440444114445145110111045144451451101110444514511145111451114514440444114511145144404441145144451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a448888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148945144451451114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d222912222294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a4452251114514445148888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a44522222911480888088a4452222291148088808d1488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a44520222022291148888a44520222023488a448888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a44522222911480888088a4452222291148088808d1488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a44520222022291148888a44520222023488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a222911488
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b1 : rep.bits 1=M1 := by decide
def M2 := 0x40000000000100010000000000001000100000000000000000000000000400040000000000004000400000000000040004000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000004040040004000404004000400000000004000400000000001000100000000000010001000000000000000000000000004000400000000000040004000000000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000800000000000000008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020002000000000000000020002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000000000800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b2 : rep.bits 2=M2 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sizeEq : rep.size = 10370 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def tst := period M0 M1 M2 10370
theorem p0 : ∀ j, 0≤j → j<96 → tst j := chunkPass tst 0 96 (by decide)
theorem p96 : ∀ j, 96≤j → j<192 → tst j := chunkPass tst 96 96 (by decide)
theorem p192 : ∀ j, 192≤j → j<288 → tst j := chunkPass tst 192 96 (by decide)
theorem p288 : ∀ j, 288≤j → j<384 → tst j := chunkPass tst 288 96 (by decide)
theorem p384 : ∀ j, 384≤j → j<480 → tst j := chunkPass tst 384 96 (by decide)
theorem p480 : ∀ j, 480≤j → j<576 → tst j := chunkPass tst 480 96 (by decide)
theorem p576 : ∀ j, 576≤j → j<672 → tst j := chunkPass tst 576 96 (by decide)
theorem p672 : ∀ j, 672≤j → j<768 → tst j := chunkPass tst 672 96 (by decide)
theorem p768 : ∀ j, 768≤j → j<864 → tst j := chunkPass tst 768 96 (by decide)
theorem p864 : ∀ j, 864≤j → j<960 → tst j := chunkPass tst 864 96 (by decide)
theorem p960 : ∀ j, 960≤j → j<1056 → tst j := chunkPass tst 960 96 (by decide)
theorem p1056 : ∀ j, 1056≤j → j<1152 → tst j := chunkPass tst 1056 96 (by decide)
theorem p1152 : ∀ j, 1152≤j → j<1248 → tst j := chunkPass tst 1152 96 (by decide)
theorem p1248 : ∀ j, 1248≤j → j<1344 → tst j := chunkPass tst 1248 96 (by decide)
theorem p1344 : ∀ j, 1344≤j → j<1440 → tst j := chunkPass tst 1344 96 (by decide)
theorem p1440 : ∀ j, 1440≤j → j<1536 → tst j := chunkPass tst 1440 96 (by decide)
theorem p1536 : ∀ j, 1536≤j → j<1632 → tst j := chunkPass tst 1536 96 (by decide)
theorem p1632 : ∀ j, 1632≤j → j<1728 → tst j := chunkPass tst 1632 96 (by decide)
theorem p1728 : ∀ j, 1728≤j → j<1824 → tst j := chunkPass tst 1728 96 (by decide)
theorem p1824 : ∀ j, 1824≤j → j<1920 → tst j := chunkPass tst 1824 96 (by decide)
theorem p1920 : ∀ j, 1920≤j → j<2016 → tst j := chunkPass tst 1920 96 (by decide)
theorem p2016 : ∀ j, 2016≤j → j<2112 → tst j := chunkPass tst 2016 96 (by decide)
theorem p2112 : ∀ j, 2112≤j → j<2208 → tst j := chunkPass tst 2112 96 (by decide)
theorem p2208 : ∀ j, 2208≤j → j<2304 → tst j := chunkPass tst 2208 96 (by decide)
theorem p2304 : ∀ j, 2304≤j → j<2400 → tst j := chunkPass tst 2304 96 (by decide)
theorem p2400 : ∀ j, 2400≤j → j<2496 → tst j := chunkPass tst 2400 96 (by decide)
theorem p2496 : ∀ j, 2496≤j → j<2592 → tst j := chunkPass tst 2496 96 (by decide)
theorem p2592 : ∀ j, 2592≤j → j<2688 → tst j := chunkPass tst 2592 96 (by decide)
theorem p2688 : ∀ j, 2688≤j → j<2784 → tst j := chunkPass tst 2688 96 (by decide)
theorem p2784 : ∀ j, 2784≤j → j<2880 → tst j := chunkPass tst 2784 96 (by decide)
theorem p2880 : ∀ j, 2880≤j → j<2976 → tst j := chunkPass tst 2880 96 (by decide)
theorem p2976 : ∀ j, 2976≤j → j<3072 → tst j := chunkPass tst 2976 96 (by decide)
theorem p3072 : ∀ j, 3072≤j → j<3168 → tst j := chunkPass tst 3072 96 (by decide)
theorem p3168 : ∀ j, 3168≤j → j<3264 → tst j := chunkPass tst 3168 96 (by decide)
theorem p3264 : ∀ j, 3264≤j → j<3360 → tst j := chunkPass tst 3264 96 (by decide)
theorem p3360 : ∀ j, 3360≤j → j<3456 → tst j := chunkPass tst 3360 96 (by decide)
theorem p3456 : ∀ j, 3456≤j → j<3552 → tst j := chunkPass tst 3456 96 (by decide)
theorem p3552 : ∀ j, 3552≤j → j<3648 → tst j := chunkPass tst 3552 96 (by decide)
theorem p3648 : ∀ j, 3648≤j → j<3744 → tst j := chunkPass tst 3648 96 (by decide)
theorem p3744 : ∀ j, 3744≤j → j<3840 → tst j := chunkPass tst 3744 96 (by decide)
theorem p3840 : ∀ j, 3840≤j → j<3936 → tst j := chunkPass tst 3840 96 (by decide)
theorem p3936 : ∀ j, 3936≤j → j<4032 → tst j := chunkPass tst 3936 96 (by decide)
theorem p4032 : ∀ j, 4032≤j → j<4128 → tst j := chunkPass tst 4032 96 (by decide)
theorem p4128 : ∀ j, 4128≤j → j<4224 → tst j := chunkPass tst 4128 96 (by decide)
theorem p4224 : ∀ j, 4224≤j → j<4320 → tst j := chunkPass tst 4224 96 (by decide)
theorem p4320 : ∀ j, 4320≤j → j<4416 → tst j := chunkPass tst 4320 96 (by decide)
theorem p4416 : ∀ j, 4416≤j → j<4512 → tst j := chunkPass tst 4416 96 (by decide)
theorem p4512 : ∀ j, 4512≤j → j<4608 → tst j := chunkPass tst 4512 96 (by decide)
theorem p4608 : ∀ j, 4608≤j → j<4704 → tst j := chunkPass tst 4608 96 (by decide)
theorem p4704 : ∀ j, 4704≤j → j<4800 → tst j := chunkPass tst 4704 96 (by decide)
theorem p4800 : ∀ j, 4800≤j → j<4896 → tst j := chunkPass tst 4800 96 (by decide)
theorem p4896 : ∀ j, 4896≤j → j<4992 → tst j := chunkPass tst 4896 96 (by decide)
theorem p4992 : ∀ j, 4992≤j → j<5088 → tst j := chunkPass tst 4992 96 (by decide)
theorem p5088 : ∀ j, 5088≤j → j<5184 → tst j := chunkPass tst 5088 96 (by decide)
theorem p5184 : ∀ j, 5184≤j → j<5185 → tst j := chunkPass tst 5184 1 (by decide)
theorem allOK : ∀ j, 0≤j → j<5185 → tst j := (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p0 p96) (chunkJoin p192 p288)) (chunkJoin (chunkJoin p384 p480) (chunkJoin p576 p672))) (chunkJoin (chunkJoin (chunkJoin p768 p864) (chunkJoin p960 p1056)) (chunkJoin (chunkJoin p1152 p1248) (chunkJoin p1344 p1440)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin p1536 p1632) (chunkJoin p1728 p1824)) (chunkJoin (chunkJoin p1920 p2016) (chunkJoin p2112 p2208))) (chunkJoin (chunkJoin (chunkJoin p2304 p2400) (chunkJoin p2496 p2592)) (chunkJoin (chunkJoin p2688 p2784) (chunkJoin p2880 p2976))))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p3072 p3168) (chunkJoin p3264 p3360)) (chunkJoin (chunkJoin p3456 p3552) (chunkJoin p3648 p3744))) (chunkJoin (chunkJoin (chunkJoin p3840 p3936) (chunkJoin p4032 p4128)) (chunkJoin (chunkJoin p4224 p4320) (chunkJoin p4416 p4512)))) (chunkJoin (chunkJoin (chunkJoin p4608 p4704) (chunkJoin p4800 p4896)) (chunkJoin (chunkJoin p4992 p5088) p5184))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cert : NoSq target := by
 change NoSq rep.word
 apply finite_sound;intro p hp hb
 simp only [bitEq,sized,sizeEq,b0,b1,b2] at *
 exact periodRepair hp (allOK (p-1) (by omega) (by omega))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem t226xl : t226x.length = 5177 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem t460xl : t460x.length = 3226 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem t571xl : t571x.length = 1967 := by decide
end SeedShortCore

namespace SeamCore1
open UnitedLeft
def t122x := W157.word
def t233x := W535.word
def t287x := W588.word
def t312x := W612.word
def t324x := W623.word
def t330x := W629.word
def t333x := W632.word
def t334x := W633.word
def t335x := W634.word
def t336x := t334x ++ t335x
def t337x := t333x ++ t336x
def t338x := t330x ++ t337x
def t339x := t324x ++ t338x
def t340x := t312x ++ t339x
def t341x := t287x ++ t340x
def t370x := W666.word
def t391x := W686.word
def t417x := W711.word
def t425x := W719.word
def t430x := W723.word
def t431x := W724.word
def t432x := t370x ++ t431x
def t433x := W726.word
def t434x := W727.word
def t435x := t433x ++ t434x
def t436x := t432x ++ t435x
def t437x := t430x ++ t436x
def t438x := t425x ++ t437x
def t439x := t417x ++ t438x
def t440x := t391x ++ t439x
def t441x := t341x ++ t440x
def t442x := W735.word
def t443x := t122x ++ t442x
def t444x := W737.word
def t445x := t443x ++ t444x
def t451x := W741.word
def t452x := t445x ++ t451x
def t461x := W751.word
def t462x := t452x ++ t461x
def t488x := W777.word
def t489x := t462x ++ t488x
def t512x := W801.word
def t519x := W808.word
def t524x := W813.word
def t526x := W815.word
def t527x := W816.word
def t528x := W817.word
def t529x := t527x ++ t528x
def t530x := t526x ++ t529x
def t531x := t524x ++ t530x
def t532x := t519x ++ t531x
def t533x := t512x ++ t532x
def t534x := t489x ++ t533x
def t580x := W867.word
def t603x := W888.word
def t610x := W895.word
def t615x := W900.word
def t616x := W901.word
def t617x := W902.word
def t618x := W903.word
def t619x := t617x ++ t618x
def t620x := t616x ++ t619x
def t621x := t615x ++ t620x
def t622x := t610x ++ t621x
def t623x := t603x ++ t622x
def t624x := t580x ++ t623x
def t625x := t534x ++ t624x
def t626x := t441x ++ t625x
def target := t233x ++ t626x ++ t233x
def rep := W913
def M0 := 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b0 : rep.bits 0=M0 := by decide
def M1 := 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d222912808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a222808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b1 : rep.bits 1=M1 := by decide
def M2 := 0x800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b2 : rep.bits 2=M2 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sizeEq : rep.size = 12898 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def tst := period M0 M1 M2 12898
theorem p0 : ∀ j, 0≤j → j<96 → tst j := chunkPass tst 0 96 (by decide)
theorem p96 : ∀ j, 96≤j → j<192 → tst j := chunkPass tst 96 96 (by decide)
theorem p192 : ∀ j, 192≤j → j<288 → tst j := chunkPass tst 192 96 (by decide)
theorem p288 : ∀ j, 288≤j → j<384 → tst j := chunkPass tst 288 96 (by decide)
theorem p384 : ∀ j, 384≤j → j<480 → tst j := chunkPass tst 384 96 (by decide)
theorem p480 : ∀ j, 480≤j → j<576 → tst j := chunkPass tst 480 96 (by decide)
theorem p576 : ∀ j, 576≤j → j<672 → tst j := chunkPass tst 576 96 (by decide)
theorem p672 : ∀ j, 672≤j → j<768 → tst j := chunkPass tst 672 96 (by decide)
theorem p768 : ∀ j, 768≤j → j<864 → tst j := chunkPass tst 768 96 (by decide)
theorem p864 : ∀ j, 864≤j → j<960 → tst j := chunkPass tst 864 96 (by decide)
theorem p960 : ∀ j, 960≤j → j<1056 → tst j := chunkPass tst 960 96 (by decide)
theorem p1056 : ∀ j, 1056≤j → j<1152 → tst j := chunkPass tst 1056 96 (by decide)
theorem p1152 : ∀ j, 1152≤j → j<1248 → tst j := chunkPass tst 1152 96 (by decide)
theorem p1248 : ∀ j, 1248≤j → j<1344 → tst j := chunkPass tst 1248 96 (by decide)
theorem p1344 : ∀ j, 1344≤j → j<1440 → tst j := chunkPass tst 1344 96 (by decide)
theorem p1440 : ∀ j, 1440≤j → j<1536 → tst j := chunkPass tst 1440 96 (by decide)
theorem p1536 : ∀ j, 1536≤j → j<1632 → tst j := chunkPass tst 1536 96 (by decide)
theorem p1632 : ∀ j, 1632≤j → j<1728 → tst j := chunkPass tst 1632 96 (by decide)
theorem p1728 : ∀ j, 1728≤j → j<1824 → tst j := chunkPass tst 1728 96 (by decide)
theorem p1824 : ∀ j, 1824≤j → j<1920 → tst j := chunkPass tst 1824 96 (by decide)
theorem p1920 : ∀ j, 1920≤j → j<2016 → tst j := chunkPass tst 1920 96 (by decide)
theorem p2016 : ∀ j, 2016≤j → j<2112 → tst j := chunkPass tst 2016 96 (by decide)
theorem p2112 : ∀ j, 2112≤j → j<2208 → tst j := chunkPass tst 2112 96 (by decide)
theorem p2208 : ∀ j, 2208≤j → j<2304 → tst j := chunkPass tst 2208 96 (by decide)
theorem p2304 : ∀ j, 2304≤j → j<2400 → tst j := chunkPass tst 2304 96 (by decide)
theorem p2400 : ∀ j, 2400≤j → j<2496 → tst j := chunkPass tst 2400 96 (by decide)
theorem p2496 : ∀ j, 2496≤j → j<2592 → tst j := chunkPass tst 2496 96 (by decide)
theorem p2592 : ∀ j, 2592≤j → j<2688 → tst j := chunkPass tst 2592 96 (by decide)
theorem p2688 : ∀ j, 2688≤j → j<2784 → tst j := chunkPass tst 2688 96 (by decide)
theorem p2784 : ∀ j, 2784≤j → j<2880 → tst j := chunkPass tst 2784 96 (by decide)
theorem p2880 : ∀ j, 2880≤j → j<2976 → tst j := chunkPass tst 2880 96 (by decide)
theorem p2976 : ∀ j, 2976≤j → j<3072 → tst j := chunkPass tst 2976 96 (by decide)
theorem p3072 : ∀ j, 3072≤j → j<3168 → tst j := chunkPass tst 3072 96 (by decide)
theorem p3168 : ∀ j, 3168≤j → j<3264 → tst j := chunkPass tst 3168 96 (by decide)
theorem p3264 : ∀ j, 3264≤j → j<3360 → tst j := chunkPass tst 3264 96 (by decide)
theorem p3360 : ∀ j, 3360≤j → j<3456 → tst j := chunkPass tst 3360 96 (by decide)
theorem p3456 : ∀ j, 3456≤j → j<3552 → tst j := chunkPass tst 3456 96 (by decide)
theorem p3552 : ∀ j, 3552≤j → j<3648 → tst j := chunkPass tst 3552 96 (by decide)
theorem p3648 : ∀ j, 3648≤j → j<3744 → tst j := chunkPass tst 3648 96 (by decide)
theorem p3744 : ∀ j, 3744≤j → j<3840 → tst j := chunkPass tst 3744 96 (by decide)
theorem p3840 : ∀ j, 3840≤j → j<3936 → tst j := chunkPass tst 3840 96 (by decide)
theorem p3936 : ∀ j, 3936≤j → j<4032 → tst j := chunkPass tst 3936 96 (by decide)
theorem p4032 : ∀ j, 4032≤j → j<4128 → tst j := chunkPass tst 4032 96 (by decide)
theorem p4128 : ∀ j, 4128≤j → j<4224 → tst j := chunkPass tst 4128 96 (by decide)
theorem p4224 : ∀ j, 4224≤j → j<4320 → tst j := chunkPass tst 4224 96 (by decide)
theorem p4320 : ∀ j, 4320≤j → j<4416 → tst j := chunkPass tst 4320 96 (by decide)
theorem p4416 : ∀ j, 4416≤j → j<4512 → tst j := chunkPass tst 4416 96 (by decide)
theorem p4512 : ∀ j, 4512≤j → j<4608 → tst j := chunkPass tst 4512 96 (by decide)
theorem p4608 : ∀ j, 4608≤j → j<4704 → tst j := chunkPass tst 4608 96 (by decide)
theorem p4704 : ∀ j, 4704≤j → j<4800 → tst j := chunkPass tst 4704 96 (by decide)
theorem p4800 : ∀ j, 4800≤j → j<4896 → tst j := chunkPass tst 4800 96 (by decide)
theorem p4896 : ∀ j, 4896≤j → j<4992 → tst j := chunkPass tst 4896 96 (by decide)
theorem p4992 : ∀ j, 4992≤j → j<5088 → tst j := chunkPass tst 4992 96 (by decide)
theorem p5088 : ∀ j, 5088≤j → j<5184 → tst j := chunkPass tst 5088 96 (by decide)
theorem p5184 : ∀ j, 5184≤j → j<5280 → tst j := chunkPass tst 5184 96 (by decide)
theorem p5280 : ∀ j, 5280≤j → j<5376 → tst j := chunkPass tst 5280 96 (by decide)
theorem p5376 : ∀ j, 5376≤j → j<5472 → tst j := chunkPass tst 5376 96 (by decide)
theorem p5472 : ∀ j, 5472≤j → j<5568 → tst j := chunkPass tst 5472 96 (by decide)
theorem p5568 : ∀ j, 5568≤j → j<5664 → tst j := chunkPass tst 5568 96 (by decide)
theorem p5664 : ∀ j, 5664≤j → j<5760 → tst j := chunkPass tst 5664 96 (by decide)
theorem p5760 : ∀ j, 5760≤j → j<5856 → tst j := chunkPass tst 5760 96 (by decide)
theorem p5856 : ∀ j, 5856≤j → j<5952 → tst j := chunkPass tst 5856 96 (by decide)
theorem p5952 : ∀ j, 5952≤j → j<6048 → tst j := chunkPass tst 5952 96 (by decide)
theorem p6048 : ∀ j, 6048≤j → j<6144 → tst j := chunkPass tst 6048 96 (by decide)
theorem p6144 : ∀ j, 6144≤j → j<6240 → tst j := chunkPass tst 6144 96 (by decide)
theorem p6240 : ∀ j, 6240≤j → j<6336 → tst j := chunkPass tst 6240 96 (by decide)
theorem p6336 : ∀ j, 6336≤j → j<6432 → tst j := chunkPass tst 6336 96 (by decide)
theorem p6432 : ∀ j, 6432≤j → j<6449 → tst j := chunkPass tst 6432 17 (by decide)
theorem allOK : ∀ j, 0≤j → j<6449 → tst j := (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p0 p96) (chunkJoin p192 p288)) (chunkJoin (chunkJoin p384 p480) (chunkJoin p576 p672))) (chunkJoin (chunkJoin (chunkJoin p768 p864) (chunkJoin p960 p1056)) (chunkJoin (chunkJoin p1152 p1248) (chunkJoin p1344 p1440)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin p1536 p1632) (chunkJoin p1728 p1824)) (chunkJoin (chunkJoin p1920 p2016) (chunkJoin p2112 p2208))) (chunkJoin (chunkJoin (chunkJoin p2304 p2400) (chunkJoin p2496 p2592)) (chunkJoin (chunkJoin p2688 p2784) (chunkJoin p2880 p2976))))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p3072 p3168) (chunkJoin p3264 p3360)) (chunkJoin (chunkJoin p3456 p3552) (chunkJoin p3648 p3744))) (chunkJoin (chunkJoin (chunkJoin p3840 p3936) (chunkJoin p4032 p4128)) (chunkJoin (chunkJoin p4224 p4320) (chunkJoin p4416 p4512)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin p4608 p4704) (chunkJoin p4800 p4896)) (chunkJoin (chunkJoin p4992 p5088) (chunkJoin p5184 p5280))) (chunkJoin (chunkJoin (chunkJoin p5376 p5472) (chunkJoin p5568 p5664)) (chunkJoin (chunkJoin p5760 p5856) (chunkJoin p5952 p6048)))))) (chunkJoin (chunkJoin p6144 p6240) (chunkJoin p6336 p6432)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cert : NoSq target := by
 change NoSq rep.word
 apply finite_sound;intro p hp hb
 simp only [bitEq,sized,sizeEq,b0,b1,b2] at *
 exact periodRepair hp (allOK (p-1) (by omega) (by omega))
end SeamCore1

namespace PieceOne
open SeamCore1 (cert target t233x t122x t287x t312x t324x t330x t333x t334x t335x t336x t337x t338x t339x t340x t341x t370x t391x t417x t425x t430x t431x t432x t433x t434x t435x t436x t437x t438x t439x t440x t441x t442x t443x t444x t445x t451x t452x t461x t462x t488x t489x t512x t519x t524x t526x t527x t528x t529x t530x t531x t532x t533x t534x t580x t603x t610x t615x t616x t617x t618x t619x t620x t621x t622x t623x t624x t625x t626x)

open UnitedLeft (Z B big pairs ruler center liftLast NoSq big_step lift_zero39)

def slice1562 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
def slice1572 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split1562 : t334x = slice1562 ++ slice1572 := rfl
def slice1587 : List ℕ := [4]
def slice1588 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
def slice1598 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split1587 : t335x = slice1587 ++ slice1588 ++ slice1598 := rfl
def slice3148 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
def slice3170 : List ℕ := [0, 1, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split3148 : t431x = slice3148 ++ slice3170 := rfl
def slice3173 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
def slice3186 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split3173 : t433x = slice3173 ++ slice3186 := rfl
def slice3198 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
def slice3218 : List ℕ := [0, 1, 0, 2, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split3198 : t434x = slice3198 ++ slice3218 := rfl
def slice3223 : List ℕ := [3, 0, 1, 0, 2]
def slice3228 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split3223 : t122x = slice3223 ++ slice3228 := rfl
def slice4785 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
def slice4800 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split4785 : t527x = slice4785 ++ slice4800 := rfl
def slice4810 : List ℕ := [0, 2, 0, 1, 0, 4]
def slice4816 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
def slice4826 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split4810 : t528x = slice4810 ++ slice4816 ++ slice4826 := rfl
def slice6396 : List ℕ := [0, 4]
def slice6398 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
def slice6414 : List ℕ := [0, 1, 0, 2, 0, 1, 0]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem split6396 : t617x = slice6396 ++ slice6398 ++ slice6414 := rfl
def range0 := t287x ++ t312x ++ t324x ++ t330x ++ t333x ++ slice1562
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning0 : pairs B = range0 := rfl
def range1 := slice1572 ++ slice1587
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning1 : ruler 4 = range1 := rfl
def range2 := slice1588
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning2 : center = range2 := rfl
def range3 := slice1598 ++ t391x ++ t417x ++ t425x ++ t430x ++ t370x ++ slice3148
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning3 : pairs B = range3 := rfl
def range4 := slice3170 ++ slice3173
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning4 : liftLast (ruler 4) = range4 := rfl
def range5 := slice3186 ++ slice3198
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning5 : ruler 5 = range5 := rfl
def range6 := slice3218 ++ slice3223
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning6 : center = range6 := rfl
def range7 := slice3228 ++ t442x ++ t444x ++ t451x ++ t461x ++ t488x ++ t512x ++ t519x ++ t524x ++ t526x ++ slice4785
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning7 : pairs B = range7 := rfl
def range8 := slice4800 ++ slice4810
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning8 : ruler 4 = range8 := rfl
def range9 := slice4816
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning9 : center = range9 := rfl
def range10 := slice4826 ++ t580x ++ t603x ++ t610x ++ t615x ++ t616x ++ slice6396
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning10 : pairs B = range10 := rfl
def range11 := slice6398
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning11 : liftLast (ruler 4) = range11 := rfl
def range12 := slice6414 ++ t618x
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem meaning12 : ruler 5 = range12 := rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem zword : Z = t233x := rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem assembled : t626x = range0 ++ range1 ++ range2 ++ range3 ++ range4 ++ range5 ++ range6 ++ range7 ++ range8 ++ range9 ++ range10 ++ range11 ++ range12 := by simp only [t626x, t441x, t341x, t340x, t339x, t338x, t337x, t336x, split1562, split1587, t440x, t439x, t438x, t437x, t436x, t432x, split3148, t435x, split3173, split3198, t625x, t534x, t489x, t462x, t452x, t445x, t443x, split3223, t533x, t532x, t531x, t530x, t529x, split4785, split4810, t624x, t623x, t622x, t621x, t620x, t619x, split6396, range0, range1, range2, range3, range4, range5, range6, range7, range8, range9, range10, range11, range12, List.append_assoc]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem smallLocal1 : NoSq ((Z++big B 1)++Z) := by
  have e : ((Z++big B 1)++Z) = target := by
    rw [big_step,lift_zero39]
    simp only [target,assembled,zword,←meaning0,←meaning1,←meaning2,←meaning3,←meaning4,←meaning5,←meaning6,←meaning7,←meaning8,←meaning9,←meaning10,←meaning11,←meaning12,List.append_assoc]
  rw [e];exact cert
end PieceOne

namespace SmallLocal0
open UnitedLeft
def t233x := W535.word
def t445x := W1414.word
def target := t233x ++ t445x ++ t233x
def rep := W1416
def M0 := 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b0 : rep.bits 0=M0 := by decide
def M1 := 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b1 : rep.bits 1=M1 := by decide
def M2 := 0x8000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem b2 : rep.bits 2=M2 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sizeEq : rep.size = 9638 := by decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def tst := period M0 M1 M2 9638
theorem p0 : ∀ j, 0≤j → j<96 → tst j := chunkPass tst 0 96 (by decide)
theorem p96 : ∀ j, 96≤j → j<192 → tst j := chunkPass tst 96 96 (by decide)
theorem p192 : ∀ j, 192≤j → j<288 → tst j := chunkPass tst 192 96 (by decide)
theorem p288 : ∀ j, 288≤j → j<384 → tst j := chunkPass tst 288 96 (by decide)
theorem p384 : ∀ j, 384≤j → j<480 → tst j := chunkPass tst 384 96 (by decide)
theorem p480 : ∀ j, 480≤j → j<576 → tst j := chunkPass tst 480 96 (by decide)
theorem p576 : ∀ j, 576≤j → j<672 → tst j := chunkPass tst 576 96 (by decide)
theorem p672 : ∀ j, 672≤j → j<768 → tst j := chunkPass tst 672 96 (by decide)
theorem p768 : ∀ j, 768≤j → j<864 → tst j := chunkPass tst 768 96 (by decide)
theorem p864 : ∀ j, 864≤j → j<960 → tst j := chunkPass tst 864 96 (by decide)
theorem p960 : ∀ j, 960≤j → j<1056 → tst j := chunkPass tst 960 96 (by decide)
theorem p1056 : ∀ j, 1056≤j → j<1152 → tst j := chunkPass tst 1056 96 (by decide)
theorem p1152 : ∀ j, 1152≤j → j<1248 → tst j := chunkPass tst 1152 96 (by decide)
theorem p1248 : ∀ j, 1248≤j → j<1344 → tst j := chunkPass tst 1248 96 (by decide)
theorem p1344 : ∀ j, 1344≤j → j<1440 → tst j := chunkPass tst 1344 96 (by decide)
theorem p1440 : ∀ j, 1440≤j → j<1536 → tst j := chunkPass tst 1440 96 (by decide)
theorem p1536 : ∀ j, 1536≤j → j<1632 → tst j := chunkPass tst 1536 96 (by decide)
theorem p1632 : ∀ j, 1632≤j → j<1728 → tst j := chunkPass tst 1632 96 (by decide)
theorem p1728 : ∀ j, 1728≤j → j<1824 → tst j := chunkPass tst 1728 96 (by decide)
theorem p1824 : ∀ j, 1824≤j → j<1920 → tst j := chunkPass tst 1824 96 (by decide)
theorem p1920 : ∀ j, 1920≤j → j<2016 → tst j := chunkPass tst 1920 96 (by decide)
theorem p2016 : ∀ j, 2016≤j → j<2112 → tst j := chunkPass tst 2016 96 (by decide)
theorem p2112 : ∀ j, 2112≤j → j<2208 → tst j := chunkPass tst 2112 96 (by decide)
theorem p2208 : ∀ j, 2208≤j → j<2304 → tst j := chunkPass tst 2208 96 (by decide)
theorem p2304 : ∀ j, 2304≤j → j<2400 → tst j := chunkPass tst 2304 96 (by decide)
theorem p2400 : ∀ j, 2400≤j → j<2496 → tst j := chunkPass tst 2400 96 (by decide)
theorem p2496 : ∀ j, 2496≤j → j<2592 → tst j := chunkPass tst 2496 96 (by decide)
theorem p2592 : ∀ j, 2592≤j → j<2688 → tst j := chunkPass tst 2592 96 (by decide)
theorem p2688 : ∀ j, 2688≤j → j<2784 → tst j := chunkPass tst 2688 96 (by decide)
theorem p2784 : ∀ j, 2784≤j → j<2880 → tst j := chunkPass tst 2784 96 (by decide)
theorem p2880 : ∀ j, 2880≤j → j<2976 → tst j := chunkPass tst 2880 96 (by decide)
theorem p2976 : ∀ j, 2976≤j → j<3072 → tst j := chunkPass tst 2976 96 (by decide)
theorem p3072 : ∀ j, 3072≤j → j<3168 → tst j := chunkPass tst 3072 96 (by decide)
theorem p3168 : ∀ j, 3168≤j → j<3264 → tst j := chunkPass tst 3168 96 (by decide)
theorem p3264 : ∀ j, 3264≤j → j<3360 → tst j := chunkPass tst 3264 96 (by decide)
theorem p3360 : ∀ j, 3360≤j → j<3456 → tst j := chunkPass tst 3360 96 (by decide)
theorem p3456 : ∀ j, 3456≤j → j<3552 → tst j := chunkPass tst 3456 96 (by decide)
theorem p3552 : ∀ j, 3552≤j → j<3648 → tst j := chunkPass tst 3552 96 (by decide)
theorem p3648 : ∀ j, 3648≤j → j<3744 → tst j := chunkPass tst 3648 96 (by decide)
theorem p3744 : ∀ j, 3744≤j → j<3840 → tst j := chunkPass tst 3744 96 (by decide)
theorem p3840 : ∀ j, 3840≤j → j<3936 → tst j := chunkPass tst 3840 96 (by decide)
theorem p3936 : ∀ j, 3936≤j → j<4032 → tst j := chunkPass tst 3936 96 (by decide)
theorem p4032 : ∀ j, 4032≤j → j<4128 → tst j := chunkPass tst 4032 96 (by decide)
theorem p4128 : ∀ j, 4128≤j → j<4224 → tst j := chunkPass tst 4128 96 (by decide)
theorem p4224 : ∀ j, 4224≤j → j<4320 → tst j := chunkPass tst 4224 96 (by decide)
theorem p4320 : ∀ j, 4320≤j → j<4416 → tst j := chunkPass tst 4320 96 (by decide)
theorem p4416 : ∀ j, 4416≤j → j<4512 → tst j := chunkPass tst 4416 96 (by decide)
theorem p4512 : ∀ j, 4512≤j → j<4608 → tst j := chunkPass tst 4512 96 (by decide)
theorem p4608 : ∀ j, 4608≤j → j<4704 → tst j := chunkPass tst 4608 96 (by decide)
theorem p4704 : ∀ j, 4704≤j → j<4800 → tst j := chunkPass tst 4704 96 (by decide)
theorem p4800 : ∀ j, 4800≤j → j<4819 → tst j := chunkPass tst 4800 19 (by decide)
theorem allOK : ∀ j, 0≤j → j<4819 → tst j := (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p0 p96) (chunkJoin p192 p288)) (chunkJoin (chunkJoin p384 p480) (chunkJoin p576 p672))) (chunkJoin (chunkJoin (chunkJoin p768 p864) (chunkJoin p960 p1056)) (chunkJoin (chunkJoin p1152 p1248) (chunkJoin p1344 p1440)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin p1536 p1632) (chunkJoin p1728 p1824)) (chunkJoin (chunkJoin p1920 p2016) (chunkJoin p2112 p2208))) (chunkJoin (chunkJoin (chunkJoin p2304 p2400) (chunkJoin p2496 p2592)) (chunkJoin (chunkJoin p2688 p2784) (chunkJoin p2880 p2976))))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin p3072 p3168) (chunkJoin p3264 p3360)) (chunkJoin (chunkJoin p3456 p3552) (chunkJoin p3648 p3744))) (chunkJoin (chunkJoin (chunkJoin p3840 p3936) (chunkJoin p4032 p4128)) (chunkJoin (chunkJoin p4224 p4320) (chunkJoin p4416 p4512)))) (chunkJoin (chunkJoin p4608 p4704) p4800)))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cert : NoSq target := by
 change NoSq rep.word
 apply finite_sound;intro p hp hb
 simp only [bitEq,sized,sizeEq,b0,b1,b2] at *
 exact periodRepair hp (allOK (p-1) (by omega) (by omega))

open UnitedLeft (NoSq Z B big)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem smallLocal0 : NoSq ((Z++big B 0)++Z) := by
 have e : ((Z++big B 0)++Z) = target := by rfl
 rw [e];exact cert
end SmallLocal0

namespace PrefixMismatch
open UnitedLeft (Z B big big_step stable39 pk_pairs pk_code liftLast center ruler)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem Bbound (x) (hx : x ∈ B) : x ≤ 3 := by
 have hb : B.all (· ≤ 3) := by decide
 exact of_decide_eq_true (List.all_eq_true.mp hb x hx)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem largerMismatch (n k : ℕ) : ∃ j, j<(big B n).length ∧ j<(big B (n+1+k)).length ∧
 (big B n)[j]? ≠ (big B (n+1+k))[j]? := by
 obtain ⟨t,ht,_⟩ := pk_pairs (pk_code Bbound n)
 change big B n = t++[n+3+1] at ht
 have step : big B (n+1) = ((t++[n+3+1+1]) ++ ruler (n+5)) ++ center ++ ((t++[n+3+1+1]) ++ ruler (n+5)) := by
   rw [big_step,ht];rw [show liftLast (t++[n+3+1])=t++[n+3+1+1] from List.modifyLast_concat _ _ _]
 have b : t.length+1 < (big B (n+1)).length := by rw [step];simp only [List.length_append,List.length_singleton];omega
 obtain ⟨h,b'⟩:=stable39 Bbound b k
 refine ⟨t.length,by rw [ht];simp,by omega,?_⟩
 have e:=congrArg (fun w : List ℕ => w[t.length]?) h
 simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _)] at e
 rw [e,ht,step];simp only [List.append_assoc,List.getElem?_append_right (le_refl t.length),Nat.sub_self,List.cons_append,List.nil_append,List.getElem?_cons_zero,ne_eq,Option.some.injEq];omega
end PrefixMismatch

namespace EndpointD
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast)
open PrefixMismatch (largerMismatch)
def D (n : ℕ) := Z ++ big B n
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem posBig (n : ℕ) : 0 < (big B n).length := by
 have h:=beforeLast n
 by_contra! bad
 rw [List.getElem?_eq_none (by omega)] at h; contradiction
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem endD (n : ℕ) : (D n)[(D n).length-1]?=some (n+4) := by
 have h:=posBig n
 simp only [D,List.length_append]
 rw [List.getElem?_append_right (by omega),show Z.length+(big B n).length-1-Z.length=(big B n).length-1 by omega,beforeLast]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem symMis (m n : ℕ) (ne : m ≠ n) : ∃ j, j<(big B m).length ∧ j<(big B n).length ∧ (big B m)[j]? ≠ (big B n)[j]? := by
 rcases lt_or_gt_of_ne ne with h|h
 · obtain ⟨k,hk⟩ : ∃ k, n=m+1+k := ⟨n-(m+1),by omega⟩;subst n;exact largerMismatch _ _
 · obtain ⟨k,hk⟩ : ∃ k, m=n+1+k := ⟨m-(n+1),by omega⟩;subst m
   obtain ⟨j,h₁,h₂,h₃⟩:=largerMismatch n k;exact ⟨j,h₂,h₁,Ne.symm h₃⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem prefixD (m n : ℕ) (v w : List ℕ) (eq : D m ++ v = D n ++ w) : m=n := by
 by_contra ne
 obtain ⟨j,hj,hk,bad⟩:=symMis _ _ ne
 simp [D,List.append_assoc] at eq
 have e:=congrArg (fun t : List ℕ => t[j]?) eq
 exact bad (by simpa only [List.getElem?_append_left hj,List.getElem?_append_left hk] using e)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem suffixD (m n : ℕ) (v w : List ℕ) (eq : v ++ D m = w ++ D n) : m=n := by
 have len:=congrArg List.length eq
 simp only [List.length_append] at len
 have hm : 0<(D m).length := by simp [D]; have := posBig m;omega
 have hn : 0<(D n).length := by simp [D]; have := posBig n;omega
 have e:=congrArg (fun t : List ℕ => t[v.length+(D m).length-1]?) eq
 change (v++D m)[v.length+(D m).length-1]? = (w++D n)[v.length+(D m).length-1]? at e
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show v.length+(D m).length-1-v.length=(D m).length-1 by omega,show v.length+(D m).length-1-w.length=(D n).length-1 by omega,endD,endD] at e
 simp_all
end EndpointD

namespace DecodeRev
open EndpointD (D posBig endD prefixD)
open UnitedLeft (Z)
def enc (u : List ℕ) := u.flatMap D
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem dpos (n) : 0<(D n).length := by simp [D];have := posBig n;omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem revHead (n) : (D n).reverse[0]?=some (n+4) := by
 rw [List.getElem?_reverse (by have := dpos n;omega)];simpa using endD n
def revEnc (u : List ℕ) := u.flatMap (fun n => (D n).reverse)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem peelRev (u l : List ℕ) (k : ℕ) (h : (revEnc u).take k = (revEnc l).take k)
 (cover : ∀ a n b, u=a++n::b → (revEnc a).length<k) : u <+: l := by
 induction u generalizing l k with
 | nil => simp
 | cons n ns ih =>
   have hk : 0<k := cover [] n ns rfl
   have e:=congrArg (fun w : List ℕ => w[0]?) h
   simp only [List.getElem?_take_of_lt hk] at e
   cases l with
   | nil =>
     change ((D n).reverse++revEnc ns)[0]?=none at e
     rw [List.getElem?_append_left (by simpa using dpos n),revHead] at e;contradiction
   | cons m ms =>
     change ((D n).reverse++revEnc ns)[0]?=((D m).reverse++revEnc ms)[0]? at e
     rw [List.getElem?_append_left (by simpa using dpos n),List.getElem?_append_left (by simpa using dpos m),revHead,revHead] at e
     have eq : n=m := by simpa using e
     subst m;simp only [List.cons_prefix_cons,true_and]
     apply ih ms (k-(D n).reverse.length)
     · change ((D n).reverse++revEnc ns).take k=((D n).reverse++revEnc ms).take k at h
       simpa [List.take_append] using h
     · intro a i b he;have hv:=cover (n::a) i b (by simp [he]);change ((D n).reverse++revEnc a).length<k at hv;rw [List.length_append] at hv;omega
end DecodeRev

namespace DecodeCut
open EndpointD (D symMis posBig)
open DecodeRev (enc revEnc peelRev dpos)
open UnitedLeft (Z B big)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem revId (u : List ℕ) : revEnc u.reverse=(enc u).reverse := by simp [revEnc,enc,List.reverse_flatMap,Function.comp_def]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem enc_app (u v : List ℕ) : enc (u++v)=enc u++enc v := by simp [enc]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem decodeCut (u l r : List ℕ) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ a b, u=a++b ∧ a <+: r ∧ b.reverse <+: l.reverse := by
 induction u generalizing r d with
 | nil => exact ⟨[],[],rfl,by simp,by simp⟩
 | cons n ns ih =>
   change d+k=(D n++enc ns).length at len
   rw [List.length_append] at len
   by_cases hd : (D n).length ≤ d
   · cases r with
     | nil =>
       have h:=congrArg List.length right
       change ((D n++enc ns).take d).length=(Z.take d).length at h
       rw [List.length_take,List.length_take,List.length_append] at h
       have hp:=posBig n;change (Z++big B n).length ≤ d at hd
       change min d ((Z++big B n).length+(enc ns).length)=_ at h
       simp only [List.length_append] at hd h;omega
     | cons m ms =>
       have eq : n=m := by
         by_contra ne
         obtain ⟨i,hn,hm,bad⟩:=symMis n m ne
         let j:=Z.length+i
         have bound : j<d := by change (Z++big B n).length ≤ d at hd;rw [List.length_append] at hd;dsimp [j];omega
         have e:=congrArg (fun w : List ℕ => w[j]?) right
         simp only [List.getElem?_take_of_lt bound] at e
         change ((Z++big B n)++enc ns)[j]?=(((Z++big B m)++enc ms)++Z)[j]? at e
         simp only [List.append_assoc,List.getElem?_append_right (show Z.length ≤ j by dsimp [j];omega),show j-Z.length=i by dsimp [j];omega,List.getElem?_append_left hn,List.getElem?_append_left hm] at e
         exact bad e
       subst m
       have rr : (enc ns).take (d-(D n).length)=(enc ms++Z).take (d-(D n).length) := by
         change (D n++enc ns).take d=((D n++enc ms)++Z).take d at right
         simpa [List.append_assoc,List.take_append] using right
       have ll : (revEnc ns.reverse).take k=(revEnc l.reverse).take k := by
         rw [←left,revId,revId];change (enc ns).reverse.take k=(D n++enc ns).reverse.take k
         simp only [List.reverse_append,List.take_append,List.length_reverse];rw [Nat.sub_eq_zero_of_le (by omega)];simp
       obtain ⟨a,b,hab,ha,hb⟩:=ih ms (d-(D n).length) (by omega) rr ll
       exact ⟨n::a,b,by simp [hab],by simpa using ha,hb⟩
   · refine ⟨[],n::ns,rfl,by simp,peelRev _ _ _ left ?_⟩
     intro a m b eq
     have h:=congrArg List.reverse eq
     simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at h
     have e : (D n).length + (revEnc a).length ≤ (D n).length+(enc ns).length := by
       apply Nat.add_le_add_left
       have suf : a.reverse <:+ ns := by
         have e : n::ns = (b.reverse++[m])++a.reverse := h
         generalize hc : b.reverse++[m]=c at e
         cases c with
         | nil => have hlen:=congrArg List.length hc;simp at hlen
         | cons v vs => exact ⟨vs,List.cons.inj e |>.2.symm⟩
       obtain ⟨z,hz⟩:=suf
       rw [←hz,enc_app];have hr:=revId a.reverse;simp only [List.reverse_reverse] at hr;rw [hr,List.length_reverse,List.length_append];omega
     omega
end DecodeCut

namespace SourceSquare
open DecodeCut (decodeCut)
open DecodeRev (enc revEnc)
open UnitedLeft (Z)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sourceSquare (u l r : List ℕ) (hu : u ≠ []) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ pre v post, v ≠ [] ∧ l++u++r=pre++v++v++post := by
 obtain ⟨a,b,hab,⟨post,hr⟩,⟨x,hx⟩⟩:=decodeCut u l r d k len right left
 have hl:=congrArg List.reverse hx
 simp only [List.reverse_append,List.reverse_reverse] at hl
 refine ⟨x.reverse,b++a,post,?_,?_⟩
 · intro e;apply hu;simp_all
 · rw [←hl,←hr,hab];simp [List.append_assoc]
end SourceSquare

namespace ChainBounds
open ChainLoc (chain starts locChain)
open TagLocal (AtTag)
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast after41)
open MiddlePZP (tagAtBoth)
open AlignMarked (alignMarked)
open ChainAlignment (marksChain)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem alignBounds (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 by_cases h : x+1634≤a+p
 · have he (j) (hj:j<1634) : w[x+j]?=w[x+p+j]? := by simpa only [show x+p+j=x+j+p by omega] using sq (x+j) (by omega) (by omega)
   exact ⟨x,origin,first _ he,by omega,Or.inl ax,by omega⟩
 by_cases h' : a+p≤x
 · have he (j) (hj:j<1634) : w[x+j]?=w[x-p+j]? := by have e:=sq (x-p+j) (by omega) (by omega);rwa [show x-p+j+p=x+j by omega,eq_comm] at e
   exact ⟨x-p,first _ he,by rwa [Nat.sub_add_cancel (by omega)],by omega,Or.inl (by omega),by omega⟩
 · have he' (j) (hj:j<10) : w[x+1633+j]?=w[x+1633-p+j]? := by have e:=sq (x+1633-p+j) (by omega) (by omega);rwa [show x+1633-p+j+p=x+1633+j by omega,eq_comm] at e
   obtain ⟨v,hv,ev⟩:=second _ he'
   exact ⟨v,hv,by rwa [show v+p=x by omega],by omega,Or.inr (by omega),by omega⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem markedBounds (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply alignBounds w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainBounds (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ z, starts ns z ∧ starts ns (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply markedBounds (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
end ChainBounds

namespace NormalizedCuts
open ChainLoc (starts chain)
open ChainAlignment (marksChain)
open ChainBounds (chainBounds)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem normalizedCuts (ns : List ℕ) (a p x) (ax : a  ≤  x) (xe : x+3226  ≤  a+2*p) (hx : starts ns x)
 (sq : ∀ i, a  ≤  i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ (s z : ℕ), s ≤ a ∧ s ≤ z ∧ z ≤ s+p ∧ starts ns z ∧ starts ns (z+p) ∧
 (∀ i, s ≤ i → i < s+p → (chain ns)[i]?=(chain ns)[i+p]?) := by
 obtain ⟨z,hz,hy,zm,az,ay⟩:=chainBounds ns a p x ax xe hx sq
 by_cases le : a ≤ z
 · exact ⟨a,z,le_refl _,le,zm,hz,hy,sq⟩
 · refine ⟨z,z,by omega,by omega,by omega,hz,hy,?_⟩
   intro i zi ie
   by_cases ai : a ≤ i
   · exact sq i ai (by omega)
   · have j : i-z<3226 := by omega
     have h:=(marksChain ns z hz).1 (i-z) j
     have g:=(marksChain ns (z+p) hy).1 (i-z) j
     rwa [show z+(i-z)=i by omega,←g,show z+p+(i-z)=i+p by omega] at h
end NormalizedCuts

namespace CutsSplit
open ChainLoc (starts chain)
open EndpointD (D)
open DecodeRev (enc)
open DecodeCut (enc_app)
open UnitedLeft (Z B big)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainEnc (ns : List ℕ) : chain ns=enc ns++Z := by
 induction ns with
 | nil => rfl
 | cons n ns ih => simp [chain,enc,List.flatMap_cons,D,ih,List.append_assoc]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cutsSplit (ns : List ℕ) (x y : ℕ) (lt : x < y) (hx : starts ns x) (hy : starts ns y) :
 ∃ l u r, ns=l++u++r ∧ x=(enc l).length ∧ y=x+(enc u).length := by
 have one (v : List ℕ) (z : ℕ) (hz : starts v z) : ∃ pre post, v=pre++post ∧ z=(enc pre).length := by
   induction v generalizing z with
   | nil => exact ⟨[],[],rfl,hz⟩
   | cons n ns ih =>
     rcases hz with h|⟨t,ht,h⟩
     · exact ⟨[],n::ns,rfl,h⟩
     · obtain ⟨pre,post,he,hp⟩:=ih t ht
       exact ⟨n::pre,post,by simp [he],by simpa [enc,D,List.length_append,Nat.add_assoc] using h.trans (congrArg (_+·) hp)⟩
 induction ns generalizing x y with
 | nil => change x=0 at hx;change y=0 at hy;omega
 | cons n ns ih =>
   rcases hx with h|⟨v,hv,ev⟩
   · obtain ⟨pre,post,he,hp⟩:=one _ y hy;exact ⟨[],pre,post,he,h,by simpa [h] using hp⟩
   · rcases hy with h|⟨w,hw,ew⟩
     · omega
     · obtain ⟨l,u,r,he,el,eu⟩:=ih v w (by omega) hv hw
       exact ⟨n::l,u,r,by simp [he],by simp [enc,D,List.length_append] at *;omega,by omega⟩
end CutsSplit

namespace FullZSource
open NormalizedCuts (normalizedCuts)
open CutsSplit (cutsSplit chainEnc)
open DecodeRev (enc revEnc)
open DecodeCut (revId enc_app)
open SourceSquare (sourceSquare)
open ChainLoc (starts chain)
open UnitedLeft (Z)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fullZSource (ns : List ℕ) (a p x : ℕ) (hp : 0<p) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ pre v post, v ≠ [] ∧ ns=pre++v++v++post := by
 obtain ⟨s,z,_,sz,zm,hz,hy,ss⟩:=normalizedCuts ns a p x ax xe hx sq
 obtain ⟨l,u,r,he,el,eu⟩:=cutsSplit ns z (z+p) (by omega) hz hy
 have pu : (enc u).length=p := by omega
 have w : chain ns=enc l++(enc u++(enc r++Z)) := by rw [chainEnc,he,enc_app,enc_app];simp [List.append_assoc]
 let d:=s+p-z
 let k:=z-s
 have dk : d+k=(enc u).length := by dsimp [d,k];omega
 have hu : u≠[] := by rintro rfl;change 0=p at pu;omega
 rw [he];apply sourceSquare u l r hu d k dk
 · apply List.ext_getElem?;intro j
   by_cases h : j<d
   · simp only [List.getElem?_take_of_lt h]
     have b : z+j<s+p := by dsimp [d] at h;omega
     have e:=ss (z+j) (by omega) b
     rw [w,List.getElem?_append_right (by omega),show z+j-(enc l).length=j by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show z+j+p-(enc l).length=p+j by omega,List.getElem?_append_right (by omega),show p+j-(enc u).length=j by omega] at e
     exact e
   · simp [List.getElem?_take,show ¬ j<d from h]
 · rw [revId,revId];apply List.ext_getElem?;intro j
   by_cases h : j<k
   · simp only [List.getElem?_take_of_lt h]
     have jl : j<(enc l).length := by dsimp [k] at h;omega
     have ju : j<(enc u).length := by omega
     rw [List.getElem?_reverse ju,List.getElem?_reverse jl]
     have e:=ss (z-1-j) (by dsimp [k] at h;omega) (by omega)
     rw [w,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at e
     convert e.symm using 1 <;> congr 1 <;> omega
   · simp [List.getElem?_take,show ¬ j<k from h]
end FullZSource

namespace HalfEight40
open UnitedLeft (NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD stepTwo37 center noSq_prefix suffix38)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem halfEight40 (n : ℕ) : NoSq ((liftLast (big B n) ++ ruler (n+5)) ++ Z.take 8) := by
 have eb : B = baseD := rfl
 rw [eb,bd37]
 have ih := allRaised37 n
 rw [bd37] at ih
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have h := stepTwo37 frontD n hB ih
 have ez : center = Z.take 8 ++ [0,2] := by decide
 apply noSq_prefix (v:=[0,2])
 apply suffix38 (u:=center)
 simpa only [List.append_assoc,← ez] using h
end HalfEight40

namespace FullEight40
open UnitedLeft (NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD center TopEnd top_only last_cat_at unraisedSucc38 pk_pairs pk_code top_ruler ruler_le38 big_step)
open HalfEight40 (halfEight40)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem short40 {A B t : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (ht : m ∉ t) (tl : t.length<10)
 (hw : NoSq (((A++B)++center)++(A++B))) (hs : NoSq ((A++B)++t)) : NoSq ((((A++B)++center)++(A++B))++t) := by
 let H:=A++B;let U:=H++center;let w:=U++H
 change NoSq (w++t);change NoSq w at hw;change NoSq (H++t) at hs
 intro a p hp hb eq
 simp only [List.length_append] at hb
 have ulen : U.length=H.length+10 := by simp [U,center]
 have wlen : w.length=U.length+H.length := List.length_append
 have hlen : H.length=A.length+B.length := List.length_append
 by_cases small : a+2*p ≤ w.length
 · apply hw a p hp small;intro i hi hj
   simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using eq i hi hj
 by_cases inside : U.length ≤ a
 · have ee : w++t = U++(H++t) := List.append_assoc ..
   rw [ee] at eq
   apply hs (a-U.length) p hp (by simp;omega);intro i hi hj
   have e:=eq (U.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=U) (by omega),List.getElem?_append_right (l₁:=U) (by omega)] at e;simpa [Nat.add_assoc] using e
 have last : (w++t)[w.length-1]?=some m := by
   rw [List.getElem?_append_left (by omega)];change (U++H)[(U++H).length-1]?=_
   have pos : B.length>0 := by obtain ⟨v,h,_⟩ := tb;simp [h]
   rw [List.getElem?_append_right (by simp;omega),show (U++H).length-1-U.length=H.length-1 by simp;omega];exact last_cat_at tb
 have mid : a+p ≤ w.length-1 := by
   by_contra! e;have h:=eq (w.length-1) (by omega) e
   rw [last,List.getElem?_append_right (by omega)] at h;exact ht (List.mem_of_getElem? h.symm)
 let j:=w.length-1-p
 have jj : j+p=w.length-1 := by dsimp [j];omega
 have e:=eq j (by dsimp [j];omega) (by dsimp [j];omega)
 rw [jj,last,List.getElem?_append_left (by omega)] at e
 change (U++H)[j]?=some m at e
 have bound : H.length ≤ j := by omega
 have inH : U.length ≤ j := by
   by_contra! h;rw [List.getElem?_append_left h] at e;change (H++center)[j]?=_ at e
   rw [List.getElem?_append_right bound] at e;exact hm (List.mem_of_getElem? e)
 rw [List.getElem?_append_right inH] at e
 change (A++B)[j-U.length]?=some m at e
 by_cases x : j-U.length<A.length
 · rw [List.getElem?_append_left x] at e;have := top_only ta e;omega
 · rw [List.getElem?_append_right (by omega)] at e;have := top_only tb e;omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fullEight40 (n : ℕ) : NoSq (big B (n+1) ++ Z.take 8) := by
 have eB : B = frontD ++ [1,2,0,1,0,3] := (show B=baseD from rfl).trans bd37
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have ih := allRaised37 n
 rw [bd37] at ih
 have base : 32 ≤ (big B 0).length := by decide
 have hw : NoSq (big B (n+1)) := by
   rw [eB] at base ⊢; exact unraisedSucc38 _ _ hB base ih
 have hs := halfEight40 n
 rw [big_step] at hw ⊢
 apply short40 (m:=n+5) _ (top_ruler _) (ruler_le38 B base n) (by simp [center]) _ _ hw hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [eB,e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x hx => by have := ht x hx;omega⟩
 · rw [show Z.take 8=[0,1,0,2,0,3,0,1] by decide];simp
 · exact lt_of_le_of_lt (List.length_take_le ..) (by decide : 8<10)
end FullEight40

namespace EveryRight40
open UnitedLeft (NoSq big B Z D everyLeft noSq_prefix big_step last_cat_at top_ruler grounded39)
open FullEight40 (fullEight40)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem right40 {w z : List ℕ} {m : ℕ} (tailm : w[w.length-1]?=some m) (absent : m ∉ z)
 (sfz : NoSq z) (small : NoSq (w++z.take 8)) (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (one : z[7]?=some 1) (two : z[8]?=some 2) : NoSq (w++z) := by
 intro a p hp hb hs
 simp only [List.length_append] at hb
 by_cases zz : w.length ≤ a
 · apply sfz (a-w.length) p hp (by omega);intro j hj hk
   have e:=hs (w.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e;simpa [Nat.add_assoc] using e
 by_cases short : a+2*p ≤ w.length+8
 · apply small a p hp (by simp;omega);intro i hi hj
   have eq (j : ℕ) (h : j < a+2*p) : (w++z.take 8)[j]?=(w++z)[j]? := by
     by_cases e : j<w.length
     · rw [List.getElem?_append_left e,List.getElem?_append_left e]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs i hi hj
 have mid : a+p ≤ w.length-1 := by
   by_contra! h
   have e:=hs (w.length-1) (by omega) h
   rw [List.getElem?_append_left (by omega),tailm,List.getElem?_append_right (by omega)] at e
   exact absent (List.mem_of_getElem? e.symm)
 have eq (j : ℕ) (hj : j=7 ∨ j=8) : w[w.length+j-p]? = z[j]? := by
   have e:=hs (w.length+j-p) (by omega) (by omega)
   rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show w.length+j-p+p-w.length=j by omega] at e;exact e
 apply ground _ ((eq 7 (Or.inl rfl)).trans one)
 rw [show w.length+7-p+1=w.length+8-p by omega];exact (eq 8 (Or.inr rfl)).trans two
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem everyRight (n : ℕ) : NoSq (big B (n+1) ++ Z) := by
 apply right40 (m:=n+5) _ _ (noSq_prefix (everyLeft 0)) (fullEight40 n) (grounded39 _) (by decide) (by decide)
 · rw [big_step]; simp only [← List.append_assoc];exact last_cat_at (top_ruler _)
 · intro hx
   have h : Z.all (· ≤ 3) := by decide
   have := of_decide_eq_true (List.all_eq_true.mp h _ hx);omega
end EveryRight40

namespace Span33
open UnitedLeft (NoSq center)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem span33 {Z H : List ℕ} (w : List ℕ) (ew : w = (H++center)++H)
 (long : 4*Z.length < w.length) (left : NoSq (Z++w)) (right : NoSq (w++Z))
 (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (end1 : Z[Z.length-2]?=some 1) (end2 : Z[Z.length-1]?=some 2)
 (start : Z.take 9=[0,1,0,2,0,3,0,1,2]) : NoSq ((Z++w)++Z) := by
 intro a p hp hb hs
 let L := Z.length; let N := w.length
 have hz : 9 ≤ L := by have t:=congrArg List.length start;simp [L] at t ⊢;omega
 have wn : N=2*H.length+10 := by simp [N,ew,center];omega
 change 4*L<N at long
 simp only [List.length_append] at hb
 change a+2*p ≤ L+N+L at hb
 by_cases h : a+2*p ≤ L+N
 · apply left a p hp (by simpa [L,N] using h);intro i hi hj
   simpa only [List.getElem?_append_left (l₁:=Z++w) (show i<(Z++w).length by simp only [List.length_append]; change i<L+N;omega), List.getElem?_append_left (l₁:=Z++w) (show i+p<(Z++w).length by simp; change i+p<L+N;omega)] using hs i hi hj
 by_cases k : L ≤ a
 · rw [List.append_assoc] at hs; apply right (a-L) p hp (by simp;change a-L+2*p≤N+L;omega);intro i hi hj
   have e:=hs (L+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=Z) (by change L≤_;omega),List.getElem?_append_right (l₁:=Z) (by change L≤_;omega)] at e;simpa [L,Nat.add_assoc] using e
 let u:=(Z++w)++Z
 have leftAt (j) (hj:j<L) : u[j]?=Z[j]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simp;change j<L+N;omega),List.getElem?_append_left hj]
 have midAt (j) (hj:L≤j) (hj':j<L+N) : u[j]?=w[j-L]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simpa [L,N] using hj'),List.getElem?_append_right hj];rfl
 have endAt (j) (hj:L+N≤j) : u[j]?=Z[j-(L+N)]? := by simpa only [u,List.length_append,L,N] using (List.getElem?_append_right (l₁:=Z++w) (l₂:=Z) (by simpa [L,N] using hj))
 change ∀ i, _ → _ → u[i]?=u[i+p]? at hs
 have aa : a=L-1 := by
   by_contra! ne
   have e:=hs (L-2) (by omega) (by omega);have f:=hs (L-1) (by omega) (by omega)
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end1] at e
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end2] at f
   exact ground _ e.symm (by rw [show L-2+p-L+1=L-1+p-L by omega];exact f.symm)
 have getZ (j) (hj:j<9) : Z[j]?=([0,1,0,2,0,3,0,1,2]:List ℕ)[j]? := by rw [←start,List.getElem?_take_of_lt hj]
 have transfer (j) (hj : L+N+j<a+2*p) : w[N+j-p]?=Z[j]? := by
   have e:=hs (L+N+j-p) (by omega) (by omega)
   rw [midAt _ (by omega) (by omega),endAt _ (by omega)] at e
   simpa only [show L+N+j-p-L=N+j-p by omega,show L+N+j-p+p-(L+N)=j by omega] using e
 have bound : a+2*p≤L+N+8 := by
   by_contra! neg;have e:=transfer 7 (by omega);have f:=transfer 8 (by omega)
   rw [getZ 7 (by decide)] at e;rw [getZ 8 (by decide)] at f
   exact ground _ e (by rw [show N+7-p+1=N+8-p by omega];exact f)
 have midC (j) (lo:H.length≤j) (hi:j<H.length+10) : w[j]?=center[j-H.length]? := by
   rw [ew,List.getElem?_append_left (by simpa [center] using hi),List.getElem?_append_right lo]
 have e:=hs a (by omega) (by omega)
 rw [leftAt _ (by omega),aa,end2,midAt _ (by omega) (by omega),midC _ (by omega) (by omega)] at e
 let d:=p-H.length
 have ed : L-1+p-L-H.length=d-1 := by dsimp [d];omega
 rw [ed] at e
 have r : 6≤d ∧ d≤9 := by dsimp [d];omega
 have dd : d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
 rcases dd with hd|hd|hd|hd <;> rw [hd] at e <;> contradiction
end Span33

namespace DoubleSeam33
open UnitedLeft (NoSq Z big B center ruler liftLast lift_len38 big_step everyLeft grounded39)
open EveryRight40 (everyRight)
open Span33 (span33)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem doubleSeam33 (n : ℕ) : NoSq ((Z ++ big B (2+n)) ++ Z) := by
 have long : 4*Z.length < (big B (2+n)).length := by
   induction n with
   | zero =>
     have z : Z.length=3226 := by decide
     have l : (big B 0).length=3186 := by decide
     have l1 : (big B 1).length=6446 := by rw [big_step B 0];simp only [List.length_append,lift_len38,l];decide
     have l2 : (big B 2).length=13030 := by rw [big_step B 1];simp only [List.length_append,lift_len38,l1];decide
     change 4*Z.length<(big B 2).length;omega
   | succ n ih => rw [show 2+(n+1)=(2+n)+1 by omega,big_step];simp only [List.length_append,lift_len38];omega
 have zl : Z.length=3226 := by decide
 have e1 : Z[Z.length-2]?=some 1 := by rw [zl];decide
 have e2 : Z[Z.length-1]?=some 2 := by rw [zl];decide
 have e9 : Z.take 9=[0,1,0,2,0,3,0,1,2] := by decide
 apply span33 (Z:=Z) (big B (2+n)) (H:=liftLast (big B (1+n)) ++ ruler (1+n+5)) _ long (everyLeft n) _ (grounded39 _) e1 e2 e9
 · rw [show 2+n=(1+n)+1 by omega,big_step]
 · rw [show 2+n=(1+n)+1 by omega];exact everyRight _
end DoubleSeam33

namespace ChainSafe
open ChainLoc (starts chain tailFrom)
open UnitedLeft (Z B big NoSq)

open FullZSource (fullZSource)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem localOrFull (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (a p : ℕ) (hp : 0<p) (hb : a+2*p ≤ (chain ns).length)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ x, starts ns x ∧ a ≤ x ∧ x+Z.length ≤ a+2*p := by
 induction ns generalizing a with
 | nil => exact (zok a p hp hb sq).elim
 | cons n ns ih =>
   let u:=Z++big B n
   have w : chain (n::ns)=u++chain ns := by simp [u,chain,List.append_assoc]
   obtain ⟨post,tail⟩:=tailFrom ns
   by_cases before : a+2*p ≤ u.length+Z.length
   · exfalso;apply localOK n (by simp) a p hp (by change _ ≤ (u++Z).length;simpa using before)
     intro i ai ip;have e:=sq i ai ip
     rw [w,tail,←List.append_assoc,List.getElem?_append_left (show i < (u++Z).length by rw [List.length_append];omega),List.getElem?_append_left (show i+p < (u++Z).length by rw [List.length_append];omega)] at e;exact e
   · by_cases cross : a ≤ u.length
     · exact ⟨u.length,Or.inr ⟨0,by cases ns <;> simp [starts],by simp [u]⟩,cross,by omega⟩
     · have b : a-u.length+2*p ≤ (chain ns).length := by rw [w,List.length_append] at hb;omega
       have e (i) (ai : a-u.length ≤ i) (ip : i<a-u.length+p) : (chain ns)[i]?=(chain ns)[i+p]? := by
         have h:=sq (u.length+i) (by omega) (by omega)
         rw [w,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u.length+i-u.length=i by omega,show u.length+i+p-u.length=i+p by omega] at h;exact h
       obtain ⟨x,hx,ax,xe⟩:=ih (fun m hm => localOK m (by simp [hm])) (a-u.length) b e
       exact ⟨u.length+x,Or.inr ⟨x,hx,by simp [u]⟩,by omega,by omega⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainSafe (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (source : ∀ pre v post : List ℕ, v≠[] → ns≠pre++v++v++post) : NoSq (chain ns) := by
 intro a p hp hb sq
 obtain ⟨x,hx,ax,xe⟩:=localOrFull ns localOK zok a p hp hb sq
 have zl : Z.length=3226 := by decide
 obtain ⟨pre,v,post,ne,he⟩:=fullZSource ns a p x hp ax (by omega) hx sq
 exact source pre v post ne he
end ChainSafe

namespace RulerChain
open UnitedLeft (NoSq ruler ruler_safe Z big B noSq_prefix)
open DoubleSeam33 (doubleSeam33)
open ChainSafe (chainSafe)
open ChainLoc (chain)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem noFactorSq {ns : List ℕ} (h : NoSq ns) (pre v post : List ℕ) (hne : v≠[]) : ns ≠ pre++v++v++post := by
 rintro rfl
 have pos : 0<v.length := List.length_pos_iff.mpr hne
 apply h pre.length v.length pos (by simp;omega)
 intro i hi ie
 simp only [List.append_assoc,List.getElem?_append_right (show pre.length ≤ i by omega),List.getElem?_append_right (show pre.length ≤ i+v.length by omega)]
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show i+v.length-pre.length-v.length=i-pre.length by omega]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem rulerChain (k : ℕ) (small₀ : NoSq ((Z++big B 0)++Z)) (small₁ : NoSq ((Z++big B 1)++Z)) : NoSq (chain (ruler k)) := by
 apply chainSafe
 · intro n _;cases n with
   | zero => exact small₀
   | succ n => cases n with
     | zero => exact small₁
     | succ n => have h:=doubleSeam33 n;simpa only [Nat.add_comm 2 n] using h
 · exact noSq_prefix (noSq_prefix small₀)
 · exact noFactorSq (ruler_safe k)
end RulerChain

namespace Seeded
open UnitedLeft (NoSq B Z big ruler ruler_double)
open ChainLoc (chain)
open SeedBound (seedBound)
open SmallLocal0 (smallLocal0)
open PieceOne (smallLocal1)
open RulerChain (rulerChain)
open SeedShortCore (cert target t226x t226xl t460x t571x t460xl t571xl)

def Y := t226x
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem initial (k : ℕ) : ∃ r, ruler k = 0::r := by
 induction k with
 | zero => exact ⟨[],rfl⟩
 | succ k ih => obtain ⟨r,h⟩:=ih;rw [ruler_double,h];exact ⟨_,rfl⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem seedPre (k : ℕ) : target <+: Y++chain (ruler k) := by
 obtain ⟨r,h⟩:=initial k
 have hz : t460x=Z := rfl
 have hp : t571x = (big B 0).take 1967 := rfl
 rw [target,hz,hp,h,chain];unfold Y
 refine ⟨(big B 0).drop 1967 ++ chain r,?_⟩
 simp only [List.append_assoc];rw [←List.append_assoc ((big B 0).take 1967),List.take_append_drop]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem seeded (k : ℕ) : NoSq (Y++chain (ruler k)) := by
 have chainOK:=rulerChain k smallLocal0 smallLocal1
 intro a p hp hb he
 by_cases hy : a<Y.length
 · have hylen : Y.length=5177 := t226xl
   have hy3 : Y[Y.length-1]?=some 3 := by rw [hylen];rfl
   have endpt:=seedBound Y hy3 _ a p hy he
   have len : target.length=10370 := by simp only [target,List.length_append,t226xl,t460xl,t571xl]
   obtain ⟨r,hr⟩:=seedPre k
   apply cert a p hp (by omega);intro i hi hj
   have eq:=he i hi hj;rw [←hr,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at eq;exact eq
 · apply chainOK (a-Y.length) p hp (by simp only [List.length_append] at hb;omega)
   intro i hi hj;have eq:=he (Y.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show Y.length+i-Y.length=i by omega,show Y.length+i+p-Y.length=i+p by omega] at eq;exact eq
end Seeded

namespace ForcedSeedJoin
open UnitedLeft (gHead Z B big Forced certBlock block_sound)
open Seeded (Y)

def r0 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,13],[],[1],[],[1,2],[],[1],[]]
def r1 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[]]
def r2 : List (List ℕ) := [[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1]]
def r3 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[]]
def r4 : List (List ℕ) := [[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3]]
def r5 : List (List ℕ) := [[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[]]
def r6 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1]]
def r7 : List (List ℕ) := [[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1]]
def r8 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1]]
def r9 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r10 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[]]
def r11 : List (List ℕ) := [[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1]]
def r12 : List (List ℕ) := [[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r13 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[]]
def r14 : List (List ℕ) := [[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1]]
def r15 : List (List ℕ) := [[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[]]
def r16 : List (List ℕ) := [[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4,261],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[]]
def r17 : List (List ℕ) := [[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r18 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[]]
def r19 : List (List ℕ) := [[1,2,4,34],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r20 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r21 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,84],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1]]
def r22 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[]]
def r23 : List (List ℕ) := [[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[]]
def r24 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r25 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[]]
def r26 : List (List ℕ) := [[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r27 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2]]
def r28 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[]]
def r29 : List (List ℕ) := [[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1]]
def r30 : List (List ℕ) := [[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[]]
def r31 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3]]
def r32 : List (List ℕ) := [[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2]]
def r33 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4]]
def r34 : List (List ℕ) := [[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2]]
def r35 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4,261],[],[1],[],[1,2],[]]
def r36 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[]]
def r37 : List (List ℕ) := [[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1]]
def r38 : List (List ℕ) := [[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4,34],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[]]
def r39 : List (List ℕ) := [[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[]]
def r40 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,84],[],[1],[],[1,2],[4],[]]
def r41 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r42 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r43 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r44 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r45 : List (List ℕ) := [[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[]]
def r46 : List (List ℕ) := [[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2]]
def r47 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1]]
def r48 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[]]
def r49 : List (List ℕ) := [[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[]]
def r50 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r51 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2]]
def r52 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1]]
def r53 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r54 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,622,1],[],[1],[],[1,2],[]]
def r55 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r56 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1]]
def r57 : List (List ℕ) := [[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1]]
def r58 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r59 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[]]
def r60 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[]]
def r61 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[]]
def r62 : List (List ℕ) := [[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[8,1],[]]
def r63 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r64 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r65 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1]]
def r66 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r67 : List (List ℕ) := [[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r68 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r69 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r70 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6]]
def r71 : List (List ℕ) := [[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[]]
def r72 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r73 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1]]
def r74 : List (List ℕ) := [[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1]]
def r75 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r76 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[]]
def r77 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[]]
def r78 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[]]
def r79 : List (List ℕ) := [[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[],[1,2],[],[1]]
def r80 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r81 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[]]
def r82 : List (List ℕ) := [[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[]]
def r83 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[]]
def r84 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1]]
def r85 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r86 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r87 : List (List ℕ) := [[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[8,1],[],[1]]
def r88 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4,799],[],[1],[]]
def r89 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1]]
def r90 : List (List ℕ) := [[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r91 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4,34],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[]]
def r92 : List (List ℕ) := [[1,2,4,8],[],[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[]]
def r93 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,84],[],[1],[],[1,2]]
def r94 : List (List ℕ) := [[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r95 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1]]
def r96 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[]]
def r97 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r98 : List (List ℕ) := [[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[]]
def r99 : List (List ℕ) := [[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1]]
def r100 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13]]
def r101 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[]]
def r102 : List (List ℕ) := [[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[]]
def r103 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[]]
def r104 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1]]
def r105 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2]]
def r106 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r107 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1]]
def r108 : List (List ℕ) := [[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4,261],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[]]
def r109 : List (List ℕ) := [[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r110 : List (List ℕ) := [[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4,34],[]]
def r111 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[16,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r112 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r113 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,84],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[]]
def r114 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[]]
def r115 : List (List ℕ) := [[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[]]
def r116 : List (List ℕ) := [[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r117 : List (List ℕ) := [[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[]]
def r118 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r119 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1]]
def r120 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2]]
def r121 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3]]
def r122 : List (List ℕ) := [[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r123 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[]]
def r124 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1]]
def r125 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1]]
def r126 : List (List ℕ) := [[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1]]
def r127 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,622,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r128 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[]]
def r129 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2]]
def r130 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[]]
def r131 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1]]
def r132 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r133 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[]]
def r134 : List (List ℕ) := [[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1]]
def r135 : List (List ℕ) := [[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[8,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r136 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[]]
def r137 : List (List ℕ) := [[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[]]
def r138 : List (List ℕ) := [[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r139 : List (List ℕ) := [[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1]]
def r140 : List (List ℕ) := [[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2]]
def r141 : List (List ℕ) := [[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[]]
def r142 : List (List ℕ) := [[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r143 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[]]
def r144 : List (List ℕ) := [[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r145 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[]]
def r146 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2]]
def r147 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[]]
def r148 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1]]
def r149 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r150 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[]]
def r151 : List (List ℕ) := [[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1]]
def r152 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[]]
def r153 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1]]
def r154 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[]]
def r155 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1]]
def r156 : List (List ℕ) := [[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1]]
def r157 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[]]
def r158 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2]]
def r159 : List (List ℕ) := [[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[]]
def r160 : List (List ℕ) := [[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[8,1,2320],[],[1,3],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r161 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1]]
def r162 : List (List ℕ) := [[26,1]]
def rs := r0 ++ (r1 ++ (r2 ++ (r3 ++ (r4 ++ (r5 ++ (r6 ++ (r7 ++ (r8 ++ (r9 ++ (r10 ++ (r11 ++ (r12 ++ (r13 ++ (r14 ++ (r15 ++ (r16 ++ (r17 ++ (r18 ++ (r19 ++ (r20 ++ (r21 ++ (r22 ++ (r23 ++ (r24 ++ (r25 ++ (r26 ++ (r27 ++ (r28 ++ (r29 ++ (r30 ++ (r31 ++ (r32 ++ (r33 ++ (r34 ++ (r35 ++ (r36 ++ (r37 ++ (r38 ++ (r39 ++ (r40 ++ (r41 ++ (r42 ++ (r43 ++ (r44 ++ (r45 ++ (r46 ++ (r47 ++ (r48 ++ (r49 ++ (r50 ++ (r51 ++ (r52 ++ (r53 ++ (r54 ++ (r55 ++ (r56 ++ (r57 ++ (r58 ++ (r59 ++ (r60 ++ (r61 ++ (r62 ++ (r63 ++ (r64 ++ (r65 ++ (r66 ++ (r67 ++ (r68 ++ (r69 ++ (r70 ++ (r71 ++ (r72 ++ (r73 ++ (r74 ++ (r75 ++ (r76 ++ (r77 ++ (r78 ++ (r79 ++ (r80 ++ (r81 ++ (r82 ++ (r83 ++ (r84 ++ (r85 ++ (r86 ++ (r87 ++ (r88 ++ (r89 ++ (r90 ++ (r91 ++ (r92 ++ (r93 ++ (r94 ++ (r95 ++ (r96 ++ (r97 ++ (r98 ++ (r99 ++ (r100 ++ (r101 ++ (r102 ++ (r103 ++ (r104 ++ (r105 ++ (r106 ++ (r107 ++ (r108 ++ (r109 ++ (r110 ++ (r111 ++ (r112 ++ (r113 ++ (r114 ++ (r115 ++ (r116 ++ (r117 ++ (r118 ++ (r119 ++ (r120 ++ (r121 ++ (r122 ++ (r123 ++ (r124 ++ (r125 ++ (r126 ++ (r127 ++ (r128 ++ (r129 ++ (r130 ++ (r131 ++ (r132 ++ (r133 ++ (r134 ++ (r135 ++ (r136 ++ (r137 ++ (r138 ++ (r139 ++ (r140 ++ (r141 ++ (r142 ++ (r143 ++ (r144 ++ (r145 ++ (r146 ++ (r147 ++ (r148 ++ (r149 ++ (r150 ++ (r151 ++ (r152 ++ (r153 ++ (r154 ++ (r155 ++ (r156 ++ (r157 ++ (r158 ++ (r159 ++ (r160 ++ (r161 ++ (r162))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem seedStart : Forced ([1]) (Y.drop 1 ++ (gHead++[2])) := by
 have h : certBlock ([1] : List ℕ).reverse rs := by decide
 have e:=block_sound h
 rw [List.reverse_reverse,show rs.map List.length=(Y.drop 1 ++ (gHead++[2])) by decide] at e;exact e
end ForcedSeedJoin

namespace ForceLevel
open UnitedLeft (B Z big big_step ruler center liftLast Forced actualD forced45 raised_double force_pad force_cat ends_decompose ends_twice force_ruler)
open DecodeRev (enc)
open EndpointD (D)
open DecodeRev (dpos)
open DecodeCut (enc_app)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem endsEnc (l : List ℕ) (h : EndsSq l) : EndsSq (enc l) := by
 obtain ⟨p,t,ne,ht⟩:=ends_decompose h;rw [ht,enc_app,enc_app];apply ends_twice
 cases t with
 | nil => contradiction
 | cons m ms =>
   intro he;have e:=congrArg List.length he;change (D m++enc ms).length=0 at e;rw [List.length_append] at e;have := dpos m;omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem forceLevel (l : List ℕ) (n : ℕ) (ok : ∀ b<n, EndsSq (l++[b])) (base : Forced Z (big B 0)) : Forced (enc l++Z) (big B n) := by
 induction n with
 | zero => exact force_pad base _
 | succ n ih =>
   have old:=ih (fun b hb => ok b (by omega))
   have es:=endsEnc _ (ok n (by omega));rw [enc_app] at es
   have raise:=raised_double old (by simpa [enc,D,List.append_assoc] using es)
   have idB : B=actualD++[2,0,1,0,3] := by rfl
   have f:=forced45 n;change Forced (liftLast (big (actualD++[2,0,1,0,3]) n)) _ at f;rw [←idB] at f
   rw [big_step];simp only [List.append_assoc];apply force_cat.mpr
   exact ⟨raise,by simpa only [List.append_assoc] using force_pad f (enc l++Z)⟩
end ForceLevel

namespace ForceSequence
open UnitedLeft (B Z big ruler Forced force_pad force_cat force_ruler)
open ForceLevel (forceLevel)
open DecodeRev (enc)
open DecodeCut (enc_app)
open EndpointD (D)
def extra (r : List ℕ) := r.flatMap (fun n => big B n++Z)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem forceSequence (l r : List ℕ) (source : Forced l r)
 (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced (enc l++Z) (extra r) := by
 induction r generalizing l with
 | nil => trivial
 | cons n r ih =>
   change Forced (enc l++Z) ((big B n++Z)++extra r)
   apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨forceLevel l n source.1 base,by simpa only [List.append_assoc] using force_pad (zero n) (enc l)⟩
   · have h:=ih (l++[n]) source.2
     simpa [enc_app,enc,D,List.append_assoc] using h
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem forceRulerChain (k : ℕ) (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced Z (extra (ruler k)) := forceSequence [] _ (force_ruler k) base zero
end ForceSequence

namespace ForceTail
open UnitedLeft (gHead Z B big Forced certBlock block_sound)

def r0 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r1 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[]]
def r2 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[]]
def r3 : List (List ℕ) := [[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r4 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r5 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r6 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r7 : List (List ℕ) := [[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[]]
def r8 : List (List ℕ) := [[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2]]
def r9 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1]]
def r10 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[]]
def r11 : List (List ℕ) := [[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[]]
def r12 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r13 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2]]
def r14 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1]]
def r15 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r16 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[],[1,2],[]]
def r17 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r18 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1]]
def r19 : List (List ℕ) := [[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1]]
def r20 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r21 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[]]
def r22 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[]]
def r23 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[]]
def r24 : List (List ℕ) := [[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[8,1],[]]
def r25 : List (List ℕ) := [[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r26 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r27 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4],[],[1]]
def r28 : List (List ℕ) := [[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r29 : List (List ℕ) := [[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r30 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r31 : List (List ℕ) := [[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r32 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6]]
def r33 : List (List ℕ) := [[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[],[1,2],[]]
def r34 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r35 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1]]
def r36 : List (List ℕ) := [[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1]]
def r37 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r38 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[]]
def r39 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[]]
def r40 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[]]
def r41 : List (List ℕ) := [[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[],[1,2],[],[1]]
def r42 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2]]
def r43 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[]]
def r44 : List (List ℕ) := [[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[]]
def r45 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[]]
def r46 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1]]
def r47 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r48 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r49 : List (List ℕ) := [[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1,799,2],[],[1],[],[1,2,6],[],[1,4],[]]
def r50 : List (List ℕ) := [[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[]]
def r51 : List (List ℕ) := [[1],[26,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[]]
def r52 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[]]
def r53 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2]]
def r54 : List (List ℕ) := [[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r55 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1]]
def r56 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[]]
def r57 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r58 : List (List ℕ) := [[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[]]
def r59 : List (List ℕ) := [[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1]]
def r60 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13]]
def r61 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[]]
def r62 : List (List ℕ) := [[1,34],[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[]]
def r63 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[]]
def r64 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1]]
def r65 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2]]
def r66 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r67 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[]]
def r68 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[]]
def r69 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34]]
def r70 : List (List ℕ) := [[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2]]
def r71 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1]]
def r72 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[]]
def r73 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[]]
def r74 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r75 : List (List ℕ) := [[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r76 : List (List ℕ) := [[8,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,13,1],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r77 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1]]
def r78 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[],[1],[],[1,2],[4]]
def r79 : List (List ℕ) := [[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[],[1],[],[1,2,4],[]]
def r80 : List (List ℕ) := [[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[],[1,2],[],[1],[]]
def r81 : List (List ℕ) := [[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r82 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r83 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1]]
def r84 : List (List ℕ) := [[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1,13],[2,6,1],[],[1],[]]
def r85 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[]]
def r86 : List (List ℕ) := [[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34]]
def r87 : List (List ℕ) := [[],[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2]]
def r88 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1]]
def r89 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[]]
def r90 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[]]
def r91 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[]]
def r92 : List (List ℕ) := [[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,261,1],[],[1],[],[1,2]]
def r93 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1]]
def r94 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1,34],[]]
def r95 : List (List ℕ) := [[1],[],[1,2],[4],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1,13],[],[1],[],[1,2],[]]
def r96 : List (List ℕ) := [[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2],[],[1],[2,1,13],[],[1],[]]
def r97 : List (List ℕ) := [[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3],[2,34,1],[],[1],[],[1,2]]
def r98 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[8,1],[],[1,3],[2],[],[1],[2,1],[],[1],[],[1,2],[],[1],[4,1],[],[1,3,31],[],[1],[],[1,2],[],[1]]
def r99 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r100 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[26,1],[],[1,3],[2],[],[1],[2,1]]
def rs := r0 ++ (r1 ++ (r2 ++ (r3 ++ (r4 ++ (r5 ++ (r6 ++ (r7 ++ (r8 ++ (r9 ++ (r10 ++ (r11 ++ (r12 ++ (r13 ++ (r14 ++ (r15 ++ (r16 ++ (r17 ++ (r18 ++ (r19 ++ (r20 ++ (r21 ++ (r22 ++ (r23 ++ (r24 ++ (r25 ++ (r26 ++ (r27 ++ (r28 ++ (r29 ++ (r30 ++ (r31 ++ (r32 ++ (r33 ++ (r34 ++ (r35 ++ (r36 ++ (r37 ++ (r38 ++ (r39 ++ (r40 ++ (r41 ++ (r42 ++ (r43 ++ (r44 ++ (r45 ++ (r46 ++ (r47 ++ (r48 ++ (r49 ++ (r50 ++ (r51 ++ (r52 ++ (r53 ++ (r54 ++ (r55 ++ (r56 ++ (r57 ++ (r58 ++ (r59 ++ (r60 ++ (r61 ++ (r62 ++ (r63 ++ (r64 ++ (r65 ++ (r66 ++ (r67 ++ (r68 ++ (r69 ++ (r70 ++ (r71 ++ (r72 ++ (r73 ++ (r74 ++ (r75 ++ (r76 ++ (r77 ++ (r78 ++ (r79 ++ (r80 ++ (r81 ++ (r82 ++ (r83 ++ (r84 ++ (r85 ++ (r86 ++ (r87 ++ (r88 ++ (r89 ++ (r90 ++ (r91 ++ (r92 ++ (r93 ++ (r94 ++ (r95 ++ (r96 ++ (r97 ++ (r98 ++ (r99 ++ (r100))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ForceTail : Forced (gHead++[2]) (Z.drop 9) := by
 have h : certBlock (gHead++[2] : List ℕ).reverse rs := by decide
 have e:=block_sound h
 rw [List.reverse_reverse,show rs.map List.length=(Z.drop 9) by decide] at e;exact e
end ForceTail

namespace ForceBase
open UnitedLeft (gHead Z B big Forced certBlock block_sound)

def r0 : List (List ℕ) := [[],[1],[],[1,2,255],[],[1],[],[1,2],[],[1,799,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r1 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,1634,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1]]
def r2 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r3 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1]]
def r4 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r5 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1,8],[],[1],[],[1,2],[],[1,4,2]]
def r6 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r7 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r8 : List (List ℕ) := [[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r9 : List (List ℕ) := [[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2]]
def r10 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r11 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1]]
def r12 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r13 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r14 : List (List ℕ) := [[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,8,4],[],[1],[],[1,2],[],[1]]
def r15 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1]]
def r16 : List (List ℕ) := [[],[1,2,8],[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r17 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2,26],[],[1,4,12,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r18 : List (List ℕ) := [[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r19 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r20 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2]]
def r21 : List (List ℕ) := [[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1]]
def r22 : List (List ℕ) := [[],[1,2,4],[],[1,8],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1]]
def r23 : List (List ℕ) := [[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r24 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r25 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r26 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2]]
def r27 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r28 : List (List ℕ) := [[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r29 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def r30 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r31 : List (List ℕ) := [[],[1],[],[1,2,8,4],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4]]
def r32 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r33 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,522,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r34 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r35 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r36 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2]]
def r37 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r38 : List (List ℕ) := [[],[1,8],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2]]
def r39 : List (List ℕ) := [[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def r40 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r41 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r42 : List (List ℕ) := [[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r43 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r44 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r45 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1]]
def r46 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r47 : List (List ℕ) := [[],[1,2,8,4],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1]]
def r48 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r49 : List (List ℕ) := [[],[1],[],[1,2,4,510],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2],[],[1]]
def r50 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r51 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,26,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r52 : List (List ℕ) := [[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r53 : List (List ℕ) := [[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2]]
def r54 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r55 : List (List ℕ) := [[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1,8],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r56 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r57 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r58 : List (List ℕ) := [[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1]]
def r59 : List (List ℕ) := [[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1]]
def r60 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r61 : List (List ℕ) := [[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r62 : List (List ℕ) := [[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r63 : List (List ℕ) := [[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4]]
def r64 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,8,4],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r65 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8]]
def r66 : List (List ℕ) := [[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2]]
def r67 : List (List ℕ) := [[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2,26],[],[1,4,12,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r68 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r69 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r70 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2]]
def r71 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r72 : List (List ℕ) := [[],[1,8],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2]]
def r73 : List (List ℕ) := [[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def r74 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r75 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r76 : List (List ℕ) := [[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r77 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r78 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r79 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1]]
def r80 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1]]
def r81 : List (List ℕ) := [[],[1,2,8,4],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1]]
def r82 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r83 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,522,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def r84 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r85 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2]]
def r86 : List (List ℕ) := [[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1]]
def r87 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2,68],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1,8]]
def r88 : List (List ℕ) := [[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2]]
def r89 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1]]
def r90 : List (List ℕ) := [[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1],[],[1,2,4]]
def r91 : List (List ℕ) := [[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2,26],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1]]
def r92 : List (List ℕ) := [[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2]]
def r93 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6],[],[1,4,68,2],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def r94 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1,16,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r95 : List (List ℕ) := [[],[1,2,4],[],[1],[],[1,2],[],[1,8,2],[],[1],[],[1,2,6,62],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2]]
def r96 : List (List ℕ) := [[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2],[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,8,4]]
def r97 : List (List ℕ) := [[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2,16,4],[],[1],[],[1,2]]
def r98 : List (List ℕ) := [[],[1],[],[1,2,4,12],[],[1],[],[1,2,8],[],[1],[],[1,2],[],[1,52,2],[],[1],[],[1,2,6],[],[1,4],[],[1],[],[1,2],[],[1,4,2],[],[1],[],[1,2],[],[1]]
def r99 : List (List ℕ) := [[],[1,2,4,510],[],[1],[],[1,2],[],[1],[],[1,2,4],[],[1],[],[1,2],[],[1],[],[1,2,4,8]]
def rs := r0 ++ (r1 ++ (r2 ++ (r3 ++ (r4 ++ (r5 ++ (r6 ++ (r7 ++ (r8 ++ (r9 ++ (r10 ++ (r11 ++ (r12 ++ (r13 ++ (r14 ++ (r15 ++ (r16 ++ (r17 ++ (r18 ++ (r19 ++ (r20 ++ (r21 ++ (r22 ++ (r23 ++ (r24 ++ (r25 ++ (r26 ++ (r27 ++ (r28 ++ (r29 ++ (r30 ++ (r31 ++ (r32 ++ (r33 ++ (r34 ++ (r35 ++ (r36 ++ (r37 ++ (r38 ++ (r39 ++ (r40 ++ (r41 ++ (r42 ++ (r43 ++ (r44 ++ (r45 ++ (r46 ++ (r47 ++ (r48 ++ (r49 ++ (r50 ++ (r51 ++ (r52 ++ (r53 ++ (r54 ++ (r55 ++ (r56 ++ (r57 ++ (r58 ++ (r59 ++ (r60 ++ (r61 ++ (r62 ++ (r63 ++ (r64 ++ (r65 ++ (r66 ++ (r67 ++ (r68 ++ (r69 ++ (r70 ++ (r71 ++ (r72 ++ (r73 ++ (r74 ++ (r75 ++ (r76 ++ (r77 ++ (r78 ++ (r79 ++ (r80 ++ (r81 ++ (r82 ++ (r83 ++ (r84 ++ (r85 ++ (r86 ++ (r87 ++ (r88 ++ (r89 ++ (r90 ++ (r91 ++ (r92 ++ (r93 ++ (r94 ++ (r95 ++ (r96 ++ (r97 ++ (r98 ++ (r99)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ForceBase : Forced (Z) (big B 0) := by
 have h : certBlock (Z : List ℕ).reverse rs := by decide
 have e:=block_sound h
 rw [List.reverse_reverse,show rs.map List.length=(big B 0) by decide] at e;exact e
end ForceBase

namespace ForceNine
open UnitedLeft (gHead Z B big Forced certBlock block_sound)

def r0 : List (List ℕ) := [[],[1],[],[1,2],[],[1,16,2],[],[1],[1598,1]]
def rs := r0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ForceNine : Forced (Z++big B 0) (gHead++[2]) := by
 have h : certBlock (Z++big B 0 : List ℕ).reverse rs := by decide
 have e:=block_sound h
 rw [List.reverse_reverse,show rs.map List.length=(gHead++[2]) by decide] at e;exact e
end ForceNine

namespace CofinalCoverage
open UnitedLeft (NoSq Forced greedy_steps scan scan_good scan_of_prefix of_good)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem prefix_time (init : List ℕ) (a d : ℕ) : word init a <+: word init (a+d) := by
 induction d with
 | zero => exact ⟨[],by simp⟩
 | succ d ih => exact ih.trans (List.prefix_append ..)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cofinal_coverage (m : ℕ)
 (blocks : ∀ t, ∃ v : List ℕ, t ≤ m+v.length ∧ Forced (word [1] m) v ∧
    NoSq (word [1] m ++ v) ∧ scan 0 (word [1] m ++ v)) :
 ∀ k : ℕ, 2<k → ∀ i, s [k,1] (i+1)=s [1] i := by
 apply of_good;intro k hk t
 obtain ⟨v,ht,hf,hs,hscan⟩ := blocks t
 have h:=prefix_time [1] t (m+v.length-t)
 rw [show t+(m+v.length-t)=m+v.length by omega,greedy_steps m v hf hs] at h
 exact scan_good (scan_of_prefix h hscan) hk
end CofinalCoverage

namespace CompleteRoot
open UnitedLeft (Z Q B big actualD gHead gBlocked force_pad force_cat Forced scan scan_cat scan_pairs ruler ruler_double lift_len38)
open Seeded (Y seeded)
open ForcedSeedJoin (seedStart)
open ChainLoc (chain)
open ForceSequence (extra forceRulerChain)
open ForceNine (ForceNine)
open ForceBase (ForceBase)
open ForceTail (ForceTail)
open CofinalCoverage (cofinal_coverage)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem zcut : (gHead++[2])++Z.drop 9 = Z := by
 change Z.take 9 ++ Z.drop 9 = Z;exact List.take_append_drop ..
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem zeroAppend (n : ℕ) : Forced (Z++big B n) Z := by
 have h : Forced (Z++big B n) (gHead++[2]) := by
  cases n with
  | zero => exact ForceNine
  | succ m => have e : B=actualD++[2,0,1,0,3] := rfl
              rw [e];exact gBlocked actualD m (Q++[1])
 conv_rhs => rw [←zcut]
 exact force_cat.mpr ⟨h,force_pad ForceTail _⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainExtra (ns : List ℕ) : chain ns=Z++extra ns := by
 induction ns with
 | nil => simp [chain,extra]
 | cons n ns ih => simp [chain,extra,ih,List.append_assoc]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem scanZ (q : ℕ) : scan q Z := by change (!(decide (2<q) && false)) && scan 0 (Z.drop 1) = true;simp;decide
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem chainScan (q) (ns : List ℕ) : scan q (chain ns) := by
 induction ns generalizing q with
 | nil => exact scanZ q
 | cons n ns ih => exact scan_cat (scanZ q) (fun p => scan_cat (scan_pairs p _) ih)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem rulerLen (k : ℕ) : k+1 ≤ (ruler k).length := by
 induction k with
 | zero => decide
 | succ k ih => rw [ruler_double,List.length_append,lift_len38];omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem extraLen (ns : List ℕ) : ns.length ≤ (extra ns).length := by
 induction ns with
 | nil => decide
 | cons n ns ih => change ns.length+1 ≤ ((big B n ++ Z) ++ extra ns).length
                   simp only [List.length_append];have hz : Z.length=3226 := by decide
                   omega
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem completeRoot : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
 apply cofinal_coverage 0;intro t
 let a:=Y.drop 1
 let b:=Z.drop 9
 let g:=gHead++[2]
 let e:=extra (ruler t)
 have ya : [1]++a = Y := by change Y.take 1 ++ Y.drop 1 = Y;exact List.take_append_drop ..
 have zg : g++b=Z := zcut
 have shape : [1] ++ (((a++g)++b)++e) = Y++chain (ruler t) := by
   rw [chainExtra];simp only [List.append_assoc] at ya zg ⊢;rw [←zg,←ya];simp only [List.append_assoc];rfl
 refine ⟨((a++g)++b)++e,?_,?_,?_,?_⟩
 · have h:=extraLen (ruler t);have hh:=rulerLen t;simp only [List.length_append,Nat.zero_add];change _ ≤ _+ (extra (ruler t)).length;omega
 · change Forced [1] _;apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨seedStart,by
       change Forced ([1] ++ (a ++ g)) b
       rw [←List.append_assoc];exact force_pad ForceTail ([1]++a)⟩
   · have f:=force_pad (forceRulerChain t ForceBase zeroAppend) Y
     have eq : [1]++((a++g)++b)=Y++Z := by rw [←ya,←zg];simp only [List.append_assoc]
     rw [eq];exact f
 · change _;rw [show word [1] 0=[1] by rfl,shape];exact seeded t
 · rw [show word [1] 0=[1] by rfl,shape];exact scan_cat (by decide : scan 0 Y) (fun p => chainScan p _)
end CompleteRoot
end OMA.S_oeis_a356677
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356677.main := OMA.S_oeis_a356677.CompleteRoot.completeRoot
