import OMAStatements.S_oeis_a306346

-- Credit: @RoaringRagnar
open OMA.S_oeis_a306346
namespace RunBounds
abbrev Word := List ℕ

theorem runs_rev (w : Word) : runs w.reverse = (runs w).reverse := by
  let g := w.splitBy (· == ·)
  have hh := (List.splitBy_eq_iff (r:=fun (a b : ℕ) => a==b) (m:=w) (l:=g)).mp rfl
  have eq : w.reverse.splitBy (· == ·) = (g.map List.reverse).reverse := by
    apply List.splitBy_eq_iff.mpr
    refine ⟨?_,?_,?_,?_⟩
    · rw [hh.1,List.reverse_flatten]
    · simpa using hh.2.1
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      apply List.isChain_reverse.mpr
      exact (hh.2.2.1 u hu).imp (by intro a b h; simpa only [beq_iff_eq] using (eq_of_beq h).symm)
    · apply List.isChain_reverse.mpr
      apply (List.isChain_map _).mpr
      apply hh.2.2.2.imp
      intro a b hab
      obtain ⟨ha,hb,h⟩ := hab
      refine ⟨by simpa using hb,by simpa using ha,?_⟩
      simp only [List.getLast_reverse,List.head_reverse,beq_eq_false_iff_ne] at *
      exact Ne.symm h
  unfold runs
  rw [eq]
  simp [g,List.map_reverse,List.map_map,Function.comp_def]

theorem cut (x y : Word) (sep : ∀ a ∈ x.getLast?, ∀ b ∈ y.head?, a ≠ b) :
    runs (x++y)=runs x++runs y := by
  unfold runs
  rw [List.splitBy_append, List.map_append]
  exact fun a ha b hb => by simpa using sep a ha b hb

def pack (l : Word) : Word := l.flatMap fun x => [x,1]
@[simp] theorem pack_append (x y : Word) : pack (x++y)=pack x++pack y := by simp [pack]
@[simp] theorem pack_cons (x : ℕ) (y : Word) : pack (x::y)=x::1::pack y := rfl

theorem pack_rev (w : Word) : (pack w).reverse++[1]=1::pack w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [pack_cons,List.reverse_cons,List.append_assoc]
    simpa [List.append_assoc,pack] using congrArg (· ++ [a,1]) ih

def Good (a : Word) := a.all (fun x => ([1,3,5,7] : Word).contains x) = true
instance (a : Word) : Decidable (Good a) := by unfold Good; infer_instance
theorem good_append {a b : Word} : Good (a++b) ↔ Good a ∧ Good b := by
  simp [Good]
theorem good_rev {a : Word} : Good a.reverse ↔ Good a := by simp [Good]

theorem cut_at {x y : Word} {a b : ℕ} (hx : x.getLast?=some a) (hy : y.head?=some b) (sep : a≠b) :
    runs (x++y)=runs x++runs y := cut _ _ (by simpa [hx,hy] using sep)

def ones (n : ℕ) : Word := List.replicate n 1

/-- Three successive run transforms. Only the six ones at the join coalesce
with the final one of the preceding row. Tracking the next two transforms
turns the third transform back into the original growth rule. -/
theorem triple {p q c t : Word}
    (hp : p.getLast?=some 3) (hq : q.head?=some 3)
    (hc : c.getLast?=some 1) (ht : t.getLast?=some 1)
    (a : runs (p++[1])=q.reverse++ones 6)
    (b : runs (q.reverse++ones 6)=c++[6])
    (d : runs (c++[6])=t) :
    let v := q.reverse++ones 5++[7]++c.reverse
    let w := c++[5]++t.reverse
    runs (p++ones 7++q)=v ∧ runs v=w ∧ runs w=grow t := by
  have hqr : q.reverse.getLast?=some 3 := by simpa using hq
  have hcr : c.reverse.head?=some 1 := by simpa using hc
  have htr : t.reverse.head?=some 1 := by simpa using ht
  rw [cut_at hp (show [1].head?=some 1 by rfl) (by decide)] at a
  rw [show ones 6=ones 5++[1] by decide, ← List.append_assoc] at a
  change runs p ++ [1]=(q.reverse++ones 5)++[1] at a
  have rp := List.append_cancel_right a
  rw [cut_at hqr (show (ones 6).head?=some 1 by rfl) (by decide)] at b
  change runs q.reverse ++ [6]=c++[6] at b
  have rq := List.append_cancel_right b
  have rq' : runs q=c.reverse := by rw [← rq,runs_rev,List.reverse_reverse]
  rw [cut_at hc (show [6].head?=some 6 by rfl) (by decide)] at d
  change runs c++[1]=t at d
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [cut_at (show (p++ones 7).getLast?=some 1 by simp [List.getLast?_append,ones]) hq (by decide),
      cut_at hp (show (ones 7).head?=some 1 by rfl) (by decide),rp,rq']
    rfl
  · rw [cut_at (show (q.reverse++ones 5++[7]).getLast?=some 7 by simp) hcr (by decide),
      cut_at (show (q.reverse++ones 5).getLast?=some 1 by simp [List.getLast?_append,ones])
        (show [7].head?=some 7 by rfl) (by decide),
      cut_at hqr (show (ones 5).head?=some 1 by rfl) (by decide),rq,runs_rev,← d]
    change c++[5]++[1]++(runs c).reverse=c++[5]++(runs c++[1]).reverse
    simp [List.append_assoc]
  · rw [cut_at (show (c++[5]).getLast?=some 5 by simp) htr (by decide),
      cut_at hc (show [5].head?=some 5 by rfl) (by decide),runs_rev]
    change (runs c++[1])++(runs t).reverse=grow t
    rw [d]; rfl

def U (z : ℕ) (a : Word) := pack (z :: (a++[3]))
def B (b : Word) := pack ([1,1,1,3]++b++[3])
def C (c : Word) := pack ([1,1,1,3]++c)
def A (n : ℕ) := row 0 n
def mark (z : ℕ) (w : Word) := z :: w.tail

theorem mark_U (x z : ℕ) (a : Word) : mark z (U x a)=U z a := rfl

theorem mark_runs (a : Word) {z : ℕ} (hz : z≠1) : runs (U z a)=runs (U 0 a) := by
  change runs ([z]++(1::pack (a++[3])))=runs ([0]++(1::pack (a++[3])))
  rw [cut_at (show [z].getLast?=some z by rfl) (show (1::pack (a++[3])).head?=some 1 by rfl) hz,
    cut_at (show [0].getLast?=some 0 by rfl) (show (1::pack (a++[3])).head?=some 1 by rfl) (by decide)]
  rfl

/-- The weights in each packed word belong to {1,3,5,7}. Packing follows
each weight with a single 1. The three word shapes fix the symbols at the
joins where runs merge. The third transform lags the original by four rows. -/
def Invariant (n : ℕ) : Prop := ∃ a b c : Word,
    A n=U 0 a ∧ runs (A n)=(B b).reverse ∧ runs (runs (A n))=C c++[6] ∧
    runs (runs (runs (A n)))=mark 6 (A (n-4)) ∧ Good a ∧ Good b ∧ Good c

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem initial (n : ℕ) (hn : 7≤n) (hm : n≤11) : Invariant n := by
  interval_cases n
  · exact ⟨[1,3,1,3,1,3,3,1,1,3,3,3,1,1,1,5,1,3,3],[7,1,1,5,1,3,3],[5,1],by decide⟩
  · exact ⟨[1,3,1,3,1,3,3,1,1,3,3,3,1,1,1,5,1,3,3,3,1,1,1,3,7,1,1,5,1,3,3],[5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1],by decide⟩
  · exact ⟨[1,3,1,3,1,3,3,1,1,3,3,3,1,1,1,5,1,3,3,3,1,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,5,3,1,3,1],by decide⟩
  · exact ⟨[1,3,1,3,1,3,3,1,1,3,3,3,1,1,1,5,1,3,3,3,1,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,5,3,1,3,1,7,1,1,3,5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,5,3,1,3,1,5,3,3,1,3,1,3,1],by decide⟩
  · exact ⟨[1,3,1,3,1,3,3,1,1,3,3,3,1,1,1,5,1,3,3,3,1,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3,3,1,1,1,3,5,1,5,3,1,5,3,1,3,1,7,1,1,3,5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,5,3,1,3,1,5,3,3,1,3,1,3,1,7,1,1,3,5,1,5,3,1,5,3,1,3,1,7,1,1,3,5,1,5,3,1,7,1,1,3,5,1,7,1,1,3,7,1,1,5,1,3,3],[5,1,5,3,1,5,3,1,3,1,5,3,3,1,3,1,3,1,5,3,3,3,1,1,3,3,1,3,1,3,1],by decide⟩

theorem inductive_step {n : ℕ} (hn : 11≤n) (now : Invariant n) (old : Invariant (n-4)) :
    Invariant (n+1) := by
  obtain ⟨a,b,c,hA,hV,hW,hT,ga,gb,gc⟩ := now
  obtain ⟨e,_,_,hE,_,_,_,ge,_,_⟩ := old
  let p := pack (0::a)++[3]
  let q := pack (3::(b++[3]))
  let t := U 6 e
  have ap : A n=p++[1] := by
    rw [hA]; simp [U,p,List.append_assoc,pack]
  have bq : B b=ones 6++q := by rfl
  have vq : runs (A n)=q.reverse++ones 6 := by rw [hV,bq,List.reverse_append]; rfl
  have ht : runs (runs (runs (A n)))=t := by rw [hT,hE]; rfl
  have ct : (C c).getLast?=some 1 := by
    cases c using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x _ =>
      rw [show C (xs++[x])=C xs++[x,1] by simp [C,pack]]
      simp only [List.getLast?_append]; rfl
  have et : t.getLast?=some 1 := by
    rw [show t=pack (6::e)++[3,1] by simp [t,U,pack]]
    simp only [List.getLast?_append]; rfl
  have tri := triple (p:=p) (q:=q) (c:=C c) (t:=t)
    (by change (pack (0::a)++[3]).getLast?=some 3; simp only [List.getLast?_append]; rfl) (by rfl) ct et (ap ▸ vq)
    (by rw [← vq,hW]) (by rw [← hW,ht])
  dsimp only at tri
  let aa := a++[3,1,1,1,3]++b
  let bb := c++[7,1,1,3]++b
  let cc := c++[5]++(e++[3]).reverse
  have growA : A (n+1)=A n++B b := by change grow (A n)=_; rw [grow,hV,List.reverse_reverse]
  have glued : A (n+1)=p++ones 7++q := by
    rw [growA,ap,bq]; simp only [List.append_assoc]; rfl
  have va : A (n+1)=U 0 aa := by rw [growA,hA]; simp [U,B,aa,pack,List.append_assoc]
  have vb : q.reverse++ones 5++[7]++(C c).reverse=(B bb).reverse := by
    apply List.reverse_inj.mp
    simp [bb,B,C,q,ones,pack,List.append_assoc]
  have wc : C c++[5]++t.reverse=C cc++[6] := by
    have h := pack_rev (e++[3])
    change C c++[5]++(6::1::pack (e++[3])).reverse=C cc++[6]
    rw [List.reverse_cons,List.reverse_cons,h]
    simp [cc,C,List.append_assoc,pack]
  have tt : grow t=mark 6 (A (n+1-4)) := by
    rw [show n+1-4=(n-4)+1 by omega]
    change grow t=mark 6 (grow (A (n-4)))
    rw [hE]; unfold grow
    rw [show t=U 6 e by rfl,mark_runs e (by decide : 6≠1)]
    rfl
  obtain ⟨h1,h2,h3⟩ := tri
  rw [← glued,vb] at h1
  rw [vb,← h1,wc] at h2
  rw [wc,← h2,tt] at h3
  refine ⟨aa,bb,cc,va,h1,h2,h3,?_,?_,?_⟩
  · simp only [aa,good_append,ga,gb,and_true,true_and]; decide
  · simp only [bb,good_append,gc,gb,and_true,true_and]; decide
  · simp only [cc,good_append,good_rev,gc,ge,true_and]; decide

theorem invariant (n : ℕ) (hn : 7≤n) : Invariant n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤11
    · exact initial n hn small
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact inductive_step (by omega) (ih k (by omega) (by omega)) (ih (k-4) (by omega) (by omega))

def bounded (w : Word) := w.all (fun x => decide (x≤7))=true
instance (w : Word) : Decidable (bounded w) := by unfold bounded; infer_instance

theorem good_mem {a : Word} (g : Good a) {x : ℕ} (hx : x∈a) :
    x=1 ∨ x=3 ∨ x=5 ∨ x=7 := by
  have hh := List.all_eq_true.mp g x hx
  simpa using hh

theorem U_bound (a : Word) (g : Good a) (z : ℕ) (hz : z≤7) : bounded (U z a) := by
  apply List.all_eq_true.mpr
  intro x hx
  simp [U,pack] at hx
  rcases hx with h | h | h | h | h
  all_goals first | subst x; simp [hz] | skip
  all_goals obtain ⟨y,hy,hxy⟩ := h
  all_goals rcases hxy with h | h <;> subst x
  all_goals first | decide | have := good_mem g hy; simp; omega

theorem packed_position (l : Word) (g : Good l) (i x : ℕ) (hx : (pack l)[i]?=some x) :
    Odd x ∧ (x≠1 → Even i) := by
  induction l generalizing i with
  | nil => simp [pack] at hx
  | cons d ds ih =>
    have hd := good_mem g (List.mem_cons_self : d∈d::ds)
    have gt : Good ds := by simpa [Good] using (Bool.and_eq_true_iff.mp g).2
    cases i with
    | zero =>
      have eq : d=x := by simpa using hx
      subst x
      rcases hd with h | h | h | h <;> subst d <;> decide
    | succ i =>
      cases i with
      | zero =>
        have eq : 1=x := by simpa using hx
        subst x; decide
      | succ i =>
        have h := ih gt i (by simpa using hx)
        exact ⟨h.1, fun hne => by obtain ⟨k,hk⟩ := h.2 hne; exact ⟨k+1,by omega⟩⟩

def positional (w : Word) := ∀ i : Fin w.length,
  (0 < i.val → Odd w[i.val]) ∧ (w[i.val]=3 ∨ w[i.val]=5 ∨ w[i.val]=7 → Even i.val)
instance (w : Word) : Decidable (positional w) := by unfold positional; infer_instance

theorem zero_rows (n : ℕ) : bounded (A n) ∧ positional (A n) := by
  by_cases hn : 7≤n
  · obtain ⟨a,b,c,hA,_,_,_,ga,_,_⟩ := invariant n hn
    rw [hA]
    refine ⟨U_bound _ ga 0 (by decide),?_⟩
    intro ⟨i,hi⟩
    let w := U 0 a
    let x := w[i]'hi
    have hx : w[i]?=some x := List.getElem?_eq_getElem hi
    change (0 < i → Odd x) ∧ (x=3 ∨ x=5 ∨ x=7 → Even i)
    have g : Good (a++[3]) := good_append.mpr ⟨ga,by decide⟩
    cases i with
    | zero => change (0<0 → Odd 0) ∧ (_ → Even 0); exact ⟨by omega,fun _ => by decide⟩
    | succ i =>
      cases i with
      | zero => change (0<1 → Odd 1) ∧ (1=3 ∨ 1=5 ∨ 1=7 → Even 1); decide
      | succ i =>
        have hp := packed_position _ g i x (by simpa [w,U] using hx)
        exact ⟨fun _ => hp.1, fun h => by obtain ⟨k,hk⟩ := hp.2 (by omega); exact ⟨k+1,by omega⟩⟩
  · interval_cases n <;> decide

/-- For the alternate seed the first run transform is just the preceding
zero-seed row with its initial marker changed to 2. -/
def alt (n : ℕ) := bounded (row 1 n) ∧ (row 1 n).getLast?=some 2 ∧
    runs (row 1 n)=mark 2 (A (n-1))
instance (n : ℕ) : Decidable (alt n) := by unfold alt; infer_instance

theorem alternate (n : ℕ) (hn : 8≤n) : alt n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨bh,tail,rr⟩ := ih
    obtain ⟨e,_,_,eA,_,_,_,ge,_,_⟩ := invariant (n-1) (by omega)
    rw [eA,mark_U] at rr
    have et : (U 2 e).getLast?=some 1 := by
      rw [show U 2 e=pack (2::e)++[3,1] by simp [U,pack]]
      simp only [List.getLast?_append]; rfl
    have eq : row 1 (n+1)=row 1 n++(U 2 e).reverse := by rw [row,grow,rr]
    unfold alt; rw [eq]
    refine ⟨?_,?_,?_⟩
    · simpa [bounded,bh,List.all_append] using
        (show bounded (row 1 n) ∧ bounded (U 2 e) from ⟨bh,U_bound _ ge 2 (by decide)⟩)
    · rw [List.getLast?_append,List.getLast?_reverse]; rfl
    · rw [cut_at tail (by simpa using et : (U 2 e).reverse.head?=some 1) (by decide),rr,runs_rev,
        mark_runs e (by decide : 2≠1)]
      rw [show n+1-1=(n-1)+1 by omega]
      change _=mark 2 (grow (A (n-1)))
      rw [eA]; rfl

end RunBounds

theorem OMA.solution : type_of% @OMA.S_oeis_a306346.main := by
  refine ⟨?_,?_,?_⟩
  · intro n x hx
    exact of_decide_eq_true (List.all_eq_true.mp (RunBounds.zero_rows n).1 x hx)
  · intro n i x hx
    obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp hx
    subst x
    exact (RunBounds.zero_rows n).2 ⟨i,hi⟩
  · intro n x hx
    have bound : RunBounds.bounded (row 1 n) := by
      by_cases h : 8≤n
      · exact (RunBounds.alternate n h).1
      · interval_cases n <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp bound x hx)
