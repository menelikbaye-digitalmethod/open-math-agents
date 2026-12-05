import OMAStatements.S_arxiv_2606_16828

/-!
In CRIM, a partition is read from a binary Ferrers boundary. The moves
that preserve length parity remove eligible run pairs from the ends.
Their remaining number gives the losing positions of even length.

Source: https://arxiv.org/abs/2606.16828, Conjecture 1.
-/

namespace OMA.S_arxiv_2606_16828.WordGame

open List

def q116 (w : List Bool) : Prop := w = [] ∨ ∃ mid : List Bool, w = false :: (mid ++ [true])

def trim (w : List Bool) : List Bool := ((w.dropWhile id).reverse.dropWhile (fun b => !b)).reverse

def delete (w : List Bool) (i : ℕ) : List Bool := trim (w.eraseIdx i)

abbrev Runs := List (ℕ × ℕ)
def Pos (l : Runs) : Prop := ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2
def q100 (p : ℕ × ℕ) : List Bool := replicate p.1 false ++ replicate p.2 true
def word (l : Runs) : List Bool := l.flatMap q100

lemma q78 {l r : Runs} : Pos (l ++ r) ↔ Pos l ∧ Pos r := by
  simp only [Pos, List.mem_append, or_imp, forall_and]
  tauto

lemma q101 {l : Runs} {p : ℕ × ℕ} : Pos (p :: l) ↔ (0 < p.1 ∧ 0 < p.2) ∧ Pos l := by
  simp only [Pos, List.mem_cons, or_imp, forall_and, forall_eq]
  tauto

lemma q68 (l r : Runs) : word (l ++ r) = word l ++ word r := by
  simp [word]

lemma q87 (p : ℕ × ℕ) (l : Runs) : word (p :: l) = q100 p ++ word l := rfl

lemma q102 : word [] = [] := rfl

lemma q11 (l : Runs) (hp : Pos l) (hn : l ≠ []) :
    ∃ tail : List Bool, word l = false :: tail := by
  obtain ⟨⟨a,b⟩,r,rfl⟩ := List.exists_cons_of_ne_nil hn
  have ha : 0 < a := (hp (a,b) (by simp)).1
  cases a with
  | zero => omega
  | succ a => exact ⟨_, rfl⟩

lemma q39 (l : Runs) (hp : Pos l) (hn : l ≠ []) :
    ∃ pre : List Bool, word l = pre ++ [true] := by
  induction l using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton l p _ =>
      obtain ⟨a,b⟩ := p
      have hb : 0 < b := (hp (a,b) (by simp)).2
      cases b with
      | zero => omega
      | succ b =>
        refine ⟨word l ++ replicate a false ++ replicate b true, ?_⟩
        simp only [q68,q87,q102,q100,List.append_nil,
          List.replicate_add,List.append_assoc]
        rfl

lemma q79 (l : Runs) (hp : Pos l) : q116 (word l) := by
  by_cases hn : l = []
  · simp [q116, hn, q102]
  · obtain ⟨tail, ht⟩ := q11 l hp hn
    obtain ⟨pre, hp'⟩ := q39 l hp hn
    cases pre with
    | nil => simp [ht] at hp'
    | cons a mid =>
      have h := ht.symm.trans hp'
      have hm := List.cons.inj h
      exact Or.inr ⟨mid, ht.trans (congrArg (List.cons false) hm.2)⟩

lemma q7 (b a : ℕ) (l : Runs) (hl : Pos l) :
    trim (replicate b true ++ word l ++ replicate a false) = word l := by
  have hlead : (replicate b true ++ (word l ++ replicate a false)).dropWhile id =
      (word l ++ replicate a false).dropWhile id := by
    apply List.dropWhile_append_of_pos
    simp
  unfold trim
  rw [List.append_assoc, hlead]
  by_cases hn : l = []
  · subst l
    simp [q102]
  · obtain ⟨tail, htail⟩ := q11 l hl hn
    obtain ⟨pre, hpre⟩ := q39 l hl hn
    have hdr : (word l ++ replicate a false).dropWhile id = word l ++ replicate a false := by
      simp [htail]
    rw [hdr, List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
    simp [hpre]

lemma parse (w : List Bool) : ∃ b l a, Pos l ∧ w = replicate b true ++ word l ++ replicate a false := by
  induction w with
  | nil => exact ⟨0, [], 0, by simp [Pos], rfl⟩
  | cons x w ih =>
    obtain ⟨b,l,a,hl,rfl⟩ := ih
    cases x with
    | true => exact ⟨b+1,l,a,hl, by simp [List.replicate_succ]⟩
    | false =>
      cases b with
      | succ b =>
        refine ⟨0,(1,b+1)::l,a,q101.mpr ⟨by simp,hl⟩,?_⟩
        simp [q87, q100, List.append_assoc, List.replicate_succ]
      | zero =>
        cases l with
        | nil => exact ⟨0,[],a+1,hl, by simp [q102, List.replicate_succ]⟩
        | cons p l =>
          obtain ⟨c,d⟩ := p
          obtain ⟨hp,ht⟩ := q101.mp hl
          refine ⟨0,(c+1,d)::l,a,q101.mpr ⟨⟨by simp,hp.2⟩,ht⟩,?_⟩
          simp [q87, q100, List.replicate_succ]

lemma trim_valid (w : List Bool) : q116 (trim w) := by
  obtain ⟨b,l,a,hl,rfl⟩ := parse w
  rw [q7 b a l hl]
  exact q79 l hl

lemma q49 {w : List Bool} (hw : q116 w) : trim w = w := by
  rcases hw with rfl | ⟨mid,rfl⟩
  · rfl
  · simp [trim]

lemma q69 {w : List Bool} (hw : q116 w) : ∃ l, Pos l ∧ w = word l := by
  obtain ⟨b,l,a,hl,he⟩ := parse w
  have ht := q49 hw
  refine ⟨l,hl,?_⟩
  rw [he, q7] at ht
  · exact he.trans ht.symm
  · exact hl

def q103 (w : List Bool) : List Bool := w.reverse.map (fun b => !b)
def q104 (l : Runs) : Runs := l.reverse.map Prod.swap

lemma q50 (w : List Bool) : q103 (q103 w) = w := by
  simp [q103, List.map_reverse, List.map_map, Function.comp_def]

lemma q51 (l : Runs) : q104 (q104 l) = l := by
  simp [q104, List.map_reverse, List.map_map, Function.comp_def]

lemma q62 {l : Runs} (hl : Pos l) : Pos (q104 l) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (and_comm.mp (hl q (List.mem_reverse.mp hq)))

lemma q23 (l r : Runs) : q104 (l ++ r) = q104 r ++ q104 l := by
  simp [q104]

lemma q52 (p : ℕ × ℕ) (l : Runs) : q104 (p :: l) = q104 l ++ [p.swap] := by
  simp [q104]

lemma q53 (l : Runs) : word (q104 l) = q103 (word l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp [q52, q68, q87, q102, ih, q103, q100]

lemma q24 (w : List Bool) : (q103 w).length = w.length := by simp [q103]

lemma q54 (w : List Bool) : q103 (trim w) = trim (q103 w) := by
  obtain ⟨b,l,a,hl,rfl⟩ := parse w
  rw [q7 b a l hl]
  have hh : q103 (replicate b true ++ word l ++ replicate a false) =
      replicate a true ++ word (q104 l) ++ replicate b false := by
    simp [q53, q103, List.append_assoc]
  rw [hh, q7 a b _ (q62 hl), q53]

def q105 (w v : List Bool) : Prop := ∃ i, i < w.length ∧ delete w i = v

lemma q40 {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    ∃ a x b, l = a ++ x :: b ∧ a.length = i ∧ l.eraseIdx i = a ++ b := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact ⟨[],x,l,rfl,rfl,rfl⟩
    | succ i =>
      obtain ⟨a,y,b,he,hl,hd⟩ := ih i (by simpa using hi)
      exact ⟨x::a,y,b,by simp [he],by simp [hl],by simp [hd]⟩

lemma q25 (a b : List Bool) (x : Bool) :
    q105 (a ++ x :: b) (trim (a ++ b)) := by
  refine ⟨a.length, by simp, ?_⟩
  unfold delete
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl a.length)]
  simp

lemma q26 (a b : List Bool) : q103 (a ++ b) = q103 b ++ q103 a := by
  simp [q103]

lemma q55 (b : Bool) (w : List Bool) : q103 (b :: w) = q103 w ++ [!b] := by
  simp [q103]

lemma q88 {w v : List Bool} (h : q105 w v) : q105 (q103 w) (q103 v) := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨a,x,b,hw,_,he⟩ := q40 w i hi
  have hv : v = trim (a ++ b) := by rw [←hi', delete, he]
  rw [hw, hv, q26, q55, q54, q26, List.append_assoc]
  exact q25 (q103 b) (q103 a) (!x)

def q89 (pre : Runs) (a b : ℕ) (post : Runs) : Runs :=
  if 1 < b then pre ++ (a,b-1) :: post else
    match post with
    | [] => pre
    | (c,d) :: rest => pre ++ (a+c,d) :: rest

lemma q113 {pre post : Runs} {a b : ℕ} (h : Pos (pre ++ (a,b) :: post)) :
    Pos (q89 pre a b post) := by
  obtain ⟨hp,hbd,hs⟩ := (q78.mp h).imp_right q101.mp
  unfold q89
  split
  · exact q78.mpr ⟨hp,q101.mpr ⟨⟨hbd.1,by omega⟩,hs⟩⟩
  · cases post with
    | nil => exact hp
    | cons q qs =>
      obtain ⟨c,d⟩ := q
      obtain ⟨hq,ht⟩ := q101.mp hs
      exact q78.mpr ⟨hp,q101.mpr ⟨⟨by omega,hq.2⟩,ht⟩⟩

lemma q80 (pre post : Runs) (a b : ℕ) :
    word (pre ++ (a,b) :: post) = (word pre ++ replicate a false) ++ (replicate b true ++ word post) := by
  simp [q68, q87, q100, List.append_assoc]

lemma q56 (pre post : Runs) (a b j : ℕ) (hj : j < b) :
    (word (pre ++ (a,b) :: post)).eraseIdx ((word pre).length + a + j) =
      (word pre ++ replicate a false) ++ (replicate (b-1) true ++ word post) := by
  rw [q80, List.eraseIdx_append_of_length_le (by simp),
    List.eraseIdx_append_of_lt_length (by simpa using hj), List.eraseIdx_replicate]
  simp [hj]

lemma q57 {pre post : Runs} {a b j : ℕ} (h : Pos (pre ++ (a,b) :: post))
    (hj : j < b) : delete (word (pre ++ (a,b) :: post)) ((word pre).length+a+j) =
      word (q89 pre a b post) := by
  unfold delete
  rw [q56 _ _ _ _ _ hj]
  unfold q89
  split
  · rename_i hb
    rw [← q80]
    apply q49
    apply q79
    simpa only [q89,if_pos hb] using q113 h
  · have h1 : b = 1 := by omega
    obtain ⟨hp,hs⟩ := q78.mp h
    subst b
    cases post with
    | nil => simpa [q102, List.append_assoc] using q7 0 a pre hp
    | cons q qs =>
      obtain ⟨c,d⟩ := q
      have hr : Pos (pre ++ (a+c,d)::qs) := by
        simpa [q89] using q113 h
      have ht := q49 (q79 _ hr)
      simp only [q68,q87,q100,List.replicate_add,List.append_assoc] at ht
      simpa only [q68,q87,q100,List.replicate_add,Nat.sub_self,List.replicate_zero,
        List.nil_append,List.append_assoc] using ht

lemma q106 {pre post : Runs} {a b : ℕ} (h : Pos (pre ++ (a,b) :: post)) :
    q105 (word (pre ++ (a,b)::post)) (word (q89 pre a b post)) := by
  have hb := ((q101.mp ((q78.mp h).2)).1).2
  exact ⟨(word pre).length+a+0, by rw [q80]; simp; omega, q57 h hb⟩

lemma q27 {pre post : Runs} {a b : ℕ} (h : Pos (pre ++ (a,b) :: post))
    (ha : 1 < a) : q105 (word (pre ++ (a,b)::post)) (word (pre ++ (a-1,b)::post)) := by
  have hh : Pos (q104 post ++ (b,a) :: q104 pre) := by
    simpa [q23, q52, List.append_assoc] using q62 h
  have hm := q88 (q106 hh)
  simp [q89, ha, ←q53, q23, q52, q51, List.append_assoc] at hm
  exact hm

lemma q70 (l : Runs) (i : ℕ) (hi : i < (word l).length) :
    ∃ pre a b post j, l = pre ++ (a,b)::post ∧ i = (word pre).length+j ∧ j < a+b := by
  induction l generalizing i with
  | nil => simp [q102] at hi
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    by_cases h : i < a+b
    · exact ⟨[],a,b,l,i,rfl,by simp [q102],h⟩
    · have hi' : i-(a+b) < (word l).length := by
        simp [q87,q100] at hi
        omega
      obtain ⟨pre,c,d,post,j,he,hi,jl⟩ := ih _ hi'
      refine ⟨(a,b)::pre,c,d,post,j,by simp [he],?_ ,jl⟩
      simp [q87, q100]
      omega

lemma q58 (pre post : Runs) (a b j : ℕ) (hj : j < a) :
    (word (pre ++ (a,b) :: post)).eraseIdx ((word pre).length+j) =
      (word pre ++ replicate (a-1) false) ++ (replicate b true ++ word post) := by
  rw [q68, List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), q87, q100]
  simp only [List.append_assoc, Nat.add_sub_cancel_left]
  rw [List.eraseIdx_append_of_lt_length (by simpa using hj), List.eraseIdx_replicate]
  simp [hj]

lemma q28 (l : Runs) (hl : Pos l) (i : ℕ) (hi : i < (word l).length) :
    (∃ pre a b post, l = pre ++ (a,b)::post ∧ delete (word l) i = word (q89 pre a b post)) ∨
    (∃ pre a b post, q104 l = pre ++ (a,b)::post ∧
      q103 (delete (word l) i) = word (q89 pre a b post)) := by
  obtain ⟨pre,a,b,post,j,rfl,hi',hbound⟩ := q70 l i hi
  rw [hi']
  by_cases hj : j < a
  · right
    have hp : Pos (q104 post ++ (b,a) :: q104 pre) := by
      simpa [q23, q52, List.append_assoc] using q62 hl
    refine ⟨q104 post,b,a,q104 pre,?_ ,?_⟩
    · simp [q23, q52, List.append_assoc]
    · unfold delete
      rw [q58 _ _ _ _ _ hj, q54]
      have hr := q57 (pre:=q104 post) (post:=q104 pre) (a:=b) (b:=a) (j:=j) hp hj
      unfold delete at hr
      rw [q56 _ _ _ _ _ hj] at hr
      simp only [q26, ← q53]
      have hrF (n : ℕ) (x : Bool) : q103 (replicate n x) = replicate n (!x) := by simp [q103]
      rw [hrF,hrF]
      simpa only [List.append_assoc,Bool.not_true,Bool.not_false] using hr
  · left
    refine ⟨pre,a,b,post,rfl,?_⟩
    have ha : j = a+(j-a) := by omega
    rw [ha, ← Nat.add_assoc]
    exact q57 hl (by omega)

lemma q63 {w v : List Bool} (h : q105 w v) : v.length < w.length := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨a,b,c,he,_,hd⟩ := q40 w i hi
  have hleft := List.length_dropWhile_le id (w.eraseIdx i)
  have hright := List.length_dropWhile_le (fun b : Bool => !b) ((w.eraseIdx i).dropWhile id).reverse
  simp only [List.length_reverse] at hright
  unfold delete trim
  rw [List.length_reverse]
  have : (w.eraseIdx i).length < w.length := by rw [hd,he]; simp
  omega

def q114 (p : ℕ × ℕ) : Bool := decide (p.1 = 1 ∧ Odd p.2)
def q107 (p : ℕ × ℕ) : Bool := q114 p.swap
def q108 {α : Type*} (test : α → Bool) (l : List α) : ℕ := (l.takeWhile test).length
def q90 (l : Runs) : ℕ := q108 q114 l
def q81 (l : Runs) : ℕ := q108 q107 l.reverse
def score (l : Runs) : ℕ := min l.length (q90 l + q81 l)

lemma q64 {a b : ℕ} : q114 (a,b) = true ↔ a=1 ∧ Odd b := by
  simp [q114]

lemma q59 {a b : ℕ} : q107 (a,b) = true ↔ b=1 ∧ Odd a := by
  simp [q107,q114]

lemma q71 {α : Type*} (test : α → Bool) (l : List α) : q108 test l ≤ l.length :=
  (List.takeWhile_sublist (l:=l) test).length_le

lemma q29 {α : Type*} (test : α → Bool) (l r : List α) :
    q108 test (l ++ r) = q108 test l + if q108 test l = l.length then q108 test r else 0 := by
  unfold q108
  rw [List.takeWhile_append]
  split <;> simp_all

lemma q60 {α : Type*} (test : α → Bool) (x : α) (l : List α) :
    q108 test (x :: l) = if test x then 1+q108 test l else 0 := by
  cases h : test x <;> simp [q108, h, Nat.add_comm]

lemma q72 (l r : Runs) :
    q90 (l ++ r) = q90 l + if q90 l = l.length then q90 r else 0 :=
  q29 _ _ _

lemma q65 (l r : Runs) :
    q81 (l ++ r) = q81 r + if q81 r = r.length then q81 l else 0 := by
  unfold q81
  rw [List.reverse_append, q29, List.length_reverse]

lemma q91 (p : ℕ × ℕ) (l : Runs) :
    q90 (p :: l) = if q114 p then 1+q90 l else 0 := q60 _ _ _

lemma q82 (p : ℕ × ℕ) (l : Runs) :
    q81 (l ++ [p]) = if q107 p then 1+q81 l else 0 := by
  simpa only [q81,List.reverse_append,List.reverse_singleton,List.singleton_append] using
    q60 q107 p l.reverse

lemma q115 (l : Runs) : q90 l ≤ l.length := q71 _ _
lemma q109 (l : Runs) : q81 l ≤ l.length := by
  simpa only [q81,List.length_reverse] using q71 q107 l.reverse

lemma q92 (pre post : Runs) {p : ℕ × ℕ} (hp : q114 p = false) :
    q90 (pre ++ p::post) = q90 pre := by
  rw [q72,q91,hp]
  simp

lemma q83 (pre post : Runs) {p : ℕ × ℕ} (hp : q107 p = false) :
    q81 (pre ++ p::post) = q81 post := by
  rw [show pre ++ p::post = (pre ++ [p]) ++ post by simp, q65, q82, hp]
  simp

lemma q15 (pre post : Runs) (p : ℕ × ℕ) :
    q81 (pre ++ p::post) = q81 post +
      if q81 post = post.length ∧ q107 p = true then 1+q81 pre else 0 := by
  rw [show pre ++ p::post = (pre ++ [p]) ++ post by simp, q65, q82]
  by_cases h : q81 post = post.length <;> cases hp : q107 p <;> simp [h]

lemma q16 {α : Type*} (test : α → Bool) (l : List α) :
    q108 test l = l.length ↔ ∀ p ∈ l, test p = true := by
  constructor
  · intro h
    have htake : l.takeWhile test = l := (List.takeWhile_sublist (l:=l) test).eq_of_length h
    have htrue : (l.takeWhile test).all test = true := List.all_takeWhile
    rw [htake] at htrue
    exact List.all_eq_true.mp htrue
  · intro h
    have htake : l.takeWhile test = l := List.takeWhile_eq_self_iff.mpr h
    simp only [q108,htake]

lemma q30 (l : Runs) :
    q90 l = l.length ↔ ∀ p ∈ l, q114 p = true := q16 _ _

lemma q17 (l : Runs) :
    q81 l = l.length ↔ ∀ p ∈ l, q107 p = true := by
  unfold q81
  rw [← List.length_reverse (as:=l), q16]
  simp

lemma q31 (l : Runs) : q90 (q104 l) = q81 l := by
  simp only [q90,q81,q108,q104,List.takeWhile_map,List.length_map,Function.comp_def]
  rfl

lemma q32 (l : Runs) : q81 (q104 l) = q90 l := by
  rw [←q31,q51]

lemma q84 (l : Runs) : score (q104 l) = score l := by
  unfold score
  rw [q31,q32]
  simp [q104,Nat.add_comm]

lemma q12 (pre post : Runs) (a b : ℕ) :
    (word (pre ++ (a,b)::post)).length = (word pre).length+a+b+(word post).length := by
  simp [q80, Nat.add_assoc]

lemma q33 {pre post : Runs} {a b : ℕ} (hb : 0<b) :
    (word (pre ++ (a,b)::post)).length = (word (q89 pre a b post)).length +
      if b=1 ∧ post=[] then a+1 else 1 := by
  unfold q89
  split
  · rename_i hz
    have hne : b ≠ 1 := by omega
    simp [q12,hne]
    omega
  · rename_i hz
    have he : b=1 := by omega
    subst b
    cases post with
    | nil => simp [q12,q102,Nat.add_assoc]
    | cons p l =>
      obtain ⟨c,d⟩ := p
      simp [q12,q87,q100]
      omega

lemma q18 (l : Runs) {p : ℕ × ℕ} (hp : q107 p=true) :
    score (l ++ [p]) = score l + 1 := by
  have hright := q82 p l
  rw [hp,if_pos rfl] at hright
  have hleft := q72 l [p]
  have hle := q115 l
  unfold score
  rw [hright,hleft,List.length_append,List.length_singleton]
  split_ifs with h
  · omega
  · omega

lemma q1 (p : ℕ × ℕ) (hp : Odd (p.1+p.2)) : q114 p = false := by
  obtain ⟨a,b⟩ := p
  by_contra hh
  have hh' : q114 (a,b) = true := Bool.eq_true_of_not_eq_false hh
  obtain ⟨ha,hb⟩ := q64.mp hh'
  simp only [Nat.odd_iff] at hp hb
  omega

lemma q2 (p : ℕ × ℕ) (hp : Odd (p.1+p.2)) : q107 p = false := by
  obtain ⟨a,b⟩ := p
  by_contra hh
  have hh' : q107 (a,b) = true := Bool.eq_true_of_not_eq_false hh
  obtain ⟨ha,hb⟩ := q59.mp hh'
  simp only [Nat.odd_iff] at hp hb
  omega

lemma q3 {l : Runs} (h : ∀ p ∈ l, Even (p.1+p.2)) : Even (word l).length := by
  induction l with
  | nil => simp [q102]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have hp := h (a,b) (by simp)
    have ht : ∀ p ∈ l, Even (p.1+p.2) := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simpa [q87,q100,Nat.add_assoc] using hp.add (ih ht)

lemma q93 (l : Runs) (h : Odd (word l).length) :
    ∃ pre a b post, l = pre ++ (a,b)::post ∧ Odd (a+b) := by
  have he : ∃ p ∈ l, Odd (p.1+p.2) := by
    by_contra! H
    have hEven := q3 (l:=l) (fun p hp => Nat.not_odd_iff_even.mp (H p hp))
    exact (Nat.not_even_iff_odd.mpr h) hEven
  obtain ⟨⟨a,b⟩,hp,hab⟩ := he
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hp
  exact ⟨pre,a,b,post,rfl,hab⟩

lemma q41 (l : Runs) (hl : Odd (word l).length) :
    score l = q90 l + q81 l := by
  obtain ⟨pre,a,b,post,rfl,h⟩ := q93 l hl
  have hL := q92 pre post (q1 (a,b) h)
  have hR := q83 pre post (q2 (a,b) h)
  have h1 := q115 pre
  have h2 := q109 post
  unfold score
  rw [hL,hR,Nat.min_eq_right]
  simp
  omega

lemma q42 {pre post : Runs} {a b : ℕ}
    (hp : Pos (pre ++ (a,b)::post)) (he : Even (word (pre ++ (a,b)::post)).length)
    (he' : Even (word (q89 pre a b post)).length) :
    score (pre ++ (a,b)::post) = score (q89 pre a b post) + 1 := by
  have hlen := q33 (pre:=pre) (post:=post) (a:=a) ((q101.mp (q78.mp hp).2).1).2
  by_cases h : b=1 ∧ post=[]
  · obtain ⟨rfl,rfl⟩ := h
    simp at hlen
    have ha : Odd a := by
      simp only [Nat.odd_iff,Nat.even_iff] at he he' ⊢
      omega
    simpa [q89] using q18 pre (q59.mpr ⟨rfl,ha⟩)
  · simp only [if_neg h, Nat.even_iff] at hlen he he'
    omega

lemma q94 (l : Runs) (hl : Pos l) (i : ℕ) (hi : i < (word l).length) :
    ∃ r, Pos r ∧ delete (word l) i = word r ∧
      (Even (word l).length → Even (word r).length → score l = score r + 1) := by
  rcases q28 l hl i hi with ⟨pre,a,b,post,hp,he⟩ | ⟨pre,a,b,post,hp,he⟩
  · exact ⟨q89 pre a b post,q113 (hp ▸ hl),he,fun h0 h1 =>
      hp.symm ▸ q42 (hp ▸ hl) (hp ▸ h0) h1⟩
  · have hf : Pos (pre ++ (a,b)::post) := hp ▸ q62 hl
    let r := q89 pre a b post
    have hEq : delete (word l) i = word (q104 r) := by
      rw [q53, ← he, q50]
    refine ⟨q104 r,q62 (q113 hf),hEq,fun h0 h1 => ?_⟩
    have ha : Even (word (pre ++ (a,b)::post)).length := by
      rw [←hp,q53,q24]
      exact h0
    have hb : Even (word r).length := by rw [q53,q24] at h1; exact h1
    have hd := q42 hf ha hb
    rw [q84]
    rwa [←hp,q84] at hd

lemma q19 {l : Runs} (hl : Pos l) (hR : 0 < q81 l)
    (he : Even (word l).length) :
    ∃ r, Pos r ∧ q105 (word l) (word r) ∧ Even (word r).length ∧ score l = score r+1 := by
  induction l using List.reverseRecOn with
  | nil => simp [q81,q108] at hR
  | append_singleton l p _ =>
    obtain ⟨a,b⟩ := p
    rw [q82] at hR
    have hab : q107 (a,b)=true := by
      cases h : q107 (a,b) <;> simp [h] at hR ⊢
    obtain ⟨rfl,ha⟩ := q59.mp hab
    have hm := q106 (pre:=l) (post:=[]) hl
    refine ⟨l,(q78.mp hl).1,by simpa [q89] using hm,?_,q18 l hab⟩
    rw [q12,q102] at he
    simp only [List.length_nil,Nat.even_iff,Nat.odd_iff] at ha he ⊢
    omega

lemma q66 {l r : Runs} (hr : Pos r) (hm : q105 (word (q104 l)) (word r))
    (he : Even (word r).length) :
    Pos (q104 r) ∧ q105 (word l) (word (q104 r)) ∧ Even (word (q104 r)).length := by
  refine ⟨q62 hr, ?_, ?_⟩
  · have hh := q88 hm
    rwa [←q53,←q53,q51] at hh
  · rwa [q53,q24]

lemma q13 {l : Runs} (hl : Pos l) (hs : 0 < score l)
    (he : Even (word l).length) :
    ∃ r, Pos r ∧ q105 (word l) (word r) ∧ Even (word r).length ∧ score l = score r+1 := by
  by_cases hR : 0 < q81 l
  · exact q19 hl hR he
  · have hL : 0 < q90 l := by unfold score at hs; omega
    have hR' : 0 < q81 (q104 l) := by rwa [q32]
    have he' : Even (word (q104 l)).length := by rwa [q53,q24]
    obtain ⟨r,hr,hm,her,hd⟩ := q19 (q62 hl) hR' he'
    obtain ⟨hp,hM,hE⟩ := q66 hr hm her
    exact ⟨q104 r,hp,hM,hE,by rwa [q84, ←q84 l]⟩

lemma q34 {pre post : Runs} {a b : ℕ} (hb : 0<b)
    (h : Odd (word (pre ++ (a,b)::post)).length) (ha : Even a) :
    Even (word (q89 pre a b post)).length := by
  have hh := q33 (pre:=pre) (post:=post) (a:=a) hb
  split_ifs at hh <;> simp only [Nat.odd_iff,Nat.even_iff] at ha h ⊢ <;> omega

lemma q14 {a c d : ℕ} (ha : Even a) :
    q107 (a+c,d) = q107 (c,d) := by
  have hz := Nat.even_iff.mp ha
  simp [q107,q114,Nat.odd_iff,Nat.add_mod,hz]

lemma q4 (pre post : Runs) {a : ℕ} (ha : Even a) (ha' : 1<a) :
    (q89 pre a 1 post).length = pre.length+post.length ∧
    q90 (q89 pre a 1 post) = q90 pre ∧
    q81 (q89 pre a 1 post) = q81 (pre++post) := by
  cases post with
  | nil => simp [q89]
  | cons p ps =>
    obtain ⟨c,d⟩ := p
    simp only [q89,lt_self_iff_false,if_false,List.length_append,List.length_cons,true_and]
    constructor
    · apply q92
      have hne : a+c ≠ 1 := by omega
      simp [q114,hne]
    · rw [q15,q15,q14 ha]

lemma q8 {pre post : Runs} {a : ℕ}
    (hp : Pos (pre ++ (a,1)::post)) (ha : Even a) (ha2 : 1<a)
    (ho : Odd (word (pre ++ (a,1)::post)).length) (hs : Even (q90 pre + q81 post)) :
    ∃ r, Pos r ∧ q105 (word (pre ++ (a,1)::post)) (word r) ∧
      Even (word r).length ∧ Even (score r) := by
  let r := q89 pre a 1 post
  have hRdata := q4 pre post ha ha2
  have hrP : Pos r := q113 hp
  have hrM : q105 (word (pre ++ (a,1)::post)) (word r) := q106 hp
  have hrE : Even (word r).length := q34 (by decide) ho ha
  have hLot := q115 pre
  have hRot := q109 post
  by_cases hS : q81 post=post.length
  · let s := pre ++ (a-1,1)::post
    have hSpos : Pos s := by
      obtain ⟨hl,hx,hp⟩ := (q78.mp hp).imp_right q101.mp
      exact q78.mpr ⟨hl,q101.mpr ⟨by simp; omega,hp⟩⟩
    have hSstep : q105 (word (pre ++ (a,1)::post)) (word s) := q27 hp ha2
    have hSe : Even (word s).length := by
      dsimp only [s]
      rw [q12] at ho ⊢
      simp only [Nat.odd_iff,Nat.even_iff] at ho ⊢
      omega
    have hSa : Odd (a-1) := by
      simp only [Nat.odd_iff,Nat.even_iff] at ha ⊢
      omega
    have hrRem := (q59 (a:=a-1) (b:=1)).mpr ⟨rfl,hSa⟩
    have hRs : q81 s = post.length+1+q81 pre := by
      dsimp only [s]
      rw [q15,hS,if_pos ⟨rfl,hrRem⟩]
      omega
    have hscore_r : score r = min (pre.length+post.length) (q90 pre+post.length+q81 pre) := by
      dsimp only [r,score]
      rw [hRdata.1,hRdata.2.1,hRdata.2.2,q65,hS,if_pos rfl]
      omega
    have hscore_s : score s = score r+1 := by
      rw [hscore_r]
      unfold score
      rw [hRs]
      dsimp only [s]
      rw [List.length_append,List.length_cons,q72]
      split_ifs <;> omega
    by_cases he : Even (score r)
    · exact ⟨r,hrP,hrM,hrE,he⟩
    · refine ⟨s,hSpos,hSstep,hSe,?_⟩
      rw [hscore_s, Nat.even_iff]
      simp only [Nat.even_iff] at he
      omega
  · refine ⟨r,hrP,hrM,hrE,?_⟩
    dsimp only [r,score]
    rw [hRdata.1,hRdata.2.1,hRdata.2.2,q65,if_neg hS,Nat.add_zero,Nat.min_eq_right]
    · exact hs
    · omega

lemma q0 {pre post : Runs} {a b : ℕ}
    (hp : Pos (pre ++ (a,b)::post)) (ho : Odd (word (pre ++ (a,b)::post)).length)
    (hs : Even (score (pre ++ (a,b)::post))) (hab : Odd (a+b)) (hb : Odd b) :
    ∃ r, Pos r ∧ q105 (word (pre ++ (a,b)::post)) (word r) ∧
      Even (word r).length ∧ Even (score r) := by
  have ha : Even a := by simp only [Nat.odd_iff,Nat.even_iff] at hab hb ⊢; omega
  obtain ⟨hpre,hpos,hpost⟩ := (q78.mp hp).imp_right q101.mp
  have hL := q92 pre post (q1 (a,b) hab)
  have hR := q83 pre post (q2 (a,b) hab)
  have hSE : Even (q90 pre + q81 post) := by
    rwa [q41 _ ho,hL,hR] at hs
  have ha2 : 1<a := by have := hpos.1; simp only [Nat.even_iff] at ha; omega
  by_cases hB : b=1
  · subst b
    exact q8 hp ha ha2 ho hSE
  · have hb3 : 1<b-1 := by have := hpos.2; simp only [Nat.odd_iff] at hb; omega
    let r := q89 pre a b post
    have he' : r = pre ++ (a,b-1)::post := by
      have hb2 : 1<b := by omega
      simp [r,q89,hb2]
    refine ⟨r,q113 hp,q106 hp,q34 hpos.2 ho ha,?_⟩
    have hl' : q114 (a,b-1) = false := by simp [q114,show a≠1 by omega]
    have hr' : q107 (a,b-1) = false := by simp [q107,q114,show (b-1 : ℕ) ≠ 1 by omega]
    rw [he',score,q92 pre post hl',q83 pre post hr',Nat.min_eq_right]
    · exact hSE
    · have hl := q115 pre
      have hr := q109 post
      simp
      omega

lemma q6 {l : Runs} (hl : Pos l) (ho : Odd (word l).length)
    (hs : Even (score l)) : ∃ r, Pos r ∧ q105 (word l) (word r) ∧
      Even (word r).length ∧ Even (score r) := by
  obtain ⟨pre,a,b,post,rfl,hab⟩ := q93 l ho
  by_cases hB : Odd b
  · exact q0 hl ho hs hab hB
  · let l := pre ++ (a,b)::post
    have hF : q104 l = q104 post ++ (b,a)::q104 pre := by
      simp [l,q23,q52,List.append_assoc]
    have ha : Odd a := by simp only [Nat.odd_iff] at hab hB ⊢; omega
    have hf := q62 hl
    have hfo : Odd (word (q104 l)).length := by rwa [q53,q24]
    have hfs : Even (score (q104 l)) := by rwa [q84]
    rw [hF] at hf hfo hfs
    obtain ⟨r,hr,hm,hrE,hrS⟩ := q0 hf hfo hfs (by rwa [Nat.add_comm]) ha
    rw [← hF] at hm
    exact ⟨q104 r,q66 hr hm hrE |>.1,q66 hr hm hrE |>.2.1,
      q66 hr hm hrE |>.2.2,by rwa [q84]⟩

lemma q43 (l : Runs) {q : ℕ × ℕ} {r : Runs}
    (h : l.dropWhile q114 = q::r) : q114 q = false := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    cases hp : q114 p
    · simp [hp] at h
      simpa [h.1] using hp
    · apply ih
      simpa [hp] using h

lemma q44 (l : Runs) (hL : 0 < q90 l) (hM : q90 l < l.length) :
    ∃ pre b a d rest, l = pre ++ (1,b) :: (a,d) :: rest ∧
      q90 pre = pre.length ∧ Odd b ∧ q114 (a,d) = false := by
  let lead := l.takeWhile q114
  let tail := l.dropWhile q114
  have hall : lead ++ tail = l := List.takeWhile_append_dropWhile
  have hlead : lead ≠ [] := fun he => by
    have hh : lead.length = q90 l := rfl
    rw [he] at hh
    simp at hh
    omega
  have htail : tail ≠ [] := fun he => by
    rw [he, List.append_nil] at hall
    have hh : lead.length = q90 l := rfl
    rw [hall] at hh
    omega
  have hlast (w : Runs) (hne : w ≠ []) : ∃ pre q, w = pre ++ [q] := by
    induction w using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton w q _ => exact ⟨w, q, rfl⟩
  obtain ⟨pre, ⟨a₀,b⟩, hpre⟩ := hlast lead hlead
  cases ht : tail with
  | nil => exact (htail ht).elim
  | cons p rest =>
    obtain ⟨a,d⟩ := p
    have hgood (q : ℕ × ℕ) (hq : q ∈ pre ++ [(a₀,b)]) : q114 q = true := by
      have hh : q ∈ l.takeWhile q114 := by
        change q ∈ lead
        rwa [hpre]
      exact List.mem_takeWhile_imp hh
    obtain ⟨rfl, hbo⟩ := q64.mp (hgood (a₀,b) (by simp))
    refine ⟨pre, b, a, d, rest, ?_, ?_, hbo, q43 l ht⟩
    · simpa [hpre, ht, List.append_assoc] using hall.symm
    · exact (q30 _).mpr (fun q hq => hgood q (by simp [hq]))

lemma q73 (l : Runs) (hodd : Odd (word l).length) :
    q90 l + q81 l < l.length := by
  obtain ⟨pre,a,b,post,rfl,h⟩ := q93 l hodd
  rw [q92 pre post (q1 (a,b) h),
    q83 pre post (q2 (a,b) h), List.length_append, List.length_cons]
  have h₁ := q115 pre
  have h₂ := q109 post
  omega

set_option maxHeartbeats 3000000 in
lemma q9 (l : Runs) (hl : Pos l) (hodd : Odd (word l).length)
    (hs : Odd (score l)) (hL : 0 < q90 l) :
    ∃ r, Pos r ∧ q105 (word l) (word r) ∧ Even (word r).length ∧ Even (score r) := by
  have hLR := q73 l hodd
  obtain ⟨pre,b,a,d,rest,rfl,hpre,hbOdd,hblock⟩ :=
    q44 l hL (by omega)
  let post : Runs := (a,d)::rest
  change Pos (pre++(1,b)::post) at hl
  change Odd (word (pre++(1,b)::post)).length at hodd
  change Odd (score (pre++(1,b)::post)) at hs
  have hpair : q114 (1,b) = true := q64.mpr ⟨rfl,hbOdd⟩
  have hleft : q90 (pre++(1,b)::post) = pre.length+1 := by
    rw [q72,hpre,if_pos rfl,q91,hpair,if_pos rfl]
    simp [post,q91,hblock]
  have hrupper : q81 post < post.length := by
    change q90 (pre++(1,b)::post) + q81 (pre++(1,b)::post) <
      (pre++(1,b)::post).length at hLR
    rw [hleft, List.length_append, List.length_cons] at hLR
    have hr := q65 (pre++[(1,b)]) post
    rw [List.append_assoc, List.singleton_append] at hr
    omega
  have hright_eq (p : ℕ × ℕ) : q81 (pre++p::post) = q81 post := by
    rw [show pre++p::post = (pre++[p])++post by simp, q65, if_neg hrupper.ne, add_zero]
  have hsOld : Odd (pre.length+1+q81 post) := by
    simpa only [q41 _ hodd, hleft, hright_eq] using hs
  obtain ⟨hprePos,hbd,hposPost⟩ := (q78.mp hl).imp_right q101.mp
  have hbPos : 0 < b := hbd.2
  obtain ⟨hPosPair, hPosRest⟩ := q101.mp (show Pos ((a,d)::rest) from hposPost)
  have ha : 0 < a := hPosPair.1
  have hRowEver : Even (word (q89 pre 1 b post)).length := by
    have hh := q33 (pre:=pre) (post:=post) (a:=1) hbPos
    have hne : post ≠ [] := by simp [post]
    simp only [hne, and_false, if_false] at hh
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hodd
    omega
  by_cases hb : 1 < b
  · have hStop : q114 (1,b-1) = false := by
      by_contra h
      have hh := (q64.mp (Bool.eq_true_of_not_eq_false h)).2
      rw [Nat.odd_iff] at hh hbOdd
      omega
    refine ⟨q89 pre 1 b post, q113 hl, q106 hl, hRowEver, ?_⟩
    rw [q89,if_pos hb,score,q92 pre post hStop,hpre,hright_eq]
    have hprelen : pre.length+q81 post ≤ (pre++(1,b-1)::post).length := by
      rw [List.length_append]
      change _ ≤ pre.length+(post.length+1)
      omega
    rw [Nat.min_eq_right hprelen]
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hsOld
    omega
  · have hb1 : b = 1 := by omega
    subst b
    have holdStop : ¬(q81 rest = rest.length ∧ q107 (a,d) = true) := by
      intro h
      have hh := q15 [] rest (a,d)
      rw [List.nil_append,if_pos h,h.1] at hh
      change q81 ((a,d)::rest) < rest.length+1 at hrupper
      omega
    have holdR : q81 post = q81 rest := by
      simpa [post,holdStop] using q15 [] rest (a,d)
    by_cases hnew : q81 rest = rest.length ∧ q107 (1+a,d) = true
    · obtain ⟨hd, hea⟩ := q59.mp hnew.2
      have ha' : 1 < a := by rw [Nat.odd_iff] at hea; omega
      have hRight : q107 (a-1,d) = true := by
        apply q59.mpr
        refine ⟨hd, ?_⟩
        rw [Nat.odd_iff] at hea ⊢
        omega
      let pre' := pre++[(1,1)]
      have he : pre'++(a,d)::rest = pre++(1,1)::post := by simp [pre',post,List.append_assoc]
      have hprime : Pos (pre'++(a,d)::rest) := by rwa [he]
      have hp' : Pos pre' := (q78.mp hprime).1
      refine ⟨pre'++(a-1,d)::rest, q78.mpr ⟨hp',q101.mpr ⟨⟨by omega,hPosPair.2⟩,hPosRest⟩⟩,
        ?_,?_,?_⟩
      · rw [← he]
        exact q27 hprime ha'
      · rw [← he, q12] at hodd
        rw [q12,Nat.even_iff]
        rw [Nat.odd_iff] at hodd
        omega
      · have hfull : q90 pre' = pre'.length := by
          rw [q72,hpre,if_pos rfl,List.length_append,List.length_singleton,q91,
            if_pos (q64.mpr ⟨rfl,by decide⟩)]
          rfl
        have hL' : pre'.length ≤ q90 (pre'++(a-1,d)::rest) := by
          rw [q72,hfull,if_pos rfl]
          omega
        have hR' : rest.length+1 ≤ q81 (pre'++(a-1,d)::rest) := by
          rw [q15,if_pos ⟨hnew.1,hRight⟩,hnew.1]
          omega
        rw [score,Nat.min_eq_left (by simp only [List.length_append,List.length_cons]; omega),
          List.length_append,List.length_cons]
        rw [Nat.even_iff]
        rw [holdR,hnew.1,Nat.odd_iff] at hsOld
        simp [pre']
        omega
    · have hStop : q114 (1+a,d) = false := by
        by_contra h
        have hh := (q64.mp (Bool.eq_true_of_not_eq_false h)).1
        omega
      refine ⟨q89 pre 1 1 post,q113 hl,q106 hl,hRowEver,?_⟩
      have hres : q89 pre 1 1 post = pre++(1+a,d)::rest := by simp [q89,post]
      rw [hres,score,q92 pre rest hStop,hpre,q15,if_neg hnew,add_zero]
      rw [Nat.min_eq_right (by simp only [List.length_append,List.length_cons]; have := q109 rest; omega)]
      rw [holdR,Nat.odd_iff] at hsOld
      rw [Nat.even_iff]
      omega

lemma q20 {l : Runs} (hl : Pos l) (ho : Odd (word l).length) :
    ∃ r, Pos r ∧ q105 (word l) (word r) ∧ Even (word r).length ∧ Even (score r) := by
  by_cases he : Even (score l)
  · exact q6 hl ho he
  · have hO := Nat.not_even_iff_odd.mp he
    by_cases hL : 0 < q90 l
    · exact q9 l hl ho hO hL
    · have hR : 0 < q81 l := by
        have hcalc := q41 l ho
        simp only [Nat.odd_iff] at hO
        omega
      have hlF : 0 < q90 (q104 l) := by rwa [q31]
      have hoF : Odd (word (q104 l)).length := by rwa [q53,q24]
      have hsF : Odd (score (q104 l)) := by rwa [q84]
      obtain ⟨r,hr,hm,her,hes⟩ := q9 (q104 l) (q62 hl) hoF hsF hlF
      obtain ⟨hp,hM,hE⟩ := q66 hr hm her
      exact ⟨q104 r,hp,hM,hE,by rwa [q84]⟩

lemma q5 (P : Set (List Bool))
    (hP : ∀ w, q116 w → (w ∈ P ↔ ∀ i, i < w.length → delete w i ∉ P))
    (l : Runs) (hl : Pos l) (n : ℕ) (hn : (word l).length = n) :
    word l ∈ P ↔ Even (word l).length ∧ Even (score l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    have hc (r : Runs) (hr : Pos r) (hm : q105 (word l) (word r)) :
        word r ∈ P ↔ Even (word r).length ∧ Even (score r) :=
      ih (word r).length (hn ▸ q63 hm) r hr rfl
    rw [hP _ (q79 l hl)]
    by_cases hE : Even (word l).length
    · constructor
      · intro hnone
        refine ⟨hE,?_⟩
        by_contra hbad
        have hs : 0 < score l := by simp only [Nat.even_iff] at hbad; omega
        obtain ⟨r,hr,hm,he,hd⟩ := q13 hl hs hE
        have hes : Even (score r) := by
          simp only [Nat.even_iff] at hbad ⊢
          omega
        have hp := (hc r hr hm).mpr ⟨he,hes⟩
        obtain ⟨i,hi,hi'⟩ := hm
        exact hnone i hi (hi'.symm ▸ hp)
      · rintro ⟨_,hs⟩ i hi
        obtain ⟨r,hr,hd,hscore⟩ := q94 l hl i hi
        rw [hd, hc r hr ⟨i,hi,hd⟩]
        rintro ⟨her,hsr⟩
        have hdrop := hscore hE her
        simp only [Nat.even_iff] at hs hsr
        omega
    · have ho := Nat.not_even_iff_odd.mp hE
      obtain ⟨r,hr,hm,her,hsr⟩ := q20 hl ho
      have hp := (hc r hr hm).mpr ⟨her,hsr⟩
      obtain ⟨i,hi,hi'⟩ := hm
      constructor
      · intro hh
        exact (hh i hi (hi'.symm ▸ hp)).elim
      · intro h
        exact (hE h.1).elim

lemma even_length_of_losing (P : Set (List Bool))
    (hP : ∀ w, q116 w → (w ∈ P ↔ ∀ i, i < w.length → delete w i ∉ P))
    (w : List Bool) (hw : q116 w) (hl : w ∈ P) : Even w.length := by
  obtain ⟨l,hp,rfl⟩ := q69 hw
  exact ((q5 P hP l hp _ rfl).mp hl).1

end OMA.S_arxiv_2606_16828.WordGame

namespace OMA.S_arxiv_2606_16828.FerrersBridge

open WordGame (q116 trim delete)

def q95 (w : List Bool) := w.count false
def q110 (w : List Bool) := w.count true

def read : ℕ → List Bool → Multiset ℕ
  | _, [] => 0
  | x, false :: w => read (x+1) w
  | x, true :: w => if x = 0 then read x w else x ::ₘ read x w

def decode (w : List Bool) : Multiset ℕ := read 0 w

def write : ℕ → List ℕ → List Bool
  | _, [] => []
  | x, p::ps => List.replicate (p-x) false ++ true :: write p ps

lemma q74 (x : ℕ) (u v : List Bool) :
    read x (u++v) = read x u + read (x+q95 u) v := by
  induction u generalizing x with
  | nil => simp [read, q95]
  | cons b u ih =>
    cases b
    · simpa [read, q95, List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (x+1)
    · by_cases h : x = 0 <;> simp [read, q95, h, ih, Multiset.cons_add]

lemma q45 (x n : ℕ) (w : List Bool) :
    read x (List.replicate n false ++ w) = read (x+n) w := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (x+1)

lemma q85 (x : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· ≤ ·))
    (hx : ∀ p ∈ ps, x ≤ p) (hp : ∀ p ∈ ps, 0 < p) : read x (write x ps) = (ps : Multiset ℕ) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hs
    have hpx : x ≤ p := hx p (by simp)
    have hp' : p ≠ 0 := (hp p (by simp)).ne'
    have hh := ih p htail hle (fun q hq => hp q (by simp [hq]))
    simp only [write, q45]
    rw [Nat.add_sub_of_le hpx, read, if_neg hp', hh]
    rfl

lemma q46 (x : ℕ) (w : List Bool) (h : ∀ b ∈ w, b = false) : read x w = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    have hb := h b (by simp)
    subst b
    exact ih (x+1) (fun c hc => h c (by simp [hc]))

lemma q35 (w : List Bool) : read 0 (w.dropWhile id) = read 0 w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [read, ih]

lemma q47 (x : ℕ) (w : List Bool) :
    read x ((w.reverse.dropWhile fun b => !b).reverse) = read x w := by
  let tail := (w.reverse.takeWhile fun b => !b).reverse
  let front := (w.reverse.dropWhile fun b => !b).reverse
  have hw : front ++ tail = w := by
    dsimp [front, tail]
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have htail : ∀ b ∈ tail, b = false := by
    intro b hb
    have hb' : b ∈ w.reverse.takeWhile (fun c => !c) := by simpa [tail] using hb
    have h := List.mem_takeWhile_imp hb'
    cases b <;> simp_all
  change read x front = read x w
  conv_rhs => rw [← hw]
  rw [q74, q46 _ _ htail, add_zero]

lemma q75 (w : List Bool) : decode (trim w) = decode w := by
  unfold trim decode
  rw [q47, q35]

lemma represents (htrim : ∀ w, q116 (trim w)) (l : Multiset ℕ) (hp : ∀ p ∈ l, 0 < p) :
    ∃ w, q116 w ∧ decode w = l := by
  let ps := l.sort (· ≤ ·)
  refine ⟨trim (write 0 ps), htrim _, ?_⟩
  rw [q75]
  change read 0 (write 0 ps) = l
  rw [q85 0 ps (l.pairwise_sort _) (fun _ _ => Nat.zero_le _) (fun p hp' => hp p (by simpa [ps] using hp'))]
  exact l.sort_eq _

lemma q76 (x : ℕ) (w : List Bool) (p : ℕ) (h : p ∈ read x w) :
    0 < p ∧ x ≤ p ∧ p ≤ x+q95 w := by
  induction w generalizing x with
  | nil => simp [read] at h
  | cons b w ih =>
    cases b
    · have ⟨hp, hlo, hhi⟩ := ih (x+1) h
      refine ⟨hp, by omega, ?_⟩
      simp [q95] at hhi ⊢
      omega
    · by_cases hx : x = 0
      · have hh : p ∈ read x w := by simpa [read, hx] using h
        simpa [q95, List.count_cons] using ih x hh
      · have hh : p = x ∨ p ∈ read x w := by simpa [read, hx] using h
        rcases hh with rfl | hh
        · exact ⟨Nat.pos_of_ne_zero hx, le_rfl, by omega⟩
        · simpa [q95, List.count_cons] using ih x hh

lemma q36 (w : List Bool) : ∀ p ∈ decode w, 0 < p := fun p h => (q76 0 w p h).1

lemma q96 (x : ℕ) (hx : 0 < x) (w : List Bool) :
    (read x w).card = q110 w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simpa [read, q110, List.count_cons] using ih (x+1) (by omega)
    · simp [read, q110, show x ≠ 0 by omega, ih x hx]

lemma q61 (x : ℕ) (hx : 0 < x) (w : List Bool) :
    (read x (w++[true])).sup = x+q95 w := by
  apply le_antisymm
  · apply Multiset.sup_le.mpr
    intro p hp
    simpa [q95, List.count_append] using (q76 x (w++[true]) p hp).2.2
  · apply Multiset.le_sup
    rw [q74, read, if_neg (by omega : x+q95 w ≠ 0)]
    simp [read]

lemma q86 (w : List Bool) : q95 w + q110 w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [q95, q110] at ih
    cases b <;> simp [q95, q110]
    all_goals omega

lemma sizes (w : List Bool) (hw : q116 w) :
    (decode w).card = q110 w ∧ (decode w).sup = q95 w := by
  rcases hw with rfl | ⟨mid, rfl⟩
  · simp [decode, read, q95, q110]
  · constructor
    · change (read 1 (mid++[true])).card = q110 (false :: (mid++[true]))
      simpa [q110, List.count_cons] using q96 1 (by decide) (mid++[true])
    · change (read 1 (mid++[true])).sup = q95 (false :: (mid++[true]))
      rw [q61 1 (by decide)]
      simp [q95, List.count_append, Nat.add_comm]

lemma q97 (w : List Bool) (hw : q116 w) : w.length = (decode w).card + (decode w).sup := by
  rw [(sizes w hw).1, (sizes w hw).2, Nat.add_comm, q86]

def column (j : ℕ) (l : Multiset ℕ) :=
  (l.map (fun p => if j ≤ p then p-1 else p)).filter (0 < ·)

lemma q10 (j p : ℕ) (l : Multiset ℕ) (hp : 0 < p) (h : p < j) :
    column j (p ::ₘ l) = p ::ₘ column j l := by
  simp [column, not_le.mpr h, hp]

lemma q67 (j x : ℕ) (hj : 1 ≤ j) (h : j ≤ x) (w : List Bool) :
    column j (read x w) = read (x-1) w := by
  induction w generalizing x with
  | nil => simp [column, read]
  | cons b w ih =>
    cases b
    · simpa [read, show x+1-1 = x by omega, show x-1+1 = x by omega] using
        ih (x+1) (by omega)
    · have hx : x ≠ 0 := by omega
      have hstep := ih x h
      by_cases hs : x-1 = 0
      · simp [read, column, hx, hs, h] at hstep ⊢
        exact hstep
      · have hspos : 0 < x-1 := by omega
        simp [read, column, hx, hs, hspos, h] at hstep ⊢
        exact hstep

lemma q21 (j : ℕ) (l : Multiset ℕ) (h : ∀ p ∈ l, 0 < p ∧ p < j) :
    column j l = l := by
  induction l using Multiset.induction_on with
  | empty => simp [column]
  | cons p l ih =>
    have hp := h p (by simp)
    rw [q10 j p l hp.1 hp.2, ih (fun q hq => h q (by simp [hq]))]

lemma q48 (u v : List Bool) (b : Bool) :
    (u++b::v).eraseIdx u.length = u++v := by
  induction u with
  | nil => simp
  | cons x u ih => simp [List.eraseIdx_cons_succ, ih]

lemma q77 (w : List Bool) (i : ℕ) (hi : i < w.length) :
    ∃ u v : List Bool, ∃ b, w = u++b::v ∧ i = u.length := by
  induction i generalizing w with
  | zero => cases w with
    | nil => simp at hi
    | cons b w => exact ⟨[], w, b, rfl, rfl⟩
  | succ i ih => cases w with
    | nil => simp at hi
    | cons b w =>
      obtain ⟨u, v, c, rfl, he⟩ := ih w (by simpa using hi)
      exact ⟨b::u, v, c, rfl, by simp [he]⟩

lemma q98 (x : ℕ) (w : List Bool) (p : ℕ) (hp : p ∈ read x w) :
    ∃ u v, w = u++true::v ∧ x+q95 u = p := by
  induction w generalizing x with
  | nil => simp [read] at hp
  | cons b w ih =>
    cases b
    · obtain ⟨u, v, rfl, hh⟩ := ih (x+1) hp
      exact ⟨false::u, v, rfl, by simpa [q95, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh⟩
    · have carry (hh : p ∈ read x w) : ∃ u v, true::w = u++true::v ∧ x+q95 u = p := by
        obtain ⟨u, v, rfl, hu⟩ := ih x hh
        exact ⟨true::u, v, rfl, by simpa [q95, List.count_cons] using hu⟩
      by_cases hx : x = 0
      · exact carry (by simpa [read, hx] using hp)
      · have hh : p = x ∨ p ∈ read x w := by simpa [read, hx] using hp
        rcases hh with rfl | hh
        · exact ⟨[], w, rfl, by simp [q95]⟩
        · exact carry hh

lemma q99 (w : List Bool) (j : ℕ) (hj : 1 ≤ j) (h : j ≤ q95 w) :
    ∃ u v, w = u++false::v ∧ q95 u+1 = j := by
  induction w generalizing j with
  | nil => simp [q95] at h; omega
  | cons b w ih =>
    cases b
    · by_cases h1 : j = 1
      · exact ⟨[], w, rfl, by simp [q95, h1]⟩
      · have htail : j-1 ≤ q95 w := by
          simp only [q95, List.count_cons, beq_self_eq_true, if_true] at h ⊢
          omega
        obtain ⟨u, v, rfl, hh⟩ := ih (j-1) (by omega) htail
        refine ⟨false::u, v, rfl, ?_⟩
        simp only [q95, List.count_cons, beq_self_eq_true, if_true] at hh ⊢
        omega
    · obtain ⟨u, v, rfl, hh⟩ := ih j hj (by simpa [q95, List.count_cons] using h)
      exact ⟨true::u, v, rfl, by simpa [q95, List.count_cons] using hh⟩

lemma q37 (u v : List Bool) (h : 0 < q95 u) :
    q95 u ∈ decode (u++true::v) ∧
      decode (u++v) = (decode (u++true::v)).erase (q95 u) := by
  simp [decode, q74, read, h.ne', Multiset.add_cons]

lemma q38 (u v : List Bool) :
    decode (u++v) = column (q95 u+1) (decode (u++false::v)) := by
  have h₁ : column (q95 u+1) (read 0 u) = read 0 u :=
    q21 _ _ (fun p hp => ⟨(q76 0 u p hp).1, by have := (q76 0 u p hp).2.2; omega⟩)
  have h₂ : column (q95 u+1) (read (q95 u+1) v) = read (q95 u) v := by
    simpa using q67 (q95 u+1) (q95 u+1) (by omega) le_rfl v
  simp only [decode, q74, zero_add, read]
  change _ = column (q95 u+1) (read 0 u + read (q95 u+1) v)
  have hadd : column (q95 u+1) (read 0 u + read (q95 u+1) v) =
      column (q95 u+1) (read 0 u) + column (q95 u+1) (read (q95 u+1) v) := by
    simp [column, Multiset.filter_add]
  rw [hadd, h₁, h₂]

lemma q22 (u v : List Bool) (hw : q116 (u++true::v)) : 0 < q95 u := by
  rcases hw with h | ⟨m, h⟩
  · simp at h
  · cases u with
    | nil => simp at h
    | cons b u =>
      have hb : b = false := (List.cons.inj h).1
      subst b
      simp [q95]

lemma q111 (w : List Bool) (hw : q116 w) (i : ℕ) (hi : i < w.length) :
    Move (decode w) (decode (delete w i)) := by
  obtain ⟨u, v, b, rfl, rfl⟩ := q77 w i hi
  unfold delete
  rw [q75, q48]
  cases b
  · apply Or.inr
    refine ⟨q95 u+1, by omega, ?_, q38 u v⟩
    rw [(sizes _ hw).2]
    simp [q95, List.count_append]
  · exact Or.inl ⟨q95 u, (q37 u v (q22 u v hw)).1,
      (q37 u v (q22 u v hw)).2⟩

lemma q112 (w : List Bool) (hw : q116 w) (l : Multiset ℕ) (h : Move (decode w) l) :
    ∃ i < w.length, decode (delete w i) = l := by
  rcases h with ⟨p, hp, rfl⟩ | ⟨j, hj, hsup, rfl⟩
  · obtain ⟨u, v, rfl, he⟩ := q98 0 w p hp
    have hh : q95 u = p := by simpa using he
    have h0 := q22 u v hw
    refine ⟨u.length, by simp, ?_⟩
    rw [delete, q75, q48, ← hh]
    exact (q37 u v h0).2
  · rw [(sizes w hw).2] at hsup
    obtain ⟨u, v, rfl, he⟩ := q99 w j hj hsup
    refine ⟨u.length, by simp, ?_⟩
    rw [delete, q75, q48, ← he]
    exact q38 u v

lemma partition_even
    (htrim : ∀ w, q116 (trim w))
    (hgame : ∀ (Q : Set (List Bool)),
      (∀ w, q116 w → (w ∈ Q ↔ ∀ i, i < w.length → delete w i ∉ Q)) →
      ∀ w, q116 w → w ∈ Q → Even w.length)
    (P : Set (Multiset ℕ)) (hP : IsPSet P) (l : Multiset ℕ)
    (hpositive : ∀ p ∈ l, 0 < p) (hl : l ∈ P) : Even (l.card + l.sup) := by
  let Q : Set (List Bool) := {w | decode w ∈ P}
  have hQ (w : List Bool) (hw : q116 w) :
      w ∈ Q ↔ ∀ i, i < w.length → delete w i ∉ Q := by
    change decode w ∈ P ↔ ∀ i, i < w.length → decode (delete w i) ∉ P
    rw [hP]
    constructor
    · intro h i hi
      exact h _ (q111 w hw i hi)
    · intro h m hm
      obtain ⟨i, hi, rfl⟩ := q112 w hw m hm
      exact h i hi
  obtain ⟨w, hw, he⟩ := represents htrim l hpositive
  have hwp : w ∈ Q := by change decode w ∈ P; simpa [he] using hl
  have heven := hgame Q hQ w hw hwp
  rwa [q97 w hw, he] at heven

end OMA.S_arxiv_2606_16828.FerrersBridge

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16828.main :=
  OMA.S_arxiv_2606_16828.FerrersBridge.partition_even
    OMA.S_arxiv_2606_16828.WordGame.trim_valid
    OMA.S_arxiv_2606_16828.WordGame.even_length_of_losing
