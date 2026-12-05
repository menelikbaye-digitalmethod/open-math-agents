import OMAStatements.S_oeis_a126269
namespace Huffman
open OMA.S_oeis_a126269 List
private abbrev ord (l : List ℕ) := l.Pairwise (· ≤ ·)
private def rank (x : ℕ) (l : List ℕ) := l.countP (fun y ↦ y<x)
private abbrev pos (x : ℕ) (l : List ℕ) := l.countP (fun y ↦ y ≤ x)
private lemma perm (l : List ℕ) : (sorted l).Perm l := mergeSort_perm _ _
private lemma ord_sort (l : List ℕ) : ord (sorted l) := pairwise_mergeSort' _ _
private lemma sort_eq {u v : List ℕ} (h : u.Perm v) : sorted u=sorted v :=
  ((perm u).trans (h.trans (perm v).symm)).eq_of_pairwise' (ord_sort _) (ord_sort _)
private lemma sort_self {l : List ℕ} (h : ord l) : sorted l=l := List.mergeSort_eq_self _ h
private lemma sort_head (a : ℕ) (l : List ℕ) (h : ∀ z∈l, a ≤ z) :
    sorted (a::l)=a::sorted l := by
  apply ((perm _).trans ((perm l).cons a).symm).eq_of_pairwise' (ord_sort _)
  exact pairwise_cons.mpr ⟨fun z hz ↦ h z ((perm l).mem_iff.mp hz),ord_sort _⟩
private lemma rank_sorted (x : ℕ) (l : List ℕ) : rank x (sorted l)=rank x l :=
  (perm l).countP_congr (fun _ _ ↦ rfl)
private lemma rank_cons (x a : ℕ) (l : List ℕ) : rank x (a::l)=rank x l + (if a<x then 1 else 0) := by
  simp [rank,countP_cons]
private lemma rank_empty_above (x : ℕ) (l : List ℕ) (h : ∀ y∈l,x ≤ y) : rank x l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [rank_cons,ih (fun y hy ↦ h y (by simp [hy])), if_neg (by have := h a (by simp); omega),add_zero]

private lemma rank_bounds (x w : ℕ) (l : List ℕ) :
    (w<x → pos w l ≤ rank x l) ∧ (x ≤ w → (if x∈l then 1 else 0)+rank x l ≤ pos w l) := by
  induction l with
  | nil => simp [rank]
  | cons a l ih =>
    simp only [countP_cons,rank_cons,mem_cons,decide_eq_true_eq]
    constructor
    · intro h; have H := ih.1 h; dsimp only [pos] at H; split_ifs <;> omega
    · intro h; have H := ih.2 h; dsimp only [pos] at H
      by_cases hx : x∈l <;> by_cases he : x=a <;> simp only [hx,he,or_true,or_false,if_true,if_false] at H ⊢ <;> split_ifs <;> omega

/-- A leaf heavier than both selected nodes keeps its depth. -/
private lemma skip (a b x : ℕ) (l : List ℕ) (ha : a<x) (hb : b<x) (hx : x∈l) :
    depth (a::b::l) (rank x (a::b::l))=
      depth (sorted ((a+b)::l)) (rank x (sorted ((a+b)::l))) := by
  rw [depth,rank_cons,rank_cons,if_pos ha,if_pos hb,if_neg (by omega),rank_sorted,rank_cons]
  by_cases h : a+b<x
  · rw [if_pos h,if_neg (by have H := (rank_bounds x (a+b) l).1 h; dsimp only [pos] at H; omega)]
    congr 1
  · have L := (rank_bounds x (a+b) l).2 (by omega)
    rw [if_pos hx] at L
    dsimp only [pos] at L
    rw [if_neg h,if_pos (by omega)]; congr 1

private def fifo : ℕ → ℕ → ℕ
  | 0,_ | 1,_ => 0
  | m+2,k => if k<2 then 1+fifo (m+1) m else fifo (m+1) (k-2)

private def bounded (l : List ℕ) := ∀ a∈l, ∀ b∈l, b ≤ 2*a

private lemma fifo_depth (l : List ℕ) (k : ℕ) (hk : k<l.length) (ho : ord l) (hc : bounded l) :
    depth l k=fifo l.length k := by
  match l with
  | [] | [_] => simp [depth,fifo]
  | a::b::l =>
    have hab := (pairwise_cons.mp ho).1 b (by simp)
    obtain ⟨hb,hl⟩ := pairwise_cons.mp (pairwise_cons.mp ho).2
    have top (y : ℕ) (hy : y∈l) : y ≤ a+b := by
      have := hc a (by simp) y (by simp [hy]); omega
    have ho' : ord (l++[a+b]) := pairwise_append.mpr ⟨hl,by simp,by simpa using top⟩
    have S : sorted ((a+b)::l)=l++[a+b] := (sort_eq (show ((a+b)::l).Perm (l++[a+b]) from perm_append_comm (l₁:=[a+b]) (l₂:=l))).trans (sort_self ho')
    have R : pos (a+b) l=l.length := by
      apply List.countP_eq_length.mpr; intro y hy; simpa using top y hy
    have hc' : bounded (l++[a+b]) := by
      intro u hu v hv; simp only [mem_append,mem_singleton] at hu hv
      rcases hu with hu|rfl <;> rcases hv with hv|rfl
      · exact hc u (by simp [hu]) v (by simp [hv])
      · have := hb _ hu; omega
      · have := top v hv; omega
      · omega
    simp only [length_cons] at hk ⊢
    dsimp only [pos] at R
    rw [depth,S,R,fifo]
    by_cases hm : k<2
    · rw [if_pos hm,if_pos hm,fifo_depth (l++[a+b]) l.length (by simp) ho' hc']
      simp
    · rw [if_neg hm,if_neg hm,if_pos (by omega)]
      rw [fifo_depth (l++[a+b]) (k-2) (by simp; omega) ho' hc']; simp
termination_by l.length
decreasing_by all_goals simp


private lemma pop_fifo (m k : ℕ) (hm : 2 ≤ m) :
    fifo m k=if k<2 then 1+fifo (m-1) (m-2) else fifo (m-1) (k-2) := by
  obtain ⟨r,H⟩ : ∃ r,m=r+2 := ⟨m-2,by omega⟩
  subst m; simp [fifo]

private lemma fifo_cut (h s k : ℕ) (hs : s<2^h) (hk : k<2^h+s) :
    fifo (2^h+s) k=h+(if k<2*s then 1 else 0) := by
  induction h generalizing s k with
  | zero => have H : s=0 := by norm_num at hs; omega
            subst s; simp [fifo]
  | succ h ih =>
    induction s generalizing k with
    | zero =>
      let A := 2^h
      have hp : 0<A := by dsimp [A]; positivity
      have eq : 2^(h+1)=2*A := by dsimp [A]; ring
      rw [eq,add_zero,pop_fifo _ _ (by omega),show 2*A-1=A+(A-1) by omega]
      have small : A-1<2^h := by change A-1<A; omega
      by_cases H : k<2
      · rw [if_pos H,ih (A-1) (2*A-2) small (by change 2*A-2<A+(A-1); omega),
          if_neg (by omega)]; simp; omega
      · have hx : k<2*A := by simpa [eq] using hk
        rw [if_neg H,ih (A-1) (k-2) small (by change k-2<A+(A-1); omega),
          if_pos (by omega)]; simp
    | succ s prev =>
      let A := 2^(h+1)
      have ha : 0<A := by dsimp [A]; positivity
      change s+1<A at hs
      change k<A+(s+1) at hk
      change fifo (A+(s+1)) k=_ 
      rw [pop_fifo _ _ (by omega),show A+(s+1)-1=A+s by omega]
      by_cases H : k<2
      · rw [if_pos H,prev (A+(s+1)-2) (by omega) (by change _<A+s; omega),
          if_neg (by omega),if_pos (by omega)]; omega
      · rw [if_neg H,prev (k-2) (by omega) (by change _<A+s; omega)]
        by_cases h₀ : k-2<2*s
        · rw [if_pos h₀,if_pos (by omega)]
        · rw [if_neg h₀,if_neg (by omega)]


private abbrev leaves (t s : ℕ) := range' (3*t+1) s
private abbrev parents (t : ℕ) := range' (3*t+3) t 3
private abbrev shifted (t : ℕ) := range' (3*t+6) t 3
private def state (t s : ℕ) := sorted (leaves t s++parents t)
private def target (q : List ℕ) (x : ℕ) := depth q (rank x q)

private lemma to_back (w : ℕ) (l p : List ℕ) :
    sorted (w::sorted (l++p)) = sorted (l++(p++[w])) := by
  apply sort_eq
  rw [←append_assoc]
  exact ((perm _).cons w).trans (show (w::(l++p)).Perm ((l++p)++[w]) from perm_append_comm (l₁:=[w]))

private lemma min_append {x a b s t u : ℕ} (ha : x ≤ a) (hb : x ≤ b) :
    ∀ z∈range' a s ++ range' b t u, x ≤ z := by
  intro z hz; rcases mem_append.mp hz with h|h
  · exact ha.trans (left_le_of_mem_range' h)
  · exact hb.trans (left_le_of_mem_range' h)

private lemma first (t s : ℕ) : state t (s+2) =
    (3*t+1)::(3*t+2)::sorted (range' (3*t+3) s++parents t) := by
  change sorted (leaves t (s+2)++parents t)=_
  simp only [leaves,range'_succ,cons_append]
  rw [sort_head _ _ (by intro z hz; rcases mem_cons.mp hz with rfl|h
                        · omega
                        · exact min_append (by omega) (by omega) z h)]
  rw [sort_head _ _ (min_append (by omega) (by omega))]

private lemma mid (t s : ℕ) :
    sorted (((3*t+1)+(3*t+2))::sorted (range' (3*t+3) s++parents t))=
      sorted (range' (3*t+3) s++range' (3*t+3) (t+1) 3) := by
  rw [to_back,range'_concat (s:=3*t+3) (n:=t) (step:=3)]
  congr 4; omega

private lemma after (t s : ℕ) :
    sorted (range' (3*t+3) (s+1)++range' (3*t+3) (t+1) 3)=
      (3*t+3)::(3*t+3)::sorted (range' (3*t+4) s++shifted t) := by
  simp only [range'_succ,cons_append]
  rw [sort_eq (perm_middle.cons (3*t+3))]
  rw [sort_head _ _ (by intro z hz; rcases mem_cons.mp hz with rfl|h
                        · omega
                        · exact min_append (by omega) (by omega) z h)]
  rw [sort_head _ _ (min_append (by omega) (by omega))]

private lemma next_state (t s : ℕ) :
    sorted (((3*t+3)+(3*t+3))::sorted (range' (3*t+4) s++shifted t))=state (t+1) s := by
  rw [to_back,state]
  have H : parents (t+1)=shifted t++[(3*t+3)+(3*t+3)] := by
    dsimp only [parents,shifted]; rw [range'_concat]; congr 2; omega
  rw [H,show leaves (t+1) s=range' (3*t+4) s by dsimp only [leaves]; congr 1]

private lemma block (t s x : ℕ) (lo : 3*t+3<x) (hi : x ≤ 3*t+3+s) :
    target (state t (s+3)) x=target (state (t+1) s) x := by
  have h₁ : x∈range' (3*t+3) (s+1) := mem_range'_1.mpr ⟨by omega,by omega⟩
  have h₂ : x∈range' (3*t+4) s := mem_range'_1.mpr ⟨by omega,by omega⟩
  rw [show s+3=(s+1)+2 by omega,first]
  simp only [target]
  rw [skip _ _ _ _ (by omega) (by omega) (by apply (perm _).mem_iff.mpr; exact mem_append_left _ h₁),
    mid,after,skip _ _ _ _ lo lo (by apply (perm _).mem_iff.mpr; exact mem_append_left _ h₂),next_state]

private lemma rank_range (s l x : ℕ) (lo : s ≤ x) (hi : x ≤ s+l) :
    rank x (range' s l)=x-s := by
  induction l generalizing s with
  | zero => simp only [range'_zero,rank,countP_nil]; omega
  | succ l ih =>
    rw [range'_succ,rank_cons]
    by_cases H : s<x
    · rw [if_pos H,ih (s+1) (by omega) (by omega)]; omega
    · rw [if_neg H,rank_empty_above x _ (fun y hy ↦ by have := left_le_of_mem_range' hy; omega)]; omega

private lemma unroll (t s x : ℕ) (lo : 3*t<x) (hi : x ≤ 3*t+s) :
    hcl (3*t+s) x=target (state t s) x := by
  induction t generalizing s with
  | zero =>
    simp only [mul_zero,zero_add] at *
    change depth _ (x-1)=target (sorted (range' 1 s++[])) x
    rw [append_nil,sort_self (pairwise_le_range' 1),target,rank_range 1 s x (by omega) (by omega)]
  | succ t ih =>
    rw [show 3*(t+1)+s=3*t+(s+3) by omega,ih (s+3) (by omega) (by omega),block t s x (by omega) (by omega)]


private lemma parent_bounds (t y : ℕ) :
    (y∈parents t → 3*t+3 ≤ y ∧ y ≤ 6*t) ∧
    (y∈shifted t → 3*t+6 ≤ y ∧ y ≤ 6*t+3) := by
  constructor <;> intro hy <;> obtain ⟨j,hj,rfl⟩ := mem_range'.mp hy <;> omega

private lemma third (t : ℕ) : state t 3=(3*t+1)::(3*t+2)::(3*t+3)::parents t := by
  rw [show 3=1+2 by decide,first]
  simp only [range'_succ,range'_zero,cons_append,nil_append]
  rw [sort_head _ _ (fun y hy ↦ ((parent_bounds t y).1 hy).1),sort_self (pairwise_le_range' 3)]

private lemma last3 (t : ℕ) (ht : 0<t) (i : ℕ) (hi : i ≤ 2) :
    hcl (3*t+3) (3*t+1+i)=fifo (t+3) i := by
  let q := (3*t+1)::(3*t+2)::(3*t+3)::parents t
  have Q : state t 3=q := third t
  have ho : ord q := Q ▸ ord_sort _
  have nlen : q.length=t+3 := by simp [q,parents]
  have hb : bounded q := by
    have L (u : ℕ) (hu : u∈q) : 3*t+1 ≤ u ∧ u ≤ 6*t+2 := by
      simp only [q,mem_cons] at hu
      rcases hu with rfl|rfl|rfl|h <;> first | omega | have := (parent_bounds t u).1 h; omega
    intro u hu v hv; have := L u hu; have := L v hv; omega
  have hr : rank (3*t+1+i) q=i := by
    have H : rank (3*t+1+i) (parents t)=0 := rank_empty_above _ _ (fun z hz ↦ by have := ((parent_bounds t z).1 hz).1; omega)
    simp only [q,rank_cons,H]; split_ifs <;> omega
  rw [unroll t 3 _ (by omega) (by omega),Q,target,hr,fifo_depth q i (by rw [nlen]; omega) ho hb,nlen]

private lemma last4 (t : ℕ) (i : ℕ) (hi : i ≤ 1) :
    hcl (3*t+4) (3*t+3+i)=fifo (t+3) (2*i) := by
  let x := 3*t+3+i
  let q := (3*t+3)::(3*t+3)::(3*t+4)::shifted t
  have Q : sorted (range' (3*t+3) 2++range' (3*t+3) (t+1) 3)=q := by
    rw [show 2=1+1 by decide,after]
    simp only [range'_succ,range'_zero,cons_append,nil_append,q]
    rw [sort_head _ _ (fun y hy ↦ by have := ((parent_bounds t y).2 hy).1; omega),sort_self (pairwise_le_range' 3)]
  have ho : ord q := Q ▸ ord_sort _
  have nlen : q.length=t+3 := by simp [q,shifted]
  have hb : bounded q := by
    have L (u : ℕ) (hu : u∈q) : 3*t+3 ≤ u ∧ u ≤ 6*t+6 := by
      simp only [q,mem_cons] at hu
      rcases hu with rfl|rfl|rfl|h <;> first | omega | have := (parent_bounds t u).2 h; omega
    intro u hu v hv; have := L u hu; have := L v hv; omega
  have hr : rank x q=2*i := by
    have H : rank x (shifted t)=0 := rank_empty_above _ _ (fun z hz ↦ by dsimp [x]; have := ((parent_bounds t z).2 hz).1; omega)
    simp only [q,rank_cons,H,x]; split_ifs <;> omega
  change hcl (3*t+4) x=_
  rw [unroll t 4 x (by dsimp [x]; omega) (by dsimp [x]; omega),show 4=2+2 by decide,first,target]
  have hx : x∈range' (3*t+3) 2 := mem_range'_1.mpr (by dsimp [x]; omega)
  rw [skip _ _ x _ (by dsimp [x]; omega) (by dsimp [x]; omega)
        (by apply (perm _).mem_iff.mpr; exact mem_append_left _ hx),mid,Q,hr,
      fifo_depth q _ (by rw [nlen]; omega) ho hb,nlen]

private lemma last2 (t : ℕ) : hcl (3*t+2) (3*t+2)=hcl (3*t+2) (3*t+1) := by
  have H (i : ℕ) (hi : i ≤ 1) : hcl (3*t+2) (3*t+1+i)=
      1+depth (sorted (((3*t+1)+(3*t+2))::parents t)) (pos ((3*t+1)+(3*t+2)) (parents t)) := by
    rw [unroll t 2 _ (by omega) (by omega),show 2=0+2 by decide,first]
    simp only [range'_zero,nil_append,sort_self (pairwise_le_range' 3),target,depth]
    have R : rank (3*t+1+i) (parents t)=0 := rank_empty_above _ _ (fun z hz ↦ by have := ((parent_bounds t z).1 hz).1; omega)
    simp only [rank_cons,R]; split_ifs <;> first | rfl | omega
  exact (H 1 (by decide)).trans (H 0 (by decide)).symm

private lemma distinguish (m i : ℕ) (hm : 3 ≤ m) (hi : i<2) :
    fifo m 2 < fifo m i ↔ ∃ h : ℕ, 1 ≤ h ∧ m=2^h+1 := by
  constructor
  · let h := m.log2
    let A := 2^h
    have hA : A ≤ m := Nat.log2_self_le (by omega)
    have hl : m<2*A := by
      have := Nat.lt_log2_self (n:=m); simpa [A,h,pow_succ,Nat.mul_comm] using this
    let s := m-A
    have E : m=A+s := by dsimp [s]; omega
    have hs : s<2^h := by change s<A; dsimp [s]; omega
    have H (k : ℕ) (hk : k < m) : fifo m k=h+(if k<2*s then 1 else 0) := by
      conv_lhs => rw [E]
      exact fifo_cut h s k hs (by change k<A+s; omega)
    rw [H 2 (by omega),H i (by omega)]
    intro hd
    have s1 : s=1 := by split_ifs at hd <;> omega
    refine ⟨h,?_,by change m=A+1; omega⟩
    by_contra! hh
    have : h=0 := by omega
    have : A=1 := by simp [A,this]
    omega
  · rintro ⟨h,hh,rfl⟩
    have hp : 1<2^h := one_lt_pow₀ (by decide) (by omega)
    rw [fifo_cut h 1 2 hp (by omega),fifo_cut h 1 i hp (by omega),
      if_neg (by decide),if_pos (by omega)]; omega

private lemma cut3 (t : ℕ) : qualifies (3*t+3) ↔ ∃ h : ℕ, 1 ≤ h ∧ t+3=2^h+1 := by
  by_cases H : t=0
  · subst t
    constructor
    · intro _; exact ⟨1,by decide,by decide⟩
    · intro _
      change 3 ≤ 3 ∧ depth [1,2,3] 2 < depth [1,2,3] 1
      constructor
      · decide
      · norm_num [depth,sorted,List.mergeSort,List.countP_cons]
  · rw [qualifies,and_iff_right (by omega),show 3*t+3-1=3*t+1+1 by omega,
      show 3*t+3=3*t+1+2 by omega]
    rw [last3 t (by omega) 2 (by decide),last3 t (by omega) 1 (by decide),distinguish _ _ (by omega) (by decide)]

private lemma cut4 (t : ℕ) : qualifies (3*t+4) ↔ ∃ h : ℕ, 1 ≤ h ∧ t+3=2^h+1 := by
  have H := last4 t 1 (by decide)
  have H' := last4 t 0 (by decide)
  change hcl (3*t+4) (3*t+4)=fifo (t+3) 2 at H
  change hcl (3*t+4) (3*t+3)=fifo (t+3) 0 at H'
  rw [qualifies,and_iff_right (by omega),show 3*t+4-1=3*t+3 by omega,H,H',distinguish _ _ (by omega) (by decide)]

private theorem classify (n : ℕ) : qualifies n ↔ ∃ h, 1 ≤ h ∧ (n=3*2^h-3 ∨ n=3*2^h-2) := by
  constructor
  · intro hq
    have ⟨h3,hd⟩ := hq
    rcases (show (∃ t, n=3*t+3) ∨ (∃ t,n=3*t+4) ∨ (∃ t,n=3*t+2) by
      by_cases h : n%3=0
      · exact Or.inl ⟨(n-3)/3,by omega⟩
      by_cases h' : n%3=1
      · exact Or.inr (Or.inl ⟨(n-4)/3,by omega⟩)
      · exact Or.inr (Or.inr ⟨n/3,by omega⟩)) with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
    · obtain ⟨r,hr,H⟩ := (cut3 t).mp hq; exact ⟨r,hr,Or.inl (by omega)⟩
    · obtain ⟨r,hr,H⟩ := (cut4 t).mp hq; exact ⟨r,hr,Or.inr (by omega)⟩
    · rw [show 3*t+2-1=3*t+1 by omega,last2 t] at hd; omega
  · rintro ⟨r,hr,h₀|h₁⟩
    all_goals have hh : 1<2^r := one_lt_pow₀ (by decide) (by omega)
    · rw [show n=3*(2^r-2)+3 by omega]; exact (cut3 _).mpr ⟨r,hr,by omega⟩
    · rw [show n=3*(2^r-2)+4 by omega]; exact (cut4 _).mpr ⟨r,hr,by omega⟩


private def seq (l : ℕ) := 3*2^(l/2+1)-3+l%2

private lemma seq_pairs (j : ℕ) :
    seq (2*j)=3*2^(j+1)-3 ∧ seq (2*j+1)=3*2^(j+1)-2 := by
  have hp : 0<2^(j+1) := by positivity
  simp [seq,show (2*j+1)/2=j by omega]; omega

private lemma seq_mono : StrictMono seq := by
  apply strictMono_nat_of_lt_succ; intro i
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with h|h
  · let j := i/2
    change i=2*j at h
    rw [h,(seq_pairs j).1,(seq_pairs j).2]
    have : 0<2^(j+1) := by positivity
    omega
  · let j := i/2
    change i=2*j+1 at h
    rw [h,show 2*j+1+1=2*(j+1) by omega,(seq_pairs j).2,(seq_pairs (j+1)).1,pow_succ _ (j+1)]
    have : 0<2^(j+1) := by positivity
    omega

private lemma enumerated (l : ℕ) : Nat.nth qualifies l=seq l := by
  have S : Set.range seq=Set.ofPred qualifies := by
    ext x; change (∃ i, seq i=x) ↔ qualifies x
    rw [classify]
    constructor
    · rintro ⟨i,rfl⟩; let j:=i/2
      rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with h|h
      · exact ⟨j+1,by omega,Or.inl (h ▸ (seq_pairs j).1)⟩
      · exact ⟨j+1,by omega,Or.inr (h ▸ (seq_pairs j).2)⟩
    · rintro ⟨h,hh,hx|hx⟩
      · exact ⟨2*(h-1), by rw [(seq_pairs _).1,show h-1+1=h by omega,hx]⟩
      · exact ⟨2*(h-1)+1, by rw [(seq_pairs _).2,show h-1+1=h by omega,hx]⟩
  have inf : (Set.ofPred qualifies).Infinite := by rw [←S]; exact Set.infinite_range_of_injective seq_mono.injective
  apply Eq.symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=qualifies) seq _ _ (seq_mono.strictMonoOn _) (by intro hf; exact False.elim (inf hf))
  · intro y hy; obtain ⟨i,hi⟩ := S.symm ▸ hy
    exact ⟨i,by intro hf; exact False.elim (inf hf),hi⟩
  · intro i _; exact S ▸ Set.mem_range_self i

private lemma pair (j : ℕ) : a (2*j+3)=3*2^(j+1)-3 ∧ a (2*j+4)=3*2^(j+1)-2 := by
  simp only [a,if_neg (by omega : ¬2*j+3<3),if_neg (by omega : ¬2*j+4<3),
    show 2*j+3-3=2*j by omega,show 2*j+4-3=2*j+1 by omega,enumerated]
  exact seq_pairs j

private lemma companion (k : ℕ) (hk : 2 ≤ k) :
    a (2*k)=3*2^(k-1)-2 ∧ a (2*k-1)=3*2^(k-1)-3 := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
  rw [show 2*(j+2)=2*j+4 by omega,show 2*j+4-1=2*j+3 by omega]
  exact ⟨(pair j).2,(pair j).1⟩

private lemma cast_pairs (j : ℕ) :
    (a (2*j+3):ℤ)=3*2^(j+1)-3 ∧ (a (2*j+4):ℤ)=3*2^(j+1)-2 := by
  have h : 3 ≤ 3*2^(j+1) := by
    have hp : 0<2^(j+1) := by positivity
    omega
  rw [(pair j).1,(pair j).2,Nat.cast_sub h,Nat.cast_sub (by omega : 2 ≤ 3*2^(j+1))]
  push_cast; exact ⟨rfl,rfl⟩

private lemma recur (n : ℕ) (hn : 6<n) : (a n:ℤ)=3*a (n-2)-2*a (n-4) := by
  let j := (n-7)/2
  rcases (show n=2*j+7 ∨ n=2*j+8 by dsimp [j]; omega) with h|h
  · rw [show n=2*(j+2)+3 by omega,(cast_pairs _).1,show 2*(j+2)+3-2=2*(j+1)+3 by omega,
      show 2*(j+2)+3-4=2*j+3 by omega,(cast_pairs _).1,(cast_pairs _).1]
    ring
  · rw [show n=2*(j+2)+4 by omega,(cast_pairs _).2,show 2*(j+2)+4-2=2*(j+1)+4 by omega,
      show 2*(j+2)+4-4=2*j+4 by omega,(cast_pairs _).2,(cast_pairs _).2]
    ring

open PowerSeries in
private lemma series : (let x : PowerSeries ℤ := X
   PowerSeries.mk (fun n ↦ (a n:ℤ))*((1-x)*(1+x)*(1-2*x^2))=x^3*(3+4*x-2*x^3)) := by
  let f := mk (fun n ↦ (a n:ℤ))
  let x := (X:PowerSeries ℤ)
  have H : f*((1-x)*(1+x)*(1-2*x^2))=f-C (3:ℤ)*(f*x^2)+C (2:ℤ)*(f*x^4) := by simp; ring
  have N : x^3*(3+4*x-2*x^3)=C (3:ℤ)*x^3+C (4:ℤ)*x^4-C (2:ℤ)*x^6 := by simp; ring
  change f*_=_
  rw [H,N]; ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_C,x,f,coeff_mk]
  by_cases hn : 7 ≤ n
  · simp (disch:=omega) only [if_pos,if_neg,sub_zero,add_zero]
    linarith only [recur n (by omega)]
  · interval_cases n <;> norm_num [a,enumerated,seq]

private lemma closed (n : ℕ) (hn : 2<n) :
    (a n:ℝ)= -5/2+(-1:ℝ)^n/2+
    3*(2:ℝ)^(((n:ℝ)-5)/2)*(2-2*(-1:ℝ)^n+Real.sqrt 2+(-1:ℝ)^n*Real.sqrt 2) := by
  let j := (n-3)/2
  rcases (show n=2*j+3 ∨ n=2*j+4 by dsimp [j]; omega) with h|h
  · have P : (a (2*j+3):ℝ)=3*2^(j+1)-3 := by exact_mod_cast (cast_pairs j).1
    rw [h,P]
    norm_num [pow_add,pow_mul]
    rw [show ((2:ℝ)*j+3-5)/2=j-1 by ring,Real.rpow_sub (by norm_num),Real.rpow_natCast,
      Real.rpow_one]; ring
  · have P : (a (2*j+4):ℝ)=3*2^(j+1)-2 := by exact_mod_cast (cast_pairs j).2
    rw [h,P]
    norm_num [pow_add,pow_mul]
    rw [show ((2:ℝ)*j+4-5)/2=j-1/2 by ring,Real.rpow_sub (by norm_num),
      Real.rpow_natCast,←Real.sqrt_eq_rpow]
    have hs : Real.sqrt 2≠0 := by positivity
    field_simp; ring

theorem result : OMA.S_oeis_a126269.Statement :=
  ⟨classify,companion,series,recur,closed⟩

end Huffman

theorem OMA.solution : type_of% @OMA.S_oeis_a126269.main := Huffman.result
