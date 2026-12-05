import OMAStatements.S_oeis_a345716

-- Credit: @my-other-github-account. Single-file port of our independently checked proof:
-- https://github.com/my-other-github-account/oeis-a345716-proof/tree/b7b9490576ec80e43c6aea6de7da440193c65a32

-- Geometry.lean
namespace Rook
abbrev Pt := Nat × Nat × Nat
def board (n : Nat) (p : Pt) := p.1+p.2.1+p.2.2<n
def line (p q : Pt) := (p.1=q.1 ∧ p.2.1=q.2.1) ∨ (p.1=q.1 ∧ p.2.2=q.2.2) ∨ (p.2.1=q.2.1 ∧ p.2.2=q.2.2)
def shift (m : Nat) (p : Pt) : Pt := (m+p.1,m+p.2.1,m+p.2.2)
def covers (S : List Pt) (p : Pt) := ∃ q ∈ S, line q p
instance (p q : Pt) : Decidable (line p q) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (n : Nat) (p : Pt) : Decidable (board n p) := inferInstanceAs (Decidable (_ < _))
instance (S : List Pt) (p : Pt) : Decidable (covers S p) := List.decidableBEx _ _
 lemma shiftedCoverage {S : List Pt} {c m x y z : Nat}
    (seed : ∀ p, board (2*c) p → covers S p)
    (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) (h : x+y+z < 3*m+2*c) :
    covers (S.map (shift m)) (x,y,z) := by
  obtain ⟨q,hq,hl⟩ := seed (x-m,y-m,z-m) (by simp [board]; omega)
  refine ⟨shift m q, List.mem_map.mpr ⟨q,hq,rfl⟩, ?_⟩
  simp only [line,shift] at hl ⊢
  rcases hl with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

-- Seeds.lean
def checked (n : Nat) (S : List Pt) := ∀ x ∈ List.range n, ∀ y ∈ List.range n, ∀ z ∈ List.range n, board n (x,y,z) → covers S (x,y,z)
instance (n : Nat) (S : List Pt) : Decidable (checked n S) := List.decidableBAll _ _
lemma fromCheck {n S} (hc : checked n S) (p : Pt) (hp : board n p) : covers S p := by
  obtain ⟨x,y,z⟩ := p
  have h : x+y+z<n := hp
  exact hc x (List.mem_range.mpr (by omega)) y (List.mem_range.mpr (by omega)) z (List.mem_range.mpr (by omega)) hp
def S3 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0)]
lemma seed3 : checked 6 S3 := by decide_cbv
def S4 : List Pt := [(0, 0, 2), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0), (1, 2, 2), (2, 1, 2), (2, 2, 1), (0, 3, 3), (3, 0, 3), (3, 3, 0)]
lemma seed4 : checked 8 S4 := by decide_cbv
def S5 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0), (0, 3, 3), (1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (0, 4, 4), (4, 0, 4), (4, 4, 0)]
lemma seed5 : checked 10 S5 := by decide_cbv
def plus (m i k : Nat) := if i+k<m then i+k else i+k-m
def diff (m i j : Nat) := if i≤j then j-i else m+j-i
def A (a k : Nat) := if k<a then 2*k else 2*(k-a)+1
def Ai (v : Nat) (a : Nat) := if v%2=0 then v/2 else a+v/2
def B (a k : Nat) := if k<a then k else if k+1<2*a then k+1 else a
def Bi (a v : Nat) := if v<a then v else if v=a then 2*a-1 else v-1
lemma plus_lt {m i k} (hi : i<m) (hk : k<m) : plus m i k < m := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma diff_lt {m i j} (hi : i<m) (hj : j<m) : diff m i j < m := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma plus_diff {m i j} (hi : i<m) (hj : j<m) : plus m i (diff m i j) = j := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma diff_plus {m i k} (hi : i<m) (hk : k<m) : diff m i (plus m i k) = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma A_lt {a k} (hk : k<2*a) : A a k < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Ai_lt {a v} (hv : v<2*a) : Ai v a < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma A_Ai {a v} (hv : v<2*a) : A a (Ai v a) = v := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Ai_A {a k} (hk : k<2*a) : Ai (A a k) a = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma B_lt {a k} (hk : k<2*a) : B a k < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Bi_lt {a v} (hv : v<2*a) : Bi a v < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma B_Bi {a v} (hv : v<2*a) : B a (Bi a v) = v := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Bi_B {a k} (hk : k<2*a) : Bi a (B a k) = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma link {a k i} (hk : k+1<2*a) (hi : i<2*a) :
 plus (2*a) (plus (2*a) i k) (B a k) = plus (2*a) i (A a k) := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)

-- Grid.lean
-- Tail transposition in [0,m+c); exchange the final c inner positions with the outer c.
def swap (m c i : Nat) := if i<m-c then i else if i<m then i+c else i-c
lemma swap_lt {m c i} (hc : c≤m) (hi : i<m+c) : swap m c i<m+c := by unfold swap; grind
 lemma swap_inv {m c i} (hc : c≤m) (hi : i<m+c) : swap m c (swap m c i) = i := by unfold swap; grind +splitIte
-- Identity extension of a permutation; each row/column on an inner axis has this form.
def ext (m : Nat) (f : Nat → Nat) (i : Nat) := if i<m then f i else i
 lemma ext_lt {m c i f} (hf : ∀ j, j<m → f j<m) (hi : i<m+c) : ext m f i<m+c := by unfold ext; split <;> grind
 lemma ext_inv {m i f g} (hf : ∀ j, j<m → f j<m) (hg : ∀ j, j<m → g (f j)=j) : ext m g (ext m f i)=i := by unfold ext; grind +splitIte
 lemma readCol {m i j} (hi : i<m) (hj : j<m) : diff m (diff m i j) j=i := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
def permute (m c : Nat) (key sym : Nat → Nat) (j : Nat) := ext m sym (swap m c (ext m key j))
lemma permute_inv {m c i f g h l} (hc : c≤m) (hi : i<m+c)
    (hf : ∀ j, j<m → f j<m) (hg : ∀ j, j<m → g (f j)=j)
    (hh : ∀ j, j<m → h j<m) (hl : ∀ j, j<m → l (h j)=j) :
    permute m c l g (permute m c f h i)=i := by
  unfold permute
  rw [ext_inv hh hl, swap_inv hc (ext_lt hf hi), ext_inv hf hg]

-- Latin.lean
def row (a c x y : Nat) := permute (2*a) c (diff (2*a) x) (fun k => plus (2*a) x (A a k)) y
def col (a c x y : Nat) := permute (2*a) c (fun i => diff (2*a) i y) (fun k => plus (2*a) y (B a k)) x
-- Both descriptions of the same interior cell.
lemma agree {a c x y} (hc : 0<c) (hx : x<2*a) (hy : y<2*a) : row a c x y=col a c x y := by
  let k := diff (2*a) x y
  have hk : k<2*a := diff_lt hx hy
  have eqy : plus (2*a) x k=y := plus_diff hx hy
  simp only [row,col,permute,ext,if_pos hx,if_pos hy]
  change (if swap (2*a) c k < 2*a then _ else _) = _
  by_cases h : k<2*a-c
  · have hs : swap (2*a) c k=k := by simp [swap,h]
    have hh := link (i:=x) (a:=a) (k:=k) (by omega) hx
    rw [eqy] at hh
    change (if swap (2*a) c k < 2*a then _ else _) = (if swap (2*a) c k < 2*a then _ else _)
    change (if swap (2*a) c k < 2*a then plus (2*a) x (A a (swap (2*a) c k)) else swap (2*a) c k) = (if swap (2*a) c k < 2*a then plus (2*a) y (B a (swap (2*a) c k)) else swap (2*a) c k)
    simp only [hs,if_pos hk]; exact hh.symm
  · have hh : ¬ k+c<2*a := by omega
    change (if swap (2*a) c k < 2*a then _ else _) = (if swap (2*a) c k < 2*a then _ else _)
    simp [swap,h,hk,hh]
def rowInv (a c x : Nat) := permute (2*a) c (fun z => Ai (diff (2*a) x z) a) (plus (2*a) x)
def colInv (a c y : Nat) := permute (2*a) c (fun z => Bi a (diff (2*a) y z)) (fun k => diff (2*a) k y)
lemma row_left {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : rowInv a c x (row a c x y)=y := by
  apply permute_inv hc hy (fun j hj => diff_lt hx hj) (fun j hj => plus_diff hx hj) (fun j hj => plus_lt hx (A_lt hj))
  intro j hj; simp only [diff_plus hx (A_lt hj),Ai_A hj]
lemma row_right {a c x z} (hc : c≤2*a) (hx : x<2*a) (hz : z<2*a+c) : row a c x (rowInv a c x z)=z := by
  apply permute_inv hc hz (fun j hj => Ai_lt (diff_lt hx hj)) _ (fun j hj => plus_lt hx hj) (fun j hj => diff_plus hx hj)
  intro j hj; simp only [A_Ai (diff_lt hx hj),plus_diff hx hj]
lemma col_left {a c x y} (hc : c≤2*a) (hx : x<2*a+c) (hy : y<2*a) : colInv a c y (col a c x y)=x := by
  apply permute_inv hc hx (fun j hj => diff_lt hj hy) (fun j hj => readCol hj hy) (fun j hj => plus_lt hy (B_lt hj))
  intro j hj; simp only [diff_plus hy (B_lt hj),Bi_B hj]
lemma col_right {a c y z} (hc : c≤2*a) (hy : y<2*a) (hz : z<2*a+c) : col a c (colInv a c y z) y=z := by
  apply permute_inv hc hz (fun j hj => Bi_lt (diff_lt hy hj)) _ (fun j hj => diff_lt hj hy) (fun j hj => readCol hj hy)
  intro j hj; simp only [B_Bi (diff_lt hy hj),plus_diff hy hj]

-- Exterior.lean
lemma pBound {m c i f g} (hc : c≤m) (hi : i<m+c) (hf : ∀ j, j<m → f j<m) (hg : ∀ j, j<m → g j<m) : permute m c f g i<m+c := ext_lt hg (swap_lt hc (ext_lt hf hi))
lemma row_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : row a c x y<2*a+c := pBound hc hy (fun j h => diff_lt hx h) (fun j h => plus_lt hx (A_lt h))
lemma rowInv_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : rowInv a c x y<2*a+c := pBound hc hy (fun j h => Ai_lt (diff_lt hx h)) (fun j h => plus_lt hx h)
lemma colInv_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : colInv a c x y<2*a+c := pBound hc hy (fun j h => Bi_lt (diff_lt hx h)) (fun j h => diff_lt h hx)
lemma row_outer {a c x y} (hx : x<2*a) (hy : 2*a≤y) (hd : y<2*a+c) : row a c x y = plus (2*a) x (A a (y-c)) := by
  have h : y-c<2*a := by omega
  simp [row,permute,ext,swap,show ¬y<2*a-c by omega,show ¬y<2*a by omega,h]
lemma col_outer {a c x y} (hx : x<2*a) (hy : 2*a≤y) (hd : y<2*a+c) : col a c y x = plus (2*a) x (B a (y-c)) := by
  have h : y-c<2*a := by omega
  simp [col,permute,ext,swap,show ¬y<2*a-c by omega,show ¬y<2*a by omega,h]
def val (a c x y : Nat) := if x<2*a then row a c x y else col a c x y
def width (a c x : Nat) := if x<2*a then 2*a+c else 2*a
def Q1 (a c : Nat) : List Pt := (List.range (2*a+c)).flatMap fun x => (List.range (width a c x)).map fun y => (x,y,val a c x y)
lemma xy {a c x y z} : (x,y,z) ∈ Q1 a c ↔ x<2*a+c ∧ y<2*a+c ∧ (x<2*a ∨ y<2*a) ∧ val a c x y=z := by
  simp only [Q1,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,width]; grind +splitIte
lemma useRow {a c x y} (hx : x<2*a) : val a c x y=row a c x y := if_pos hx
lemma useCol {a c x y} (hc : 0<c) (hy : y<2*a) : val a c x y=col a c x y := by unfold val; split <;> first | apply agree hc ‹_› hy | rfl

-- Projection.lean
def key (a c i j : Nat) := i<2*a+c ∧ j<2*a+c ∧ (i<2*a ∨ j<2*a)
lemma bounds {a c x y z} (hc : 0<c) (hd : c≤2*a) (h : (x,y,z) ∈ Q1 a c) : key a c x y ∧ key a c x z ∧ key a c y z := by
  obtain ⟨hx,hy,hxy,e⟩ := xy.mp h
  by_cases h1 : x<2*a
  · rw [useRow h1] at e
    have hz := row_bound hd h1 hy
    by_cases h2 : y<2*a
    · unfold key; omega
    · rw [row_outer h1 (by omega) hy] at e
      have := plus_lt h1 (A_lt (show y-c<2*a by omega)); unfold key; omega
  · have h2 : y<2*a := by omega
    rw [useCol hc h2,col_outer h2 (by omega) hx] at e
    have := plus_lt h2 (B_lt (show x-c<2*a by omega)); unfold key; omega
 lemma projXY {a c x y} : (∃ z, (x,y,z) ∈ Q1 a c) ↔ key a c x y := by simp [xy,key]
lemma solveShift {m k z} (hk : k<m) (hz : z<m) : plus m (diff m k z) k=z := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma projXZ {a c x z} (hc : 0<c) (hd : c≤2*a) : (∃ y, (x,y,z) ∈ Q1 a c) ↔ key a c x z := by
  constructor
  · rintro ⟨_,h⟩; exact (bounds hc hd h).2.1
  rintro ⟨hi,hz,hor⟩
  by_cases hx : x<2*a
  · let t := rowInv a c x z
    have ht : t<2*a+c := rowInv_bound hd hx hz
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useRow hx]; exact row_right hd hx hz
  · have hzi : z<2*a := by omega
    have hk := B_lt (show x-c<2*a by omega)
    let t := diff (2*a) (B a (x-c)) z
    have ht : t<2*a := diff_lt hk hzi
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useCol hc ht,col_outer ht (by omega) hi]; exact solveShift hk hzi
lemma projYZ {a c y z} (hc : 0<c) (hd : c≤2*a) : (∃ x, (x,y,z) ∈ Q1 a c) ↔ key a c y z := by
  constructor
  · rintro ⟨_,h⟩; exact (bounds hc hd h).2.2
  rintro ⟨hi,hz,hor⟩
  by_cases hx : y<2*a
  · let t := colInv a c y z
    have ht : t<2*a+c := colInv_bound hd hx hz
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useCol hc hx]; exact col_right hd hx hz
  · have hzi : z<2*a := by omega
    have hk := A_lt (show y-c<2*a by omega)
    let t := diff (2*a) (A a (y-c)) z
    have ht : t<2*a := diff_lt hk hzi
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useRow ht,row_outer ht (by omega) hi]; exact solveShift hk hzi

-- Joined.lean
def tx (d : Nat) (p : Pt) : Pt := (p.1,d+p.2.1,d+p.2.2)
def ty (d : Nat) (p : Pt) : Pt := (d+p.1,p.2.1,d+p.2.2)
def tz (d : Nat) (p : Pt) : Pt := (d+p.1,d+p.2.1,p.2.2)
def joined (a c : Nat) (S H : List Pt) :=
 let d := 2*a+c
 Q1 a c ++ S.map (shift (2*a)) ++ H.map (tx d) ++ H.map (ty d) ++ H.map (tz d)
lemma liftCov {f : Pt → Pt} {H p} (hf : ∀ q r, line q r → line (f q) (f r)) (h : covers H p) : covers (H.map f) (f p) := by
 obtain ⟨q,hq,hl⟩ := h; exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,hf _ _ hl⟩
lemma includeCov {A B : List Pt} {p} (inc : ∀ t ∈ A,t ∈ B) (h : covers A p) : covers B p := by obtain ⟨q,hq,hl⟩ := h; exact ⟨_,inc _ hq,hl⟩
lemma joinedCoverage {a c : Nat} {S H : List Pt} (hc : 0<c) (hd : c≤2*a)
 (seed : ∀ p,board (2*c) p → covers S p) (child : ∀ p,board (2*a) p → covers H p)
 (p : Pt) (hp : board (6*a+2*c) p) : covers (joined a c S H) p := by
 obtain ⟨x,y,z⟩ := p
 change x+y+z<6*a+2*c at hp
 let d := 2*a+c
 by_cases hXY : key a c x y
 · obtain ⟨z₀,h⟩ := (projXY).mpr hXY
   exact ⟨(x,y,z₀),by simp [joined,h],Or.inl ⟨rfl,rfl⟩⟩
 by_cases hXZ : key a c x z
 · obtain ⟨y₀,h⟩ := (projXZ hc hd).mpr hXZ
   exact ⟨(x,y₀,z),by simp [joined,h],Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
 by_cases hYZ : key a c y z
 · obtain ⟨x₀,h⟩ := (projYZ hc hd).mpr hYZ
   exact ⟨(x₀,y,z),by simp [joined,h],Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
 by_cases htx : d≤y ∧ d≤z
 · have h := child (x,y-d,z-d) (by simp [board,d] at *; omega)
   have t := liftCov (f:=tx d) (fun _ _ l => by simpa [tx,line] using l) h
   have e : tx d (x,y-d,z-d)=(x,y,z) := by simp [tx] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 by_cases hty : d≤x ∧ d≤z
 · have h := child (x-d,y,z-d) (by simp [board,d] at *; omega)
   have t := liftCov (f:=ty d) (fun _ _ l => by simpa [ty,line] using l) h
   have e : ty d (x-d,y,z-d)=(x,y,z) := by simp [ty] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 by_cases htz : d≤x ∧ d≤y
 · have h := child (x-d,y-d,z) (by simp [board,d] at *; omega)
   have t := liftCov (f:=tz d) (fun _ _ l => by simpa [tz,line] using l) h
   have e : tz d (x-d,y-d,z)=(x,y,z) := by simp [tz] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 unfold key at hXY hXZ hYZ
 dsimp [d] at htx hty htz
 have t := shiftedCoverage seed (x:=x) (y:=y) (z:=z) (m:=2*a) (by omega) (by omega) (by omega) (by omega)
 exact includeCov (fun _ ht => by simp only [joined,List.mem_append]; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t

-- Cost.lean
lemma rowsLength {a c} (n : Nat) : ((List.range n).flatMap fun x => (List.range (width a c x)).map fun y => (x,y,val a c x y)).length = n*(2*a) + min n (2*a)*c := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [List.range_succ,List.flatMap_append,List.length_append,ih]; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,List.length_range]
   by_cases h : n<2*a
   · simp only [width,h,ite_true,ite_false, Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (show n+1≤2*a by omega)]; grind
   · simp only [width,h,ite_true,ite_false, Nat.min_eq_right (show 2*a≤n by omega),Nat.min_eq_right (show 2*a≤n+1 by omega)]; grind
 lemma extLength (a c : Nat) : (Q1 a c).length = (2*a+c)*(2*a)+(2*a)*c := by unfold Q1; rw [rowsLength,Nat.min_eq_right (by omega)]
 lemma joinedLength (a c S H) : (joined a c S H).length = (2*a+c)*(2*a)+(2*a)*c+S.length+3*H.length := by simp [joined,extLength]; omega

-- CostResidues.lean
def F (n : Nat) := (n*(n+1)+5)/6
 lemma cost6 (n : Nat) : F (n+6)=F n+2*n+7 := by
  have e : (n+6)*(n+6+1)+5 = n*(n+1)+5+(2*n+7)*6 := by grind
  simp [F,e,Nat.add_mul_div_right]; omega
 lemma cost18 (n : Nat) : F (n+18)=F n+6*n+57 := by
  rw [show n+18=n+6+6+6 by omega,cost6,cost6,cost6]; omega
 lemma propagateCost {d h n E : Nat} (hn : n=2*d+h) (start : d*d+3*F h=F n+E) : ∀ k : Nat, (d+6*k)*(d+6*k)+3*F (h+6*k)=F (n+18*k)+E := by
  intro k; induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc h,←Nat.add_assoc n,cost6,cost18]; grind
lemma cost18res (k : Nat) : (6+6*k)*(6+6*k)+3*F (6+6*k)=F (18+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost20res (k : Nat) : (7+6*k)*(7+6*k)+3*F (6+6*k)=F (20+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost22res (k : Nat) : (8+6*k)*(8+6*k)+3*F (6+6*k)=F (22+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost24res (k : Nat) : (8+6*k)*(8+6*k)+3*F (8+6*k)=F (24+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost26res (k : Nat) : (9+6*k)*(9+6*k)+3*F (8+6*k)=F (26+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost28res (k : Nat) : (10+6*k)*(10+6*k)+3*F (8+6*k)=F (28+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost30res (k : Nat) : (11+6*k)*(11+6*k)+3*F (8+6*k)=F (30+18*k)+2 := propagateCost (by decide) (by decide) k
lemma cost32res (k : Nat) : (12+6*k)*(12+6*k)+3*F (8+6*k)=F (32+18*k)+4 := propagateCost (by decide) (by decide) k
lemma cost34res (k : Nat) : (13+6*k)*(13+6*k)+3*F (8+6*k)=F (34+18*k)+6 := propagateCost (by decide) (by decide) k

-- Unique.lean
lemma shiftCancel {m i j k} (hi : i<m) (hj : j<m) (hk : k<m) (e : plus m i k=plus m j k) : i=j := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma rowUnique {a c x z j k} (hc : 0<c) (hd : c≤2*a) (h : (x,j,z) ∈ Q1 a c) (l : (x,k,z) ∈ Q1 a c) : j=k := by
 obtain ⟨x₁,y₁,u₁,e₁⟩ := xy.mp h
 obtain ⟨x₂,y₂,u₂,e₂⟩ := xy.mp l
 by_cases hi : x<2*a
 · rw [useRow hi] at e₁ e₂
   have e := congrArg (rowInv a c x) (e₁.trans e₂.symm)
   rwa [row_left hd hi y₁,row_left hd hi y₂] at e
 · have hj : j<2*a := by omega
   have hk : k<2*a := by omega
   rw [useCol hc hj,col_outer hj (by omega) x₁] at e₁
   rw [useCol hc hk,col_outer hk (by omega) x₂] at e₂
   exact shiftCancel hj hk (B_lt (by omega)) (e₁.trans e₂.symm)
lemma colUnique {a c y z j k} (hc : 0<c) (hd : c≤2*a) (h : (j,y,z) ∈ Q1 a c) (l : (k,y,z) ∈ Q1 a c) : j=k := by
 obtain ⟨x₁,y₁,u₁,e₁⟩ := xy.mp h
 obtain ⟨x₂,y₂,u₂,e₂⟩ := xy.mp l
 by_cases hi : y<2*a
 · rw [useCol hc hi] at e₁ e₂
   have e := congrArg (colInv a c y) (e₁.trans e₂.symm)
   rwa [col_left hd x₁ hi,col_left hd x₂ hi] at e
 · have hj : j<2*a := by omega
   have hk : k<2*a := by omega
   rw [useRow hj,row_outer hj (by omega) y₁] at e₁
   rw [useRow hk,row_outer hk (by omega) y₂] at e₂
   exact shiftCancel hj hk (A_lt (by omega)) (e₁.trans e₂.symm)
lemma exteriorUnique {a c} (hc : 0<c) (hd : c≤2*a) {p q : Pt} (hp : p ∈ Q1 a c) (hq : q ∈ Q1 a c) (hl : line p q) : p=q := by
 obtain ⟨x,y,z⟩ := p; obtain ⟨u,v,w⟩ := q
 rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have := (xy.mp hp).2.2.2.symm.trans (xy.mp hq).2.2.2; congr
 · have := rowUnique hc hd hp hq; congr
 · have := colUnique hc hd hp hq; congr

-- ExteriorIndependent.lean
 lemma exteriorNodup (a c : Nat) : (Q1 a c).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _; apply List.pairwise_map.mpr; exact List.nodup_range.imp (fun h e => h (congrArg (fun p : Pt => p.2.1) e))
  · apply List.nodup_range.imp; intro x y h p hp q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    intro e; exact h (congrArg Prod.fst e)
 lemma exteriorIndependent {a c} (hc : 0<c) (hd : c≤2*a) : (Q1 a c).Pairwise (fun p q => ¬line p q) := (exteriorNodup a c).imp_of_mem (fun hp hq ne hl => ne (exteriorUnique hc hd hp hq hl))

-- Parts.lean
def indep (S : List Pt) := S.Pairwise fun p q => ¬line p q
def cube (d : Nat) (p : Pt) := p.1<d ∧ p.2.1<d ∧ p.2.2<d
def parts (d : Nat) (C H : List Pt) := C ++ H.map (tx d) ++ H.map (ty d) ++ H.map (tz d)
lemma partsIndependent {d C H} (ci : indep C) (hi : indep H) (cc : ∀ p ∈ C,cube d p) (ch : ∀ p ∈ H,cube d p) : indep (parts d C H) := by
 let X := H.map (tx d); let Y := H.map (ty d); let Z := H.map (tz d)
 have iX : indep X := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [tx,line] using l)))
 have bX : ∀ p ∈ X, p.1<d ∧ d≤p.2.1 ∧ d≤p.2.2 := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [tx]; unfold cube at b; omega
 have iY : indep Y := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [ty,line] using l)))
 have bY : ∀ p ∈ Y, d≤p.1 ∧ p.2.1<d ∧ d≤p.2.2 := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [ty]; unfold cube at b; omega
 have iZ : indep Z := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [tz,line] using l)))
 have bZ : ∀ p ∈ Z, d≤p.1 ∧ d≤p.2.1 ∧ p.2.2<d := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [tz]; unfold cube at b; omega
 change indep (((C++X)++Y)++Z)
 unfold indep; simp only [List.pairwise_append,List.mem_append,or_imp,forall_and]
 refine ⟨⟨⟨ci,iX,?_⟩,iY,?_⟩,iZ,?_⟩
 all_goals repeat' apply And.intro
 all_goals intro p hp q hq hl
 all_goals first | have b := cc p hp; unfold cube at b | have b := bX p hp | have b := bY p hp
 all_goals first | have t := bX q hq | have t := bY q hq | have t := bZ q hq
 all_goals unfold line at hl; omega

-- JoinValid.lean
lemma joinedIndependent {a c S H} (hc : 0<c) (hd : c≤2*a) (si : indep S) (sc : ∀ p ∈ S,cube c p) (hi : indep H) (hb : ∀ p ∈ H,board (2*a) p) : indep (joined a c S H) := by
 apply partsIndependent (C:=Q1 a c ++ S.map (shift (2*a))) (H:=H)
 · apply List.pairwise_append.mpr
   refine ⟨exteriorIndependent hc hd,List.pairwise_map.mpr (si.imp (fun h l => h (by simpa [line,shift] using l))),?_⟩
   intro ⟨x,y,z⟩ hp t ht; obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
   obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd hp
   unfold key at *; simp only [line,shift]; omega
 · exact hi
 · intro p hp; rcases List.mem_append.mp hp with he | hs
   · obtain ⟨x,y,z⟩ := p; obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd he; unfold key at *; change x<_ ∧ y<_ ∧ z<_; omega
   · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs; have b := sc q hq; unfold cube at *; simp [shift]; omega
 · intro p hp; have b := hb p hp; unfold board at b; unfold cube; omega
lemma joinedBoard {a c S H} (hc : 0<c) (hd : c≤2*a) (sb : ∀ p ∈ S,board (2*c) p) (hb : ∀ p ∈ H,board (2*a) p) : ∀ p ∈ joined a c S H,board (6*a+2*c) p := by
 intro p hp; simp only [joined,List.mem_append] at hp
 rcases hp with (((he|hs)|hx)|hy)|hz
 · obtain ⟨x,y,z⟩ := p; obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd he; unfold key at *; change x+y+z<_; omega
 all_goals obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (by assumption)
 all_goals first | have b := sb q hq | have b := hb q hq
 all_goals simp only [board,shift,tx,ty,tz] at *; omega

-- Cyclic.lean
def cyclic (d : Nat) := (List.range d).flatMap fun x => (List.range d).map fun y => (x,y,plus d x y)
lemma cyclicMem {d x y z} : (x,y,z) ∈ cyclic d ↔ x<d ∧ y<d ∧ plus d x y=z := by simp [cyclic]; grind
lemma cyclicCube {d p} (hp : p ∈ cyclic d) : cube d p := by obtain ⟨x,y,z⟩ := p; obtain ⟨hx,hy,rfl⟩ := cyclicMem.mp hp; exact ⟨hx,hy,plus_lt hx hy⟩
lemma cyclicIndependent (d : Nat) : indep (cyclic d) := by
 apply List.pairwise_flatMap.mpr; constructor
 · intro x hx; apply List.pairwise_map.mpr; apply List.nodup_range.imp_of_mem
   intro i j hi hj ne hl; simp only [List.mem_range] at *; simp only [line] at hl; (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
 · apply List.nodup_range.imp_of_mem; intro x y hx hy ne p hp q hq
   obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
   simp only [List.mem_range] at *; intro hl; simp only [line] at hl; (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma cyclicLength (d : Nat) : (cyclic d).length=d*d := by
 have h : ∀ n : Nat, ((List.range n).flatMap fun x => (List.range d).map fun y => (x,y,plus d x y)).length=n*d := by
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih]; simp [Nat.succ_mul]
 exact h d

-- Ordinary.lean
def good (n : Nat) (S : List Pt) := (∀ p,board n p → covers S p) ∧ indep S ∧ (∀ p ∈ S,board n p) ∧ S.length=F n
def existsGood (n : Nat) := ∃ S,good n S
lemma ordinary_liftCov {f : Pt → Pt} {H p} (hf : ∀ q r, line q r → line (f q) (f r)) (h : covers H p) : covers (H.map f) (f p) := by
 obtain ⟨q,hq,hl⟩ := h; exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,hf _ _ hl⟩
lemma ordinary_includeCov {A B : List Pt} {p} (inc : ∀ t ∈ A,t ∈ B) (h : covers A p) : covers B p := by obtain ⟨q,hq,hl⟩ := h; exact ⟨_,inc _ hq,hl⟩
lemma ordinary {d h : Nat} (hh : h≤d) (hn : 3*d≤2*d+h+2) (count : d*d+3*F h=F (2*d+h)) (ih : existsGood h) : existsGood (2*d+h) := by
 obtain ⟨H,cov,ind,bd,sz⟩ := ih
 refine ⟨parts d (cyclic d) H,?_,partsIndependent (cyclicIndependent d) ind (fun _ => cyclicCube) (fun p hp => by have b := bd p hp; unfold board at b; unfold cube; omega),?_,?_⟩
 · intro ⟨x,y,z⟩ hp; change x+y+z<2*d+h at hp
   by_cases hxy : x<d ∧ y<d
   · have hm := cyclicMem.mpr ⟨hxy.1,hxy.2,rfl⟩; exact ⟨(x,y,plus d x y),by simp [parts,hm],Or.inl ⟨rfl,rfl⟩⟩
   by_cases hxz : x<d ∧ z<d
   · have hm := cyclicMem.mpr ⟨hxz.1,diff_lt hxz.1 hxz.2,plus_diff hxz.1 hxz.2⟩; exact ⟨(x,diff d x z,z),by simp [parts,hm],Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
   by_cases hyz : y<d ∧ z<d
   · have eq : plus d (diff d y z) y=z := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
     have hm := cyclicMem.mpr ⟨diff_lt hyz.1 hyz.2,hyz.1,eq⟩; exact ⟨(diff d y z,y,z),by simp [parts,hm],Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
   by_cases htx : d≤y ∧ d≤z
   · have h := cov (x,y-d,z-d) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=tx d) (fun _ _ l => by simpa [tx,line] using l) h
     have e : tx d (x,y-d,z-d)=(x,y,z) := by simp [tx] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   by_cases hty : d≤x ∧ d≤z
   · have h := cov (x-d,y,z-d) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=ty d) (fun _ _ l => by simpa [ty,line] using l) h
     have e : ty d (x-d,y,z-d)=(x,y,z) := by simp [ty] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   by_cases htz : d≤x ∧ d≤y
   · have h := cov (x-d,y-d,z) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=tz d) (fun _ _ l => by simpa [tz,line] using l) h
     have e : tz d (x-d,y-d,z)=(x,y,z) := by simp [tz] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   omega
 · intro p hp; simp only [parts,List.mem_append] at hp; rcases hp with ((he|hx)|hy)|hz
   · have b := cyclicCube he; unfold cube at b; unfold board; omega
   all_goals obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (by assumption); have b := bd q hq; simp only [board,tx,ty,tz] at *; omega
 · simp [parts,cyclicLength,sz]; omega

-- Base2.lean
def b2 : List Pt := [(0, 0, 0)]
lemma base2 : (∀ p, board 2 p → covers b2 p) ∧ (b2.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b2, board 2 p) ∧ b2.length = 1 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base4.lean
def b4 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
lemma base4 : (∀ p, board 4 p → covers b4 p) ∧ (b4.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b4, board 4 p) ∧ b4.length = 4 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base6.lean
abbrev b6 := S3
lemma base6 : (∀ p, board 6 p → covers b6 p) ∧ (b6.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b6, board 6 p) ∧ b6.length = 7 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base8.lean
abbrev b8 := S4
lemma base8 : (∀ p, board 8 p → covers b8 p) ∧ (b8.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b8, board 8 p) ∧ b8.length = 12 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base10.lean
abbrev b10 := S5
lemma base10 : (∀ p, board 10 p → covers b10 p) ∧ (b10.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b10, board 10 p) ∧ b10.length = 19 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base12.lean
def b12 : List Pt := [(0, 0, 0), (0, 1, 4), (0, 2, 3), (0, 3, 2), (0, 4, 1), (1, 0, 4), (1, 1, 3), (1, 2, 2), (1, 3, 1), (1, 4, 0), (2, 0, 3), (2, 1, 2), (2, 2, 1), (2, 3, 0), (3, 0, 2), (3, 1, 1), (3, 2, 0), (4, 0, 1), (4, 1, 0), (3, 3, 3), (0, 5, 5), (2, 4, 4), (4, 2, 4), (4, 4, 2), (5, 0, 5), (5, 5, 0)]
lemma base12 : (∀ p, board 12 p → covers b12 p) ∧ (b12.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b12, board 12 p) ∧ b12.length = 26 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base14.lean
def b14 : List Pt := [(0, 0, 0), (0, 1, 5), (0, 2, 4), (0, 3, 3), (0, 4, 2), (0, 5, 1), (1, 0, 5), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (1, 5, 0), (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0), (5, 0, 1), (5, 1, 0), (3, 4, 4), (4, 3, 4), (4, 4, 3), (0, 6, 6), (2, 5, 5), (5, 2, 5), (5, 5, 2), (6, 0, 6), (6, 6, 0)]
lemma base14 : (∀ p, board 14 p → covers b14 p) ∧ (b14.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b14, board 14 p) ∧ b14.length = 35 := by
  refine ⟨fromCheck ?_, ?_⟩
  · intro x hx
    have hxlt := List.mem_range.mp hx
    have hs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> subst x <;> decide_cbv
  · decide_cbv

-- Base16.lean
def b16 : List Pt := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 2, 4), (0, 3, 3), (0, 4, 2), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0), (0, 5, 5), (5, 0, 5), (5, 5, 0), (3, 4, 4), (4, 3, 4), (4, 4, 3), (0, 6, 6), (1, 5, 6), (1, 6, 5), (5, 1, 6), (5, 6, 1), (6, 0, 6), (6, 1, 5), (6, 5, 1), (6, 6, 0), (0, 7, 7), (2, 5, 7), (2, 7, 5), (5, 2, 7), (5, 7, 2), (7, 0, 7), (7, 2, 5), (7, 5, 2), (7, 7, 0)]
lemma base16 : (∀ p, board 16 p → covers b16 p) ∧ (b16.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b16, board 16 p) ∧ b16.length = 46 := by
  refine ⟨fromCheck ?_, ?_⟩
  · intro x hx
    have hxlt := List.mem_range.mp hx
    have hs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> subst x <;> decide_cbv
  · decide_cbv

-- Induction.lean
lemma shifted {a c S} (hc : 0<c) (hd : c≤2*a) (sg : good (2*c) S) (sc : ∀ p ∈ S,cube c p) (count : (2*a+c)*(2*a)+(2*a)*c+F (2*c)+3*F (2*a)=F (6*a+2*c)) (ih : existsGood (2*a)) : existsGood (6*a+2*c) := by
 obtain ⟨H,cov,hi,hb,sz⟩ := ih
 refine ⟨_,joinedCoverage hc hd sg.1 cov,joinedIndependent hc hd sg.2.1 sc hi hb,joinedBoard hc hd sg.2.2.1 hb,?_⟩
 rw [joinedLength,sg.2.2.2,sz,count]
lemma validS3 : good 6 S3 := by refine ⟨fromCheck seed3,?_⟩; change (S3.Pairwise _) ∧ _; decide_cbv
lemma cubeS3 : ∀ p ∈ S3,cube 3 p := by intro p hp; simp only [S3,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
lemma validS4 : good 8 S4 := by refine ⟨fromCheck seed4,?_⟩; change (S4.Pairwise _) ∧ _; decide_cbv
lemma cubeS4 : ∀ p ∈ S4,cube 4 p := by intro p hp; simp only [S4,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
lemma validS5 : good 10 S5 := by refine ⟨fromCheck seed5,?_⟩; change (S5.Pairwise _) ∧ _; decide_cbv
lemma cubeS5 : ∀ p ∈ S5,cube 5 p := by intro p hp; simp only [S5,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
lemma allEven (k : Nat) (hk : 0<k) : existsGood (2*k) := by
 induction k using Nat.strongRecOn with
 | ind k ih =>
   by_cases b1 : k=1
   · subst k; exact ⟨b2,base2⟩
   by_cases b2 : k=2
   · subst k; exact ⟨b4,base4⟩
   by_cases b3 : k=3
   · subst k; exact ⟨b6,base6⟩
   by_cases b4 : k=4
   · subst k; exact ⟨b8,base8⟩
   by_cases b5 : k=5
   · subst k; exact ⟨b10,base10⟩
   by_cases b6 : k=6
   · subst k; exact ⟨b12,base12⟩
   by_cases b7 : k=7
   · subst k; exact ⟨b14,base14⟩
   by_cases b8 : k=8
   · subst k; exact ⟨b16,base16⟩
   let t := (k-9)/9
   by_cases r0 : (k-9)%9=0
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost18res t
     have e : 2*(6+6*t)+2*(3+3*t)=18+18*t := by omega
     have out := ordinary (d:=6+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(6+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r1 : (k-9)%9=1
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost20res t
     have e : 2*(7+6*t)+2*(3+3*t)=20+18*t := by omega
     have out := ordinary (d:=7+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(7+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r2 : (k-9)%9=2
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost22res t
     have e : 2*(8+6*t)+2*(3+3*t)=22+18*t := by omega
     have out := ordinary (d:=8+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(8+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r3 : (k-9)%9=3
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost24res t
     have e : 2*(8+6*t)+2*(4+3*t)=24+18*t := by omega
     have out := ordinary (d:=8+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(8+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r4 : (k-9)%9=4
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost26res t
     have e : 2*(9+6*t)+2*(4+3*t)=26+18*t := by omega
     have out := ordinary (d:=9+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(9+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r5 : (k-9)%9=5
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost28res t
     have e : 2*(10+6*t)+2*(4+3*t)=28+18*t := by omega
     have out := ordinary (d:=10+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(10+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r6 : (k-9)%9=6
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost30res t
     have out := shifted (a:=4+3*t) (c:=3) (by decide) (by omega) validS3 cubeS3 (by rw [show 6*(4+3*t)+2*3=30+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*3)=7 by decide]; grind) child
     exact (show 6*(4+3*t)+2*3=2*k by dsimp [t]; omega) ▸ out
   by_cases r7 : (k-9)%9=7
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost32res t
     have out := shifted (a:=4+3*t) (c:=4) (by decide) (by omega) validS4 cubeS4 (by rw [show 6*(4+3*t)+2*4=32+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*4)=12 by decide]; grind) child
     exact (show 6*(4+3*t)+2*4=2*k by dsimp [t]; omega) ▸ out
   have r8 : (k-9)%9=8 := by omega
   have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
   have cost := cost34res t
   have out := shifted (a:=4+3*t) (c:=5) (by decide) (by omega) validS5 cubeS5 (by rw [show 6*(4+3*t)+2*5=34+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*5)=19 by decide]; grind) child
   exact (show 6*(4+3*t)+2*5=2*k by dsimp [t]; omega) ▸ out


-- Minimum.lean
def facet (n : Nat) := (List.range n).flatMap fun i => (List.range (i+1)).map fun x => (i,x)
lemma facetMem {n i x} : (i,x) ∈ facet n ↔ i<n ∧ x≤i := by simp [facet]; omega
lemma facetNodup (n : Nat) : (facet n).Nodup := by
 apply List.pairwise_flatMap.mpr; constructor
 · intro i _; apply List.pairwise_map.mpr; exact List.nodup_range.imp (fun h e => h (congrArg Prod.snd e))
 · apply List.nodup_range.imp; intro i j h p hp q hq; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq; exact fun e => h (congrArg Prod.fst e)
lemma facetLength (n : Nat) : 2*(facet n).length=n*(n+1) := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have e : (facet (n+1)).length=(facet n).length+(n+1) := by simp [facet,List.range_succ, List.flatMap_append]
   rw [e]; grind
def hits (n : Nat) (q : Pt) : List (Nat × Nat) := [(q.1+q.2.1,q.1),(n-1-q.2.2,q.1),(n-1-q.2.2,n-1-q.2.2-q.2.1)]
lemma lowerBound {n S} (hc : ∀ p,board n p → covers S p) : F n ≤ S.length := by
 have sub : facet n ⊆ S.flatMap (hits n) := by
  intro ⟨i,x⟩ hp; obtain ⟨hi,hx⟩ := facetMem.mp hp
  obtain ⟨q,hq,hl⟩ := hc (x,i-x,n-1-i) (by change x+(i-x)+(n-1-i)<n; omega)
  apply List.mem_flatMap.mpr; refine ⟨q,hq,?_⟩
  simp only [hits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]; change (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)
  change (q.1=x ∧ q.2.1=i-x) ∨ (q.1=x ∧ q.2.2=n-1-i) ∨ (q.2.1=i-x ∧ q.2.2=n-1-i) at hl; omega
 have h := (facetNodup n).length_le_of_subset sub
 have e : ∀ T : List Pt,(T.flatMap (hits n)).length=3*T.length := by
  intro T; induction T with
  | nil => rfl
  | cons t ts ih => simp [hits,List.flatMap_cons] at *; omega
 rw [e] at h; have := facetLength n; unfold F; omega
 lemma exactMinimum (k : Nat) (hk : 0<k) : ∃ S : List Pt, good (2*k) S ∧ ∀ T : List Pt, (∀ p, board (2*k) p → covers T p) → S.length ≤ T.length := by
  obtain ⟨S,hs⟩ := allEven k hk; exact ⟨S,hs,fun _ ht => hs.2.2.2 ▸ lowerBound ht⟩

end Rook

theorem OMA.solution : type_of% @OMA.S_oeis_a345716.main := by
  intro k hk
  obtain ⟨s, ⟨hc, hi, hb, hs⟩, hmin⟩ := Rook.exactMinimum k hk
  exact ⟨s, ⟨hb, hi, hc⟩, hs, fun t ht => hmin t ht.2.2⟩
