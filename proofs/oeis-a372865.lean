import OMAStatements.S_oeis_a372865

namespace OMA.S_oeis_a372865

theorem total_def (s n : ℕ) : total s n = ∑ k ∈ Finset.range n, k * seq s k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

structure DigState where
  clock : ℤ
  carry : ℤ
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

inductive Digit where | neg | nil | pos
  deriving DecidableEq, Repr, Inhabited

def Digit.val : Digit → ℤ | .neg => -1 | .nil => 0 | .pos => 1

def DigState.next (f : DigState) (l : Digit) : DigState :=
  ⟨f.clock+1, f.carry+l.val, f.y, f.y-f.x+2*f.carry+(f.clock+2)*l.val⟩

def quotient (s n : ℕ) : ℤ := (total s n : ℤ) / n

def actual (s n : ℕ) : DigState :=
  ⟨n, -((-quotient s n) / ((n:ℤ)+1)), seq s n, seq s (n+1)⟩

theorem remainders (s n : ℕ) (hn : 2 ≤ n) :
    (seq s n : ℤ) = (total s n : ℤ) % n := by
  simp [seq, show n ≠ 1 by omega]

theorem sum_step (s n : ℕ) :
    (total s (n+1):ℤ) = (total s n:ℤ) + (n:ℤ)*seq s n := by
  change ((total s n + n*seq s n : ℕ):ℤ) = _
  push_cast
  rfl

theorem quotient_next (s n : ℕ) (hn : 2 ≤ n) :
    (seq s (n+1) : ℤ) = (-quotient s n) % ((n:ℤ)+1) ∧
    quotient s (n+1) = quotient s n + seq s n - (actual s n).carry := by
  have hrec := Int.emod_add_mul_ediv (total s n : ℤ) n
  rw [← remainders s n hn] at hrec
  change _ + _ * quotient s n = _ at hrec
  have eqn : (total s (n+1):ℤ) = -quotient s n +
      ((n:ℤ)+1)*(quotient s n+seq s n) := by
    rw [sum_step, ← hrec]
    ring
  have hp : ((n:ℤ)+1) ≠ 0 := by omega
  constructor
  · rw [remainders s (n+1) (by omega),eqn]
    push_cast
    simp
  · unfold quotient actual
    change (total s (n+1):ℤ) / (n+1:ℕ) = quotient s n + seq s n -
      (-((-quotient s n) / ((n:ℤ)+1)))
    rw [eqn]
    push_cast
    rw [Int.add_mul_ediv_left _ _ hp]
    ring

theorem carry_eq (s n : ℕ) (hn : 2 ≤ n) :
    quotient s n = ((n:ℤ)+1)*(actual s n).carry - seq s (n+1) := by
  have h := Int.emod_add_mul_ediv (-quotient s n) ((n:ℤ)+1)
  rw [← (quotient_next s n hn).1] at h
  change _ = _ * (-((-quotient s n)/_)) - _
  linarith

theorem total_le (s n : ℕ) (hs : s ≤ n) : 2*total s n ≤ n*(n*(n-1)) := by
  rw [total_def]
  have h : ∀ k ∈ Finset.range n, k*seq s k ≤ k*n := by
    intro k hk
    obtain hk := Finset.mem_range.mp hk
    apply Nat.mul_le_mul_left
    by_cases h1 : k=1
    · simpa [seq,h1] using hs
    · by_cases hz : k=0
      · simp [hz,seq,total]
      · have hm := Nat.mod_lt (total s k) (by omega : 0<k)
        simp only [seq,if_neg h1]
        omega
  have hsum := Finset.sum_le_sum h
  rw [← Finset.sum_mul] at hsum
  have htri := Finset.sum_range_id_mul_two n
  nlinarith

theorem bounds (s n : ℕ) (hn : 2 ≤ n) (hs : s ≤ n) :
    0 ≤ (actual s n).carry ∧ 2*(actual s n).carry ≤ n ∧
    0 ≤ (actual s n).x ∧ (actual s n).x ≤ (n:ℤ)-1 ∧
    0 ≤ (actual s n).y ∧ (actual s n).y ≤ n := by
  have hx := Int.emod_lt_of_pos (total s n:ℤ) (show (0:ℤ)<n by omega)
  rw [← remainders s n hn] at hx
  have hy := Int.emod_lt_of_pos (total s (n+1):ℤ) (show (0:ℤ)<(n+1:ℕ) by omega)
  rw [← remainders s (n+1) (by omega)] at hy
  have ht := total_le s n hs
  have hz : 0 ≤ quotient s n := Int.ediv_nonneg (by positivity) (by positivity)
  have hq := Int.ediv_mul_le (total s n:ℤ) (show (n:ℤ) ≠ 0 by omega)
  change quotient s n * (n:ℤ) ≤ _ at hq
  have hcast : 2*(total s n:ℤ) ≤ (n:ℤ)*((n:ℤ)*(n-1)) := by
    have hh : (2:ℤ)*total s n ≤ (n:ℤ)*((n:ℤ)*(↑(n-1):ℤ)) := by exact_mod_cast ht
    rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hh
  have hnz : (0:ℤ)<n := by omega
  have hb : 2*quotient s n ≤ (n:ℤ)*(n-1) := by
    apply (mul_le_mul_iff_left₀ hnz).mp
    nlinarith
  have he := carry_eq s n hn
  have hcy : (actual s n).carry ≥ 0 := by
    by_contra! h; have : ((n:ℤ)+1)*(actual s n).carry < 0 :=
      mul_neg_of_pos_of_neg (by omega) h
    omega
  have hch : 2*(actual s n).carry ≤ n := by
    by_contra! h
    have h' : (n:ℤ)+1 ≤ 2*(actual s n).carry := by omega
    have hh := mul_le_mul_of_nonneg_left h' (show 0≤(n:ℤ)+1 by omega)
    push_cast at hy
    nlinarith only [he,hb,hh,hy]
  exact ⟨hcy,hch,by simp [actual],by simpa [actual] using (show (seq s n:ℤ)≤n-1 by omega),
    by simp [actual],by simpa [actual] using (show (seq s (n+1):ℤ)≤n by omega)⟩

def letter (s n : ℕ) : Digit :=
  if (actual s (n+1)).carry < (actual s n).carry then .neg
  else if (actual s (n+1)).carry = (actual s n).carry then .nil else .pos

theorem next_actual (s n : ℕ) (hn : 2 ≤ n) (hs : s ≤ n) :
    (actual s n).next (letter s n) = actual s (n+1) := by
  have h1 := carry_eq s n hn
  have h2 := carry_eq s (n+1) (by omega)
  have h3 := (quotient_next s n hn).2
  have b := bounds s n hn hs
  have b' := bounds s (n+1) (by omega) (by omega)
  let d := (actual s (n+1)).carry - (actual s n).carry
  have he : (actual s (n+1)).y = (actual s n).y - (actual s n).x +
      2*(actual s n).carry + ((n:ℤ)+2)*d := by
    change (seq s (n+1+1):ℤ) = seq s (n+1) - (seq s n:ℤ) + _ + _
    dsimp [d]
    push_cast at h2
    linarith only [h1,h2,h3]
  have hdlo : -1 ≤ d := by
    by_contra! h
    have hd : d ≤ -2 := by omega
    have := mul_le_mul_of_nonneg_left hd (show (0:ℤ)≤n+2 by omega)
    omega
  have hdhi : d ≤ 1 := by
    by_contra! h
    have hd : 2 ≤ d := by omega
    have := mul_le_mul_of_nonneg_left hd (show (0:ℤ)≤n+2 by omega)
    omega
  have hd : (letter s n).val = d := by
    unfold letter
    dsimp [d] at *
    split <;> (try split) <;> simp only [Digit.val] <;> omega
  cases h : actual s n with
  | mk N c x y =>
    cases h' : actual s (n+1) with
    | mk N' c' x' y' =>
      have hn₁ : N = n := by simpa [h] using (show (actual s n).clock = n from rfl)
      have hn₂ : N' = (n+1:ℕ) := by simpa [h'] using (show (actual s (n+1)).clock = (n+1:ℕ) from rfl)
      have hxy : y = x' := by simpa [h,h'] using (show (actual s n).y = (actual s (n+1)).x from rfl)
      dsimp [d] at he hd
      rw [h,h'] at hd he
      simp only at hd he
      simp only [DigState.next, hd, hn₁, hn₂, hxy, Nat.cast_add, Nat.cast_one]
      rw [← hxy, ← he]
      simp

/-- Affine integer form in the initial clock, carry and two adjacent residues. -/
structure Form where
  n : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  k : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Form
def add (u v : Form) : Form := ⟨u.n+v.n,u.c+v.c,u.x+v.x,u.y+v.y,u.k+v.k⟩
def scale (a : ℤ) (v : Form) : Form := ⟨a*v.n,a*v.c,a*v.x,a*v.y,a*v.k⟩
def con (a : ℤ) : Form := ⟨0,0,0,0,a⟩
def eval (v : Form) (s : DigState) : ℤ := v.n*s.clock+v.c*s.carry+v.x*s.x+v.y*s.y+v.k
@[simp] theorem eval_add (u v : Form) (s : DigState) :
    (add u v).eval s = u.eval s + v.eval s := by simp only [add,eval]; ring
@[simp] theorem eval_scale (a : ℤ) (v : Form) (s : DigState) :
    (scale a v).eval s = a*v.eval s := by simp only [scale,eval]; ring
@[simp] theorem eval_con (a : ℤ) (s : DigState) : (con a).eval s = a := by simp [eval,con]
end Form

structure Frame where
  n : Form
  c : Form
  x : Form
  y : Form
  deriving DecidableEq, Repr

def origin : Frame := ⟨⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩⟩

def Frame.step (f : Frame) (d : Digit) : Frame :=
  ⟨f.n.add (.con 1), f.c.add (.con d.val), f.y,
    ((f.y.add (f.x.scale (-1))).add (f.c.scale 2)).add ((f.n.add (.con 2)).scale d.val)⟩

def Frame.eval (f : Frame) (s : DigState) : DigState :=
  ⟨f.n.eval s,f.c.eval s,f.x.eval s,f.y.eval s⟩

@[simp] theorem origin_eval (s : DigState) : origin.eval s = s := by
  cases s; simp [origin,Frame.eval,Form.eval]
@[simp] theorem step_eval (s : DigState) (f : Frame) (d : Digit) :
    (f.step d).eval s = (f.eval s).next d := by
  simp [Frame.step,Frame.eval,DigState.next,sub_eq_add_neg,mul_comm]

/-- Read the prescribed carries in time order. -/
def word (d : ℕ → Digit) (n : ℕ) : ℕ → List Digit
  | 0 => []
  | k+1 => d n :: word d (n+1) k

@[simp] theorem word_length (d : ℕ→Digit) (n k : ℕ) : (word d n k).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [word, ih]

theorem word_add (d : ℕ→Digit) (n a b : ℕ) :
    word d n (a+b) = word d n a ++ word d (n+a) b := by
  induction a generalizing n with
  | zero => simp [word]
  | succ a ih =>
    rw [Nat.succ_add,word,word,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

def exec (f : Frame) : List Digit → Frame
  | [] => f
  | d::ds => exec (f.step d) ds

theorem run_actual (s n : ℕ) (hn : 2≤n) (hs : s≤n) (k : ℕ) (b : DigState) (f : Frame)
    (he : f.eval b = actual s n) :
    (exec f (word (letter s) n k)).eval b = actual s (n+k) := by
  induction k generalizing n f with
  | zero => simpa [word,exec]
  | succ k ih =>
    rw [word,exec,show n+(k+1)=n+1+k by omega]
    apply ih (n+1) (by omega) (by omega)
    rw [step_eval,he,next_actual s n hn hs]

def follows (b : DigState) (f : Frame) : List Digit → Prop
  | [] => True
  | d::ds =>
    let g := f.step d
    0 ≤ g.y.eval b ∧ g.y.eval b ≤ g.n.eval b ∧ follows b g ds

theorem follows_actual (s n : ℕ) (hn : 2≤n) (hs : s≤n) (k : ℕ)
    (b : DigState) (f : Frame) (he : f.eval b=actual s n) :
    follows b f (word (letter s) n k) := by
  induction k generalizing n f with
  | zero => trivial
  | succ k ih =>
    have he' : (f.step (letter s n)).eval b = actual s (n+1) := by
      rw [step_eval,he,next_actual s n hn hs]
    have hy := congrArg DigState.y he'
    have hc := congrArg DigState.clock he'
    change (f.step _).y.eval b = (actual s (n+1)).y at hy
    change (f.step _).n.eval b = (n+1:ℕ) at hc
    obtain ⟨_,_,_,_,hy₁,hy₂⟩ := bounds s (n+1) (by omega) (by omega)
    change 0 ≤ _ ∧ _ ≤ _ ∧ _
    exact ⟨hy ▸ hy₁,by omega,ih (n+1) (by omega) (by omega) _ he'⟩

def encode : List Digit → ℕ
  | [] => 0
  | d::ds => (match d with | .neg => 0 | .nil => 1 | .pos => 2) + 3*encode ds

def initial : List Form :=
  [origin.n.add (.con (-128)),origin.c, origin.n.add (origin.c.scale (-2)),
   origin.x,(origin.n.add (origin.x.scale (-1))).add (.con (-1)),origin.y,
   origin.n.add (origin.y.scale (-1))]

def extra (g : Frame) (rows : List Form) : List Form :=
  g.y :: g.n.add (g.y.scale (-1)) :: rows

def selectRow : List Form → ℕ → Form
  | [],_ => .con 0
  | r::_,0 => r
  | _::rs,i+1 => selectRow rs i

def combination (rows : List Form) : List (ℕ×ℕ) → Form
  | [] => .con 0
  | (i,k)::ws => ((selectRow rows i).scale k).add (combination rows ws)

def impossible (v : Form) : Bool := decide (v.n=0 ∧ v.c=0 ∧ v.x=0 ∧ v.y=0 ∧ v.k<0)

inductive TestTree where
  | deny (weights : List (ℕ×ℕ))
  | done
  | branch (neg nil pos : TestTree)

def ordered (rank : List Digit → ℕ) (w : List Digit) : Prop :=
  w.take 6 = w.drop 6 ∨ rank (w.drop 6) < rank (w.take 6)

def verify (rank : List Digit → ℕ) : TestTree → List Digit → Frame → List Form → Bool
  | .deny weights,_,_,rows => impossible (combination rows weights)
  | .done,w,_,_ => decide (w.length=12) &&
      decide (w.take 6 = w.drop 6 ∨ rank (w.drop 6) < rank (w.take 6))
  | .branch a b c,w,f,rows =>
    decide (w.length<12) &&
    verify rank a (w++[.neg]) (f.step .neg) (extra (f.step .neg) rows) &&
    verify rank b (w++[.nil]) (f.step .nil) (extra (f.step .nil) rows) &&
    verify rank c (w++[.pos]) (f.step .pos) (extra (f.step .pos) rows)

def Holds (s : DigState) (rows : List Form) : Prop := ∀ v ∈ rows, 0 ≤ v.eval s

theorem select_nonneg (s : DigState) (rows : List Form) (hr : Holds s rows) (i : ℕ) :
    0 ≤ (selectRow rows i).eval s := by
  induction rows generalizing i with
  | nil => simp [selectRow]
  | cons r rs ih =>
    cases i with
    | zero => exact hr r (by simp)
    | succ i => exact ih (fun _ h => hr _ (by simp [h])) i

theorem combination_nonneg (s : DigState) (rows : List Form) (hr : Holds s rows)
    (w : List (ℕ×ℕ)) : 0 ≤ (combination rows w).eval s := by
  induction w with
  | nil => simp [combination]
  | cons p ps ih =>
    rcases p with ⟨i,k⟩
    simp only [combination,Form.eval_add,Form.eval_scale]
    exact add_nonneg (mul_nonneg (by positivity) (select_nonneg s rows hr i)) ih

theorem extra_holds (s : DigState) (rows : List Form) (g : Frame)
    (hr : Holds s rows) (lo : 0 ≤ g.y.eval s) (hi : g.y.eval s ≤ g.n.eval s) :
    Holds s (extra g rows) := by
  intro v hv
  simp only [extra,List.mem_cons] at hv
  rcases hv with rfl|rfl|h
  · exact lo
  · simp only [Form.eval_add,Form.eval_scale]; omega
  · exact hr _ h

theorem verify_sound (r : List Digit → ℕ) (tree : TestTree) (w : List Digit) (f : Frame)
    (rows : List Form) (cert : verify r tree w f rows = true)
    (s : DigState) (ds : List Digit) (hr : Holds s rows) (hf : follows s f ds)
    (hl : w.length + ds.length=12) : ordered r (w++ds) := by
  induction tree generalizing w f rows ds with
  | deny weights =>
    change impossible (combination rows weights)=true at cert
    obtain ⟨hn,hc,hx,hy,hk⟩ := of_decide_eq_true cert
    have h := combination_nonneg s rows hr weights
    simp only [Form.eval,hn,hc,hx,hy,zero_mul,zero_add] at h
    omega
  | done =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at cert
    have : ds=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [this,ordered] using cert.2
  | branch a b c ia ib ic =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨lt,ha⟩,hb⟩,hc⟩ := cert
    cases ds with
    | nil => simp at hl; omega
    | cons d ds =>
      obtain ⟨lo,hi,tail⟩ := hf
      have he := extra_holds s rows (f.step d) hr lo hi
      have hl' : (w++[d]).length+ds.length=12 := by simp only [List.length_append,List.length_cons,List.length_nil] at *; omega
      cases d with
      | neg => simpa using ia _ _ _ ha _ he tail hl'
      | nil => simpa using ib _ _ _ hb _ he tail hl'
      | pos => simpa using ic _ _ _ hc _ he tail hl'

theorem initial_holds (s n : ℕ) (hn : 128≤n) (hs : s≤n) : Holds (actual s n) initial := by
  obtain ⟨hc,hd,hx,hx',hy,hy'⟩ := bounds s n (by omega) hs
  intro v hv
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Form.eval,origin,Form.add,Form.scale,Form.con] <;>
    (have he : (actual s n).clock = n := rfl) <;> omega

set_option maxRecDepth 100000 in
def rankCode : ℕ → ℕ
  | 91 | 273 => 34
  | 111 | 334 => 20
  | 205 | 354 | 361 | 362 | 363 | 370 | 373 | 382 | 384 | 418 | 424 | 425 | 554 | 610 => 1
  | 112 | 336 => 19
  | 119 | 174 | 301 | 343 | 355 | 525 => 7
  | 175 | 357 | 394 | 448 | 617 => 6
  | 182 | 546 => 4
  | 203 | 364 | 371 | 385 | 427 | 553 | 609 => 0
  | 280 => 24
  | 118 | 523 => 8
  | 181 | 392 | 544 | 616 => 5
  | 455 | 637 => 14
  | _ => 0
def rank (w : List Digit) : ℕ := rankCode (encode w) + 1
private def t0 : TestTree := .deny [(0,1),(13,1)]
private def t1 : TestTree := .deny [(0,1),(26,1)]
private def t2 : TestTree := .deny [(0,1),(30,1)]
private def t3 : TestTree := .deny [(1,1),(12,1)]
private def t4 : TestTree := .deny [(0,1),(14,1)]
private def t5 : TestTree := .deny [(0,1),(18,1)]
private def t6 : TestTree := .deny [(1,1),(25,1)]
private def t7 : TestTree := .deny [(1,1),(13,1)]
private def t8 : TestTree := .deny [(1,1),(17,1)]
private def t9 : TestTree := .deny [(1,1),(29,1)]
private def t10 : TestTree := .deny [(0,1),(6,1),(10,2)]
private def t11 : TestTree := .deny [(0,1),(6,1),(22,2)]
private def t12 : TestTree := .deny [(1,1),(7,1),(25,4)]
private def t13 : TestTree := .deny [(1,1),(7,1),(23,4)]
private def t14 : TestTree := .deny [(1,1),(12,1),(24,1)]
private def t15 : TestTree := .deny [(1,1),(12,1),(18,1)]
private def t16 : TestTree := .deny [(1,1),(12,1),(16,1)]
private def t17 : TestTree := .deny [(1,1),(12,1),(14,1)]
private def t18 : TestTree := .deny [(1,1),(12,1),(20,1)]
private def t19 : TestTree := .deny [(1,1),(12,1),(17,1)]
private def t20 : TestTree := .deny [(1,1),(12,1),(22,1)]
private def t21 : TestTree := .deny [(0,1),(13,1),(18,1)]
private def t22 : TestTree := .deny [(1,1),(19,1),(25,4)]
private def t23 : TestTree := .deny [(0,1),(12,1),(18,1)]
private def t24 : TestTree := .deny [(0,1),(24,1),(30,1)]
private def t25 : TestTree := .deny [(0,1),(13,1),(20,1)]
private def t26 : TestTree := .deny [(1,1),(10,1),(13,1)]
private def t27 : TestTree := .deny [(0,1),(13,1),(24,1)]
private def t28 : TestTree := .deny [(1,1),(22,1),(25,1)]
private def t29 : TestTree := .deny [(0,1),(13,1),(14,1)]
private def t30 : TestTree := .deny [(1,1),(24,1),(29,1)]
private def t31 : TestTree := .deny [(0,1),(13,1),(16,1)]
private def t32 : TestTree := .deny [(0,1),(10,1),(14,1)]
private def t33 : TestTree := .deny [(0,1),(22,1),(26,1)]
private def t34 : TestTree := .deny [(0,1),(13,1),(22,1)]
private def t35 : TestTree := .deny [(1,1),(2,1),(7,1),(8,1)]
private def t36 : TestTree := .deny [(0,1),(3,1),(6,1),(9,1)]
private def t37 : TestTree := .deny [(1,1),(2,1),(8,1),(19,1)]
private def t38 : TestTree := .deny [(0,1),(5,1),(6,1),(12,1)]
private def t39 : TestTree := .deny [(0,1),(2,1),(3,1),(13,1)]
private def t40 : TestTree := .deny [(0,1),(2,1),(3,1),(18,1)]
private def t41 : TestTree := .deny [(1,1),(2,1),(10,1),(26,1)]
private def t42 : TestTree := .deny [(1,1),(2,1),(10,1),(24,1)]
private def t43 : TestTree := .deny [(1,1),(2,1),(10,1),(22,1)]
private def t44 : TestTree := .deny [(1,1),(2,1),(10,1),(14,1)]
private def t45 : TestTree := .deny [(1,1),(2,1),(22,1),(23,1)]
private def t46 : TestTree := .deny [(1,1),(2,1),(10,1),(11,1)]
private def t47 : TestTree := .deny [(1,2),(2,2),(10,1),(17,1)]
private def t48 : TestTree := .deny [(1,1),(4,1),(10,1),(24,1)]
private def t49 : TestTree := .deny [(1,1),(8,1),(14,1),(24,1)]
private def t50 : TestTree := .deny [(1,1),(8,1),(14,1),(19,1)]
private def t51 : TestTree := .deny [(1,1),(8,1),(14,1),(20,1)]
private def t52 : TestTree := .deny [(1,1),(4,1),(10,1),(19,1)]
private def t53 : TestTree := .deny [(1,1),(4,1),(10,1),(20,1)]
private def t54 : TestTree := .deny [(0,1),(10,1),(23,1),(30,1)]
private def t55 : TestTree := .deny [(1,1),(10,1),(14,1),(20,1)]
private def t56 : TestTree := .deny [(0,1),(13,1),(14,1),(15,1)]
private def t57 : TestTree := .deny [(0,1),(10,1),(11,1),(13,1)]
private def t58 : TestTree := (.branch t2 .done .done)
private def t59 : TestTree := (.branch .done .done t9)
private def t60 : TestTree := .deny [(1,2),(4,1),(10,3),(21,2),(24,1)]
private def t61 : TestTree := .deny [(1,2),(4,1),(10,3),(21,2),(22,1)]
private def t62 : TestTree := (.branch .done .done t14)
private def t63 : TestTree := (.branch t0 .done t3)
private def t64 : TestTree := (.branch t2 t0 .done)
private def t65 : TestTree := (.branch t2 .done t3)
private def t66 : TestTree := (.branch t2 .done t9)
private def t67 : TestTree := (.branch t0 .done t12)
private def t68 : TestTree := (.branch t24 t2 .done)
private def t69 : TestTree := (.branch t27 t0 .done)
private def t70 : TestTree := (.branch .done t3 t14)
private def t71 : TestTree := (.branch .done t9 t30)
private def t72 : TestTree := (.branch t0 .done t22)
private def t73 : TestTree := (.branch t39 t0 .done)
private def t74 : TestTree := (.branch t54 t2 .done)
private def t75 : TestTree := (.branch t56 t0 .done)
private def t76 : TestTree := (.branch t0 t63 t3)
private def t77 : TestTree := (.branch t1 t65 t3)
private def t78 : TestTree := (.branch t1 t64 t3)
private def t79 : TestTree := (.branch t33 t1 t62)
private def t80 : TestTree := (.branch t1 t69 t6)
private def t81 : TestTree := (.branch t1 t0 t70)
private def t82 : TestTree := (.branch t33 t1 t63)
private def t83 : TestTree := (.branch t0 t75 t3)
private def t84 : TestTree := (.branch t34 t0 t71)
private def t85 : TestTree := (.branch t57 t0 t70)
private def t86 : TestTree := (.branch t64 t63 t20)
private def t87 : TestTree := (.branch t0 t76 t3)
private def t88 : TestTree := (.branch t0 t77 t3)
private def t89 : TestTree := (.branch t0 t78 t3)
private def t90 : TestTree := (.branch t0 t80 t3)
private def t91 : TestTree := (.branch t0 t81 t3)
private def t92 : TestTree := (.branch t82 t3 t18)
private def t93 : TestTree := (.branch t0 t83 t3)
private def t94 : TestTree := (.branch t0 t87 t3)
private def t95 : TestTree := (.branch t0 t88 t3)
private def t96 : TestTree := (.branch t0 t90 t3)
private def t97 : TestTree := (.branch t0 t93 t3)
private def t98 : TestTree := (.branch t57 t0 t92)
private def t99 : TestTree := (.branch t0 t94 t3)
private def t100 : TestTree := (.branch t0 t98 t3)
private def graphTree : TestTree := (.branch (.branch (.deny [(0,1),(6,2),(7,1)]) (.branch (.branch t10 (.branch (.branch (.deny [(0,1),(6,1),(14,2)]) (.branch (.branch t0 (.branch (.branch t0 (.branch (.branch (.deny [(0,1),(6,1),(26,2)]) .done t41) (.branch .done (.deny [(1,1),(10,1),(14,1),(26,1)]) t14) t42) t43) (.branch (.branch t1 (.branch (.deny [(0,1),(18,1),(26,2)]) .done (.deny [(1,3),(2,2),(7,1),(10,2),(24,1)])) (.branch .done (.deny [(1,3),(7,1),(10,2),(14,2),(24,1)]) t60)) (.deny [(1,1),(10,1),(14,1),(22,1)]) (.deny [(1,1),(4,1),(12,1),(17,1)])) t15) (.deny [(1,1),(2,1),(10,1),(18,1)])) (.branch (.branch t0 (.branch t0 (.branch (.branch t2 .done (.deny [(1,1),(2,1),(22,1),(26,1)])) t62 (.deny [(1,2),(4,1),(9,2),(10,3),(22,1)])) t43) (.branch (.branch t1 (.branch t2 .done (.deny [(1,3),(2,2),(7,1),(22,2),(24,1)])) (.branch .done (.deny [(1,3),(7,1),(14,2),(22,2),(24,1)]) (.deny [(1,1),(14,1),(22,1),(24,1),(26,1)]))) (.deny [(1,1),(10,1),(14,1),(22,1)]) (.deny [(1,1),(4,1),(12,1),(17,1)]))) (.branch (.deny [(0,1),(3,1),(16,1),(20,1)]) (.branch t0 (.branch t1 (.branch t2 .done (.deny [(1,1),(9,2),(18,1),(22,2),(24,1)])) (.deny [(1,1),(7,3),(16,2),(20,2),(22,1)])) t3) t15) t16) t17) t44) (.branch (.branch t0 (.branch t0 (.branch (.branch t0 (.branch t0 t62 t42) t45) (.branch (.branch t1 t0 (.branch .done (.deny [(1,3),(7,1),(10,2),(24,1),(27,2)]) t60)) (.branch (.deny [(0,1),(3,1),(16,1),(24,1)]) (.branch t2 .done (.deny [(1,1),(5,2),(18,1),(24,1),(27,2)])) t3) t18) t15) (.deny [(1,1),(2,1),(10,1),(18,1)])) (.branch (.branch t0 (.branch t0 (.branch t0 t62 (.deny [(1,2),(4,1),(9,2),(10,3),(22,1)])) t45) (.branch (.branch t1 t0 (.branch .done (.deny [(1,3),(7,1),(22,2),(24,1),(27,2)]) t14)) (.deny [(1,3),(7,1),(14,2),(20,1),(23,2)]) t18)) (.deny [(1,1),(10,1),(14,1),(18,1)]) t16)) (.branch (.deny [(0,1),(3,1),(16,1),(17,1)]) t99 t17) t19) (.deny [(1,1),(2,1),(12,1),(15,1)])) t46) (.branch (.branch t4 (.branch t5 (.branch (.branch t0 (.branch t0 (.branch (.branch t1 (.branch t2 .done (.deny [(1,3),(2,2),(10,2),(19,1),(24,1)])) (.branch .done (.deny [(1,3),(10,2),(14,2),(19,1),(24,1)]) (.deny [(1,1),(14,1),(17,1),(25,2)]))) (.branch (.branch (.deny [(0,2),(8,1),(23,2),(28,1)]) t2 .done) (.branch t2 .done (.deny [(1,2),(5,1),(10,1),(14,2),(24,1)])) t20) t18) t47) (.branch (.branch t0 (.branch t1 (.branch t2 .done (.deny [(1,2),(2,1),(9,1),(10,2),(24,1)])) t35) (.branch t74 (.branch t2 .done (.deny [(1,2),(9,1),(10,2),(14,1),(24,1)])) t20)) t48 (.deny [(1,1),(4,1),(10,1),(18,1),(24,1)]))) (.branch (.branch t21 t0 (.branch (.branch t1 (.branch t2 .done (.deny [(1,3),(2,2),(19,1),(22,2),(24,1)])) (.branch .done (.deny [(1,3),(14,2),(19,1),(22,2),(24,1)]) t37)) (.branch t36 (.branch t2 .done (.deny [(1,2),(5,2),(8,1),(14,3),(24,1)])) t20) t18)) (.branch t0 (.branch t0 (.branch t1 (.branch t2 .done (.deny [(1,2),(2,1),(9,1),(22,2),(24,1)])) t3) t3) t49) t16) t17) (.deny [(1,3),(2,2),(7,1),(10,2),(12,1)])) (.branch (.branch t0 (.branch t0 (.branch t0 (.branch (.branch t1 t0 (.branch .done (.deny [(1,3),(10,2),(19,1),(24,1),(27,2)]) t22)) (.branch t0 (.branch t2 .done (.deny [(1,2),(5,1),(10,1),(24,1),(27,2)])) t3) t18) t47) t35) (.branch (.branch t21 t0 (.branch (.branch t1 t0 (.branch .done (.deny [(1,3),(19,1),(22,2),(24,1),(27,2)]) (.deny [(1,1),(14,1),(22,1),(26,1)]))) (.branch t0 (.branch t2 .done (.deny [(1,2),(5,1),(22,1),(24,1),(27,2)])) t3) t18)) (.branch t0 (.branch t0 (.branch t1 t0 (.branch .done (.deny [(1,2),(9,2),(16,1),(22,3),(24,1)]) (.deny [(1,1),(14,1),(22,1),(26,1)]))) t3) t55) t16)) (.deny [(1,3),(7,1),(10,2),(12,1),(15,2)]) t44)) (.branch (.branch t23 t5 (.branch (.branch t0 (.branch t0 (.branch t0 (.branch t68 (.branch t2 .done (.deny [(1,2),(8,1),(14,3),(17,2),(24,1)])) t20) (.deny [(1,1),(4,1),(10,2),(22,1),(26,1)])) (.deny [(1,1),(2,1),(8,1),(24,1)])) (.branch (.branch t25 t0 (.branch t68 (.branch t2 .done (.deny [(1,2),(10,1),(14,2),(17,1),(24,1)])) t20)) t49 (.deny [(1,1),(8,1),(14,1),(18,1),(24,1)]))) (.branch t36 (.branch t0 (.branch t25 t0 (.branch (.branch (.deny [(0,1),(20,1),(21,1),(30,1)]) t2 .done) t3 t20)) t49) t16) t17)) (.branch t5 (.branch t0 (.branch t0 (.branch t0 (.branch t0 (.branch t0 (.branch t2 .done (.deny [(1,2),(10,1),(17,1),(24,1),(27,2)])) t3) t3) t3) t3) t3) (.deny [(1,2),(5,1),(10,1),(12,1),(15,2)])) t26) t46) (.deny [(1,1),(2,1),(9,1),(12,1)])) (.branch (.branch t38 (.branch t4 (.branch t5 (.branch (.branch (.deny [(0,1),(6,1),(18,2)]) t0 (.branch (.branch t0 (.branch t1 (.branch t2 .done t60) t37) (.branch t74 t50 t20)) t48 t15)) (.branch t0 (.branch t0 (.branch t0 (.branch t1 (.branch t2 .done (.deny [(1,2),(4,1),(21,2),(22,3),(24,1)])) t3) t3) (.deny [(1,1),(10,1),(16,1),(24,1)])) t51) t17) (.deny [(1,2),(4,1),(9,2),(10,3),(12,1)])) t35) (.branch (.branch t23 t5 (.branch (.branch (.deny [(0,1),(6,1),(18,2)]) t0 (.branch (.branch t25 t0 (.branch t68 (.branch t2 .done (.deny [(1,2),(10,2),(14,1),(21,1),(24,1)])) t20)) (.branch t0 (.branch t1 t74 t3) t3) t15)) (.branch t0 (.branch t0 (.branch t25 t0 (.branch (.branch (.deny [(0,1),(22,1),(23,1),(30,1)]) t2 .done) t3 t20)) t3) (.deny [(1,1),(10,1),(14,1),(18,1)])) t17)) (.branch t5 (.branch t0 (.branch t56 t0 (.branch (.branch t25 t0 (.branch t0 (.branch t2 .done (.deny [(1,2),(9,1),(22,2),(24,1),(27,1)])) t3)) t3 t15)) t3) (.deny [(1,2),(9,1),(10,2),(12,1),(15,1)])) t26)) (.branch (.deny [(0,1),(3,1),(6,1),(14,1)]) (.branch t4 (.branch t23 t5 (.branch (.branch t56 t0 t96) t3 t17)) t7) (.deny [(1,1),(9,2),(11,1),(14,1)])) (.deny [(1,1),(4,2),(9,2),(12,3)]))) (.branch (.branch (.deny [(0,1),(8,2),(11,1)]) (.branch (.branch (.deny [(0,1),(6,1),(12,2)]) (.branch (.branch t0 (.branch (.branch t0 (.branch (.branch (.deny [(0,1),(6,1),(24,2)]) (.branch .done .done t41) t42) (.branch t58 (.deny [(1,1),(10,1),(14,1),(24,1)]) t61) t18) (.deny [(1,1),(2,1),(10,1),(20,1)])) (.branch (.branch t0 (.branch (.deny [(0,1),(18,1),(24,2)]) (.branch .done .done (.deny [(1,2),(4,1),(9,2),(10,3),(24,1)])) (.deny [(1,3),(2,2),(7,1),(10,2),(22,1)])) (.branch t58 (.deny [(1,3),(7,1),(10,2),(14,2),(22,1)]) t61)) t55 t15) t16) (.deny [(1,1),(2,1),(10,1),(16,1)])) (.branch (.branch t0 (.branch t0 (.branch (.branch (.deny [(0,1),(6,1),(24,2)]) (.branch t0 .done t41) (.deny [(1,1),(2,1),(24,1),(27,1)])) (.branch t64 (.branch (.deny [(0,1),(3,1),(16,1),(26,1)]) .done t3) t20) t18) (.deny [(1,1),(2,1),(10,1),(20,1)])) (.branch (.branch t0 (.branch t1 (.branch t0 .done (.deny [(1,2),(4,1),(9,2),(10,3),(24,1)])) (.deny [(1,3),(2,2),(7,1),(22,1),(27,2)])) (.branch t64 (.deny [(1,3),(7,1),(14,2),(22,1),(27,2)]) (.deny [(1,1),(14,1),(22,1),(24,1),(27,1)]))) t55 t15)) (.branch (.deny [(0,1),(3,1),(18,1),(21,1)]) (.branch t0 (.branch t0 (.branch t1 (.branch (.deny [(0,1),(11,1),(20,1),(26,1)]) .done t3) t3) t3) t3) t16) t17) t44) (.deny [(1,1),(2,1),(12,1),(15,1)])) (.branch (.branch t5 (.branch t0 (.branch (.branch t0 (.branch t0 (.branch t58 t62 t20) t47) (.branch (.branch t1 (.branch t2 .done t35) t62) t52 t18)) (.branch (.branch (.deny [(0,1),(2,1),(13,1),(15,1)]) t0 (.branch t58 (.branch t36 .done t14) (.deny [(1,1),(4,1),(7,1),(10,1),(22,1)]))) t88 t15) t16) (.deny [(1,3),(2,2),(7,1),(10,2),(14,1)])) (.branch (.branch t0 (.branch t0 (.branch t0 t86 t43) t35) (.branch (.branch t11 t0 t86) t89 t15)) (.deny [(1,3),(7,1),(10,2),(14,1),(19,2)]) t17)) (.branch (.branch (.deny [(0,1),(2,1),(13,1),(20,1)]) t0 (.branch (.branch t0 (.branch t0 (.branch t0 t62 t28) t45) (.branch (.branch t1 t0 t62) (.deny [(1,3),(14,2),(19,1),(20,1),(23,2)]) t18)) (.branch t36 t91 t15) t16)) (.branch t0 t99 t3) t19) t26) t46) (.branch (.branch t4 (.branch t5 (.branch t0 (.branch (.branch t21 t0 (.branch (.branch t1 (.branch t2 .done t37) (.branch .done t50 t37)) t52 t18)) t95 t16) (.deny [(1,1),(6,1),(9,2),(10,2)])) t35) (.branch (.branch (.deny [(0,1),(6,1),(16,2)]) t0 (.branch (.branch t21 t0 (.branch (.branch t1 t0 (.branch .done .done t50)) (.branch (.deny [(0,1),(3,1),(6,1),(21,1)]) (.branch t2 .done (.deny [(1,2),(5,2),(8,1),(24,1),(27,3)])) t3) t18)) (.branch t0 t91 t3) t16)) (.branch t0 (.branch t0 (.branch t21 t0 (.branch (.branch t1 t0 t63) t3 t18)) t3) t3) t35)) (.branch t36 (.branch t5 (.branch t29 t0 (.branch (.branch t21 t0 (.branch t0 (.branch (.deny [(0,1),(9,1),(15,1),(18,1)]) (.branch t2 .done (.deny [(1,2),(17,2),(20,1),(24,1),(27,3)])) t3) t3)) t3 t16)) (.deny [(1,2),(5,2),(8,1),(12,1),(15,3)])) t26) (.deny [(1,1),(4,1),(7,1),(8,1),(11,1)]))) (.branch (.branch t10 (.branch t4 (.branch (.branch t0 (.branch t0 (.branch (.branch t0 (.branch t1 t62 t37) (.branch t58 t50 t61)) (.branch (.branch (.deny [(0,1),(2,1),(15,1),(26,1)]) t1 (.branch .done .done (.deny [(1,1),(4,1),(7,1),(10,1),(24,1)]))) (.branch t1 t65 (.deny [(1,2),(5,1),(10,1),(14,2),(22,1)])) t18) t15) (.deny [(1,1),(2,1),(8,1),(20,1)])) (.branch (.branch t0 (.branch t0 (.branch t1 t62 (.deny [(1,1),(2,1),(19,1),(20,1)])) t35) (.branch (.branch (.deny [(0,1),(2,1),(15,1),(26,1)]) t1 t62) (.branch t1 t65 (.deny [(1,2),(9,1),(10,2),(14,1),(22,1)])) t18)) t53 (.deny [(1,1),(4,1),(10,1),(16,1),(20,1)]))) (.branch (.branch (.deny [(0,1),(2,1),(13,1),(15,1)]) t0 (.branch (.branch t0 (.branch t1 (.branch t0 .done t30) t37) (.branch t64 t50 (.deny [(1,1),(10,1),(14,1),(24,1)]))) (.branch t36 (.branch t1 t64 (.deny [(1,2),(5,2),(8,1),(14,3),(22,1)])) t18) t15)) (.branch t0 (.branch t0 (.branch t0 (.branch t1 t63 t3) t3) t3) t51) t17) t19) t35) (.branch (.branch t5 (.branch t0 (.branch t0 (.branch (.branch t11 t0 (.branch t58 t52 (.deny [(1,1),(4,1),(10,1),(19,1),(22,1)]))) t88 t15) (.deny [(1,1),(6,1),(9,2),(10,2)])) t35) (.branch (.branch t31 t0 (.branch (.branch t11 t0 (.branch t64 (.branch (.deny [(0,1),(3,1),(6,1),(21,1)]) .done t3) t52)) t89 t15)) (.branch t0 (.branch t0 (.branch (.deny [(0,1),(18,1),(22,2)]) t0 (.branch (.branch t2 (.deny [(0,1),(5,1),(11,1),(18,1)]) .done) t3 (.deny [(1,1),(10,1),(16,1),(19,1)]))) t3) (.deny [(1,1),(10,1),(20,1),(21,1)])) t17)) (.branch t36 (.branch t0 (.branch t31 t0 (.branch (.branch (.deny [(0,1),(18,1),(22,2)]) t0 (.branch t0 (.branch (.deny [(0,1),(9,1),(15,1),(18,1)]) .done t3) t3)) t3 t15)) t3) t19) (.deny [(1,1),(4,1),(7,1),(10,1),(15,1)]))) (.branch (.branch t32 t4 (.branch (.branch t0 (.branch t0 (.branch t0 (.branch (.branch t33 t1 (.branch .done t52 t14)) (.branch t1 (.branch t2 .done (.deny [(1,1),(10,1),(16,1),(19,1)])) (.deny [(1,2),(8,1),(14,3),(17,2),(22,1)])) t18) t48) (.deny [(1,1),(2,1),(8,1),(20,1)])) (.branch (.branch t57 t0 (.branch t79 (.branch t1 t65 (.deny [(1,2),(10,1),(14,2),(17,1),(22,1)])) t18)) t51 t16)) (.branch t36 t100 t17) t19)) (.branch t4 (.branch t5 (.branch t0 (.branch t0 t95 t3) t3) t8) t7) (.branch (.branch t23 t5 (.branch t0 (.branch t0 (.branch t0 (.branch t25 t0 (.branch t68 t6 t28)) t3) t3) t3)) t7 t26)) (.branch (.branch t32 t4 (.branch t5 (.branch t0 (.branch t0 (.branch t21 t0 (.branch (.branch t33 t1 (.branch t2 .done t12)) t3 t18)) t3) t3) (.deny [(1,1),(7,1),(13,4)]))) (.branch t4 (.branch (.deny [(0,1),(8,1),(11,1),(14,1)]) (.branch t29 t0 (.branch (.branch (.deny [(0,1),(6,1),(15,1),(22,1)]) t0 (.branch t0 (.branch t1 t63 t6) t3)) t3 t53)) (.branch (.branch t39 t0 t96) (.branch t0 (.branch t21 (.branch t25 t0 (.branch t69 t6 t28)) (.branch (.branch t33 t1 t67) (.branch t1 (.branch (.deny [(0,1),(11,1),(20,1),(26,1)]) .done .done) t6) t3)) t3) t3)) t7) (.deny [(1,2),(2,1),(11,2),(14,1)]))) (.branch (.branch t10 t38 (.branch t4 (.branch t5 (.branch t0 (.branch t31 t0 (.branch (.branch t25 t0 (.branch t1 (.branch t2 .done (.deny [(1,1),(9,1),(22,1),(25,2)])) t13)) t3 t15)) t3) (.deny [(1,1),(9,1),(10,1),(13,2)])) (.deny [(1,1),(7,1),(11,4)]))) (.branch t38 (.branch (.deny [(0,1),(8,1),(12,1),(16,1)]) (.branch t40 t5 (.branch (.branch (.deny [(0,1),(6,1),(9,1),(15,1)]) t0 t97) t3 t17)) (.branch (.branch t29 t0 (.branch t0 (.branch t0 (.branch t0 t85 t3) t3) t3)) (.branch t0 (.branch t31 (.branch t21 t0 (.branch (.branch t34 t0 t67) t3 t18)) (.branch (.branch t25 t0 (.branch t0 (.branch t0 .done (.deny [(1,1),(6,1),(9,2),(22,2)])) t6)) (.branch t0 (.branch (.deny [(0,1),(11,1),(20,1),(24,1)]) t73 t59) t3) t3)) t3) t8)) (.branch (.deny [(0,1),(3,1),(11,2),(16,1)]) (.branch t23 (.branch t29 (.deny [(0,1),(11,1),(15,2),(20,1)]) (.branch (.branch t36 t0 (.branch t0 (.branch t0 t63 (.deny [(1,1),(19,1),(23,4)])) t3)) (.branch t0 (.branch t25 t85 (.branch (.deny [(0,1),(3,1),(23,2),(28,1)]) t63 t6)) t3) t3)) (.branch (.deny [(0,1),(3,1),(11,1),(15,2)]) (.branch t31 (.branch t21 (.deny [(0,1),(11,1),(15,1),(19,2)]) (.branch (.branch t34 t0 (.branch t0 .done t9)) (.branch t0 (.branch (.deny [(0,1),(8,1),(11,1),(26,1)]) .done .done) (.deny [(1,1),(19,1),(23,4)])) t3)) (.branch (.deny [(0,2),(3,2),(11,1),(16,1)]) (.branch t25 (.branch (.deny [(0,1),(11,1),(20,1),(24,1)]) (.deny [(0,2),(11,2),(15,1),(20,1)]) t59) (.branch (.deny [(0,1),(3,1),(11,1),(23,2)]) (.branch t27 .done .done) t13)) t3)) t3)) (.deny [(1,1),(7,1),(11,4)]))) (.deny [(1,1),(7,4),(12,1)]))) (.branch (.branch (.deny [(0,1),(8,2),(11,1)]) (.branch (.deny [(0,1),(10,1),(12,1),(13,1)]) (.branch t4 (.branch (.branch t29 t0 (.branch (.branch t0 (.branch t0 (.branch t1 t62 t61) t37) (.branch t79 t50 t18)) t53 (.deny [(1,1),(4,1),(10,1),(16,1),(20,1)]))) (.branch t0 (.branch t0 (.branch t0 (.branch t0 (.branch t1 t63 (.deny [(1,2),(4,1),(21,2),(22,1),(27,3)])) t3) t3) (.deny [(1,1),(10,1),(20,1),(21,1)])) t3) t19) (.deny [(1,2),(4,1),(9,2),(10,1),(15,3)])) (.deny [(1,1),(2,1),(7,1),(13,1)])) (.branch (.branch t32 t4 (.branch (.branch t29 t0 (.branch (.branch (.deny [(0,1),(6,1),(20,2)]) t0 (.branch t79 (.branch t1 t65 (.deny [(1,2),(10,2),(14,1),(21,1),(22,1)])) t18)) (.branch t0 (.branch t0 (.branch (.deny [(0,1),(14,1),(15,1),(26,1)]) t1 t70) t3) t55) t16)) (.branch t0 t100 t3) t19)) (.branch t4 (.branch t5 (.branch t29 t0 (.branch (.branch t21 t0 (.branch t0 (.branch t1 t66 t6) t3)) t3 t16)) t8) t7) (.deny [(1,1),(4,1),(7,1),(11,1)]))) (.branch (.deny [(0,1),(3,1),(10,1),(11,1)]) (.branch (.deny [(0,3),(3,2),(6,1),(8,1),(12,2)]) (.branch t32 t4 (.branch (.branch t29 t0 (.branch t0 (.branch t0 (.branch t0 t84 t3) t3) t3)) t8 t19)) (.branch (.branch t40 t5 (.branch t0 (.branch t0 (.branch t0 (.branch t25 t0 (.branch (.branch (.deny [(0,1),(14,1),(15,1),(30,1)]) t2 .done) t3 t20)) t3) t3) t3)) (.branch t5 (.branch t29 (.branch t31 t0 (.branch (.branch t25 t0 (.branch t0 (.branch t2 .done (.deny [(1,1),(9,1),(10,1),(25,2)])) t13)) t3 t15)) (.branch (.branch t21 t0 (.branch t0 (.branch t0 t66 (.deny [(1,1),(6,1),(9,2),(27,2)])) t3)) (.branch t0 (.branch t25 t84 (.branch (.branch (.deny [(0,1),(2,1),(3,1),(30,1)]) t2 .done) t66 t6)) t3) t3)) t8) t7)) (.branch (.deny [(0,1),(3,1),(9,2),(12,1)]) (.branch t32 (.branch t40 (.deny [(0,1),(11,1),(13,2),(16,1)]) (.branch (.branch t36 t0 t97) (.branch t0 (.branch (.deny [(0,1),(8,1),(11,1),(20,1)]) (.branch t25 t0 (.branch t75 t3 t20)) (.branch (.deny [(0,1),(3,1),(21,2),(24,1)]) (.branch t0 (.branch t56 (.deny [(0,1),(11,1),(25,2),(28,1)]) .done) t3) t3)) t3) t3)) (.branch (.deny [(0,1),(3,1),(11,1),(13,2)]) (.branch t29 (.branch (.deny [(0,2),(3,2),(11,1),(21,1)]) (.deny [(0,1),(11,1),(15,1),(17,2)]) (.branch (.branch t25 t0 (.branch t0 t72 t6)) (.branch t0 (.branch (.deny [(0,2),(8,2),(9,1),(11,2),(15,1)]) t73 (.branch (.deny [(0,1),(3,1),(23,1),(25,2)]) .done t9)) t3) t3)) (.branch (.deny [(0,1),(3,1),(11,1),(17,2)]) (.branch t21 (.branch t25 (.deny [(0,1),(11,1),(15,1),(21,2)]) (.branch t73 t72 t6)) (.branch (.deny [(0,1),(3,1),(11,1),(21,2)]) (.branch t34 (.branch t39 (.deny [(0,1),(11,1),(15,1),(25,2)]) .done) (.branch (.deny [(0,1),(3,1),(11,1),(25,2)]) .done t12)) t3)) t3)) (.deny [(1,1),(7,1),(13,4)]))) (.deny [(1,1),(7,1),(9,4)]))) (.deny [(1,1),(5,4),(8,1)])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem graph_verified : verify rank graphTree [] origin initial = true := by decide +kernel

theorem bounded_drift (f : ℕ → ℤ) (N a b : ℤ) (hN : 0≤N)
    (lo : ∀ k, 0 ≤ f k) (hi : ∀ k, f k ≤ N+6*k)
    (h : ∀ k, f (k+1)-f k = a*(N+6*k)+b) :
    a=0 ∧ 0≤b ∧ b≤6 := by
  have runaway (g : ℕ → ℤ) (K : ℕ) (inc : ∀ k ≥ K, 0 < g (k+1)-g k) :
      ∀ k : ℕ, g K + k ≤ g (K+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := inc (K+k) (by omega)
      rw [Nat.cast_succ,← Nat.add_assoc]
      omega
  let K := b.natAbs+8
  have hb : -((b.natAbs:ℕ):ℤ) ≤ b ∧ b ≤ (b.natAbs:ℤ) := by omega
  have upper : ¬ (∃ K : ℕ, ∀ k ≥ K, 6 < f (k+1)-f k) := by
    rintro ⟨j,hj⟩
    let g : ℕ → ℤ := fun k => f k-6*k
    have hg : ∀ k ≥ j, 0 < g (k+1)-g k := by
      intro k hk; have := hj k hk; dsimp [g]; omega
    let t := (N-g j).natAbs+1
    have hh := runaway g j hg t
    have hh' : g (j+t) ≤ N := by dsimp [g]; have := hi (j+t); omega
    dsimp [t] at hh hh'
    omega
  have lower : ¬ (∃ K : ℕ, ∀ k ≥ K, f (k+1)-f k < 0) := by
    rintro ⟨j,hj⟩
    have hg : ∀ k ≥ j, 0 < (-f (k+1))-(-f k) := by intro k hk; have := hj k hk; omega
    have hh := runaway (fun k => -f k) j hg ((f j).natAbs+1)
    have := lo (j+((f j).natAbs+1))
    omega
  have ha : a=0 := by
    rcases lt_trichotomy a 0 with ha|ha|ha
    · exfalso; apply lower; refine ⟨K,fun k hk => ?_⟩
      have ha' : a≤-1 := by omega
      have hh := mul_le_mul_of_nonneg_right ha' (show 0≤N+6*(k:ℤ) by positivity)
      have hd := h k
      dsimp [K] at hk
      omega
    · exact ha
    · exfalso; apply upper; refine ⟨K,fun k hk => ?_⟩
      have ha' : 1≤a := by omega
      have hh := mul_le_mul_of_nonneg_right ha' (show 0≤N+6*(k:ℤ) by positivity)
      have hd := h k
      dsimp [K] at hk
      omega
  subst a
  simp only [zero_mul,zero_add] at h
  refine ⟨rfl,?_,?_⟩
  · by_contra! hn; exact lower ⟨0,fun k _ => (h k) ▸ hn⟩
  · by_contra! hn; exact upper ⟨0,fun k _ => (h k) ▸ hn⟩

theorem eventually_same {T : Type} (r : T → ℕ) (u : ℕ → T)
    (edge : ∀ k, u k=u (k+1) ∨ r (u (k+1)) < r (u k)) :
    ∃ j : ℕ, ∀ k : ℕ, u (j+k)=u j := by
  classical
  let P := fun m => ∃ k, r (u k)=m
  have ex : ∃ m, P m := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  refine ⟨j,fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases edge (j+k) with he|hl
    · exact he.symm.trans ih
    · have hmin := Nat.find_min' ex (show P (r (u (j+k+1))) from ⟨_,rfl⟩)
      rw [ih,hj] at hl
      omega

def cycle (w : List Digit) (i : ℕ) := ((w++w).drop i).take 6

theorem slice_word (d : ℕ→Digit) (n i k : ℕ) (hi : i+6≤k) :
    ((word d n k).drop i).take 6 = word d (n+i) 6 := by
  have hdrop (u v : List Digit) (h : u.length=i) : (u++v).drop i=v := h ▸ List.drop_left
  have htake (u v : List Digit) (h : u.length=6) : (u++v).take 6=u := h ▸ List.take_left
  rw [show k=i+(6+(k-i-6)) by omega, word_add,hdrop _ _ (word_length _ _ _),
    word_add,htake _ _ (word_length _ _ _)]

theorem cyclic_words (d : ℕ→Digit) (N : ℕ) (w : List Digit)
    (stable : ∀ k : ℕ, word d (N+6*k) 6=w) (i : ℕ) (hi : i<6) (k : ℕ) :
    word d (N+i+6*k) 6 = cycle w i := by
  have h12 : word d (N+6*k) 12=w++w := by
    rw [show 12=6+6 by decide,word_add,stable,show N+6*k+6=N+6*(k+1) by omega,stable]
  rw [cycle,← h12,slice_word d (N+6*k) i 12 (by omega)]
  congr 1; omega

def alpha : List Digit → ℤ
  | a::b::_::d::e::_ => -a.val-b.val+d.val+e.val
  | _ => 0

def beta : List Digit → ℤ
  | _::b::c::d::e::_ => b.val+4*c.val+7*d.val+6*e.val
  | _ => 0

theorem six_elements (w : List Digit) (hl : w.length=6) :
    ∃ a b c d e f : Digit, w=[a,b,c,d,e,f] := by
  rcases w with _|⟨a,w⟩; · simp at hl
  rcases w with _|⟨b,w⟩; · simp at hl
  rcases w with _|⟨c,w⟩; · simp at hl
  rcases w with _|⟨d,w⟩; · simp at hl
  rcases w with _|⟨e,w⟩; · simp at hl
  rcases w with _|⟨f,w⟩; · simp at hl
  cases w with
  | nil => exact ⟨_,_,_,_,_,_,rfl⟩
  | cons => simp at hl

theorem six_displacement (w : List Digit) (hl : w.length=6) (p : DigState) :
    ((exec origin w).eval p).x - p.x = alpha w*p.clock + beta w := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six_elements w hl
  simp only [exec,origin,Frame.step,Frame.eval,Form.eval,Form.add,Form.con,Form.scale,alpha,beta]
  ring

def allWords : ℕ → List (List Digit)
  | 0 => [[]]
  | k+1 => [.neg,.nil,.pos].flatMap fun d => (allWords k).map (d :: ·)

theorem in_allWords (w : List Digit) : w ∈ allWords w.length := by
  induction w with
  | nil => simp [allWords]
  | cons d w ih =>
    simp only [List.length_cons,allWords,List.mem_flatMap,List.mem_map]
    exact ⟨d,by cases d <;> simp,_,ih,rfl⟩

def admissible (w : List Digit) : Prop := ∀ i : Fin 6,
  alpha (cycle w i)=0 ∧ 0≤beta (cycle w i) ∧ beta (cycle w i)≤6

def recognized (w : List Digit) : Prop :=
  (∀ i : Fin 6, beta (cycle w i)=0) ∨
  (∃ j : Fin 6, ∀ i : Fin 6, beta (cycle w i)=(pattern ((j.val+i.val)%6):ℤ))

instance (w : List Digit) : Decidable (admissible w) := by unfold admissible; infer_instance
instance (w : List Digit) : Decidable (recognized w) := by unfold recognized; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_checks : (allWords 6).all (fun w => decide (admissible w → recognized w)) = true := by
  decide +kernel

theorem recognized_of_admissible (w : List Digit) (hl : w.length=6) (h : admissible w) :
    recognized w := by
  have hm := in_allWords w
  rw [hl] at hm
  exact (of_decide_eq_true (List.all_eq_true.mp profile_checks w hm)) h

theorem regular_block (s N : ℕ) (hn : 2≤N) (hs : s≤N) (w : List Digit)
    (stable : ∀ k : ℕ, word (letter s) (N+6*k) 6=w) (i : Fin 6) :
    alpha (cycle w i)=0 ∧ 0≤beta (cycle w i) ∧ beta (cycle w i)≤6 ∧
    ∀ k : ℕ, (seq s (N+i+6*k):ℤ) = seq s (N+i) + (k:ℤ)*beta (cycle w i) := by
  let f := fun k : ℕ => (seq s (N+i+6*k):ℤ)
  have diff (k : ℕ) : f (k+1)-f k =
      alpha (cycle w i)*((N+i:ℕ)+6*(k:ℤ))+beta (cycle w i) := by
    let j := N+i.val+6*k
    have he := run_actual s j (by dsimp [j]; omega) (by dsimp [j]; omega) 6
      (actual s j) origin (origin_eval _)
    have hw : word (letter s) j 6=cycle w i := cyclic_words _ _ _ stable _ i.isLt k
    have hl : (word (letter s) j 6).length=6 := word_length _ _ _
    have hd := six_displacement _ hl (actual s j)
    rw [he,hw] at hd
    change (seq s (j+6):ℤ)-seq s j = alpha _*(j:ℤ)+beta _ at hd
    dsimp [f,j] at *
    rw [show N+i.val+6*(k+1)=N+i.val+6*k+6 by omega]
    exact hd
  obtain ⟨ha,hb,hc⟩ := bounded_drift f (N+i:ℕ) _ _ (by positivity) (fun k => by dsimp [f]; positivity)
    (fun k => by
      have hx := (bounds s (N+i+6*k) (by omega) (by omega)).2.2.2.1
      change (seq s _ : ℤ) ≤ _ at hx
      dsimp [f]; push_cast at *; omega) diff
  refine ⟨ha,hb,hc,fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := diff k
    rw [ha,zero_mul,zero_add] at hd
    dsimp [f] at hd
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

theorem successive (s n : ℕ) (hn : 128≤n) (hs : s≤n) :
    word (letter s) n 6 = word (letter s) (n+6) 6 ∨
    rank (word (letter s) (n+6) 6) < rank (word (letter s) n 6) := by
  let w := word (letter s) n 12
  have he := verify_sound rank _ [] origin initial graph_verified (actual s n) w
    (initial_holds s n hn hs) (follows_actual s n (by omega) hs 12 _ _ (origin_eval _))
    (by simp [w])
  have hw : w = word (letter s) n 6 ++ word (letter s) (n+6) 6 := word_add _ n 6 6
  rw [List.nil_append,ordered,hw] at he
  have ht (u v : List Digit) (h:u.length=6) : (u++v).take 6 = u := h ▸ List.take_left
  have hd (u v : List Digit) (h:u.length=6) : (u++v).drop 6 = v := h ▸ List.drop_left
  rwa [ht _ _ (word_length _ _ _),hd _ _ (word_length _ _ _)] at he

theorem stable_from_one (s N : ℕ) (hn : 128≤N) (hs:s≤N)
    (h1 : rank (word (letter s) N 6)=1) :
    ∀ k : ℕ, word (letter s) (N+6*k) 6 = word (letter s) N 6 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := successive s (N+6*k) (by omega) (by omega)
    rw [show N+6*k+6=N+6*(k+1) by omega,ih] at h
    rcases h with hh|hh
    · exact hh.symm
    · rw [h1] at hh; unfold rank at hh; omega

theorem flat_at (s N : ℕ)
    (periods : ∀ i : Fin 6, ∀ k : ℕ, seq s (N+i+6*k)=seq s (N+i)) :
    ∀ n ≥ N, seq s (n+6)=seq s n := by
  intro n hn
  let i : Fin 6 := ⟨(n-N)%6, Nat.mod_lt _ (by decide)⟩
  let k := (n-N)/6
  have he : n=N+i.val+6*k := by dsimp [i,k]; omega
  calc
    seq s (n+6)=seq s (N+i+6*(k+1)) := by congr 1; omega
    _=seq s (N+i) := periods i (k+1)
    _=seq s n := by rw [he]; exact (periods i k).symm

theorem exact_flat (s N : ℕ) (hn : 2≤N) (hs : s≤N) (w : List Digit)
    (stable : ∀ k, word (letter s) (N+6*k) 6=w)
    (hz : ∀ i : Fin 6, beta (cycle w i)=0) : ∀ n≥N, seq s (n+6)=seq s n := by
  apply flat_at
  intro i k
  have he := (regular_block s N hn hs w stable i).2.2.2 k
  rw [hz i,mul_zero,add_zero] at he
  exact_mod_cast he

theorem exact_growth (s N : ℕ) (hn : 2≤N) (hs : s≤N) (w : List Digit)
    (stable : ∀ k, word (letter s) (N+6*k) 6=w)
    (hz : ∃ j : Fin 6, ∀ i : Fin 6, beta (cycle w i)=(pattern ((j.val+i.val)%6):ℤ)) :
    growing s := by
  obtain ⟨j,hj⟩ := hz
  refine ⟨N,j.val,fun i hi k => ?_⟩
  let ii : Fin 6 := ⟨i,hi⟩
  have he := (regular_block s N hn hs w stable ii).2.2.2 k
  rw [hj ii] at he
  exact_mod_cast he

def nilWord := List.replicate 6 Digit.nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zero_checks : (allWords 6).all (fun w => decide
    ((admissible w ∧ ∀ i : Fin 6, beta (cycle w i)=0) → w=nilWord)) = true := by decide +kernel

private def nilValue (q : DigState) (i : ℕ) : ℤ :=
  ((exec origin (List.replicate i Digit.nil)).eval q).x

private theorem short_fixed (q : DigState) (p : ℕ) (hlo : 0<p) (hhi : p<6)
    (h0 : nilValue q p=q.x) (h1 : nilValue q (p+1)=q.y) :
    q.x=2*q.carry ∧ q.y=2*q.carry := by
  interval_cases p <;>
    norm_num [nilValue,exec,origin,Frame.step,Frame.eval,Form.eval,Form.add,Form.con,
      Form.scale,Digit.val,List.replicate_succ] at h0 h1 <;> constructor <;> omega

private theorem row_fixed (q : DigState) (hx : q.x=2*q.carry) (hy : q.y=2*q.carry)
    (i : Fin 6) : nilValue q i=q.x := by
  fin_cases i <;>
    norm_num [nilValue,exec,origin,Frame.step,Frame.eval,Form.eval,Form.add,Form.con,
      Form.scale,Digit.val,List.replicate_succ,hx,hy] <;> omega

theorem periodic_iterate (s N : ℕ) (tail : ∀ n≥N,seq s (n+6)=seq s n) (m : ℕ) (hm : N ≤ m)
    (k : ℕ) : seq s (m+6*k)=seq s m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m+6*(k+1)=m+6*k+6 by omega,tail (m+6*k) (by omega),ih]

theorem rigid_tail (s N : ℕ) (hn : 2≤N) (hs : s≤N)
    (stable : ∀ k,word (letter s) (N+6*k) 6=nilWord) :
    constantTail s ∨ leastSix s := by
  have zero : ∀ i : Fin 6, beta (cycle nilWord i)=0 := by decide +kernel
  have six := exact_flat s N hn hs nilWord stable zero
  by_cases small : ∃ p : ℕ, 0<p ∧ p<6 ∧ hasPeriod s p
  · obtain ⟨p,hp,hp',K,period⟩ := small
    let B := N+6*K
    have hBN : N≤B := by dsimp [B]; omega
    have hBK : K≤B := by dsimp [B]; omega
    have hw := stable K
    change word (letter s) B 6=nilWord at hw
    let q := actual s B
    have values (i : ℕ) (hi : i≤6) : nilValue q i=seq s (B+i) := by
      have hj : word (letter s) B i=List.replicate i .nil := by
        have ht (u v : List Digit) (h : u.length=i) : (u++v).take i=u := h ▸ List.take_left
        have he : word (letter s) B 6=word (letter s) B i ++ word (letter s) (B+i) (6-i) :=
          by rw [← word_add,show i+(6-i)=6 by omega]
        have hh := congrArg (List.take i) hw
        rw [he,ht _ _ (word_length _ _ _)] at hh
        change word (letter s) B i = (List.replicate 6 Digit.nil).take i at hh
        rwa [List.take_replicate,Nat.min_eq_left hi] at hh
      have he := run_actual s B (by omega) (by omega) i q origin (origin_eval q)
      rw [hj] at he
      exact congrArg DigState.x he
    have h0 : nilValue q p=q.x := by rw [values p (by omega),period B hBK]; rfl
    have h1 : nilValue q (p+1)=q.y := by
      rw [values (p+1) (by omega),show B+(p+1)=B+1+p by omega,period (B+1) (by omega)]; rfl
    obtain ⟨hx,hy⟩ := short_fixed q p hp hp' h0 h1
    refine Or.inl ⟨B,seq s B,fun n h => ?_⟩
    let i : Fin 6 := ⟨(n-B)%6,Nat.mod_lt _ (by decide)⟩
    let k := (n-B)/6
    have hrep : n=B+i.val+6*k := by dsimp [i,k]; omega
    have hv := values i (by omega)
    rw [row_fixed q hx hy i] at hv
    change (seq s B:ℤ)=seq s (B+i) at hv
    calc
      seq s n=seq s (B+i) := hrep ▸ periodic_iterate s N six (B+i) (by omega) k
      _=seq s B := by exact_mod_cast hv.symm
  · exact Or.inr ⟨⟨N,six⟩,fun p hp hp' h => small ⟨p,hp,hp',h⟩⟩

theorem strong_universal (s : ℕ) : constantTail s ∨ leastSix s ∨ growing s := by
  let M := max s 128
  let words := fun k => word (letter s) (M+6*k) 6
  have edges (k : ℕ) : words k=words (k+1) ∨ rank (words (k+1)) < rank (words k) := by
    have hM : 128≤M := le_max_right _ _
    have hs : s≤M := le_max_left _ _
    have h := successive s (M+6*k) (by omega) (by omega)
    simpa only [words, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using h
  obtain ⟨j,hj⟩ := eventually_same rank words edges
  let N := M+6*j
  let w := words j
  have hn : 128≤N := by dsimp [N,M]; omega
  have hs : s≤N := by dsimp [N,M]; omega
  have stable (k : ℕ) : word (letter s) (N+6*k) 6=w := by
    simpa only [N,w,words,Nat.mul_add,Nat.add_assoc] using hj k
  have hl : w.length=6 := word_length _ _ _
  have had : admissible w := fun i => by
    obtain ⟨a,b,c,_⟩ := regular_block s N (by omega) hs w stable i
    exact ⟨a,b,c⟩
  rcases recognized_of_admissible w hl had with hz|hz
  · have hm := in_allWords w
    rw [hl] at hm
    have hnil := (of_decide_eq_true (List.all_eq_true.mp zero_checks w hm)) ⟨had,hz⟩
    exact (rigid_tail s N (by omega) hs (fun k => (stable k).trans hnil)).imp_right Or.inl
  · exact Or.inr (Or.inr (exact_growth s N (by omega) hs w stable hz))

private def seedWord : ℕ → List Digit
  | 1 | 31 | 100 => [.pos,.neg,.pos,.nil,.nil,.nil]
  | 2 | 20 | 40 | 60 => [.neg,.pos,.nil,.nil,.nil,.pos]
  | 15 | 33 | 34 | 35 | 36 => [.pos,.nil,.nil,.nil,.pos,.neg]
  | 21 | 22 | 42 | 85 | 88 | 98 => [.nil,.nil,.nil,.pos,.neg,.pos]
  | 65 => [.nil,.pos,.neg,.pos,.nil,.nil]
  | 87 | 92 | 93 | 97 => [.nil,.nil,.pos,.neg,.pos,.nil]
  | _ => [.nil,.nil,.nil,.nil,.nil,.nil]

private def seedChecked (s : ℕ) : Prop :=
  word (letter s) 128 6=seedWord s ∧ rank (seedWord s)=1 ∧
  (if s∈linearSeeds then
    ∃ j : Fin 6, ∀ i : Fin 6, beta (cycle (seedWord s) i)=(pattern ((j.val+i.val)%6):ℤ)
   else ∀ i : Fin 6, beta (cycle (seedWord s) i)=0)

private instance (s : ℕ) : Decidable (seedChecked s) := by
  unfold seedChecked; split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallSeedChecks : ∀ t : Fin 100, seedChecked (t.val+1) := by decide +kernel

theorem small_cases (s : ℕ) (hp : 0<s) (hs : s≤100) :
    (s∈linearSeeds → growing s) ∧
    (s∉linearSeeds → ∀ n≥128, seq s (n+6)=seq s n) := by
  let t : Fin 100 := ⟨s-1,by omega⟩
  have he : t.val+1=s := by dsimp [t]; omega
  have hc := smallSeedChecks t
  rw [he] at hc
  obtain ⟨hw,hr,hp⟩ := hc
  have hsr : rank (word (letter s) 128 6)=1 := hw ▸ hr
  have stable (k : ℕ) : word (letter s) (128+6*k) 6=seedWord s :=
    (stable_from_one s 128 (by decide) (by omega) hsr k).trans hw
  constructor
  · intro hm; rw [if_pos hm] at hp
    exact exact_growth s 128 (by decide) (by omega) _ stable hp
  · intro hm; rw [if_neg hm] at hp
    exact exact_flat s 128 (by decide) (by omega) _ stable hp

theorem growth_not_flat (s : ℕ) (hg : growing s) : ¬flat s := by
  rintro ⟨M,period⟩
  obtain ⟨N,j,grows⟩ := hg
  let k := M+1
  have h₀ := grows 0 (by decide) k
  have h₁ := grows 0 (by decide) (k+1)
  simp only [Nat.add_zero] at h₀ h₁
  have h := period (N+6*k) (by dsimp [k]; omega)
  rw [show N+6*k+6=N+6*(k+1) by omega,h₁,h₀,Nat.add_mul,Nat.one_mul] at h
  have hp : 0<pattern (j%6) := by
    have hlt := Nat.mod_lt j (by decide : 0<6)
    generalize j%6=i at *; interval_cases i <;> decide
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem observed_nonconstant : ∀ t : Fin 100, let s:= t.val+1
    s∉linearSeeds → s≠8 → s≠38 →
    ∃ i : Fin 6, seq s (128+i) ≠ seq s 128 := by decide +kernel

theorem small_trichotomy (s : ℕ) (hs : 0<s) (hs' : s≤100) :
    if s∈linearSeeds then growing s
    else if s=8 ∨ s=38 then constantTail s else leastSix s := by
  obtain ⟨growth,period⟩ := small_cases s hs hs'
  split
  next h => exact growth h
  next h =>
    have cyc := period h
    split
    next hc =>
      rcases hc with rfl|rfl
      · refine ⟨128,2,fun n hn => ?_⟩
        let i : Fin 6 := ⟨(n-128)%6,Nat.mod_lt _ (by decide)⟩
        let k := (n-128)/6
        have he : n=128+i.val+6*k := by dsimp [i,k]; omega
        have hsix : ∀ j : Fin 6, seq 8 (128+j)=2 := by decide +kernel
        rw [he,periodic_iterate 8 128 cyc (128+i) (by omega) k,hsix]
      · refine ⟨128,4,fun n hn => ?_⟩
        let i : Fin 6 := ⟨(n-128)%6,Nat.mod_lt _ (by decide)⟩
        let k := (n-128)/6
        have he : n=128+i.val+6*k := by dsimp [i,k]; omega
        have hsix : ∀ j : Fin 6, seq 38 (128+j)=4 := by decide +kernel
        rw [he,periodic_iterate 38 128 cyc (128+i) (by omega) k,hsix]
    next hc =>
      rcases strong_universal s with c|periodSix|g
      · obtain ⟨B,m,const⟩ := c
        let t : Fin 100 := ⟨s-1,by omega⟩
        have he : t.val+1=s := by dsimp [t]; omega
        have hdiff := observed_nonconstant t
        dsimp only at hdiff
        rw [he] at hdiff
        obtain ⟨i,hi⟩ := hdiff h (by tauto) (by tauto)
        have h₁ := periodic_iterate s 128 cyc (128+i) (by omega) B
        have h₂ := periodic_iterate s 128 cyc 128 (by omega) B
        rw [const _ (by omega)] at h₁ h₂
        exact False.elim (hi (h₁.symm.trans h₂))
      · exact periodSix
      · exact False.elim (growth_not_flat s g ⟨128,cyc⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem named_examples :
    (∀ n≥3,seq 8 n=2) ∧ (∀ n≥5,seq 38 n=4) ∧
    (∀ n≥2,seq 3 (n+6)=seq 3 n) ∧ (∀ n≥2,seq 5 (n+6)=seq 5 n) := by
  have base s (hs:0<s) (hs':s≤100) (h:s∉linearSeeds) := (small_cases s hs hs').2 h
  have const (s B m : ℕ) (hb:B≤128) (tail:∀ n≥128,seq s (n+6)=seq s n)
      (test:∀ n : Fin 134, B≤n.val → seq s n=m) : ∀ n≥B,seq s n=m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hh : n<134
      · exact test ⟨n,hh⟩ hn
      · rw [show n=(n-6)+6 by omega,tail (n-6) (by omega)]
        exact ih _ (by omega) (by omega)
  have per (s : ℕ) (tail:∀ n≥128,seq s (n+6)=seq s n)
      (test:∀ n : Fin 128, 2≤n.val → seq s (n.val+6)=seq s n) : ∀ n≥2,seq s (n+6)=seq s n := by
    intro n hn
    by_cases hh:n<128
    · exact test ⟨n,hh⟩ hn
    · exact tail n (by omega)
  exact ⟨const 8 3 2 (by decide) (base 8 (by decide) (by decide) (by decide)) (by decide +kernel),
    const 38 5 4 (by decide) (base 38 (by decide) (by decide) (by decide)) (by decide +kernel),
    per 3 (base 3 (by decide) (by decide) (by decide)) (by decide +kernel),
    per 5 (base 5 (by decide) (by decide) (by decide)) (by decide +kernel)⟩

end OMA.S_oeis_a372865

open OMA.S_oeis_a372865

theorem OMA.solution : type_of% @OMA.S_oeis_a372865.main := by
  obtain ⟨h8,h38,h3,h5⟩ := named_examples
  refine ⟨?_,strong_universal,small_trichotomy,h8,h38,h3,h5,fun h =>
    growth_not_flat 5 h ⟨2,h5⟩⟩
  intro s
  refine ⟨by simp [seq],fun n hn => ?_⟩
  rw [← OMA.S_oeis_a372865.total_def,seq,if_neg (show n≠1 by omega)]
