import OMAStatements.S_oeis_a118767

-- Credit: @i-qedaudit

/-!
# A fixed point of the greedy decimal edit sequence above 10^8

At index 100000207 the value of OEIS A118763 is 100000207. The proof
certifies each greedy choice in a finite prefix. It reuses a suffix run
when every smaller prefix has been visited and the chosen neighbor stays
within the current prefix. The 128 rows below cover nine digit lengths.
At each change of length the proof checks insertion, deletion, and
substitution directly against the ordinary decimal representation.

The sequence and the fixed-point question are recorded at
https://oeis.org/A118763 and https://oeis.org/A118767.
-/
namespace GreedyDecimal
open OMA.S_oeis_a118767

private def original (x y : ℕ) := OneEdit (decimalDigits x) (decimalDigits y)

/-- A run remembers the set visited before the first move as well as its endpoint. -/
private inductive Run (edge : ℕ → ℕ → Prop) :
    ℕ → Set ℕ → ℕ → ℕ → Set ℕ → Prop
  | nil (x S) : Run edge x S 0 x S
  | snoc {x S n y T z} : Run edge x S n y T →
      edge y z → z∉T → (∀ w<z, edge y w → w∈T) →
      Run edge x S (n+1) z (insert z T)

private theorem Run.join {edge x S n y T m z U}
    (r : Run edge x S n y T) (t : Run edge y T m z U) : Run edge x S (n+m) z U := by
  induction t with
  | nil => exact r
  | snoc _ e f l ih => exact .snoc ih e f l

private theorem Run.grows {edge x S n y T} (r : Run edge x S n y T) : S⊆T := by
  induction r with
  | nil => exact Set.Subset.rfl
  | snoc _ _ _ _ ih => exact ih.trans (Set.subset_insert ..)

/-- All single-coordinate changes in a word of width k, ordered from its
most significant digit when the resulting numbers are compared. -/
private def neighbors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, x =>
    let B := 10^k
    let d := x/B
    let u := x%B
    (neighbors k u).map (fun w => d*B+w) ++
      (((List.range 10).filter (fun a => a≠d)).map (fun a => a*B+u))

private def H (k x y : ℕ) := y∈neighbors k x

private theorem bounded {k x y : ℕ} (hx : x<10^k) (h : H k x y) : y<10^k := by
  induction k generalizing x y with
  | zero => simp [H,neighbors] at h
  | succ k ih =>
    have bp : 0<10^k := by positivity
    have digit : x/10^k<10 := (Nat.div_lt_iff_lt_mul bp).mpr (by simpa [pow_succ,mul_comm] using hx)
    have ux := Nat.mod_lt x bp
    simp only [H,neighbors,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
      decide_eq_true_eq] at h
    rcases h with ⟨w,hw,rfl⟩|⟨w,⟨hw,_⟩,rfl⟩
    · have small := ih ux hw
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (10^k) (Nat.succ_le_of_lt digit)]
    · rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (10^k) (Nat.succ_le_of_lt hw)]

private theorem end_bounded {k x S n y T} (r : Run (H k) x S n y T) (hx : x<10^k) : y<10^k := by
  induction r with
  | nil => exact hx
  | snoc _ e _ _ ih => exact bounded ih e

private theorem split_digits {B u : ℕ} (hu : u<B) (d : ℕ) :
    (d*B+u)/B=d ∧ (d*B+u)%B=u := by
  have bp : 0<B := Nat.zero_lt_of_lt hu
  constructor
  · rw [Nat.mul_comm d B,Nat.mul_add_div bp,Nat.div_eq_of_lt hu,Nat.add_zero]
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hu]

private theorem H_same {k d u v : ℕ} (hu : u<10^k) (hv : v<10^k) :
    H (k+1) (d*10^k+u) (d*10^k+v) ↔ H k u v := by
  have a := split_digits hu d
  unfold H
  simp only [neighbors,a.1,a.2,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro (⟨w,hw,eq⟩|⟨e,⟨_,ne⟩,eq⟩)
    · simpa [Nat.add_left_cancel eq] using hw
    · have id := congrArg (·/10^k) eq
      rw [(split_digits hu e).1,(split_digits hv d).1] at id
      exact (ne id).elim
  · intro h
    exact Or.inl ⟨v,h,rfl⟩

private def liftSet (base : ℕ) (outside A : Set ℕ) : Set ℕ :=
  {v | v<base ∨ v∈outside ∨ (base≤v ∧ v-base∈A)}

private theorem lift_insert (base z : ℕ) (out A : Set ℕ) :
    liftSet base out (insert z A) = insert (base+z) (liftSet base out A) := by
  ext v
  simp only [liftSet,Set.mem_ofPred_eq,Set.mem_insert_iff]
  constructor
  · rintro (lo|o|⟨ge,eq|inA⟩)
    · exact Or.inr (Or.inl lo)
    · exact Or.inr (Or.inr (Or.inl o))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr ⟨ge,inA⟩))
  · rintro (rfl|lo|o|⟨ge,inA⟩)
    · exact Or.inr (Or.inr ⟨by omega,Or.inl (by omega)⟩)
    · exact Or.inl lo
    · exact Or.inr (Or.inl o)
    · exact Or.inr (Or.inr ⟨ge,Or.inr inA⟩)

/-- Prefixing a digit preserves a run if all smaller numbers have been visited
and the remembered outside values are disjoint from the translated block. -/
private theorem lift_run {k x A n y C} (r : Run (H k) x A n y C) (hx : x<10^k)
    (d : ℕ) (out : Set ℕ) (away : ∀ v<10^k, d*10^k+v∉out) :
    Run (H (k+1)) (d*10^k+x) (liftSet (d*10^k) out A) n
      (d*10^k+y) (liftSet (d*10^k) out C) := by
  induction r with
  | nil => exact .nil _ _
  | @snoc _ t T z pre adj fresh least ih =>
    have ht := end_bounded pre hx
    have hz := bounded ht adj
    rw [lift_insert]
    apply Run.snoc ih ((H_same ht hz).mpr adj)
    · intro bad
      rcases bad with low|hit|⟨_,inside⟩
      · omega
      · exact away z hz hit
      · exact fresh (by simpa using inside)
    · intro w lt e
      by_cases early : w<d*10^k
      · exact Or.inl early
      · have add : d*10^k+(w-d*10^k)=w := by omega
        have small : w-d*10^k<z := by omega
        have edge := (H_same ht (small.trans hz) (d:=d)).mp (by simpa only [add] using e)
        exact Or.inr (Or.inr ⟨by omega,least _ small edge⟩)


/-- The visited set is the interval below lo together with a short list
of points visited ahead of that interval. -/
private structure Frame where
  x : ℕ
  lo : ℕ
  extra : List ℕ
  deriving DecidableEq

private def Frame.seen (s : Frame) : Set ℕ := {v | v<s.lo ∨ v∈s.extra}

private def tidy (x lo : ℕ) : List ℕ → Frame
  | [] => ⟨x,lo,[]⟩
  | a::t => if a≤lo then tidy x (max lo (a+1)) t else ⟨x,lo,a::t⟩

private def insertExtra (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::t => if a≤b then a::b::t else b::insertExtra a t

private def orderExtras : List ℕ → List ℕ
  | [] => []
  | a::t => insertExtra a (orderExtras t)

private theorem mem_insertExtra (a v : ℕ) (ex : List ℕ) :
    v∈insertExtra a ex ↔ v=a ∨ v∈ex := by
  induction ex with
  | nil => simp [insertExtra]
  | cons b t ih =>
    simp only [insertExtra]
    split <;> simp only [List.mem_cons,ih]
    tauto

private theorem mem_orderExtras (v : ℕ) (ex : List ℕ) : v∈orderExtras ex ↔ v∈ex := by
  induction ex with
  | nil => rfl
  | cons a t ih => simp only [orderExtras,mem_insertExtra,ih,List.mem_cons]

private def pack (x lo : ℕ) (ex : List ℕ) := tidy x lo (orderExtras ex)

private theorem tidy_x (x lo : ℕ) (ex : List ℕ) : (tidy x lo ex).x=x := by
  induction ex generalizing lo with
  | nil => rfl
  | cons a t ih => simp only [tidy]; split <;> simp [ih]

private theorem tidy_seen (x lo v : ℕ) (ex : List ℕ) :
    v∈(tidy x lo ex).seen ↔ v<lo ∨ v∈ex := by
  induction ex generalizing lo with
  | nil => rfl
  | cons a t ih =>
    simp only [tidy,List.mem_cons]
    split
    · rw [ih,lt_max_iff]
      by_cases mem : v∈t <;> simp [mem]
      omega
    · simp [Frame.seen]

private theorem pack_x (x lo : ℕ) (ex : List ℕ) : (pack x lo ex).x=x := tidy_x ..
private theorem pack_seen (x lo v : ℕ) (ex : List ℕ) :
    v∈(pack x lo ex).seen ↔ v<lo ∨ v∈ex := by simp [pack,tidy_seen,mem_orderExtras]

private def cropExtra (b B : ℕ) (ex : List ℕ) : List ℕ :=
  (ex.filter (fun z => decide (b≤z ∧ z<b+B))).map (·-b)
private def outExtra (b B : ℕ) (ex : List ℕ) : List ℕ :=
  ex.filter (fun z => decide (¬(b≤z ∧ z<b+B)))
private def crop (s : Frame) (b B : ℕ) : Frame := ⟨s.x-b,s.lo-b,cropExtra b B s.extra⟩
private def embed (s child : Frame) (b B : ℕ) : Frame :=
  pack (b+child.x) (b+child.lo) (outExtra b B s.extra ++ child.extra.map (b+·))

private theorem mem_crop (b B v : ℕ) (ex : List ℕ) :
    v∈cropExtra b B ex ↔ v<B ∧ b+v∈ex := by
  simp only [cropExtra,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨hz,l,r⟩,eq⟩
    exact ⟨by omega,by simpa only [show b+v=z by omega] using hz⟩
  · rintro ⟨l,h⟩
    exact ⟨b+v,⟨h,by omega,by omega⟩,by omega⟩

private theorem crop_seen (s : Frame) (b B : ℕ) (low : b ≤ s.lo) (top : s.lo≤b+B) :
    s.seen=liftSet b {z | z∈outExtra b B s.extra} (crop s b B).seen := by
  ext v
  simp only [Frame.seen,liftSet,crop,Set.mem_ofPred_eq,outExtra,List.mem_filter,decide_eq_true_eq,
    mem_crop]
  by_cases early : v<b
  · omega
  · rw [show b+(v-b)=v by omega]
    have ge : b≤v := by omega
    by_cases mem : v∈s.extra <;> by_cases small : v<b+B <;> simp [mem,small,early,ge] <;> omega

private theorem embed_seen (s child : Frame) (b B : ℕ) :
    (embed s child b B).seen=liftSet b {z | z∈outExtra b B s.extra} child.seen := by
  ext v
  have mapv : v∈child.extra.map (b+·) ↔ b≤v ∧ v-b∈child.extra := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨by omega,by simpa using h⟩
    · rintro ⟨ge,h⟩
      exact ⟨v-b,h,by omega⟩
  unfold embed
  rw [pack_seen]
  simp only [List.mem_append,mapv,liftSet,Frame.seen,Set.mem_ofPred_eq]
  by_cases ex : v∈outExtra b B s.extra <;> by_cases inner : v-b∈child.extra <;>
    by_cases ge : b≤v <;> simp [ex,inner,ge] <;> omega

private structure Row where
  k : ℕ
  first : Frame
  moves : ℕ
  last : Frame

private def Row.valid (r : Row) := Run (H r.k) r.first.x r.first.seen r.moves r.last.x r.last.seen

private inductive Op where
  | step (v : ℕ)
  | block (r : Row) (proof : r.valid)

/-- Check a single substitution or match the current frame to an earlier row. -/
private def perform (k : ℕ) (s : Frame) : Op → Option (ℕ × Frame)
  | .step v =>
    let ns := neighbors k s.x
    if v∈ns ∧ ¬(v<s.lo ∨ v∈s.extra) ∧
        ns.all (fun z => decide (v≤z ∨ z<s.lo ∨ z∈s.extra)) then
      some (1,pack v s.lo (v::s.extra))
    else none
  | .block r _ =>
    let B := 10^r.k
    let b := s.x/B*B
    if k=r.k+1 ∧ b ≤ s.x ∧ s.x<b+B ∧ b ≤ s.lo ∧ s.lo<b+B ∧ r.first=crop s b B then
      some (r.moves,embed s r.last b B)
    else none

private theorem perform_ok {k s op n t} (h : perform k s op=some (n,t)) :
    Run (H k) s.x s.seen n t.x t.seen := by
  cases op with
  | step v =>
    simp only [perform] at h
    split at h
    next hg =>
      obtain ⟨adj,fresh,least⟩ := hg
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [pack_x]
      have up : (pack v s.lo (v::s.extra)).seen=insert v s.seen := by
        ext w
        rw [pack_seen]
        simp only [List.mem_cons,Set.mem_insert_iff,Frame.seen,Set.mem_ofPred_eq]
        tauto
      rw [up]
      apply Run.snoc (.nil _ _) adj fresh
      intro w lt adjw
      have avail := of_decide_eq_true ((List.all_eq_true.mp least) w adjw)
      exact avail.resolve_left lt.not_ge
    next => contradiction
  | block r proof =>
    simp only [perform] at h
    split at h
    next hg =>
      obtain ⟨dim,bx,xb,lo,hi,eq⟩ := hg
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      let B := 10^r.k
      let d := s.x/B
      let b := d*B
      change r.first=crop s b B at eq
      have fst : r.first.x=s.x-b := congrArg Frame.x eq
      have hx : r.first.x<B := by dsimp [b,d,B] at *; omega
      have away (v : ℕ) (hv : v<B) : b+v ∉ outExtra b B s.extra := by
        simp [outExtra,hv]
      have run := lift_run proof hx d {z | z∈outExtra b B s.extra} away
      have start : b+r.first.x=s.x := by rw [fst]; exact Nat.add_sub_of_le bx
      have start_seen : liftSet b {z | z∈outExtra b B s.extra} r.first.seen=s.seen := by
        rw [eq,←crop_seen s b B lo hi.le]
      change Run (H (r.k+1)) (b+r.first.x) _ _ (b+r.last.x) _ at run
      rw [start,start_seen] at run
      rw [dim,embed_seen]
      simpa only [embed,pack_x] using run
    next => contradiction

private def execute (k : ℕ) (s : Frame) : List Op → Option (ℕ × Frame)
  | [] => some (0,s)
  | op::ops => do
    let (n,t) ← perform k s op
    let (m,u) ← execute k t ops
    return (n+m,u)

private theorem execute_ok {k s ops n t} (h : execute k s ops=some (n,t)) :
    Run (H k) s.x s.seen n t.x t.seen := by
  induction ops generalizing s n t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .nil _ _
  | cons op ops ih =>
    cases v : perform k s op with
    | none => simp [execute,v] at h
    | some q =>
      obtain ⟨a,m⟩ := q
      cases w : execute k m ops with
      | none => simp [execute,v,w] at h
      | some result =>
        obtain ⟨b,z⟩ := result
        simp [execute,v,w] at h
        obtain ⟨rfl,rfl⟩ := h
        exact (perform_ok v).join (ih w)

private theorem certify (r : Row) (ops : List Op)
    (check : execute r.k r.first ops=some (r.moves,r.last)) : r.valid := execute_ok check



private def pad : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,x => x/10^k :: pad k (x%10^k)

private def value (l : List ℕ) := Nat.ofDigits 10 l.reverse

private theorem pad_length (k x : ℕ) : (pad k x).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [pad,ih]

private theorem value_cons (a : ℕ) (xs : List ℕ) :
    value (a::xs)=a*10^xs.length+value xs := by
  simp [value,Nat.ofDigits_append,mul_comm,add_comm]

private theorem value_pad {k x : ℕ} (h : x<10^k) : value (pad k x)=x := by
  induction k generalizing x with
  | zero =>
    have eq : x=0 := by simpa using h
    simp [pad,value,eq]
  | succ k ih =>
    rw [pad,value_cons,pad_length,ih (Nat.mod_lt _ (by positivity))]
    simpa only [Nat.mul_comm] using Nat.div_add_mod x (10^k)

private theorem pad_value (l : List ℕ) (digits : ∀ d∈l, d<10) : pad l.length (value l)=l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have dt : ∀ d∈t, d<10 := fun d h => digits d (by simp [h])
    have bound : value t < 10^t.length := by
      simpa [value] using Nat.ofDigits_lt_base_pow_length (l:=t.reverse) (b:=10) (by decide)
        (by simpa using dt)
    have cut := split_digits bound a
    simp only [List.length_cons,pad,value_cons,cut.1,cut.2,ih dt]

private theorem digit_value (n : ℕ) : value (decimalDigits n)=n := by
  by_cases h : n=0 <;> simp [decimalDigits,h,value,Nat.ofDigits_digits]

private theorem digit_bound (n : ℕ) : ∀ d∈decimalDigits n, d<10 := by
  by_cases h : n=0
  · simp [h,decimalDigits]
  · simpa [decimalDigits,h] using
      (fun d (hd : d∈Nat.digits 10 n) => Nat.digits_lt_base (by decide : 1<10) hd)

private def bottom (k : ℕ) := if k=1 then 0 else 10^(k-1)

private theorem layer_length {k n : ℕ} (kp : 0<k) (low : bottom k≤n) (high : n<10^k) :
    (decimalDigits n).length=k := by
  by_cases zero : n=0
  · have one : k=1 := by
      by_contra ne
      have p : 0<10^(k-1) := by positivity
      simp [bottom,ne,zero] at low
    simp [zero,one,decimalDigits]
  · have upper := (Nat.digits_length_le_iff (by decide : 1<10) n).mpr high
    have bot : 10^(k-1)≤n := by
      by_cases one : k=1
      · simp [one]; omega
      · simpa [bottom,one] using low
    have lower := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr bot
    simp [decimalDigits,zero]
    omega

private theorem pad_decimal {k n : ℕ} (kp : 0<k) (lo : bottom k≤n) (hi : n<10^k) :
    pad k n=decimalDigits n := by
  have eq := pad_value (decimalDigits n) (digit_bound n)
  rwa [digit_value,layer_length kp lo hi] at eq

private inductive Subst : List ℕ → List ℕ → Prop
  | here {a b t} : a≠b → Subst (a::t) (b::t)
  | later {s t} (d : ℕ) : Subst s t → Subst (d::s) (d::t)

private theorem Subst.prepend {s t} (p : List ℕ) (h : Subst s t) : Subst (p++s) (p++t) := by
  induction p with
  | nil => exact h
  | cons d _ ih => exact .later d ih

private theorem subst_edit {s t : List ℕ} (h : Subst s t) : OneEdit s t := by
  induction h with
  | @here a b t ne => exact ⟨[],t,a,Or.inr (Or.inr ⟨b,ne,rfl,rfl⟩)⟩
  | later d _ ih =>
    obtain ⟨p,u,a,case⟩ := ih
    refine ⟨d::p,u,a,?_⟩
    rcases case with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,ne,rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨b,ne,rfl,rfl⟩)

private theorem equal_edit {s t : List ℕ} (same : s.length=t.length) :
    OneEdit s t ↔ Subst s t := by
  refine ⟨?_,subst_edit⟩
  rintro ⟨p,u,a,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,ne,rfl,rfl⟩⟩
  · simp at same
  · simp at same
  · exact Subst.prepend p (.here ne)

private theorem subst_cons {a b : ℕ} {u v : List ℕ} :
    Subst (a::u) (b::v) ↔ (a=b ∧ Subst u v) ∨ (a≠b ∧ u=v) := by
  constructor
  · intro h
    cases h with
    | here ne => exact Or.inr ⟨ne,rfl⟩
    | later d e => exact Or.inl ⟨rfl,e⟩
  · rintro (⟨rfl,e⟩|⟨ne,rfl⟩)
    · exact .later _ e
    · exact .here ne

private theorem H_parts {k x y : ℕ} (hy : y<10^(k+1)) :
    H (k+1) x y ↔
      (x/10^k=y/10^k ∧ H k (x%10^k) (y%10^k)) ∨
      (x/10^k≠y/10^k ∧ x%10^k=y%10^k) := by
  let B := 10^k
  have bp : 0<B := by dsimp [B]; positivity
  have ux := Nat.mod_lt x bp
  have top : y/B<10 := (Nat.div_lt_iff_lt_mul bp).mpr (by simpa [B,pow_succ,mul_comm] using hy)
  have restore : y/B*B+y%B=y := by rw [Nat.mul_comm (y/B),Nat.div_add_mod]
  change y∈(neighbors k (x%B)).map (fun w => x/B*B+w) ++
    (((List.range 10).filter (fun a => a≠x/B)).map (fun a => a*B+x%B)) ↔
    (x/B=y/B ∧ H k (x%B) (y%B)) ∨ (x/B≠y/B ∧ x%B=y%B)
  simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro (⟨w,hw,rfl⟩|⟨d,⟨_,ne⟩,rfl⟩)
    · have cut : (x/B*B+w)/B=x/B ∧ (x/B*B+w)%B=w := split_digits (bounded ux hw) (x/B)
      exact Or.inl ⟨cut.1.symm,by simpa only [cut.2,H] using hw⟩
    · have cut := split_digits ux d
      exact Or.inr ⟨fun e => ne (e.trans cut.1).symm,cut.2.symm⟩
  · rintro (⟨topEq,c⟩|⟨ne,modEq⟩)
    · exact Or.inl ⟨y%B,c,by simpa only [←topEq] using restore⟩
    · exact Or.inr ⟨y/B,⟨top,Ne.symm ne⟩,by simpa only [←modEq] using restore⟩

private theorem subst_pad {k x y : ℕ} (hx : x<10^k) (hy : y<10^k) :
    Subst (pad k x) (pad k y) ↔ H k x y := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro e; cases e
    · simp [H,neighbors]
  | succ k ih =>
    have bp : 0<10^k := by positivity
    have ux := Nat.mod_lt x bp
    have vy := Nat.mod_lt y bp
    have inj : pad k (x%10^k)=pad k (y%10^k) ↔ x%10^k=y%10^k := by
      refine ⟨fun e => ?_,fun e => congrArg (pad k) e⟩
      simpa only [value_pad ux,value_pad vy] using congrArg value e
    rw [pad,pad,subst_cons,H_parts hy,ih ux vy,inj]

private theorem layer_edit {k x y : ℕ} (kp : 0<k)
    (xl : bottom k≤x) (xh : x<10^k) (yl : bottom k≤y) (yh : y<10^k) :
    original x y ↔ H k x y := by
  unfold original
  rw [←pad_decimal kp xl xh,←pad_decimal kp yl yh,equal_edit (by simp [pad_length]),subst_pad xh yh]

/-- With all shorter numbers visited, a least substitution of the same length
is also the least available one-edit neighbor in the full decimal sequence. -/
private theorem layer_run {k x A n y C} (r : Run (H k) x A n y C)
    (kp : 0<k) (xl : bottom k≤x) (xh : x<10^k) (used : ∀ w<bottom k, w∈A) :
    Run original x A n y C := by
  have bounds {a S t b T} (q : Run (H k) a S t b T) (low : bottom k≤a)
      (sup : ∀ w<bottom k, w∈S) : bottom k≤b := by
    induction q with
    | nil => exact low
    | snoc pre _ fresh _ _ =>
      by_contra! bad
      exact fresh (pre.grows (sup _ bad))
  induction r with
  | nil => exact .nil _ _
  | @snoc _ b T c pre e fresh least ih =>
    have bl := bounds pre xl used
    have bh := end_bounded pre xh
    have cl : bottom k≤c := by
      by_contra! bad
      exact fresh (pre.grows (used _ bad))
    have ch := bounded bh e
    refine .snoc ih ((layer_edit kp bl bh cl ch).mpr e) fresh ?_
    intro w lt adj
    by_cases small : w<bottom k
    · exact pre.grows (used _ small)
    · exact least w lt ((layer_edit kp bl bh (by omega) (lt.trans ch)).mp adj)


/-- Every decimal one-edit neighbor is represented here. Words whose leading
digit is zero may also occur in this list. -/
private def edits : List ℕ → List (List ℕ)
  | [] => (List.range 10).map (fun d => [d])
  | a::t => (List.range 10).map (fun d => d::a::t) ++ [t] ++
      (List.range 10).map (fun d => d::t) ++ (edits t).map (a::·)

private theorem edits_prepend {d : ℕ} (lt : d<10) (l : List ℕ) : d::l∈edits l := by
  cases l <;> simp [edits,lt]

private theorem edits_prefix (p : List ℕ) {u v : List ℕ} (h : v∈edits u) :
    p++v ∈ edits (p++u) := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    change a::(p++v)∈edits (a::(p++u))
    simp [edits,ih]

private theorem edits_complete {u v : List ℕ} (h : OneEdit u v) (hd : ∀ d∈v, d<10) :
    v∈edits u := by
  obtain ⟨p,t,a,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,_,rfl,rfl⟩⟩ := h
  · exact edits_prefix p (edits_prepend (hd a (by simp)) t)
  · apply edits_prefix p
    simp [edits]
  · apply edits_prefix p
    have small := hd b (by simp)
    simp [edits,small]

/-- Certify the move between consecutive digit lengths. -/
private theorem seam (x lo y : ℕ) (digits : decimalDigits y=1::decimalDigits x) (fresh : lo ≤ y)
    (check : (edits (decimalDigits x)).all (fun ws => decide (value ws<lo ∨ y ≤ value ws))=true) :
    Run original x (Frame.seen ⟨x,lo,[]⟩) 1 y (Frame.seen ⟨y,lo,[y]⟩) := by
  have up : Frame.seen ⟨y,lo,[y]⟩=insert y (Frame.seen ⟨x,lo,[]⟩) := by
    ext z
    simp [Frame.seen,or_comm]
  rw [up]
  apply Run.snoc (.nil _ _)
  · exact ⟨[],decimalDigits x,1,Or.inl ⟨rfl,digits⟩⟩
  · simpa [Frame.seen] using fresh
  · intro z lt hz
    have good := edits_complete hz (digit_bound z)
    have v := of_decide_eq_true ((List.all_eq_true.mp check) _ good)
    rw [digit_value] at v
    exact Or.inl (v.resolve_right lt.not_ge)

private theorem global_row (r : Row) (v : r.valid)
    (bounds : 0<r.k ∧ bottom r.k ≤ r.first.x ∧ r.first.x<10^r.k ∧ bottom r.k ≤ r.first.lo) :
    Run original r.first.x r.first.seen r.moves r.last.x r.last.seen :=
  layer_run v bounds.1 bounds.2.1 bounds.2.2.1 (fun _ hw => Or.inl (hw.trans_le bounds.2.2.2))

private def Realized (j x : ℕ) (S : Set ℕ) :=
  ∃ a : ℕ → ℕ, GreedyPrefix a j ∧ a j=x ∧ (∀ v, v∈S ↔ ∃ i ≤ j, a i=v)

private theorem realize_step {j x S z} (init : Realized j x S) (edge : original x z)
    (fresh : z∉S) (least : ∀ w<z, original x w → w∈S) : Realized (j+1) z (insert z S) := by
  obtain ⟨a,⟨zero,old⟩,ax,visited⟩ := init
  let f (i : ℕ) := if i ≤ j then a i else z
  have keep {i : ℕ} (le : i ≤ j) : f i=a i := if_pos le
  have last : f (j+1)=z := if_neg (by omega)
  refine ⟨f,⟨by rw [keep (Nat.zero_le _),zero],?_⟩,last,?_⟩
  · intro i hi
    change IsLeast {v : ℕ | (∀ k ≤ i, f k≠v) ∧ original (f i) v} (f (i+1))
    rw [keep (show i ≤ j by omega)]
    have same (v : ℕ) : (∀ k ≤ i, f k≠v) ↔ ∀ k ≤ i, a k≠v := by
      constructor <;> intro rule k le
      · simpa only [keep (show k ≤ j by omega)] using rule k le
      · simpa only [keep (show k ≤ j by omega)] using rule k le
    by_cases early : i<j
    · have sets : {v : ℕ | (∀ k ≤ i, f k≠v) ∧ original (a i) v} =
          {v : ℕ | (∀ k ≤ i, a k≠v) ∧ original (a i) v} := by ext v; simp only [Set.mem_ofPred_eq,same]
      rw [sets,keep (show i+1 ≤ j by omega)]
      exact old i early
    · have eq : i=j := by omega
      subst i
      rw [ax,last]
      refine ⟨⟨(same z).mpr (fun k hk equal => fresh ((visited z).mpr ⟨k,hk,equal⟩)),edge⟩,?_⟩
      intro v good
      by_contra! smaller
      obtain ⟨k,hk,hit⟩ := (visited v).mp (least v smaller good.2)
      exact ((same v).mp good.1 k hk) hit
  · intro v
    constructor
    · rintro (rfl|was)
      · exact ⟨j+1,le_rfl,last⟩
      · obtain ⟨k,hk,hit⟩ := (visited v).mp was
        exact ⟨k,by omega,(keep hk).trans hit⟩
    · rintro ⟨k,hk,hit⟩
      by_cases prev : k ≤ j
      · exact Or.inr ((visited v).mpr ⟨k,prev,(keep prev).symm.trans hit⟩)
      · have eq : k=j+1 := by omega
        exact Or.inl (by simpa only [eq,last] using hit.symm)

private theorem realize_run {x S n y T} (r : Run original x S n y T) {j : ℕ}
    (init : Realized j x S) : Realized (j+n) y T := by
  induction r with
  | nil => exact init
  | snoc _ e f l ih => exact realize_step ih e f l


/- Each row records a suffix width, the initial frame, the number of moves,
and the final frame. Each block operation invokes an earlier verified row. -/

private def r000 : Row := ⟨1,⟨0,1,[]⟩,9,⟨9,10,[]⟩⟩
private theorem r000_ok : r000.valid := certify r000
  [.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 7,.step 8,.step 9] (by decide +kernel)

private def r001 : Row := ⟨1,⟨9,0,[9]⟩,9,⟨8,10,[]⟩⟩
private theorem r001_ok : r001.valid := certify r001
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 7,.step 8] (by decide +kernel)

private def r002 : Row := ⟨1,⟨8,0,[8]⟩,9,⟨9,10,[]⟩⟩
private theorem r002_ok : r002.valid := certify r002
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 7,.step 9] (by decide +kernel)

private def r003 : Row := ⟨2,⟨19,10,[19]⟩,89,⟨98,100,[]⟩⟩
private theorem r003_ok : r003.valid := certify r003
  [.block r001 r001_ok,.step 28,.block r002 r002_ok,.step 39,.block r001 r001_ok,.step 48,
   .block r002 r002_ok,.step 59,.block r001 r001_ok,.step 68,.block r002 r002_ok,.step 79,
   .block r001 r001_ok,.step 88,.block r002 r002_ok,.step 99,.block r001 r001_ok] (by decide +kernel)

private def r004 : Row := ⟨1,⟨9,0,[8,9]⟩,8,⟨7,10,[]⟩⟩
private theorem r004_ok : r004.valid := certify r004
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 7] (by decide +kernel)

private def r005 : Row := ⟨2,⟨98,0,[98]⟩,99,⟨97,100,[]⟩⟩
private theorem r005_ok : r005.valid := certify r005
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r004 r004_ok] (by decide +kernel)

private def r006 : Row := ⟨1,⟨7,0,[7]⟩,9,⟨9,10,[]⟩⟩
private theorem r006_ok : r006.valid := certify r006
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 8,.step 9] (by decide +kernel)

private def r007 : Row := ⟨1,⟨9,0,[7,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r007_ok : r007.valid := certify r007
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6,.step 8] (by decide +kernel)

private def r008 : Row := ⟨2,⟨97,0,[97]⟩,99,⟨98,100,[]⟩⟩
private theorem r008_ok : r008.valid := certify r008
  [.step 7,.block r006 r006_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r007 r007_ok] (by decide +kernel)

private def r009 : Row := ⟨3,⟨198,100,[198]⟩,899,⟨997,1000,[]⟩⟩
private theorem r009_ok : r009.valid := certify r009
  [.block r005 r005_ok,.step 297,.block r008 r008_ok,.step 398,.block r005 r005_ok,.step 497,
   .block r008 r008_ok,.step 598,.block r005 r005_ok,.step 697,.block r008 r008_ok,.step 798,
   .block r005 r005_ok,.step 897,.block r008 r008_ok,.step 998,.block r005 r005_ok] (by decide +kernel)

private def r010 : Row := ⟨1,⟨9,0,[7,8,9]⟩,7,⟨6,10,[]⟩⟩
private theorem r010_ok : r010.valid := certify r010
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 6] (by decide +kernel)

private def r011 : Row := ⟨2,⟨98,0,[97,98]⟩,98,⟨96,100,[]⟩⟩
private theorem r011_ok : r011.valid := certify r011
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r010 r010_ok] (by decide +kernel)

private def r012 : Row := ⟨3,⟨997,0,[997]⟩,999,⟨996,1000,[]⟩⟩
private theorem r012_ok : r012.valid := certify r012
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r011 r011_ok] (by decide +kernel)

private def r013 : Row := ⟨1,⟨6,0,[6]⟩,9,⟨9,10,[]⟩⟩
private theorem r013_ok : r013.valid := certify r013
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 7,.step 8,.step 9] (by decide +kernel)

private def r014 : Row := ⟨1,⟨9,0,[6,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r014_ok : r014.valid := certify r014
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 7,.step 8] (by decide +kernel)

private def r015 : Row := ⟨2,⟨96,0,[96]⟩,99,⟨98,100,[]⟩⟩
private theorem r015_ok : r015.valid := certify r015
  [.step 6,.block r013 r013_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r014 r014_ok] (by decide +kernel)

private def r016 : Row := ⟨1,⟨9,0,[6,8,9]⟩,7,⟨7,10,[]⟩⟩
private theorem r016_ok : r016.valid := certify r016
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5,.step 7] (by decide +kernel)

private def r017 : Row := ⟨2,⟨98,0,[96,98]⟩,98,⟨97,100,[]⟩⟩
private theorem r017_ok : r017.valid := certify r017
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r016 r016_ok] (by decide +kernel)

private def r018 : Row := ⟨3,⟨996,0,[996]⟩,999,⟨997,1000,[]⟩⟩
private theorem r018_ok : r018.valid := certify r018
  [.step 96,.block r015 r015_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r017 r017_ok] (by decide +kernel)

private def r019 : Row := ⟨4,⟨1997,1000,[1997]⟩,8999,⟨9996,10000,[]⟩⟩
private theorem r019_ok : r019.valid := certify r019
  [.block r012 r012_ok,.step 2996,.block r018 r018_ok,.step 3997,.block r012 r012_ok,.step 4996,
   .block r018 r018_ok,.step 5997,.block r012 r012_ok,.step 6996,.block r018 r018_ok,.step 7997,
   .block r012 r012_ok,.step 8996,.block r018 r018_ok,.step 9997,.block r012 r012_ok] (by decide +kernel)

private def r020 : Row := ⟨1,⟨9,0,[6,7,8,9]⟩,6,⟨5,10,[]⟩⟩
private theorem r020_ok : r020.valid := certify r020
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 5] (by decide +kernel)

private def r021 : Row := ⟨2,⟨98,0,[96,97,98]⟩,97,⟨95,100,[]⟩⟩
private theorem r021_ok : r021.valid := certify r021
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r020 r020_ok] (by decide +kernel)

private def r022 : Row := ⟨3,⟨997,0,[996,997]⟩,998,⟨995,1000,[]⟩⟩
private theorem r022_ok : r022.valid := certify r022
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r021 r021_ok] (by decide +kernel)

private def r023 : Row := ⟨4,⟨9996,0,[9996]⟩,9999,⟨9995,10000,[]⟩⟩
private theorem r023_ok : r023.valid := certify r023
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r022 r022_ok] (by decide +kernel)

private def r024 : Row := ⟨1,⟨5,0,[5]⟩,9,⟨9,10,[]⟩⟩
private theorem r024_ok : r024.valid := certify r024
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 6,.step 7,.step 8,.step 9] (by decide +kernel)

private def r025 : Row := ⟨1,⟨9,0,[5,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r025_ok : r025.valid := certify r025
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 6,.step 7,.step 8] (by decide +kernel)

private def r026 : Row := ⟨2,⟨95,0,[95]⟩,99,⟨98,100,[]⟩⟩
private theorem r026_ok : r026.valid := certify r026
  [.step 5,.block r024 r024_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r025 r025_ok] (by decide +kernel)

private def r027 : Row := ⟨1,⟨9,0,[5,8,9]⟩,7,⟨7,10,[]⟩⟩
private theorem r027_ok : r027.valid := certify r027
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 6,.step 7] (by decide +kernel)

private def r028 : Row := ⟨2,⟨98,0,[95,98]⟩,98,⟨97,100,[]⟩⟩
private theorem r028_ok : r028.valid := certify r028
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r027 r027_ok] (by decide +kernel)

private def r029 : Row := ⟨3,⟨995,0,[995]⟩,999,⟨997,1000,[]⟩⟩
private theorem r029_ok : r029.valid := certify r029
  [.step 95,.block r026 r026_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r028 r028_ok] (by decide +kernel)

private def r030 : Row := ⟨1,⟨9,0,[5,7,8,9]⟩,6,⟨6,10,[]⟩⟩
private theorem r030_ok : r030.valid := certify r030
  [.step 0,.step 1,.step 2,.step 3,.step 4,.step 6] (by decide +kernel)

private def r031 : Row := ⟨2,⟨98,0,[95,97,98]⟩,97,⟨96,100,[]⟩⟩
private theorem r031_ok : r031.valid := certify r031
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r030 r030_ok] (by decide +kernel)

private def r032 : Row := ⟨3,⟨997,0,[995,997]⟩,998,⟨996,1000,[]⟩⟩
private theorem r032_ok : r032.valid := certify r032
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r031 r031_ok] (by decide +kernel)

private def r033 : Row := ⟨4,⟨9995,0,[9995]⟩,9999,⟨9996,10000,[]⟩⟩
private theorem r033_ok : r033.valid := certify r033
  [.step 995,.block r029 r029_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r032 r032_ok] (by decide +kernel)

private def r034 : Row := ⟨5,⟨19996,10000,[19996]⟩,89999,⟨99995,100000,[]⟩⟩
private theorem r034_ok : r034.valid := certify r034
  [.block r023 r023_ok,.step 29995,.block r033 r033_ok,.step 39996,.block r023 r023_ok,
   .step 49995,.block r033 r033_ok,.step 59996,.block r023 r023_ok,.step 69995,
   .block r033 r033_ok,.step 79996,.block r023 r023_ok,.step 89995,.block r033 r033_ok,
   .step 99996,.block r023 r023_ok] (by decide +kernel)

private def r035 : Row := ⟨1,⟨9,0,[5,6,7,8,9]⟩,5,⟨4,10,[]⟩⟩
private theorem r035_ok : r035.valid := certify r035
  [.step 0,.step 1,.step 2,.step 3,.step 4] (by decide +kernel)

private def r036 : Row := ⟨2,⟨98,0,[95,96,97,98]⟩,96,⟨94,100,[]⟩⟩
private theorem r036_ok : r036.valid := certify r036
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r035 r035_ok] (by decide +kernel)

private def r037 : Row := ⟨3,⟨997,0,[995,996,997]⟩,997,⟨994,1000,[]⟩⟩
private theorem r037_ok : r037.valid := certify r037
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r036 r036_ok] (by decide +kernel)

private def r038 : Row := ⟨4,⟨9996,0,[9995,9996]⟩,9998,⟨9994,10000,[]⟩⟩
private theorem r038_ok : r038.valid := certify r038
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r037 r037_ok] (by decide +kernel)

private def r039 : Row := ⟨5,⟨99995,0,[99995]⟩,99999,⟨99994,100000,[]⟩⟩
private theorem r039_ok : r039.valid := certify r039
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r038 r038_ok] (by decide +kernel)

private def r040 : Row := ⟨1,⟨4,0,[4]⟩,9,⟨9,10,[]⟩⟩
private theorem r040_ok : r040.valid := certify r040
  [.step 0,.step 1,.step 2,.step 3,.step 5,.step 6,.step 7,.step 8,.step 9] (by decide +kernel)

private def r041 : Row := ⟨1,⟨9,0,[4,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r041_ok : r041.valid := certify r041
  [.step 0,.step 1,.step 2,.step 3,.step 5,.step 6,.step 7,.step 8] (by decide +kernel)

private def r042 : Row := ⟨2,⟨94,0,[94]⟩,99,⟨98,100,[]⟩⟩
private theorem r042_ok : r042.valid := certify r042
  [.step 4,.block r040 r040_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r041 r041_ok] (by decide +kernel)

private def r043 : Row := ⟨1,⟨9,0,[4,8,9]⟩,7,⟨7,10,[]⟩⟩
private theorem r043_ok : r043.valid := certify r043
  [.step 0,.step 1,.step 2,.step 3,.step 5,.step 6,.step 7] (by decide +kernel)

private def r044 : Row := ⟨2,⟨98,0,[94,98]⟩,98,⟨97,100,[]⟩⟩
private theorem r044_ok : r044.valid := certify r044
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r043 r043_ok] (by decide +kernel)

private def r045 : Row := ⟨3,⟨994,0,[994]⟩,999,⟨997,1000,[]⟩⟩
private theorem r045_ok : r045.valid := certify r045
  [.step 94,.block r042 r042_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r044 r044_ok] (by decide +kernel)

private def r046 : Row := ⟨1,⟨9,0,[4,7,8,9]⟩,6,⟨6,10,[]⟩⟩
private theorem r046_ok : r046.valid := certify r046
  [.step 0,.step 1,.step 2,.step 3,.step 5,.step 6] (by decide +kernel)

private def r047 : Row := ⟨2,⟨98,0,[94,97,98]⟩,97,⟨96,100,[]⟩⟩
private theorem r047_ok : r047.valid := certify r047
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r046 r046_ok] (by decide +kernel)

private def r048 : Row := ⟨3,⟨997,0,[994,997]⟩,998,⟨996,1000,[]⟩⟩
private theorem r048_ok : r048.valid := certify r048
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r047 r047_ok] (by decide +kernel)

private def r049 : Row := ⟨4,⟨9994,0,[9994]⟩,9999,⟨9996,10000,[]⟩⟩
private theorem r049_ok : r049.valid := certify r049
  [.step 994,.block r045 r045_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r048 r048_ok] (by decide +kernel)

private def r050 : Row := ⟨1,⟨9,0,[4,6,7,8,9]⟩,5,⟨5,10,[]⟩⟩
private theorem r050_ok : r050.valid := certify r050
  [.step 0,.step 1,.step 2,.step 3,.step 5] (by decide +kernel)

private def r051 : Row := ⟨2,⟨98,0,[94,96,97,98]⟩,96,⟨95,100,[]⟩⟩
private theorem r051_ok : r051.valid := certify r051
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r050 r050_ok] (by decide +kernel)

private def r052 : Row := ⟨3,⟨997,0,[994,996,997]⟩,997,⟨995,1000,[]⟩⟩
private theorem r052_ok : r052.valid := certify r052
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r051 r051_ok] (by decide +kernel)

private def r053 : Row := ⟨4,⟨9996,0,[9994,9996]⟩,9998,⟨9995,10000,[]⟩⟩
private theorem r053_ok : r053.valid := certify r053
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r052 r052_ok] (by decide +kernel)

private def r054 : Row := ⟨5,⟨99994,0,[99994]⟩,99999,⟨99995,100000,[]⟩⟩
private theorem r054_ok : r054.valid := certify r054
  [.step 9994,.block r049 r049_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r053 r053_ok] (by decide +kernel)

private def r055 : Row := ⟨6,⟨199995,100000,[199995]⟩,899999,⟨999994,1000000,[]⟩⟩
private theorem r055_ok : r055.valid := certify r055
  [.block r039 r039_ok,.step 299994,.block r054 r054_ok,.step 399995,.block r039 r039_ok,
   .step 499994,.block r054 r054_ok,.step 599995,.block r039 r039_ok,.step 699994,
   .block r054 r054_ok,.step 799995,.block r039 r039_ok,.step 899994,.block r054 r054_ok,
   .step 999995,.block r039 r039_ok] (by decide +kernel)

private def r056 : Row := ⟨1,⟨9,0,[4,5,6,7,8,9]⟩,4,⟨3,10,[]⟩⟩
private theorem r056_ok : r056.valid := certify r056
  [.step 0,.step 1,.step 2,.step 3] (by decide +kernel)

private def r057 : Row := ⟨2,⟨98,0,[94,95,96,97,98]⟩,95,⟨93,100,[]⟩⟩
private theorem r057_ok : r057.valid := certify r057
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r056 r056_ok] (by decide +kernel)

private def r058 : Row := ⟨3,⟨997,0,[994,995,996,997]⟩,996,⟨993,1000,[]⟩⟩
private theorem r058_ok : r058.valid := certify r058
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r057 r057_ok] (by decide +kernel)

private def r059 : Row := ⟨4,⟨9996,0,[9994,9995,9996]⟩,9997,⟨9993,10000,[]⟩⟩
private theorem r059_ok : r059.valid := certify r059
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r058 r058_ok] (by decide +kernel)

private def r060 : Row := ⟨5,⟨99995,0,[99994,99995]⟩,99998,⟨99993,100000,[]⟩⟩
private theorem r060_ok : r060.valid := certify r060
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r059 r059_ok] (by decide +kernel)

private def r061 : Row := ⟨6,⟨999994,0,[999994]⟩,999999,⟨999993,1000000,[]⟩⟩
private theorem r061_ok : r061.valid := certify r061
  [.step 99994,.block r054 r054_ok,.step 199995,.block r039 r039_ok,.step 299994,
   .block r054 r054_ok,.step 399995,.block r039 r039_ok,.step 499994,.block r054 r054_ok,
   .step 599995,.block r039 r039_ok,.step 699994,.block r054 r054_ok,.step 799995,
   .block r039 r039_ok,.step 899994,.block r054 r054_ok,.step 999995,.block r060 r060_ok] (by decide +kernel)

private def r062 : Row := ⟨1,⟨3,0,[3]⟩,9,⟨9,10,[]⟩⟩
private theorem r062_ok : r062.valid := certify r062
  [.step 0,.step 1,.step 2,.step 4,.step 5,.step 6,.step 7,.step 8,.step 9] (by decide +kernel)

private def r063 : Row := ⟨1,⟨9,0,[3,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r063_ok : r063.valid := certify r063
  [.step 0,.step 1,.step 2,.step 4,.step 5,.step 6,.step 7,.step 8] (by decide +kernel)

private def r064 : Row := ⟨2,⟨93,0,[93]⟩,99,⟨98,100,[]⟩⟩
private theorem r064_ok : r064.valid := certify r064
  [.step 3,.block r062 r062_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r063 r063_ok] (by decide +kernel)

private def r065 : Row := ⟨1,⟨9,0,[3,8,9]⟩,7,⟨7,10,[]⟩⟩
private theorem r065_ok : r065.valid := certify r065
  [.step 0,.step 1,.step 2,.step 4,.step 5,.step 6,.step 7] (by decide +kernel)

private def r066 : Row := ⟨2,⟨98,0,[93,98]⟩,98,⟨97,100,[]⟩⟩
private theorem r066_ok : r066.valid := certify r066
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r065 r065_ok] (by decide +kernel)

private def r067 : Row := ⟨3,⟨993,0,[993]⟩,999,⟨997,1000,[]⟩⟩
private theorem r067_ok : r067.valid := certify r067
  [.step 93,.block r064 r064_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r066 r066_ok] (by decide +kernel)

private def r068 : Row := ⟨1,⟨9,0,[3,7,8,9]⟩,6,⟨6,10,[]⟩⟩
private theorem r068_ok : r068.valid := certify r068
  [.step 0,.step 1,.step 2,.step 4,.step 5,.step 6] (by decide +kernel)

private def r069 : Row := ⟨2,⟨98,0,[93,97,98]⟩,97,⟨96,100,[]⟩⟩
private theorem r069_ok : r069.valid := certify r069
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r068 r068_ok] (by decide +kernel)

private def r070 : Row := ⟨3,⟨997,0,[993,997]⟩,998,⟨996,1000,[]⟩⟩
private theorem r070_ok : r070.valid := certify r070
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r069 r069_ok] (by decide +kernel)

private def r071 : Row := ⟨4,⟨9993,0,[9993]⟩,9999,⟨9996,10000,[]⟩⟩
private theorem r071_ok : r071.valid := certify r071
  [.step 993,.block r067 r067_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r070 r070_ok] (by decide +kernel)

private def r072 : Row := ⟨1,⟨9,0,[3,6,7,8,9]⟩,5,⟨5,10,[]⟩⟩
private theorem r072_ok : r072.valid := certify r072
  [.step 0,.step 1,.step 2,.step 4,.step 5] (by decide +kernel)

private def r073 : Row := ⟨2,⟨98,0,[93,96,97,98]⟩,96,⟨95,100,[]⟩⟩
private theorem r073_ok : r073.valid := certify r073
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r072 r072_ok] (by decide +kernel)

private def r074 : Row := ⟨3,⟨997,0,[993,996,997]⟩,997,⟨995,1000,[]⟩⟩
private theorem r074_ok : r074.valid := certify r074
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r073 r073_ok] (by decide +kernel)

private def r075 : Row := ⟨4,⟨9996,0,[9993,9996]⟩,9998,⟨9995,10000,[]⟩⟩
private theorem r075_ok : r075.valid := certify r075
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r074 r074_ok] (by decide +kernel)

private def r076 : Row := ⟨5,⟨99993,0,[99993]⟩,99999,⟨99995,100000,[]⟩⟩
private theorem r076_ok : r076.valid := certify r076
  [.step 9993,.block r071 r071_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r075 r075_ok] (by decide +kernel)

private def r077 : Row := ⟨1,⟨9,0,[3,5,6,7,8,9]⟩,4,⟨4,10,[]⟩⟩
private theorem r077_ok : r077.valid := certify r077
  [.step 0,.step 1,.step 2,.step 4] (by decide +kernel)

private def r078 : Row := ⟨2,⟨98,0,[93,95,96,97,98]⟩,95,⟨94,100,[]⟩⟩
private theorem r078_ok : r078.valid := certify r078
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r077 r077_ok] (by decide +kernel)

private def r079 : Row := ⟨3,⟨997,0,[993,995,996,997]⟩,996,⟨994,1000,[]⟩⟩
private theorem r079_ok : r079.valid := certify r079
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r078 r078_ok] (by decide +kernel)

private def r080 : Row := ⟨4,⟨9996,0,[9993,9995,9996]⟩,9997,⟨9994,10000,[]⟩⟩
private theorem r080_ok : r080.valid := certify r080
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r079 r079_ok] (by decide +kernel)

private def r081 : Row := ⟨5,⟨99995,0,[99993,99995]⟩,99998,⟨99994,100000,[]⟩⟩
private theorem r081_ok : r081.valid := certify r081
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r080 r080_ok] (by decide +kernel)

private def r082 : Row := ⟨6,⟨999993,0,[999993]⟩,999999,⟨999994,1000000,[]⟩⟩
private theorem r082_ok : r082.valid := certify r082
  [.step 99993,.block r076 r076_ok,.step 199995,.block r039 r039_ok,.step 299994,
   .block r054 r054_ok,.step 399995,.block r039 r039_ok,.step 499994,.block r054 r054_ok,
   .step 599995,.block r039 r039_ok,.step 699994,.block r054 r054_ok,.step 799995,
   .block r039 r039_ok,.step 899994,.block r054 r054_ok,.step 999995,.block r081 r081_ok] (by decide +kernel)

private def r083 : Row := ⟨7,⟨1999994,1000000,[1999994]⟩,8999999,⟨9999993,10000000,[]⟩⟩
private theorem r083_ok : r083.valid := certify r083
  [.block r061 r061_ok,.step 2999993,.block r082 r082_ok,.step 3999994,.block r061 r061_ok,
   .step 4999993,.block r082 r082_ok,.step 5999994,.block r061 r061_ok,.step 6999993,
   .block r082 r082_ok,.step 7999994,.block r061 r061_ok,.step 8999993,.block r082 r082_ok,
   .step 9999994,.block r061 r061_ok] (by decide +kernel)

private def r084 : Row := ⟨1,⟨9,0,[3,4,5,6,7,8,9]⟩,3,⟨2,10,[]⟩⟩
private theorem r084_ok : r084.valid := certify r084
  [.step 0,.step 1,.step 2] (by decide +kernel)

private def r085 : Row := ⟨2,⟨98,0,[93,94,95,96,97,98]⟩,94,⟨92,100,[]⟩⟩
private theorem r085_ok : r085.valid := certify r085
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r084 r084_ok] (by decide +kernel)

private def r086 : Row := ⟨3,⟨997,0,[993,994,995,996,997]⟩,995,⟨992,1000,[]⟩⟩
private theorem r086_ok : r086.valid := certify r086
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r085 r085_ok] (by decide +kernel)

private def r087 : Row := ⟨4,⟨9996,0,[9993,9994,9995,9996]⟩,9996,⟨9992,10000,[]⟩⟩
private theorem r087_ok : r087.valid := certify r087
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r086 r086_ok] (by decide +kernel)

private def r088 : Row := ⟨5,⟨99995,0,[99993,99994,99995]⟩,99997,⟨99992,100000,[]⟩⟩
private theorem r088_ok : r088.valid := certify r088
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r087 r087_ok] (by decide +kernel)

private def r089 : Row := ⟨6,⟨999994,0,[999993,999994]⟩,999998,⟨999992,1000000,[]⟩⟩
private theorem r089_ok : r089.valid := certify r089
  [.step 99994,.block r054 r054_ok,.step 199995,.block r039 r039_ok,.step 299994,
   .block r054 r054_ok,.step 399995,.block r039 r039_ok,.step 499994,.block r054 r054_ok,
   .step 599995,.block r039 r039_ok,.step 699994,.block r054 r054_ok,.step 799995,
   .block r039 r039_ok,.step 899994,.block r054 r054_ok,.step 999995,.block r088 r088_ok] (by decide +kernel)

private def r090 : Row := ⟨7,⟨9999993,0,[9999993]⟩,9999999,⟨9999992,10000000,[]⟩⟩
private theorem r090_ok : r090.valid := certify r090
  [.step 999993,.block r082 r082_ok,.step 1999994,.block r061 r061_ok,.step 2999993,
   .block r082 r082_ok,.step 3999994,.block r061 r061_ok,.step 4999993,.block r082 r082_ok,
   .step 5999994,.block r061 r061_ok,.step 6999993,.block r082 r082_ok,.step 7999994,
   .block r061 r061_ok,.step 8999993,.block r082 r082_ok,.step 9999994,.block r089 r089_ok] (by decide +kernel)

private def r091 : Row := ⟨1,⟨2,0,[2]⟩,9,⟨9,10,[]⟩⟩
private theorem r091_ok : r091.valid := certify r091
  [.step 0,.step 1,.step 3,.step 4,.step 5,.step 6,.step 7,.step 8,.step 9] (by decide +kernel)

private def r092 : Row := ⟨1,⟨9,0,[2,9]⟩,8,⟨8,10,[]⟩⟩
private theorem r092_ok : r092.valid := certify r092
  [.step 0,.step 1,.step 3,.step 4,.step 5,.step 6,.step 7,.step 8] (by decide +kernel)

private def r093 : Row := ⟨2,⟨92,0,[92]⟩,99,⟨98,100,[]⟩⟩
private theorem r093_ok : r093.valid := certify r093
  [.step 2,.block r091 r091_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r092 r092_ok] (by decide +kernel)

private def r094 : Row := ⟨1,⟨9,0,[2,8,9]⟩,7,⟨7,10,[]⟩⟩
private theorem r094_ok : r094.valid := certify r094
  [.step 0,.step 1,.step 3,.step 4,.step 5,.step 6,.step 7] (by decide +kernel)

private def r095 : Row := ⟨2,⟨98,0,[92,98]⟩,98,⟨97,100,[]⟩⟩
private theorem r095_ok : r095.valid := certify r095
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r094 r094_ok] (by decide +kernel)

private def r096 : Row := ⟨3,⟨992,0,[992]⟩,999,⟨997,1000,[]⟩⟩
private theorem r096_ok : r096.valid := certify r096
  [.step 92,.block r093 r093_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r095 r095_ok] (by decide +kernel)

private def r097 : Row := ⟨1,⟨9,0,[2,7,8,9]⟩,6,⟨6,10,[]⟩⟩
private theorem r097_ok : r097.valid := certify r097
  [.step 0,.step 1,.step 3,.step 4,.step 5,.step 6] (by decide +kernel)

private def r098 : Row := ⟨2,⟨98,0,[92,97,98]⟩,97,⟨96,100,[]⟩⟩
private theorem r098_ok : r098.valid := certify r098
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r097 r097_ok] (by decide +kernel)

private def r099 : Row := ⟨3,⟨997,0,[992,997]⟩,998,⟨996,1000,[]⟩⟩
private theorem r099_ok : r099.valid := certify r099
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r098 r098_ok] (by decide +kernel)

private def r100 : Row := ⟨4,⟨9992,0,[9992]⟩,9999,⟨9996,10000,[]⟩⟩
private theorem r100_ok : r100.valid := certify r100
  [.step 992,.block r096 r096_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r099 r099_ok] (by decide +kernel)

private def r101 : Row := ⟨1,⟨9,0,[2,6,7,8,9]⟩,5,⟨5,10,[]⟩⟩
private theorem r101_ok : r101.valid := certify r101
  [.step 0,.step 1,.step 3,.step 4,.step 5] (by decide +kernel)

private def r102 : Row := ⟨2,⟨98,0,[92,96,97,98]⟩,96,⟨95,100,[]⟩⟩
private theorem r102_ok : r102.valid := certify r102
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r101 r101_ok] (by decide +kernel)

private def r103 : Row := ⟨3,⟨997,0,[992,996,997]⟩,997,⟨995,1000,[]⟩⟩
private theorem r103_ok : r103.valid := certify r103
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r102 r102_ok] (by decide +kernel)

private def r104 : Row := ⟨4,⟨9996,0,[9992,9996]⟩,9998,⟨9995,10000,[]⟩⟩
private theorem r104_ok : r104.valid := certify r104
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r103 r103_ok] (by decide +kernel)

private def r105 : Row := ⟨5,⟨99992,0,[99992]⟩,99999,⟨99995,100000,[]⟩⟩
private theorem r105_ok : r105.valid := certify r105
  [.step 9992,.block r100 r100_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r104 r104_ok] (by decide +kernel)

private def r106 : Row := ⟨1,⟨9,0,[2,5,6,7,8,9]⟩,4,⟨4,10,[]⟩⟩
private theorem r106_ok : r106.valid := certify r106
  [.step 0,.step 1,.step 3,.step 4] (by decide +kernel)

private def r107 : Row := ⟨2,⟨98,0,[92,95,96,97,98]⟩,95,⟨94,100,[]⟩⟩
private theorem r107_ok : r107.valid := certify r107
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r106 r106_ok] (by decide +kernel)

private def r108 : Row := ⟨3,⟨997,0,[992,995,996,997]⟩,996,⟨994,1000,[]⟩⟩
private theorem r108_ok : r108.valid := certify r108
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r107 r107_ok] (by decide +kernel)

private def r109 : Row := ⟨4,⟨9996,0,[9992,9995,9996]⟩,9997,⟨9994,10000,[]⟩⟩
private theorem r109_ok : r109.valid := certify r109
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r108 r108_ok] (by decide +kernel)

private def r110 : Row := ⟨5,⟨99995,0,[99992,99995]⟩,99998,⟨99994,100000,[]⟩⟩
private theorem r110_ok : r110.valid := certify r110
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r109 r109_ok] (by decide +kernel)

private def r111 : Row := ⟨6,⟨999992,0,[999992]⟩,999999,⟨999994,1000000,[]⟩⟩
private theorem r111_ok : r111.valid := certify r111
  [.step 99992,.block r105 r105_ok,.step 199995,.block r039 r039_ok,.step 299994,
   .block r054 r054_ok,.step 399995,.block r039 r039_ok,.step 499994,.block r054 r054_ok,
   .step 599995,.block r039 r039_ok,.step 699994,.block r054 r054_ok,.step 799995,
   .block r039 r039_ok,.step 899994,.block r054 r054_ok,.step 999995,.block r110 r110_ok] (by decide +kernel)

private def r112 : Row := ⟨1,⟨9,0,[2,4,5,6,7,8,9]⟩,3,⟨3,10,[]⟩⟩
private theorem r112_ok : r112.valid := certify r112
  [.step 0,.step 1,.step 3] (by decide +kernel)

private def r113 : Row := ⟨2,⟨98,0,[92,94,95,96,97,98]⟩,94,⟨93,100,[]⟩⟩
private theorem r113_ok : r113.valid := certify r113
  [.step 8,.block r002 r002_ok,.step 19,.block r001 r001_ok,.step 28,.block r002 r002_ok,
   .step 39,.block r001 r001_ok,.step 48,.block r002 r002_ok,.step 59,.block r001 r001_ok,
   .step 68,.block r002 r002_ok,.step 79,.block r001 r001_ok,.step 88,.block r002 r002_ok,
   .step 99,.block r112 r112_ok] (by decide +kernel)

private def r114 : Row := ⟨3,⟨997,0,[992,994,995,996,997]⟩,995,⟨993,1000,[]⟩⟩
private theorem r114_ok : r114.valid := certify r114
  [.step 97,.block r008 r008_ok,.step 198,.block r005 r005_ok,.step 297,.block r008 r008_ok,
   .step 398,.block r005 r005_ok,.step 497,.block r008 r008_ok,.step 598,.block r005 r005_ok,
   .step 697,.block r008 r008_ok,.step 798,.block r005 r005_ok,.step 897,.block r008 r008_ok,
   .step 998,.block r113 r113_ok] (by decide +kernel)

private def r115 : Row := ⟨4,⟨9996,0,[9992,9994,9995,9996]⟩,9996,⟨9993,10000,[]⟩⟩
private theorem r115_ok : r115.valid := certify r115
  [.step 996,.block r018 r018_ok,.step 1997,.block r012 r012_ok,.step 2996,.block r018 r018_ok,
   .step 3997,.block r012 r012_ok,.step 4996,.block r018 r018_ok,.step 5997,.block r012 r012_ok,
   .step 6996,.block r018 r018_ok,.step 7997,.block r012 r012_ok,.step 8996,.block r018 r018_ok,
   .step 9997,.block r114 r114_ok] (by decide +kernel)

private def r116 : Row := ⟨5,⟨99995,0,[99992,99994,99995]⟩,99997,⟨99993,100000,[]⟩⟩
private theorem r116_ok : r116.valid := certify r116
  [.step 9995,.block r033 r033_ok,.step 19996,.block r023 r023_ok,.step 29995,
   .block r033 r033_ok,.step 39996,.block r023 r023_ok,.step 49995,.block r033 r033_ok,
   .step 59996,.block r023 r023_ok,.step 69995,.block r033 r033_ok,.step 79996,
   .block r023 r023_ok,.step 89995,.block r033 r033_ok,.step 99996,.block r115 r115_ok] (by decide +kernel)

private def r117 : Row := ⟨6,⟨999994,0,[999992,999994]⟩,999998,⟨999993,1000000,[]⟩⟩
private theorem r117_ok : r117.valid := certify r117
  [.step 99994,.block r054 r054_ok,.step 199995,.block r039 r039_ok,.step 299994,
   .block r054 r054_ok,.step 399995,.block r039 r039_ok,.step 499994,.block r054 r054_ok,
   .step 599995,.block r039 r039_ok,.step 699994,.block r054 r054_ok,.step 799995,
   .block r039 r039_ok,.step 899994,.block r054 r054_ok,.step 999995,.block r116 r116_ok] (by decide +kernel)

private def r118 : Row := ⟨7,⟨9999992,0,[9999992]⟩,9999999,⟨9999993,10000000,[]⟩⟩
private theorem r118_ok : r118.valid := certify r118
  [.step 999992,.block r111 r111_ok,.step 1999994,.block r061 r061_ok,.step 2999993,
   .block r082 r082_ok,.step 3999994,.block r061 r061_ok,.step 4999993,.block r082 r082_ok,
   .step 5999994,.block r061 r061_ok,.step 6999993,.block r082 r082_ok,.step 7999994,
   .block r061 r061_ok,.step 8999993,.block r082 r082_ok,.step 9999994,.block r117 r117_ok] (by decide +kernel)

private def r119 : Row := ⟨8,⟨19999993,10000000,[19999993]⟩,89999999,⟨99999992,100000000,[]⟩⟩
private theorem r119_ok : r119.valid := certify r119
  [.block r090 r090_ok,.step 29999992,.block r118 r118_ok,.step 39999993,.block r090 r090_ok,
   .step 49999992,.block r118 r118_ok,.step 59999993,.block r090 r090_ok,.step 69999992,
   .block r118 r118_ok,.step 79999993,.block r090 r090_ok,.step 89999992,.block r118 r118_ok,
   .step 99999993,.block r090 r090_ok] (by decide +kernel)

private def r120 : Row := ⟨2,⟨97,0,[97]⟩,1,⟨7,0,[7,97]⟩⟩
private theorem r120_ok : r120.valid := certify r120
  [.step 7] (by decide +kernel)

private def r121 : Row := ⟨3,⟨992,0,[992]⟩,202,⟨207,200,[207,297,992]⟩⟩
private theorem r121_ok : r121.valid := certify r121
  [.step 92,.block r093 r093_ok,.step 198,.block r005 r005_ok,.step 297,.block r120 r120_ok] (by decide +kernel)

private def r122 : Row := ⟨4,⟨9992,0,[9992]⟩,203,⟨207,200,[207,297,992,9992]⟩⟩
private theorem r122_ok : r122.valid := certify r122
  [.step 992,.block r121 r121_ok] (by decide +kernel)

private def r123 : Row := ⟨5,⟨99992,0,[99992]⟩,204,⟨207,200,[207,297,992,9992,99992]⟩⟩
private theorem r123_ok : r123.valid := certify r123
  [.step 9992,.block r122 r122_ok] (by decide +kernel)

private def r124 : Row := ⟨6,⟨999992,0,[999992]⟩,205,⟨207,200,[207,297,992,9992,99992,999992]⟩⟩
private theorem r124_ok : r124.valid := certify r124
  [.step 99992,.block r123 r123_ok] (by decide +kernel)

private def r125 : Row := ⟨7,⟨9999992,0,[9999992]⟩,206,⟨207,200,[207,297,992,9992,99992,999992,9999992]⟩⟩
private theorem r125_ok : r125.valid := certify r125
  [.step 999992,.block r124 r124_ok] (by decide +kernel)

private def r126 : Row := ⟨8,⟨99999992,0,[99999992]⟩,207,⟨207,200,[207,297,992,9992,99992,999992,9999992,99999992]⟩⟩
private theorem r126_ok : r126.valid := certify r126
  [.step 9999992,.block r125 r125_ok] (by decide +kernel)

private def r127 : Row := ⟨9,⟨199999992,100000000,[199999992]⟩,207,⟨100000207,100000200,[100000207,100000297,100000992,100009992,100099992,100999992,109999992,199999992]⟩⟩
private theorem r127_ok : r127.valid := certify r127
  [.block r126 r126_ok] (by decide +kernel)


/-- The nine digit-length runs meet at the certified minimum insertions. -/
private theorem found : ∃ a : ℕ → ℕ, GreedyPrefix a 100000207 ∧ a 100000207 = 100000207 := by
  have t0 := global_row r000 r000_ok (by decide +kernel)
  have t1 := (t0.join (seam 9 10 19 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r003 r003_ok (by decide +kernel))
  have t2 := (t1.join (seam 98 100 198 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r009 r009_ok (by decide +kernel))
  have t3 := (t2.join (seam 997 1000 1997 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r019 r019_ok (by decide +kernel))
  have t4 := (t3.join (seam 9996 10000 19996 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r034 r034_ok (by decide +kernel))
  have t5 := (t4.join (seam 99995 100000 199995 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r055 r055_ok (by decide +kernel))
  have t6 := (t5.join (seam 999994 1000000 1999994 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r083 r083_ok (by decide +kernel))
  have t7 := (t6.join (seam 9999993 10000000 19999993 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r119 r119_ok (by decide +kernel))
  have t8 := (t7.join (seam 99999992 100000000 199999992 (by decide +kernel) (by decide) (by decide +kernel))).join
    (global_row r127 r127_ok (by decide +kernel))
  have init : Realized 0 r000.first.x r000.first.seen := by
    refine ⟨fun _ => 0, ⟨rfl, by intro j hj; omega⟩, rfl, ?_⟩
    intro v
    change (v < 1 ∨ v ∈ ([] : List ℕ)) ↔ ∃ i ≤ 0, (0 : ℕ) = v
    simp [eq_comm]
  obtain ⟨a, p, last, _⟩ := realize_run t8 init
  exact ⟨a, p, last⟩

end GreedyDecimal

theorem OMA.solution : type_of% @OMA.S_oeis_a118767.main :=
  ⟨100000207, by decide, GreedyDecimal.found⟩
