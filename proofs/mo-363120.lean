import OMAStatements.S_mo_363120

/-! A first-player win on the 15 by 15 board, starting at (10,10).

Witold posed the divisor game and Vepir conjectured the even-even pattern
on MathOverflow (question 363120). AkiRA-COM-FP supplied the registered
Lean statement. The reflection in the diagonal also occurs in fundedkaizen's
reduction. Vamshi Jandhyala proved that axial openings from the diagonal
lose and ordinarybob also formalized the near-diagonal and boundary cases.

The first move here is southwest. Against an east or southwest reply the
certificate below gives a first-player strategy. Reflection handles north.
A winning rule specifies a legal move and a losing rule covers every legal
move. Each rule records the squares that must be free or blocked. Intermediate
equalities are checked by kernel reduction. Coordinates are zero-based.
-/

namespace PositionRules
abbrev Mask := BitVec 256
inductive Dir | east | north | southwest deriving DecidableEq, Repr
def displacement : Dir → Nat
  | .east => 1 | .north => 16 | .southwest => 239
def bit (d : Dir) : Mask := (1 : Mask) <<< displacement d
def next (s : Mask) (d : Dir) := (s &&& ~~~(1 : Mask)).rotateRight (displacement d)
def legal (s : Mask) (d : Dir) : Prop := s &&& bit d = bit d
structure Need where
  live : Mask
  dead : Mask
  deriving Inhabited, DecidableEq
def Need.union (u v : Need) : Need := ⟨u.live ||| v.live, u.dead ||| v.dead⟩
def Fit (u : Need) (s : Mask) : Prop := u.live &&& s = u.live ∧ u.dead &&& s = 0
def back (d : Dir) (u : Need) : Need :=
  ⟨u.live.rotateLeft (displacement d),u.dead.rotateLeft (displacement d) &&& ~~~(1 : Mask)⟩
def clear (d : Dir) (u : Need) : Bool :=
  decide (u.live.rotateLeft (displacement d) &&& (1 : Mask) = 0)
inductive Win : Mask → Prop
  | step {s d} (can : legal s d)
      (reply : ∀ e, legal (next s d) e → Win (next (next s d) e)) : Win s
def Lose (s : Mask) : Prop := ∀ d, legal s d → Win (next s d)

inductive Value
  | invalid
  | win (needs : Need)
  | lose (needs : Need)
  deriving Inhabited, DecidableEq
def Value.sound : Value → Prop
  | .invalid => True
  | .win u => ∀ s, Fit u s → Win s
  | .lose u => ∀ s, Fit u s → Lose s

def takeWin (d : Dir) (v : Value) : Value :=
  match v with
  | .lose u => if clear d u then .win ((back d u).union ⟨bit d,0⟩) else .invalid
  | _ => .invalid
def respond (d : Dir) (v : Option Value) : Option Need :=
  match v with
  | none => some ⟨0,bit d⟩
  | some (.win u) => if clear d u then some (back d u) else none
  | _ => none
def takeLose (e n sw : Option Value) : Value :=
  match respond .east e, respond .north n, respond .southwest sw with
  | some a, some b, some c => .lose ((a.union b).union c)
  | _,_,_ => .invalid

/-- Unsigned rows are suitable for compact serialization. A winning row
specifies one direction and one child. In a losing row zero blocks that
direction and a positive entry references the earlier row one lower. -/
inductive Instruction
  | win (d : Dir) (index : Nat)
  | lose (e n sw : Nat)
def lookup (a : Array Value) : Nat → Option Value
  | 0 => none
  | k+1 => some (a[k]?.getD .invalid)
def eval (a : Array Value) : Instruction → Value
  | .win d i => takeWin d (a[i]?.getD .invalid)
  | .lose e n sw => takeLose (lookup a e) (lookup a n) (lookup a sw)
end PositionRules

namespace PositionRules
theorem zeroAt (i : Nat) : (0 : Mask).getLsbD i = false := by
  change (0#256).getLsbD i = false
  exact BitVec.getLsbD_zero
theorem oneAt (i : Nat) : (1 : Mask).getLsbD i = decide (i=0) := by
  change (1#256).getLsbD i = decide (i=0)
  rw [BitVec.getLsbD_one]
  simp
private theorem liveBit (a b : Bool) : ((a && b) = a) ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide
private theorem deadBit (a b : Bool) : ((a && b) = false) ↔ (a=true → b=false) := by
  cases a <;> cases b <;> decide
theorem fitBits (u : Need) (s : Mask) : Fit u s ↔ ∀ i < 256,
    (u.live.getLsbD i = true → s.getLsbD i = true) ∧
    (u.dead.getLsbD i = true → s.getLsbD i = false) := by
  constructor
  · rintro ⟨hl,hd⟩ i hi
    have l := congrArg (fun a : Mask => a.getLsbD i) hl
    have v := congrArg (fun a : Mask => a.getLsbD i) hd
    rw [BitVec.getLsbD_and] at l v
    rw [zeroAt] at v
    exact ⟨(liveBit _ _).mp l,(deadBit _ _).mp v⟩
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> rw [BitVec.getLsbD_and]
    · exact (liveBit _ _).mpr (h i hi).1
    · rw [zeroAt]
      exact (deadBit _ _).mpr (h i hi).2

private theorem unionFits (u v : Need) (s : Mask) (h : Fit (u.union v) s) :
    Fit u s ∧ Fit v s := by
  have h' := (fitBits _ _).mp h
  constructor <;> apply (fitBits _ _).mpr <;> intro i hi <;>
    obtain ⟨a,b⟩ := h' i hi <;> simp only [Need.union,BitVec.getLsbD_or,
      Bool.or_eq_true] at a b
  · exact ⟨fun hu => a (Or.inl hu),fun hu => b (Or.inl hu)⟩
  · exact ⟨fun hv => a (Or.inr hv),fun hv => b (Or.inr hv)⟩

private theorem disp_lt (d : Dir) : displacement d < 256 := by cases d <;> decide
private theorem rotatedBit (s : Mask) (d i : Nat) (hd : d < 256) (hi : i < 256) :
    (s.rotateLeft d).getLsbD ((d+i)%256) = s.getLsbD i := by
  rw [BitVec.getLsbD_rotateLeft,Nat.mod_eq_of_lt hd]
  by_cases h : d+i < 256
  · have h1 : ¬d+i<d := by omega
    simp [Nat.mod_eq_of_lt h,h1,h]
  · have r : (d+i)%256=d+i-256 := by omega
    have l : d+i-256 < d := by omega
    have e : 256-d + (d+i-256) = i := by omega
    simp [r,l,e]

private theorem wipedBit (s : Mask) (i : Nat) (hi : i < 256) :
    (s &&& ~~~(1 : Mask)).getLsbD i = (s.getLsbD i && decide (i ≠ 0)) := by
  rw [BitVec.getLsbD_and,BitVec.getLsbD_not,oneAt]
  by_cases hz : i=0 <;> simp only [hi,decide_true,Bool.true_and,hz] <;> simp_all
theorem nextBit (s : Mask) (d : Dir) (i : Nat) (h : i < 256) :
    (next s d).getLsbD i =
      (s.getLsbD ((displacement d+i)%256) && decide ((displacement d+i)%256 ≠ 0)) := by
  have hd := disp_lt d
  rw [next,BitVec.getLsbD_rotateRight_of_lt hd]
  by_cases l : i < 256-displacement d
  · have e : displacement d+i < 256 := by omega
    simp only [l,decide_true,cond_true,Nat.mod_eq_of_lt e]
    exact wipedBit s (displacement d+i) e
  · have e : (displacement d+i)%256 = i-(256-displacement d) := by omega
    have t : i-(256-displacement d)<256 := by omega
    simp only [l,decide_false,cond_false,h,decide_true,Bool.true_and,e]
    exact wipedBit s (i-(256-displacement d)) t

private theorem backFits (d : Dir) (u : Need) (s : Mask) (hc : clear d u = true)
    (h : Fit (back d u) s) : Fit u (next s d) := by
  apply (fitBits _ _).mpr
  intro i hi
  let j := (displacement d+i)%256
  have hj : j < 256 := Nat.mod_lt _ (by decide)
  obtain ⟨hl,hd⟩ := (fitBits _ _).mp h j hj
  have rl := rotatedBit u.live _ i (disp_lt d) hi
  have rd := rotatedBit u.dead _ i (disp_lt d) hi
  change (u.live.rotateLeft (displacement d)).getLsbD j = u.live.getLsbD i at rl
  change (u.dead.rotateLeft (displacement d)).getLsbD j = u.dead.getLsbD i at rd
  simp only [back,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_one,
    hj,decide_true,Bool.true_and,rl,rd] at hl hd
  rw [nextBit _ _ _ hi]
  change (u.live.getLsbD i = true → (s.getLsbD j && decide (j ≠ 0)) = true) ∧ _
  constructor
  · intro hu
    have hz : j ≠ 0 := by
      intro hzero
      have he := of_decide_eq_true hc
      change u.live.rotateLeft (displacement d) &&& (1 : Mask) = 0 at he
      have hb := congrArg (fun a : Mask => a.getLsbD 0) he
      simp [hzero,hu] at rl
      simp [rl] at hb
    simp [hl hu,hz]
  · intro hu
    by_cases hz : j = 0
    · change (s.getLsbD j && decide (j ≠ 0)) = false
      simp [hz]
    · have dd : s.getLsbD j = false := hd (by simp [hu,hz])
      change (s.getLsbD j && decide (j ≠ 0)) = false
      simp [dd]
private theorem forcedLegal (d : Dir) (s : Mask) (h : Fit ⟨bit d,0⟩ s) : legal s d := by
  simpa [legal,BitVec.and_comm] using h.1
private theorem forcedIllegal (d : Dir) (s : Mask) (h : Fit ⟨0,bit d⟩ s) : ¬ legal s d := by
  intro g
  have no := h.2
  rw [BitVec.and_comm] at no
  change s &&& bit d = bit d at g
  have z : bit d = 0 := g.symm.trans no
  cases d <;> revert z <;> decide +kernel

theorem takeWin_sound (d : Dir) (v : Value) (h : v.sound) : (takeWin d v).sound := by
  cases v with
  | invalid => trivial
  | win => trivial
  | lose u =>
    simp only [takeWin]
    split
    · rename_i hc
      intro s hs
      obtain ⟨hb,hl⟩ := unionFits _ _ _ hs
      exact Win.step (forcedLegal _ _ hl) (h _ (backFits d u s hc hb))
    · trivial

def optionalSound (v : Option Value) := ∀ a ∈ v, a.sound
theorem noneSound : optionalSound none := by simp [optionalSound]
theorem someSound (v : Value) (h : v.sound) : optionalSound (some v) := by
  simpa [optionalSound] using h
private theorem respond_sound (d : Dir) (v : Option Value) (h : optionalSound v)
    {u : Need} (hr : respond d v = some u) (s : Mask) (hf : Fit u s) (hl : legal s d) :
    Win (next s d) := by
  cases v with
  | none =>
    simp [respond] at hr
    subst u
    exact False.elim (forcedIllegal d s hf hl)
  | some v =>
    have hv := h v (by simp)
    cases v with
    | invalid => simp [respond] at hr
    | lose => simp [respond] at hr
    | win w =>
      simp only [respond] at hr
      split at hr
      · rename_i hc
        have eq := Option.some.inj hr
        subst u
        exact hv _ (backFits d w s hc hf)
      · contradiction

theorem takeLose_sound (e n sw : Option Value)
    (he : optionalSound e) (hn : optionalSound n) (hd : optionalSound sw) :
    (takeLose e n sw).sound := by
  unfold takeLose
  split
  · rename_i a b c ha hb hc
    intro s hs d legalMove
    obtain ⟨hab,hc'⟩ := unionFits _ _ _ hs
    obtain ⟨ha',hb'⟩ := unionFits _ _ _ hab
    cases d
    · exact respond_sound _ _ he ha s ha' legalMove
    · exact respond_sound _ _ hn hb s hb' legalMove
    · exact respond_sound _ _ hd hc s hc' legalMove
  · trivial

def Good (a : Array Value) : Prop := ∀ v ∈ a, v.sound
private theorem getSound (a : Array Value) (h : Good a) (i : Nat) :
    (a[i]?.getD .invalid).sound := by
  cases hh : a[i]? with
  | none => trivial
  | some v =>
    exact h v (Array.mem_of_getElem? hh)
private theorem lookupSound (a : Array Value) (h : Good a) (i : Nat) :
    optionalSound (lookup a i) := by
  cases i with
  | zero => simp [optionalSound,lookup]
  | succ i => simpa [optionalSound,lookup] using getSound a h i
theorem evalSound (a : Array Value) (h : Good a) (i : Instruction) : (eval a i).sound := by
  cases i with
  | win d i => exact takeWin_sound d _ (getSound a h i)
  | lose x y z => exact takeLose_sound _ _ _ (lookupSound a h x) (lookupSound a h y) (lookupSound a h z)

end PositionRules

namespace PositionRules
open OMA.S_mo_363120
def number {k : Nat} (p : Square k) := p.1.val + 16*p.2.val
def offset {k : Nat} (p q : Square k) := (256 + number q - number p)%256
private theorem small {k : Nat} (hk : k ≤ 7) (p : Square k) : number p < 239 := by
  have := p.1.isLt
  have := p.2.isLt
  unfold number
  omega
private theorem offset_zero {k : Nat} (hk : k ≤ 7) (p q : Square k) : offset p q = 0 ↔ q=p := by
  have := small hk p
  have := small hk q
  have px := p.1.isLt
  have qx := q.1.isLt
  unfold offset
  constructor
  · intro h
    have eq : number p=number q := by omega
    unfold number at eq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl
    omega
private theorem offset_add {k : Nat} (hk : k ≤ 7) (p q r : Square k) :
    (offset p q + offset q r)%256 = offset p r := by
  have := small hk p
  have := small hk q
  have := small hk r
  unfold offset
  omega
private theorem disp_pos (d : Dir) : 0 < displacement d := by cases d <;> decide
private theorem disp_small (d : Dir) : displacement d < 256 := by cases d <;> decide
theorem moveCode {k : Nat} (hk : k ≤ 7) (p q : Square k) :
    Step p q ↔ ∃ d, offset p q = displacement d := by
  have := small hk p
  have := small hk q
  have px := p.1.isLt
  have py := p.2.isLt
  have qx := q.1.isLt
  have qy := q.2.isLt
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩)
    · refine ⟨.southwest,?_⟩
      simp only [offset,number,displacement]
      omega
    · refine ⟨.north,?_⟩
      have := congrArg Fin.val a
      simp only [offset,number,displacement]
      omega
    · refine ⟨.east,?_⟩
      have := congrArg Fin.val b
      simp only [offset,number,displacement]
      omega
  · rintro ⟨d,h⟩
    cases d <;> simp only [offset,number,displacement] at h
    · exact Or.inr (Or.inr ⟨by omega,Fin.ext (by omega)⟩)
    · exact Or.inr (Or.inl ⟨Fin.ext (by omega),by omega⟩)
    · exact Or.inl ⟨by omega,by omega⟩

private theorem bit_at (d : Dir) (i : Nat) (hi : i < 256) :
    (bit d).getLsbD i = decide (i = displacement d) := by
  have hd := disp_small d
  simp only [bit,BitVec.getLsbD_shiftLeft,oneAt,hi,decide_true,Bool.true_and]
  by_cases e : i = displacement d
  · simp [e]
  · by_cases h : i < displacement d
    · simp [h,e]
    · have ne : i-displacement d ≠ 0 := by omega
      simp [ne,h,e]

theorem legal_at (s : Mask) (d : Dir) : legal s d ↔ s.getLsbD (displacement d) = true := by
  unfold legal
  constructor
  · intro he
    have h := congrArg (fun a : Mask => a.getLsbD (displacement d)) he
    simpa only [BitVec.getLsbD_and,bit_at _ _ (disp_small d),decide_true,Bool.and_true] using h
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,bit_at _ _ hi]
    by_cases eq : i=displacement d
    · simp [eq,h]
    · simp [eq]

def Represents {k : Nat} (p : Square k) (V : Finset (Square k)) (s : Mask) : Prop :=
  ∀ i < 256, s.getLsbD i = true ↔ ∃ q, offset p q = i ∧ (q = p ∨ q ∉ V)

private theorem fresh_of_legal {k : Nat} (hk : k ≤ 7) {p : Square k}
    {V : Finset (Square k)} {s : Mask} (h : Represents p V s) (d : Dir) (l : legal s d) :
    ∃ q, offset p q = displacement d ∧ q ∉ V := by
  obtain ⟨q,eq,known⟩ := (h _ (disp_small d)).mp ((legal_at _ _).mp l)
  refine ⟨q,eq,?_⟩
  rcases known with rfl | hf
  · have z := (offset_zero hk q q).mpr rfl
    have := disp_pos d
    omega
  · exact hf

theorem representsNext {k : Nat} (hk : k ≤ 7) {p q : Square k}
    {V : Finset (Square k)} {s : Mask} (h : Represents p V s) {d : Dir}
    (eq : offset p q = displacement d) (fresh : q ∉ V) (hp : p ∈ V) :
    Represents q (insert q V) (next s d) := by
  intro i hi
  let j := (displacement d+i)%256
  have hj : j<256 := Nat.mod_lt _ (by decide)
  rw [nextBit _ _ _ hi,Bool.and_eq_true,decide_eq_true_eq]
  change (s.getLsbD j = true ∧ j ≠ 0) ↔ _
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨v,hv,old⟩ := (h _ hj).mp hs
    have shift := offset_add hk p q v
    rw [eq,hv] at shift
    have hov : offset q v < 256 := Nat.mod_lt _ (by decide)
    have jv : offset q v = i := by dsimp [j] at shift; omega
    refine ⟨v,jv,?_⟩
    by_cases vq : v = q
    · exact Or.inl vq
    · apply Or.inr
      simp only [Finset.mem_insert,not_or]
      refine ⟨vq,?_⟩
      rcases old with rfl | old
      · have z := (offset_zero hk v v).mpr rfl
        omega
      · exact old
  · rintro ⟨v,hv,old⟩
    have shift := offset_add hk p q v
    rw [eq,hv] at shift
    have isfresh : v ∉ V := by
      rcases old with rfl | old
      · exact fresh
      · exact fun hv => old (Finset.mem_insert_of_mem hv)
    have vne : v ≠ p := fun e => isfresh (e ▸ hp)
    exact ⟨(h _ hj).mpr ⟨v,shift.symm,.inr isfresh⟩,fun z =>
      vne ((offset_zero hk p v).mp (shift.symm.trans z))⟩

theorem toRegistered {k : Nat} (hk : k ≤ 7) {s : Mask} (hw : Win s)
    {p : Square k} {V : Finset (Square k)} (h : Represents p V s) (hp : p ∈ V) :
    Winning k p V := by
  induction hw generalizing p V with
  | @step s d l _ ih =>
    obtain ⟨q,eq,fresh⟩ := fresh_of_legal hk h d l
    apply Winning.step ((moveCode hk p q).mpr ⟨d,eq⟩) fresh
    have hh := representsNext hk h eq fresh hp
    intro r mv fr
    obtain ⟨e,ee⟩ := (moveCode hk q r).mp mv
    have can := (legal_at _ e).mpr ((hh _ (disp_small e)).mpr ⟨r,ee,.inr fr⟩)
    exact ih e can (representsNext hk hh ee fr (Finset.mem_insert_self ..)) (Finset.mem_insert_self ..)

theorem lossToRegistered {k : Nat} (hk : k ≤ 7) {s : Mask} (hl : Lose s)
    {p : Square k} (h : Represents p {p} s) (r : Square k) (mv : Step p r) (nr : r ≠ p) :
    Winning k r {p,r} := by
  obtain ⟨d,eq⟩ := (moveCode hk p r).mp mv
  have f : r ∉ ({p} : Finset (Square k)) := by simpa using nr
  have can := (legal_at _ d).mpr ((h _ (disp_small d)).mpr ⟨r,eq,.inr f⟩)
  have w := toRegistered hk (hl d can) (representsNext hk h eq f (by simp)) (Finset.mem_insert_self ..)
  simpa [Finset.pair_comm] using w

def inRectangle (k j : Nat) : Bool := decide (j%16 ≤ 2*k ∧ j/16 ≤ 2*k)
theorem initialGeometry {k : Nat} (hk : k ≤ 7) (p : Square k) (s : Mask)
    (bits : ∀ i : Fin 256, s.getLsbD i.val = inRectangle k ((number p+i.val)%256)) :
    Represents p {p} s := by
  intro i hi
  let j := (number p+i)%256
  have ij : j < 256 := Nat.mod_lt _ (by decide)
  have smallp := small hk p
  rw [bits ⟨i,hi⟩]
  change inRectangle k j = true ↔ _
  simp only [inRectangle,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,hy⟩
    let q : Square k := (⟨j%16,by omega⟩,⟨j/16,by omega⟩)
    have nq : number q = j := by change j%16+16*(j/16)=j; omega
    refine ⟨q,?_,?_⟩
    · simp only [offset,nq]
      dsimp [j]
      omega
    · by_cases e : q = p <;> simp [e]
  · rintro ⟨q,hq,_⟩
    have sq := small hk q
    have eq : number q = j := by dsimp [j]; unfold offset at hq; omega
    rw [←eq]
    have x := q.1.isLt
    have y := q.2.isLt
    simp only [number]
    constructor <;> omega

end PositionRules

namespace CertOps
open PositionRules

/-- A local game result together with its proof for every board meeting its requirements. -/
structure Entry where
  value : Value
  valid : value.sound

def fixed (a : Entry) (v : Value) (eq : a.value = v) : Entry :=
  ⟨v,eq ▸ a.valid⟩

def choose (d : Dir) (a : Entry) : Entry := ⟨takeWin d a.value,takeWin_sound d a.value a.valid⟩
def E := choose .east
def N := choose .north
def SW := choose .southwest

def opt (x : Option Entry) := x.map Entry.value
theorem optSound (x : Option Entry) : optionalSound (opt x) := by
  cases x with
  | none => exact noneSound
  | some e => exact someSound _ e.valid

def replies (e n sw : Option Entry) : Entry :=
  ⟨takeLose (opt e) (opt n) (opt sw),takeLose_sound _ _ _ (optSound e) (optSound n) (optSound sw)⟩

/-- The letters after R list every direction for which a reply is supplied. -/
def stop := replies none none none
def RE (e : Entry) := replies e none none
def RN (n : Entry) := replies none n none
def RS (s : Entry) := replies none none s
def REN (e n : Entry) := replies e n none
def RES (e s : Entry) := replies e none s
def RNS (n s : Entry) := replies none n s
def RENS (e n s : Entry) := replies e n s
end CertOps

namespace Game15
open OMA.S_mo_363120 PositionRules

def start : Square 7 := (10,10)
def opening : Square 7 := (9,9)
def eastReply : Square 7 := (10,9)
def northReply : Square 7 := (9,10)
def swReply : Square 7 := (8,8)
def initial : Mask := 0xffdfffdfffdfffdfffdfffdfffdfffdfffdfffdfffc0001fffdfffdfffdfffdf
def opened : Mask := next initial .southwest
def seen : Finset (Square 7) := insert opening {start}

private theorem sourceRep : Represents start {start} initial := by
  apply initialGeometry (by decide)
  decide +kernel

private theorem openRep : Represents opening seen opened :=
  representsNext (by decide) sourceRep (d:=.southwest) rfl (by decide) (by simp)

private theorem eastRep : Represents eastReply (insert eastReply seen) (next opened .east) :=
  representsNext (by decide) openRep (d:=.east) rfl (by decide) (by simp [seen])

private theorem swRep : Represents swReply (insert swReply seen) (next opened .southwest) :=
  representsNext (by decide) openRep (d:=.southwest) rfl (by decide) (by simp [seen])

private theorem swapStep {k : ℕ} {p q : Square k} (h : Step p q) : Step p.swap q.swap := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨hy,hx⟩
  · exact Or.inr (Or.inr ⟨hy,hx⟩)
  · exact Or.inr (Or.inl ⟨hy,hx⟩)

theorem swapWinning {k : ℕ} {p : Square k} {V : Finset (Square k)} (h : Winning k p V) :
    Winning k p.swap (V.image Prod.swap) := by
  induction h with
  | @step p q V move fresh _ ih =>
    refine Winning.step (q := q.swap) (swapStep move) ?_ ?_
    · intro hq
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hq
      exact fresh (Prod.swap_injective he ▸ hx)
    · intro r hr hf
      have hs : Step q r.swap := by simpa using swapStep hr
      have hnf : r.swap ∉ insert q V := by
        intro hm
        apply hf
        rcases Finset.mem_insert.mp hm with h | h
        · exact Finset.mem_insert.mpr (.inl (by rw [← h, Prod.swap_swap]))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨r.swap, h, Prod.swap_swap r⟩))
      simpa only [Finset.image_insert, Prod.swap_swap] using ih r.swap hs hnf


private theorem excludes {k : ℕ} {p : Square k} {v : Finset (Square k)}
    (winner : Winning k p v) :
    (∀ r, Step p r → r ∉ v → Winning k r (insert r v)) → False := by
  induction winner with
  | @step p q v move fresh _ ih =>
    intro replies
    cases replies q move fresh with
    | step reply new tail => exact ih _ reply new tail

/-- After the diagonal opening, transposition identifies the east and north replies. -/
theorem refutes (eastWins : Win (next opened .east)) (swWins : Win (next opened .southwest)) :
    ¬ (type_of% @OMA.S_mo_363120.main) := by
  have east := toRegistered (by decide : 7≤7) eastWins eastRep (by simp)
  have sw := toRegistered (by decide : 7≤7) swWins swRep (by simp)
  have north : Winning 7 northReply (insert northReply seen) := by
    simpa [eastReply,northReply,start,opening,seen,Finset.image_insert] using swapWinning east
  intro conjecture
  have won := conjecture 7 start ⟨5,rfl⟩ ⟨5,rfl⟩ opening (Or.inl ⟨rfl,rfl⟩) (by decide)
  rw [Finset.pair_comm] at won
  apply excludes won
  intro r step _
  rcases step with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · have xr : r.1.val+1=9 := x
    have yr : r.2.val+1=9 := y
    obtain rfl : r=swReply := Prod.ext (Fin.ext (by change r.1.val=8; omega))
      (Fin.ext (by change r.2.val=8; omega))
    exact sw
  · obtain rfl : r=northReply := Prod.ext x (Fin.ext y)
    exact north
  · obtain rfl : r=eastReply := Prod.ext (Fin.ext x) y
    exact east

end Game15

namespace VepirCertificate
open CertOps

def r0 := stop
set_option maxRecDepth 8192 in
def r1 := fixed (SW r0) (.win ⟨0x800000000000000000000000000000000000000000000000000000000000,0x8001000040000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2 := fixed (N r0) (.win ⟨0x10000,0x8000000000000000000000000000000000000000000000000000000100020000⟩) rfl
set_option maxRecDepth 8192 in
def r3 := fixed (E r0) (.win ⟨0x2,0x1000000000000000000000000000000000000000000000000000000020004⟩) rfl
def r4 := RS r1
set_option maxRecDepth 8192 in
def r5 := fixed (RE r3) (.lose ⟨0x4,0x2800000000000000000000000000000000000000000000000000000050008⟩) rfl
set_option maxRecDepth 8192 in
def r6 := fixed (RN r2) (.lose ⟨0x100000000,0x800000000000000000000000000000000000000000000001000200008002⟩) rfl
set_option maxRecDepth 8192 in
def r7 := fixed (SW r4) (.win ⟨0x800000002000000000000000000000000000000000000000000000000000,0x8001000020004000100000000000000000000000000000000000000000000000⟩) rfl
def r8 := N r5
def r9 := N r6
def r10 := E r6
def r11 := SW r6
def r12 := SW r5
def r13 := E r4
def r14 := E r5
def r15 := N r4
set_option maxRecDepth 8192 in
def r16 := fixed (RNS r1 r2) (.lose ⟨0x8000000000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000008002⟩) rfl
set_option maxRecDepth 8192 in
def r17 := fixed (RES r1 r3) (.lose ⟨0x1000000000000000000000000000000000000000000000000000000000000,0x2000080000000000000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r18 := fixed (REN r2 r3) (.lose ⟨0x20000,0x800000000000000000000000000000000000000000000000000200040000⟩) rfl
def r19 := RS r7
def r20 := RS r15
def r21 := RS r14
def r22 := RE r14
set_option maxRecDepth 8192 in
def r23 := fixed (SW r16) (.win ⟨0xc00000000000000000000000000000000000000000000000000000000000,0x4001000020000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r24 := fixed (N r16) (.win ⟨0x18000,0x4000000000000000000000000000000000000000000000000000000080020000⟩) rfl
set_option maxRecDepth 8192 in
def r25 := fixed (E r17) (.win ⟨0x2000000000000000000000000000000000000000000000000000000000002,0x4000100000000000000000000000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r26 := fixed (SW r17) (.win ⟨0x800080000000000000000000000000000000000000000000000000000000,0x8000000100004000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r27 := fixed (N r18) (.win ⟨0x200010000,0x8000000000000000000000000000000000000000000000000002000400000000⟩) rfl
set_option maxRecDepth 8192 in
def r28 := fixed (E r18) (.win ⟨0x40002,0x1000000000000000000000000000000000000000000000000000400080000⟩) rfl
def r29 := N (RE r8)
def r30 := N (RE r9)
set_option maxRecDepth 8192 in
def r31 := fixed (SW (REN r1 r1)) (.win ⟨0xc00080000000000000000000000000000000000000000000000000000000,0x4000000160004000000000000000000000000000000000000000000000000000⟩) rfl
def r32 := N (RS r12)
set_option maxRecDepth 8192 in
def r33 := fixed (E (RS r11)) (.win ⟨0x8000000080000000000000000000000000000000000000000000000000000002,0x400100004000000000000000000000000000000000000000000000028004⟩) rfl
def r34 := N (RS r9)
set_option maxRecDepth 8192 in
def r35 := fixed (SW (REN r1 r2)) (.win ⟨0x800080000000000000000000000000000000000000000000000000008000,0x4000000140004000000000000000000000000000000000000000000080010000⟩) rfl
def r36 := E (RE r7)
def r37 := SW (RN r8)
def r38 := E r21
def r39 := N r22
set_option maxRecDepth 8192 in
def r40 := fixed (RN r27) (.lose ⟨0x2000100000000,0x800000000000000000000000000000000000000000020004000000008002⟩) rfl
def r41 := RN r24
set_option maxRecDepth 8192 in
def r42 := fixed (RE r25) (.lose ⟨0x4000000000000000000000000000000000000000000000000000000000004,0x8800200000000000000000000000000000000000000000000000000050000⟩) rfl
def r43 := RS r26
set_option maxRecDepth 8192 in
def r44 := fixed (RS r23) (.lose ⟨0x60000000000000000000000000000000000000000000000000000000,0x200080001000000000000000000000000000000000000000000000010002⟩) rfl
set_option maxRecDepth 8192 in
def r45 := fixed (RE r28) (.lose ⟨0x80004,0x2800000000000000000000000000000000000000000000000000800110000⟩) rfl
def r46 := RS r35
def r47 := RS r31
def r48 := SW r40
def r49 := N r40
def r50 := E r41
def r51 := N r42
def r52 := SW r43
def r53 := N r43
def r54 := SW r44
def r55 := N r44
set_option maxRecDepth 8192 in
def r56 := fixed (N r41) (.win ⟨0x1800000010000,0x8000000000000000000000000000000000000000000000008002000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r57 := fixed (E r42) (.win ⟨0x800000000000000000000000000000000000000000000000000000000000a,0x110004000000000000000000000000000000000000000000000000000a0000⟩) rfl
def r58 := N r45
def r59 := E r45
def r60 := E r44
def r61 := SW r45
def r62 := SW r42
def r63 := E r40
def r64 := E r46
def r65 := E r43
def r66 := N r47
def r67 := SW r47
set_option maxRecDepth 8192 in
def r68 := fixed (REN r9 r10) (.lose ⟨0x2000000020000,0x800000000000000000000000000000000000000000020004000100040000⟩) rfl
set_option maxRecDepth 8192 in
def r69 := fixed (RNS r11 r9) (.lose ⟨0x8000000000000000000000000000000000000000000000000000000080000000,0x400000000000000000000000000000000000000000000000800100004002⟩) rfl
def r70 := RE r50
def r71 := RN r51
def r72 := RN r56
def r73 := RES r7 r13
def r74 := RNS r27 r1
set_option maxRecDepth 8192 in
def r75 := fixed (REN r8 r14) (.lose ⟨0xa0000,0x800000000000000000000000000000000000000000000000000a00100004⟩) rfl
def r76 := RE r57
def r77 := RNS r7 r15
set_option maxRecDepth 8192 in
def r78 := fixed (RES r12 r14) (.lose ⟨0x5000000000000000000000000000000000000000000000000000000000000,0x8000280000000000000000000000000000000000000000000000000010004⟩) rfl
def r79 := RS r54
def r80 := RS r60
def r81 := N r68
def r82 := SW r69
def r83 := N r69
def r84 := N r71
def r85 := E r72
set_option maxRecDepth 8192 in
def r86 := fixed (N (RN r50)) (.win ⟨0x30000000200010000,0x8000000000000000000000000000000000000000000100040000800400020000⟩) rfl
def r87 := E r73
def r88 := SW r73
def r89 := N r75
set_option maxRecDepth 8192 in
def r90 := fixed (N r76) (.win ⟨0x150010,0x8008000000000000000000000000000000000000000000000000001500000022⟩) rfl
set_option maxRecDepth 8192 in
def r91 := fixed (E (RE r51)) (.win ⟨0x140012,0x9000000000000000000000000000000000000000000000000001400020020⟩) rfl
set_option maxRecDepth 8192 in
def r92 := fixed (N r77) (.win ⟨0x200000000000000000000000000000000000000000000000000000018000,0x2000400010000000000000000000000000000000000000000000000080020000⟩) rfl
def r93 := SW (REN r28 r1)
def r94 := SW (REN r1 r23)
def r95 := E r75
def r96 := SW (REN r26 r2)
def r97 := SW (RES r3 r24)
def r98 := E r78
def r99 := E r76
def r100 := N r72
def r101 := E r68
def r102 := SW r79
def r103 := SW (RE r63)
def r104 := SW (RN (N (RES r10 r1)))
def r105 := E (RNS r3 r25)
def r106 := RE (E (RNS r28 r1))
def r107 := RS r93
def r108 := RN (N (RES r27 r1))
set_option maxRecDepth 8192 in
def r109 := fixed (SW (RENS r26 r1 r2)) (.win ⟨0xc00080008000000000000000000000000000000000000000000000000000,0x4000000020010000400000000000000000000000000000000000000000000000⟩) rfl
def r110 := SW (RE r85)
set_option maxRecDepth 8192 in
def r111 := fixed (SW (RENS r1 r23 r3)) (.win ⟨0xe00080000000000000000000000000000000000000000000000000000000,0x2000000110004000000000000000000000000000000000000000000000000000⟩) rfl
def r112 := E (RS r96)
def r113 := SW (RN r90)
def r114 := N (RES r57 r2)
def r115 := SW r108
set_option maxRecDepth 8192 in
def r116 := fixed (RNS r23 r24) (.lose ⟨0xc000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r117 := fixed (RES r26 r25) (.lose ⟨0x1000100000000000000000000000000000000000000000000000000000000,0x200008000000000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r118 := fixed (REN r27 r28) (.lose ⟨0x400020000,0x800000000000000000000000000000000000000000000004000800000000⟩) rfl
def r119 := RS r109
set_option maxRecDepth 8192 in
def r120 := fixed (RNS (SW r20) (N r20)) (.lose ⟨0xc000000010000000000000000000000000000000000000000000000000000000,0x10002000080000000000000000000000000000000000000000000000c002⟩) rfl
set_option maxRecDepth 8192 in
def r121 := fixed (SW r116) (.win ⟨0xe00000000000000000000000000000000000000000000000000000000000,0x2001000010000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r122 := fixed (N r116) (.win ⟨0x1c000,0x2000000000000000000000000000000000000000000000000000000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r123 := fixed (E r117) (.win ⟨0x2000200000000000000000000000000000000000000000000000000000002,0x400010000000000000000000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r124 := fixed (SW r117) (.win ⟨0x800080008000000000000000000000000000000000000000000000000000,0x8000000000010000400000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r125 := fixed (N r118) (.win ⟨0x4000200010000,0x8000000000000000000000000000000000000000000000040008000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r126 := fixed (E r118) (.win ⟨0x800040002,0x1000000000000000000000000000000000000000000000008001000000000⟩) rfl
def r127 := E (RS r111)
def r128 := SW (RN (N (RE r99)))
def r129 := E r119
set_option maxRecDepth 8192 in
def r130 := fixed (E (REN r1 r99)) (.win ⟨0x2000000000000000000000000000000000000000000000000000000540042,0x25000100000000000000000000000000000000000000000000005400000088⟩) rfl
def r131 := N (REN r100 r1)
def r132 := N r120
def r133 := N (RN (SW (RN (N (RES r28 r1)))))
def r134 := N r119
def r135 := RN r122
set_option maxRecDepth 8192 in
def r136 := fixed (RN r125) (.lose ⟨0x40002000100000000,0x800000000000000000000000000000000000000400080000000000008002⟩) rfl
def r137 := RE r123
def r138 := RS r124
def r139 := RE r126
set_option maxRecDepth 8192 in
def r140 := fixed (RS r121) (.lose ⟨0x70000000000000000000000000000000000000000000000000000000,0x100080000800000000000000000000000000000000000000000000010002⟩) rfl
set_option maxRecDepth 8192 in
def r141 := fixed (E r135) (.win ⟨0x380000002,0x1000000000000000000000000000000000000000000000000800400004004⟩) rfl
def r142 := SW r136
def r143 := N r136
set_option maxRecDepth 8192 in
def r144 := fixed (N r135) (.win ⟨0x1c00000010000,0x8000000000000000000000000000000000000000000000004002000020020000⟩) rfl
set_option maxRecDepth 8192 in
def r145 := fixed (N r137) (.win ⟨0x4000000000000000000000000000000000000000000000000000000050004,0x8008000200000000000000000000000000000000000000000000000500000000⟩) rfl
def r146 := SW r138
set_option maxRecDepth 8192 in
def r147 := fixed (N r138) (.win ⟨0x400040004000000000000000000000000000000000000000000000010000,0x4000000000008000200000000000000000000000000000000000000100020000⟩) rfl
def r148 := E r139
def r149 := SW r139
def r150 := N r140
set_option maxRecDepth 8192 in
def r151 := fixed (E r137) (.win ⟨0x800080000000000000000000000000000000000000000000000000000000a,0x10010000400000000000000000000000000000000000000000000000a0000⟩) rfl
def r152 := E r140
def r153 := SW r140
def r154 := E (RS (SW (RENS r23 r2 r13)))
def r155 := E (RS (SW (RNS r24 r25)))
def r156 := SW (RS (SW (REN r26 r23)))
def r157 := N (RS r132)
def r158 := RE r141
set_option maxRecDepth 8192 in
def r159 := fixed (RNS r48 r49) (.lose ⟨0x8000000000000000000000000000000000000000000000000001000080000000,0x400000000000000000000000000000000000000000010002000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r160 := fixed (RNS r52 r53) (.lose ⟨0x8000000020002000000000000000000000000000000000000000000000000000,0x200000004000100000000000000000000000000000000000000000008002⟩) rfl
set_option maxRecDepth 8192 in
def r161 := fixed (RNS r54 r55) (.lose ⟨0x8000000030000000000000000000000000000000000000000000000000000000,0x100040000800000000000000000000000000000000000000000000008002⟩) rfl
def r162 := RN r144
set_option maxRecDepth 8192 in
def r163 := fixed (REN r56 r50) (.lose ⟨0x3000000020000,0x800000000000000000000000000000000000000000010004000080040000⟩) rfl
def r164 := RE r149
set_option maxRecDepth 8192 in
def r165 := fixed (REN r24 r85) (.lose ⟨0x300000002000000030000,0x8000800000000000000000000000000000000001000400008004000100040000⟩) rfl
def r166 := REN r51 r57
def r167 := RN r145
def r168 := RE r151
def r169 := REN r58 r59
set_option maxRecDepth 8192 in
def r170 := fixed (RES r54 r60) (.lose ⟨0x1000000006000000000000000000000000000000000000000000000000000,0x2000020008000100000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r171 := fixed (RES r61 r59) (.lose ⟨0x5000000000000000000000000000000000000000000000000000000000008,0x280000000000000000000000000000000000000000000000000090010⟩) rfl
def r172 := RS r142
set_option maxRecDepth 8192 in
def r173 := fixed (REN r90 r25) (.lose ⟨0x2a0022,0x11800000000000000000000000000000000000000000000000002a00000044⟩) rfl
def r174 := RN r141
def r175 := RES r52 r65
def r176 := SW r158
def r177 := N r159
def r178 := E r158
def r179 := N r160
def r180 := N r161
set_option maxRecDepth 8192 in
def r181 := fixed (N r163) (.win ⟨0x30000000200010000,0x8000000000000000000000000000000000000000000100040000800400000000⟩) rfl
def r182 := SW r164
def r183 := N r165
def r184 := E r163
set_option maxRecDepth 8192 in
def r185 := fixed (E r166) (.win ⟨0x140012,0x9000000000000000000000000000000000000000000000000001400000020⟩) rfl
set_option maxRecDepth 8192 in
def r186 := fixed (SW r167) (.win ⟨0x2800000000000000000000000000000000000000000000000000000028002,0x4005000140000000000000000000000000000000000000000000000280000000⟩) rfl
set_option maxRecDepth 8192 in
def r187 := fixed (N r166) (.win ⟨0xa00090000,0x800000000000000000000000000000000000000000000000000a000000100004⟩) rfl
def r188 := SW r161
def r189 := N r168
def r190 := SW r170
def r191 := SW (RN r142)
def r192 := SW r159
def r193 := E r171
def r194 := SW r160
def r195 := SW r171
def r196 := E (RE r145)
def r197 := E r165
def r198 := E r170
def r199 := SW (REN r126 r1)
def r200 := E r173
def r201 := E r174
def r202 := N r167
def r203 := N r173
def r204 := E r168
def r205 := N r162
def r206 := N (RS r149)
def r207 := N (REN (E (RNS r92 r3)) r1)
def r208 := SW (RN r143)
def r209 := E (RE (SW (RES r54 r26)))
def r210 := RN r177
def r211 := RN r179
def r212 := RN r181
def r213 := RE r181
def r214 := RE r185
def r215 := RN r185
def r216 := RS r190
set_option maxRecDepth 8192 in
def r217 := fixed (RE r193) (.lose ⟨0x14000000000000000000000000000000000000000000000000000000000024,0x800a00000000000000000000000000000000000000000000000000250040⟩) rfl
def r218 := RN r187
def r219 := RS r199
def r220 := RE r198
def r221 := RS r192
def r222 := RS r195
set_option maxRecDepth 8192 in
def r223 := fixed (N r210) (.win ⟨0x1000080000001800000010000,0x8000000000000000000000000000000000010002000000004002000040020000⟩) rfl
def r224 := SW (RE (E r162))
def r225 := E r210
def r226 := SW r212
def r227 := SW r214
def r228 := E r215
def r229 := E (RS r188)
def r230 := SW (RS r193)
def r231 := E r217
def r232 := SW (RENS r26 r23 r26)
def r233 := SW (RENS r26 r23 r25)
def r234 := SW (RN r189)
def r235 := N r220
def r236 := E (RN r200)
def r237 := N (RN r191)
def r238 := SW (RENS r1 r121 r3)
def r239 := N r217
def r240 := N r213
def r241 := RNS r82 r83
set_option maxRecDepth 8192 in
def r242 := fixed (RES r88 r87) (.lose ⟨0x1000100000000400000000000000000000000000000000000000000000000,0x200004000800020000000000000000000000000000000000000010000⟩) rfl
def r243 := RES r185 r1
def r244 := RN r223
def r245 := RS r233
set_option maxRecDepth 8192 in
def r246 := fixed (REN r89 r95) (.lose ⟨0x1400020000,0x800000000000000000000000000000000000000000000014002000080000⟩) rfl
set_option maxRecDepth 8192 in
def r247 := fixed (RNS (SW r77) r92) (.lose ⟨0xc000000010000000000000000000000000000000000000000000000000000000,0x100020000800000000000000000000000000000000000000000000004002⟩) rfl
def r248 := RES (SW r78) r98
def r249 := RS (SW (RENS r124 r1 r2))
def r250 := RES (SW r80) (E r80)
def r251 := RS r238
def r252 := N r241
set_option maxRecDepth 8192 in
def r253 := fixed (E (RES (SW r70) (E r70))) (.win ⟨0xa0000000000000000000000000000000000000000000000000000000c0002,0x10000500000000000000000000000000000000000000000000000400120000⟩) rfl
set_option maxRecDepth 8192 in
def r254 := fixed (N (RN r226)) (.win ⟨0x1800000010000800000018000,0xc000000000000000000000000000000000008002000040020000000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r255 := fixed (SW (RNS r124 r32)) (.win ⟨0xc00040005000000000000000000000000000000000000000000000000000,0x4001000010008000280000000000000000000000000000000000000000000000⟩) rfl
def r256 := E r242
set_option maxRecDepth 8192 in
def r257 := fixed (N (RNS (SW r71) r84)) (.win ⟨0x2800200018000,0x4000000000000000000000000000000000000000000000028000000440020000⟩) rfl
def r258 := SW (RES r121 r33)
def r259 := E r244
def r260 := N r246
def r261 := E r246
def r262 := SW r247
set_option maxRecDepth 8192 in
def r263 := fixed (E (RE r227)) (.win ⟨0x4a000000000000000000000000000000000000000000000000000000000052,0x81002500000000000000000000000000000000000000000000000000520000⟩) rfl
def r264 := E r248
def r265 := N (RES r25 r122)
def r266 := E (REN r1 r204)
def r267 := N r247
def r268 := N (RNS r37 r125)
def r269 := N (RE r240)
def r270 := E (RNS r24 r123)
set_option maxRecDepth 8192 in
def r271 := fixed (SW (RS (E (RS (E (RES r3 (E (RS (E (RS (SW r72))))))))))) (.win ⟨0x80008002b0008000a0000000200000000000000000000000000000000000,0x8001000310040001080100001000400010000000000000000000000000000000⟩) rfl
def r272 := SW r245
def r273 := RN r254
set_option maxRecDepth 8192 in
def r274 := fixed (RN (E (RN r228))) (.lose ⟨0x500048000400020000,0x800000000000000000000000000000000000005000000080002800040002⟩) rfl
def r275 := RS r262
set_option maxRecDepth 8192 in
def r276 := fixed (RE r269) (.lose ⟨0x18000000100008000400020000,0x800000000000000000000000000000080020000400200004000200010000⟩) rfl
def r277 := RNS r67 r121
def r278 := N r273
def r279 := E r273
set_option maxRecDepth 8192 in
def r280 := fixed (SW (RS (E (RS (E (RS (SW (REN r1 r122)))))))) (.win ⟨0x80008000b800000020002000000000000000000000000000000000000000,0x8001000108010000040000005000100000000000000000000000000000000000⟩) rfl
def r281 := N r274
def r282 := E r274
set_option maxRecDepth 8192 in
def r283 := fixed (N (RN (SW (RN (SW (RN r188)))))) (.win ⟨0x6000000000000000000000000000000000000000000000000000001f000,0xe200080001000000000000000000000000000000000000000000000010020000⟩) rfl
set_option maxRecDepth 8192 in
def r284 := fixed (E (REN r1 r231)) (.win ⟨0x2000000000000000000000000000000000000000000000000000000940052,0x2d000100000000000000000000000000000000000000000000009401000000⟩) rfl
def r285 := E (RNS r56 r123)
def r286 := SW (RES r121 r64)
def r287 := N (RES r57 r122)
def r288 := N (RS (SW (RENS r152 r1 r2)))
def r289 := SW (RN (N (REN r81 r101)))
def r290 := E r276
def r291 := N r276
def r292 := N (RS r267)
set_option maxRecDepth 8192 in
def r293 := fixed (SW (RNS (SW (RS r87)) (N (RS (SW (REN r13 r1)))))) (.win ⟨0xc00040005800000010000000000000000000000000000000000000000000,0x40010000080080001c0020000800000000000000000000000000000000000000⟩) rfl
def r294 := RN r282
def r295 := RES r185 r23
set_option maxRecDepth 8192 in
def r296 := fixed (REN r189 r25) (.lose ⟨0x200000000000000000000000000000000000000000000000000000002a0022,0x41801000000000000000000000000000000000000000000000002a00000004⟩) rfl
set_option maxRecDepth 8192 in
def r297 := fixed (SW (RES r110 (E (RE (N (RE r56)))))) (.win ⟨0x1800280000000000000000000000000000000000000000000000300000002,0x8000000400014000000000000000000000000000000000000001000400008004⟩) rfl
set_option maxRecDepth 8192 in
def r298 := fixed (E r294) (.win ⟨0x14001200010000800040002,0x10000000000000000000000000000000001400000020000a0001000080004⟩) rfl
def r299 := SW r295
def r300 := N (RN (N (RN (SW (RN (SW (RN r194)))))))
def r301 := N r296
def r302 := E r296
set_option maxRecDepth 8192 in
def r303 := fixed (E (RN (E (RN (E (RN r236)))))) (.win ⟨0x54004600010000800040002,0x1000000000000000000000000000000000540000008800220001000080004⟩) rfl
def r304 := SW (RNS r113 (N (RN (E (RN r57)))))
def r305 := N (RNS r3 r268)
def r306 := N (RN r281)
def r307 := SW (RS (E (RS (E (RES r25 (SW (REN r26 r24)))))))
def r308 := RN r298
def r309 := SW (RES r280 r2)
def r310 := N r308
def r311 := SW (RE (E (RN r283)))
def r312 := E (RN r302)
set_option maxRecDepth 8192 in
def r313 := fixed (SW (RES r121 r112)) (.win ⟨0x8000e0000000200020002000000000000000000000000000000000000000,0x8000200100001000000010004000100000000000000000000000000000000000⟩) rfl
def r314 := E (RE (N (RE r291)))
set_option maxRecDepth 8192 in
def r315 := fixed (SW (RNS r132 (N (RN r104)))) (.win ⟨0xe8000000000000000000000000000000000000000000000080000000e000,0x801100034000000000000000000000000000000000000008001000060010000⟩) rfl
def r316 := SW (RENS r26 r121 r25)
def r317 := SW (RENS r124 r23 r24)
set_option maxRecDepth 8192 in
def r318 := fixed (RNS r121 r122) (.lose ⟨0xe000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r319 := fixed (RES r124 r123) (.lose ⟨0x1000100010000000000000000000000000000000000000000000000000000,0x20000800000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r320 := fixed (REN r125 r126) (.lose ⟨0x8000400020000,0x800000000000000000000000000000000000000000080010000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r321 := fixed (REN r24 r259) (.lose ⟨0x200010000000300000002000000030000,0x8000800000000000000000000002000400000000800400008004000100040000⟩) rfl
set_option maxRecDepth 8192 in
def r322 := fixed (RS r316) (.lose ⟨0x78004000400000000000000000000000000000000000000000000000,0x80000000400800020000000000000000000000000000000000000010002⟩) rfl
set_option maxRecDepth 8192 in
def r323 := fixed (SW r318) (.win ⟨0xf00000000000000000000000000000000000000000000000000000000000,0x1001000008000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r324 := fixed (N r318) (.win ⟨0x1e000,0x1000000000000000000000000000000000000000000000000000000020020000⟩) rfl
set_option maxRecDepth 8192 in
def r325 := fixed (E r319) (.win ⟨0x2000200020000000000000000000000000000000000000000000000000002,0x40001000000000000000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r326 := fixed (SW r319) (.win ⟨0x800080008000800000000000000000000000000000000000000000000000,0x8000000000000001000040000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r327 := fixed (N r320) (.win ⟨0x80004000200010000,0x8000000000000000000000000000000000000000000800100000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r328 := fixed (E r320) (.win ⟨0x10000800040002,0x1000000000000000000000000000000000000000000100020000000000000⟩) rfl
def r329 := SW (RN (SW (RN (N (RE (E (RE r256)))))))
def r330 := SW (RE (E (RNS r283 r3)))
set_option maxRecDepth 8192 in
def r331 := fixed (E (REN (N (RE r231)) r25)) (.win ⟨0x2540146,0xa3000000000000000000000000000000000000000000000000025404000008⟩) rfl
def r332 := SW (RES r121 r129)
def r333 := E r321
def r334 := N (RNS (SW r120) r132)
def r335 := N r322
def r336 := E (RNS r122 r123)
set_option maxRecDepth 8192 in
def r337 := fixed (E (RES (SW (RE (E (REN r51 r25)))) r91)) (.win ⟨0x5a000000000000000000000000000000000000000000000000000000000056,0xa0002d00000000000000000000000000000000000000000000000000560000⟩) rfl
def r338 := RN r327
def r339 := RE r328
def r340 := RN r324
def r341 := RE r325
def r342 := RS r323
def r343 := RS r326
def r344 := SW r338
def r345 := N r338
def r346 := N r340
def r347 := E r340
def r348 := E (REN r24 r279)
def r349 := N r341
def r350 := E r341
def r351 := N r339
def r352 := E r342
def r353 := SW r342
def r354 := N r343
set_option maxRecDepth 8192 in
def r355 := fixed (SW (RES r121 r154)) (.win ⟨0x8000e0000000200030000000080000000000000000000000000000000000,0x8000200100001000100040000800100004000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r356 := fixed (E (RES (SW (RE r200)) r91)) (.win ⟨0x11a000000000000000000000000000000000000000000000000000000000156,0x220008d00000000000000000000000000000000000000000000000001560000⟩) rfl
def r357 := N (RNS (SW (RN r183)) r86)
set_option maxRecDepth 8192 in
def r358 := fixed (N (RNS r122 (N (RN r131)))) (.win ⟨0x180000001000000010001c00000018000,0x4000000000000000000000000000800200004002000080024002000060020000⟩) rfl
def r359 := E r338
def r360 := N (RE r337)
set_option maxRecDepth 8192 in
def r361 := fixed (RNS r142 r143) (.lose ⟨0x8000000000000000000000000000000000000000000000020001000080000000,0x400000000000000000000000000000000000000200040000000000004002⟩) rfl
def r362 := RN r344
set_option maxRecDepth 8192 in
def r363 := fixed (REN r144 r141) (.lose ⟨0x3800000020000,0x800000000000000000000000000000000000000000008004000040040000⟩) rfl
def r364 := RNS r324 r3
set_option maxRecDepth 8192 in
def r365 := fixed (RNS r146 r147) (.lose ⟨0x8000000020002000200000000000000000000000000000000000000000000000,0x200000000000400010000000000000000000000000000000000000008002⟩) rfl
set_option maxRecDepth 8192 in
def r366 := fixed (RES r149 r148) (.lose ⟨0x5000000000000000000000000000000000000000000000000000000100008,0x280000000000000000000000000000000000000000000001000210000⟩) rfl
set_option maxRecDepth 8192 in
def r367 := fixed (REN r145 r151) (.lose ⟨0x80000000000000000000000000000000000000000000000000000000a0008,0x10800400000000000000000000000000000000000000000000000a00000000⟩) rfl
def r368 := RES r325 r2
def r369 := RES r185 r121
set_option maxRecDepth 8192 in
def r370 := fixed (RES r153 r152) (.lose ⟨0x1000000007000000000000000000000000000000000000000000000000000,0x2000010008000080000000000000000000000000000000000000000010000⟩) rfl
def r371 := RE r356
set_option maxRecDepth 8192 in
def r372 := fixed (REN r131 r197) (.lose ⟨0x6000000040000000600030000,0x8000800000000000000000000000000000020008000100080002000900000000⟩) rfl
def r373 := RNS r153 r150
def r374 := SW r361
def r375 := N r361
def r376 := SW r362
set_option maxRecDepth 8192 in
def r377 := fixed (N r363) (.win ⟨0x38000000200010000,0x8000000000000000000000000000000000000000000080040000400400000000⟩) rfl
def r378 := E r363
def r379 := E r364
def r380 := E (RNS r180 r123)
def r381 := N r365
def r382 := E (RES r110 (E r213))
def r383 := E r366
def r384 := SW r366
def r385 := N r367
set_option maxRecDepth 8192 in
def r386 := fixed (E r367) (.win ⟨0x10000000000000000000000000000000000000000000000000000000140012,0x21000800000000000000000000000000000000000000000000001400000000⟩) rfl
def r387 := SW (RE (E (RNS r283 r25)))
def r388 := N r368
def r389 := SW r369
def r390 := E r370
def r391 := SW r370
def r392 := SW r365
def r393 := SW (RES r3 r324)
def r394 := N (RS (SW r341))
def r395 := N r371
def r396 := E r371
def r397 := N (RNS r113 (N r215))
set_option maxRecDepth 8192 in
def r398 := fixed (E (RE (E (RES r123 (E (RE r130)))))) (.win ⟨0x42800200000000000000000000000000000000000000000000000000000056a,0x8810254001000000000000000000000000000000000000000000000056a0000⟩) rfl
def r399 := SW r368
def r400 := E (RN r357)
def r401 := N (RN r358)
def r402 := E r372
def r403 := E (RE r350)
def r404 := RN r377
def r405 := RN r381
def r406 := RN r385
def r407 := RN r386
def r408 := RE r378
def r409 := RE r386
def r410 := RE r377
def r411 := RE r390
def r412 := SW (RN r376)
def r413 := SW r404
def r414 := N r405
def r415 := N r406
def r416 := SW (RNS r230 (N (RS (SW (RES r59 r2)))))
def r417 := SW (RE r391)
def r418 := SW r409
def r419 := E (REN r239 r123)
def r420 := N (RE r398)
def r421 := N (RS (SW (REN r326 r1)))
def r422 := RNS r255 r121
set_option maxRecDepth 8192 in
def r423 := fixed (REN r181 r184) (.lose ⟨0x60000000400020000,0x800000000000000000000000000000000000000200080001000800000000⟩) rfl
set_option maxRecDepth 8192 in
def r424 := fixed (REN r187 r185) (.lose ⟨0x1400120000,0x800000000000000000000000000000000000000000000014000000200008⟩) rfl
def r425 := RN (E r407)
def r426 := REN (N r169) (E r169)
def r427 := RNS r194 r179
def r428 := RES r195 r193
def r429 := RES r386 r1
set_option maxRecDepth 8192 in
def r430 := fixed (RES r190 r198) (.lose ⟨0x1000100000000600000000000000000000000000000000000000000000000,0x200002000800010000000000000000000000000000000000000010000⟩) rfl
def r431 := RS (SW (RENS r1 r323 r3))
set_option maxRecDepth 8192 in
def r432 := fixed (RE (N r410)) (.lose ⟨0xe00000008000400020000,0x800000000000000000000000000000000002001000010010000200010000⟩) rfl
set_option maxRecDepth 8192 in
def r433 := fixed (RNS r192 r177) (.lose ⟨0xc000000000000000000000000000000000000000000000000000800040000000,0x200000000000000000000000000000000000000000008001000000002002⟩) rfl
def r434 := RES (SW r175) (E r175)
set_option maxRecDepth 8192 in
def r435 := fixed (RS (SW (RENS r326 r1 r2))) (.lose ⟨0x60004000400040004000000000000000000000000000000000000000,0x200000001000000000008000200000000000000000000000000000010002⟩) rfl
def r436 := N r422
def r437 := N r423
def r438 := E r423
def r439 := E r424
def r440 := N r425
def r441 := N r424
def r442 := SW (RNS r188 r180)
def r443 := SW (RNS r327 r25)
def r444 := SW r430
def r445 := N r432
def r446 := E r432
def r447 := N r433
def r448 := N (RES r25 r324)
def r449 := E r430
def r450 := SW (RNS r267 r133)
def r451 := SW (RNS r267 (N (RN r115)))
def r452 := E (RNS r24 r325)
def r453 := E (REN (N (RN (SW (RN r82)))) (E (RN (N (RNS (SW r46) r82)))))
def r454 := SW (RS (E (RS r383)))
def r455 := SW (RS (N (RS r375)))
def r456 := N r435
def r457 := SW r435
set_option maxRecDepth 8192 in
def r458 := fixed (RS (E (RS (E (RS (SW (REN r1 r324))))))) (.lose ⟨0x1000178000000400040000000000000000000000000000000000000000000,0x20802000004000000a0002000000000000000000000000000000000010002⟩) rfl
def r459 := RE r445
def r460 := E (RS (E r322))
set_option maxRecDepth 8192 in
def r461 := fixed (E (RN (E r425))) (.win ⟨0xa00090008800040002,0x100000000000000000000000000000000000000a000000000011000480004⟩) rfl
set_option maxRecDepth 8192 in
def r462 := fixed (E (RES (SW (RE r302)) r91)) (.win ⟨0x11a010000000000000000000000000000000000000000000000000000000156,0x20020d00800000000000000000000000000000000000000000000001560000⟩) rfl
def r463 := SW (RN (N (REN r228 r145)))
def r464 := SW (RN r437)
def r465 := N (RS (SW (REN r325 r27)))
set_option maxRecDepth 8192 in
def r466 := fixed (N (RN (N (RNS r177 (N (RN (N (REN r56 r27)))))))) (.win ⟨0x180008001000180000001800000010000,0x8000000000000000000000000001800200004002400200004002000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r467 := fixed (REN r223 r225) (.lose ⟨0x2000100000003000000020000,0x800000000000000000000000000000020004000000008004000080040000⟩) rfl
def r468 := RN r461
def r469 := RNS r326 (N (RS r62))
def r470 := RN (E (RN r439))
def r471 := RE r462
set_option maxRecDepth 8192 in
def r472 := fixed (REN r239 r231) (.lose ⟨0x4a0028,0x14800000000000000000000000000000000000000000000000004a00800000⟩) rfl
set_option maxRecDepth 8192 in
def r473 := fixed (RES r323 (E (RS (SW r41)))) (.lose ⟨0x1e00000004000000000000000000000000000000000000000000000000000,0x2002000010008000200000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r474 := fixed (RES r103 r328) (.lose ⟨0x5000000000000000000000000000000000000000000000000000800040002,0x8000280000000000000000000000000000000000000000008001000010000⟩) rfl
def r475 := REN r324 (E (RN r55))
def r476 := RN r466
set_option maxRecDepth 8192 in
def r477 := fixed (SW (RES r224 (E (RE (N (RE r144)))))) (.win ⟨0x1800280000000000000000000000000000000000000000000000380000002,0x8000000400014000000000000000000000000000000000000000800400004004⟩) rfl
def r478 := N r467
set_option maxRecDepth 8192 in
def r479 := fixed (E (REN (N r211) (E r211))) (.win ⟨0x8000000000000000000000000000000000000000000000000006000000048002,0x1400000000000000000000000000000000000000000020008000080080000⟩) rfl
set_option maxRecDepth 8192 in
def r480 := fixed (N (RNS r226 (N r212))) (.win ⟨0x1800000010000800000018000,0x4000000000000000000000000000000000008002000040020000000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r481 := fixed (E (RES r227 (E r214))) (.win ⟨0x4a000000000000000000000000000000000000000000000000000000000052,0x80002500000000000000000000000000000000000000000000000000520000⟩) rfl
def r482 := E r468
set_option maxRecDepth 8192 in
def r483 := fixed (SW (RNS (SW r218) (N r218))) (.win ⟨0xc00000000000000000000000000000000000000000000000000280024000,0x2001000020000000000000000000000000000000000000000002800000040000⟩) rfl
def r484 := E r467
set_option maxRecDepth 8192 in
def r485 := fixed (SW (RNS r234 (N (RN (E (RN r151)))))) (.win ⟨0x8004c00000000000000000000000000000000000000000000000000000054004,0x2009000220000000000000000000000000000000000000000000000540000000⟩) rfl
def r486 := N r471
def r487 := E r471
def r488 := E r472
def r489 := SW r473
def r490 := E r474
def r491 := SW r474
def r492 := N r475
def r493 := E (RS (SW (RN r447)))
def r494 := N (REN r235 (E r220))
def r495 := N r472
def r496 := RN r478
def r497 := RN r480
set_option maxRecDepth 8192 in
def r498 := fixed (RE r481) (.lose ⟨0x940000000000000000000000000000000000000000000000000000000000a4,0x100804a00000000000000000000000000000000000000000000000000a50000⟩) rfl
set_option maxRecDepth 8192 in
def r499 := fixed (RN (E r470)) (.lose ⟨0xa000900008000400020000,0x8000000000000000000000000000000000a0000001000040000800040002⟩) rfl
def r500 := RN r486
def r501 := RE r488
def r502 := RS (E (RES (SW r221) (E r221)))
def r503 := RENS r124 r122 r123
def r504 := RN r488
set_option maxRecDepth 8192 in
def r505 := fixed (RNS r326 (N (RS (SW (REN r25 r1))))) (.lose ⟨0x80008000b0008000000000000000000000000000000000000000000000000000,0x100000011800400000000000000000000000000000000000000000008002⟩) rfl
def r506 := SW (RE r477)
def r507 := SW r496
def r508 := N r476
def r509 := N r497
def r510 := E r497
set_option maxRecDepth 8192 in
def r511 := fixed (E r498) (.win ⟨0x12800000000000000000000000000000000000000000000000000000000014a,0x2010094000000000000000000000000000000000000000000000000014a0000⟩) rfl
set_option maxRecDepth 8192 in
def r512 := fixed (E (REN (N (RE (E (RES (SW (RE r10)) r126)))) (E r164))) (.win ⟨0x4000340056,0x2b000000000000000000000000000000000000000000000040009400000080⟩) rfl
def r513 := N r498
set_option maxRecDepth 8192 in
def r514 := fixed (SW (RENS r26 r327 r25)) (.win ⟨0x800080008000000000000000000000000000000000040002000100008000,0x4000000000010000400000000000000000000000000400080000000000000000⟩) rfl
def r515 := SW (RN r485)
def r516 := N (RN r482)
def r517 := E r499
def r518 := SW r501
set_option maxRecDepth 8192 in
def r519 := fixed (SW (RENS r328 r23 r24)) (.win ⟨0x2e00000000000000000000000000000000000000000000000001000080004,0x2000000110000000000000000000000000000000000000000010002000000000⟩) rfl
def r520 := N (RNS (SW (RN (N r321))) r86)
def r521 := SW r505
def r522 := E (RE (E (RES r123 (E (RE r284)))))
set_option maxRecDepth 8192 in
def r523 := fixed (RNS (SW r241) r252) (.lose ⟨0xe000000000000000000000000000000000000000000000000000000020000000,0x100000000000000000000000000000000000000000000000200040001002⟩) rfl
def r524 := RES (SW r242) r256
set_option maxRecDepth 8192 in
def r525 := fixed (RE r512) (.lose ⟨0x80006800ac,0x56800000000000000000000000000000000000000000000080012800010100⟩) rfl
def r526 := RNS r327 r124
set_option maxRecDepth 8192 in
def r527 := fixed (REN r260 r261) (.lose ⟨0x28000400020000,0x800000000000000000000000000000000000000000280040001000000000⟩) rfl
def r528 := RE r511
set_option maxRecDepth 8192 in
def r529 := fixed (RES (SW r248) r264) (.lose ⟨0x1000100050000000000000000000000000000000000000000000000000000,0x400080002800000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r530 := fixed (RNS r262 r267) (.lose ⟨0xe000000008000000000000000000000000000000000000000000000000000000,0x80010000400000000000000000000000000000000000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r531 := fixed (RES (SW r250) (E r250)) (.lose ⟨0x1000100010000000060000000000000000000000000000000000000000000,0x200020000200080001000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r532 := fixed (RNS r326 (N (RS (SW (RENS r25 r1 r2))))) (.lose ⟨0x80008000b0008000000000000000000000000000000000000000000000000000,0x100000010800400000000000000000000000000000000000000000008002⟩) rfl
def r533 := N r523
def r534 := E r524
def r535 := SW r525
def r536 := E r525
def r537 := E (RES (SW r243) (E r243))
def r538 := SW (RNS r327 r123)
def r539 := N r526
def r540 := SW r526
set_option maxRecDepth 8192 in
def r541 := fixed (N (REN r478 r1)) (.win ⟨0x400020000000600000004000200018000,0xc000000000000000000000000004000800000001000800010008000080000000⟩) rfl
def r542 := E r527
def r543 := N r527
def r544 := N r528
def r545 := E (RN r517)
def r546 := SW r529
def r547 := E (RNS r122 r325)
def r548 := N r530
def r549 := E (RE r518)
def r550 := E r528
def r551 := E r531
def r552 := SW r532
set_option maxRecDepth 8192 in
def r553 := fixed (SW (RES r272 (E r245))) (.win ⟨0x800080000000380020002000000000000000000000000000000000000000,0x8000000100000800000004004000100000000000000000000000000000000000⟩) rfl
def r554 := RNS r327 r156
set_option maxRecDepth 8192 in
def r555 := fixed (N (REN r509 r1)) (.win ⟨0x3000000020001000000030000000200018000,0xc000000000000000000000010004000080040000000080040000800480000000⟩) rfl
set_option maxRecDepth 8192 in
def r556 := fixed (SW (RNS r327 r152)) (.win ⟨0x800080000000380000000000000000000000000000040002000100008000,0x4001000100000800400004000000000000000000000400080000000000000000⟩) rfl
def r557 := SW (RNS r230 (N (RS (SW (RES r59 r122)))))
def r558 := SW r554
def r559 := N r554
set_option maxRecDepth 8192 in
def r560 := fixed (SW (RNS r267 (N (RNS r104 (N (RN r101)))))) (.win ⟨0x4000e8000000000000000000000000000000000000000000000080000000e000,0x801100014000000000000000000000000000000000000008001000060010000⟩) rfl
def r561 := REN r281 r282
def r562 := RNS r327 r190
def r563 := SW (RES r297 r253)
set_option maxRecDepth 8192 in
def r564 := fixed (E r561) (.win ⟨0x14001200010000800040002,0x10000000000000000000000000000000001400000020000a0001000080000⟩) rfl
def r565 := SW r562
def r566 := N (RN (E (RN r542)))
def r567 := SW (RN (N (RE (E (RE (E (RES (SW (RE r331)) r91)))))))
def r568 := N (RES r398 r122)
def r569 := SW (RNS r304 r257)
set_option maxRecDepth 8192 in
def r570 := fixed (SW (RES (SW r275) (E r275))) (.win ⟨0x800080000000380000000200000000000000000000000000000000000000,0x8000000100000800400002000400010000000000000000000000000000000000⟩) rfl
def r571 := E (REN r24 (E r476))
def r572 := RN (E (RN (E (RN (N (RES r123 r324))))))
def r573 := N (REN r414 r121)
def r574 := N (RN r564)
def r575 := SW (RENS r328 r124 r32)
def r576 := N (RS (SW (REN r551 r2)))
set_option maxRecDepth 8192 in
def r577 := fixed (REN (N r294) r298) (.lose ⟨0x140012000100008000400020000,0x800000000000000000000000000001400000020000a00010000800040000⟩) rfl
def r578 := RNS r327 r258
set_option maxRecDepth 8192 in
def r579 := fixed (REN r544 r25) (.lose ⟨0x52a04a2,0x251800000000000000000000000000000000000000000000000052a00000804⟩) rfl
def r580 := E r577
def r581 := SW r578
def r582 := N r578
set_option maxRecDepth 8192 in
def r583 := fixed (SW (RNS (SW r469) r94)) (.win ⟨0xe00020003800200000000000000000000000000000000000000000000000,0x2001000008000000540010000000000000000000000000000000000000000000⟩) rfl
def r584 := N r579
def r585 := SW (RE (E (RENS r26 r439 r25)))
def r586 := E r579
set_option maxRecDepth 8192 in
def r587 := fixed (RE (E (RES r299 (E r295)))) (.lose ⟨0x940000000180000000000000000000000000000000000000000000000000a4,0x100804880020000400000000000000000000000000000000000000000a50000⟩) rfl
def r588 := RE r585
set_option maxRecDepth 8192 in
def r589 := fixed (REN (N (RE (E (RES r123 r26)))) r325) (.lose ⟨0x220002000000000000000000000000000000000000000000000000002a0022,0x40801400010000000000000000000000000000000000000000002a00000000⟩) rfl
def r590 := REN r254 (E (RN (N (RNS (SW (RN (N (REN r24 r50)))) r86))))
def r591 := SW (RNS r327 r286)
set_option maxRecDepth 8192 in
def r592 := fixed (E (RES (E (RENS r2 r3 r25)) r490)) (.win ⟨0xe000a0000000000000000000000000000000000000000000000000010000a,0x1000050000000000000000000000000000000000000000001000220000⟩) rfl
def r593 := SW (RNS r293 r323)
def r594 := N r589
def r595 := E r589
def r596 := N (RNS r185 (N (RN r360)))
def r597 := REN r310 (E r308)
def r598 := REN r395 r263
def r599 := E r597
def r600 := SW (RN (N (REN r347 (N (REN (E (RNS r92 r25)) r1)))))
def r601 := SW (RNS r327 r313)
def r602 := N (RES r511 r122)
set_option maxRecDepth 8192 in
def r603 := fixed (SW (RN (N (REN (N (REN r203 r130)) (E (REN r1 (E (REN r90 r36)))))))) (.win ⟨0x800000000000000000000000000000000000000000540046000300018000,0x4001000040000000000000000000000000000000005400000088002400020000⟩) rfl
set_option maxRecDepth 8192 in
def r604 := fixed (RNS r323 r324) (.lose ⟨0xf000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000000001002⟩) rfl
set_option maxRecDepth 8192 in
def r605 := fixed (RES r326 r325) (.lose ⟨0x1000100010001000000000000000000000000000000000000000000000000,0x2000080000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r606 := fixed (REN r327 r328) (.lose ⟨0x100008000400020000,0x800000000000000000000000000000000000001000200000000000000000⟩) rfl
def r607 := RNS r327 r326
set_option maxRecDepth 8192 in
def r608 := fixed (SW r604) (.win ⟨0xf80000000000000000000000000000000000000000000000000000000000,0x801000004000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r609 := fixed (N r604) (.win ⟨0x1f000,0x800000000000000000000000000000000000000000000000000000010020000⟩) rfl
set_option maxRecDepth 8192 in
def r610 := fixed (E r605) (.win ⟨0x2000200020002000000000000000000000000000000000000000000000002,0x4000100000000000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r611 := fixed (SW r605) (.win ⟨0x800080008000800080000000000000000000000000000000000000000000,0x8000000000000000000100004000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r612 := fixed (N r606) (.win ⟨0x1000080004000200010000,0x8000000000000000000000000000000000000010002000000000000000000000⟩) rfl
def r613 := E r606
def r614 := SW (RENS r153 r327 r124)
def r615 := SW (RNS r327 r332)
def r616 := E (RNS r324 r325)
set_option maxRecDepth 8192 in
def r617 := fixed (SW (RNS r457 (N r249))) (.win ⟨0xc00000001800100010001000100000000000000000000000000000000000,0x4001000008000000040000002000280008000000000000000000000000000000⟩) rfl
def r618 := RN r609
def r619 := RE r613
def r620 := RE r610
def r621 := RS r608
def r622 := RN r612
def r623 := RS r611
def r624 := RNS r327 r355
def r625 := E r618
set_option maxRecDepth 8192 in
def r626 := fixed (N r620) (.win ⟨0x4000400040000000000000000000000000000000000000000000000050004,0x8000000000080002000000000000000000000000000000000000000500000000⟩) rfl
def r627 := E r620
def r628 := N (REN (N (REN r278 r7)) r348)
def r629 := N r621
def r630 := SW r622
def r631 := SW (RES r280 (E (RS r317)))
def r632 := E r621
set_option maxRecDepth 8192 in
def r633 := fixed (SW (RENS r153 r327 r152)) (.win ⟨0x800080000000380000000000000000000000000000040002000100008000,0x4000000100000800400004000000000000000000000400080000000000000000⟩) rfl
def r634 := SW r623
def r635 := SW r624
def r636 := SW r621
def r637 := N (RNS r185 (N r500))
set_option maxRecDepth 8192 in
def r638 := fixed (RNS r344 r345) (.lose ⟨0x8000000000000000000000000000000000000000000400020001000080000000,0x400000000000000000000000000000000004000800000000000000004002⟩) rfl
def r639 := RES (SW r339) (E r339)
set_option maxRecDepth 8192 in
def r640 := fixed (REN r346 r347) (.lose ⟨0x3c00000020000,0x800000000000000000000000000000000000000000004004000020040000⟩) rfl
set_option maxRecDepth 8192 in
def r641 := fixed (REN r349 r350) (.lose ⟨0x80008000000000000000000000000000000000000000000000000000a0008,0x801000040000000000000000000000000000000000000000000a00000000⟩) rfl
def r642 := RE r626
set_option maxRecDepth 8192 in
def r643 := fixed (RES r353 r352) (.lose ⟨0x1000000007800000000000000000000000000000000000000000000000000,0x2000008008000040000000000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r644 := fixed (RNS (SW r343) r354) (.lose ⟨0x8000000020002000200020000000000000000000000000000000000000000000,0x200000000000000040001000000000000000000000000000000000008002⟩) rfl
set_option maxRecDepth 8192 in
def r645 := fixed (RNS (SW (RNS r326 (N (RS (SW (RES r25 r2)))))) r238) (.lose ⟨0xc000400078004000000000000000000000000000000000000000000000000000,0x180000008400200000000000000000000000000000000000000000004002⟩) rfl
def r646 := SW r638
def r647 := N r638
def r648 := E r639
def r649 := SW r639
def r650 := N r640
def r651 := E r640
def r652 := E (RNS r609 r3)
def r653 := N r641
def r654 := SW (RN r630)
def r655 := N r642
def r656 := E r641
def r657 := E r643
def r658 := SW r643
def r659 := SW r644
def r660 := N r644
def r661 := SW (RNS r327 r391)
set_option maxRecDepth 8192 in
def r662 := fixed (N (REN r486 r263)) (.win ⟨0x55a046b0400,0x820000000000000000000000000000000000000000000000055a000000800834⟩) rfl
def r663 := SW r645
def r664 := RE r651
def r665 := RN r653
set_option maxRecDepth 8192 in
def r666 := fixed (REN (N (REN r223 r1)) r484) (.lose ⟨0x40002000000060000000400030000,0x8000800000000000000000000000000400080000000100080001000900000000⟩) rfl
def r667 := RN r650
def r668 := RS (SW (REN r611 r2))
def r669 := SW r664
def r670 := E r664
def r671 := SW r665
def r672 := N (REN (N (RE (E (RES r299 r26)))) r325)
def r673 := E r666
def r674 := N r666
def r675 := N (RN r651)
def r676 := SW r667
def r677 := N (RN (N (RNS r122 (N (RN r555)))))
set_option maxRecDepth 8192 in
def r678 := fixed (SW (RNS r267 (N (RNS r115 (N r108))))) (.win ⟨0xe8000000000000000000000000000000000000000000000080004000e000,0x801100014000000000000000000000000000000000000008001000020010000⟩) rfl
def r679 := SW (RENS r1 r608 r3)
def r680 := E (RN r656)
def r681 := SW r668
def r682 := N r668
set_option maxRecDepth 8192 in
def r683 := fixed (SW (RNS r552 r238)) (.win ⟨0xe00020003c00200000000000000000000000000000000000000000000000,0x2001000004000000420010000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r684 := fixed (RNS r374 r375) (.lose ⟨0xc000000000000000000000000000000000000000000000010000800040000000,0x200000000000000000000000000000000000000100020000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r685 := fixed (REN r377 r378) (.lose ⟨0x70000000400020000,0x800000000000000000000000000000000000000100080000800800000000⟩) rfl
set_option maxRecDepth 8192 in
def r686 := fixed (RES r384 r383) (.lose ⟨0x9000500000000000000000000000000000000000000000000000000000010,0x28000000000000000000000000000000000000000000000110020⟩) rfl
def r687 := RES r323 (E (RS (SW (RENS r124 r24 r123))))
set_option maxRecDepth 8192 in
def r688 := fixed (REN r385 r386) (.lose ⟨0x1400120010,0x8800000000000000000000000000000000000000000000014000000000020⟩) rfl
set_option maxRecDepth 8192 in
def r689 := fixed (RES r391 r390) (.lose ⟨0x1000100000000700000000000000000000000000000000000000000000000,0x200001000800008000000000000000000000000000000000000010000⟩) rfl
def r690 := RNS r392 r381
set_option maxRecDepth 8192 in
def r691 := fixed (RNS r376 (N r362)) (.lose ⟨0xc000000000000000000000000000000000000000000200010000800040000000,0x600000000000000000000000000000000002000400000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r692 := fixed (RNS r327 r444) (.lose ⟨0x40004000400000001800000000000000000800040002000100000000,0x400000000000800008002000040000000008001000000000000000008002⟩) rfl
set_option maxRecDepth 8192 in
def r693 := fixed (REN r395 r396) (.lose ⟨0x55a0468,0x234800000000000000000000000000000000000000000000000055a00000880⟩) rfl
def r694 := RS (SW (RENS r611 r1 r2))
def r695 := SW r684
def r696 := N r684
def r697 := E r685
def r698 := E r686
def r699 := SW r686
def r700 := N r688
def r701 := E r688
def r702 := E r689
def r703 := SW r690
def r704 := SW r691
def r705 := N r691
def r706 := E (RNS r24 r610)
def r707 := SW r692
def r708 := N r692
def r709 := N r685
def r710 := E (RS (E (RS (E (RS (SW (REN r512 r191)))))))
def r711 := N r693
def r712 := SW (RN r671)
def r713 := SW (RNS r663 r3)
def r714 := N (RES r25 r609)
def r715 := E (REN r386 r398)
set_option maxRecDepth 8192 in
def r716 := fixed (SW (RN (SW (RN r654)))) (.win ⟨0xf00000000000000000000000000000000000000100008000400020001000,0x801000078000000000000000000000000000001000200000000000000000000⟩) rfl
def r717 := SW r694
def r718 := N r694
def r719 := RE r697
set_option maxRecDepth 8192 in
def r720 := fixed (RE r702) (.lose ⟨0x4000400000001c00000000000000000000000000000000000000000000004,0x800800004002000020000000000000000000000000000000000000050000⟩) rfl
def r721 := RE r701
def r722 := RN r700
def r723 := RN r701
def r724 := RE (SW (RE (E (RENS r124 r439 r123))))
def r725 := RE r709
def r726 := E (RENS r176 r378 r178)
def r727 := SW r719
def r728 := E r720
def r729 := SW r721
def r730 := N (RS r699)
def r731 := SW r722
def r732 := SW r724
def r733 := E (RN r696)
def r734 := SW (RS r698)
def r735 := N (RN (E (RN r680)))
set_option maxRecDepth 8192 in
def r736 := fixed (REN r414 (E r405)) (.lose ⟨0x4000400000000000000000000000000000000000000000000003000000024000,0x800020000000000000000000000000000000000000010004000040040000⟩) rfl
def r737 := RNS (SW r406) r415
def r738 := RES (SW r408) (E r408)
def r739 := RNS r612 r93
set_option maxRecDepth 8192 in
def r740 := fixed (N (RNS r413 (N r404))) (.win ⟨0x1c00000010000800000018000,0x4000000000000000000000000000000000004002000020020000000040020000⟩) rfl
def r741 := E r736
set_option maxRecDepth 8192 in
def r742 := fixed (E (RES r418 (E r409))) (.win ⟨0x4a004000000000000000000000000000000000000000000000000000000052,0x8500200000000000000000000000000000000000000000000000520000⟩) rfl
def r743 := SW (RE r729)
def r744 := SW r737
def r745 := E (RES (SW (RE r279)) (E (RE r510)))
set_option maxRecDepth 8192 in
def r746 := fixed (SW (RNS (SW (RS (SW (REN r326 r2)))) r421)) (.win ⟨0xd00000001800100010001000100000000000000000000000000000000000,0x50012000080000000c0000000000200008000000000000000000000000000000⟩) rfl
def r747 := N (RNS (SW (RN (N (RE r263)))) (N (RN r513)))
set_option maxRecDepth 8192 in
def r748 := fixed (RN r740) (.lose ⟨0x1c000000100008000000180000000,0x800000000000000000000000000040020000200200000000400200004002⟩) rfl
def r749 := RE r742
def r750 := RN (E (RN (E r723)))
def r751 := N r748
def r752 := E r748
set_option maxRecDepth 8192 in
def r753 := fixed (SW (RE (SW (RE r727)))) (.win ⟨0x88004800280000000000000000000000000000000000000000000000e0000,0x8010000040004001400000000000000000000000000000000000000200100000⟩) rfl
def r754 := N r749
def r755 := E r749
def r756 := E r750
set_option maxRecDepth 8192 in
def r757 := fixed (REN r437 r438) (.lose ⟨0xc00000008000400020000,0x800000000000000000000000000000000004001000020010000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r758 := fixed (REN r441 r439) (.lose ⟨0x28002400020000,0x800000000000000000000000000000000000000000280000004000100000⟩) rfl
def r759 := RNS (SW r427) (N r427)
set_option maxRecDepth 8192 in
def r760 := fixed (RES (SW r428) (E r428)) (.lose ⟨0x1000900050000000000000000000000000000000000000000000000000000,0x8001000000002800000000000000000000000000000000000000000010000⟩) rfl
def r761 := RNS (SW r433) r447
def r762 := RES r444 r449
set_option maxRecDepth 8192 in
def r763 := fixed (RES (SW r434) (E r434)) (.lose ⟨0x1000100010000000040004000000000000000000000000000000000000000,0x20000400000008000200000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r764 := fixed (RNS r457 r456) (.lose ⟨0x8000000030002000200020002000000000000000000000000000000000000000,0x100000000800000000004000100000000000000000000000000000008002⟩) rfl
def r765 := N r757
def r766 := N r758
def r767 := E r758
set_option maxRecDepth 8192 in
def r768 := fixed (N (REN (N r426) (E r426))) (.win ⟨0x4000280004000200010000,0x8000000000000000000000000000000000000040008800000010000000000000⟩) rfl
def r769 := E (RE (E (RE r743)))
def r770 := E r757
def r771 := SW (RES r608 r127)
def r772 := SW r761
def r773 := E r762
def r774 := E (RNS r122 r610)
def r775 := SW (RNS r326 (N (RS (SW (RENS r25 r121 r122)))))
def r776 := SW r764
def r777 := RN r768
set_option maxRecDepth 8192 in
def r778 := fixed (N (REN r751 r1)) (.win ⟨0x3800000020001000000030000000200018000,0xc000000000000000000000008004000040040000000080040000800480000000⟩) rfl
def r779 := E (RN r767)
def r780 := SW (RENS (SW r172) r323 r324)
def r781 := E (RN (N (RNS r122 r583)))
def r782 := E (RN (N (RES r123 r609)))
def r783 := N (RN (SW (RN r663)))
def r784 := SW (RN r766)
def r785 := N (RES r151 r609)
set_option maxRecDepth 8192 in
def r786 := fixed (SW (RN (N (RE r755)))) (.win ⟨0x1008000000000000000000000000000000000000000000000000000014a8128,0x4215008040000000000000000000000000000000000000000000014a80000000⟩) rfl
def r787 := SW (RS r773)
def r788 := N (RE r774)
def r789 := SW (RN r765)
set_option maxRecDepth 8192 in
def r790 := fixed (N (RN (N (REN (N (REN r301 r186)) (E (REN r1 (E (REN r189 r36)))))))) (.win ⟨0xad008c00870003000000010000,0x8000000000000000000000000000000000ad0000001081080044800080020000⟩) rfl
def r791 := RES (SW r458) (E r458)
def r792 := RNS r443 (N (RNS r327 (SW (RES r3 r33))))
def r793 := REN (N r459) (E r459)
def r794 := RES r608 (E (RS (SW r135)))
def r795 := SW r792
def r796 := E (REN r495 r284)
def r797 := SW (RE (SW (RE r767)))
def r798 := N (RNS (SW (RN (N r139))) r612)
def r799 := E (REN r386 (E (RE (E (RES r123 (E (RE (E (RENS r1 r151 r3)))))))))
def r800 := RNS r611 (N (RS (SW (RES r123 r2))))
def r801 := SW r800
set_option maxRecDepth 8192 in
def r802 := fixed (E (RS (E (RS (SW (RENS r26 r646 r25)))))) (.win ⟨0x400220000000e000800080000000000000000000000000000000000100008002,0x4000010000000100100004000000000000000000000000001000200020004⟩) rfl
def r803 := N (REN r466 r478)
def r804 := RNS r583 r323
def r805 := E (REN r24 (E (RN r751)))
def r806 := E (RNS (N r244) r610)
set_option maxRecDepth 8192 in
def r807 := fixed (SW (RES r535 (E (RE (N (RE r383)))))) (.win ⟨0x35805680000000000000000000000000000000000000000000000000000040,0x80000080002b4000000000000000000000000000000000000000000000400094⟩) rfl
def r808 := E (REN r124 (N (RES r610 r24)))
set_option maxRecDepth 8192 in
def r809 := fixed (E (RES r489 (E r473))) (.win ⟨0x20003c0000000800000000000000000000000000000000000000000000002,0x400400002001000040000000000000000000000000000000000000020000⟩) rfl
def r810 := N (RNS (SW (RN (N (REN r324 (E (RN (N (RNS r24 r23)))))))) (N (RN r347)))
set_option maxRecDepth 8192 in
def r811 := fixed (E (RES (SW (RS (N (RS r447)))) r493)) (.win ⟨0x3e00000008000000000000000000000000000000000000000000040002002,0x1004000010010000400000000000000000000000000000000000400080020000⟩) rfl
def r812 := RES r325 r592
set_option maxRecDepth 8192 in
def r813 := fixed (SW (RS (E (RS (E (RS (E (RS (SW (REN r512 r376)))))))))) (.win ⟨0xc000a0009010880d0015b800000000000000000000000000000000000000,0xc00100010011002500000420000adc0000000000000000000000000000000000⟩) rfl
def r814 := E (RES r2 r802)
def r815 := N (REN r24 (E r777))
def r816 := SW (RN (N (REN r347 r479)))
def r817 := E r812
set_option maxRecDepth 8192 in
def r818 := fixed (REN r509 r510) (.lose ⟨0x300000002000100000003000000020000,0x800000000000000000000001000400008004000000008004000080040000⟩) rfl
set_option maxRecDepth 8192 in
def r819 := fixed (REN r513 r511) (.lose ⟨0x14a0128,0x94800000000000000000000000000000000000000000000000014a00000200⟩) rfl
def r820 := RE (SW (RE r806))
def r821 := REN (N r499) r517
set_option maxRecDepth 8192 in
def r822 := fixed (N (RNS r507 (N r496))) (.win ⟨0x1000080000001800000010000800000018000,0x4000000000000000000000010002000000004002000040020000000040020000⟩) rfl
def r823 := E r818
def r824 := N r819
def r825 := E r819
def r826 := N r821
set_option maxRecDepth 8192 in
def r827 := fixed (E (RES r518 (E r501))) (.win ⟨0x14a000000000000000000000000000000000000000000000000000000000252,0xa500000000000000000000000000000000000000000000000002520400⟩) rfl
def r828 := N r818
set_option maxRecDepth 8192 in
def r829 := fixed (N (RS (N (RNS r611 (N (RS (SW (REN r123 r27)))))))) (.win ⟨0x400050004000400000000000000000000000000000000000000000002001d000,0x800000008008000200000000000000000000000000000000000200140020000⟩) rfl
def r830 := RN r822
set_option maxRecDepth 8192 in
def r831 := fixed (RE (E (REN (E (REN r324 (E (RN (N (RNS r56 r23)))))) r402))) (.lose ⟨0x3000000020000000300018003c0014,0xa800000000000000000000000001000400008004000100048000400410000⟩) rfl
def r832 := RE r825
def r833 := RE r827
set_option maxRecDepth 8192 in
def r834 := fixed (RNS (SW (RN (N (REN r28 r564)))) r327) (.lose ⟨0x800000000000000000000000000000a000900008000400020005000280010000,0x4000000000000000000000a0000001000050000800040008000000004002⟩) rfl
def r835 := N r830
def r836 := SW r831
def r837 := E r831
set_option maxRecDepth 8192 in
def r838 := fixed (N (RNS r185 (N (RN (N (RE (E (RES (SW (RE r586)) r91)))))))) (.win ⟨0x2956a51a00018000,0x40000000000000000000000000000000000000000000295680004020528e0000⟩) rfl
def r839 := E r832
def r840 := N (RENS r584 r186 r202)
def r841 := N r833
def r842 := SW (RNS r734 r134)
def r843 := E r833
def r844 := SW r834
def r845 := N r834
def r846 := RNS (SW r523) r533
def r847 := RS (SW (RENS r124 r608 r123))
set_option maxRecDepth 8192 in
def r848 := fixed (RNS r538 r539) (.lose ⟨0x80008000a000a000200000000000000000000000000400020001000080000000,0x200000010000400010000000000000000004000800000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r849 := fixed (RNS r540 r539) (.lose ⟨0x8000000020002000200000000000000000000000000400020001000080000000,0x200000000000400010000000000000000004000800000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r850 := fixed (RES (SW r524) r534) (.lose ⟨0x1000100010001000000004000000000000000000000000000000000000000,0x2000040008000200000000000000000000000000000010000⟩) rfl
def r851 := RNS r327 r611
def r852 := REN r543 r542
def r853 := RES r546 (E r529)
def r854 := N (RN r835)
def r855 := E r847
def r856 := SW r848
def r857 := N r849
def r858 := SW r849
set_option maxRecDepth 8192 in
def r859 := fixed (E (RES r743 r196)) (.win ⟨0x92009a000000000000000000000000000000000000000000000000000000b6,0x121004d0000000000000000000000000000000000000000000000b60000⟩) rfl
def r860 := E r853
def r861 := N (RNS (SW r530) r548)
set_option maxRecDepth 8192 in
def r862 := fixed (E (REN r544 r550)) (.win ⟨0xa540942,0x4a10000000000000000000000000000000000000000000000000a5400001008⟩) rfl
def r863 := N (RNS r552 (N r532))
def r864 := E (RE r843)
def r865 := RE r859
def r866 := RS r860
def r867 := N (REN r573 r479)
def r868 := E r865
def r869 := N (RES r356 r609)
def r870 := N (RS (SW (RES r25 r811)))
def r871 := SW (RN (SW (RNS r617 r323)))
def r872 := E (REN r494 (E (REN r124 (E r411))))
def r873 := N (RN (SW (RN r858)))
set_option maxRecDepth 8192 in
def r874 := fixed (E (RN r869)) (.win ⟨0x55bf4680002,0x100000000000000000000000000000000000000000000055a100008800a34⟩) rfl
def r875 := E (REN r1 r862)
set_option maxRecDepth 8192 in
def r876 := fixed (RN (N (RNS r122 (N (RN r778))))) (.lose ⟨0x1c0000001000080000001800000010001c000000180000000,0x800000004002000020020000000040020000400240020000600200004002⟩) rfl
def r877 := N (REN r584 r515)
def r878 := N r764
set_option maxRecDepth 8192 in
def r879 := fixed (N (RN (SW (RN r871)))) (.win ⟨0xf000200020002000200000000000000000000000000000000000001f800,0xe100100000800000040005000100000000000000000000000000000008020000⟩) rfl
set_option maxRecDepth 8192 in
def r880 := fixed (REN (N r561) r564) (.lose ⟨0x140012000100008000400020000,0x800000000000000000000000000001400000020000a00010000800000000⟩) rfl
def r881 := RN r879
def r882 := E (RS (E (RS (E (RS (SW (RENS r535 r374 r126)))))))
def r883 := N r880
def r884 := SW (RES r123 r809)
def r885 := RN r883
set_option maxRecDepth 8192 in
def r886 := fixed (RNS r556 r582) (.lose ⟨0x8000800020003800000008000000000000000000000400020001000080000000,0x1200008004000040010000400000000000004000800000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r887 := fixed (RN (E (RN (E (RN (E (RN (N (RES (E (RES (SW (RE r419)) r196)) r324))))))))) (.lose ⟨0x256f95a00108000400020000,0x800000000000000000000000000000002568c00000004a50008800040002⟩) rfl
def r888 := N (REN (N (REN r508 r7)) r571)
def r889 := N (REN r672 r388)
def r890 := SW r886
def r891 := E (RES r655 r317)
def r892 := E (RNS r466 r610)
def r893 := E (RN (N (RES r462 r609)))
set_option maxRecDepth 8192 in
def r894 := fixed (N (RN (SW (RN r890)))) (.win ⟨0x200008000e00000002000000000000000000000100008000400020000001e000,0xc800020010000100040001000000000000010002000000000000000010020000⟩) rfl
def r895 := N (RES r511 r609)
def r896 := E (RNS r509 r610)
def r897 := RNS r327 r771
def r898 := N (REN r824 r186)
def r899 := SW r897
set_option maxRecDepth 8192 in
def r900 := fixed (N (REN r711 (E (REN r1 r396)))) (.win ⟨0xab408d200030000,0x800000000000000000000000000000000000000000000ab400001100046c0000⟩) rfl
set_option maxRecDepth 8192 in
def r901 := fixed (SW (RNS (SW (RN (N (REN r386 (E (RE (E (RES r123 (E (RE (E (RENS r1 r57 r3)))))))))))) r440)) (.win ⟨0x8000c00000000000000000000000000000000000000000000000005a804b4008,0x200500002000000000000000000000000000000000000000005a800000800030⟩) rfl
set_option maxRecDepth 8192 in
def r902 := fixed (E (RES r563 (E (RES r297 r382)))) (.win ⟨0xe0006000a00000000000000000000000000000000000000000000000c0002,0x10000000100005000000000000000000000000000000000000000400120000⟩) rfl
def r903 := SW (RES (SW (RS r696)) r460)
def r904 := N (REN (N r587) (E r587))
set_option maxRecDepth 8192 in
def r905 := fixed (N (RNS r569 (N (RNS r304 r397)))) (.win ⟨0x2a002c001e000,0x100000000000000000000000000000000000000000000002a000000410020000⟩) rfl
def r906 := SW r812
set_option maxRecDepth 8192 in
def r907 := fixed (SW (RN (SW (RNS r617 (N (RNS r359 r121)))))) (.win ⟨0x4000f00000000e00040004000400040000000000000200010000800040000000,0x10010000420010000100000008000a0002000002000400000000000000002000⟩) rfl
def r908 := N (REN r662 (E (REN r1 r487)))
def r909 := E (REN r1 (E (REN r711 (E (REN r7 r396)))))
set_option maxRecDepth 8192 in
def r910 := fixed (SW (RN (N (REN (N (REN (N (REN r420 r25)) r186)) (E (REN r1 (E (REN r420 r36)))))))) (.win ⟨0x80000000000000000000000000000000000000002b56a146010380018000,0x40010000400000000000000000000000000000002b568000440852a400824000⟩) rfl
def r911 := SW (RNS r734 (N (RS (SW (RENS r383 r1 r2)))))
def r912 := RNS r327 r553
set_option maxRecDepth 8192 in
def r913 := fixed (N (REN (N r597) r599)) (.win ⟨0x500048000400020001000080004000200010000,0x8000000000000000000005000000080002800040002000100008000000000000⟩) rfl
def r914 := SW r912
def r915 := N (RN (SW (RN r907)))
def r916 := RN r913
set_option maxRecDepth 8192 in
def r917 := fixed (SW (RES (SW (RE (E (REN (N (RN (N (RNS r122 (N (RN (N (RENS r144 r1 r2)))))))) r377)))) r446)) (.win ⟨0x5800280000000000000000000000000000007000000040007000000060002,0x8008000000014000000000000000000000010008000080090008000080080000⟩) rfl
def r918 := E (REN r1 (E (REN r662 (E (REN r7 r487)))))
def r919 := E (REN r26 (E (REN r584 (E (REN r52 r550)))))
def r920 := E (RNS r822 r325)
def r921 := N (REN r584 (SW (RNS r485 r257)))
def r922 := SW (RNS r326 r829)
def r923 := N (RNS (SW (RN (N (REN r24 (E r881))))) r86)
set_option maxRecDepth 8192 in
def r924 := fixed (RNS r608 r609) (.lose ⟨0xf800000000000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000000000000000000802⟩) rfl
set_option maxRecDepth 8192 in
def r925 := fixed (RES r611 r610) (.lose ⟨0x1000100010001000100000000000000000000000000000000000000000000,0x200008000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r926 := fixed (REN r612 r613) (.lose ⟨0x2000100008000400020000,0x800000000000000000000000000000000020004000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r927 := fixed (RNS (SW r607) (N r607)) (.lose ⟨0x8000000020002000200020000000000000000000000400020001000080000000,0x200000000000000040001000000000000004000800000000000000004002⟩) rfl
def r928 := RNS r327 (SW r850)
set_option maxRecDepth 8192 in
def r929 := fixed (SW r924) (.win ⟨0xfc0000000000000000000000000000000000000000000000000000000000,0x401000002000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r930 := fixed (N r924) (.win ⟨0x1f800,0x400000000000000000000000000000000000000000000000000000008020000⟩) rfl
set_option maxRecDepth 8192 in
def r931 := fixed (E r925) (.win ⟨0x2000200020002000200000000000000000000000000000000000000000002,0x400010000000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r932 := fixed (SW r925) (.win ⟨0x800080008000800080008000000000000000000000000000000000000000,0x8000000000000000000000010000400000000000000000000000000000000000⟩) rfl
def r933 := N r926
def r934 := E r926
def r935 := SW r927
def r936 := E (RNS r609 r610)
def r937 := RN r930
def r938 := RE r931
def r939 := RS r932
def r940 := RS r929
def r941 := RN r933
def r942 := E r937
def r943 := N r938
def r944 := E r938
def r945 := SW r939
def r946 := N r939
def r947 := N (REN r573 r741)
set_option maxRecDepth 8192 in
def r948 := fixed (SW (RNS r327 r870)) (.win ⟨0xc0000200510050001f000000040000000000000000040002000100008000,0x4001020014000000808020000080080002000000000400080000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r949 := fixed (REN (N r618) r625) (.lose ⟨0x3e00000020000,0x800000000000000000000000000000000000000000002004000010040000⟩) rfl
def r950 := RES (SW r619) (E r619)
def r951 := REN r626 r627
def r952 := RNS r634 (N r623)
def r953 := RNS r630 (N r622)
set_option maxRecDepth 8192 in
def r954 := fixed (RES r636 r632) (.lose ⟨0x1000000007c00000000000000000000000000000000000000000000000000,0x2000004008000020000000000000000000000000000000000000000010000⟩) rfl
def r955 := E (RNS r930 r3)
def r956 := E r949
set_option maxRecDepth 8192 in
def r957 := fixed (N r951) (.win ⟨0x8000800000000000000000000000000000000000000000000000a00090008,0x800000100004000000000000000000000000000000000000000a000000000000⟩) rfl
def r958 := E r951
def r959 := N (RES r931 r2)
def r960 := E r954
def r961 := SW r954
def r962 := SW (RNS r636 r629)
def r963 := RE r957
def r964 := SW (RN (N (RE r944)))
def r965 := E (REN r506 r805)
def r966 := SW (RE r956)
set_option maxRecDepth 8192 in
def r967 := fixed (SW (RN (N (REN r282 (E (REN (N (REN (E (RNS r185 r1)) r329)) (E (REN r26 (E (REN (N (RE (E (RES r25 r54)))) r209)))))))))) (.win ⟨0x80000000000000000000000000000000000000aa809c000b800700038000,0x40010000400000000000000000000000000000aa800001004050000840040000⟩) rfl
set_option maxRecDepth 8192 in
def r968 := fixed (E (RN (E (RN (N (RNS r744 (N (RNS r126 r415)))))))) (.win ⟨0x1a0009000c0007000000040002,0x10000000000000000000000000000001a0020000000108008000080080004⟩) rfl
def r969 := SW (RNS r734 r335)
set_option maxRecDepth 8192 in
def r970 := fixed (RNS r646 r647) (.lose ⟨0xc000000000000000000000000000000000000000000200010000800040000000,0x200000000000000000000000000000000002000400000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r971 := fixed (RES r649 r648) (.lose ⟨0x9000500000000000000000000000000000000000000000000000000200010,0x28000000000000000000000000000000000000000002000410000⟩) rfl
set_option maxRecDepth 8192 in
def r972 := fixed (REN r650 r651) (.lose ⟨0x78000000400020000,0x800000000000000000000000000000000000000080080000400800000000⟩) rfl
set_option maxRecDepth 8192 in
def r973 := fixed (REN r653 r656) (.lose ⟨0x10000000000000000000000000000000000000000000000000001400120010,0x20800800000000000000000000000000000000000000000014000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r974 := fixed (RES r658 r657) (.lose ⟨0x1000100000000780000000000000000000000000000000000000000000000,0x200000800800004000000000000000000000000000000000000010000⟩) rfl
def r975 := RNS r659 r660
def r976 := RS (E (RS (E (RS (SW (RENS r535 r646 r126))))))
def r977 := SW r970
def r978 := N r970
def r979 := E r971
def r980 := SW r971
def r981 := E r972
def r982 := E (RNS r24 r931)
set_option maxRecDepth 8192 in
def r983 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r535 r327 r536)))))))))))) (.win ⟨0x880048002810080d2815a0000000000000000000000000000000000000010,0x80000000410042504000420040ad000000000000000000000000000000100020⟩) rfl
def r984 := N r973
def r985 := E r973
def r986 := N r972
def r987 := E r974
set_option maxRecDepth 8192 in
def r988 := fixed (SW r975) (.win ⟨0xe00000000800080008000800000000000000000000000000000000000000,0x2001000008000000000000001000040000000000000000000000000000000000⟩) rfl
def r989 := SW (RE (SW (RE (SW (RE (E (RENS r535 r378 r536)))))))
set_option maxRecDepth 8192 in
def r990 := fixed (RE r981) (.lose ⟨0x1e0000001000080004,0x2800000000000000000000000000000000000000200200001002000010000⟩) rfl
def r991 := RE r986
def r992 := RE r987
def r993 := RN r978
def r994 := RN r984
def r995 := RS (SW (RENS r906 r48 r86))
def r996 := RS r977
def r997 := SW r990
def r998 := E r992
def r999 := N (RS r980)
set_option maxRecDepth 8192 in
def r1000 := fixed (N (RES r57 r930)) (.win ⟨0x15fc10,0x208000000000000000000000000000000000000000000000000001504000022⟩) rfl
def r1001 := E r996
def r1002 := E (RE (E (RES r325 (E (RES (SW (RE (E (RENS r1 r386 r3)))) (E (RE r594)))))))
def r1003 := RES r669 r670
set_option maxRecDepth 8192 in
def r1004 := fixed (RNS r671 (N r665)) (.lose ⟨0x8000000000000000000000000000000000000000000000000005000480040004,0x240000000000000000000000000000000000000000005000000000000400a⟩) rfl
def r1005 := RE (N r991)
set_option maxRecDepth 8192 in
def r1006 := fixed (RNS r681 r682) (.lose ⟨0xa000000020002000200020002000200000000000000000000000000000000000,0x400010000000100000000000000040001000000000000000000000000000a002⟩) rfl
def r1007 := SW r1003
def r1008 := N r1004
def r1009 := SW r1004
def r1010 := N (REN r754 r549)
def r1011 := SW (RNS (SW (RN (N (RE r627)))) (N (RN (E (RN r627)))))
def r1012 := N (RN (SW (RN r988)))
def r1013 := E r1005
def r1014 := N (RNS r676 (N r667))
def r1015 := SW r1006
def r1016 := N r1006
def r1017 := RN r1014
def r1018 := E (RNS r751 r610)
def r1019 := E (REN r555 r823)
def r1020 := SW (RE (SW (RE (SW (RE r983)))))
def r1021 := RES r699 r698
set_option maxRecDepth 8192 in
def r1022 := fixed (RES (SW r687) (E r687)) (.lose ⟨0x10001e0000000400040004000400000000000000000000000000000000000,0x200200001000000000000000800020000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1023 := fixed (REN r700 r701) (.lose ⟨0x28002400220000,0x800000000000000000000000000000000000000000280000000000400010⟩) rfl
set_option maxRecDepth 8192 in
def r1024 := fixed (RNS r703 (N r690)) (.lose ⟨0xe000000008000800080000000000000000000000000000000000000000000000,0x80000000000100004000000000000000000000000000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r1025 := fixed (RNS r707 r708) (.lose ⟨0x8000000020002000200000000c00000000000000000400020001000080000000,0x200000000000400004001000020000000004000800000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1026 := fixed (REN r709 r697) (.lose ⟨0xe00000008000400020000,0x800000000000000000000000000000000002001000010010000000000000⟩) rfl
def r1027 := RNS r695 r696
def r1028 := RES (SW r689) r702
set_option maxRecDepth 8192 in
def r1029 := fixed (RNS r683 r608) (.lose ⟨0xe00020007c002000000000000000000000000000000000000000000000000000,0x40080004200100000000000000000000000000000000000000000002002⟩) rfl
def r1030 := RNS r704 r705
set_option maxRecDepth 8192 in
def r1031 := fixed (RNS r717 r718) (.lose ⟨0x8000000030002000200020002000200000000000000000000000000000000000,0x100000000800000000000000400010000000000000000000000000008002⟩) rfl
def r1032 := E r1021
def r1033 := SW r1022
set_option maxRecDepth 8192 in
def r1034 := fixed (N r1023) (.win ⟨0x280024002200010000,0x8000000000000000000000000000000000000000002800000000004000100000⟩) rfl
def r1035 := N r1024
def r1036 := E r1023
def r1037 := N r1025
def r1038 := E r1026
def r1039 := N r1026
def r1040 := E (REN r711 (E r693))
def r1041 := N (RES r931 r122)
def r1042 := E r1028
def r1043 := N (REN (E (RNS r92 r931)) r1)
def r1044 := E (RNS r930 r123)
def r1045 := SW r1029
def r1046 := N (RES r123 r930)
def r1047 := N (RNS (SW (RN (N (REN r24 (E (RN r915)))))) r86)
def r1048 := SW r1031
def r1049 := RN r1034
def r1050 := RE r1038
def r1051 := N r1049
def r1052 := N (RE r1039)
def r1053 := SW (RS r1042)
def r1054 := SW r1050
def r1055 := E r1050
def r1056 := SW (RNS (SW (RNS r521 r25)) (N (RNS r521 (N r505))))
def r1057 := N (RES r151 r930)
set_option maxRecDepth 8192 in
def r1058 := fixed (SW (RNS (SW (RNS (SW (RS (E (RES r3 r493)))) r829)) r3)) (.win ⟨0x400fa00a8002e00080008000000000000000000000000000000000000000000,0x2801000101004000010010000400000000000000000000000000000000000400⟩) rfl
def r1059 := RES r727 (E r719)
def r1060 := REN (N r720) r728
def r1061 := RES r729 (E r721)
set_option maxRecDepth 8192 in
def r1062 := fixed (RNS r731 (N r722)) (.lose ⟨0x80000000000000000000000000000000000000000000000a0009000880000000,0x400000000000000000000000000000000000000a00000000001000044002⟩) rfl
def r1063 := E r1059
def r1064 := N (RS r1051)
def r1065 := N r1060
def r1066 := SW r1062
def r1067 := N (RN r1051)
def r1068 := N (RN r790)
def r1069 := N r1062
def r1070 := E (RE r1052)
set_option maxRecDepth 8192 in
def r1071 := fixed (SW (RES r452 (E (RES r563 (E (RES r181 r382)))))) (.win ⟨0x3800380038003800280000000000000000000000000000000000000030000,0x8004000000040000000400014000000000000000000000000000000100040000⟩) rfl
set_option maxRecDepth 8192 in
def r1072 := fixed (N (RN (SW (RN r1045)))) (.win ⟨0x8001f000800000000000000000000000000000000000000000000000001f800,0xc100200010800400000000000000000000000000000000000000000008020000⟩) rfl
def r1073 := N (RS r1067)
def r1074 := N (RN r1067)
def r1075 := N (RN r1068)
set_option maxRecDepth 8192 in
def r1076 := fixed (E (RES r181 (E (RES (E (RNS r520 r25)) r745)))) (.win ⟨0xe000a000a0000000800040000000c000000080000000c00040008000c0002,0x1000000010000d001000000002001000020010000400100002001200120000⟩) rfl
set_option maxRecDepth 8192 in
def r1077 := fixed (SW (RNS r448 (N (RNS r569 (N (RNS r185 r397)))))) (.win ⟨0xf000f8000000000000000000000000000000000000000000000000000002f802,0x4010000040000000000000000000000000000000000000000000002a8000004⟩) rfl
def r1078 := SW (RNS r734 (N (RS (SW (RENS r383 r121 r122)))))
set_option maxRecDepth 8192 in
def r1079 := fixed (RS (E (RS (SW (RENS r325 r344 r592))))) (.lose ⟨0x40012000000360014001c0014000000000000000000000000000000100008000,0x2000310040000100000020000a00000000000000000000001000200010002⟩) rfl
def r1080 := N (REN (N r736) r741)
set_option maxRecDepth 8192 in
def r1081 := fixed (E (RES (SW r738) (E r738))) (.win ⟨0x12000a000000000000000000000000000000000000000000000000001c0002,0x20000000050000000000000000000000000000000000000000000400220000⟩) rfl
set_option maxRecDepth 8192 in
def r1082 := fixed (N (RNS r744 (N r737))) (.win ⟨0x2800240020001c000,0x2000000000000000000000000000000000000000000280000000000420020000⟩) rfl
def r1083 := N (RS r1074)
def r1084 := SW r1079
def r1085 := E r1079
def r1086 := E (REN r584 r862)
def r1087 := SW (RNS (SW (RS (E (RES (SW r531) r551)))) r576)
def r1088 := N (RNS r324 (N (RNS (N (RENS r27 r28 r122)) r798)))
def r1089 := SW (RNS r776 (N (RNS r359 r456)))
set_option maxRecDepth 8192 in
def r1090 := fixed (REN r751 r752) (.lose ⟨0x380000002000100000003000000020000,0x800000000000000000000000800400004004000000008004000080040000⟩) rfl
set_option maxRecDepth 8192 in
def r1091 := fixed (REN r754 r755) (.lose ⟨0x1000000000000000000000000000000000000000000000000000000014a0128,0x214808000000000000000000000000000000000000000000000014a00000000⟩) rfl
def r1092 := E r1090
def r1093 := N r1090
def r1094 := E r1091
def r1095 := E (RES r807 (E (RES r181 r536)))
def r1096 := N r1091
def r1097 := SW (RES r657 r809)
def r1098 := SW (RNS r448 r905)
def r1099 := E (REN r1 r1086)
def r1100 := RN r1093
def r1101 := RN r1094
def r1102 := SW r1100
def r1103 := SW (RE r1094)
def r1104 := N (RNS (SW (RNS r565 r3)) (N (RNS r556 (N r562))))
def r1105 := SW (RN r1096)
def r1106 := SW (RNS (N (RES r57 r324)) r905)
set_option maxRecDepth 8192 in
def r1107 := fixed (REN r766 r767) (.lose ⟨0x500048000400020000,0x800000000000000000000000000000000000005000000080002000000000⟩) rfl
def r1108 := RNS (SW (RNS r540 r123)) r857
def r1109 := RES (SW r760) (E r760)
set_option maxRecDepth 8192 in
def r1110 := fixed (RN (E r1101)) (.lose ⟨0x52804a404020000,0x800000000000000000000000000000000000000005280000000008540202⟩) rfl
def r1111 := RNS r327 r932
def r1112 := REN r765 r770
set_option maxRecDepth 8192 in
def r1113 := fixed (RES (SW r762) r773) (.lose ⟨0x1000100010001000000006000000000000000000000000000000000000000,0x2000020008000100000000000000000000000000000010000⟩) rfl
def r1114 := RES (SW r763) (E r763)
set_option maxRecDepth 8192 in
def r1115 := fixed (RNS r772 (N r761)) (.lose ⟨0xf000000000000000000000000000000000000000000000000000200010000000,0x80000000000000000000000000000000000000000002000400000000802⟩) rfl
set_option maxRecDepth 8192 in
def r1116 := fixed (SW (RE (E (REN r651 (E (REN r379 r479)))))) (.win ⟨0x1a800000000000000000000000000000000000000000180000001e000a0014,0x8020000d40000000000000000000000000000000000800200002002000010020⟩) rfl
def r1117 := N r1107
def r1118 := E r1107
def r1119 := E r1110
def r1120 := N r1110
def r1121 := SW r1111
def r1122 := E r1112
def r1123 := SW r1113
set_option maxRecDepth 8192 in
def r1124 := fixed (SW (RN (N (REN (N (REN r494 r388)) r653)))) (.win ⟨0x800000000000000000000000000000000000000000158016800500068000,0x4001000040000000000000000000000000000000001580000020400040080002⟩) rfl
def r1125 := SW r1115
def r1126 := N r1115
def r1127 := RN r1118
set_option maxRecDepth 8192 in
def r1128 := fixed (RN (N (RNS (SW r759) (N r759)))) (.lose ⟨0x4000400000000000000000000000000000000000000000000000001f0000000,0x880002000000000000000000000000000000000000000000100200000402⟩) rfl
def r1129 := RN r1119
def r1130 := RN r1117
def r1131 := RS r1125
def r1132 := N (RN (N (RN r1102)))
def r1133 := E r1127
def r1134 := E r1129
def r1135 := SW (RNS (SW (RN (N (REN r28 r913)))) r327)
def r1136 := N r1127
def r1137 := E r1131
def r1138 := E (RENS r626 r627 r326)
def r1139 := SW (RNS (SW (RNS r552 r25)) r863)
def r1140 := RNS r932 (N (RS r399))
def r1141 := REN r930 (E (RN (N (RNS r3 r323))))
def r1142 := RNS r932 (N (RS (SW (REN r325 r1))))
def r1143 := SW r1142
set_option maxRecDepth 8192 in
def r1144 := fixed (RES (SW r791) (E r791)) (.lose ⟨0x1000100010001780000004000400000000000000000000000000000000000,0x200020802000004000000a00020000000000000000000000000010000⟩) rfl
def r1145 := SW r1144
set_option maxRecDepth 8192 in
def r1146 := fixed (N (REN r898 (E (REN r1 (N (RES r537 r2)))))) (.win ⟨0x56f05ac000700030000,0x8000000000000000000000000000000000000000056f00000a0082d800048000⟩) rfl
set_option maxRecDepth 8192 in
def r1147 := fixed (E (REN (N r793) (E r793))) (.win ⟨0xe000000080004000200010000800040002,0x1000000000000000000000020010000100100002000100008000000000000⟩) rfl
def r1148 := SW (RNS r932 (N (RS (SW (RENS r325 r1 r2)))))
def r1149 := RE r1147
def r1150 := RS (N (RNS r932 r465))
def r1151 := SW (RNS r327 (SW (RES (SW (RES r489 r24)) r809)))
def r1152 := N (RENS r612 r613 (N (RNS (SW r222) (N r222))))
def r1153 := N r876
def r1154 := RES r929 (E (RS (SW (RNS r324 r121))))
def r1155 := RNS r746 r878
def r1156 := N r1155
def r1157 := SW r1155
def r1158 := SW (RNS r683 r863)
def r1159 := REN r1043 r402
def r1160 := N r1159
set_option maxRecDepth 8192 in
def r1161 := fixed (SW (RNS (SW (RN r824)) (N (RN (N (REN (N (RE (E (RES r227 r1)))) r511)))))) (.win ⟨0x8000c000000000000000000000000000000000000000000000000052804a4000,0x2001000020000000000000000000000000000000000000000052800000800024⟩) rfl
def r1162 := N (RN (N (REN (N (RE (E (RES r1103 r1)))) r123)))
set_option maxRecDepth 8192 in
def r1163 := fixed (RN (N (RNS r822 (N (RN r803))))) (.lose ⟨0x1800080010001800000018000800100018000000180000000,0x800000018002000040024002000040020000400240020000400200004002⟩) rfl
def r1164 := RNS r776 r878
def r1165 := N r1163
def r1166 := N r1164
def r1167 := N (RNS (SW (RNS r635 r3)) (N (RNS r556 (N r624))))
def r1168 := SW (RE (E (RN r1165)))
def r1169 := N (RNS r967 r574)
def r1170 := RS (E (RS (E (RS (E (RS (SW (REN r512 r978))))))))
set_option maxRecDepth 8192 in
def r1171 := fixed (RE (E (RES (SW r832) r839))) (.lose ⟨0x12940000000000000000000000000000000000000000000000000000000014a4,0x2000894a00000000000000000000000000000000000000000000000014a50000⟩) rfl
def r1172 := E r1170
def r1173 := E (RE (E (RES r827 r839)))
set_option maxRecDepth 8192 in
def r1174 := fixed (RNS (SW r846) (N r846)) (.lose ⟨0xf800000000000000000000000000000000000000000000000000000008000000,0x40000000000000000000000000000000000000000000000080010000402⟩) rfl
set_option maxRecDepth 8192 in
def r1175 := fixed (RES (SW r847) r855) (.lose ⟨0x1000000007e00400040004000000000000000000000000000000000000000,0x2000002000000010000008000200000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1176 := fixed (RNS (SW r851) (N r851)) (.lose ⟨0x8000000020002000200020002000000000000000000400020001000080000000,0x200000000000000000004000100000000004000800000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1177 := fixed (RES (SW r853) r860) (.lose ⟨0x1000100010001000500000000000000000000000000000000000000000000,0x4000800028000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1178 := fixed (REN r841 r843) (.lose ⟨0x94a0528,0x294800000000000000000000000000000000000000000000000094a10000000⟩) rfl
def r1179 := SW r1175
def r1180 := N (RNS r856 (N r848))
set_option maxRecDepth 8192 in
def r1181 := fixed (N (REN (N r852) (E r852))) (.win ⟨0xa0001000080004000200010000,0x8000000000000000000000000000000000a00100004000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1182 := fixed (E (RES r27 (E (RES r807 (E (RES r535 r536)))))) (.win ⟨0x10200d6015a0000000000000000000000000000000000000000000800040002,0x2500000020000ad000000000000000000000000000000000008001000020100⟩) rfl
def r1183 := E r1177
def r1184 := E r1178
def r1185 := N (RN (N r1171))
def r1186 := RE r1183
set_option maxRecDepth 8192 in
def r1187 := fixed (E (RES r813 r882)) (.win ⟨0x38002c00260422035e056e000000000000000000000000000000000000002,0x800400040044009410001080102b700000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r1188 := fixed (E (RE (N (RE (N (RE (N (REN r835 (E r830))))))))) (.win ⟨0x2000100000003000000020001000000030000000200010000800040002,0x21004000000008004000080040000000080040000800400008000400020000⟩) rfl
def r1189 := N (REN r900 r712)
def r1190 := SW (RN r1181)
def r1191 := SW (RN (N (RE (E r1171))))
def r1192 := RE r1188
set_option maxRecDepth 8192 in
def r1193 := fixed (N (REN r921 r712)) (.win ⟨0x14afd28fc007c003c000,0xe00000000000000000000000000000000000000014afc0002010294820042000⟩) rfl
def r1194 := RS (E (RES (SW r866) (E r866)))
def r1195 := N (RN (SW (RN r1190)))
set_option maxRecDepth 8192 in
def r1196 := fixed (N (RES r742 r930)) (.win ⟨0x80000000000000000000000000000000000000000000000000000000a5fc94,0x30a00400000000000000000000000000000000000000000000000a504000000⟩) rfl
def r1197 := E (RENS r441 r439 (E (RS (E (RS (SW (RENS r325 r48 r592)))))))
def r1198 := REN r883 (E r880)
set_option maxRecDepth 8192 in
def r1199 := fixed (N (REN r898 (E (REN r1 r825)))) (.win ⟨0x52d04a4000700030000,0x8000000000000000000000000000000000000000052d00000800825800048000⟩) rfl
def r1200 := SW (REN r1038 r608)
def r1201 := SW (RN r1199)
set_option maxRecDepth 8192 in
def r1202 := fixed (RNS (SW r885) (N r885)) (.lose ⟨0x800000000000000000000000000000a000900008000400020001000080000000,0x4000000000000000000000a0000001000050000800040000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1203 := fixed (RN (E (RN (E (RN (E (RN r1196))))))) (.lose ⟨0x52fe4a00408000400020000,0x800000000000000000000000000000000528200000001850020800040002⟩) rfl
def r1204 := SW r1202
def r1205 := N r1202
def r1206 := E r1203
def r1207 := E (RES r933 (SW (REN r753 r9)))
def r1208 := RN (N (REN (N r887) (E r887)))
def r1209 := E (RN r1206)
def r1210 := E (RES r813 (E (RS (E (RS (E (RS (E (RS (SW (REN r512 r696)))))))))))
set_option maxRecDepth 8192 in
def r1211 := fixed (RNS r1089 r608) (.lose ⟨0xe00000007c000800080008000800000000000004000200010000800000008000,0x40080000200000000001000040000040008000000000000000040002002⟩) rfl
def r1212 := SW r1211
def r1213 := N (RNS (SW (RNS r707 r3)) r1037)
def r1214 := E (RN r1184)
def r1215 := SW (RNS (SW (RNS r746 r25)) (N (RNS r746 (N (RNS r271 r421)))))
def r1216 := REN (N (RE (E (RES (SW (RES (SW (RS r381)) (E (RS (SW (RNS r147 r3)))))) r326)))) r931
def r1217 := REN (N (RE (E (RES r570 r326)))) r931
set_option maxRecDepth 8192 in
def r1218 := fixed (SW (RNS (N (RES r755 r324)) r905)) (.win ⟨0xb100f800000000000000000000000000000000000000000000000000014af928,0x615008004000000000000000000000000000000000000000000014aa8000000⟩) rfl
set_option maxRecDepth 8192 in
def r1219 := fixed (E (RN (N (RNS (E (RN (N (RENS r89 r23 r24)))) r1190)))) (.win ⟨0x8000000000000000000000000000000000500008000700020005000280000002,0x1400000000000000000000000005000800021000000008008000400004004⟩) rfl
def r1220 := E (RN r1219)
def r1221 := SW (RNS (SW (RNS r776 r25)) (N (RNS r776 (N (RNS r271 r456)))))
def r1222 := SW (RNS (SW (RN (N (REN r767 r653)))) (N (RN r779)))
def r1223 := E (REN (N (REN r828 r1)) r1019)
def r1224 := SW (RNS (SW (RNS r326 (N (RS (N (RS r465)))))) r1125)
def r1225 := RNS r932 (N (RS (SW (RENS r325 r121 r122))))
def r1226 := N (RNS r786 (N r1101))
set_option maxRecDepth 8192 in
def r1227 := fixed (RNS r1157 r608) (.lose ⟨0xe80000007c000800080008000800000000000000000000000000000000000000,0x1000040080000600000000001000040000000000000000000000000000002802⟩) rfl
set_option maxRecDepth 8192 in
def r1228 := fixed (SW (RN (N (REN r1214 r145)))) (.win ⟨0x80000000000000000000000000000000000000000000252a94a600028000,0x40010000400000000000000000000000000000000000252ac00000004a540000⟩) rfl
def r1229 := SW r1227
def r1230 := RNS (SW r916) (N r916)
def r1231 := SW r1230
set_option maxRecDepth 8192 in
def r1232 := fixed (SW (RNS r1015 (N (RNS r359 r682)))) (.win ⟨0x8000e80000000800080008000800080008000000000400020001000080000000,0x2801100004000000040000000000000010000404000800000000000000004000⟩) rfl
set_option maxRecDepth 8192 in
def r1233 := fixed (RN (N (RNS (SW (RNS (SW (RNS r558 r559)) r3)) (N (RNS (SW (RNS r558 r3)) (N (RNS (SW (RNS r327 r3)) r559))))))) (.lose ⟨0x8000000038002000200000000000000000100008000400020000001e000e000,0x7000808000000140040001000000000100020000000000000000100200000802⟩) rfl
def r1234 := SW (RE (E (REN r956 (E (REN r652 r479)))))
def r1235 := E (RES (SW (RES r906 r2)) (E (RES r399 r817)))
set_option maxRecDepth 8192 in
def r1236 := fixed (N (REN r1065 (E (REN r326 r728)))) (.win ⟨0x7000200000000000000000000000000000000000000000014001200130002,0x8008000480010000000000000000000000000000000000140000000000200000⟩) rfl
set_option maxRecDepth 8192 in
def r1237 := fixed (SW (RES (SW (RE r1092)) (E (RE (E (REN r122 (E (RN (N (RNS r413 r1)))))))))) (.win ⟨0x7800280000000000000000000000000000007000000040002000000060000,0x8008000000014000000000000000000000010008000080080000000100080000⟩) rfl
set_option maxRecDepth 8192 in
def r1238 := fixed (SW (RNS r1105 (N (RN (E (RN r825)))))) (.win ⟨0x8000c00000000000000000000000000000000000000000000000015a816b4040,0x202100002000000000000000000000000000000000000000015a800002000094⟩) rfl
set_option maxRecDepth 8192 in
def r1239 := fixed (RNS r929 r930) (.lose ⟨0xfc00000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000402⟩) rfl
set_option maxRecDepth 8192 in
def r1240 := fixed (RES r932 r931) (.lose ⟨0x1000100010001000100010000000000000000000000000000000000000000,0x20000800000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1241 := fixed (REN r933 r934) (.lose ⟨0x40002000100008000400020000,0x800000000000000000000000000000400080000000000000000000000000⟩) rfl
def r1242 := RNS r935 (N r927)
def r1243 := RNS (SW r928) (N r928)
set_option maxRecDepth 8192 in
def r1244 := fixed (SW r1239) (.win ⟨0xfe0000000000000000000000000000000000000000000000000000000000,0x201000001000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1245 := fixed (N r1239) (.win ⟨0x1fc00,0x200000000000000000000000000000000000000000000000000000004020000⟩) rfl
set_option maxRecDepth 8192 in
def r1246 := fixed (E r1240) (.win ⟨0x2000200020002000200020000000000000000000000000000000000000002,0x40001000000000000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r1247 := fixed (SW r1240) (.win ⟨0x800080008000800080008000800000000000000000000000000000000000,0x8000000000000000000000000001000040000000000000000000000000000000⟩) rfl
def r1248 := N r1241
def r1249 := E r1241
def r1250 := N r1242
def r1251 := N (RES r931 r930)
def r1252 := RE r1246
def r1253 := RS r1247
def r1254 := RN r1245
def r1255 := RS r1244
def r1256 := E r1252
def r1257 := E r1254
def r1258 := E r1255
set_option maxRecDepth 8192 in
def r1259 := fixed (REN (N r937) r942) (.lose ⟨0x3f00000020000,0x800000000000000000000000000000000000000000001004000008040000⟩) rfl
set_option maxRecDepth 8192 in
def r1260 := fixed (REN r943 r944) (.lose ⟨0x80008000800080000000000000000000000000000000000000000000a0008,0x800000000010000400000000000000000000000000000000000a00000000⟩) rfl
set_option maxRecDepth 8192 in
def r1261 := fixed (RNS r945 r946) (.lose ⟨0x8000000020002000200020002000200000000000000000000000000000000000,0x200000000000000000000000400010000000000000000000000000008002⟩) rfl
def r1262 := E r1259
def r1263 := N r1260
def r1264 := E r1260
def r1265 := SW r1261
def r1266 := N r1261
def r1267 := N r1259
def r1268 := SW (RNS (SW r941) (N r941))
set_option maxRecDepth 8192 in
def r1269 := fixed (SW (RNS r948 (N (RNS r326 r870)))) (.win ⟨0xe0002100288028000f800000020000000000000000020001000080004000,0x200101000a000000404010000040040001000000000200040000000000000000⟩) rfl
def r1270 := RN r1264
def r1271 := RN r1263
def r1272 := REN r900 r1040
def r1273 := RE r1264
def r1274 := SW (RENS r1247 r1 r2)
def r1275 := SW r1271
def r1276 := N r1271
set_option maxRecDepth 8192 in
def r1277 := fixed (E (RENS r260 r261 r1210)) (.win ⟨0x280034002a0024042e0340056e00000000000000000000050000800040002,0x8000000400040044109400001080002b70000000000000500080002000000000⟩) rfl
def r1278 := SW r1273
set_option maxRecDepth 8192 in
def r1279 := fixed (SW (RES (SW (RE (E (REN (N (REN r105 r344)) (E (REN r491 r453)))))) (E (RE (N (RE (E (RENS r491 r453 r490)))))))) (.win ⟨0x17801e8014000000000000000000000000000000000010001a0004001e002a,0x802000000021400a0000000000000000000000000010002a0024000100200040⟩) rfl
def r1280 := SW (RENS r1 r1244 r3)
def r1281 := REN (N r949) r956
set_option maxRecDepth 8192 in
def r1282 := fixed (RES (SW r950) (E r950)) (.lose ⟨0x9000500000000000000000000000000000000000000000000004000200010,0x28000000000000000000000000000000000000040008000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1283 := fixed (REN r957 r958) (.lose ⟨0x10001000000000000000000000000000000000000000000000001400120010,0x802000080000000000000000000000000000000000000014000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1284 := fixed (RNS (SW r952) (N r952)) (.lose ⟨0xc000000010001000100010001000000000000000000000000000000000000000,0x100000000000000000002000080000000000000000000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1285 := fixed (RNS (SW r953) (N r953)) (.lose ⟨0xc000000000000000000000000000000000000004000200010000800040000000,0x200000000000000000000000000000040008000000000000000000002002⟩) rfl
def r1286 := E r1281
def r1287 := N r1283
def r1288 := E r1283
def r1289 := SW (RES (SW (RES r807 r177)) r1095)
def r1290 := N r1285
def r1291 := SW (RNS r1269 r3)
def r1292 := RE r1286
def r1293 := RN r1287
def r1294 := RE (E (RES r961 r960))
def r1295 := RE r1288
def r1296 := E (RE r1287)
def r1297 := E r1294
set_option maxRecDepth 8192 in
def r1298 := fixed (SW r1295) (.win ⟨0x22802000200000000000000000000000000000000000000000000000280024,0x8000000140400010000000000000000000000000000000000000002800000000⟩) rfl
set_option maxRecDepth 8192 in
def r1299 := fixed (REN (E (RNS r1035 r123)) (E (REN (N (RN (SW (RN r392)))) (E (RN (N (RNS (SW (RS (SW (RES (SW (RS (SW (RENS r1 r1 r3)))) r124)))) r392))))))) (.lose ⟨0x2004300420040000000000000000000000000000000000060000000780028004,0x1000800048081002000000000000000000000000000200080000800800002008⟩) rfl
def r1300 := RE r1298
def r1301 := SW r1300
set_option maxRecDepth 8192 in
def r1302 := fixed (RES r980 r979) (.lose ⟨0x11000900050000000000000000000000000000000000000000000000000020,0x2800000000000000000000000000000000000000000210040⟩) rfl
set_option maxRecDepth 8192 in
def r1303 := fixed (REN r984 r985) (.lose ⟨0x28002400220020,0x10800000000000000000000000000000000000000000280000000000000040⟩) rfl
set_option maxRecDepth 8192 in
def r1304 := fixed (REN r986 r981) (.lose ⟨0xf00000008000400020000,0x800000000000000000000000000000000001001000008010000000000000⟩) rfl
def r1305 := RNS r988 (N r975)
def r1306 := RES (SW r974) r987
set_option maxRecDepth 8192 in
def r1307 := fixed (N (RNS r977 r978)) (.win ⟨0x100008000400020000001e000,0x1000000000000000000000000000000000010002000000000000000010020000⟩) rfl
def r1308 := E r1302
def r1309 := SW r1302
def r1310 := N r1303
def r1311 := E r1304
set_option maxRecDepth 8192 in
def r1312 := fixed (SW (RES (SW r976) (E r976))) (.win ⟨0xc000a00090008810800d7815a00000000000000000000000000000000000,0xc000000100010011002504000020040ad0000000000000000000000000000000⟩) rfl
def r1313 := E r1303
def r1314 := N (RES r123 r1245)
def r1315 := RN r1307
def r1316 := RN r1310
def r1317 := RE r1311
set_option maxRecDepth 8192 in
def r1318 := fixed (RS (E (RS (E (RS (E (RS (SW (RN r1290))))))))) (.lose ⟨0x2001100100017000000040000000000000000000000000000001000080004000,0x2000208020000080080002000000000000000000000010002000000010002⟩) rfl
def r1319 := RN r1313
set_option maxRecDepth 8192 in
def r1320 := fixed (RE r1308) (.lose ⟨0x44002400140000000000000000000000000000000000000000000000000084,0x80000000000a000000000000000000000000000000000000000000850100⟩) rfl
def r1321 := N r1315
def r1322 := E r1315
def r1323 := SW r1316
def r1324 := N r1316
def r1325 := SW r1317
def r1326 := E r1317
def r1327 := SW r1318
def r1328 := E r1318
def r1329 := N (RNS r786 r1185)
def r1330 := E (RES r1278 r91)
def r1331 := N r1320
def r1332 := E r1320
def r1333 := SW (RNS (SW (RNS r731 (N r470))) r1069)
def r1334 := RES r997 (E r990)
set_option maxRecDepth 8192 in
def r1335 := fixed (REN (N r992) r998) (.lose ⟨0x800000003c0000000000000000000000000000000000000000000000a0008,0x10800040040000200000000000000000000000000000000000000a00000000⟩) rfl
set_option maxRecDepth 8192 in
def r1336 := fixed (RNS (SW r994) (N r994)) (.lose ⟨0x80000000000000000000000000000000000000000000000a0009000880080000,0x400000000000000000000000000000000000000a00000000000000104006⟩) rfl
def r1337 := RES (SW r996) r1001
def r1338 := E r1334
def r1339 := N r1335
def r1340 := E r1335
set_option maxRecDepth 8192 in
def r1341 := fixed (E (RNS r223 r1246)) (.win ⟨0x2000200020002000200020002000000020001000000030000000200000002,0x4000300040000000080040000800400010004⟩) rfl
set_option maxRecDepth 8192 in
def r1342 := fixed (N (RES r231 r1245)) (.win ⟨0x95fe50,0x128000000000000000000000000000000000000000000000000009503000002⟩) rfl
def r1343 := E (RNS r254 r1246)
def r1344 := N (RES r263 r1245)
def r1345 := N (RES r256 r1245)
def r1346 := SW (RN r1342)
def r1347 := SW (RES r1341 r2)
def r1348 := RNS r922 r1125
def r1349 := SW (RNS r1346 r3)
set_option maxRecDepth 8192 in
def r1350 := fixed (SW (RNS r327 (N (RS (SW (RES r1137 r811)))))) (.win ⟨0xc0000200510010001f000000040000000000000000040002000100008000,0x4001020014008000008020000080080002000000000400080000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1351 := fixed (RES (SW r1021) r1032) (.lose ⟨0x1001100090005000000000000000000000000000000000000000000000000,0x10002000000000000280000000000000000000000000000000000000010000⟩) rfl
def r1352 := RES r1033 (E r1022)
set_option maxRecDepth 8192 in
def r1353 := fixed (REN r1034 r1036) (.lose ⟨0x500048004400020000,0x800000000000000000000000000000000000005000000000008000200000⟩) rfl
def r1354 := REN r1039 r1038
def r1355 := RNS (SW r1027) (N r1027)
set_option maxRecDepth 8192 in
def r1356 := fixed (RNS (SW r1030) (N r1030)) (.lose ⟨0xf000000000000000000000000000000000000000000080004000200010000000,0x180000000000000000000000000000000000800100000000000000000802⟩) rfl
def r1357 := E r1351
def r1358 := SW r1351
def r1359 := SW r1352
def r1360 := N r1353
def r1361 := E r1353
def r1362 := N r1354
def r1363 := E r1354
def r1364 := E (RNS r1245 r325)
def r1365 := N (RNS (SW r1024) r1035)
def r1366 := E (RNS r324 r1246)
def r1367 := N (RNS r1048 (N r1031))
def r1368 := RN r1361
def r1369 := RN r1360
def r1370 := RN r1365
def r1371 := N r1370
set_option maxRecDepth 8192 in
def r1372 := fixed (RNS (SW r1049) r1051) (.lose ⟨0x8000000000000000000000000000000000000000001400120011000080000000,0x400000000000000000000000000000000014000000000020000800004002⟩) rfl
set_option maxRecDepth 8192 in
def r1373 := fixed (RES r1054 r1055) (.lose ⟨0x5000000000000000000000000000000000000000000380000002000100008,0x280000000000000000000000000000000000800400004004000010000⟩) rfl
def r1374 := SW (RES r1359 r2)
def r1375 := SW r1372
set_option maxRecDepth 8192 in
def r1376 := fixed (SW (RES (SW (RES r807 (E (RES r30 r536)))) (E (RES r807 (E (RES r81 r536)))))) (.win ⟨0x2804180358056800000000000000000000000000000000000000000020000,0x8044009400000080002b40000000000000000000000000000000000200040000⟩) rfl
def r1377 := SW r1373
def r1378 := N r1372
def r1379 := E r1373
def r1380 := E (RENS r124 r1288 r123)
set_option maxRecDepth 8192 in
def r1381 := fixed (SW (RES (SW r1059) r1063)) (.win ⟨0x88004800280000000000000000000000000000000000000000000000e0000,0x8010000000000001400000000000000000000000000000000000000200100000⟩) rfl
def r1382 := N (REN r1065 (E r1060))
set_option maxRecDepth 8192 in
def r1383 := fixed (SW (RNS r1066 r1069)) (.win ⟨0xe00000000000000000000000000000000000000000000002800240022000,0x1001000010000000000000000000000000000000000000028000000000040000⟩) rfl
set_option maxRecDepth 8192 in
def r1384 := fixed (RE (E (RES (SW r1061) (E r1061)))) (.lose ⟨0x124011400000000000000000000000000000000000000000000000000000144,0x8200008a0000000000000000000000000000000000000000000001450000⟩) rfl
def r1385 := N r1384
def r1386 := E r1384
def r1387 := RE (E (RES r1103 (E (RE r841))))
def r1388 := E (RNS r480 r1246)
def r1389 := N (RES r481 r1245)
set_option maxRecDepth 8192 in
def r1390 := fixed (N (RN (E (RN r1214)))) (.win ⟨0x4a5029480004000200010000,0x8000000000000000000000000000000000004a508000000014a8000400020000⟩) rfl
def r1391 := RN r1390
def r1392 := N (RN r1389)
def r1393 := SW r1391
def r1394 := SW (REN r1363 r121)
def r1395 := N (RNS r3 (N r1391))
set_option maxRecDepth 8192 in
def r1396 := fixed (N (REN (N (RN (SW (RNS (SW (RN (N (REN r28 r768)))) r327)))) (E (RN (N (RNS r151 (N (RNS (SW r777) (N r777))))))))) (.win ⟨0x200014000200010000801400138011000380010000,0x8000000000000000002000440000000800000014000840040020400c00004000⟩) rfl
def r1397 := RNS r1393 r27
set_option maxRecDepth 8192 in
def r1398 := fixed (SW (RNS (SW (RNS (SW (RN (N (RE r864)))) (N (RN (E (RN r864)))))) r257)) (.win ⟨0xc000e000000000000000000000000000000000000000000000000000094aa528,0x1295000010000000000000000000000000000000000000000000094ab0000000⟩) rfl
def r1399 := N (RNS (SW (RNS r27 r999)) (N (RNS r328 r999)))
set_option maxRecDepth 8192 in
def r1400 := fixed (SW (RENS (SW (RES (SW (RES (E (RENS r56 r50 (SW (REN r197 r323)))) (SW (REN r770 r23)))) r1081)) r1 r2)) (.win ⟨0xc007800280078002f8000000000000000000000000000000000000000006,0x4000000820000008080000015400000000000000000000000000000000020008⟩) rfl
set_option maxRecDepth 8192 in
def r1401 := fixed (RN (N (RNS r1102 (N r1100)))) (.lose ⟨0x1c00000010000800000018000000100008000000180000000,0x800000004002000020020000000040020000400200000000400200004002⟩) rfl
set_option maxRecDepth 8192 in
def r1402 := fixed (RS (E (RS (E (RS (E (RS (SW (REN r512 r1290))))))))) (.lose ⟨0x200110010021701a002b40000000000000000000000000000001000080004000,0x20022084a000008400015a000000000000000000000010002000000010002⟩) rfl
def r1403 := N r1401
def r1404 := SW r1402
def r1405 := E r1402
set_option maxRecDepth 8192 in
def r1406 := fixed (REN r1117 r1118) (.lose ⟨0xa000900008000400020000,0x8000000000000000000000000000000000a0000001000040000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1407 := fixed (RES (SW r1109) (E r1109)) (.lose ⟨0x1000100010009000500000000000000000000000000000000000000000000,0x80010000000028000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1408 := fixed (RNS r1121 (N r1111)) (.lose ⟨0x8000000020002000200020002000200000000000000400020001000080000000,0x200000000000000000000000400010000004000800000000000000004002⟩) rfl
def r1409 := REN (N r1112) r1122
def r1410 := RES r1123 (E r1113)
def r1411 := RES (SW r1114) (E r1114)
def r1412 := RNS r1125 r1126
def r1413 := N r1406
def r1414 := E r1406
def r1415 := E r1407
def r1416 := SW r1407
def r1417 := N r1408
def r1418 := SW r1408
set_option maxRecDepth 8192 in
def r1419 := fixed (E r1409) (.win ⟨0x600000004000200010000800040002,0x1000000000000000000000000002000800010008000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1420 := fixed (N (RES r610 r1245)) (.win ⟨0x400040004000000000000000000000000000000000000000000000005fe04,0x100000000080002000000000000000000000000000000000000000502000000⟩) rfl
def r1421 := SW r1412
def r1422 := RE r1419
set_option maxRecDepth 8192 in
def r1423 := fixed (RES (SW (RES (SW (RE (E (REN (N (RN (N (RNS r122 (N (RN (N (RENS r56 r1 r2)))))))) r377)))) r446)) r1200) (.lose ⟨0xb00057e00000000000000000000000000000c00000008000e0000000c0004,0x1002000002a100000000000000000000040010000200120010000100110000⟩) rfl
def r1424 := RN r1413
def r1425 := SW (RE (E (RN r1403)))
set_option maxRecDepth 8192 in
def r1426 := fixed (SW (RES r1179 (E (RES r351 r855)))) (.win ⟨0x580008000800000003f002000200020000000000000000000002000100008,0x8000000200010000010000000080000040001000000000000020004000000000⟩) rfl
def r1427 := N (RN r1414)
def r1428 := SW (RE r1415)
def r1429 := SW r1422
def r1430 := E r1422
def r1431 := SW (RES (SW (RES (SW (RS (E (RS (E (RS (E (RS (SW r993))))))))) r802)) r814)
def r1432 := SW r1424
def r1433 := N r1424
def r1434 := REN (N r1128) (E r1128)
def r1435 := N r1434
def r1436 := E r1434
set_option maxRecDepth 8192 in
def r1437 := fixed (N (REN (N (RN r48)) (E (RN (N r1397))))) (.win ⟨0x4a502948000400020001000200030000000300010000,0x80000000000000004a508000000014a800040002000480040000800400008000⟩) rfl
def r1438 := RNS r1247 (N (RS (SW (REN r610 r2))))
def r1439 := RN r1437
def r1440 := E (RN (E (RN (N (RENS r584 (SW (RNS r485 (N (RNS r234 (N r407))))) r1066)))))
def r1441 := RNS (SW r1140) (N r1140)
def r1442 := E (RNS r740 r1246)
def r1443 := RES r1145 (E r1144)
set_option maxRecDepth 8192 in
def r1444 := fixed (SW r1443) (.win ⟨0x80008000800080008000bc00000020002000000000000000000000000000,0x8000000000000001000104010000020000005000100000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1445 := fixed (E (RES r547 (E (RES (SW (RES (SW (RES (SW (RE (E (RN r205)))) (E (RE (N (RE r205)))))) r253)) (E (RES r377 (E (RES (SW (RE (E (RN r677)))) (E (RE (N (REN r677 r377)))))))))))) (.win ⟨0xe000e000e000a0000000c0000000800040000000c00000008000e0000000e,0x1000000010000500100002001000000002001000020012001000030010⟩) rfl
def r1446 := SW (RES r1444 r2)
def r1447 := N (RNS r1346 (N r504))
set_option maxRecDepth 8192 in
def r1448 := fixed (RNS (SW (RNS (SW (RS r811)) r829)) r1125) (.lose ⟨0xf40050007c001000100000000000000000000000000000000000000000000800,0x20080000200200008000000000000000000000000000000000008005002⟩) rfl
def r1449 := SW r1448
def r1450 := SW (RN r1449)
set_option maxRecDepth 8192 in
def r1451 := fixed (E (REN r1007 (E (REN (SW (RES r477 (E (RES r224 (E r410))))) r805)))) (.win ⟨0x1e001e0000001c000000100008000000180000001000000018001c001e0016,0x210020000f0020000200200000000400200004002000080024002200200020⟩) rfl
def r1452 := E (RNS (N (RNS r713 (N (RNS r663 (N r645))))) r931)
set_option maxRecDepth 8192 in
def r1453 := fixed (RNS (SW (RNS r967 r310)) r1169) (.lose ⟨0xc000000000000000000000000000000000000055404e0005c0038001c0008000,0x200000000000000000000000000000554000008020280004200200002002⟩) rfl
set_option maxRecDepth 8192 in
def r1454 := fixed (SW (RES r1116 (E (RE (E (REN r651 (E (REN r379 (E (REN r324 (E (RN (N (RNS r466 r23)))))))))))))) (.win ⟨0x14801a800000180008001000180000001800000010000000180000001e000a,0x80200020001d4020000400240020000400200004002000080020000200200000⟩) rfl
def r1455 := SW r1453
set_option maxRecDepth 8192 in
def r1456 := fixed (SW (RES (SW (RES (SW (RE (E (RN r1132)))) (E (RE (N (RE r1132)))))) r253)) (.win ⟨0x3800180028000000380000002000100000003000000020001000000030000,0x8004000000040001c00400004004000000008004000080040000000080040000⟩) rfl
def r1457 := E (RES r933 (SW (REN r753 r1074)))
def r1458 := SW (RNS (SW (RN (N (REN r1036 r653)))) (N (RN (E (RN r1036)))))
set_option maxRecDepth 8192 in
def r1459 := fixed (E (RN (N (RNS (SW (RNS (SW (RN (N (REN r542 (E (REN (N (RE r235)) (E (RE (N r411))))))))) r566)) r1190)))) (.win ⟨0x800000000000000000000000000000000054001a000500078001000380000002,0x1400000000000000000000000005400820020000000080000400400004004⟩) rfl
def r1460 := E (RN r1459)
def r1461 := SW (RNS r1124 (N (RN (E (RN (E (REN r877 r875)))))))
def r1462 := SW (RES r896 r1245)
def r1463 := N (REN r1366 r789)
def r1464 := REN (N (RE (E (RES r570 r611)))) r1246
set_option maxRecDepth 8192 in
def r1465 := fixed (N (RNS r1040 (N (RNS (SW (RN (N (REN r386 (E (RE (E (RES r123 (E (RES (SW (RE (E (RN r395)))) (E (RE (E (RN (N (RES r356 r2)))))))))))))))) (N r723))))) (.win ⟨0x156e91af400a8001c000,0x2000000000000000000000000000000000000000156e8000220008d020060000⟩) rfl
set_option maxRecDepth 8192 in
def r1466 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r535 (E (REN (N r993) (E r993))) r536)))))))))))) (.win ⟨0xe80008008810480d2815a0000000000000000000000100008000400020000,0x80100000411042504000420040ad000000000000001000200000000000000000⟩) rfl
def r1467 := RNS (SW r1174) (N r1174)
def r1468 := RNS (SW r1176) (N r1176)
set_option maxRecDepth 8192 in
def r1469 := fixed (SW (RES r1116 (E (RE (E (REN r651 (E (REN r379 (E (REN r324 (E (RN (N (RNS r751 r23)))))))))))))) (.win ⟨0x14801a8000001c0000001000080000001800000010000000180000001e000a,0x80200020000d4020000200200000000400200004002000080020000200200000⟩) rfl
def r1470 := SW (RENS (SW (RS (E (RS r1421)))) r327 r354)
def r1471 := RN (N (REN (N r1186) (E r1186)))
def r1472 := SW r1471
set_option maxRecDepth 8192 in
def r1473 := fixed (SW (RN (N (REN (N (REN r904 (SW (RN r626)))) (E (REN r904 (E (REN r124 (E (RE (E (RES r389 (E r369))))))))))))) (.win ⟨0x800000000000000000000000000000000000000002968252000380078002,0x4001000040000000000000000000000000000000029680000400412000084004⟩) rfl
set_option maxRecDepth 8192 in
def r1474 := fixed (RES (SW r1194) (E r1194)) (.lose ⟨0x1000100010001000100010001000500000000000000000000000000000000,0x2000000020000000000000004000800028000000000000000000000010000⟩) rfl
def r1475 := N (REN (E (RNS (N (RNS r713 (N (RNS r663 r608)))) r931)) r608)
set_option maxRecDepth 8192 in
def r1476 := fixed (E (RENS r1007 (E (REN (N (REN r508 r1)) r571)) (E r1003))) (.win ⟨0x12000a00000018000800100018000000180000001000000018000c001e0002,0x200000001d0020000400240020000400200004002000080024000200200000⟩) rfl
def r1477 := RE r1476
def r1478 := N r1477
def r1479 := SW (RN (N (REN r1313 r957)))
def r1480 := RN (N (REN (N r1198) (E r1198)))
def r1481 := E (RENS r555 r333 r1445)
def r1482 := SW (RN (N (REN r1118 r1287)))
set_option maxRecDepth 8192 in
def r1483 := fixed (RES (SW (RES r997 r122)) r1338) (.lose ⟨0x9e00500000000000000000000000000000000000000000000001e00000010,0x2000000010028000000000000000000000000000000000000002002000010020⟩) rfl
set_option maxRecDepth 8192 in
def r1484 := fixed (SW (RNS (SW (RN (N (REN r889 (E (REN r672 (E (REN (N (RE (E (RES r389 r26)))) r325)))))))) (N (RN (N (REN (N (REN (E (RENS r1 (N (RES r537 r122)) r1)) r388)) r653)))))) (.win ⟨0x8000c000000000000000000000000000000000000000014bc12b40028003c000,0x2001000020000000000000000000000000000000014ac0000200209020040000⟩) rfl
set_option maxRecDepth 8192 in
def r1485 := fixed (E (RN (E (RN (N (RNS (SW (RNS (SW (RN (N (REN r542 r957)))) r566)) r1190)))))) (.win ⟨0xaa00190008000d000a0007000000050002,0x80010000000000000000000000aa010000400000800000108008000080080004⟩) rfl
set_option maxRecDepth 8192 in
def r1486 := fixed (SW (RES (SW (RE (E (REN (N r1017) (E r1017))))) (E (RE (N (RE (E (RNS r1014 r3)))))))) (.win ⟨0x5800680000000000000000000000000000007800000040002000000060000,0x8008000800034000000000000000000000008008000040080000000100080000⟩) rfl
def r1487 := SW (RENS r1381 r704 r705)
set_option maxRecDepth 8192 in
def r1488 := fixed (RN (N (RNS (SW (RNS r935 r632)) r1250))) (.lose ⟨0x8003e00080008000000000000000000000100008000400020000001e0008000,0x200c00001001000040000000000000100020000000000000000100200000802⟩) rfl
set_option maxRecDepth 8192 in
def r1489 := fixed (E (RES (SW (RE (E (REN r867 (N (REN r888 r1)))))) (E (RE (E (REN r947 (N (RENS r888 r1 r2)))))))) (.win ⟨0xa0000006000200040006000000060000000400000006000300058003c001a,0x6500800010009000800010008000100080002000900008008400020000⟩) rfl
set_option maxRecDepth 8192 in
def r1490 := fixed (N (RENS r385 r386 (N (RNS (SW (RNS (SW (RN (N (RE r868)))) (N (RN (E (RN r868)))))) (N (RNS (SW (RN (N (RE (E (RE r418)))))) (N (RN r754)))))))) (.win ⟨0xb6a092c09be000,0x1000000000000000000000000000000000000000000000b6a00000001120004c⟩) rfl
set_option maxRecDepth 8192 in
def r1491 := fixed (RNS (SW (RNS (SW (RNS r1148 r123)) (N (RNS r1148 (SW (RENS r25 r121 r123)))))) r679) (.lose ⟨0xf00050007e005000100010000000000000000000000000000000000000000000,0x20000008100200020000800000000000000000000000000000000001002⟩) rfl
def r1492 := SW (RNS (SW (RNS r1048 r325)) r1367)
def r1493 := RS (SW (RENS r1187 r844 r845))
set_option maxRecDepth 8192 in
def r1494 := fixed (N (RENS r653 r656 (N (RNS (SW (RN (N (RE r1002)))) (N (RN (E (REN r656 r1002)))))))) (.win ⟨0x155413e8115c010,0x20080000000000000000000000000000000000000000015540000000220000a2⟩) rfl
def r1495 := RNS (SW (RNS r1121 r25)) r1417
def r1496 := SW (RNS r1058 (N r1448))
def r1497 := RNS (SW (RNS r1121 r123)) r1417
set_option maxRecDepth 8192 in
def r1498 := fixed (E (RS (E (RS (SW (RENS r26 (N (RNS r1231 (N r1230))) r25)))))) (.win ⟨0x2e000000080008000800000a0009000080004000200010000800040002002,0x1004000010000000000100a04000010000500008000400020001000000020004⟩) rfl
def r1499 := RNS r1244 r1245
set_option maxRecDepth 8192 in
def r1500 := fixed (RES r1247 r1246) (.lose ⟨0x1000100010001000100010001000000000000000000000000000000000000,0x2000080000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1501 := fixed (REN r1248 r1249) (.lose ⟨0x800040002000100008000400020000,0x800000000000000000000000008001000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1502 := fixed (RNS (SW r1243) (N r1243)) (.lose ⟨0xc000000010001000100010001000000004000000000200010000800040000000,0x100000000000000000002000040008000202000400000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r1503 := fixed (SW r1499) (.win ⟨0xff0000000000000000000000000000000000000000000000000000000000,0x101000000800000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1504 := fixed (N r1499) (.win ⟨0x1fe00,0x100000000000000000000000000000000000000000000000000000002020000⟩) rfl
def r1505 := E r1500
def r1506 := SW r1500
def r1507 := N r1501
def r1508 := E r1501
def r1509 := RE r1505
def r1510 := RN r1504
def r1511 := RN r1507
def r1512 := RE r1508
set_option maxRecDepth 8192 in
def r1513 := fixed (E r1510) (.win ⟨0x3fc000002,0x1000000000000000000000000000000000000000000000000040400000204⟩) rfl
def r1514 := N r1510
set_option maxRecDepth 8192 in
def r1515 := fixed (REN (N r1252) r1256) (.lose ⟨0x80008000800080008000000000000000000000000000000000000000a0008,0x800000000000001000040000000000000000000000000000000a00000000⟩) rfl
def r1516 := RNS (SW r1253) (N r1253)
set_option maxRecDepth 8192 in
def r1517 := fixed (REN (N r1254) r1257) (.lose ⟨0x3f80000020000,0x800000000000000000000000000000000000000000000804000004040000⟩) rfl
def r1518 := RN r1513
set_option maxRecDepth 8192 in
def r1519 := fixed (RES (SW r1255) r1258) (.lose ⟨0x1000000007f00000000000000000000000000000000000000000000000000,0x2000001008000008000000000000000000000000000000000000000010000⟩) rfl
def r1520 := N r1515
def r1521 := E r1515
def r1522 := E r1517
def r1523 := N (RN r1514)
def r1524 := E r1519
def r1525 := SW r1519
def r1526 := N (RN (E r1518))
def r1527 := SW (RN r1520)
def r1528 := SW (RE r1522)
def r1529 := SW (RNS r1232 (N (RNS (SW (RNS r681 r610)) r1016)))
set_option maxRecDepth 8192 in
def r1530 := fixed (REN r1263 r1264) (.lose ⟨0x10001000100000000000000000000000000000000000000000001400120010,0x800000200008000000000000000000000000000000000014000000000000⟩) rfl
def r1531 := REN r1267 r1262
def r1532 := RNS r1265 r1266
def r1533 := N r1530
def r1534 := E r1530
def r1535 := N (RES r25 r1504)
def r1536 := RN r1533
def r1537 := SW r1536
def r1538 := N r1536
def r1539 := E (RNS r56 r1505)
def r1540 := N (RN r1534)
def r1541 := N (RES r57 r1504)
def r1542 := SW (RNS (SW (RN (N (RE r1256)))) (N (RN (E (RN r1256)))))
set_option maxRecDepth 8192 in
def r1543 := fixed (SW (RNS r1535 r3)) (.win ⟨0x80008000000000000000000000000000000000000000000000000002ff82,0x41000100004000000000000000000000000000000000000000000280800004⟩) rfl
def r1544 := SW (RNS r1232 (N (RNS r1015 r1016)))
def r1545 := SW (RNS r1541 r3)
def r1546 := RES (SW r1282) (E r1282)
set_option maxRecDepth 8192 in
def r1547 := fixed (REN r1287 r1288) (.lose ⟨0x20000000000000000000000000000000000000000000000028002400220020,0x40801000000000000000000000000000000000000000280000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1548 := fixed (REN (N r1281) r1286) (.lose ⟨0xf80000008000400020000,0x800000000000000000000000000000000000801000004010000000000000⟩) rfl
def r1549 := RNS (SW r1284) (N r1284)
set_option maxRecDepth 8192 in
def r1550 := fixed (RNS (SW r1285) r1290) (.lose ⟨0xe000000000000000000000000000000000000002000100008000400020000000,0x100000000000000000000000000000020004000000000000000000001002⟩) rfl
def r1551 := N r1547
def r1552 := E r1547
def r1553 := E r1548
def r1554 := N r1548
set_option maxRecDepth 8192 in
def r1555 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r535 (E (REN r1195 r1219)) r536)))))))))) (.win ⟨0x800e810480d2815a0000000000000000000001400020001c00080014000a,0x8000011042504000420040ad0000000000000140020000840000000200200010⟩) rfl
def r1556 := N (RES r123 r1504)
def r1557 := SW r1550
def r1558 := N r1550
def r1559 := RN r1551
def r1560 := RE r1553
def r1561 := SW r1559
def r1562 := N r1559
def r1563 := SW (RE r1552)
set_option maxRecDepth 8192 in
def r1564 := fixed (SW (RN (N (RE (E (RE (SW (RE (SW (RE r1534)))))))))) (.win ⟨0x8a808000800080000000000000000000000000000000000000000000a28092,0x400100054000010000400000000000000000000000000000000000a280000000⟩) rfl
set_option maxRecDepth 8192 in
def r1565 := fixed (RES (SW r1292) (E r1292)) (.lose ⟨0x500000000000000000000000000000000000000000000001f000000100008,0x280000000000000000000000000000000000000010020000080210000⟩) rfl
set_option maxRecDepth 8192 in
def r1566 := fixed (RNS (SW r1293) (N r1293)) (.lose ⟨0x80000000000000000000000000000000000000000000000a0009000880080008,0x4400000000000000000000000000000000000000a00000000000000004012⟩) rfl
def r1567 := RES r1298 (E r1295)
def r1568 := SW r1565
def r1569 := E (RN (E (RN r1552)))
def r1570 := SW r1566
def r1571 := N r1566
def r1572 := SW r1567
def r1573 := RE (E (RES r1301 (E r1300)))
set_option maxRecDepth 8192 in
def r1574 := fixed (E (RENS (SW (RES r966 r2)) (E (REN (E (RNS r324 r123)) (N (RENS (E (RNS r92 r610)) r1 r1)))) (E (RES r966 (E r991))))) (.win ⟨0x17001a0000000000000000000000000000000000180000001e0010001f001a,0x80200020800d0000000000000000000000000008002000020020000100200000⟩) rfl
set_option maxRecDepth 8192 in
def r1575 := fixed (E (RNS (N (RNS (SW (RNS (SW (RNS r581 r582)) r3)) (N (RNS (SW (RNS r581 r3)) (N r886))))) r1246)) (.win ⟨0x10021c02000204020002000200020000000200010000800040000003c001c002,0xc400200002000800020000000004000300040000000000000000200400001004⟩) rfl
set_option maxRecDepth 8192 in
def r1576 := fixed (RES r1309 r1308) (.lose ⟨0x21001100090005000000000000000000000000000000000000000000000000,0x40000000000000000280000000000000000000000000000000000000010020⟩) rfl
def r1577 := REN (N r1304) r1311
set_option maxRecDepth 8192 in
def r1578 := fixed (REN r1310 r1313) (.lose ⟨0x500048004400420000,0x800000000000000000000000000000000000005000000000000000800020⟩) rfl
def r1579 := E r1576
def r1580 := SW r1576
set_option maxRecDepth 8192 in
def r1581 := fixed (E (RNS r1504 r325)) (.win ⟨0x20002000200020000000000000000000000000000000000000003fc000002,0x4000100000000000000000000000000000000040400000204⟩) rfl
set_option maxRecDepth 8192 in
def r1582 := fixed (N (RNS (SW r1305) (N r1305))) (.win ⟨0x4000400040004000000000000000000000000000000000000000001f000,0x400000000000000080002000000000000000000000000000000000010020000⟩) rfl
def r1583 := E r1577
def r1584 := N r1578
def r1585 := E r1578
set_option maxRecDepth 8192 in
def r1586 := fixed (RS (N (RNS r1455 (N (RNS r3 r1169))))) (.lose ⟨0xf000000000000000000000000000000000000015501380017000e0007000a000,0x800000000000000000000000000001550000020080a0001080080010802⟩) rfl
def r1587 := RN r1582
def r1588 := RN r1584
def r1589 := E (RS r1579)
def r1590 := SW r1586
def r1591 := E r1587
def r1592 := SW (RES r892 r1487)
set_option maxRecDepth 8192 in
def r1593 := fixed (N (REN (N (REN r985 (N (RES (E (RES (SW (RES r797 r2)) (E (RES r797 (E (RE r653)))))) r2)))) (N (REN (N (RE (E (RES (SW (RES r797 (E (RE (N (RE r349)))))) r26)))) r325)))) (.win ⟨0x5ab049f00ca00ab0000,0x800000000000000000000000000000000000000005ab00000800820081040054⟩) rfl
def r1594 := N r1587
def r1595 := N r1588
def r1596 := REN r1321 r1322
set_option maxRecDepth 8192 in
def r1597 := fixed (RNS r1323 r1324) (.lose ⟨0x8000000000000000000000000000000000000000001400120011001080000000,0x400000000000000000000000000000000014000000000000002000084002⟩) rfl
set_option maxRecDepth 8192 in
def r1598 := fixed (RES r1325 r1326) (.lose ⟨0x50000000000000000000000000000000000000000003c0000002000100008,0x280000000000000000000000000000000000400400002004000010000⟩) rfl
def r1599 := REN r1331 r1332
def r1600 := E r1596
def r1601 := SW r1597
set_option maxRecDepth 8192 in
def r1602 := fixed (E (RNS (N (RNS (SW (RNS r858 r3)) (N (RNS r858 r857)))) r1246)) (.win ⟨0x10021002100200020002000200020000000200010000800040000003c0010002,0x8000000020000800000000000004000300040000000000000000200400001004⟩) rfl
def r1603 := SW r1598
def r1604 := E r1598
def r1605 := N r1599
def r1606 := E r1599
def r1607 := N (RN r1595)
def r1608 := N (RN r1607)
set_option maxRecDepth 8192 in
def r1609 := fixed (REN r1339 r1340) (.lose ⟨0x780000000000000000000000000000000000000000000001400120010,0x800800004000000000000000000000000000000000000014000000000020⟩) rfl
def r1610 := RNS (SW r1336) (N r1336)
def r1611 := RES (SW r1334) r1338
def r1612 := N r1609
set_option maxRecDepth 8192 in
def r1613 := fixed (E (RNS (N (RNS (SW (RNS r1045 r3)) (N (RNS r1045 (N r1029))))) r931)) (.win ⟨0x3e021002000200020002000200000000000000000000000000000003f0011002,0xc000210008000000000000040001000000000000000000000000100400000204⟩) rfl
def r1614 := SW (RENS r1381 r977 r978)
set_option maxRecDepth 8192 in
def r1615 := fixed (E (REN (N (REN (N (REN (N (REN r835 r23)) (E (REN r1153 (E r876))))) r1)) (E (REN r669 r445)))) (.win ⟨0x200010000000300000002000380000003000100028003c00080026003e,0x2f0040000000080040000800480040000c0040000800440040000200400040⟩) rfl
set_option maxRecDepth 8192 in
def r1616 := fixed (SW (RES (SW (RES (SW r1170) r1172)) (E (RES r2 r1172)))) (.win ⟨0x1c000a000900088008010b80d0015a0000000000000000000000000000000,0xc0020000000100010011042500000420000ad000000000000000000000000000⟩) rfl
def r1617 := RES r1358 r1357
set_option maxRecDepth 8192 in
def r1618 := fixed (REN r1360 r1361) (.lose ⟨0xa000900088000400020000,0x8000000000000000000000000000000000a0000000000100004000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1619 := fixed (REN r1362 r1363) (.lose ⟨0x380000002000100008000400020000,0x800000000000000000000000000800400004004000000000000000000000⟩) rfl
def r1620 := RNS (SW r1356) (N r1356)
def r1621 := E r1617
def r1622 := N r1618
def r1623 := N r1619
def r1624 := E r1619
set_option maxRecDepth 8192 in
def r1625 := fixed (SW (REN r1583 r323)) (.win ⟨0x2f80000000000000000000000000000000000003c00000020001000080004,0x800000144000000000000000000000000000004004000020040000000000000⟩) rfl
def r1626 := SW r1620
def r1627 := RES r1426 r1247
def r1628 := RN r1622
def r1629 := RE r1623
def r1630 := RE r1624
def r1631 := SW r1627
def r1632 := SW r1628
set_option maxRecDepth 8192 in
def r1633 := fixed (N r1628) (.win ⟨0xa000900088000400020001000000010000,0x80000000000000000000000000a0000000000100004000000000000080020000⟩) rfl
def r1634 := SW r1630
def r1635 := E r1630
def r1636 := E (RENS r1331 r1332 r326)
def r1637 := E (RE (N r1629))
def r1638 := N (RNS (SW r1369) (N r1369))
def r1639 := SW (RN r1633)
def r1640 := N (RNS r3 r1633)
set_option maxRecDepth 8192 in
def r1641 := fixed (SW (RNS (SW (RN (N (REN (N (RE r1330)) r263)))) (N (RN (E (RN (N (RES r1330 r2)))))))) (.win ⟨0x8040c040004000000000000000000000000000000000000000000056c05ac040,0x2001000020800020000000000000000000000000000000000056c0000020200c⟩) rfl
def r1642 := SW (REN r1624 r121)
set_option maxRecDepth 8192 in
def r1643 := fixed (SW (RNS r1222 (N (RNS (SW (RN (N (REN r767 r872)))) r1136)))) (.win ⟨0xc000e00000000000000000000000000000000000000000154017a001c001e000,0x1001000010000000000000000000000000000000001540000028000810020000⟩) rfl
def r1644 := SW (RNS (SW (RN (N (REN r386 (E (RE (E (RES r1278 (E r1273))))))))) r440)
def r1645 := RNS (SW (RNS r1121 r931)) r1417
def r1646 := N (REN r1581 r608)
set_option maxRecDepth 8192 in
def r1647 := fixed (RES (SW (RES (SW (RE r823)) (E (RE (N (RE (E (RNS r480 r3)))))))) (N (RNS r1088 (N (RNS (SW (RNS (SW r739) (N r739))) (SW (REN (E (RE (E (REN (N (REN (N (REN (N (RN (SW (RNS r181 r1)))) r400)) r1)) (E (REN r176 (E (REN r254 r400)))))))) r121))))))) (.lose ⟨0xf00b200f5e0000000000000c000000080000000d00048008f80c2000f00c000e,0x1002100007ab000004001000020010000500120002181300100c0300130810⟩) rfl
set_option maxRecDepth 8192 in
def r1648 := fixed (RNS (SW r1397) r1395) (.lose ⟨0xc0000000000000000000000000000000000012940a5200010000800040018000,0x2000000000000000000000000000129420000000052a0001000180022002⟩) rfl
def r1649 := N r1648
def r1650 := RNS r1350 r1449
set_option maxRecDepth 8192 in
def r1651 := fixed (REN r1413 r1414) (.lose ⟨0x140012000100008000400020000,0x800000000000000000000000000001400000020000800000000000000000⟩) rfl
def r1652 := RES r1416 r1415
set_option maxRecDepth 8192 in
def r1653 := fixed (RNS r1418 r1417) (.lose ⟨0xc000000010001000100010001000100000000000000200010000800040000000,0x100000000000000000000000200008000002000400000000000000002002⟩) rfl
set_option maxRecDepth 8192 in
def r1654 := fixed (RNS r1421 (N r1412)) (.lose ⟨0xfc00000000000000000000000000000000000000000000000000080004000000,0x20000000000000000000000000000000000000000000800100000000202⟩) rfl
def r1655 := N r1651
def r1656 := E r1652
def r1657 := N r1653
def r1658 := E r1651
set_option maxRecDepth 8192 in
def r1659 := fixed (E (REN (N r1409) r1419)) (.win ⟨0xc000000080004000200010000800040002,0x1000000000000000000000040010000200100000000000000000000000000⟩) rfl
def r1660 := SW r1654
def r1661 := RE r1659
set_option maxRecDepth 8192 in
def r1662 := fixed (RE (E (RES (SW r1410) (E r1410)))) (.lose ⟨0x4000400040004000400040000000180000000000000000000000000000004,0x800000000000000000080000800200004000000000000000000000050000⟩) rfl
set_option maxRecDepth 8192 in
def r1663 := fixed (RE (E (RES (SW r1411) (E r1411)))) (.lose ⟨0x4000400040004000400040000000100010000000000000000000000000004,0x800000000000000000080001000000020000800000000000000000050000⟩) rfl
def r1664 := SW (RN r1655)
def r1665 := N r1662
def r1666 := E r1662
def r1667 := SW (RN r1660)
set_option maxRecDepth 8192 in
def r1668 := fixed (RES r1429 r1430) (.lose ⟨0x50000000000000000000000000000000000c0000000800040002000100008,0x280000000000000000000000000400100002001000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1669 := fixed (RNS r1432 r1433) (.lose ⟨0x8000000000000000000000000000000000500048000400020001000080000000,0x400000000000000000000000005000000080002000000000000000004002⟩) rfl
def r1670 := SW r1668
def r1671 := E r1668
def r1672 := N (RN (E (RN r1658)))
def r1673 := N r1669
def r1674 := SW r1669
set_option maxRecDepth 8192 in
def r1675 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r535 (N (REN (N (REN (N (RN (SW (RNS (SW (RN (N (REN r542 r653)))) r566)))) (E (RN (E (RN (N (RENS r89 r95 r1066)))))))) r1181)) r536)))))))))))))))))) (.win ⟨0x32801a8016800e80048002810080d2815a00000000000000000000017c0036,0x80400020402040104000410042504000420040ad000000000000017c02000080⟩) rfl
set_option maxRecDepth 8192 in
def r1676 := fixed (RNS (SW r1438) (N r1438)) (.lose ⟨0xd000400050004000400040004000000000000000000000000000000000000000,0x2000080000000800000000008000200000000000000000000000000000005002⟩) rfl
def r1677 := SW r1676
def r1678 := SW (RES r1581 r902)
set_option maxRecDepth 8192 in
def r1679 := fixed (N (RN (N (REN (N (REN (N r1272) r909)) (E (REN r1 (E r1272))))))) (.win ⟨0x55a046900018000400060003000000010000,0x80000000000000000000000055a0000088002360000000080004000080020000⟩) rfl
set_option maxRecDepth 8192 in
def r1680 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r535 (E (REN r1195 r1459)) r536)))))))))))))))))) (.win ⟨0x14801e8004800e8000800e810480d2815a0000000000000000000001500068,0x80000020400040104000411042504000420040ad000000000000015002080080⟩) rfl
def r1681 := E (RNS r1582 r931)
set_option maxRecDepth 8192 in
def r1682 := fixed (N (RN (N (REN (N (REN (N (REN r908 r1009)) r918)) (E (REN r1 (E (REN (N (REN r662 r515)) (E (REN r662 (E (REN r486 r487)))))))))))) (.win ⟨0x55bf46bb401f000f00060003000000010000,0x80000000000000000000000055bf000008008360a01080088004000080020000⟩) rfl
set_option maxRecDepth 8192 in
def r1683 := fixed (N (REN (E (RNS (N (RNS (SW (RNS r1056 r3)) (N (RNS r1056 r929)))) r931)) r929)) (.win ⟨0x2004000400040004000400000000000000000000000000000007e002a005fc04,0xc600100000000000000800020000000000000000000000002008000004080000⟩) rfl
set_option maxRecDepth 8192 in
def r1684 := fixed (RES (E (RES r1071 (E (RES r452 (E (RES (SW (RES r105 r253)) (E (RES r181 r490)))))))) (E (RES (SW (RES (E (RENS (E r503) r125 (E (RES (SW (RES r103 r2)) r490)))) (N (RS r66)))) (E (RES r327 (SW (REN (E (REN (N (REN (N (REN r492 (E r475))) r1)) (E (REN (N (REN r492 (N (RENS r27 r1 r2)))) r327)))) r121))))))) (.lose ⟨0x1f003dc01f001f78141000000000000000000000000000000000100018001e,0x204040002008000021ac0a0800000000000000000000000010002800270020⟩) rfl
set_option maxRecDepth 8192 in
def r1685 := fixed (SW (RNS r1664 (N (RN (E (RN r580)))))) (.win ⟨0x8000c000000000000000000000000000015001680014000a0005000280014000,0x200100002000000000000000000001500000028000a000100008000400000000⟩) rfl
set_option maxRecDepth 8192 in
def r1686 := fixed (E (REN (N (REN (N (REN (N (REN r380 r7)) r965)) r1)) (E (REN (N (REN (N (REN r380 r23)) r965)) r1451)))) (.win ⟨0x700000004000200000006000000040000000600070007c0058007e007a,0x3d0080000800800000001000800010008000200090008c0080008200800080⟩) rfl
def r1687 := N (RNS r1664 (N (RN r599)))
set_option maxRecDepth 8192 in
def r1688 := fixed (N (RNS r1473 (N (RN (E (REN r1189 r909)))))) (.win ⟨0x2ad7a35e800f8007800300018000,0x400000000000000000000000000000002ad78000440051b04008400440020000⟩) rfl
set_option maxRecDepth 8192 in
def r1689 := fixed (N (RNS r1473 (N (RN (E (REN (N (REN r908 r712)) r918)))))) (.win ⟨0x2ad7a35ea00f8007800300018000,0x400000000000000000000000000000002ad78000040041b05008400440020000⟩) rfl
set_option maxRecDepth 8192 in
def r1690 := fixed (SW (RN (N (REN (N (REN (N (REN r921 r1009)) r919)) (E (REN r1193 r919)))))) (.win ⟨0x80000000000000000000000000000000295fa51f800f8007800300028000,0x40010000400000000000000000000000295f8000402052904008400040040000⟩) rfl
def r1691 := RS (E (RS (SW (RENS (SW r1177) (N (RNS (SW r1130) (N r1130))) r1183))))
def r1692 := N (RN (E (RN r1688)))
def r1693 := RES r3 (E (RS (SW (RNS r1638 r931))))
set_option maxRecDepth 8192 in
def r1694 := fixed (RENS (SW (RE (E (REN (N (REN (N (REN (E (RNS (N (RNS (SW (RNS r52 r3)) (N (RNS r52 r23)))) r25)) r23)) (E (REN (SW (RE (SW (RE (E (RN (N (RN r267)))))))) (N (RES r181 r1)))))) r291)))) (N (RENS (N r1141) (E r1141) (SW (RENS (SW (RE r314)) r1152 r28)))) r314) (.lose ⟨0xe45554000000000000000000000000000068000400420027e0728029705c005e,0x80002aaa000000000000000000002800900018008020180088100400820400⟩) rfl
set_option maxRecDepth 8192 in
def r1695 := fixed (N (REN (E (RNS (N (RNS (SW (RNS r1139 r3)) (N (RNS r1139 r929)))) r931)) r929)) (.win ⟨0x2004000400040004000400000000000000000000000000000007e002a005fc04,0xc200100000000000000800020000000000000000000000002008000004080000⟩) rfl
def r1696 := E (REN r1236 (E (REN r1339 (E (REN r326 r998)))))
def r1697 := N (RNS (SW (RNS r1229 r3)) (N (RNS r1229 (N r1227))))
set_option maxRecDepth 8192 in
def r1698 := fixed (E (REN r1504 (E (RN (N (RNS (SW (RNS (SW (RNS r416 r25)) (N (RNS r416 (SW (REN r3 r121)))))) r929)))))) (.win ⟨0x7c0034007f802,0xa401000000000000000000000000000000000000000000004008000018080000⟩) rfl
def r1699 := SW (RNS (SW (RNS r1161 (SW (REN r1020 r1146)))) r1082)
set_option maxRecDepth 8192 in
def r1700 := fixed (N (RNS r1664 (N (RN (E (REN (N r577) r580)))))) (.win ⟨0x2a002d000280014000a00050002800100018000,0x4000000000000000000002a00000050001400020001000080000000040020000⟩) rfl
set_option maxRecDepth 8192 in
def r1701 := fixed (SW (RES (SW (RES (E (RENS r401 r377 (SW (REN (E (REN r24 (E (RN r401)))) r1244)))) (SW (REN (E (REN (E (REN r324 (E (RN (N (RNS r358 r23)))))) (E (REN r176 (E (REN r401 r377)))))) r608)))) r1081)) (.win ⟨0x7800780078007ff0000000000000600000004000000040007000000060002,0x80080008000801080003d0800002000800010008000200090008000180080000⟩) rfl
set_option maxRecDepth 8192 in
def r1702 := fixed (RES r1312 (E (RES r813 (E (RS (E (RS (E (RS (E (RS (SW (REN r512 (SW (RN (SW (RN (N (REN r733 (E (REN r237 (E (RN (N (RNS (N (RS (N (RNS (SW (RN (N (REN r461 (E (REN (N (REN (E (RNS r386 r1)) r329)) (E (REN r26 (E (REN (N (RE (E (RES r123 r54)))) r209)))))))))) r516)))) r142))))))))))))))))))))))))) (.lose ⟨0x2001d001c00170013021501af02b70000015501380117000e000700020007000,0x8800000208020022084a080008400815f8000000082200090800800048018000⟩) rfl
set_option maxRecDepth 8192 in
def r1703 := fixed (RNS (SW r1467) (N r1467)) (.lose ⟨0xfe00000000000000000000000000000000000000000000000000000002000000,0x10000000000000000000000000000000000000000000000020004000102⟩) rfl
set_option maxRecDepth 8192 in
def r1704 := fixed (RN (N (RNS (SW r1468) (N r1468)))) (.lose ⟨0x8000800080008000800000000000000000100008000400020000001e0000000,0x800000000000100004000000000100020000000000000000100200000802⟩) rfl
def r1705 := N r1704
set_option maxRecDepth 8192 in
def r1706 := fixed (N (RENS r1236 r1275 r1276)) (.win ⟨0x40000000000000000000000000000000000000000002d002480260005800e,0x4009000200000000000000000000000000000000002d00000000004040000010⟩) rfl
def r1707 := E (REN r1 r1706)
def r1708 := SW (RNS r1527 (N (RN (E r1270))))
def r1709 := RES (SW r1474) (E r1474)
def r1710 := E (RNS r1582 r1246)
def r1711 := REN r1478 (E r1477)
def r1712 := E r1711
def r1713 := SW (REN r1680 r1034)
def r1714 := SW (RE (E (REN r1311 (N (REN r1574 r1)))))
def r1715 := E (RE (E (REN r1311 (N (RENS r1574 r1 r2)))))
set_option maxRecDepth 8192 in
def r1716 := fixed (E (RES r547 (E (RES r1456 (E (RES r377 (E (RES (SW (RE (E (RN r1153)))) (E (RE (N (REN r1153 r377)))))))))))) (.win ⟨0xe000e000e000a0000000e0000000800040000000c00000008000e0000000e,0x1000000010000700100001001000000002001000020012001000030010⟩) rfl
set_option maxRecDepth 8192 in
def r1717 := fixed (RNS (SW r1480) (N r1480)) (.lose ⟨0x8000000000000000000002800240002000100008000400020001000080000000,0x400000000000028000000400014000200010000000000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1718 := fixed (SW (RNS (SW (RN (N (REN r1361 r1287)))) (N (RN (E r1368))))) (.win ⟨0x8000c000000000000000000000000000000000000055004c8044400600054000,0x2001000020000000000000000000000000000055000000000080002020080002⟩) rfl
set_option maxRecDepth 8192 in
def r1719 := fixed (SW (RN (N (REN r1521 (E (RE (E (RES r1246 (E (RE r732)))))))))) (.win ⟨0x14801000100010000000000000000000000000000000000000029502568034,0x4003000240000020000800000000000000000000000000000295000004000102⟩) rfl
def r1720 := E (REN r1612 (E (REN r326 r1340)))
def r1721 := E (RES (SW r1483) (E r1483))
set_option maxRecDepth 8192 in
def r1722 := fixed (N (RNS r185 (N (RNS r1545 (N (RNS r185 r1392)))))) (.win ⟨0x4000000000000000000000000000000000000000000000000015ffd68001e000,0x100020000000000000000000000000000000000000000015e0400028002a0000⟩) rfl
def r1723 := SW (RNS (SW (RNS r1161 (SW (REN r1247 r1146)))) r1082)
set_option maxRecDepth 8192 in
def r1724 := fixed (N (RNS r185 (N (RNS r1349 (N (RNS r1346 r1392)))))) (.win ⟨0x4000000000000000000000000000000000000000000000000016bfda8001e000,0x100020000000000000000000000000000000000000000016a0600020002e0000⟩) rfl
def r1725 := E (RENS r1245 r942 r1528)
set_option maxRecDepth 8192 in
def r1726 := fixed (E (RES r181 (E (RES r1388 (SW (RENS (E (RENS r555 (E r590) r1445)) r608 r609)))))) (.win ⟨0xe000e000afc0e000e000e000e000a0000000c0000000c00040008000c0002,0x10001004000010020000100000001000050010000600100002001200120000⟩) rfl
def r1727 := E (REN (N r1488) (E r1488))
set_option maxRecDepth 8192 in
def r1728 := fixed (SW (RES (SW (RES (E (RENS r56 r181 (SW (REN r197 r1503)))) (SW (REN r770 r929)))) r1081)) (.win ⟨0x7800280078002ff8000000000000000000000000000000006000000060002,0x8008000000080080000150400000000000000000000000020008000300080000⟩) rfl
set_option maxRecDepth 8192 in
def r1729 := fixed (E (RES r1454 (E (RES r1234 (E (RE (E (REN r956 (E (REN r652 (E (REN r609 (E (RN (N (RNS r466 r121)))))))))))))))) (.win ⟨0x52006a000000600020004000600000006000000040000000600000007c002a,0x80008000750080001000900080001000800010008000200080000c00820000⟩) rfl
def r1730 := SW (RNS r1494 (N (RNS (SW (RN (N (REN (E (REN r1 r656)) r349)))) (N r1319))))
def r1731 := E (RENS r778 r333 r1716)
set_option maxRecDepth 8192 in
def r1732 := fixed (N (RN (N (RNS r1504 (N (RN (N (REN (N (RN (N (RNS (SW r1108) (N r1108))))) r929)))))))) (.win ⟨0x100008000400020000001e00040014801fe000801800000010000,0x8000000100020000000000000000100200000802020200007102040040020000⟩) rfl
def r1733 := N (RN (N (RNS (SW (RNS r1418 r25)) r1657)))
set_option maxRecDepth 8192 in
def r1734 := fixed (SW (RENS r1197 r1432 (E (RES (SW (RES (SW (RES r906 r817)) r2)) r1235)))) (.win ⟨0x2c0028002c000c006c0028003800280000028002400020001005080484004,0x2000000420040006200820002000000400294000004000100050000000800020⟩) rfl
set_option maxRecDepth 8192 in
def r1735 := fixed (RES r3 (E (RS (SW (RNS r1638 (N (RN (N (REN (N (REN (N r572) (E r572))) r1360))))))))) (.lose ⟨0x4001600000006000000000000000000000000000000be009000a80014000a004,0x100200001000800010000000000000000000000a200000001014000600050008⟩) rfl
set_option maxRecDepth 8192 in
def r1736 := fixed (RES (SW (RES r1325 r1070)) r1604) (.lose ⟨0xb00050000000000000000000000000000000000380000003c001000280014,0x28000000000000000000000000008004000040040000200410000⟩) rfl
set_option maxRecDepth 8192 in
def r1737 := fixed (E (RS (E (RES (SW (RES (E (RS r710)) (E (RES r1289 (E (RES r27 r1095)))))) (E (RES r2 (E (RES r1376 r1182)))))))) (.win ⟨0x6000f000e800b010f80d6015b800000000000000000000000000000000002,0x800100010011042500000420000adc0000000000000000000000000020004⟩) rfl
def r1738 := SW (RNS (SW (RNS r1238 (SW (REN (SW (RE (SW (RE (SW (RE r1466)))))) r1199)))) r1082)
set_option maxRecDepth 8192 in
def r1739 := fixed (RNS r1503 r1504) (.lose ⟨0xff00000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000102⟩) rfl
def r1740 := RES r1506 r1505
set_option maxRecDepth 8192 in
def r1741 := fixed (REN r1507 r1508) (.lose ⟨0x10000800040002000100008000400020000,0x800000000000000000000100020000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1742 := fixed (RES (SW (RES (E (RENS r125 r126 (SW (RENS (E (RNS (E r136) (SW (RENS r906 r48 r27)))) (SW (RN r306)) r27)))) r306)) (E (RES (E (RENS r125 r126 (E (RES (SW r995) (E r995))))) (E (RES (SW (RES (E (RNS r327 (SW (RENS r906 r11 r27)))) r2)) (E (RES r612 r1235))))))) (.lose ⟨0x5800f800580010001800d8005000700050000002800240002002100108008,0x4000001040084000400c0010400040000008002a800000400034004200010000⟩) rfl
def r1743 := SW r1739
set_option maxRecDepth 8192 in
def r1744 := fixed (N r1739) (.win ⟨0x1ff00,0x80000000000000000000000000000000000000000000000000000001020000⟩) rfl
set_option maxRecDepth 8192 in
def r1745 := fixed (E r1740) (.win ⟨0x2000200020002000200020002000200000000000000000000000000000002,0x400010000000000000000000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r1746 := fixed (SW r1740) (.win ⟨0x800080008000800080008000800080008000000000000000000000000000,0x8000000000000000000000000000000000010000400000000000000000000000⟩) rfl
def r1747 := N r1741
def r1748 := E r1741
def r1749 := RE r1745
def r1750 := RE r1748
def r1751 := RN (N (RNS (SW r1502) (N r1502)))
set_option maxRecDepth 8192 in
def r1752 := fixed (RN r1744) (.lose ⟨0x1ff000000,0x800000000000000000000000000000000000000000000000010200000082⟩) rfl
def r1753 := RN r1747
def r1754 := N r1751
def r1755 := N r1752
def r1756 := E r1752
set_option maxRecDepth 8192 in
def r1757 := fixed (REN (N r1509) (E r1509)) (.lose ⟨0x80008000800080008000800000000000000000000000000000000000a0008,0x800000000000000000100004000000000000000000000000000a00000000⟩) rfl
set_option maxRecDepth 8192 in
def r1758 := fixed (REN r1514 r1513) (.lose ⟨0x3fc0000020000,0x800000000000000000000000000000000000000000000404000002040000⟩) rfl
set_option maxRecDepth 8192 in
def r1759 := fixed (RNS (SW r1511) (N r1511)) (.lose ⟨0x8000000000000000000000000040002000100008000400020001000080000000,0x400000000000000000400080000000000000000000000000000000004002⟩) rfl
def r1760 := N r1757
def r1761 := E r1758
def r1762 := N r1758
def r1763 := N (RES r1745 r2)
set_option maxRecDepth 8192 in
def r1764 := fixed (E (RES (SW r1512) (E r1512))) (.win ⟨0xa000000000000000000000000000000000400020001000080004000200012,0x500000000000000000000000004000800000000000000000000020000⟩) rfl
def r1765 := N (RN r1755)
def r1766 := N (RN r1761)
set_option maxRecDepth 8192 in
def r1767 := fixed (REN r1520 r1521) (.lose ⟨0x10001000100010000000000000000000000000000000000000001400120010,0x800000000020000800000000000000000000000000000014000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1768 := fixed (RNS (SW r1516) (N r1516)) (.lose ⟨0xc000000010001000100010001000100010000000000000000000000000000000,0x100000000000000000000000000020000800000000000000000000004002⟩) rfl
def r1769 := REN (N r1517) r1522
def r1770 := RES r1525 r1524
def r1771 := N r1767
def r1772 := E r1767
def r1773 := N r1768
def r1774 := E r1769
def r1775 := SW (RE (E (RN r1765)))
def r1776 := RN r1771
def r1777 := SW r1776
set_option maxRecDepth 8192 in
def r1778 := fixed (REN r1533 r1534) (.lose ⟨0x20002000000000000000000000000000000000000000000028002400220020,0x804000100000000000000000000000000000000000280000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1779 := fixed (REN (N r1531) (E r1531)) (.lose ⟨0xfc0000008000400020000,0x800000000000000000000000000000000000401000002010000000000000⟩) rfl
def r1780 := RNS (SW r1532) (N r1532)
def r1781 := N r1778
def r1782 := E r1779
def r1783 := RE r1782
def r1784 := RN r1781
def r1785 := SW r1784
def r1786 := N r1784
def r1787 := N (RES r151 r1744)
def r1788 := RNS r1537 r1538
set_option maxRecDepth 8192 in
def r1789 := fixed (E (RNS r177 r1745)) (.win ⟨0x2000200020002000200020002000200020000000200010000000300000002,0x40003000400000000800400008004⟩) rfl
set_option maxRecDepth 8192 in
def r1790 := fixed (N (RES r193 r1744)) (.win ⟨0x25ff94,0x4a000000000000000000000000000000000000000000000000002500c00000⟩) rfl
def r1791 := N (RE r1789)
def r1792 := E (RN r1790)
def r1793 := SW (RNS r1787 r3)
def r1794 := SW (RNS r1787 r25)
set_option maxRecDepth 8192 in
def r1795 := fixed (RES (SW r1546) (E r1546)) (.lose ⟨0x21001100090005000000000000000000000000000000000000000000000040,0x280000000000000000000000000000000000000410080⟩) rfl
set_option maxRecDepth 8192 in
def r1796 := fixed (REN r1551 r1552) (.lose ⟨0x500048004400420040,0x20800000000000000000000000000000000000005000000000000000000080⟩) rfl
def r1797 := REN r1554 r1553
def r1798 := RNS r1557 r1558
def r1799 := E r1795
def r1800 := N r1796
def r1801 := E r1796
set_option maxRecDepth 8192 in
def r1802 := fixed (E (RNS r1744 r325)) (.win ⟨0x20002000200020000000000000000000000000000000000000003fe000002,0x4000100000000000000000000000000000000020400000104⟩) rfl
def r1803 := E (RNS (N (RNS r1291 (N (RNS r1269 (N (RNS r948 r1058)))))) r1246)
def r1804 := REN r1504 r1591
set_option maxRecDepth 8192 in
def r1805 := fixed (RN (N (RNS (SW r1549) (N r1549)))) (.lose ⟨0x4000400040004000400000000000000000000000000000000000001f0000000,0x800000000000080002000000000000000000000000000000100200000402⟩) rfl
def r1806 := RN r1800
def r1807 := E r1805
def r1808 := RES (SW r1560) (E r1560)
def r1809 := RNS r1561 r1562
def r1810 := N r1809
def r1811 := SW (RE (SW (RE (SW (RE (E (REN (N (REN r1764 (N (RENS r2 r1 r2)))) r125)))))))
def r1812 := E (RES r1572 (E r1567))
def r1813 := E (RENS r778 r1092 r1716)
set_option maxRecDepth 8192 in
def r1814 := fixed (SW (RES (SW (RES r1775 r122)) r253)) (.win ⟨0x38000f0028000000000000000000000000000000000000003fe0000020000,0x8004100000040801400000000000000000000000000000000204000001040000⟩) rfl
set_option maxRecDepth 8192 in
def r1815 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (REN (N (REN r1764 (E (RN (N r172))))) r125)))))))))))))) (.win ⟨0x804840a8204810a809480528000000000000000000000000000000020001008,0x8008001040004010400040004029400000000000000000000000200040080010⟩) rfl
def r1816 := N (REN r1710 (SW (RN (SW r1348))))
set_option maxRecDepth 8192 in
def r1817 := fixed (RES r1580 r1579) (.lose ⟨0x1002100110009000500000000000000000000000000000000000000000000,0x20004000000000000000028000000000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1818 := fixed (REN (N r1577) r1583) (.lose ⟨0x3c0000002000100008000400020000,0x800000000000000000000000000400400002004000000000000000000000⟩) rfl
def r1819 := E r1817
def r1820 := SW r1817
def r1821 := E r1818
def r1822 := N (RENS r282 r1570 r1571)
def r1823 := N (REN r1584 r1585)
def r1824 := N r1818
def r1825 := SW (RE r1821)
set_option maxRecDepth 8192 in
def r1826 := fixed (REN r1594 r1591) (.lose ⟨0x800080008000000000000000000000000000000000000000003e00000020800,0x800010000400000000000000000000000000000000002004000008040000⟩) rfl
def r1827 := E r1826
def r1828 := RS (E (RS (E (RS r1819))))
set_option maxRecDepth 8192 in
def r1829 := fixed (REN (N r1596) r1600) (.lose ⟨0x4000200010000800000078000000400020000,0x800000000000000000040008000000000000000040080000400800000000⟩) rfl
def r1830 := RNS r1601 (N r1597)
def r1831 := RES r1603 r1604
set_option maxRecDepth 8192 in
def r1832 := fixed (REN r1605 r1606) (.lose ⟨0x50000000000000000000000000000000000000000000000000021401120090,0x802800000000000000000000000000000000000000000214040000000000⟩) rfl
def r1833 := N r1829
def r1834 := E r1829
def r1835 := N r1830
def r1836 := N r1832
def r1837 := E r1832
def r1838 := E r1831
def r1839 := RN r1833
def r1840 := SW r1839
def r1841 := SW (RE r1837)
def r1842 := N (RN (SW (RN r1840)))
def r1843 := E (REN r1612 (E r1609))
set_option maxRecDepth 8192 in
def r1844 := fixed (E (RES (SW r1611) (E r1611))) (.win ⟨0x220012000a00000000000000000000000000000000000000000000003c0002,0x40000000000005000000000000000000000000000000000000000400420000⟩) rfl
set_option maxRecDepth 8192 in
def r1845 := fixed (N (RNS (SW r1610) (N r1610))) (.win ⟨0x28002400220020001e000,0x1000000000000000000000000000000000000002800000000000000410020000⟩) rfl
def r1846 := E (RENS r124 r1837 r123)
def r1847 := N (RNS r1484 r1688)
set_option maxRecDepth 8192 in
def r1848 := fixed (SW (RES r1341 (E (RES (SW (RES r806 r1245)) (E (RES r706 (E (RES (SW (RES r285 (N (RS r1307)))) r1076)))))))) (.win ⟨0x200390038802ff038002fc038002800280000002000100000003000000020000,0xc004000001040004028400040200000400034004000000008004000080042000⟩) rfl
set_option maxRecDepth 8192 in
def r1849 := fixed (RES (SW r1617) r1621) (.lose ⟨0x1000100010011000900050000000000000000000000000000000000000000,0x100020000000000002800000000000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r1850 := fixed (REN r1623 r1624) (.lose ⟨0x7000000040002000100008000400020000,0x800000000000000000000010008000080080000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1851 := fixed (RNS r1626 (N r1620)) (.lose ⟨0xfc00000000000000000000000000000000000000000020001000080004000000,0x60000000000000000000000000000000000200040000000000000000202⟩) rfl
def r1852 := N (RES r1745 r930)
def r1853 := E r1849
def r1854 := SW r1849
set_option maxRecDepth 8192 in
def r1855 := fixed (N (REN r1622 (E r1618))) (.win ⟨0x1400120011000080004000200010000,0x8000000000000000000000000000014000000000020000800000000000000000⟩) rfl
def r1856 := E r1850
def r1857 := N r1850
set_option maxRecDepth 8192 in
def r1858 := fixed (E (REN (SW (RES r1528 (E (RE (N (RE r1267)))))) (E (REN r1044 (E (REN r930 (E (RN (N (RNS (SW (RNS (SW (RS r390)) r288)) r323)))))))))) (.win ⟨0x16001a00000000000000000000000000000000001c0004001f8008001fc01a,0x20210020000d0000000000000000000000000004002000008020000040200000⟩) rfl
def r1859 := SW r1851
def r1860 := RN r1855
def r1861 := RE r1856
def r1862 := SW r1860
def r1863 := SW r1861
def r1864 := E (RE r1857)
set_option maxRecDepth 8192 in
def r1865 := fixed (RNS r1632 r1633) (.lose ⟨0x8000000000000000000000000000000000500048004400020001000080000000,0x400000000000000000000000005000000000008000200000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r1866 := fixed (RES r1634 r1635) (.lose ⟨0x50000000000000000000000000000000000e0000000800040002000100008,0x280000000000000000000000000200100001001000000000000010000⟩) rfl
def r1867 := SW r1865
def r1868 := N r1865
def r1869 := SW r1866
set_option maxRecDepth 8192 in
def r1870 := fixed (RENS r933 r934 (E (RE (E (REN (E (REN r1257 (E (REN r1245 (E (RN (N (RNS r660 r608)))))))) (E (REN (N (REN (E (RNS (N (RNS r381 (N (RNS (SW (RNS r124 (N (RS (SW (REN r3 r1)))))) r323)))) r25)) r323)) (E (REN (E (RNS (N (RNS (SW (RNS (SW r277) r3)) (N (RNS (E (RN r147)) (N r277))))) r25)) (N (RENS (E (RNS (N (RNS r26 (N (RS r67)))) r325)) r67 r121))))))))))) (.lose ⟨0x55000000000000000000000000000000000040006000700078007c007f006a,0x8080002a800000000000000000000000004000a0009000880080000100800000⟩) rfl
set_option maxRecDepth 8192 in
def r1871 := fixed (SW (RES r285 (N (RS (SW (RENS r836 r1743 (E (RE (E (REN r207 r402)))))))))) (.win ⟨0x3c0038003dffb500000000000000000000000000000000003000000020000,0xc0040000000c00040005a8000000000000000000000000010004000080040000⟩) rfl
set_option maxRecDepth 8192 in
def r1872 := fixed (RE (E (REN (N (REN r1478 r1)) r1712))) (.lose ⟨0x300010002000300000003000000020000000300018003c00050024c0144,0x3a2840000800480040000800400008004000100048000400410000404010000⟩) rfl
def r1873 := E r1872
def r1874 := N (REN r1710 (SW (RNS (SW (RNS r922 r3)) (N r1348))))
set_option maxRecDepth 8192 in
def r1875 := fixed (RNS (SW (RN (N (REN (N (REN (N (REN r1065 r1011)) r808)) r1287)))) (N (RN (N (REN (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RS r179)) (E (RS (SW (RN r53)))))) r124)))) r610)) r1011)) r808)) r1287))))) (.lose ⟨0x800000000000000000000000000000000000002b802d003b800b000e80020000,0x4000000000000000000000000000002a8000000040400000401000044002⟩) rfl
def r1876 := SW (RN (N (REN r1513 r1698)))
set_option maxRecDepth 8192 in
def r1877 := fixed (N (REN (N (RN r1664)) (E (RN (N (RENS (N (RN r1484)) r967 r574)))))) (.win ⟨0x57f05bd001f000f0007000700030000000300010000,0x8000000000000000057f00000a0082e080108008800880008000800400008000⟩) rfl
set_option maxRecDepth 8192 in
def r1878 := fixed (RES (SW r1652) r1656) (.lose ⟨0x1000100010001000100090005000000000000000000000000000000000000,0x800100000000280000000000000000000000000010000⟩) rfl
def r1879 := REN r1655 r1658
def r1880 := RNS r1660 (N r1654)
def r1881 := E r1878
def r1882 := SW r1878
def r1883 := SW r1880
def r1884 := N r1880
def r1885 := RN (N (RNS (SW r1653) r1657))
def r1886 := REN r1665 r1666
def r1887 := REN (N r1663) (E r1663)
set_option maxRecDepth 8192 in
def r1888 := fixed (E (RES (SW r1661) (E r1661))) (.win ⟨0xa000000000000000000000000000003000000020001000080004000200012,0x500000000000000000000010004000080040000000000000000020000⟩) rfl
def r1889 := N r1886
def r1890 := E r1886
def r1891 := SW (RNS r1674 r1673)
def r1892 := RES r917 (SW (REN r1038 r1743))
def r1893 := REN r1888 r24
set_option maxRecDepth 8192 in
def r1894 := fixed (N (RE (N (REN r1581 r1698)))) (.win ⟨0x800080000000000000000000000000000000f8006800ff004000a00090008,0x8000001000040000000000000000000000008010000030100001481100000000⟩) rfl
def r1895 := REN r1888 r144
set_option maxRecDepth 8192 in
def r1896 := fixed (N (RNS r825 (N (RNS (N (RES r827 r324)) (N (RNS r1398 (N (RNS r1184 (N (RNS (SW (RN (N (RE r1173)))) (N (RN (E (REN r1184 r1173)))))))))))))) (.win ⟨0x2d6fb5af001f800,0x400000000000000000000000000000000000000000002d6ac00040005ae0000⟩) rfl
set_option maxRecDepth 8192 in
def r1897 := fixed (E (REN (E (RNS r122 r1246)) r1791)) (.win ⟨0x80008000800080008000800080000000800040000000c0000000e0008000a,0x1000000000000000000000010000c00100000000200100002001000010010⟩) rfl
set_option maxRecDepth 8192 in
def r1898 := fixed (N (RNS r1862 (N (RN (E (REN r826 (E r821))))))) (.win ⟨0x2a002d000a80014000a00050002800100018000,0x4000000000000000000002a00000040001000060001000080000000040020000⟩) rfl
def r1899 := SW (RNS r1718 r1505)
set_option maxRecDepth 8192 in
def r1900 := fixed (E (RES r803 (E (RES r920 (E (RES (SW (RES (SW (RES (SW (RE (E (RN r854)))) (E (RE (N (RE r854)))))) r253)) (E (RES (SW (RES r1168 (E (RE (N (RE r1165)))))) (E (RES r1168 (E (RE (N (REN r1165 (E r1163))))))))))))))) (.win ⟨0xe000a000e000e000a0000000c00040008000c0000000c00040008000c0002,0x100000001000000010000d0010000200120010000200100002001200120000⟩) rfl
def r1901 := SW (RNS r1719 (N (RN (E (RN r1521)))))
set_option maxRecDepth 8192 in
def r1902 := fixed (RES (SW (RES (SW (RES r1486 (SW (REN (E (REN (E (REN r324 (E (RN (N (RNS r810 r23)))))) (E (REN r176 (E (REN (N (RN r676)) (E (RN r810)))))))) r608)))) r1081)) (N (RNS (SW (RNS r122 (N (RNS r37 r84)))) r305))) (.lose ⟨0xf00f000f000f000f7e0000000000000c000000080000000f00040008700ce000,0x100810001002100007a1000004001000020010000100100000d01280110800⟩) rfl
set_option maxRecDepth 8192 in
def r1903 := fixed (E (REN r1147 (E (REN (N (RE (E (RES r445 (SW (RE r1615)))))) (E (RE (E (RES r445 (SW (REN r1615 r1)))))))))) (.win ⟨0x200010000000300000002000380000003000100028003c000a8027403ee,0x2f7040000000080040000800480040000c00400008004400428000004000400⟩) rfl
def r1904 := RE r1903
def r1905 := E (REN r1247 r1852)
def r1906 := SW (REN r1246 r1855)
set_option maxRecDepth 8192 in
def r1907 := fixed (N (RENS (N (RN (N (RNS (SW r1645) (N r1645))))) r929 r930)) (.win ⟨0x900090009000100000000000000200010000800040000003c00080029001fc00,0x200000100006000080000020004000000000000000020040000100404000000⟩) rfl
def r1908 := RNS (SW r1703) (N r1703)
def r1909 := REN r1705 (E r1704)
def r1910 := E r1909
set_option maxRecDepth 8192 in
def r1911 := fixed (N (RENS (E (RNS (N (RNS (SW (RNS (SW (RNS (SW (RNS r1143 r123)) (N (RNS r1143 (N r1142))))) r3)) (N r1491))) r931)) r929 r930)) (.win ⟨0xa004200420040004000400000000000000000000000000000007e002a005fc04,0x600400040001000000800020000000000000000000000002008000004080000⟩) rfl
def r1912 := SW (RNS (N (RENS r145 r151 (SW (REN (SW (RE (SW (RE r1680)))) r301)))) r1713)
def r1913 := SW (RN (N (REN r1513 (E r1804))))
def r1914 := N (RNS (SW (RN (N r1804))) (N r1518))
set_option maxRecDepth 8192 in
def r1915 := fixed (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r842 r123)) (N (RNS r842 (N (RNS r454 r134)))))) r679)) r1244)))))) (.win ⟨0xa800080000000000000000000000000000000000000000000007e002a007fc02,0x201500004000000000000000000000000000000000000002008000004080000⟩) rfl
def r1916 := SW (RE (E (REN r1782 r1623)))
def r1917 := SW (REN (SW (RE (SW (RE r1815)))) r1584)
set_option maxRecDepth 8192 in
def r1918 := fixed (N (RNS (SW (RNS r1479 (N (RN (E r1319))))) (N (RNS r1479 (N (RN r1585)))))) (.win ⟨0x2a80264022002340028001c000,0x20000000000000000000000000000000002a8000000000002040001420020000⟩) rfl
set_option maxRecDepth 8192 in
def r1919 := fixed (RE (E (RES r1714 r1715))) (.lose ⟨0x354000000000000000000000000000000000300000003c0020003e0035802e4,0x40081aa00000000000000000000000001000400004004000020040800050400⟩) rfl
def r1920 := N r1919
def r1921 := RS (SW (RENS r1187 r1685 r1700))
set_option maxRecDepth 8192 in
def r1922 := fixed (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r911 r123)) (N (RNS r911 (SW (RENS r149 r121 r122)))))) r679)) r1244)))))) (.win ⟨0xa000000000000000000000000000000000000000000000000007e002a007fc02,0x201500000000000000000000000000000000000000000002008000004080000⟩) rfl
set_option maxRecDepth 8192 in
def r1923 := fixed (E (REN r1836 (E (REN r124 r1606)))) (.win ⟨0x4000400000000000000000000000000000000000000000850044802440146,0xa1000800020000000000000000000000000000000008501000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1924 := fixed (RNS r1664 r1747) (.lose ⟨0x800000000000000000000000000000a000d000280014000a0005000280010000,0x4000000000000000000000a0010001000040000000000000000000004002⟩) rfl
def r1925 := SW r1924
def r1926 := N r1924
def r1927 := N (RNS (SW r1717) (N r1717))
set_option maxRecDepth 8192 in
def r1928 := fixed (E (REN r1508 (E (RE (E r1870))))) (.win ⟨0x40006000700078007c007f006b4055a,0x2ad00000000000000000000000004000a000900088008000010080400000800⟩) rfl
def r1929 := E (RE r1928)
def r1930 := SW (RE (E (REN r1928 r125)))
set_option maxRecDepth 8192 in
def r1931 := fixed (RES (SW (RE (E (REN r1928 r27)))) r328) (.lose ⟨0x2ad5000000000000000000000000000000002000300038003c003e083f8435a2,0x4000156a80000000000000000000000020005000480044004008009040210000⟩) rfl
def r1932 := SW r1931
def r1933 := E r1931
def r1934 := N (REN (E (RNS (N (RNS r1291 (N (RNS r1269 r1496)))) r1246)) r1496)
set_option maxRecDepth 8192 in
def r1935 := fixed (RES r1930 r613) (.lose ⟨0x2ad5000000000000000000000000000000002000300038003c103e083f8435a2,0x4000156a80000000000000000000000020005000480044104020008040210000⟩) rfl
def r1936 := SW r1935
def r1937 := E r1935
set_option maxRecDepth 8192 in
def r1938 := fixed (REN (N (REN (N (REN (N r1299) r121)) (E (REN r1080 (E r1299))))) (E (REN (SW (RE (E (REN r1257 r1436)))) (E (REN r1080 (E (REN (SW (RES (SW (RES (SW (RE (E (RN r300)))) (E (RE (N (RE r300)))))) r253)) (E (REN (N (RN (SW (RN (N (RES r2 r190)))))) (E (RN (N (RNS (SW r216) (N r216)))))))))))))) (.lose ⟨0x2000300000003c003e002d003f803b802a,0xc015800000000000000000000020005000400004004200410040804000004040⟩) rfl
set_option maxRecDepth 8192 in
def r1939 := fixed (E (RE (E r1938))) (.win ⟨0x1000180000001e001f0016801fc01dc015a,0xad000000000000000000000100028002000020021002080204020000020200⟩) rfl
def r1940 := E (RNS (N (RNS (SW (RNS (SW r1650) r3)) (N (RNS (SW (RNS r1350 r3)) (N r1650))))) r1246)
def r1941 := SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW (RE (SW (RE r1675)))) r584)))) (SW (REN r1675 r1199)))) r1082)
def r1942 := N (REN r1889 r1564)
def r1943 := SW (RENS r1746 r1375 r1378)
def r1944 := SW (RENS (SW r1709) r1383 (E r1709))
set_option maxRecDepth 8192 in
def r1945 := fixed (SW (RNS (SW (RNS r1601 (N (RNS r779 r1324)))) (N (RNS r1601 (N (RNS r1118 r1324)))))) (.win ⟨0x4000f00000000000000000000000000000000000000000168012400320029000,0x801000008000000000000000000000000000000001680000020000800040000⟩) rfl
def r1946 := SW (REN r1428 (N (REN (N (REN r482 r1706)) r1707)))
def r1947 := N (RNS r874 r1943)
set_option maxRecDepth 8192 in
def r1948 := fixed (SW (REN r1 (SW (RN (N (RENS r1792 r419 (N (RNS (SW (RNS r785 r123)) (N (RNS r386 (SW (RENS r25 r1383 (E (RES r28 (E (RS (SW (RNS (SW r1208) (N r1208))))))))))))))))))) (.win ⟨0x1400f78095000480000001800000000000000000000000000025ff95a9017880,0x40000160404800004002000040000000000000000000257ac00000004a0000⟩) rfl
def r1949 := SW (RES (SW r1736) (E r1736))
set_option maxRecDepth 8192 in
def r1950 := fixed (N (RN (SW (RNS r1000 (N (RNS r1077 (SW (RENS (SW r1691) r1333 (E r1691))))))))) (.win ⟨0x4001e001000160000000400040004000400040004001400000afe08bc01fe00,0x81000000210020000100000000000000000000001000200aaa00001001060000⟩) rfl
set_option maxRecDepth 8192 in
def r1951 := fixed (SW (RNS (N (RENS (E (REN r1733 (E (RN (N (RNS (SW r1495) (N r1495))))))) r323 r324)) r3)) (.win ⟨0x2000a000a000200000000000000400020001000080000007800300072002f800,0x401000100004000100000040008000000000000000040080000200808000000⟩) rfl
set_option maxRecDepth 8192 in
def r1952 := fixed (RNS r1743 r1744) (.lose ⟨0xff80000000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000000000000000082⟩) rfl
set_option maxRecDepth 8192 in
def r1953 := fixed (RES r1746 r1745) (.lose ⟨0x1000100010001000100010001000100010000000000000000000000000000,0x20000800000000000000000010000⟩) rfl
def r1954 := SW r1952
def r1955 := N r1952
set_option maxRecDepth 8192 in
def r1956 := fixed (E r1953) (.win ⟨0x2000200020002000200020002000200020000000000000000000000000002,0x40001000000000000000000020000⟩) rfl
def r1957 := SW r1953
def r1958 := RE r1956
def r1959 := RN r1955
def r1960 := N r1958
def r1961 := E r1958
def r1962 := N r1959
def r1963 := E r1959
set_option maxRecDepth 8192 in
def r1964 := fixed (REN (N r1749) (E r1749)) (.lose ⟨0x80008000800080008000800080000000000000000000000000000000a0008,0x800000000000000000000010000400000000000000000000000a00000000⟩) rfl
set_option maxRecDepth 8192 in
def r1965 := fixed (REN r1755 r1756) (.lose ⟨0x3fe0000020000,0x800000000000000000000000000000000000000000000204000001040000⟩) rfl
def r1966 := RNS (SW r1753) (N r1753)
def r1967 := N r1964
def r1968 := E r1964
set_option maxRecDepth 8192 in
def r1969 := fixed (E (RES (SW r1750) (E r1750))) (.win ⟨0xa000000000000000000000000000008000400020001000080004000200012,0x500000000000000000000080010000000000000000000000000020000⟩) rfl
def r1970 := E r1965
def r1971 := N r1965
def r1972 := N (RN r1970)
def r1973 := REN r1760 (E r1757)
set_option maxRecDepth 8192 in
def r1974 := fixed (REN r1762 r1761) (.lose ⟨0x7f800000400020000,0x800000000000000000000000000000000000000008080000040800000000⟩) rfl
def r1975 := RNS (SW r1759) (N r1759)
def r1976 := N r1974
def r1977 := E r1974
def r1978 := E (RNS r56 r1956)
set_option maxRecDepth 8192 in
def r1979 := fixed (E (RS (E (RS (E (RS r1969)))))) (.win ⟨0x4200220012000a000000000000000000000000000008000400020001000082,0x4000400000000000500000000000000000000080010000000000000020004⟩) rfl
set_option maxRecDepth 8192 in
def r1980 := fixed (N (RES r57 r1955)) (.win ⟨0x15ffd0,0x28000000000000000000000000000000000000000000000000001500400022⟩) rfl
set_option maxRecDepth 8192 in
def r1981 := fixed (SW (RE r1977)) (.win ⟨0x280000000000000000000000000000000000000000000000ff00000080004,0x8000000140000000000000000000000000000000000000001010000008100000⟩) rfl
def r1982 := RS r1979
set_option maxRecDepth 8192 in
def r1983 := fixed (E (RE (N (RE r1976)))) (.win ⟨0x3fc00000200010000800040002,0x1000000000000000000000000000000004040000020400000000400020000⟩) rfl
def r1984 := E r1982
set_option maxRecDepth 8192 in
def r1985 := fixed (SW (RES r1978 r2)) (.win ⟨0x2c00200020002000200020002000200020002000200000003000000020000,0xc004000020000000000000000000000000000000000400010004000080040000⟩) rfl
def r1986 := REN r1771 r1772
def r1987 := REN (N r1769) r1774
def r1988 := RES (SW r1770) (E r1770)
def r1989 := RNS (SW r1768) r1773
set_option maxRecDepth 8192 in
def r1990 := fixed (N r1986) (.win ⟨0x20002000000000000000000000000000000000000000280024002200210020,0x8000004000100000000000000000000000000000002800000000000000000000⟩) rfl
def r1991 := RN r1990
def r1992 := SW r1991
def r1993 := N r1991
def r1994 := N (RES r151 r1955)
def r1995 := RNS r1777 (N r1776)
set_option maxRecDepth 8192 in
def r1996 := fixed (SW (RES (E (RNS r144 r1956)) r2)) (.win ⟨0x2c00200020002000200020002000200020002000200000003800000020000,0xc004000020000000000000000000000000000000000400018004000040040000⟩) rfl
set_option maxRecDepth 8192 in
def r1997 := fixed (SW (RE (E (REN r141 (N (RE r1971)))))) (.win ⟨0xa800000000000000000000000000000000000000ff80000080004000e0000,0x8010000540000000000000000000000000000000081000000410000200100000⟩) rfl
set_option maxRecDepth 8192 in
def r1998 := fixed (REN r1781 (E r1778)) (.lose ⟨0x40000000000000000000000000000000000000000000500048004400420040,0x80802000000000000000000000000000000000005000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r1999 := fixed (REN (N r1779) r1782) (.lose ⟨0x1f800000100008000400020000,0x800000000000000000000000000000008020000040200000000000000000⟩) rfl
def r2000 := N r1998
def r2001 := E r1998
def r2002 := E (RNS r1955 r325)
set_option maxRecDepth 8192 in
def r2003 := fixed (N (RNS r298 (N (RNS (SW (RN (N (REN (N (REN r1236 r1275)) r1696)))) (N (RN (E (REN r298 r1706)))))))) (.win ⟨0x15681324013000ac007c0028001c000,0x200000000000000000000000000001568000020000a020100008200420020000⟩) rfl
def r2004 := N r1999
def r2005 := E r1999
def r2006 := RN r2000
set_option maxRecDepth 8192 in
def r2007 := fixed (RN (N (RNS (SW r1780) (N r1780)))) (.lose ⟨0x4000400040004000400040000000000000000000000000000000001f0000000,0x800000000000000008000200000000000000000000000000100200000402⟩) rfl
def r2008 := RE r2005
def r2009 := N r2007
set_option maxRecDepth 8192 in
def r2010 := fixed (RES (SW r1783) (E r1783)) (.lose ⟨0x50000000000000000000000000000000000000000003f0000002000100008,0x280000000000000000000000000000000000100400000804000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2011 := fixed (RNS r1785 r1786) (.lose ⟨0x8000000000000000000000000000000000000000001400120011001080100010,0x8400000000000000000000000000000000014000000000000000000004022⟩) rfl
def r2012 := SW r2010
def r2013 := E r2010
def r2014 := SW r2011
def r2015 := N r2011
def r2016 := N (RN (E (RN r2001)))
set_option maxRecDepth 8192 in
def r2017 := fixed (SW (RES (SW (RES r1775 (E (RE (N (RE r1765)))))) r253)) (.win ⟨0x3800180028000000000000000000000000000000000000003fe0000020000,0x8004000000040001400000000000000000000000000000000204000001040000⟩) rfl
def r2018 := N (REN r1801 r1777)
def r2019 := N (RENS r1801 r1537 r1538)
def r2020 := E (RNS r543 r1979)
set_option maxRecDepth 8192 in
def r2021 := fixed (REN r1800 r1801) (.lose ⟨0xa000900088008400820000,0x8000000000000000000000000000000000a0000000000000000001000040⟩) rfl
set_option maxRecDepth 8192 in
def r2022 := fixed (RNS (SW r1798) (N r1798)) (.lose ⟨0xf800000000000000000000000000000000000000800040002000100008000000,0x40000000000000000000000000000008001000000000000000000000402⟩) rfl
def r2023 := N r2021
def r2024 := E r2021
set_option maxRecDepth 8192 in
def r2025 := fixed (E (REN (N r1797) (E r1797))) (.win ⟨0x7c0000004000200010000800040002,0x1000000000000000000000000000400800002008000000000000000000000⟩) rfl
def r2026 := N r2022
def r2027 := RE r2025
def r2028 := REN r1581 (E (REN r1504 r1807))
def r2029 := RN r2023
def r2030 := E r2027
set_option maxRecDepth 8192 in
def r2031 := fixed (RNS (SW r1806) (N r1806)) (.lose ⟨0x8000000000000000000000000000000000000028002400220021002080000000,0x400000000000000000000000000000280000000000000000004000104002⟩) rfl
def r2032 := REN (N r1805) r1807
set_option maxRecDepth 8192 in
def r2033 := fixed (RES (SW (RES r982 (E (RES r1071 (E (RES r181 (E (RES (SW (RES (SW (RES (SW (RE (E (RN r100)))) (E (RE (N (RE r100)))))) r253)) (SW (RENS (SW (RE (E (REN r141 r240)))) (N (RNS r930 (SW (RENS (SW (RE r290)) (N (RENS r125 r126 (SW (RENS r61 r1152 r59)))) r28)))) r290)))))))))) (E (RES r183 (E (RES (SW (RES (E (RNS r56 r325)) (E (RES r563 (E (RES r183 r382)))))) (SW (RENS r1381 r930 (SW r1694)))))))) (.lose ⟨0x4007a0077e072807d707c007fe45554000000000000600000004000000068002,0x80080200000801000008004000080002aaa00002000800010008000280090000⟩) rfl
set_option maxRecDepth 8192 in
def r2034 := fixed (N (RN (E (RN r2024)))) (.win ⟨0x28002400220021002080004000200010000,0x8000000000000000000000000280000000000000000004000100000400020000⟩) rfl
def r2035 := N r2031
def r2036 := N r2032
set_option maxRecDepth 8192 in
def r2037 := fixed (RES (SW r1808) (E r1808)) (.lose ⟨0x900050000000000000000000000000000000000000000003e000000200010,0x28000000000000000000000000000000000020040000100410000⟩) rfl
set_option maxRecDepth 8192 in
def r2038 := fixed (RNS (SW r1809) r1810) (.lose ⟨0xc000000000000000000000000000000000000000000a00090008800840080000,0x20000000000000000000000000000000000a000000000000000000102006⟩) rfl
def r2039 := SW r2038
set_option maxRecDepth 8192 in
def r2040 := fixed (E (RN (E (RN (N (RENS r1551 r1552 (N (RNS r1570 r1571)))))))) (.win ⟨0x14a012901188108010f800000040002,0x1000000000000000000000000014a00000000000000004210008040080004⟩) rfl
def r2041 := SW (RE (E (REN r1782 r1824)))
def r2042 := N (REN (N (REN r1594 r1503)) r1827)
set_option maxRecDepth 8192 in
def r2043 := fixed (SW (RNS r265 (E (RS (SW (RENS r1746 r784 r1745)))))) (.win ⟨0x4000a0009000000030002000200020002000200020002000200020000002f002,0x801000100000800000008000000000000000000000000000000400290000004⟩) rfl
def r2044 := RES r1820 r1819
def r2045 := E r2044
def r2046 := N (RES r1956 r930)
def r2047 := E (REN (N r1826) r1827)
def r2048 := RES (SW r1828) (E r1828)
set_option maxRecDepth 8192 in
def r2049 := fixed (REN r1833 r1834) (.lose ⟨0x80004000200010000000f00000008000400020000,0x800000000000000800100000000000000000801000008010000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2050 := fixed (REN r1836 r1837) (.lose ⟨0x4280224012200a0,0x50800000000000000000000000000000000000000004280800000000000000⟩) rfl
def r2051 := N r2049
def r2052 := E r2049
set_option maxRecDepth 8192 in
def r2053 := fixed (SW (RNS (SW r1830) r1835)) (.win ⟨0xf00000000000000000000000000000000000000000028002400220021000,0x801000008000000000000000000000000000000000280000000000000040000⟩) rfl
def r2054 := N r2050
def r2055 := E r2050
set_option maxRecDepth 8192 in
def r2056 := fixed (SW (RES (SW r1831) r1838)) (.win ⟨0x108008800480028000000000000000000000000000000000000000001e0000,0x8020000000000000000140000000000000000000000000000000000200200000⟩) rfl
def r2057 := RNS r1840 (N r1839)
def r2058 := SW r2057
def r2059 := N (REN r2051 r1)
def r2060 := SW (RES r2002 r902)
def r2061 := SW (RNS r568 (E (RS (SW (RENS r1746 r910 r1745)))))
def r2062 := RES r1854 r1853
def r2063 := RNS r1859 (N r1851)
def r2064 := E (REN r1857 r1856)
def r2065 := SW r2063
def r2066 := RE r2064
def r2067 := RES r1863 (E r1861)
set_option maxRecDepth 8192 in
def r2068 := fixed (SW (RNS r1862 (N r1860))) (.win ⟨0xc00000000000000000000000000000500048004400020001000080004000,0x2001000020000000000000000000005000000000008000200000000000000000⟩) rfl
def r2069 := E r2067
def r2070 := RES r1869 (E r1866)
def r2071 := N (RNS r1867 r1868)
set_option maxRecDepth 8192 in
def r2072 := fixed (SW (RNS r1822 (N r1875))) (.win ⟨0x8000e0000000000000000000000000000000000000aae09b400ee006c003e000,0x10010000100000000000000000000000000000aaa00001001050000810040000⟩) rfl
def r2073 := SW (RN (N (REN r2001 r1287)))
set_option maxRecDepth 8192 in
def r2074 := fixed (RES (SW (RES (SW (RES r1116 r1744)) (E (RES (SW (RE (E (REN r867 (N (REN r628 r1)))))) (E (RE (E (REN r947 (N (RENS r628 r1 r2)))))))))) (E (RES (SW (RES r1116 (E (RE (N (RE (N (REN (N (REN (E (RNS r92 r123)) r1)) (E (REN r506 r348)))))))))) (E (RES r1234 (E (RE (E (REN r956 (E (REN r652 (E (REN r609 (E (RN (N (RNS r254 r121))))))))))))))))) (.lose ⟨0x3f003fffbd000000000000003000000020001000000030000000300038003e,0x4000c00040005e800000100040000800400000000800400018004800470040⟩) rfl
set_option maxRecDepth 8192 in
def r2075 := fixed (RENS r1416 (SW (RNS (SW (RN (N (REN r1209 (N (REN (E (RENS r26 (E (REN (N (REN r1010 (SW (RN (SW (RNS (SW (RNS (N (RES (E (RE (E (RE (SW (RE (SW (RE r153)))))))) r2)) r3)) r257)))))) (E (REN r1010 (E (REN r391 r755)))))) r25)) r1720)))))) (N (RN (E (RN r1209)))))) r1415) (.lose ⟨0xc0010001000100010009000500001adfcb5b081fc00b8007c003800140008000,0x200000000008001000001adfe000000035a0041020080004200200002000⟩) rfl
def r2076 := REN (N (REN r1705 r929)) r1910
def r2077 := N r2076
def r2078 := SW (RENS r1746 r1484 r1745)
set_option maxRecDepth 8192 in
def r2079 := fixed (E (RS (E (RS (E (RS (E (RES r1888 (E (RE (E (REN r1659 (E (RE (N (RE (N (RE (E (RENS r437 r327 r1603)))))))))))))))))))) (.win ⟨0x94204a2025a016a00000000000000000000000000000c0004000a000f000202,0x1024001c0000000000b5000000000000000000000c00100002001100100200c4⟩) rfl
def r2080 := RS r2079
def r2081 := SW r2080
def r2082 := E r2080
set_option maxRecDepth 8192 in
def r2083 := fixed (RES r1882 r1881) (.lose ⟨0x1000100010001000100010009000500000000000000000000000000000000,0x80010000000028000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2084 := fixed (RNS r1883 r1884) (.lose ⟨0xff00000000000000000000000000000000000000000000000000020001000000,0x8000000000000000000000000000000000000000000200040000000082⟩) rfl
def r2085 := E r2083
def r2086 := SW r2083
set_option maxRecDepth 8192 in
def r2087 := fixed (N (REN (N r1879) (E r1879))) (.win ⟨0x500048000400020001000080004000200010000,0x8000000000000000000005000000080002000000000000000000000000000000⟩) rfl
def r2088 := SW r2084
def r2089 := RN r2087
def r2090 := SW r2089
def r2091 := N r2089
def r2092 := E (RES r2 r2082)
def r2093 := N (RN (SW (RN r2088)))
def r2094 := REN (N r1887) (E r1887)
set_option maxRecDepth 8192 in
def r2095 := fixed (RS (N (RNS (SW (RNS (SW (RNS r1482 (N (RN r1133)))) (N (RNS r1482 r1427)))) (N (RNS r298 (N (RNS (SW (RN (N (REN r1118 r1696)))) r1427))))))) (.lose ⟨0xf000000000000000000000000000000000000055405fa005d003a001f000a000,0x8000000000000000000000000000055400000a000280004080200010802⟩) rfl
def r2096 := SW r2095
def r2097 := E (RNS r543 r2079)
def r2098 := SW (RN (N (REN r1756 r1915)))
set_option maxRecDepth 8192 in
def r2099 := fixed (RE (E (RENS r1714 (E (RE (N (RE (E (RENS (SW (RES (E (RENS r346 r347 (SW (REN (E (REN r24 (E (RN r346)))) r323)))) (SW (REN r1311 r121)))) r327 r1603)))))) r1715))) (.lose ⟨0x37e000000000000000000000000000002000300008003c0020003f0035803f4,0x40081ab00000000000000000000020005000400004004000030040800010400⟩) rfl
set_option maxRecDepth 8192 in
def r2100 := fixed (REN (E (RENS r26 (N (RENS (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RS (N r469))) r127)) r326)))) r931)) r1041)) (E (REN r585 r1041)) (N (RNS (SW (RN (N (REN r1264 (E (RE (E (RES r931 (E (RES (SW r588) (E r588))))))))))) r1540)))) r25)) r1781) (.lose ⟨0x400040000000000000000000000000000000005af04bd00ea002f00380024,0x108008000200000000000000000000000005ab000008008300800000008040⟩) rfl
set_option maxRecDepth 8192 in
def r2101 := fixed (SW (RN (SW (RNS (SW (RNS r1723 (E (RS r1455)))) (N (RNS r1723 (N (RNS r439 (N (RNS r901 (SW (REN r1247 r1034)))))))))))) (.win ⟨0x7e00fe002e0006000e0002000200020002000200020000000000000afe0b7a00,0x10101004100010011000100000000000000000004000100000afe0000140104⟩) rfl
def r2102 := SW (RENS r932 (SW (RNS r1862 (N (RN (E (RN r545)))))) r1898)
def r2103 := SW (RN (N (REN r1756 r1922)))
set_option maxRecDepth 8192 in
def r2104 := fixed (N (RNS r1345 (SW (RENS r3 (N (RENS r385 r386 (SW (RENS (SW r1735) r1383 (E r1735))))) r3)))) (.win ⟨0x14015e0054001600000006000000000000000000000000000005fe04b405ea00,0x10200008100200001000800010000000000000000000005aa000000010a0002⟩) rfl
def r2105 := REN r1802 r1922
def r2106 := N r2105
def r2107 := N (RE r2106)
def r2108 := E (REN (SW (RE r1568)) r2052)
def r2109 := SW (REN r1 (N (RENS r187 r185 r2104)))
set_option maxRecDepth 8192 in
def r2110 := fixed (REN r1955 (E (RN (N (RNS (SW (RNS (SW (RNS r557 r25)) (N (RNS r557 (SW (REN r28 r608)))))) r1503))))) (.lose ⟨0x3e001a003ff00,0x5080800000000000000000000000000000000000000000002004000009040000⟩) rfl
def r2111 := E r2110
set_option maxRecDepth 8192 in
def r2112 := fixed (SW (RNS (SW (RN (N (RENS r28 r57 (SW (REN r1 (N (RENS r90 r25 (SW (REN r1 r2101)))))))))) r327)) (.win ⟨0x81f8d7f814b800180038000800080008000800080008000000000002abfb7de8,0x500042b040a04004400040000000000000000001000040002abfc00040004⟩) rfl
def r2113 := SW (RNS r2112 r3)
set_option maxRecDepth 8192 in
def r2114 := fixed (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW (REN r12 r2101)))) r3)))))) r327)) (.win ⟨0x81f8d7f814b800180038000800080008000800080008000000000002abfb7de8,0x5000423040a04004400040000000000000000001000040002abfc00040004⟩) rfl
def r2115 := SW (RNS r2114 r3)
def r2116 := E (RENS r56 r3 (SW (RENS (E (RENS r1764 r50 r1929)) r48 r49)))
set_option maxRecDepth 8192 in
def r2117 := fixed (RENS r1084 (SW (RNS r1847 (N (RNS (SW (RN (N (REN (E (RN (N (RENS r900 (SW (RNS r671 r3)) r1008)))) (E (REN r1189 (E (REN r26 r1040)))))))) (N (RN (E (REN (N (RN (SW (RN (SW (RN (N (REN r889 r653)))))))) (E (RN (N (RENS r900 r1009 r1008)))))))))))) r1085) (.lose ⟨0xe00140012000000360014001c00140000ab5e8d7a003e001e000c000e0014000,0x21002000310040000100000020ab5e0001100146c10021001100100021000⟩) rfl
def r2118 := RS (SW (RENS r1416 r2068 r1415))
def r2119 := E (RS (SW (RNS (SW (RNS r1867 r1640)) (N (RNS r3 r1868)))))
def r2120 := RNS (SW r1908) (N r1908)
set_option maxRecDepth 8192 in
def r2121 := fixed (RES (SW (RES r982 (E (RES r1071 (SW (RENS r1381 r930 (E (RES r269 (SW (REN r1122 r121)))))))))) (SW (RENS (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (N (REN (N (RN (SW (RNS r464 (N (RN r201)))))) (E (RN (N (RNS r122 r464)))))) r709)))) (E (RE (N r725))))) r1394)) (E (RES (N (RE r437)) r1394)))) r1844)) r608 r609))) (.lose ⟨0x700077e07c007c0074007c0055e0000000000000000000000000000060000,0x80200000801000008000002080002a9000000000000000000000200090000⟩) rfl
set_option maxRecDepth 8192 in
def r2122 := fixed (RNS r1738 (SW (RENS (E (RES r2 (E (RES r1616 (E (RES r1312 (E (RES r813 (E (RS (E (RS (E (RS (E (RS (SW (REN r512 (SW (RN (SW (RN (N (REN r733 (E (REN r237 (E (RN (N (RNS (N (RS (SW (REN r26 (N (REN (N r750) r756)))))) r142)))))))))))))))))))))))))))))) r1375 r1378))) (.lose ⟨0xf00240017001d003f001d001f00170013021f01af02b70000056f05ad013f000,0x8050800000008040800080208020822084a080008400857f80000800824080a⟩) rfl
set_option maxRecDepth 8192 in
def r2123 := fixed (E (REN (N (REN (N (RN (N (RNS (SW r1497) (N r1497))))) r929)) (E (REN r1733 (E (RN (N (RNS (SW (RNS r1418 r632)) r1657)))))))) (.win ⟨0x40004000400040000000000000080004000200010000000f0006000e4007f002,0x801000000008000200000080010000000000000000080100000401010000000⟩) rfl
def r2124 := E (RES r1814 (SW (RES r1997 r2)))
def r2125 := E (RES r1814 (SW (RENS r1997 r1 r2)))
set_option maxRecDepth 8192 in
def r2126 := fixed (RES (SW (RES r1277 (E (RES (SW (RES (E (RNS r543 r710)) (E (RES r1289 (E (RES (E (RNS r24 (E (RS (SW (REN r512 (N (RS (N (RS r49)))))))))) r1095)))))) (SW (REN r989 r1692)))))) (E (RES r1277 (SW (REN r1555 r1679))))) (.lose ⟨0x5c00f4007c0054007c087c06b40adc000156bd1af4007c003c0a18010c00e,0x20000010200820082088212820002100357fe000220028d820a4210220430000⟩) rfl
set_option maxRecDepth 8192 in
def r2127 := fixed (REN (N (REN r1754 r929)) (E (REN r1754 (E r1751)))) (.lose ⟨0x200020002000000008000000000400020001000080000007800000042003f800,0x400800040000800100004040008000000000000000040080000200808000000⟩) rfl
def r2128 := E (REN r1920 (E r1919))
set_option maxRecDepth 8192 in
def r2129 := fixed (RENS r1381 (SW (RS (SW (RENS (SW (RE (E (REN (N (REN (N (REN (N (REN (N (REN r509 r54)) r823)) r23)) (E (REN (SW (RE r669)) r1019)))) (E (REN (N (REN (N (REN r828 r823)) r1)) r1223)))))) r1244 r1245)))) (SW (RENS (E (RENS (N (REN (N (REN (N (REN r509 r7)) r823)) r1)) r1223 (E (RE (E (REN r625 (E (REN r609 (E (RN (N (RNS (SW (RNS (N r590) r31)) r121)))))))))))) r1503 r1504))) (.lose ⟨0x801f801b7fdfa0000018000000180008001000180000001800080010001c001e,0x2000600020002fd020000c0020000400240020000400200004002400228020⟩) rfl
def r2130 := E (REN (N (REN r1833 r1)) r2052)
set_option maxRecDepth 8192 in
def r2131 := fixed (N (REN r2054 (E (REN r1 r1837)))) (.win ⟨0x85004480244014200030000,0x8000000000000000000000000000000000000850100000000000000000a40000⟩) rfl
def r2132 := E (REN r1 (E (REN r2054 (E (REN r7 r1837)))))
set_option maxRecDepth 8192 in
def r2133 := fixed (E (RES (SW (RES (E (RNS (N (RN r507)) r325)) r902)) (E (RES r920 (E (RES r1456 (E (RES (SW (RES r1425 (E (RE (N (RE r1403)))))) (E (RES r1425 (E (RE (N (REN r1403 (E r1401))))))))))))))) (.win ⟨0xe000a000e000e000a0000000e00040008000c0000000c00040008000c0002,0x100000001000000010000f0010000100120010000200100002001200120000⟩) rfl
set_option maxRecDepth 8192 in
def r2134 := fixed (SW (RNS (SW (RNS (SW (RNS (SW (RNS r1641 (E (RES r3 (SW (REN r1 r281)))))) r1082)) r3)) (N (RNS (SW (RNS (SW (RNS r1644 (SW (REN r26 r1034)))) r1082)) (SW (RNS r1375 r1378)))))) (.win ⟨0xb804fc0454041c000400040000000000000000000000000000000005ec05bc04,0x20100008208220202000a000200000000000000000000000005ec0000020200⟩) rfl
set_option maxRecDepth 8192 in
def r2135 := fixed (REN r2054 (E (REN r124 r1837))) (.lose ⟨0x2000200000000000000000000000000000000000008500448024401420002,0x8004000100000000000000000000000000000850100000000000000000a0⟩) rfl
def r2136 := N r2135
def r2137 := E r2135
def r2138 := SW (RENS r2056 r23 r24)
def r2139 := RNS r1925 r1926
def r2140 := SW r2139
set_option maxRecDepth 8192 in
def r2141 := fixed (E (REN r1748 (E (RE (E (RENS r1248 r1249 r1939)))))) (.win ⟨0x8000c0002000f000f800b400fe00ef40ada,0x56d000000000000000000000800140010000100108010401020100400001000⟩) rfl
set_option maxRecDepth 8192 in
def r2142 := fixed (E (RE r2141)) (.win ⟨0x2000300008003c003e002d003f803bd02b6a,0x15b5000000000000000000002000500040000400420041004080401000024000⟩) rfl
set_option maxRecDepth 8192 in
def r2143 := fixed (E (RES r2 r2142)) (.win ⟨0x2b6a00000000000000000000000000002000300008003c003e002d003f843bd2,0x400015b5000000000000000000002000500040000400420041004084401a0000⟩) rfl
def r2144 := SW (RENS r2056 r121 r122)
def r2145 := SW (RENS r2056 r323 r324)
set_option maxRecDepth 8192 in
def r2146 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1396 r327 (E (RE (E (REN r1748 (E (RE (E (RES r1248 r1939)))))))))))))))))))))))))) (.win ⟨0x2004b0028850bc4ebe44ad0ebf84bbd2ab6a0000000000000000008000500008,0xd000405044204210418040b040504000400055b5000000000080011000002020⟩) rfl
set_option maxRecDepth 8192 in
def r2147 := fixed (SW (RENS (E (RENS r541 r673 r2138)) r121 r24)) (.win ⟨0x2f01e0000e0108008800480028000001000080000001800000010000c0006,0x3000002038000020100000000000001140200000000400200004002400020000⟩) rfl
set_option maxRecDepth 8192 in
def r2148 := fixed (RE (E (REN r1782 (E (REN (N (REN r1725 (E (REN r1044 (E (REN r930 (E (RN (N (RNS (SW (RNS (SW r249) r288)) r323)))))))))) r1858))))) (.lose ⟨0xe0002000fc004800fe00d800b800d4,0x6a800000000000000000000000002001000004010000020100000101010100⟩) rfl
set_option maxRecDepth 8192 in
def r2149 := fixed (RE (E (REN r1782 (E (REN (N (REN r1725 (E (REN r1044 (E (REN r930 (E (RN (N (RNS (SW (RNS (SW r502) (N (RS (SW (RENS (E (RS r82)) r1 r2)))))) r323)))))))))) r1858))))) (.lose ⟨0xe0002800fc004000fe00d000b800d4,0x6a800000000000000000000000002001080004010000020100000301010100⟩) rfl
set_option maxRecDepth 8192 in
def r2150 := fixed (SW (RNS (SW (RNS r1699 (E (RES (SW (RES (SW r1493) (E r1493))) (E (RES r58 (E (RS (SW (RENS r1187 r1204 r1205)))))))))) (N (RNS r1699 (N (RNS r439 (N (RNS r901 (SW (REN r1020 r1034)))))))))) (.win ⟨0xfc04fc02d0006c0054000c00dc0074007c005c084406bc0adc000015bc16b400,0x2090200020100008200c2010200820082088212820002100215fe000028020e⟩) rfl
set_option maxRecDepth 8192 in
def r2151 := fixed (E (RES (SW (RES r1930 r2)) r1937)) (.win ⟨0x6b4755aa0000000000000000000000000000000040006000700078207c107f0a,0x8000aad50000000000000000000000004000a00090008820804001028040⟩) rfl
def r2152 := RS (E (RS (SW (RENS r1932 r177 r1933))))
set_option maxRecDepth 8192 in
def r2153 := fixed (RS (E (RS (SW (RENS r1932 r647 r1933))))) (.lose ⟨0xf016f820fe14d68cab54000000000000000000000000001000088004c002e00,0x10020024100800001000055aa000000000000000000100020800140012011102⟩) rfl
set_option maxRecDepth 8192 in
def r2154 := fixed (N (REN (N (REN r1414 r1785)) (E (REN r1414 (N (RENS (E (RENS r124 (E (REN (N (REN (N r1294) r1297)) (E (REN r326 r1297)))) r123)) r1527 r1540)))))) (.win ⟨0x56a05ad017a002b007c002b00090000,0x8000000000000000000000000000056a00000800020080000080804000148004⟩) rfl
def r2155 := SW (RES r1936 r1937)
set_option maxRecDepth 8192 in
def r2156 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1396 r327 (E (RE r2128)))))))))))))))))))) (.win ⟨0x4b0028050bc4ea044be0eb584ae52b54a0000000000000000008000500008,0x9000405044204010428040b04050400040005aa5000000000080011000000020⟩) rfl
def r2157 := RS (SW (RENS (E (RNS r3 (SW (RENS r2155 r208 r27)))) r142 r143))
set_option maxRecDepth 8192 in
def r2158 := fixed (REN (N (REN (N r1885) r929)) (E (REN r1733 (E r1885)))) (.lose ⟨0x200020002000200000000000000400020001000080000007800200062003f800,0x400800000004000100000040008000000000000000040080000200808000000⟩) rfl
def r2159 := N r2158
def r2160 := N (RS (N (RNS (SW (RNS r1822 r1505)) r2003)))
def r2161 := SW (RENS r932 r2068 r1898)
set_option maxRecDepth 8192 in
def r2162 := fixed (N (RENS r385 r386 (SW (RENS (SW r1693) r1383 (E r1693))))) (.win ⟨0x1000780140005800000010001000100010001000100010000016a012d013a800,0x40100020400800004002000000000000000000000002016a800000000240008⟩) rfl
def r2163 := N (REN r2054 r1923)
def r2164 := RNS r901 (SW (REN r2156 r1034))
set_option maxRecDepth 8192 in
def r2165 := fixed (N (RE (E (RES (SW (RES r1825 r1637)) (E (RES r1825 r1864)))))) (.win ⟨0x140000000000000000000000000380000003c001000280014000a00055002c,0x8000000a00000000000000000080040000400400002004000000000500000000⟩) rfl
set_option maxRecDepth 8192 in
def r2166 := fixed (N (RENS r1655 r1658 (N (RN (N r2100))))) (.win ⟨0x2d7825e80750017801c0016800200038000,0x40000000000000000000000002d5800004004180400000004020000840040000⟩) rfl
set_option maxRecDepth 8192 in
def r2167 := fixed (RNS r1738 (SW (RENS (E (RENS r2 r3 (E (RES r1616 (E r1702))))) r1484 (E (RES (SW (RES (E (RENS r1312 r27 r1210)) (E (RES (E (RENS r813 r126 r882)) (SW (REN r989 r27)))))) (SW (REN r1466 r516))))))) (.lose ⟨0xf00270097005f003f001d001f00170013021f01af02b70000057f05bd011f000,0x80c0810080008040800080208020822084a080008400857f80000800826080a⟩) rfl
def r2168 := SW (RNS (SW (RNS r1161 (SW (REN r2146 r1146)))) r1082)
def r2169 := RNS r1954 r1955
set_option maxRecDepth 8192 in
def r2170 := fixed (RES r1957 r1956) (.lose ⟨0x1000100010001000100010001000100010001000000000000000000000000,0x2000080000000000000010000⟩) rfl
def r2171 := SW r2169
set_option maxRecDepth 8192 in
def r2172 := fixed (N r2169) (.win ⟨0x1ffc0,0x20000000000000000000000000000000000000000000000000000000420000⟩) rfl
set_option maxRecDepth 8192 in
def r2173 := fixed (E r2170) (.win ⟨0x2000200020002000200020002000200020002000000000000000000000002,0x4000100000000000000020000⟩) rfl
def r2174 := SW r2170
def r2175 := RE r2173
def r2176 := RN r2172
def r2177 := N r2175
def r2178 := E r2175
def r2179 := N r2176
def r2180 := E r2176
set_option maxRecDepth 8192 in
def r2181 := fixed (REN r1960 r1961) (.lose ⟨0x80008000800080008000800080008000000000000000000000000000a0008,0x800000000000000000000000001000040000000000000000000a00000000⟩) rfl
set_option maxRecDepth 8192 in
def r2182 := fixed (REN r1962 r1963) (.lose ⟨0x3ff0000020000,0x800000000000000000000000000000000000000000000104000000840000⟩) rfl
def r2183 := N r2181
def r2184 := E r2181
def r2185 := N r2182
set_option maxRecDepth 8192 in
def r2186 := fixed (REN r1967 r1968) (.lose ⟨0x10001000100010001000100000000000000000000000000000001400120010,0x800000000000000000200008000000000000000000000014000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2187 := fixed (REN r1971 r1970) (.lose ⟨0x7fc00000400020000,0x800000000000000000000000000000000000000004080000020800000000⟩) rfl
set_option maxRecDepth 8192 in
def r2188 := fixed (RNS (SW r1966) (N r1966)) (.lose ⟨0xc000000000000000000000400020001000080004000200010000800040000000,0x200000000000004000800000000000000000000000000000000000002002⟩) rfl
def r2189 := E r2186
def r2190 := SW (RN (N (RE (E (RE r2178)))))
def r2191 := E r2187
def r2192 := N r2188
def r2193 := N r2187
def r2194 := SW (RE r2189)
set_option maxRecDepth 8192 in
def r2195 := fixed (SW (RE r2191)) (.win ⟨0x280000000000000000000000000000000000000000000000ff80000080004,0x8000000140000000000000000000000000000000000000000810000004100000⟩) rfl
set_option maxRecDepth 8192 in
def r2196 := fixed (RES (SW (RES r806 (N (RS (SW (RENS (SW (RES (SW (RES r1116 (E (RE (N (RE r765)))))) (SW (REN r1419 r121)))) (N (RENS r324 r28 (SW (RENS (SW (RES r1670 r1671)) r327 (SW (RES (SW (RE (E (REN r1419 r27)))) r328)))))) (SW (RENS r1429 (N (RENS r327 r327 (SW (RES (SW (RE r1430)) r28)))) r1430)))))))) (E (RES r706 (E (RES (SW (RES r285 (N (RS (SW (RENS r836 (N (RENS r346 r347 (SW (RENS (SW (RE r837)) (N (RENS r327 r327 r195)) r28)))) r837)))))) r1076))))) (.lose ⟨0x7807a8075007b807a807fe07af0000040002000000060000000400004006a002,0x8008040804080008020801080007d58800000001000800010008400280090800⟩) rfl
set_option maxRecDepth 8192 in
def r2197 := fixed (E (RE (N (RE r2193)))) (.win ⟨0x3fe00000200010000800040002,0x1000000000000000000000000000000002040000010400000000400020000⟩) rfl
def r2198 := SW (RES r2195 r2)
set_option maxRecDepth 8192 in
def r2199 := fixed (REN (N r1973) (E r1973)) (.lose ⟨0x20002000200020000000000000000000000000000000000028002400220020,0x800000000040001000000000000000000000000000280000000000000000⟩) rfl
def r2200 := REN r1976 r1977
set_option maxRecDepth 8192 in
def r2201 := fixed (RNS (SW r1975) (N r1975)) (.lose ⟨0xe000000000000000000000000010000800040002000100008000400020000000,0x100000000000000000100020000000000000000000000000000000001002⟩) rfl
def r2202 := N r2200
set_option maxRecDepth 8192 in
def r2203 := fixed (N (RES r123 r2172)) (.win ⟨0x400000000000000000000000000000000000000000000000000000005ffe4,0x18000200000000000000000000000000000000000000000000000500200000⟩) rfl
set_option maxRecDepth 8192 in
def r2204 := fixed (E (RE r2202)) (.win ⟨0x3fc00000200010000800040002,0x1000000000000000000000000000000004040000020400000000000020000⟩) rfl
def r2205 := SW (RES r1981 r1983)
set_option maxRecDepth 8192 in
def r2206 := fixed (RES (SW r1982) r1984) (.lose ⟨0x81004100210011000900050000000000000000000000000000040002000100,0x2000200020002000000000002800000000000000000000400080000010000⟩) rfl
def r2207 := E r2206
set_option maxRecDepth 8192 in
def r2208 := fixed (N (RNS r1345 (SW (RENS r3 r2162 r3)))) (.win ⟨0x4015e0050001600000004000400040004000400040004000005fe04b405ea00,0x10200008100200001000800000000000000000000000805aa000000010a0002⟩) rfl
def r2209 := REN r1990 (E r1986)
set_option maxRecDepth 8192 in
def r2210 := fixed (REN (N r1987) (E r1987)) (.lose ⟨0x1fc00000100008000400020000,0x800000000000000000000000000000004020000020200000000000000000⟩) rfl
def r2211 := N (RES r2173 r324)
def r2212 := E r2210
def r2213 := N (REN (E (RENS r1762 r1761 r1981)) r121)
def r2214 := E (RNS r2172 r325)
set_option maxRecDepth 8192 in
def r2215 := fixed (E (RS (SW (RNS (SW (RNS r1867 (N (RNS (E (RN r756)) r1633)))) r2071)))) (.win ⟨0x90004000f0000000000000000000000000000000005a0049004c800240012002,0x8010000080000000000000000000000005a000000000090002400020004⟩) rfl
set_option maxRecDepth 8192 in
def r2216 := fixed (N (RNS (SW r1989) (N r1989))) (.win ⟨0x4000400040004000400040004000000000000000000000000000001f000,0x400000000000000000000000000080002000000000000000000000010020000⟩) rfl
def r2217 := RE r2212
def r2218 := RN r2216
def r2219 := RNS r1992 r1993
set_option maxRecDepth 8192 in
def r2220 := fixed (E (RES (SW (RES (E (RENS r144 r141 (SW (REN (E (REN (N r1895) (E r1895))) r11)))) r2)) (E (RES r327 (E (RES (SW (RE (E (REN (N (REN r1888 (N (RNS (N (RENS r2 r3 r24)) (N (RNS (SW (RN r58)) r327)))))) r377)))) (E r725))))))) (.win ⟨0x40b0256014b0000000000000000000000000000600000004020201c1008081e,0x400000800000a5800000000000000000002000800010208044002000020020⟩) rfl
set_option maxRecDepth 8192 in
def r2221 := fixed (REN r2000 r2001) (.lose ⟨0xa000900088008400820080,0x408000000000000000000000000000000000a0000000000000000000000100⟩) rfl
set_option maxRecDepth 8192 in
def r2222 := fixed (REN r2004 r2005) (.lose ⟨0x3f0000002000100008000400020000,0x800000000000000000000000000100400000804000000000000000000000⟩) rfl
def r2223 := E r2221
def r2224 := E r2222
def r2225 := N r2222
def r2226 := RE r2224
def r2227 := N (RN r2223)
set_option maxRecDepth 8192 in
def r2228 := fixed (RNS (SW r2006) (N r2006)) (.lose ⟨0x8000000000000000000000000000000000000028002400220021002080200000,0x400000000000000000000000000000280000000000000000000000404012⟩) rfl
set_option maxRecDepth 8192 in
def r2229 := fixed (REN r2009 (E r2007)) (.lose ⟨0x800080008000800080000000000000000000000000000000003e00000020800,0x800000000000100004000000000000000000000000002004000008040000⟩) rfl
set_option maxRecDepth 8192 in
def r2230 := fixed (RES (SW r2008) (E r2008)) (.lose ⟨0x5000000000000000000000000000000000000007e00000040002000100008,0x280000000000000000000000000000002008000010080000000010000⟩) rfl
def r2231 := E r2229
def r2232 := N r2229
def r2233 := E (RENS r260 r261 r2207)
def r2234 := SW (REN r1 (N (RENS r187 r185 r2208)))
def r2235 := RNS r2014 r2015
def r2236 := RES r2012 r2013
def r2237 := SW r2235
def r2238 := N r2235
def r2239 := REN r2023 r2024
def r2240 := RNS (SW r2022) r2026
def r2241 := E r2239
def r2242 := N r2240
set_option maxRecDepth 8192 in
def r2243 := fixed (RES (SW r2027) r2030) (.lose ⟨0x50000000000000000000000000000000000f8000000800040002000100008,0x280000000000000000000000000080100000401000000000000010000⟩) rfl
def r2244 := REN (N r2028) (E r2028)
set_option maxRecDepth 8192 in
def r2245 := fixed (RNS (SW r2029) (N r2029)) (.lose ⟨0x8000000000000000000000000000000000500048004400420041000080000000,0x400000000000000000000000005000000000000000000080002000004002⟩) rfl
def r2246 := SW r2243
def r2247 := E r2243
set_option maxRecDepth 8192 in
def r2248 := fixed (REN r2036 (E r2032)) (.lose ⟨0x100010001000000000000000000000000000000000000007c000000410021000,0x800020000800000000000000000000000000000040080000100800000000⟩) rfl
def r2249 := N r2248
def r2250 := E r2248
set_option maxRecDepth 8192 in
def r2251 := fixed (SW (RENS r1746 r2053 r1745)) (.win ⟨0xf80080008000800080008000800080008000800000014001200110010800,0x400000004000000000000000000000000000001000140000000000000020000⟩) rfl
def r2252 := RES (SW r2037) (E r2037)
def r2253 := RNS r2039 (N r2038)
def r2254 := SW r2253
def r2255 := SW (RNS (N (RENS r934 r328 r2192)) r98)
def r2256 := SW (RS (N (RNS (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS r612 r613 r2238)))))))))) r27)))
def r2257 := N (REN r2137 r1777)
def r2258 := RES (SW r2044) r2045
set_option maxRecDepth 8192 in
def r2259 := fixed (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (N (RN (SW (RN r1762)))) (E (RN r1914)))))) (E (RE (N (RE (E (RNS r1914 r3)))))))) r2)) r1081)) (.win ⟨0x10079000c007800680000000000000000000000000000007c0000007f8021004,0x8008600008082008000340000000000000000000000040080000180800000408⟩) rfl
set_option maxRecDepth 8192 in
def r2260 := fixed (RES (SW r2048) (E r2048)) (.lose ⟨0x1000100010001000100010021001100090005000000000000000000000000,0x200020002000000200040000000000000000280000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2261 := fixed (REN r2051 r2052) (.lose ⟨0x100008000400020000001e000000100008000400020000,0x800000000010002000000000000000010020000100200000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2262 := fixed (RN (N (REN r1942 (E (REN r1889 r1890))))) (.lose ⟨0x200000000c0000000000000000000000000000016d01240137012101200120,0xc080040010000200000000000000000000016d000000008000000880008202⟩) rfl
def r2263 := N r2261
def r2264 := E r2261
set_option maxRecDepth 8192 in
def r2265 := fixed (E (REN r2054 r2055)) (.win ⟨0x10a00890048802840002,0x100000000000000000000000000000000000010a020000000000000000140⟩) rfl
def r2266 := N (REN r2263 r1)
def r2267 := E (REN r1 r2265)
set_option maxRecDepth 8192 in
def r2268 := fixed (SW (RENS r1957 r1383 r1956)) (.win ⟨0xf00080008000800080008000800080008000800080000001400120011000,0x800000008000000000000000000000000000000000100014000000000020000⟩) rfl
def r2269 := N (RNS r185 r2268)
def r2270 := N (RNS r331 r2268)
def r2271 := SW (RNS r2072 r2003)
def r2272 := SW (RNS r714 r2268)
set_option maxRecDepth 8192 in
def r2273 := fixed (E (RENS r24 r3 (E (RES (SW (RES r1764 r1929)) (E (RES r56 r1929)))))) (.win ⟨0x1fc61ada156a00000000000000000000000000000000100018001c001e061f02,0x2018000020000ab5000000000000000000000000100028002400220620080040⟩) rfl
set_option maxRecDepth 8192 in
def r2274 := fixed (N (RENS r1117 r1118 r2238)) (.win ⟨0xa50094800c400420060005e000,0x1000000000000000000000000000000000a50000010000400000000010080002⟩) rfl
def r2275 := SW (RNS (SW (RNS r1238 r2173)) r1082)
def r2276 := E (RS (SW (RENS r2273 r142 r143)))
def r2277 := SW (RNS (SW (RNS r1161 r2173)) r1082)
set_option maxRecDepth 8192 in
def r2278 := fixed (RES (SW r2062) (E r2062)) (.lose ⟨0x1000100010001000100110009000500000000000000000000000000000000,0x1000200000000000028000000000000000000000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2279 := fixed (RNS r2065 (N r2063)) (.lose ⟨0xff00000000000000000000000000000000000000000008000400020001000000,0x18000000000000000000000000000000000080010000000000000000082⟩) rfl
def r2280 := SW r2278
def r2281 := E r2278
def r2282 := SW r2279
set_option maxRecDepth 8192 in
def r2283 := fixed (RES (SW r2066) (E r2066)) (.lose ⟨0x5000000000000000000000000038000000200010000800040002000100008,0x280000000000000000080040000400400000000000000000000010000⟩) rfl
def r2284 := SW r2283
def r2285 := E r2283
set_option maxRecDepth 8192 in
def r2286 := fixed (N (RN (SW (RNS r1000 (N (RNS r1077 (SW (RENS r1957 r1333 r1956)))))))) (.win ⟨0x4001e001000100010001000100010001000100010001000000afe08bc01fe00,0x81000000010000000000000000000000000000000000200aaa00001001060000⟩) rfl
set_option maxRecDepth 8192 in
def r2287 := fixed (RENS (E (RENS r51 r57 (SW (RENS r1084 (SW (RNS (SW (RNS r1690 (N (RN (E (RN r1440)))))) (N (RNS r1690 (N (RN (E (REN (N (RN (SW (RN r1124)))) r1440)))))))) r1085)))) (SW (RNS r1461 (N (RNS (SW (RN (N (REN r1099 r872)))) (N (RN (E (REN r1193 r1099)))))))) (N (RNS r1461 (N (RNS (SW (RN (N (REN (E (REN r877 r1086)) r957)))) (N (RN (E (REN r1193 (E (REN r877 (E (REN r26 r862))))))))))))) (.lose ⟨0xe0014001e00140012000000360014001c00140000a57e947e003e001e029e024,0x1010100000021002000310040000100000020a57e000100814a4102a10021040⟩) rfl
set_option maxRecDepth 8192 in
def r2288 := fixed (N (RENS r27 r28 (N (RNS r2203 (N (RNS (SW (RNS (SW (RNS r1346 (N (RN (E (RN r204)))))) r3)) (N (RNS r386 r1447)))))))) (.win ⟨0x2000000000000000000000000000000000000000000000000006fff2d003f800,0x40010000000000000000000000000000000000000000006a8180000000c0000⟩) rfl
set_option maxRecDepth 8192 in
def r2289 := fixed (N (RNS (SW (RNS (N (RES r28 r122)) r1399)) (SW (RENS r1670 (SW (RNS (N (RENS r328 r328 (N (RS (SW (RES (E (RS (E (RES r1671 r1873)))) r199)))))) (N (RNS (SW (RNS (SW r107) (N r107))) (SW (REN r1873 r121)))))) r1671)))) (.win ⟨0x80057c26fc155780003000100020003000000030000200354002f0314019f03c,0x40000400080003aaac000080048004000080042001c40489018004818060040⟩) rfl
def r2290 := N (RNS r488 (N (RNS r1196 (N (RNS r1218 r2268)))))
set_option maxRecDepth 8192 in
def r2291 := fixed (RENS (SW (RE (E (REN (N (REN (N (REN (N (REN (N (RN (SW r804))) r781)) r323)) (E (REN (N (REN (N (RN (N (RNS r122 (SW (RENS r1 r255 r3)))))) r781)) (E (REN (N (RN (SW (RN (SW r422))))) r781)))))) r1362)))) (E (REN (SW (RES (SW (RE (E (REN r1262 (E (REN r955 (E (REN r930 (E (RN (N r804))))))))))) (E (RE (E (REN r1262 (E (REN r955 (N (RENS (E (RNS (N (RNS (SW (RNS r255 r3)) r436)) r123)) r121 r122)))))))))) (E (REN (SW (RES r1568 (E r1565))) (E (REN (SW (RES (SW (RES r1237 (SW (REN r1311 r23)))) r1603)) (E (REN (SW (RES (E (RNS r144 r325)) r902)) r674)))))))) (E r1629)) (.lose ⟨0x7f80000040002000000060000000400070001000400078007c007e007f007e,0x8080007fc0800000001000800010009000800008008800840082008100800080⟩) rfl
def r2292 := SW (REN r1 (SW (RN (N (RENS r1792 r419 (SW (RENS r1 r2162 r3)))))))
set_option maxRecDepth 8192 in
def r2293 := fixed (RES (SW (RES r1916 r1637)) (E (RES r1916 r1864))) (.lose ⟨0x23001500000000000000000000000000e000000080004000fc001000880044,0xa8000000000000000002001000010010000040100000201010000⟩) rfl
set_option maxRecDepth 8192 in
def r2294 := fixed (SW (RES (SW (RES (E (RENS r377 r378 (E (RES (E (RNS (N (RNS (SW (RN (SW (RN (N r372))))) (N r174))) r25)) (E (RES (SW (RE (E (RN (N (RN r413)))))) (E (RE r752)))))))) (N (RNS (N (RS (SW (RENS (SW (RES r1869 r206)) r327 (SW (RES (SW (RE (E (REN r1624 r27)))) r328)))))) (SW (RENS r1634 (N (RENS r27 r27 (SW (RES (SW (RE r1635)) r28)))) r1635)))))) r1844)) (.win ⟨0x500fa002f00fb80e9c0ade0000000000000c000000080000000c800e40022008,0x8010080008100400021000056f00000400100002001000048013001020014010⟩) rfl
set_option maxRecDepth 8192 in
def r2295 := fixed (E (RES (SW (RS (E (RS (E (RS (E (RS (SW (REN r2128 r376)))))))))) (E (RS (E (RS (E (RS (SW (RENS (SW (RE (E (REN r1920 r2)))) r374 r126)))))))))) (.win ⟨0xf038802cf826d622b95ed52e00000000000000000000000000000000c000002,0x90040084102400141000100016a9700000000000000000000000040010020100⟩) rfl
set_option maxRecDepth 8192 in
def r2296 := fixed (RES r2081 r2082) (.lose ⟨0x781010104a10251012d00b50000000000000000000000000000060002000500,0x80200620812000e00000000005a800000000000000000000600080001010880⟩) rfl
def r2297 := E r2296
def r2298 := SW r2296
set_option maxRecDepth 8192 in
def r2299 := fixed (RES r2086 r2085) (.lose ⟨0x1000100010001000100010001000900050000000000000000000000000000,0x8001000000002800000000000000000010000⟩) rfl
def r2300 := RNS r2088 (N r2084)
def r2301 := E r2299
def r2302 := SW r2299
set_option maxRecDepth 8192 in
def r2303 := fixed (RNS r2090 r2091) (.lose ⟨0x8000000000000000000002800240002000100008000400020001000080000000,0x400000000000028000000400010000000000000000000000000000004002⟩) rfl
def r2304 := SW r2303
def r2305 := N r2303
set_option maxRecDepth 8192 in
def r2306 := fixed (RN (N (REN (N r2094) (E r2094)))) (.lose ⟨0x20000000080008000000000000000000000000002800240022002100200020,0x40800800000010000400000000000000000028000000000000000000008002⟩) rfl
def r2307 := N r2306
set_option maxRecDepth 8192 in
def r2308 := fixed (E (RENS r260 r261 r2297)) (.win ⟨0xa020f020202094204a2025a016a00000000000000000000005000080c040402,0x1100100400c41024001c0000000000b5000000000000005000800c2010000200⟩) rfl
def r2309 := SW (RES r2308 r24)
set_option maxRecDepth 8192 in
def r2310 := fixed (N (RENS r1551 r1552 (N (RNS (SW r1995) (N r1995))))) (.win ⟨0x20000000000000000000000000000000000000052804a404620420043e002,0x1004000100000000000000000000000000000052800000000000000010800020⟩) rfl
set_option maxRecDepth 8192 in
def r2311 := fixed (E (RENS r27 r28 (SW (RENS (SW (RES (SW (RE (E (REN (N r1893) (E r1893))))) (E (RE (N (RE (N (REN r49 r63)))))))) (SW (RN r2091)) r27)))) (.win ⟨0x42068102c0958052800001400120001000080004000218010000900848040402,0x8008201000002000016940000200008000000000080020000408201000002000⟩) rfl
def r2312 := SW (RNS r265 (E (RS (SW (RENS r2086 r784 r2085)))))
set_option maxRecDepth 8192 in
def r2313 := fixed (SW (RNS (SW (RN (N (REN r2024 r1781)))) r2034)) (.win ⟨0x8000c000000000000000000000000000000000aa00990088808c408a00094000,0x2001000020000000000000000000000000aa0000000000000000010020500004⟩) rfl
set_option maxRecDepth 8192 in
def r2314 := fixed (E (REN (N r2099) (E r2099))) (.win ⟨0x8000c0002000f0008000fc00d600fd40dfa,0x6ad000000000000000000000800140010000100100000c01020000410001000⟩) rfl
def r2315 := RE r2314
def r2316 := SW r2315
def r2317 := E r2315
set_option maxRecDepth 8192 in
def r2318 := fixed (E (RES r2 r2317)) (.win ⟨0x37ea00000000000000000000000000002000300008003c0020003f0035843f52,0x40001ab5000000000000000000002000500040000400400003004084001a4000⟩) rfl
def r2319 := N (RNS r1196 (N (RNS r1218 (N (RNS r1094 (N (RNS r1398 (SW (RENS r1957 r1228 r1956)))))))))
set_option maxRecDepth 8192 in
def r2320 := fixed (RNS r2072 (N (RNS r564 (N (RNS (SW (RN (N (REN (N (REN r1382 r1472)) r1843)))) (N (RN (E (REN r564 (N (RENS r1382 r1472 (N r1471)))))))))))) (.lose ⟨0xe0000000000000000000000000000000000000abe09b600fe007e003e005c000,0x100000000000000000000000000000abe000010010501008100410081002⟩) rfl
set_option maxRecDepth 8192 in
def r2321 := fixed (N r2320) (.win ⟨0xabe09b600fe007e003e005c001e000,0x100000000000000000000000000000abe0000100105010081004100810020000⟩) rfl
def r2322 := N (RNS r3 r2321)
def r2323 := N (RENS r2 r3 r2321)
def r2324 := RES r1969 r2142
set_option maxRecDepth 8192 in
def r2325 := fixed (SW r2324) (.win ⟨0xef68ada800000000000000000000000000008000c0002000f000f800b400fe0,0x80001000056d4000000000000000000008001400100001001080104010201006⟩) rfl
set_option maxRecDepth 8192 in
def r2326 := fixed (SW (RES (SW (RES (E (RENS r56 r181 (SW (REN r197 r2171)))) (SW (REN r770 r1743)))) r1081)) (.win ⟨0x7800280078002fff000000000000000000000000000000006000000060002,0x8008000000080010000150080000000000000000000000020008000300080000⟩) rfl
set_option maxRecDepth 8192 in
def r2327 := fixed (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r600 r3)) (N (RNS r600 r675)))))) r986)))) r1013)) r1625)) (E (RES (N (RE (N (REN r616 r1043)))) r1625)))) r1844)) (E (RES r1160 (E (RES (SW (RES (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r816 r3)) (N (RNS r816 r675)))))) r986)))) r1013)) r1625)) (E (RES (N (REN (N (REN r616 r479)) r1160)) r1625))))))) (.lose ⟨0x1f001b001d001b00157c000000000000180000001000000018000c001e001a,0x200000002000000420000aa200000800200004002000080024000200210000⟩) rfl
set_option maxRecDepth 8192 in
def r2328 := fixed (SW (RENS r2086 r1375 r2085)) (.win ⟨0xe00080008000800080008000800080048002800000050004800440002000,0x1000000010000000000000000000000400080000000540000000000800020000⟩) rfl
set_option maxRecDepth 8192 in
def r2329 := fixed (SW (RE (SW (RE (SW (RE (E (RENS r1969 r201 r2142)))))))) (.win ⟨0x2d08bf84bbdaab6a00000000000000000000000000002000300008003c0e3e00,0xc09040184000400055b500000000000000000000200050004000040242104100⟩) rfl
set_option maxRecDepth 8192 in
def r2330 := fixed (E (RS (E (RS (E (RS (SW (RENS r1969 r374 r2142)))))))) (.win ⟨0x8f824b422fe00ef6eada800000000000000000000000000008000c0002000f02,0x10441024100610001000156d4000000000000000000008001400100001029084⟩) rfl
set_option maxRecDepth 8192 in
def r2331 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1969 r327 r2142)))))))))))))))))) (.win ⟨0x2000b0008810bc08be04ad02bf80bbdaab6a0000000000000000000000000000,0xd0004010442042004100408040184000400055b5000000000000000000002000⟩) rfl
def r2332 := N (REN (N r2110) r2111)
def r2333 := REN r2131 (E (REN r1 r2055))
def r2334 := N (RNS r782 r2328)
set_option maxRecDepth 8192 in
def r2335 := fixed (SW (RENS r2086 (SW (RNS (SW (RN (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES r386 r23)) r26)))) r325)) r388)) r653)))) (N (RN (N (REN (N (REN (E (RENS r1 (N (RES (E (RES (SW r429) (E r429))) r122)) r3)) r388)) r653)))))) r2085)) (.win ⟨0xe00080008000800080008000800080048002800000a5e095a0814001a000,0x100000001000000000000000000000040008000000a560000000110810420000⟩) rfl
def r2336 := SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1969 r968 r2142)))))))))))))
set_option maxRecDepth 8192 in
def r2337 := fixed (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r1876 r3)) (N (RNS r1876 r1766)))))) r1976)))) (.win ⟨0xa8000000000000000000000000000000f8006800ff004000a0004000e0004,0x8010000540000000000000000000000080100000301000014810000100100000⟩) rfl
def r2338 := E (RES r813 (SW (RENS r1376 r2304 r1182)))
set_option maxRecDepth 8192 in
def r2339 := fixed (E (RES r1791 (SW (RENS (E (RENS r541 r1897 r2138)) r23 r24)))) (.win ⟨0x160012e01e0010e010801880148012800000100008000000180000001c001a,0x20200000203000002010000000002000194020000000040020000400220000⟩) rfl
set_option maxRecDepth 8192 in
def r2340 := fixed (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES r1848 (E (RES r1442 (E (RES (SW (RES r1018 r1245)) (E (RES r1093 r1614)))))))))))))))) (.win ⟨0xe000b000e000a800e400e200bfc0e000bf00e800e800a8000000e0004000a,0x1000100010800000100000041000100a10001008000010000f401000010010⟩) rfl
def r2341 := SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1969 r1460 r2142)))))))))))))))))
set_option maxRecDepth 8192 in
def r2342 := fixed (E (REN r2172 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r969 r123)) (N (RNS r969 (N (RNS r454 r335)))))) r1280)) r1743)))))) (.win ⟨0xa800080000000000000000000000000000000000000000000007e002a007ff02,0x81500004000000000000000000000000000000000000002008000001080000⟩) rfl
set_option maxRecDepth 8192 in
def r2343 := fixed (SW (RES (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES (SW (RES r1442 (SW (RENS r1731 r608 r609)))) (E (RES r478 (SW (RENS r1813 r608 r609)))))))))))))) r26)) (.win ⟨0xa800e000b200e200e000e000e000afc0e000e000e000e000a0000000e0004,0x8010001020100010c00010100010040000100200001000000010000f00100000⟩) rfl
def r2344 := SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1969 r1485 r2142)))))))))))))))))
set_option maxRecDepth 8192 in
def r2345 := fixed (E (REN (N (RE (E r2291))) (E (RE r1863)))) (.win ⟨0x40002000000060000000400070001000400078007c007e007f007f407fe,0x7ff080000000100080001000900080000800880084008200810080408000800⟩) rfl
def r2346 := SW (RNS (SW (RNS r1161 (SW (REN r2331 r1146)))) r1082)
set_option maxRecDepth 8192 in
def r2347 := fixed (N (RENS r1533 r1534 (N (RNS (N (RENS r1665 r1666 (SW (REN r326 (N (REN (N (RE r1666)) r25)))))) (SW (REN r26 (N (REN r1942 (E (REN r1 r1890)))))))))) (.win ⟨0x20242004200020018000000000000000000000000000002de024e026e025e024,0x104000181000c002100040000000000000000000002de0000000100010001000⟩) rfl
def r2348 := E (RENS r1762 r1761 r2195)
def r2349 := SW (RES r1981 r2197)
set_option maxRecDepth 8192 in
def r2350 := fixed (RES r1442 (E (RES (SW (RES r1018 (N (RS (SW (RES (SW (RES r1469 (N (RS (N (RS (SW (REN (E (RE (E (REN (N (REN (N (REN (N (REN (E (RNS (N (RNS (SW r19) (N r19))) r123)) r7)) r965)) r1)) (E (REN (SW (RE (E (REN r625 (E (REN r609 (E (RN r436)))))))) r1451)))))) r323)))))))) (E (RES r1469 (SW (REN r1686 r929)))))))))) r2133))) (.lose ⟨0x7000780070007e007f807e007efe000070002000400060000000600020004,0x80008000820081808000800280007f5180000800900080001000800010008⟩) rfl
set_option maxRecDepth 8192 in
def r2351 := fixed (E (RES r181 (E (RES (E (RNS (N (RNS (SW (RN r81)) r86)) r1246)) (E (RES (SW (RES (E (RNS r254 r610)) (N (RS (SW r2074))))) (E (RES (E (RNS r480 r610)) (SW r2129))))))))) (.win ⟨0xe000e000f000e000fc00fc00fffefd000000c0000000c00040008000c0002,0x100000001000104010001000300010001fe810000600100002001200120000⟩) rfl
set_option maxRecDepth 8192 in
def r2352 := fixed (SW (RNS r2237 (SW (RNS (SW (RN (N (REN r1569 r1781)))) (N (RN (E (RN r1569)))))))) (.win ⟨0x8002f000200030000000000000000000000000000000002a8026402220231022,0x815000108004000080000000000000000000000002a80000000000000000040⟩) rfl
set_option maxRecDepth 8192 in
def r2353 := fixed (RNS r2140 (N (RNS r1925 (SW (REN (SW (RE (SW (RE (SW (RE (SW (RE r1249)))))))) r1747))))) (.lose ⟨0xe01000082004200220012000a00000280034000a0005000280014000a0004020,0x100000001000100010001028504000400010000000000000000000201042⟩) rfl
def r2354 := SW (RNS (SW (RNS (SW r2031) r2035)) (N (RNS r1133 r2035)))
set_option maxRecDepth 8192 in
def r2355 := fixed (RES (SW (RES (SW (RS (SW (RENS r1416 (SW (RNS (SW (RN (N (REN r28 (E (REN r25 r1134)))))) r327)) r1415)))) (E (RS (SW (RENS r1416 (SW (RNS (SW (RN (N (REN r28 (E (REN (N r1129) r1134)))))) r327)) r1415)))))) (SW (RENS r1882 (N (RNS r1119 (SW (REN (SW (RE r1881)) (N (REN (N (REN r1119 r671)) (E (REN r1 (E (REN (N r1178) (E (REN r26 r843)))))))))))) r1881))) (.lose ⟨0x7001a001d0007000700040004000400040024001400006b5a2d69201c000b000,0x880008020000080008000800000000020004000006b5a8000000056a09010000⟩) rfl
set_option maxRecDepth 8192 in
def r2356 := fixed (SW (RES (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES (SW (RES r1341 (SW (RENS r1731 r1244 r1245)))) (E (RES r478 (SW (RENS r1813 r1244 r1245)))))))))))))) r31)) (.win ⟨0xa800e000b300e200e000e000e000aff0e000e000e000e000a0000000e0004,0x8010001010100010d80010100010010000100080001000000010000f00100000⟩) rfl
def r2357 := REN r2136 r2137
def r2358 := N r2357
def r2359 := REN (N (REN r2009 r1503)) r2231
set_option maxRecDepth 8192 in
def r2360 := fixed (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES r1347 (E (RES r478 (E (RES (SW (RES r892 (N (RS (SW (RES (SW (RES r1454 r1489)) r1729)))))) r1900)))))))))))))) (.win ⟨0xe000b000e000e000b000e000f000e000fc00fc00f400f4000000c0004000a,0x1000100010800000100010801000104010001000100010000fa01000020010⟩) rfl
set_option maxRecDepth 8192 in
def r2361 := fixed (N (RENS r27 r28 (N (RNS (SW (RNS r1994 (SW (REN r1 (N (RENS r301 r266 r2104)))))) (N (RNS r386 r1948)))))) (.win ⟨0x2a01ef012a000b0000000300000000000000000000000000005fff6f5a5ff50,0x800002c08090000080040000800000000000000000005ef58000000080002⟩) rfl
def r2362 := SW (RNS r2361 r26)
def r2363 := SW (RNS r2361 r146)
set_option maxRecDepth 8192 in
def r2364 := fixed (E (RENS r1678 (E (REN (N (RN (N (RNS (SW (RNS r856 r25)) r1180)))) (E (RN (N (RNS (SW (RNS r856 r632)) r1180)))))) (E (RES r1581 (E (RES (SW (RES (SW (RES (SW (RE (E (RN r1523)))) (E (RE (N (RE r1523)))))) r253)) (E (RES r1762 (E (RES (SW (RE (E (RN r1732)))) (E (RE (N (REN r1732 r1762)))))))))))))) (.win ⟨0x400e000e000e000e000a000000080004000200010000000f0007000f400ff002,0x88102000001000000010000d0010000000000000000080100000401010100000⟩) rfl
set_option maxRecDepth 8192 in
def r2365 := fixed (N (RENS r1655 r1658 (N (RN (N (REN (E (RENS r26 (N (RENS (N (REN (N (REN (N (RE (E (RES r553 r611)))) r1246)) (SW (RNS (SW (RNS (N (RES r1256 r2)) r25)) r257)))) (SW (RNS r1719 r3)) (N (RNS (SW (RN (N (REN r1521 (E (RE (E (RES r1246 (E (RES r732 (E r724))))))))))) (N (RN r1772)))))) r25)) r1990)))))) (.win ⟨0x2d7825e80778017801d0016801200038000,0x40000000000000000000000002d78000040041804000400040000020400c0000⟩) rfl
set_option maxRecDepth 8192 in
def r2366 := fixed (E (RENS r1802 r1922 (E (RES r2017 (SW (RENS r1997 r121 r122)))))) (.win ⟨0xe000e000ef00a8000000000000000000000000000000fc005400ff805400a,0xa000001010000010080540000000000000000000000040100000081000000410⟩) rfl
def r2367 := SW (RENS r2308 r1867 r1640)
def r2368 := RNS r2140 (N r2139)
set_option maxRecDepth 8192 in
def r2369 := fixed (RES (SW (RES (SW (RES r1237 (N (RNS (N (RNS r930 (SW (RENS (SW (RES (SW r1192) r28)) (N (RENS r27 r28 (N (RNS (SW (RNS r27 r730)) (N (RNS r328 r730)))))) (E (RES r2 (E r1192))))))) (SW (REN r1188 r1503)))))) r1081)) (N (RNS r930 (N (RNS (SW (RNS (N (RES r3 r122)) r1399)) (N (RNS r28 (SW (RENS (SW (RES (SW r1149) (E r1149))) (N (RENS r187 r328 (SW (RENS (SW (RES (SW r1904) (E r1904))) (SW r219) (N r219))))) (SW (REN r1903 r323))))))))))) (.lose ⟨0xfc0f2003ff0ffb0fbfe0000800040000000c00000008000e8000500cfc04d00a,0x10010000100030000bdfb00000000200100002001280111003a41100030610⟩) rfl
set_option maxRecDepth 8192 in
def r2370 := fixed (E (RES (SW (RES r2155 r2)) (E (RES r125 r2151)))) (.win ⟨0x7c137f0a6b4755aa000000000000000000000000000000004000601070087826,0x100804080008000aad50000000000000000000000004000a010902088228040⟩) rfl
set_option maxRecDepth 8192 in
def r2371 := fixed (N (RN (N (RNS r1504 (N (RNS r1907 (N (RNS r1951 (N (RNS r2123 r323)))))))))) (.win ⟨0x100008000400020000001e000c001c801fe004801e80068010f00,0x8480000100020000000000000000100200000802020200000102000001023000⟩) rfl
def r2372 := RS (E (RES (SW r2153) (E r2153)))
set_option maxRecDepth 8192 in
def r2373 := fixed (N (REN (N (REN r2077 r608)) (E (REN r2077 (E r2076))))) (.win ⟨0x100008000400020000001e00000010800fe0048003f0018000,0xc000000000100020000000000000000100200000802020000000100000000800⟩) rfl
set_option maxRecDepth 8192 in
def r2374 := fixed (RES (SW (RES r2041 (E (RE (N (RE r1824)))))) (E (RES r2041 (E (RE (N (REN r1824 r1821))))))) (.lose ⟨0x23001500000000000000000000000000f000000080004000fc001000880044,0xa8000000000000000001001000008010000040100000201010000⟩) rfl
def r2375 := SW (RES r2337 r1983)
def r2376 := SW (RES r2311 r2091)
def r2377 := SW (REN r2329 r2087)
set_option maxRecDepth 8192 in
def r2378 := fixed (E (RES r2308 (E (RES (SW (RES r2097 r34)) r1207)))) (.win ⟨0xa80e3c0b880e25089288896c85aa80000000000000000080014000203010100a,0x440040100310409000704000400042d540000000008001400200308040028800⟩) rfl
def r2379 := N (RENS r2163 r2014 r2015)
set_option maxRecDepth 8192 in
def r2380 := fixed (RNS r2171 r2172) (.lose ⟨0xffe0000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000022⟩) rfl
def r2381 := RES r2174 r2173
def r2382 := N r2380
set_option maxRecDepth 8192 in
def r2383 := fixed (E r2381) (.win ⟨0x2000200020002000200020002000200020002000200000000000000000002,0x400010000000000020000⟩) rfl
def r2384 := RE r2383
def r2385 := RN r2382
set_option maxRecDepth 8192 in
def r2386 := fixed (REN r2177 r2178) (.lose ⟨0x80008000800080008000800080008000800000000000000000000000a0008,0x800000000000000000000000000000100004000000000000000a00000000⟩) rfl
def r2387 := REN r2179 r2180
set_option maxRecDepth 8192 in
def r2388 := fixed (E (RNS r2 r2383)) (.win ⟨0x2000200020002000200020002000200020002000200020000000200000002,0x40003000400010004⟩) rfl
def r2389 := N r2386
def r2390 := E r2386
def r2391 := N (RES r3 r2382)
def r2392 := N r2387
def r2393 := E r2387
def r2394 := REN r2183 r2184
def r2395 := REN r2185 (E r2182)
set_option maxRecDepth 8192 in
def r2396 := fixed (E r2394) (.win ⟨0x20002000200020002000200020000000000000000000000000002800240022,0x1000000000000000000000040001000000000000000000028000000000000⟩) rfl
def r2397 := N r2395
set_option maxRecDepth 8192 in
def r2398 := fixed (N (RES r25 r2382)) (.win ⟨0x5fff4,0xa000000000000000000000000000000000000000000000000000500100008⟩) rfl
def r2399 := E (RN r2396)
def r2400 := SW (RE r2396)
def r2401 := SW (RNS r114 r2383)
def r2402 := REN (N r2186) r2189
def r2403 := RNS (SW r2188) r2192
def r2404 := REN r2193 r2191
def r2405 := E r2402
def r2406 := N r2404
set_option maxRecDepth 8192 in
def r2407 := fixed (E (RE r2406)) (.win ⟨0x3fe00000200010000800040002,0x1000000000000000000000000000000002040000010400000000000020000⟩) rfl
def r2408 := SW (RES r2388 r122)
def r2409 := SW (RNS r2398 (E (RS r65)))
set_option maxRecDepth 8192 in
def r2410 := fixed (SW (RES r2388 r150)) (.win ⟨0x2c00200021c02000200020002000200020002000200020002000000020000,0xc004000004002000020000000000000000000000000000000004000300040000⟩) rfl
def r2411 := SW (RN (N (REN (E (RN r2390)) r145)))
def r2412 := E (RES r2195 r2204)
def r2413 := REN (N r2199) (E r2199)
def r2414 := RNS (SW r2201) (N r2201)
set_option maxRecDepth 8192 in
def r2415 := fixed (E (REN r2202 (E r2200))) (.win ⟨0x3fc00000200010000800040002,0x1000000000000000000000000000000004040000020400000000000000000⟩) rfl
def r2416 := RE r2415
set_option maxRecDepth 8192 in
def r2417 := fixed (SW r2416) (.win ⟨0x2800000000000000000000000000000000000003fc0000020001000080004,0x8000000140000000000000000000000000000000404000002040000000000000⟩) rfl
def r2418 := E r2416
def r2419 := SW (REN r2415 r1)
def r2420 := SW (RENS r2174 r483 r2173)
def r2421 := E (REN r2163 r2265)
def r2422 := RES (SW r2206) r2207
set_option maxRecDepth 8192 in
def r2423 := fixed (REN (N r2209) (E r2209)) (.lose ⟨0x8000000000000000000000000000000000000000a000900088008400820080,0x1008040000000000000000000000000000000a0000000000000000000000000⟩) rfl
def r2424 := RE (E (REN (N r2210) r2212))
def r2425 := SW r2424
set_option maxRecDepth 8192 in
def r2426 := fixed (RES (SW r2217) (E r2217)) (.lose ⟨0x5000000000000000000000000000000000000007f00000040002000100008,0x280000000000000000000000000000001008000008080000000010000⟩) rfl
def r2427 := SW r2426
def r2428 := E r2426
def r2429 := E (RES r2017 (SW (RES r1997 r2197)))
def r2430 := SW (RNS r786 r2383)
set_option maxRecDepth 8192 in
def r2431 := fixed (E (RES (SW (RES (E (RNS r56 r3)) r2382)) (E (RES r181 (E (RE (E (RN (N (RNS (SW (RN (N (REN r24 (E (RN r509)))))) r86)))))))))) (.win ⟨0xbffea0000000c0000000800040000000c000000080000000c00040008000e,0x30001000150010000200100000000200100002001000040010000200120010⟩) rfl
set_option maxRecDepth 8192 in
def r2432 := fixed (SW (RE (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r1913 r3)) (N (RNS r1913 r1766)))))) r1976)))) r1983)))) (.win ⟨0x200e8005800a8000000000000000000000000000000f8000000ff004200a2004,0xc010100040100005400000000000000000000000801000003010000008100000⟩) rfl
set_option maxRecDepth 8192 in
def r2433 := fixed (N (REN (N r2221) r2223)) (.win ⟨0x1400120011001080104010200010000,0x8000000000000000000000000000014000000000000000000000020000800000⟩) rfl
def r2434 := RN r2433
def r2435 := RE (E (REN r2225 r2224))
def r2436 := SW r2434
set_option maxRecDepth 8192 in
def r2437 := fixed (RES (SW r2226) (E r2226)) (.lose ⟨0x50000000000000000000000000000000000fc000000800040002000100008,0x280000000000000000000000000040100000201000000000000010000⟩) rfl
def r2438 := RNS (SW r2228) (N r2228)
def r2439 := REN r2232 r2231
def r2440 := E r2439
def r2441 := RES (SW r2230) (E r2230)
set_option maxRecDepth 8192 in
def r2442 := fixed (SW (RENS (E (RENS r8 r59 (E (RS (SW (RENS r1404 (N (RS (N (RNS (SW (RNS r1822 r1737)) r2003)))) r1405)))))) r2053 (E (RES r1616 (E (RES r260 (E (RES r813 (SW (RENS r1376 r1231 r1182)))))))))) (.win ⟨0xf802f803f801f000e800f000f800b010f80d6015b800002bf027f803f821d814,0x408040404020400000104010011042500000420002bfc000040003404560420⟩) rfl
set_option maxRecDepth 8192 in
def r2443 := fixed (N (REN (N r2239) r2241)) (.win ⟨0x28002400220021002080004000200010000,0x8000000000000000000000000280000000000000000004000100000000000000⟩) rfl
def r2444 := RN r2443
set_option maxRecDepth 8192 in
def r2445 := fixed (SW r2444) (.win ⟨0x800000000000000000000000014001200110010801040002000100008000,0x4001000040000000000000000140000000000000000002000080000000000000⟩) rfl
def r2446 := N r2444
def r2447 := RN r2445
def r2448 := SW r2447
def r2449 := N (RNS r3 r2446)
def r2450 := RES r2246 r2247
def r2451 := RNS (SW r2245) (N r2245)
set_option maxRecDepth 8192 in
def r2452 := fixed (E (REN (N r2244) (E r2244))) (.win ⟨0x802000200000000000000000000000000000003e0000003fc010802880248022,0x14040001000000000000000000000000200400000c0400000204000000000⟩) rfl
def r2453 := REN r2249 r2250
def r2454 := E r2453
set_option maxRecDepth 8192 in
def r2455 := fixed (N (RNS r2254 (N (RNS r2039 (N (RNS r1801 r1810)))))) (.win ⟨0x2a80264022202310228001f000,0x8000000000000000000000000000000002a8000000000000000004408120000⟩) rfl
set_option maxRecDepth 8192 in
def r2456 := fixed (N (RNS r2254 (N r2253))) (.win ⟨0x280024002200210020001f000,0x800000000000000000000000000000000028000000000000000000408020000⟩) rfl
def r2457 := E (RENS r2012 r2264 r2013)
def r2458 := SW (RNS r2398 (E (RS (SW (RES (SW (RES (SW r1131) r1137)) r326)))))
set_option maxRecDepth 8192 in
def r2459 := fixed (N (RENS r1117 r1118 (N (RNS (SW r2219) (N r2219))))) (.win ⟨0xa50094800c400420060005e004,0x1002000000000000000000000000000000a50000010000400000000010000008⟩) rfl
def r2460 := N (RNS r825 (N (RNS r2430 r1329)))
def r2461 := E (REN r1 (E r2357))
set_option maxRecDepth 8192 in
def r2462 := fixed (RNS (SW (RNS r1941 (SW (RENS (SW (RES (SW (RES r1277 (N (RNS r1689 r1682)))) (E (RES r1277 (SW (REN r1555 r1682)))))) r1484 r1689)))) (N (RNS r893 (N (RNS r1912 (N (RNS (SW (RNS (SW (RN (N (REN r386 (E (RE (E (RES r123 (E (RE (SW (RE (E r500))))))))))))) r440)) r1713))))))) (.lose ⟨0xf817f807f803e801f801e800f800e800f810f80d2815b80002adfa35fa01f800,0x420040804040402040204010401041104250400042006affc000040041a0516⟩) rfl
set_option maxRecDepth 8192 in
def r2463 := fixed (SW (RENS r12 (SW (RNS r2150 (SW (RENS (SW r1921) r1945 (E r1921))))) r28)) (.win ⟨0x7f01ff02b4001f001500030037001d001f0017021101af02b70000056f05ad00,0x82008400814000208030804080208020822084a080008400857f80000a0082⟩) rfl
def r2464 := SW (RNS r2445 (E (RS r1308)))
set_option maxRecDepth 8192 in
def r2465 := fixed (RE (E (RES (SW r2260) (E r2260)))) (.lose ⟨0x4000400040004000400040004008400440024001400000000000000000004,0x8000000800080008000000800100000000000000000a0000000000050000⟩) rfl
def r2466 := E r2465
set_option maxRecDepth 8192 in
def r2467 := fixed (REN r2263 r2264) (.lose ⟨0x200010000800040000003c0000002000100008000400020000,0x800000200040000000000000000200400002004000000000000000000000⟩) rfl
def r2468 := N r2467
def r2469 := E r2467
def r2470 := RS (E (RS (SW (RENS r2325 r374 r2143))))
def r2471 := N (REN r2468 r1)
set_option maxRecDepth 8192 in
def r2472 := fixed (SW (RNS (SW (RN (N (RENS r51 r57 (SW (RENS r1 (N (RENS r90 r25 r2463)) r3)))))) r327)) (.win ⟨0x83f8dff815a000f800a8001801b800e800f800b810880d7815b80002ab7b7d68,0x5000420040a00010401840204010401041104250400042006abfc00040004⟩) rfl
set_option maxRecDepth 8192 in
def r2473 := fixed (REN (N r2333) r2132) (.lose ⟨0x2140112009100508000c00060002,0x1800000000000000000000000000021404000000000000000029000080004⟩) rfl
def r2474 := N r2473
def r2475 := N (RNS (SW (RN (N (RENS r145 r151 (SW (RENS r1 (N (RENS r189 r25 r2463)) r3)))))) r327)
def r2476 := RNS r2472 r514
def r2477 := E (RS (E (RS (SW (RENS r2325 r1268 r2143)))))
set_option maxRecDepth 8192 in
def r2478 := fixed (E (RES (SW r2252) (E r2252))) (.win ⟨0x4200220012000a0000000000000000000000000000000000000000007c0002,0x80000000000000000500000000000000000000000000000000000400820000⟩) rfl
def r2479 := SW (RNS r1342 (N (RNS r2272 r2270)))
set_option maxRecDepth 8192 in
def r2480 := fixed (N (RNS r1314 (N (RNS (SW (RNS r785 r2268)) (N (RNS r386 r2268)))))) (.win ⟨0x1e0010001000100010001000100010001000100010000005fe04a405e200,0x100000001000000000000000000000000000000000020056a000000010a0002⟩) rfl
set_option maxRecDepth 8192 in
def r2481 := fixed (N (RENS r27 r28 (N (RNS r2203 (SW (RN (N (RENS r385 r386 (N (RNS r1556 (N (RNS (SW (RNS r1057 (N (RNS r1077 r1944)))) (N (RNS r1196 (N (RNS r1218 r1944)))))))))))))))) (.win ⟨0x20f000800080008000800080008000800080008002800006fff255e3fff0,0x840001008000001000000010000000000000002000406d5580000000c0000⟩) rfl
def r2482 := SW (RENS r1 (N (RENS r187 r185 r2480)) r3)
set_option maxRecDepth 8192 in
def r2483 := fixed (RES r2280 r2281) (.lose ⟨0x1000100010001000100010011000900050000000000000000000000000000,0x100020000000000002800000000000000000010000⟩) rfl
def r2484 := RNS r2282 (N r2279)
def r2485 := E r2483
def r2486 := SW r2483
def r2487 := E (REN r2093 (E (RN (N (RNS r2216 r2088)))))
set_option maxRecDepth 8192 in
def r2488 := fixed (RNS (SW (RNS (N (RENS r1414 r1785 r1786)) (N (RN (N (REN (N (REN (N (REN (N (REN (N r1217) (E r1217))) r1708)) r1720)) r1781)))))) (N (RNS r1658 (N (RN (N (REN (N (REN (N (REN (N (REN (N r1216) (E r1216))) r1708)) r1720)) r1781))))))) (.lose ⟨0xc0000000000000000000000000000000016a812f403a800bc00f800ac0038000,0x200000000000000000000000016a8000020000c020000010201000042002⟩) rfl
set_option maxRecDepth 8192 in
def r2489 := fixed (SW (RNS r265 (E (RS (SW (RENS r2280 r784 r2281)))))) (.win ⟨0x4000a00090000000300020002000200020002000200220012000a0000002f002,0x8010001000008000000080000000000000000020004000000000002d0000004⟩) rfl
set_option maxRecDepth 8192 in
def r2490 := fixed (SW (RNS (N (RENS r1414 r1992 r1993)) (N (RN (N (REN (N (REN (N (REN (N (REN (N r1464) (E r1464))) r1901)) r1843)) r1990)))))) (.win ⟨0x8000c0000000000000000000000000000000016a812f403a800bc00f800ac008,0x20050000200000000000000000000000016a8000020000c02000001020000010⟩) rfl
set_option maxRecDepth 8192 in
def r2491 := fixed (RNS (SW (RNS r1000 (N (RNS r1098 (N (RNS r200 (N (RNS (SW (RNS (SW (RNS r128 (N (RN (E (RN r99)))))) r257)) (SW (RENS (SW r1742) r463 r281)))))))))) (N (RNS r185 (N (RNS r869 (SW (RENS (SW (RES (E (RENS r51 r57 (SW r2117))) r1847)) r1383 (E (RES (E (RENS r51 r57 (SW (RENS r1084 (SW (RNS (SW (RNS r1688 r1679)) (N (RNS r3 r1679)))) r1085)))) (SW (RENS r1197 r1688 r1679))))))))))) (.lose ⟨0xfe009e02de027e003e003e00160016000600360014001c00140000abfe8dfe00,0x1030100010401010100410021002100310041000100000020abfe0001100146⟩) rfl
def r2492 := N (RENS r1533 r1534 (SW (RNS (SW r2262) (N r2262))))
def r2493 := E (REN r124 r2492)
def r2494 := SW (RN (N (REN r2180 r2342)))
set_option maxRecDepth 8192 in
def r2495 := fixed (E (REN r2266 (E (REN r2059 r2130)))) (.win ⟨0x80004000200010000000f000000080004000200018000c00060002,0x1008001000000000000000008010000080100000000080004000200000000⟩) rfl
def r2496 := SW (RES (SW r2293) (E r2293))
set_option maxRecDepth 8192 in
def r2497 := fixed (SW (RES (SW (RE (SW (RE (SW (RES (SW (RES (E (RENS r254 r225 (SW (RENS (E (RENS r24 r510 (SW (RENS (SW (RES (SW (RES (E (RENS r56 r181 (SW (REN r197 r1244)))) (SW (REN r770 r608)))) r1081)) r323 r324)))) r323 r324)))) r2147)) r2339)))))) r328)) (.win ⟨0x5800680008007800780078006fc078006f807a006a007a006ff0000060002,0x8008000800004008400000080c0000080e000008040000080108000750880000⟩) rfl
set_option maxRecDepth 8192 in
def r2498 := fixed (RNS (SW (RNS r895 (E (RS (SW (RENS (E (RENS r51 r28 (SW (RENS r1084 (SW (RNS (SW (RNS r1432 (N (RN (E (RN (E (RN (E (RN (N (RENS r187 r185 r1066)))))))))))) r1673)) r1085)))) r1643 (N (RNS r1222 (N (RNS (SW (RN (N (REN r767 r957)))) r1136)))))))))) (N (RNS r331 (SW (RENS (SW (RES (E (RENS r51 r28 (SW (RENS r1084 r1891 r1085)))) r1734)) r1383 (E (RES (N (RE (E (RES r25 (E (RES r28 (SW (RNS (SW (RNS r1891 r1085)) (N (RNS (SW (RNS r1674 (N (RNS r3 r1433)))) (N (RNS r1674 (N (RNS r14 r1433)))))))))))))) r1734))))))) (.lose ⟨0xfc02bc0d7c05bc0078007c0028002c000c006c00280038002800016afdabfc00,0x20d02100208020202008000420040006200820002000000416afe00020402d6⟩) rfl
set_option maxRecDepth 8192 in
def r2499 := fixed (RES r2302 r2301) (.lose ⟨0x1000100010001000100010001000100090005000000000000000000000000,0x800100000000280000000000000010000⟩) rfl
def r2500 := E r2499
def r2501 := SW r2499
set_option maxRecDepth 8192 in
def r2502 := fixed (N (RNS (SW r2300) (N r2300))) (.win ⟨0x8000400001ffc0,0x20000000000000000000000000000000000000000000800100000000220000⟩) rfl
def r2503 := RN r2502
def r2504 := E (RS r2500)
def r2505 := E r2503
def r2506 := N r2503
set_option maxRecDepth 8192 in
def r2507 := fixed (N (RNS r2304 r2305)) (.win ⟨0x1400120001000080004000200010000800040000001c000,0x2000000000000140000002000080000000000000000000000000000020020000⟩) rfl
def r2508 := SW (RNS r114 r2504)
def r2509 := E (RNS r2502 r123)
set_option maxRecDepth 8192 in
def r2510 := fixed (RS (E (RS (SW (RENS r26 r2507 r25))))) (.lose ⟨0x1700000004000400040000050004800040002000100008000400020001000,0x802000008000000000080502000008000200000000000000000000000010002⟩) rfl
def r2511 := SW r2510
def r2512 := E (RES r1981 r2407)
def r2513 := SW (RNS (SW r2306) r2307)
def r2514 := SW (RNS r2513 r3)
def r2515 := SW (RE r1381)
set_option maxRecDepth 8192 in
def r2516 := fixed (E (RS (E (RS (SW (RENS r2325 r1927 r2143)))))) (.win ⟨0xf82eb400fe18ef68ada800000a00090000800040002000108008c0042002f02,0x1044102010060000100005ed4000010000500008000408001400100001021084⟩) rfl
def r2517 := SW (RES (SW (RES r2511 r802)) r814)
set_option maxRecDepth 8192 in
def r2518 := fixed (SW (RES (SW (RE (SW (RE (SW (RES (SW (RES (E (RENS r254 r225 (SW (RENS (E (RENS r24 r510 (SW (RENS r1728 r323 r324)))) r323 r324)))) r2147)) r2339)))))) r328)) (.win ⟨0x5800680008007800780078006fc078006f807a006a007a006ff8000060002,0x8008000800004008400000080c0000080e000008040000080088000750480000⟩) rfl
set_option maxRecDepth 8192 in
def r2519 := fixed (SW (RNS r785 (N (RNS r2043 (N (RNS r302 (N (RNS r2401 r637)))))))) (.win ⟨0xd008fc002c0008000c00080008000800080008000800080008000800000afc08,0x211000402000200000002000000000000000000000000000000100abc000000⟩) rfl
def r2520 := RN (N (REN (N (REN r25 r2040)) r2443))
set_option maxRecDepth 8192 in
def r2521 := fixed (RES r2316 r2317) (.lose ⟨0x1bf500000000000000000000000000001000180004001e0010001f801ac01fa8,0x20000d5a80000000000000000000100028002000020020000180204000092000⟩) rfl
def r2522 := SW r2521
set_option maxRecDepth 8192 in
def r2523 := fixed (SW (RE (SW (RE (SW (RE (E (RENS r2316 r201 r2317)))))))) (.win ⟨0x3f08b584bf52b7ea00000000000000000000000000002000300008003c0e2000,0xc0900018400040005ab500000000000000000000200050004000040240100300⟩) rfl
set_option maxRecDepth 8192 in
def r2524 := fixed (E (RS (E (RS (E (RS (SW (RENS r2316 r374 r2317)))))))) (.win ⟨0x88024fc22d600fd4edfa800000000000000000000000000008000c0002000f02,0xc4102400041000100016ad4000000000000000000008001400100001029004⟩) rfl
set_option maxRecDepth 8192 in
def r2525 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r2316 r327 r2317)))))))))))) (.win ⟨0x3c08a004bf02b580bf52b7ea0000000000000000000000000000200030000810,0xc000030040804010400040005ab5000000000000000000002000500040100420⟩) rfl
def r2526 := SW (RE (SW (RE (SW (RE r2525)))))
set_option maxRecDepth 8192 in
def r2527 := fixed (RENS (SW (RES (SW (RES (SW (RE (E (REN (E (RENS r103 (N (RENS (E (RENS r124 (N (RNS (SW (RNS r2256 r3)) (N (RNS r2256 r192)))) r123)) r192 r177)) r328)) r612)))) r1249)) r31)) (E (REN (SW (RES (SW (RES r1279 r66)) (E (RES r1279 (E (RES r612 (E (RE (E (REN (N (REN r105 (E (REN r609 (E (RN (N (RNS (SW r119) r121)))))))) (E (REN r491 (N (RENS (E (RNS r180 r325)) r23 r24)))))))))))))) (E (RE (SW r1684))))) r124) (.lose ⟨0xff007f407fe0504000000000000012800a4006200210030042f06c007f807e,0xc100408020000087b028200000128020000000000000004008ac009008800080⟩) rfl
def r2528 := SW (RNS (SW (RNS r1161 r2500)) r1082)
def r2529 := SW (RNS (SW (RNS (SW (RNS r1105 r1120)) r2500)) r1082)
def r2530 := SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r2316 r968 r2317)))))))))))))
def r2531 := E (RES r2325 (E r2324))
set_option maxRecDepth 8192 in
def r2532 := fixed (E (RENS r1802 r1911 r2429)) (.win ⟨0x400e400e000f800a8000000000000000000000000000000fc005400ff809400a,0x80008010a0000010000540000000000000000000000040100000081000000c10⟩) rfl
set_option maxRecDepth 8192 in
def r2533 := fixed (SW (RNS (SW (RNS (SW (RNS (SW (RN (N (REN r1094 (E (RE (E (RES r742 (E (RE r799)))))))))) r1120)) r2500)) r1082)) (.win ⟨0xa000f0004000400040004000400040004000400040024001400002d6a25ad240,0x9210000080000000000000000000000000000020004000002d6a0000000048c⟩) rfl
def r2534 := SW (RES r1381 (E (RES (N (RE (N (RE r1581)))) r2417)))
set_option maxRecDepth 8192 in
def r2535 := fixed (SW (RE (SW (RE (SW (RES (SW (RES (E (RENS r223 r225 (SW (RENS (E (RENS r24 r259 (SW (RENS r1728 r929 r930)))) r929 r930)))) (SW (RENS (E (RENS r541 r673 r2145)) r323 r324)))) (E (RES r1791 (SW (RENS (E (RENS r541 r1897 r2145)) r323 r324)))))))))) (.win ⟨0x680008007800780078006fe078006fe07a006a007a006ff80000400020000,0x8008000040084000000802000008030000080100000800880007504800000000⟩) rfl
set_option maxRecDepth 8192 in
def r2536 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r2316 r1460 r2317)))))))))))))))))) (.win ⟨0x2014b01e8804bc0ea000bf0ab584bf52b7ea0000000000000000000001500068,0xd000402044004010430040904018400040005ab5000000000000015002082080⟩) rfl
def r2537 := SW (RES r2535 r328)
set_option maxRecDepth 8192 in
def r2538 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r2316 r1485 r2317)))))))))))))))))) (.win ⟨0x2010b01a8814bc0ea000bf0ab584bf52b7ea0000000000000000000001540032,0xd000400044204010430040904018400040005ab5000000000000015402002080⟩) rfl
set_option maxRecDepth 8192 in
def r2539 := fixed (SW (RNS (SW (RNS (SW (RNS (SW (RN (N (REN (N r1387) (E r1387))))) r1162)) r2500)) r1082)) (.win ⟨0xa000f0004000400040004000400040004000400040024001400006b5a2d6b200,0x9010000080000000000000000000000000000020004000006b5a8000000056a⟩) rfl
set_option maxRecDepth 8192 in
def r2540 := fixed (SW (RNS (N (RENS r27 r28 (N (RNS (SW (RNS r1994 (SW (REN r1 (N (RENS r301 r266 r2208)))))) (N (RNS r386 r2292)))))) r26)) (.win ⟨0x108d7809402058200000100010001000100010001000100002fffb7ad2ffa8,0x500003604048040041020000000000000000000000022f6ac000000040000⟩) rfl
def r2541 := SW (RNS (SW (RNS r1161 (SW (REN r2526 r1146)))) r1082)
set_option maxRecDepth 8192 in
def r2542 := fixed (N (RENS r1551 r1552 (N (RNS (SW r1788) (N r1788))))) (.win ⟨0x52804a404620420043e002,0x1001000000000000000000000000000000000052800000000000000010800024⟩) rfl
def r2543 := E (RES (SW (RE (E (REN r347 r2193)))) r2407)
def r2544 := N (RNS (N (RES r123 r122)) (SW (RENS r1957 (N (RENS r385 r186 r202)) r1956)))
set_option maxRecDepth 8192 in
def r2545 := fixed (N (RENS r1967 r1968 (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RE (E (RE r1961)))))) r610)) r257)) (SW (RENS r124 (SW (RN (N (REN (E (RN r2184)) r145)))) r123)))))) (.win ⟨0x20143014201420142014000400000000000000000000000000155016c015f014,0x800000008000000402010080002000000000000000000155000000008000000⟩) rfl
def r2546 := SW (RENS (SW (RES (SW (RES (SW (RES (SW (RES r1936 (N (RN r49)))) r2151)) r49)) r2370)) r48 r49)
def r2547 := RNS (SW r2353) (N r2353)
def r2548 := N r2547
set_option maxRecDepth 8192 in
def r2549 := fixed (SW (RNS (SW (RNS (N (RENS r395 r263 r2420)) r2078)) r1947)) (.win ⟨0xa800fc0018001c001000100010001000100010001000100010000156fd1af400,0x201000002000000020000000000000000000000000000002156ac000220028c⟩) rfl
set_option maxRecDepth 8192 in
def r2550 := fixed (E (RES (SW (RES r2298 r2092)) (E (RES r260 r2297)))) (.win ⟨0x4060a020f020202094204a2025a016a00000000000000000000005000080c06,0x2081100100400c41024001c0000000000b5000000000000005000800c221000⟩) rfl
def r2551 := E (RENS r24 r3 r2550)
set_option maxRecDepth 8192 in
def r2552 := fixed (N (RENS r495 r284 (N (RNS r1046 (N (RNS (SW (RNS (N (RES r151 r324)) r905)) (N (RNS r386 (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RE (E (RE r522)))))) r2383)) r257)) (SW (RENS r1957 (SW (RN (N (REN (E (RN (E (REN r386 r522)))) r145)))) r1956)))))))))))) (.win ⟨0x400060004000400040004000400040004000400040004000096fe52fc03fe00,0x10000000100000000000000000000000000000000000896ab000000012c0000⟩) rfl
set_option maxRecDepth 8192 in
def r2553 := fixed (RES (SW (RES (SW (RS (SW (RENS (E (RNS r3 (SW (RENS r2116 r208 r27)))) r142 r143)))) r1649)) (E (RES (SW (RS (E (RES r455 r2276)))) (E (RS (E (RES r455 (E (RS (SW (RENS r2273 r375 (N (RN (N (REN (N (RN r1395)) r125))))))))))))))) (.lose ⟨0xc001e801ac034e01ef034f816fe30d6d6ab50000094a05290000800040002000,0x180014021204110210041020100c100010001d5a90000000029500008001c000⟩) rfl
set_option maxRecDepth 8192 in
def r2554 := fixed (RENS r701 (E (REN (N (RE (E (RES r123 r31)))) r325)) (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RE r403)))) (N (RN (E (RN r403)))))) r257)) (SW (RENS (E (RS (SW (RENS (E (RENS r2 r3 r2546)) (SW (RN r735)) r27)))) (SW (RN (N (REN r680 r145)))) r735))))) (.lose ⟨0xf0042000b0012000b40026013700a78277c137f0b6b4755aa0000055504ee046,0x2b080300020c000a0109020882080400100804080008000afd500000000880⟩) rfl
set_option maxRecDepth 8192 in
def r2555 := fixed (RNS (SW (RNS (SW (RN (N (REN r1658 (E (REN (N (REN (E (RENS r26 r767 r25)) (SW (RN r1777)))) (E (REN (SW (RES (SW (RE (E r1130))) (E (RE (N (RE r1117)))))) (N (RENS (N (REN (N (RE (E (RES (SW r1306) (E r1306))))) r1246)) r1542 r1777)))))))))) r1672)) r2377) (.lose ⟨0xde071f0056845fc25ded55b50000015541368015c01c0015c0079007d8008400,0x210820802048200c200020002bdfc00002002080000020201000280820022202⟩) rfl
def r2556 := SW (REN r2523 r2087)
set_option maxRecDepth 8192 in
def r2557 := fixed (RES (N (RE (E (RS (SW (RS (N (RS (N (RS (SW (REN r1815 r27)))))))))))) (E (RES (SW (RS (E (RES (SW (RS (N (RS (SW (REN r1811 r125)))))) r2276)))) (E (RS (E (RES (SW (RS (N (RS (SW (REN r1811 r1437)))))) (E (RS (SW (RENS r2273 (SW r1439) (N r1439)))))))))))) (.lose ⟨0x4003e8018c036e01af03af81efe3ad6d2ab5a000094a052900008000400a2000,0x980414021204110210041020100c100010001d5ad00000000295000a80114000⟩) rfl
set_option maxRecDepth 8192 in
def r2558 := fixed (SW (RNS (SW (RNS r2275 r2078)) (N (RNS r2275 r1943)))) (.win ⟨0xa800fc0018001c001000100010001000100010001000100010000015bc16b404,0x203000002000000020000000000000000000000000000002015ac0000200208⟩) rfl
def r2559 := REN (N r2359) (E r2359)
set_option maxRecDepth 8192 in
def r2560 := fixed (SW (RNS r2274 (N r2488))) (.win ⟨0xe000f0000000000000000000000000000000005aa04bd00ea002f003e002f000,0x8010000080000000000000000000000005aa000008000300800000408040000⟩) rfl
set_option maxRecDepth 8192 in
def r2561 := fixed (RNS (SW r2368) (N r2368)) (.lose ⟨0xf0000000000000000000000000000014001a0005000280014000a00050002000,0x80000000000000000000014002000200008000000000000000000000802⟩) rfl
def r2562 := N r2561
def r2563 := N (RN (N (REN r2474 (E (REN r1 (E (REN r2131 (E (REN r52 r2055)))))))))
def r2564 := SW (RES (SW (RES r2195 r1983)) r2412)
set_option maxRecDepth 8192 in
def r2565 := fixed (E (REN (N (REN (N (REN r2036 r1883)) r2250)) (E (REN (N (REN r2036 r1667)) r2250)))) (.win ⟨0x800000000000000000000000000000000000003e000010208810800ff8048002,0x14000000000000000000000000000000200401000a0400000040000000400⟩) rfl
set_option maxRecDepth 8192 in
def r2566 := fixed (E (RES (SW (RES (E (RNS r254 r123)) (N (RS (SW (RENS (SW (RE (E (REN (E (REN r324 (E (RN (N (RNS r480 r23)))))) (E (REN r176 r823)))))) r1743 r1744)))))) (E (RES (E (RNS r480 r123)) (SW (RENS (E (RENS r176 r823 r178)) r1954 r1955)))))) (.win ⟨0xb000e000fffef40000000000000000000000c0000000800040000000c0002,0x100010003000100017a0000000000000040010000200100000000200120000⟩) rfl
set_option maxRecDepth 8192 in
def r2567 := fixed (E (REN (N (REN (N (REN (N (REN r2051 r7)) r2108)) r1)) r2495)) (.win ⟨0x100008000400020000001e0000001000080004001f00018011c00960052,0x129020000000000000000100200001002000000001002080004020200000000⟩) rfl
def r2568 := N (RENS r1413 r1414 (SW (REN r2525 r2154)))
def r2569 := SW (RNS r2533 r2173)
set_option maxRecDepth 8192 in
def r2570 := fixed (SW (RES (SW (RE (SW (RE (SW (RES (SW (RES (E (RENS r254 r225 (SW (RENS (E (RENS r24 r510 (SW (RENS r2326 r323 r324)))) r323 r324)))) r2147)) r2339)))))) r328)) (.win ⟨0x5800680008007800780078006fc078006f807a006a007a006fff000060002,0x8008000800004008400000080c0000080e000008040000080018000750080000⟩) rfl
set_option maxRecDepth 8192 in
def r2571 := fixed (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r2098 r3)) (N (RNS r2098 r1972)))))) r2193)))) r2197)) (.win ⟨0x5800a8000000000000000000000000000000fc005400ff805500a1004000e,0x80000010000540000000000000000000000040100000081000000410a0010810⟩) rfl
set_option maxRecDepth 8192 in
def r2572 := fixed (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r2103 r3)) (N (RNS r2103 r1972)))))) r2193)))) r2197)) (.win ⟨0x5800a8000000000000000000000000000000fc005400ff805400a0004000e,0x80000010000540000000000000000000000040100000081000000410a0010010⟩) rfl
def r2573 := RS (E (RS (SW (RENS r2522 r374 r2318))))
set_option maxRecDepth 8192 in
def r2574 := fixed (N (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RN (N (REN r386 (E (RE (E (RES r123 (E (RE (E (REN r1 r755)))))))))))) r1162)) r2500)) r1082)) r2328)) (.win ⟨0x400070004000400040004000400040004002400140000296a252f202a001f000,0x8000000080000000000000000000002000400000296a0000000042c09020000⟩) rfl
set_option maxRecDepth 8192 in
def r2575 := fixed (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES (SW (RES r1341 (E r2196))) (E (RES r478 (E (RES (SW (RES r892 (N (RS (SW (RENS (SW (RES r1476 r1489)) (SW (RNS (SW (RNS r327 (SW (RES (SW (RE (E (REN (N r1711) r1712)))) (E (RE (N (RE (N (RE r1729)))))))))) (N (RNS r327 (SW (RES (SW r1872) r1873)))))) r1729)))))) r1900)))))))))))))) (.win ⟨0xe000b000e000e800f400ef00f500ea00ff00fd00ffc0f5e00000c0004000a,0x1000100010800000101010001008100810001004100210000fab1000020010⟩) rfl
set_option maxRecDepth 8192 in
def r2576 := fixed (RS (E (RS (SW (RENS r2522 r1268 r2318))))) (.lose ⟨0x240117e006b0f7ea46fd40000000000000000000000000020401060081004780,0x6208100803080008000356a000000000000000000204040a00080000810802⟩) rfl
def r2577 := SW r2576
def r2578 := E r2576
def r2579 := RNS (SW r2380) r2382
set_option maxRecDepth 8192 in
def r2580 := fixed (RES (SW r2381) r2383) (.lose ⟨0x1000100010001000100010001000100010001000100010000000000000000,0x20000800000010000⟩) rfl
def r2581 := E r2580
def r2582 := RE r2581
def r2583 := REN (N r2384) (E r2384)
set_option maxRecDepth 8192 in
def r2584 := fixed (REN (N r2385) (E r2385)) (.lose ⟨0x3ffc000020000,0x800000000000000000000000000000000000000000000044000000240000⟩) rfl
set_option maxRecDepth 8192 in
def r2585 := fixed (REN r2389 r2390) (.lose ⟨0x10001000100010001000100010001000000000000000000000001400120010,0x800000000000000000000000002000080000000000000014000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2586 := fixed (REN r2392 r2393) (.lose ⟨0x7ff00000400020000,0x800000000000000000000000000000000000000001080000008800000000⟩) rfl
def r2587 := E r2585
def r2588 := N r2586
def r2589 := E r2586
def r2590 := SW (RE r2589)
def r2591 := N (RN (E (RN r2587)))
set_option maxRecDepth 8192 in
def r2592 := fixed (REN (N r2394) r2396) (.lose ⟨0x20002000200020002000200000000000000000000000000028002400220020,0x800000000000000000400010000000000000000000280000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2593 := fixed (REN r2397 (E r2395)) (.lose ⟨0xffc000008000400020000,0x800000000000000000000000000000000000041000000210000000000000⟩) rfl
def r2594 := N r2592
def r2595 := E r2592
def r2596 := N r2593
def r2597 := E r2593
def r2598 := RE r2597
def r2599 := SW r2598
def r2600 := E r2598
def r2601 := SW (RES r2599 r2)
def r2602 := N (RNS r2533 r2328)
set_option maxRecDepth 8192 in
def r2603 := fixed (REN (N r2402) r2405) (.lose ⟨0x40004000400040000000000000000000000000000000500048004400420040,0x800000000080002000000000000000000000005000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2604 := fixed (RNS (SW r2403) (N r2403)) (.lose ⟨0xf000000000000000000000100008000400020001000080004000200010000000,0x80000000000001000200000000000000000000000000000000000000802⟩) rfl
def r2605 := E r2603
def r2606 := N r2604
set_option maxRecDepth 8192 in
def r2607 := fixed (E (REN r2406 (E r2404))) (.win ⟨0x3fe00000200010000800040002,0x1000000000000000000000000000000002040000010400000000000000000⟩) rfl
def r2608 := RE r2607
def r2609 := SW r2608
def r2610 := SW (RE r2609)
def r2611 := SW (REN r2607 r23)
def r2612 := REN (N r2413) (E r2413)
def r2613 := RNS (SW r2414) (N r2414)
set_option maxRecDepth 8192 in
def r2614 := fixed (RES r2417 r2418) (.lose ⟨0x5000000000000000000000000000000000000007f80000040002000100008,0x280000000000000000000000000000000808000004080000000010000⟩) rfl
def r2615 := SW r2614
def r2616 := E r2614
def r2617 := SW (RE r2615)
def r2618 := N (REN r2474 (E (REN r1 (E (REN r2131 r2265)))))
set_option maxRecDepth 8192 in
def r2619 := fixed (RES (SW r2422) (E r2422)) (.lose ⟨0x201010100810041002100110009000500000000000000000000000000000400,0x20002000200020000000000028000000000000000000004010800⟩) rfl
def r2620 := E r2619
def r2621 := SW r2619
set_option maxRecDepth 8192 in
def r2622 := fixed (SW (REN r2607 (SW (RN (SW (RN (SW (RN (SW (RN r716)))))))))) (.win ⟨0x2ff8000000000000000000000000000000000003fe8000420021001080084,0x4000017fc00000000000000000000000000000284010001040000000000000⟩) rfl
def r2623 := RN (N (REN (N r2423) (E r2423)))
set_option maxRecDepth 8192 in
def r2624 := fixed (RES r2425 (E r2424)) (.lose ⟨0x50000000000000000000000000000000000fe000000800040002000100008,0x280000000000000000000000000020100000101000000000000010000⟩) rfl
def r2625 := E r2624
def r2626 := RES r2427 r2428
def r2627 := N (RENS r612 r613 r2606)
set_option maxRecDepth 8192 in
def r2628 := fixed (RNS r2436 (N r2434)) (.lose ⟨0x800000000000000000000000000000a000900088008400820081000080000000,0x4000000000000000000000a0000000000000000000000100004000004002⟩) rfl
def r2629 := RES (SW r2435) (E r2435)
def r2630 := N r2628
def r2631 := SW r2628
def r2632 := RN r2630
def r2633 := RS r2631
def r2634 := E r2632
def r2635 := E r2633
def r2636 := RES (SW r2437) (E r2437)
set_option maxRecDepth 8192 in
def r2637 := fixed (N (RN (SW (RN r2631)))) (.win ⟨0x2800240022002100208020400020000001e000,0xd000000000000000000000280000000000000000000000400010000010020000⟩) rfl
def r2638 := N (REN (N r2439) r2440)
set_option maxRecDepth 8192 in
def r2639 := fixed (RNS (SW r2438) (N r2438)) (.lose ⟨0xe00000000000000000000000000000000000000a000900088008400820080000,0x1000000000000000000000000000000a0000000000000000000000101006⟩) rfl
set_option maxRecDepth 8192 in
def r2640 := fixed (RNS r2445 r2446) (.lose ⟨0x8000000000000000000000000140012001100108010400020001000080000000,0x400000000000000001400000000000000000020000800000000000004002⟩) rfl
def r2641 := N r2640
def r2642 := SW r2640
def r2643 := RN r2641
def r2644 := E r2643
set_option maxRecDepth 8192 in
def r2645 := fixed (RES (SW r2450) (E r2450)) (.lose ⟨0x11000900050000000000000000000000000000000000f80000008000400020,0x2800000000000000000000000000801000004010000010000⟩) rfl
def r2646 := SW r2645
set_option maxRecDepth 8192 in
def r2647 := fixed (E (REN (N r2453) r2454)) (.win ⟨0x800000000000000000000000000000000000003e000000208010800880048002,0x1400000000000000000000000000000020040000080400000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2648 := fixed (SW (RE (SW (RES (SW (RES r2375 r2)) (E (RES r1894 r2417)))))) (.win ⟨0xa800d800ec00d800aa000000000000000000000000000000f8006800ff004,0xc810000040100000201000055000000000000000000000008010000030100000⟩) rfl
set_option maxRecDepth 8192 in
def r2649 := fixed (REN r2349 (N (RENS (E (RENS r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r1087 r123)) (N (RNS r1087 (N (RNS (SW (RS (E (RS r551)))) r576)))))) r679)) r1244)))))) r2429)) r121 r122))) (.lose ⟨0x1f30150000000000000000000000000000001fa002801ff00a801fe01c801c,0x1000c020080a800000000000000000000000a020400010200000382000001020⟩) rfl
set_option maxRecDepth 8192 in
def r2650 := fixed (SW (RES r2375 (E (RES r2337 r2204)))) (.win ⟨0xe8005800a8000000000000000000000000000000f8006800ff004000a0004,0x8010000000100005400000000000000000000000801000003010000148100000⟩) rfl
set_option maxRecDepth 8192 in
def r2651 := fixed (N (REN (E (RENS r1762 r1761 (E (RES (SW (RE (E (RN r2371)))) (E (RE (N (REN r2371 r1762)))))))) r323)) (.win ⟨0x14000000100008000400020000001e000c001c801fe004801e800e8015f00c,0xc820001a00200000000000000001002000008020202000001020000010200000⟩) rfl
def r2652 := SW (RENS r1358 r2642 r1357)
def r2653 := N (RNS r2513 (N (RNS r2001 r2307)))
def r2654 := N (REN (N r2465) r2466)
def r2655 := REN r2468 r2469
set_option maxRecDepth 8192 in
def r2656 := fixed (RS (E (RS (SW (RENS r2522 r1927 r2318))))) (.lose ⟨0x40177e006b0c7ea46fd40000050004800040002000100008400460021001780,0x86208100803080008000356a000008000280004000204000a00080000810802⟩) rfl
set_option maxRecDepth 8192 in
def r2657 := fixed (E (RENS r260 r261 (E (RES (SW r2470) (E r2470))))) (.win ⟨0x2028f024f822b400fe1eef68ada800000000000000000000050000808040c02,0x8100108410441020100600001000056d40000000000000500080082014001000⟩) rfl
def r2658 := RN (N (RNS (SW r2476) (N r2476)))
set_option maxRecDepth 8192 in
def r2659 := fixed (E (RENS (SW (RES r1981 r2)) (N (RENS (E (RENS r1802 r1911 r2124)) r121 r122)) r2512)) (.win ⟨0x3f002a0000000000000000000000000000003f0015003fe025003fc039003a,0x8000004080150000000000000000000000010040000020400000704000002040⟩) rfl
def r2660 := RES r2486 r2485
def r2661 := E r2660
set_option maxRecDepth 8192 in
def r2662 := fixed (N (RNS (SW r2484) (N r2484))) (.win ⟨0x2000100008000400001ffc0,0x60000000000000000000000000000000000200040000000000000000220000⟩) rfl
def r2663 := RN r2662
set_option maxRecDepth 8192 in
def r2664 := fixed (E (RS r2661)) (.win ⟨0x2000200020002000200020002000200220012000a00000000000000000002,0x2000400000000000050000000000020004⟩) rfl
def r2665 := SW (RNS r114 r2664)
set_option maxRecDepth 8192 in
def r2666 := fixed (SW (RS (E (RS (SW (RENS r2522 (SW (RNS (SW (RN (N (REN r28 r2087)))) r327)) r2318)))))) (.win ⟨0xbc0c200abf013587bf5237ea000002800240002000100008000420023001080,0xc4010431040804018400040001ab500000400010000000000200050004000040⟩) rfl
def r2667 := SW (RNS r786 r2664)
def r2668 := N (RNS r2665 r838)
def r2669 := E (RE (E (REN r2471 r2495)))
set_option maxRecDepth 8192 in
def r2670 := fixed (REN (N (REN r2358 (SW (RN (N (REN (N (REN (N (REN (E (RENS r326 (N (RES (E (RES (SW (RES (SW (RES (SW r794) (E r794))) r2)) (E (RES r1331 r326)))) r324)) r325)) r1542)) (E (REN (SW (RE r1846)) (N (RES r1246 r24)))))) r1771)))))) r2461) (.lose ⟨0x42df227212770a56007d001400130002,0x800180000000000000000000000042d58000000080000000858000008020000c⟩) rfl
set_option maxRecDepth 8192 in
def r2671 := fixed (RS (E (RS (SW (RENS r2325 r2507 r2143))))) (.lose ⟨0x7c175a007f0c77b456d40000050004800040002000100008400460021001780,0x822081008030000080002f6a000008000200000000004000a00080000810842⟩) rfl
def r2672 := SW r2671
def r2673 := E r2671
def r2674 := SW (RNS r2560 r2338)
set_option maxRecDepth 8192 in
def r2675 := fixed (REN r2509 r2487) (.lose ⟨0x1004100410040000000000000000000000000007c000020411001007ff021004,0x800020080802000000000000000000004008020014080000008800000088⟩) rfl
def r2676 := E r2675
def r2677 := N r2675
set_option maxRecDepth 8192 in
def r2678 := fixed (SW (RENS r12 (SW (RNS (SW (RNS (SW (RNS r2277 r2078)) (N (RNS r2277 (N (RNS r439 (N (RNS r901 (SW (REN r1956 r1034)))))))))) (SW (RENS r2096 r1945 (E (RS (SW (RENS r932 r1685 r1700)))))))) r28)) (.win ⟨0x7f01ff029f001f001f000600070004000400040004000400040000057f05ff00,0x820084008140802080008000000080000000000000000008057f00000a0082⟩) rfl
def r2679 := SW (RNS r2274 (E (RS (SW (RENS r2311 r2090 r2091)))))
set_option maxRecDepth 8192 in
def r2680 := fixed (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 r2678)) r3)))))) r327)) (.win ⟨0x83f8dff814f800f800f8003000380020002000200020002000200002abfb7ff8,0x5000420040a04010400040000000400000000000000000042abfc00040004⟩) rfl
set_option maxRecDepth 8192 in
def r2681 := fixed (N (RNS (SW (RN (N (RENS r28 r151 (SW (RENS r1 (N (RENS r189 r25 r2678)) r3)))))) r327)) (.win ⟨0x29f001f001f000600070004000400040004000400040000557f6fff507f1bff0,0x4008140802080008000000080000000000000000008557f800000008000a0008⟩) rfl
set_option maxRecDepth 8192 in
def r2682 := fixed (SW (RNS r1980 (N (RNS r1543 (N (RNS r200 (N (RN (SW (RNS r1000 (SW (RNS (N (RENS r203 r130 r2544)) r1845)))))))))))) (.win ⟨0xcec0ffe0220003e00040004000400040004000400040004000400040000affe8,0x15000008101400001000000000000000000000000000000000008aafa00010⟩) rfl
def r2683 := REN r2506 r2505
def r2684 := N r2683
set_option maxRecDepth 8192 in
def r2685 := fixed (SW (RENS r2501 r483 r2500)) (.win ⟨0xe00080008000800080008000800080008000800480028000000140012000,0x1000000010000000000000000000000000000004000800000001400000020000⟩) rfl
def r2686 := N (RENS r145 r151 r2685)
def r2687 := SW (RNS (SW (RNS r2313 r1853)) (N (RNS r2313 (SW (REN r1621 r2443)))))
set_option maxRecDepth 8192 in
def r2688 := fixed (RES (SW (RES (SW (RES (SW r2157) r1649)) (E (RES r29 (E r2157))))) (SW (RENS (E (RENS r89 r95 r2546)) r1393 r27))) (.lose ⟨0x2003c001e8016c026e016f04ef826fe16d68eab54000094a0529000080004014,0xc0081800140212041106100810201008100010001d5ab0000000029500158020⟩) rfl
set_option maxRecDepth 8192 in
def r2689 := fixed (SW (RNS r1980 (N (RNS (SW (RNS r1535 (N (RNS (SW (RNS (N (RES r36 r930)) r3)) (N (RNS r185 (SW (RNS (N (RENS r187 r185 r2544)) r1845)))))))) (N (RNS r200 (N (RNS (SW (RNS r1000 r3)) (N (RNS r185 (N (RNS r869 (SW (RENS (SW (RS r1847)) r1383 (E (RS (SW (RNS r1688 r1246)))))))))))))))))) (.win ⟨0xf7e0ffe00be003e001e0004000400040004000400040004000400040000affe8,0x15001000100410021000100080000000000000000000000000008abfe00010⟩) rfl
set_option maxRecDepth 8192 in
def r2690 := fixed (N (RNS r28 (N (RNS r2682 r1724)))) (.win ⟨0x110001f000200020002000200020002000200020002000200005fff6e761fff0,0x4080a000008000000000000000000000000000000000045ffd80008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r2691 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS r1490 (E (RES r2119 (SW (RENS (E (RNS r28 (SW (RENS (E (RNS r3 (SW (RENS r2116 r48 r49)))) r1639 r27)))) r1632 r1633)))))) r1845)) r2215)) (N (RNS (SW (RNS (SW (RNS (SW (RNS r1494 r1917)) (N (RNS (E (RN (E (REN (E (REN r1 r386)) r595)))) r1917)))) r1845)) (N (RNS r1036 (N (RNS r1730 (N (RNS (E (REN r1036 (E (REN r594 r595)))) r1917))))))))) (.lose ⟨0xfc00a40075003d806dc02de07df02dfc55adad56b4000017d413f8137c01f800,0x103000280424082204200820402018200020002bfde0000000224000a0202⟩) rfl
def r2692 := SW (RNS (SW r2520) (N r2520))
set_option maxRecDepth 8192 in
def r2693 := fixed (E (RES r2522 (E r2521))) (.win ⟨0x3f5237ea00000000000000000000000000002000300008003c0020003f003582,0x400040001ab50000000000000000000020005000400004004000030040820010⟩) rfl
def r2694 := E (RES r27 r2693)
set_option maxRecDepth 8192 in
def r2695 := fixed (N (RENS (N (REN (N (RE (E (RES (SW (RES r1444 r1274)) r1746)))) r2173)) r2211 (N (RNS (SW (RNS (SW (RNS r2190 r610)) r257)) (SW (RENS r124 r2411 r123)))))) (.win ⟨0x2014301420142017a00400040004000000000000000000000015f016c015f016,0x80100200820802040005000000a000200000000000000155000000008000000⟩) rfl
def r2696 := SW (RES (SW (RES r2650 r2)) r1844)
set_option maxRecDepth 8192 in
def r2697 := fixed (RENS r2214 (E (REN r2172 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r1078 r123)) (N (RNS r1078 (SW (RENS r25 r608 r323)))))) r1280)) r1743)))))) (E (RES (SW (RES (SW (RES (SW (RE (E (RN (N (RN r2179)))))) r609)) r253)) (SW (RENS (SW (RE (E (REN r141 (N (RE r2392)))))) r121 r122))))) (.lose ⟨0xf0700070005f80540000000000000000000000000000007e002a007ff02a004,0x50000088080000080402a0000000000000000000000020080000010800000188⟩) rfl
set_option maxRecDepth 8192 in
def r2698 := fixed (SW (RE (E (REN (N (REN (N (RN (SW (RNS (SW (RN (N (REN r1963 r2111)))) (N (RN (E (RN r1963)))))))) (E (RN (N (RNS r1955 (SW (RN r2332)))))))) r2397)))) (.win ⟨0x28000000000000000000000000000000f8006800ffc04000a0004000e0004,0x8000000140000000000000000000000080100000241000014210000100100000⟩) rfl
def r2699 := SW (RE (E (REN r2415 (E (REN (E (RENS r1976 r1977 (E (RE r1970)))) r2452)))))
def r2700 := N (RE (E (RES (SW (RES r2537 (E (RES r2535 r1743)))) r124)))
set_option maxRecDepth 8192 in
def r2701 := fixed (N (RNS r1094 (N (RNS r1398 (SW (RENS (E (RES (E (RES r14 (SW (RENS (SW r2372) (SW r1648) (E r2372))))) (SW (RENS (E (RENS (N (REN r39 r25)) (E (REN r39 (E r22))) (E (RS (E (RES (SW r2152) (E r2152))))))) r1393 r27)))) r1228 r1390)))))) (.win ⟨0x202ab003e000f400a60097008780b7c107f0a6b4655aa00006b552d6e201f000,0x84000140c000a01090008810801001208040000080006bd580000000d6a012a⟩) rfl
set_option maxRecDepth 8192 in
def r2702 := fixed (N (RNS r2549 (N (RNS r439 (N (RNS (N (RENS r145 r151 r2420)) (SW (RENS r1746 r1458 r1745)))))))) (.win ⟨0x18001c001000100010001000100010001000100010000156fd1af403a801fc00,0x2000000020000000000000000000000000000002156ac000220028c02020000⟩) rfl
set_option maxRecDepth 8192 in
def r2703 := fixed (N (RNS (SW (RNS (SW r2167) (N r2122))) (SW (RENS (E (RES (SW (RS (N (RS (N (RS (SW (RENS r1187 r2068 r1898)))))))) (E (RS (SW (RENS r1404 (N (RS (N (RNS (SW (RNS r1718 r1737)) (N (RNS r517 (SW (REN r983 r1855)))))))) r1405)))))) r2053 (E (RES r1616 (E (RES r1312 r2338)))))))) (.win ⟨0xdc037c01fc00fc00fc007c007c005c087c06bc0adc000015fc16fc05fc01fc00,0x2040202020102010200820082088212820002100215fe000020020802020202⟩) rfl
set_option maxRecDepth 8192 in
def r2704 := fixed (N (RNS (SW (RNS r27 (N (RS (SW (RES (SW (RES (SW (RE (E (REN r2064 r27)))) r328)) (SW (REN r328 r1)))))))) (N (RNS r28 (N (RS (SW (RES (E (RES r2284 r2285)) (SW (REN (E (REN (N (REN r2165 r1)) (E (REN r2165 (E (RE r2284)))))) r1)))))))))) (.win ⟨0x8015500b700556000000000000000000000000e0000000f1004280a10051c028,0x1000000002000002ab000000000000000020010000110102000c010040020000⟩) rfl
set_option maxRecDepth 8192 in
def r2705 := fixed (SW (RNS (SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW (RE r2500)) r584)))) r2500)) r1082)) r2173)) (.win ⟨0x4000f800a800a000a000a000a000a000a000a000a001a000a000002950257800,0x401000004000400000000000000000000000001000200010029500000400012⟩) rfl
def r2706 := RES (SW r2441) (E r2441)
set_option maxRecDepth 8192 in
def r2707 := fixed (N (RNS (SW (RNS r2436 r1589)) r2630)) (.win ⟨0x800080108008800480028000005000480044004200410040800040000001c000,0x2010002000000000000000514000000000000000000000800020000020020000⟩) rfl
set_option maxRecDepth 8192 in
def r2708 := fixed (N (RNS r236 (N (RNS r2558 (SW (RENS (E (RES (SW (RS (N (RS (N (RS (N (RNS r1899 (N (RNS r517 r1906)))))))))) (E (RS (SW (RENS r1327 (N (RS r2161)) r1328)))))) r2053 (E (RES r1431 r2102)))))))) (.win ⟨0x2e00be00fe007c002e002c002a0028002e000800080000aafe8f7e02f601fe00,0x10001010100810000004100400041004000010010aafe000110014401020100⟩) rfl
def r2709 := SW (RNS (SW (RNS r2436 r1819)) r2630)
set_option maxRecDepth 8192 in
def r2710 := fixed (RS (E (RS (SW (RENS r2522 r2507 r2318))))) (.lose ⟨0x40177e006b0c7ea46fd40000050004800040002000100008400460021001780,0x86208100803080008000356a000008000200000000004000a00080000810802⟩) rfl
def r2711 := E r2710
set_option maxRecDepth 8192 in
def r2712 := fixed (RES (E (RES (SW (RES (SW (RES r1701 r533)) (E (RES r788 (SW (RENS r1377 r252 r1642)))))) (SW (RENS r1949 r82 r83)))) (SW (REN (SW (RES (E (RENS (SW r2236) (E (REN (N (REN (N (REN (N (REN r100 r54)) r197)) r23)) (E r1159))) (E r2236))) (E (RES (SW (RES (SW r2149) (E r2149))) (E (RES (SW r2148) (E r2148))))))) r24))) (.lose ⟨0x603f0037c03fc03f403f403ff80000000000003000000020000000300038002e,0x804030000040204000400840001ea40000100040000800400010004800476040⟩) rfl
set_option maxRecDepth 8192 in
def r2713 := fixed (RNS r1730 (SW (RENS (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES r1936 (N (RN r1608)))) r2151)) r1608)) r2370)) r1607)) (E (RES (SW (RES (E (RNS r3 (SW (RENS r2155 r11 r27)))) r2)) (E (RES r125 r2370)))))) (SW r1588) r1595))) (.lose ⟨0xe000000268014c02ee016f04ef826fe16d68eab5400000aaa09fc08ae008c000,0x218041402120411061008102010081000100015faa0000000110000501006⟩) rfl
set_option maxRecDepth 8192 in
def r2714 := fixed (RES (N (REN r478 r484)) (SW (RENS (SW (RES (SW (RES r1603 (E (RES r1052 r1326)))) r1838)) r609 (N (RNS (N (RES r2 r122)) (SW (RENS (SW r2067) (SW (RNS (SW (RNS (SW (RS (SW (REN (E (REN r2345 (E (RE r2069)))) r1)))) (N (RS (SW (REN (E (RE r2345)) r1)))))) (SW (REN r2345 r121)))) r2069))))))) (.lose ⟨0x7c0f000fe00fc00fef0fea0ffde0000800040000000c00000008000e00024008,0x801002100010011000100030000ffeb00000000200100002001200104001a410⟩) rfl
set_option maxRecDepth 8192 in
def r2715 := fixed (E (RENS r2349 (N (RENS r2532 r121 r122)) r2512)) (.win ⟨0x3e002a0000000000000000000000000000003f0015003fe025003fc039003a,0x8000004000150000000000000000000000010040000020400000704000002040⟩) rfl
def r2716 := N (REN r2715 r23)
def r2717 := E (RENS r2198 (N (RENS r2532 r323 r324)) (E (RES r2195 r2407)))
set_option maxRecDepth 8192 in
def r2718 := fixed (SW (RNS (SW (RNS (SW (RNS r2073 r2016)) (N (RNS r2073 r2227)))) r2631)) (.win ⟨0x2000f00000003000000000000000000000000000001540132011101180115010,0x809000008004000080000000000000000000015400000000000000008020020⟩) rfl
set_option maxRecDepth 8192 in
def r2719 := fixed (SW (RNS r785 (N (RNS r2489 (N (RNS r302 (N (RNS r2665 r637)))))))) (.win ⟨0xd008fc002c0008000c00080008000800080008000800880048002800000afc08,0x211000402000200000002000000000000000000800100000000000abc000000⟩) rfl
def r2720 := SW (RES r2572 r2543)
set_option maxRecDepth 8192 in
def r2721 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS r1161 (SW (REN r2156 r1146)))) r1082)) (E (RES (SW (RES r1590 (E (RS (SW (RENS r2295 r844 r845)))))) (E (RES r58 (E (RS (SW (RENS (SW (RES (E (RNS r151 (E (RS (E (RS (E (RS (SW (REN r2128 r191)))))))))) (SW (REN r753 r1877)))) r1204 r1205)))))))))) (N (RNS (SW (RNS (SW r2164) r1082)) (N (RNS r439 (N r2164)))))) (.lose ⟨0xf805b800f800fb003805bbc4ea04fbe0fb58cae57b54b800002bf82de801f808,0x400040205010405844204010429040b04050400040005abfc000050041e0412⟩) rfl
def r2722 := RES r2672 r2516
set_option maxRecDepth 8192 in
def r2723 := fixed (REN r2638 (E (REN (N (REN r2232 r1667)) r2440))) (.lose ⟨0x400040000000000000000000000000000000001f0000081044084007fc024000,0x800020000000000000000000000000010020080050200000020000000200⟩) rfl
def r2724 := E r2723
set_option maxRecDepth 8192 in
def r2725 := fixed (RENS r27 r28 (E (RES (E (RNS r122 r2173)) (E (RES (SW (RES (E (RNS r144 r1745)) r2)) (E (RES r377 (E (RES r1347 (E (RES r478 (E (RES (E (RNS r740 r931)) (SW (RES (E (RENS r778 r1092 (E (RES r336 (SW (RENS r726 (SW r2120) (N r2120))))))) r1844))))))))))))))) (.lose ⟨0x70007000580070005800500070007c005401740077ff54000000400070000,0x800800000008000840080008400840080018002800080008000ea00900080000⟩) rfl
set_option maxRecDepth 8192 in
def r2726 := fixed (N (RNS r28 (N (RNS (SW (RNS r1980 (SW (RENS r1 (N (RENS r203 r130 r2480)) r3)))) (N (RNS r185 (N (RNS r1790 (N (RNS r2479 (N (RNS r488 (N (RNS (SW (RNS r895 r2268)) (N (RNS (SW (RNS (N (RES r549 r324)) r905)) r2268)))))))))))))))) (.win ⟨0x10f010800080008000800080008000800080008000800005fff6fd61fff0,0x800002008080000000000000000000000000000000105ef580008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r2727 := fixed (N (RNS (SW (RN r2618)) r2563)) (.win ⟨0x2140112009100508000c000600030001800100018000,0x4000000000000000214040000000000000000290000800040002000240020000⟩) rfl
set_option maxRecDepth 8192 in
def r2728 := fixed (N (RNS (SW (RNS (SW (RNS r128 (E (RES r2501 r2500)))) r257)) (SW (RENS r2302 r463 r2301)))) (.win ⟨0x400060004000400040004000400040004000400240014000000aa0098001e000,0x10000000100000000000000000000000000200040000000aa000001010060000⟩) rfl
set_option maxRecDepth 8192 in
def r2729 := fixed (RNS (SW (RNS r714 (N (RNS r2312 (N (RNS r185 (N (RNS r2508 r596)))))))) (N (RNS r331 (N (RNS (SW (RNS r287 (E (RS (SW (RENS r2086 r603 r2085)))))) (N (RNS r185 (N (RNS (SW (RNS r567 r2504)) r747))))))))) (.lose ⟨0xfc002c0008000c00080008000800080008000800080048002800012afca3f000,0x2000200000002000000000000000000000040008000012afe0000040252⟩) rfl
set_option maxRecDepth 8192 in
def r2730 := fixed (RENS r51 r57 (SW (RENS r12 (SW (RNS (SW (RNS (SW (RNS r2168 (E (RES (SW (RES r1590 (E (RS (SW (RENS r2207 r844 r845)))))) (E (RES r58 (E (RS (SW (RENS r2207 r1204 r1205)))))))))) (N (RNS r2168 (N (RNS r439 (N (RNS r901 (SW (REN r2146 r1034)))))))))) (SW (RENS r2096 r1945 (E (RS (SW (RENS r2207 r1685 r1700)))))))) r28))) (.lose ⟨0xff803f80ff815f800fa00fb003885bbc4ebe4cad0ebf8cbbdaab6a00000abf8a,0x45004100420060a05010405844204210419040b04050400040005fbf800014⟩) rfl
def r2731 := SW (RNS (SW (RNS (N (RENS (N r865) r868 r2685)) r2335)) (N (RNS (E (RN (N (RES r859 r609)))) r2328)))
set_option maxRecDepth 8192 in
def r2732 := fixed (E (RENS r260 r261 (E (RES (SW r2573) (E r2573))))) (.win ⟨0x2028f0248022fc00d61efd48dfa800000000000000000000050000808040c02,0x8100100400c4102010061000100006ad40000000000000500080082014001000⟩) rfl
def r2733 := SW (RES r2571 r2622)
def r2734 := SW (RES r2572 r2611)
set_option maxRecDepth 8192 in
def r2735 := fixed (SW (RES r2572 (SW (REN r2607 r1)))) (.win ⟨0xe8005800ab000000000000000000000000000000fc005400ff805400a0004,0x801000001010000558000000000000000000000040100000081000000410a000⟩) rfl
def r2736 := SW (RES (SW (RES r2572 r2609)) r2)
def r2737 := SW (RES r2735 r2)
def r2738 := SW (RES r2572 r2622)
def r2739 := SW (RES r2738 r2)
def r2740 := RNS (SW r2579) (N r2579)
def r2741 := RES (SW r2580) r2581
def r2742 := REN (N r2583) (E r2583)
def r2743 := REN (N r2584) (E r2584)
def r2744 := REN (N r2585) r2587
def r2745 := REN r2588 r2589
def r2746 := N r2745
set_option maxRecDepth 8192 in
def r2747 := fixed (REN r2594 r2595) (.lose ⟨0x40004000400040004000000000000000000000000000500048004400420040,0x800000000000008000200000000000000000005000000000000000000000⟩) rfl
def r2748 := N r2747
def r2749 := E r2747
def r2750 := E (REN r2596 r2597)
def r2751 := RN r2748
set_option maxRecDepth 8192 in
def r2752 := fixed (RE r2750) (.lose ⟨0x7fe00000400020001000080004,0x2800000000000000000000000000000002080000010800000000000010000⟩) rfl
def r2753 := SW r2751
def r2754 := SW r2752
def r2755 := E r2752
set_option maxRecDepth 8192 in
def r2756 := fixed (RES r2599 r2600) (.lose ⟨0x50000000000000000000000000000000000000000003ff000002000100008,0x280000000000000000000000000000000000010400000084000010000⟩) rfl
def r2757 := E r2756
def r2758 := SW r2756
def r2759 := SW (RES r2754 r2)
def r2760 := SW (REN r26 r2748)
def r2761 := REN (N r2603) r2605
set_option maxRecDepth 8192 in
def r2762 := fixed (RNS (SW r2604) r2606) (.lose ⟨0xf800000000000000000000080004000200010000800040002000100008000000,0x40000000000000800100000000000000000000000000000000000000402⟩) rfl
def r2763 := N r2762
set_option maxRecDepth 8192 in
def r2764 := fixed (RES r2609 (E r2608)) (.lose ⟨0x5000000000000000000000000000000000000007fc0000040002000100008,0x280000000000000000000000000000000408000002080000000010000⟩) rfl
def r2765 := E r2764
def r2766 := SW r2764
set_option maxRecDepth 8192 in
def r2767 := fixed (RNS (SW r2613) (N r2613)) (.lose ⟨0xfc00000000000000000000000002000100008000400020001000080004000000,0x20000000000000000020004000000000000000000000000000000000202⟩) rfl
set_option maxRecDepth 8192 in
def r2768 := fixed (RN (N (REN (N r2612) (E r2612)))) (.lose ⟨0x14001200110010801040102010101000000,0x800000000000000000000140000000000000000000000000000002008082⟩) rfl
def r2769 := SW r2768
set_option maxRecDepth 8192 in
def r2770 := fixed (RES r2615 r2616) (.lose ⟨0x90005000000000000000000000000000000000000007f8000004000200010,0x28000000000000000000000000000000080800000408000010000⟩) rfl
def r2771 := SW r2770
def r2772 := E r2770
set_option maxRecDepth 8192 in
def r2773 := fixed (RES r2621 r2620) (.lose ⟨0x401020101010081004100210011000900050000000000000000000000000000,0x800000000000002000200020002000000000002800000000000000000010400⟩) rfl
def r2774 := E r2773
set_option maxRecDepth 8192 in
def r2775 := fixed (RNS (SW r2623) (N r2623)) (.lose ⟨0x800000000000000000000000000000a000900088008400820081008080000000,0x4000000000000000000000a0000000000000000000000000010000404002⟩) rfl
def r2776 := RES (SW r2624) r2625
def r2777 := RNS r2631 r2630
set_option maxRecDepth 8192 in
def r2778 := fixed (RES (SW r2629) (E r2629)) (.lose ⟨0x90005000000000000000000000000000001f8000001000080004000200010,0x28000000000000000000000080200000402000000000000010000⟩) rfl
def r2779 := SW r2777
def r2780 := N r2777
def r2781 := SW r2778
def r2782 := E r2778
set_option maxRecDepth 8192 in
def r2783 := fixed (N (RN r2779)) (.win ⟨0x2800240022002100208020400020000001e000,0x9000000000000000000000280000000000000000000000400010000010020000⟩) rfl
set_option maxRecDepth 8192 in
def r2784 := fixed (RES (SW r2636) (E r2636)) (.lose ⟨0x11000900050000000000000000000000000000000000fc0000008000400020,0x2800000000000000000000000000401000002010000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2785 := fixed (RNS (SW (RNS r1344 (N (RNS (SW (RNS r895 (N (RNS r2043 (N (RNS r185 (N (RNS r2401 r596)))))))) (N (RNS r825 (N (RNS (SW (RNS r287 (E (RS (SW (RENS r1746 r603 r1745)))))) (N (RNS r185 (N (RNS (SW (RNS r567 r2383)) r747)))))))))))) (N (RNS r488 (N (RNS (SW (RNS r895 (N (RNS r2043 (N (RNS r586 (N (RNS r2401 r838)))))))) r1896))))) (.lose ⟨0xff000b0002000300020002000200020002000200020002000200005aff6bfe00,0x800080000000800000000000000000000000000000045aff80008000b6⟩) rfl
def r2786 := SW (RENS r2774 r1375 r1378)
def r2787 := RNS r2642 r2641
set_option maxRecDepth 8192 in
def r2788 := fixed (N r2787) (.win ⟨0xa0009000880084008200010000800040000001c000,0x200000000000000000a000000000000000000100004000000000000020020000⟩) rfl
def r2789 := SW r2787
def r2790 := N (RNS r3 r2788)
set_option maxRecDepth 8192 in
def r2791 := fixed (N (REN (N r2643) r2644)) (.win ⟨0x2800240022002100208000400020001000000030000000200010000,0x8000028000000000000000000400010000000000000080040000800400000000⟩) rfl
def r2792 := SW (RN (SW (RN r2791)))
def r2793 := SW (RE (E (REN r2415 (E (REN r2651 r2452)))))
def r2794 := E (REN r2607 (N (RENS r2659 r23 r24)))
set_option maxRecDepth 8192 in
def r2795 := fixed (SW (RENS r12 (SW (RNS (SW (RNS (SW (RNS r2528 (E (RES (SW (RES r1590 (E (RS (SW (RENS r1416 r844 r845)))))) (E (RES r58 (E (RS (SW (RENS r1416 r1204 r1205)))))))))) (N (RNS r2528 r2328)))) (SW (RENS r2096 r1945 (E (RS (SW (RENS r1416 r1685 r1700)))))))) r28)) (.win ⟨0x7f01ff02bf001f001f000600070004000400040004002400140000057f05ff00,0x820084008140802080008000000080000000002000400000057f00000a0082⟩) rfl
set_option maxRecDepth 8192 in
def r2796 := fixed (N (RNS (SW (RN (N (RENS r28 r151 (SW (RENS r1 (N (RENS r189 r25 r2795)) r3)))))) r327)) (.win ⟨0x2bf001f001f000600070004000400040004002400140000557f6fff507f1bff0,0x4008140802080008000000080000000002000400000557f800000008000a0008⟩) rfl
def r2797 := RES (SW r2656) (E r2656)
set_option maxRecDepth 8192 in
def r2798 := fixed (SW (RNS r895 (N (RNS r2312 (N (RNS r265 (N (RNS r2508 r838)))))))) (.win ⟨0xd000fc002c0008000c00080008000800080008000800080048002800014afd28,0x295000002000200000002000000000000000000000040008000014abc000200⟩) rfl
def r2799 := SW (RES (SW (RES r2522 r2318)) r2693)
set_option maxRecDepth 8192 in
def r2800 := fixed (RNS (N (RENS r27 r28 (N (RNS (N (RES r256 r2172)) (N (RNS (SW (RNS r1787 (N (RNS (SW (RNS (N (RES r25 r1245)) (N (RNS r2272 r2269)))) (N (RNS r302 (N (RNS (SW (RNS (N (RES r57 r609)) r2268)) r2269)))))))) (N (RNS r386 (N (RNS r2479 r2290)))))))))) (SW (RES (SW r1028) r1042))) (.lose ⟨0x80f000804080408040804080408000801c80008000800006fff2fd63fff00000,0x4008000000000000000080000400200002000106bf580000000c0000000a⟩) rfl
set_option maxRecDepth 8192 in
def r2801 := fixed (E (RES (SW (RES r2572 r2)) (E (RES (N (REN r2106 (E r2105))) r2609)))) (.win ⟨0x3b0036002a8000000000000000000000000000003f0015003fe01500280036,0x40000080400015400000000000000000000001004000002040000010428000⟩) rfl
def r2802 := SW (RNS (SW (RNS (SW (RNS r2539 r2173)) r2574)) r2251)
set_option maxRecDepth 8192 in
def r2803 := fixed (N (RNS r2560 (N (RNS r2459 (N (RNS r2490 (N (RNS r1658 (N (RN (N (REN (N (REN (N (REN (N (REN (E (RENS r326 (N (RES (E (RES (SW (RES r200 r2)) (E (RES r200 r326)))) r609)) r325)) (E (REN (N (RE (E (RES (SW (RES r200 r155)) r611)))) r1246)))) r1901)) r1843)) r1990)))))))))))) (.win ⟨0x55bf46fd00fa002f003e002f002e001f000,0x80000000000000000000000055ab00008800a30080000040804000408020000⟩) rfl
def r2804 := RES r2672 r2673
def r2805 := E r2804
def r2806 := RNS (SW r2639) (N r2639)
def r2807 := E (RES r2698 (E (RE r2596)))
def r2808 := REN r2677 r2676
def r2809 := N (RNS r2680 r2681)
set_option maxRecDepth 8192 in
def r2810 := fixed (REN r2684 (E r2683)) (.lose ⟨0x20001000007ff00000400020000,0x800000000000000000000000000002000400000000880000008800000000⟩) rfl
def r2811 := E r2810
def r2812 := N r2810
set_option maxRecDepth 8192 in
def r2813 := fixed (RENS (SW (RES (SW (RES (SW (RES r2511 (N (RNS (N (RNS r1899 (N (RNS r1133 r1906)))) (N (RNS (SW (RNS r1862 r1672)) (SW (REN r610 r2087)))))))) (E (RES r2 (SW (RENS r326 r2304 r325)))))) r2161)) r2053 (E (RES r2517 r2102))) (.lose ⟨0xf001f003e001f0016001700040007000400040000057c05b6017300390015000,0x800080408000002080200000800000008008057e00000800020000c08020800⟩) rfl
def r2814 := RNS (SW (RNS (SW r2561) r2562)) (N (RNS r28 r2562))
set_option maxRecDepth 8192 in
def r2815 := fixed (SW (RNS (SW (RNS (SW (RNS r2533 r2335)) r2602)) (SW (RENS (SW (RS (SW (RENS r1416 (N (RENS (N r468) r482 r1946)) r1415)))) r2053 (E (RS (SW (RENS r1416 (N (RNS r482 r1946)) r1415)))))))) (.win ⟨0xdc00fe0038003e002e0008000a000a0008000800080048002800005afe4bda48,0x12500000100000041000100000001000100000040008000005af60000000190⟩) rfl
set_option maxRecDepth 8192 in
def r2816 := fixed (RES (E (RENS r437 r438 (E (RES (SW (RES (SW r1902) (E (RES (SW (RES (SW (RES r1486 r1200)) r1081)) (SW (RENS r1377 r305 (E (RES (N r1005) r1055)))))))) (SW (RENS r2056 r122 r268)))))) (E (RES (SW (RES (SW (RES (E (RENS (N (REN r936 r789)) (E (REN r936 (E (REN r609 (E (RN (N (RNS (SW (RNS r181 r31)) r121)))))))) (SW (RENS (SW (RES (SW (RE (E (REN r651 r1554)))) (E (RE (N (RE r1554)))))) (SW (RNS r83 (N (RNS r27 (SW (REN r2030 r1)))))) (SW (REN r2025 r121)))))) r83)) r2478)) (SW (REN r2646 r2))))) (.lose ⟨0x35c03f803fc03d403fc03f403df800003000000030001000200030003c003e,0x4040004020000040204000400840001eac400018004000080048004400430040⟩) rfl
set_option maxRecDepth 8192 in
def r2817 := fixed (RES (SW (RES r1343 (E (RES (SW (RES (E (RNS r278 r610)) (E (RES r1871 (E (RES r181 r2431)))))) (E (RES r706 (E (RES r1871 (E (RES r181 (E (RES (SW (RES (SW (RE (E (RN (N (RN r520)))))) r2382)) r745)))))))))))) (E (RES r1388 (E (RES (SW (RES r896 (E (RES (SW (RES r270 (N (RS (SW (RENS (SW (RE r770)) r1743 r1744)))))) (E (RES r270 r2431)))))) r1900))))) (.lose ⟨0x7000700070007000780070007fff7a0000006000200040006000000060002,0x80008000800080008000800180008000fd008000100090008000100090000⟩) rfl
set_option maxRecDepth 8192 in
def r2818 := fixed (RNS (SW (RNS r2346 (E (RES (SW (RES r1590 (E (RS (SW (RENS (E (RES (SW (RS (E (RS (SW (RENS r2325 r978 r2143)))))) r2330)) r844 r1205)))))) (E (RES r58 (E (RS (SW (RENS (E (RES (SW (RS (N (RS (N (RS (SW (REN (SW (RE (SW (RE (SW (RE (E (REN r2141 r125)))))))) r1877)))))))) r2330)) r1204 r1205)))))))))) (N (RNS r2346 (N (RNS r439 (N (RNS r901 (SW (REN r2331 r1034))))))))) (.lose ⟨0xf805b800fa00fb001881bbc0ebe0fad0ebf86bbdbab6a800002bf82de801f808,0x4000602050104018442042104110409040184000400057bfc000050041e0412⟩) rfl
set_option maxRecDepth 8192 in
def r2819 := fixed (SW (RNS (SW (RNS (SW (RNS r2539 (E r2355))) r2574)) (SW (RENS (SW (RS (SW (RENS r1416 (N (RENS (N r1203) r1206 (SW (REN r1428 (N (REN (N (REN r1206 r1706)) r1707)))))) r1415)))) r2053 (E (RS (SW r2075))))))) (.win ⟨0xfe00fe003e003e003e000e000e000a000800080008004800280000d6fe5ade40,0x1210100010001004100010001000100010000004000800000d6ff00000001ac⟩) rfl
def r2820 := E (RES r2666 r2711)
def r2821 := N (RNS (SW (RNS r2705 (N (RNS (SW (RNS (SW (RNS r1238 r2500)) r1082)) r2328)))) r2251)
def r2822 := RES (SW r2626) (E r2626)
set_option maxRecDepth 8192 in
def r2823 := fixed (RNS (SW (RNS r1980 (SW (RENS r1 (N (RENS r187 r185 (N (RNS r1314 (N (RNS r2519 (N (RNS r386 (N (RNS r2061 r2460)))))))))) r3)))) (N (RNS r185 (SW (RENS r1 (N (RENS r187 r185 (N (RNS r1314 (N (RNS r2519 (N (RNS r386 (N (RNS (SW (RNS r602 (E (RS (SW (RENS r1746 (SW (RN (N (REN (N (REN r584 r186)) r875)))) r1745)))))) r2460)))))))))) r3))))) (.lose ⟨0xffe0016020402060004000400040004000400040004000400040000affeb5f80,0x100010400010100000000000000000000000000000008ad7e000140016⟩) rfl
set_option maxRecDepth 8192 in
def r2824 := fixed (SW (RNS r2753 (N (RN (E (RN r2605)))))) (.win ⟨0x8050c050005000100000000000000000000000000054005a0055005280514050,0x2001000020800020000800000000000000000054000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2825 := fixed (SW (RES (SW (RES r2609 r2)) r2765)) (.win ⟨0x88004c002800000000000000000000000000000000000003fe00000200010,0x8000400000002001400000000000000000000000000000002040000010400000⟩) rfl
set_option maxRecDepth 8192 in
def r2826 := fixed (RENS (SW (RES (SW (RES (SW (RES (SW (RES (SW r1647) r1081)) r1088)) (E (RES (SW (RES (SW r1423) r1081)) (E (RES r437 (E r1423))))))) r324)) (SW (RNS (SW (RS (E r2712))) (E (RES (SW (RES r2294 (N (RS (SW (RENS (SW r2070) r327 (E r2070))))))) (E r2327))))) (E (RES (SW (RES (SW (RES r1701 (SW (RENS (SW (RES (SW (RE (E (REN r651 r1039)))) r1070)) (N (RENS r2 r3 r798)) r1642)))) (E (RES r788 (SW (RENS r1377 (N (RNS r3 (SW (RENS r1869 r612 r206)))) r1642)))))) (SW (RENS r1949 r122 r798))))) (.lose ⟨0xc00ff80ff00ff00ff00ff80ffc0ffe0000000000000c000000080000000d800e,0x381000100c1008100810041002100007ff000004001000020010000580124010⟩) rfl
set_option maxRecDepth 8192 in
def r2827 := fixed (E (RENS r2599 r2647 r2600)) (.win ⟨0xa0000000000000000000000000000007c00000041007fe011004900250012,0x8000000500000000000000000000000400800001008020800000108000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2828 := fixed (REN (E (RENS r1309 (N (RNS (SW (RNS r1945 r3)) (N (RNS (SW (RNS (N (RENS r328 r439 (SW (RENS r326 r1323 r325)))) r1835)) (N (RNS r613 (N (RNS (SW (RNS r1561 r325)) (N (RNS r1118 r1562)))))))))) r1308)) (N (RENS r612 r613 (SW (RENS r26 (N (RENS r1117 r1118 (N (RN (N (REN (N (REN r2654 (SW (RN r943)))) (E (REN r2654 (E (REN r326 r2466)))))))))) r25))))) (.lose ⟨0x40844044402400140000000000000000002da034800ee005a0068007e0064004,0x100800080002000000a00000000002da0400040101000081008100800001080⟩) rfl
set_option maxRecDepth 8192 in
def r2829 := fixed (SW (RNS (SW (RNS r2379 (N (RNS (SW (RN (N (REN r2267 r1781)))) (N (RN (N (REN (E (RENS r1 r2265 r3)) r1781)))))))) (N (RNS r2379 (N (RNS (SW (RN (N (REN r2421 r1781)))) (N (RN (E (REN (N (REN r2163 (E (REN r26 r1923)))) r2421)))))))))) (.win ⟨0xe000f0000000000000000000000000000000042a8226412220a310028002f000,0x8010000080000000000000000000000042a8800000000000000005008040000⟩) rfl
def r2830 := SW (RENS (SW (RES (SW r2633) r2635)) r1383 (E (RES r2 r2635)))
set_option maxRecDepth 8192 in
def r2831 := fixed (SW (RNS r1251 (N (RNS r1098 r2830)))) (.win ⟨0xec02fe0210023e0214001200000006000000000000000000000000000002fe02,0x1010000010040040101200001000800010000000000000000000002aa000000⟩) rfl
set_option maxRecDepth 8192 in
def r2832 := fixed (SW (RES r2734 (E (RES r2107 r2611)))) (.win ⟨0xd800e800d800ab800000000000000000000000000000fc005400ff805400a,0xa000001000000810000554000000000000000000000040100000081000000410⟩) rfl
set_option maxRecDepth 8192 in
def r2833 := fixed (REN r2024 (N (REN (N (REN (N (REN (N (RE (E (RES (E (RES r610 (SW (RENS (E (RENS (N (REN r2700 r1)) (E (REN r2700 r610)) r780)) (SW (RNS r932 r394)) (N (RNS r3 r394)))))) r932)))) r1505)) r1763)) r1760))) (.lose ⟨0x780878086fe878006fe07a006a007a006ff800004aab2bed1aba6a390bfe782c,0x6803000148034000080100000800880007faf800000008000800004008540⟩) rfl
set_option maxRecDepth 8192 in
def r2834 := fixed (SW (RES r2738 (E (RES r2107 r2622)))) (.win ⟨0x8d804e802d800abfe0000000000000000000000000000fc005400ffa05410a,0xa00000100000001000055ff000000000000000000000401000000a1004000410⟩) rfl
def r2835 := RNS r2709 r2707
def r2836 := SW (RNS r1000 (N (RNS r1077 (N (RNS r200 r2728)))))
def r2837 := E (RES r2496 (SW (RENS r2284 r2763 r2285)))
set_option maxRecDepth 8192 in
def r2838 := fixed (SW (RN (SW (RN (SW (RN (N (RENS r328 (SW (RNS r2627 r25)) (N (RNS r2627 (N (RNS r2255 (N (RNS r1249 (SW (REN r14 (N (RENS r933 r934 (N (RN (N (REN (N (REN (N (REN (E r2527) r1925)) (E (REN r326 (N (RENS r933 r934 r1664)))))) r1747)))))))))))))))))))))) (.win ⟨0x1400f5000000b400d200390014801a0217836283fd03fb87fb03ff83ff02bf80,0x410000fe810001000040000002004560048044004400080044000000440000⟩) rfl
set_option maxRecDepth 8192 in
def r2839 := fixed (RNS (SW (RNS (SW (RNS r1161 (E (RES (SW (RES (E (RES (E (RENS r8 r28 (E (RS (SW (RENS r2081 r772 r2082)))))) r2550)) r1064)) (E (RES r2 (E (RES (SW (RES r2308 r1073)) (E (RES r2308 (E (RES (SW (RES r2097 r1083)) r1457)))))))))))) r1082)) (SW (RENS (E (RES (E (RENS r8 r28 (E (RS (SW (RENS r2081 (N (RS (N (RS (N (RS (SW (REN (E (RES (SW (RES r2082 r24)) (E (RES r2 (SW (REN r753 r2)))))) r826)))))))) r2082)))))) r2550)) r1375 r1378))) (.lose ⟨0xf028c0057607d2037501f7817101c4a11251112d90b550000016a012d003a010,0x410e10080809040880080208620812000e08000800085ea8000020001c082a⟩) rfl
set_option maxRecDepth 8192 in
def r2840 := fixed (N (RNS (SW (RNS (SW (RNS r128 (E (RES (SW r2660) r2661)))) r257)) (SW (RENS r2486 r463 r2485)))) (.win ⟨0x400060004000400040004000400040004004400240014000000aa0098001e000,0x10000000100000000000000000000004000800000000000aa000001010060000⟩) rfl
set_option maxRecDepth 8192 in
def r2841 := fixed (RES (SW (RES (SW (RES r2425 r2242)) r2625)) (E (RES (SW (RES r2425 (N (RS r2026)))) r2625))) (.lose ⟨0x2110009fe050000000000000000000000000000000000fe2000108008400420,0x10000000102800000000000000000000000000221004001010000010000⟩) rfl
set_option maxRecDepth 8192 in
def r2842 := fixed (RNS (N (RENS r145 r151 (SW (RENS (SW (RES (SW (RES r2551 (N (RNS r1201 r790)))) (E (RES r2551 (E (RES (SW (RES r2308 (N (RS r1068)))) (E (RES r125 (E (RES (SW (RES r2097 (N (RS r1075)))) (E (RES r933 (SW (REN r753 r1075)))))))))))))) r483 (SW (REN (SW (RE (E (RENS r2309 r27 r2378)))) r1199)))))) (SW (RENS (E (RENS r24 r3 r2367)) r1484 (N (RNS r1473 (N r1368)))))) (.lose ⟨0xf02b60057603d2037501c7817101c4a11251112d90b55000005af04bd008f010,0x8440e10080009040880080200620812000e08000800085af80000800834082e⟩) rfl
def r2843 := RES (SW r2804) (E (RES r27 r2673))
set_option maxRecDepth 8192 in
def r2844 := fixed (SW (RNS r2674 (N (RNS r2560 (N (RNS r2459 (N (RNS r2490 (N (RNS r1658 (N (RN (N (REN (N (REN (N (REN (N (REN (E (RENS r326 (N (RES (E (RES (SW (RES r302 r2)) (E (RES r51 r326)))) r609)) r325)) (E (REN (N (RE (E (RES (SW (RES r302 r155)) r611)))) r1246)))) r1901)) r1843)) r1990)))))))))))))) (.win ⟨0xb800fc00440060007c0058087406b00adc000156fd1bf503e800bc00f800bc00,0x20100000200820080088212800002100157ee000020020c0280000102010000⟩) rfl
set_option maxRecDepth 8192 in
def r2845 := fixed (SW (RNS (SW (RN (N (REN r2587 (E (REN (N (RE (E (RES r2173 r2400)))) (E (RE (SW (RES r2400 (E (RE (N (RE r2177)))))))))))))) r2591)) (.win ⟨0x8050c05000500050005000500010000000000000000000000055005b80554050,0x2001000020000000000000800020000800000000000000550000000000000002⟩) rfl
set_option maxRecDepth 8192 in
def r2846 := fixed (N (RNS r28 (N (RNS (SW (RNS r1980 (SW (RENS r1 (N (RENS r203 r130 (N (RNS r1314 (N (RNS r2519 (N (RNS r386 (N (RNS r2061 (N (RNS r715 (N (RNS r2430 r1226)))))))))))))) r3)))) (N (RNS r185 (N (RNS r1790 (N r2785))))))))) (.win ⟨0xb0102010300020002000200020002000200020002000200005fff6ffe1fff0,0x800082000080800000000000000000000000000000045eff80008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r2847 := fixed (RNS r2731 (N (RNS r701 (N (RNS (N (RENS r1385 r1386 r2685)) (SW (RENS r2086 (N (RENS (N (REN (N (REN r1385 r1386)) (SW (RNS (SW (RNS (SW (RN (N (RE r769)))) (N (RN (E (RN r769)))))) r257)))) r1009 r1008)) r2085))))))) (.lose ⟨0xfc0010001c0010001000100010001000100010009000500000b6fc92fc9bfc00,0x200020000000200000000000000000000008001000000b6fc0000000320024e⟩) rfl
set_option maxRecDepth 8192 in
def r2848 := fixed (SW (RES (SW (RES r2650 (E (RES r1894 (SW (REN r2415 r23)))))) r2771)) (.win ⟨0xa800d800ea00da00ab800000000000000000000000000000f8006800ff004,0xc810000020100000081000055400000000000000000000008010000030100000⟩) rfl
set_option maxRecDepth 8192 in
def r2849 := fixed (N (RNS r2203 (SW (RN (N (RENS r385 r386 (N (RNS r1556 (SW (RNS (SW (RNS (SW (RNS (SW (RNS r1490 (E (RES r2119 (SW (RENS (E (RNS r28 (SW (RENS (E (RNS r3 (SW (RENS r2155 r48 r49)))) r1639 r27)))) r1632 r1633)))))) r1845)) r2215)) (N (RNS (SW (RNS (N r2554) r1845)) (N (RNS r1036 (N r2713))))))))))))))) (.win ⟨0xec04fe0076003e801ec02ee016f04ef826fe16d68eab5400005ffe49fc5ffe0,0x1090002818041402120411061008102010081000100015fea00000001a0002⟩) rfl
set_option maxRecDepth 8192 in
def r2850 := fixed (N (RNS (SW (RNS r2680 r123)) r2809)) (.win ⟨0x8a7c807c807c0018001c001000100010001000100010000155fdbffd41fdeffc,0x1002050300824002000000020000000000000000002155fe0002000200020002⟩) rfl
def r2851 := N (RNS (SW (RNS r2680 r325)) r2809)
set_option maxRecDepth 8192 in
def r2852 := fixed (N (RNS (SW (RNS r2680 (E (RS (E (RS r1258)))))) r2809)) (.win ⟨0x8a7c807c807c00183f9c001000100010001000100010000155fdbffd41fdeffc,0x1003050300820082400000420000000000000000002155fe0002000200020002⟩) rfl
set_option maxRecDepth 8192 in
def r2853 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW r2175) r584)))) r2173)) r1082)) r2078)) r1947)) (SW (RENS (E (RENS r8 r59 (E (RS (SW (RENS r2511 r2160 (E r2510))))))) r2053 (E (RES r2517 (E (RES r260 (E (RES r2511 r1498))))))))) (.lose ⟨0xfc0a7c017c01fc00f800540058005c0010001c00100010000157fd1bfc01fc10,0x21002040202020102000000820080000200000002002157fc000220029e022a⟩) rfl
set_option maxRecDepth 8192 in
def r2854 := fixed (E (RES r2720 r2766)) (.win ⟨0x3e0016802a8000000000000000000000000000003f0015003fe01500280012,0x40800000400015400000000000000000000001004000002040000010428000⟩) rfl
set_option maxRecDepth 8192 in
def r2855 := fixed (RNS (SW (RNS (SW (RNS r1161 (SW (REN (SW (RE (E (RENS r2309 (N (RE (E (RES (SW (RES (E (RENS r8 r28 (SW (RENS r2298 r323 r324)))) r2)) (E (RES (N (RE (E (RES (SW r940) (E r940))))) r2309)))))) r2378)))) r1199)))) r1082)) (E (RES (SW (RES (E (RENS r8 r28 (E (RS (SW (RENS r2081 (N r1586) r2082)))))) r2550)) (E (RES (E (RENS r8 r28 (E (RS (SW (RENS r2081 (N (RS (N (RS (N r1453))))) r2082)))))) r2550))))) (.lose ⟨0xf02b700db607f203f501c7817101c4a11251112d90b550000057f05bd001f010,0x8400e10080809040880080200620812000e08000800085ff80000a0083e082a⟩) rfl
set_option maxRecDepth 8192 in
def r2856 := fixed (SW (RNS (SW (RNS (SW (RN (N (REN r2396 (E (REN (N (RE (E (RES r1956 r2194)))) (E (RE (SW (RES r2194 (E (RE (N (RE r1960)))))))))))))) (N (RN r2399)))) r2760)) (.win ⟨0x4028e0280028202820282008000000000000000000000000002a802dc02aa028,0x10010000100000001040401010040000000000000000002a8000000000000000⟩) rfl
def r2857 := E (RES r2 (SW (RENS r2799 r2304 r2694)))
def r2858 := E (RES r2735 r2766)
set_option maxRecDepth 8192 in
def r2859 := fixed (N (RNS (SW r2740) (N r2740))) (.win ⟨0x1fffc,0x2000000000000000000000000000000000000000000000000000000060000⟩) rfl
set_option maxRecDepth 8192 in
def r2860 := fixed (E (RES (SW r2741) (E r2741))) (.win ⟨0x2000200020002000200020002000200020002000200020002000200000002,0x400030000⟩) rfl
def r2861 := RN r2859
def r2862 := RE r2860
set_option maxRecDepth 8192 in
def r2863 := fixed (N r2861) (.win ⟨0x1fffc00010000,0x8000000000000000000000000000000000000000000000000006000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r2864 := fixed (E r2861) (.win ⟨0x3fff80002,0x1000000000000000000000000000000000000000000000000000c00000004⟩) rfl
set_option maxRecDepth 8192 in
def r2865 := fixed (N r2862) (.win ⟨0x4000400040004000400040004000400040004000400040004000000050004,0x8000000000000000000000000000000000000000000000000008000700000000⟩) rfl
def r2866 := E r2862
def r2867 := N (RE r2865)
def r2868 := E (RES r2865 r26)
set_option maxRecDepth 8192 in
def r2869 := fixed (REN (N r2742) (E r2742)) (.lose ⟨0x20002000200020002000200020002000000000000000000028002400220020,0x800000000000000000000000004000100000000000280000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2870 := fixed (REN (N r2743) (E r2743)) (.lose ⟨0xfff000008000400020000,0x800000000000000000000000000000000000011000000090000000000000⟩) rfl
def r2871 := E r2870
def r2872 := RE r2871
def r2873 := SW r2872
def r2874 := E r2872
set_option maxRecDepth 8192 in
def r2875 := fixed (N (REN (N r2744) (E r2744))) (.win ⟨0x40004000400040004000000000000000000000005000480044004200410040,0x8000000000000000008000200000000000000050000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2876 := fixed (E (REN r2746 (E r2745))) (.win ⟨0x3ff80000200010000800040002,0x1000000000000000000000000000000000840000004400000000000000000⟩) rfl
def r2877 := RN r2875
def r2878 := RE r2876
def r2879 := SW r2877
def r2880 := SW r2878
def r2881 := SW (RNS r2879 r3)
def r2882 := SW (REN r26 r2875)
set_option maxRecDepth 8192 in
def r2883 := fixed (N (RNS r2864 r514)) (.win ⟨0x40004000400000000000000000000000000000000003fff9000280014000,0x20000000000080002000000000000000000000000002000c0000000400020000⟩) rfl
def r2884 := E (RES r2865 r519)
def r2885 := N (RNS r2864 r556)
set_option maxRecDepth 8192 in
def r2886 := fixed (E (RES r2865 r575)) (.win ⟨0x140012c010401050100010001000100010001000100010001000000014001a,0x400000011000800028000000000000000000000000000020001c00220000⟩) rfl
def r2887 := REN r2748 r2749
def r2888 := RES r2754 r2755
set_option maxRecDepth 8192 in
def r2889 := fixed (N (RNS r2864 r633)) (.win ⟨0x4000400000001c000000000000000000000000000003fff9000280014000,0x20000000800004002000020000000000000000000002000c0000000400020000⟩) rfl
def r2890 := E r2888
def r2891 := SW r2888
set_option maxRecDepth 8192 in
def r2892 := fixed (N (RNS r2753 (N r2751))) (.win ⟨0x20002000000000000000000000000000280024002200210020802000218020,0x4000004000100000000000000000002800000000000000000000000040020000⟩) rfl
def r2893 := N (RNS r2864 r659)
def r2894 := RES r2758 r2757
def r2895 := SW r2894
set_option maxRecDepth 8192 in
def r2896 := fixed (RNS (SW r2762) r2763) (.lose ⟨0xfc00000000000000000000040002000100008000400020001000080004000000,0x20000000000000400080000000000000000000000000000000000000202⟩) rfl
set_option maxRecDepth 8192 in
def r2897 := fixed (N (REN (N r2761) (E r2761))) (.win ⟨0x100000000000000000000000000000001400120011001080104010201010100,0x8200008000000000000000000000014000000000000000000000000000000000⟩) rfl
def r2898 := SW r2896
def r2899 := N r2896
def r2900 := RN r2897
def r2901 := SW r2900
def r2902 := SW (RN r2901)
def r2903 := N (RNS r2864 r948)
def r2904 := RES r2766 r2765
set_option maxRecDepth 8192 in
def r2905 := fixed (SW r2904) (.win ⟨0x880048002800000000000000000000000000000000000003fe00000200010,0x8000000000000001400000000000000000000000000000002040000010400000⟩) rfl
def r2906 := E (RES r2867 (SW (RENS r323 r946 r325)))
def r2907 := RNS (SW r2767) (N r2767)
def r2908 := RNS r2769 (N r2768)
def r2909 := N r2908
def r2910 := N (RNS r2864 r1350)
def r2911 := E (RES (SW r2773) r2774)
set_option maxRecDepth 8192 in
def r2912 := fixed (SW (RENS r1 (N (RENS r187 r185 (N (RNS r1314 (N (RNS r2719 (N (RNS r386 (N (RNS (SW (RNS r602 (SW (RENS r2486 r840 r2485)))) (N (RNS r825 (N (RNS r2667 r1329)))))))))))))) r3)) (.win ⟨0x58081008180010001000100010001000100110009000500000b7f897e01ff80,0x400041000040400000000000000000100020000000000b5f80001000460000⟩) rfl
def r2913 := RNS (SW r2775) (N r2775)
set_option maxRecDepth 8192 in
def r2914 := fixed (RES (SW r2776) (E r2776)) (.lose ⟨0x11000900050000000000000000000000000000000000fe0000008000400020,0x2800000000000000000000000000201000001010000010000⟩) rfl
def r2915 := SW (RNS r2901 r1589)
set_option maxRecDepth 8192 in
def r2916 := fixed (RNS r2779 r2780) (.lose ⟨0xe000000000000000000000000000002800240022002100208020400020000000,0x100000000000000000000028000000000000000000000040001000001002⟩) rfl
def r2917 := RES r2781 r2782
def r2918 := N r2916
def r2919 := RES (SW r2784) (E r2784)
set_option maxRecDepth 8192 in
def r2920 := fixed (RNS r2789 r2788) (.lose ⟨0xe000000000000000000000000050004800440042004100008000400020000000,0x100000000000000000500000000000000000008000200000000000001002⟩) rfl
def r2921 := SW r2920
def r2922 := N r2920
def r2923 := N (RNS r3 r2922)
def r2924 := RN (N (RNS (SW (RNS r2112 r514)) r2883))
def r2925 := RN (N (RNS (SW (RNS r2114 r514)) r2883))
set_option maxRecDepth 8192 in
def r2926 := fixed (E (RES (SW (RE (E (REN r2607 (N (REN r2659 r1)))))) (E (RE (E (REN r2607 (N (RENS r2659 r1 r2)))))))) (.win ⟨0x2aa000000000000000000000000000003f0015003fe025003fc039003ac03f2,0x400015500000000000000000000001004000002040000070400000604020000⟩) rfl
set_option maxRecDepth 8192 in
def r2927 := fixed (RENS r1 (SW (RNS (SW (RNS (SW (RNS r2549 (SW (RENS (E (RENS r8 r59 (E (RS (SW (RENS r1327 r2160 r1328)))))) r2053 (E (RES r1431 (E (RES r260 (E (RES (SW (RS (E (RS (E (RS (E (RS r412)))))))) r1498)))))))))) r2702)) r2708)) r3) (.lose ⟨0xff814f802f803f801f000b800f000b800b000b8002000380002affa3ff80ff82,0x420040804040402040000010401000104010000040042affc0004400520044⟩) rfl
set_option maxRecDepth 8192 in
def r2928 := fixed (SW (RNS (SW (RN (N (RENS r28 r57 (SW r2927))))) r327)) (.win ⟨0x8ff8fff814f802f803f801f000b800f000b800b000b8002000380002affb7ff8,0x5000420040804040402040000010401000104010000040042affc00040004⟩) rfl
def r2929 := SW (RES (SW (RES r2698 (E (RE (N (RE r2397)))))) r2807)
set_option maxRecDepth 8192 in
def r2930 := fixed (E (REN r1710 (N (RENS (E (RNS (N (RNS r2113 r2893)) r1745)) r659 r660)))) (.win ⟨0x20282028202820280028002800080000000fffedf7aa07ef5fe452ef806800ea,0x11000000004000100000400010000eaff00010001000100010ac1028102110⟩) rfl
set_option maxRecDepth 8192 in
def r2931 := fixed (E (REN r1710 (N (RENS (E (RNS (N (RNS r2115 r2893)) r1745)) r659 r660)))) (.win ⟨0x20282028202820280028002800080000000fffedf7aa07ef5fe452ef806800ea,0x11000000004000100000400010000eaff000100010001000108c1028102110⟩) rfl
set_option maxRecDepth 8192 in
def r2932 := fixed (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 r2288 r960)))) r1045)))))))))) (.win ⟨0x801000100010001000100000001fffcb401fe00080140004001f800a8017f012,0x18014000000000000020001aa060000000200000102040008020000010200000⟩) rfl
set_option maxRecDepth 8192 in
def r2933 := fixed (SW (RNS (N (RENS r2864 r28 (N (RNS (SW (RNS r1994 (N (RNS r1543 (N (RNS r302 r2286)))))) (N (RNS r386 (N (RNS r1349 r1447)))))))) r3)) (.win ⟨0x810807880400040004000400040004000400040004000400003fffb7af2fff8,0x20504010004400000000000000000000000000000000082feac000000040000⟩) rfl
set_option maxRecDepth 8192 in
def r2934 := fixed (N (RENS r327 r328 (N (RNS r2627 (N (RNS r2255 (N (RNS r1249 (SW (REN r14 (N (RENS r933 r934 (N (RN (N (REN (E (RENS r26 (N (RENS (N r2828) (SW (RNS r1664 r3)) r1926)) r25)) r1747)))))))))))))))) (.win ⟨0x2000a8000005b4069001dc00b400d010fc0adc05a8129c09c804fc02d001fc00,0x2010005f4080008020200010211022300040210022000000200000002000000⟩) rfl
def r2935 := RN (N (RNS r2859 (SW (RENS r1 r2481 r3))))
def r2936 := N (RNS r2859 (SW (RENS r26 r2481 r25)))
def r2937 := N (RNS r2859 (SW (RENS r961 r2481 r960)))
set_option maxRecDepth 8192 in
def r2938 := fixed (E (RN (N (RNS r2937 r1212)))) (.win ⟨0xf04000403e400440044004400440004001400003fff92af3fff840029078c042,0x1028040000180000000000800030002036aac000000040000000420001804⟩) rfl
def r2939 := E (REN (N (RN (SW (RN r1212)))) r2938)
set_option maxRecDepth 8192 in
def r2940 := fixed (RENS r915 (E (RN (N (RNS r2936 r907)))) (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN r254 (E (RN r1047)))))) (E (RE (N (RE (E (RNS r1047 r3)))))))) r24)) r1081)) (SW (RE (SW (RE (E (RENS r437 r438 r670)))))))) r2))) (.lose ⟨0x430e4164424443c440f443d04341400003fff92af3fff840029078c043f040,0xc28470000184100418000a040b040a03eaac0000000400000004200018040000⟩) rfl
def r2941 := RE (E (RES (SW (RES r2497 r147)) r2886))
set_option maxRecDepth 8192 in
def r2942 := fixed (RENS r879 (E (RN (N (RNS r2936 r871)))) (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN r254 (E (RN r923)))))) (E (RE (N (RE (E (RNS r923 r3)))))))) r24)) r1081)) r2)) (E (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (N (RN (N (RNS r122 (N (RN (N (REN (N r881) r1)))))))) r377)))) r446)) r24)) r1081)) (SW (RE (SW (RE r1054))))))))) (.lose ⟨0x431e43c4426443c4417443d04351400003fff92af3fff8000290788043f040,0xc28460042184000418000a040b040a03eaac0000000400000004200018040000⟩) rfl
def r2943 := RE (E (RES (SW (RES r2518 r147)) r2886))
set_option maxRecDepth 8192 in
def r2944 := fixed (E (RES (SW (RES (SW (RES (SW (RE (SW (RE (SW (RES (SW (RES (E (RENS r254 r225 (SW (RENS (E (RENS r24 r510 (SW (RENS r1728 r608 r609)))) r323 r324)))) (SW (RENS (E (RENS r541 r673 r2144)) r23 r24)))) (E (RES r1791 (SW (RENS (E (RENS r541 r1897 r2144)) r23 r24)))))))))) r328)) r26)) r2868)) (.win ⟨0x1a0016001a8012801e001e001e001be01e001bf01e801a801e801bfe00001e,0x20802000010021400000202000002010000020080000200220001f4120⟩) rfl
set_option maxRecDepth 8192 in
def r2945 := fixed (SW (RES (E (RENS (E (RENS r26 (N (RES r2944 r24)) r25)) r626 r780)) r317)) (.win ⟨0x16a81a88128f9e0a1e021e021be01e001bf01e801a801e801bfe00001ee01a8,0x820002000810021504001202400012010000020080000200220001fe12000000⟩) rfl
set_option maxRecDepth 8192 in
def r2946 := fixed (SW (RE (E (RENS (SW (RES r2233 r24)) (N (RE r2911)) (E (RES r2233 (E (RES (SW (RES r2020 r34)) r1207)))))))) (.win ⟨0x201a900b880e040b820e01088088804c802a80000000000000000080014a0028,0xc000000040004010001040100010400040004015400000000080014a02002080⟩) rfl
def r2947 := SW (REN r2946 r1199)
set_option maxRecDepth 8192 in
def r2948 := fixed (E (REN (N (REN (E (RNS (N (RNS (SW (RNS r1215 r3)) (N (RNS r1215 r929)))) r931)) r929)) (E (REN (E (RNS r1697 r931)) r2939)))) (.win ⟨0xa210a2102210221002100a00001fffc9579fffc2001483c6021fa20a8217f212,0x1c010000100040001820101b556000000020000000210000e020400014200000⟩) rfl
set_option maxRecDepth 8192 in
def r2949 := fixed (REN (E (RENS r26 (N (RES r2944 r1744)) r25)) r1420) (.lose ⟨0xd4009400f000f000f000df00f000df80f400d400f400dff00000f7fed400b4,0x1008008010a00000101000001008000010040000100110000ff0b0000000100⟩) rfl
def r2950 := N r2949
set_option maxRecDepth 8192 in
def r2951 := fixed (RE (E (RES r2860 (E (RES r2410 (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES (SW (RES (SW r820) (E r820))) (E (RES r1388 (E (RE (SW (RE r892))))))))))))))))))))) (.lose ⟨0x1c0016001c0016e01c0014001400140014001000100010001000100000001c,0x8020002020210021100000200000002200020000000000000020001d0020⟩) rfl
def r2952 := E r2951
set_option maxRecDepth 8192 in
def r2953 := fixed (REN (N (REN (E (RNS (N (RNS (SW (RNS (SW (RNS (SW (RNS r746 (E (RES r3 (E (RS (SW r340))))))) r1156)) r3)) (N (RNS (SW (RNS r1157 r1156)) r929)))) r931)) r929)) (E (REN (SW (RE (SW (RES (E (RNS (N (RN r1697)) r325)) r902)))) (E (REN (N (RN (SW (RN r1229)))) (E (RN (N (RNS r2937 r1229))))))))) (.lose ⟨0x110e510a110e110e010a0500000fffe4abcfffe0000a41e2010fd105010bf90a,0xe118000201020000c10080daab000000010000000108000701020000a100000⟩) rfl
set_option maxRecDepth 8192 in
def r2954 := fixed (REN (N (REN (E (RNS (N (RNS (SW (RNS r1158 r3)) (N (RNS r1158 r929)))) r931)) r929)) (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1794 (N (RNS r386 (SW (REN r3 (N (RENS r495 r284 r2319)))))))))))) r960)))) r1045))))))))) (.lose ⟨0x404800480048004800480040000fffe5afcfffe0400a5062004fc044404bf848,0x8400a000000000000010008d6ab0000000100000001080006810000008100000⟩) rfl
set_option maxRecDepth 8192 in
def r2955 := fixed (RNS (SW (RNS (SW (RNS r1161 (E (RES (SW (RES r2774 r1064)) (E (RES r2 (E (RES (SW (RES r2233 r1073)) (E (RES r2233 (E (RES (SW (RES r2020 r1083)) r1457)))))))))))) r1082)) r2786) (.lose ⟨0xf028c005740342017101c0817041c02110111009900550000016a012d002a010,0x410c100800080000000802000208020002080008000816a8000020001c082a⟩) rfl
set_option maxRecDepth 8192 in
def r2956 := fixed (E (RE (E (RES r2860 (E (RES r2410 (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES (SW (RES r1343 (E (RES r1592 (E (RES r706 r1487)))))) (E (RES r478 (E (RES r1592 (E (RES r803 r1487)))))))))))))))))))))) (.win ⟨0x38002c0038002dc038003a00390038802840380023c0220032002a0000003a,0x10040004040420042200000400000004000402000004060000040003f0040⟩) rfl
set_option maxRecDepth 8192 in
def r2957 := fixed (SW (RE (E (REN (N (REN (N (REN (N r2559) (E r2559))) r2647)) (E (REN r2599 r2647)))))) (.win ⟨0x16800000000000000000000000000000f80000008200ffc0220092004a0026,0x8000000b40000000000000000000000801000002010041000000210000000000⟩) rfl
def r2958 := RE (E (RES r2860 (E (RES r2408 r2360))))
def r2959 := RE (E (RES r2860 (E (RES r2410 r2360))))
def r2960 := RE (E (RES (SW (RES r2570 r147)) r2886))
set_option maxRecDepth 8192 in
def r2961 := fixed (E (RES r2860 (E (RES (SW (RES r2388 (N (RS r1773)))) r2360)))) (.win ⟨0xe000be00e000b080e080e080b080e080f080e080fc00fc00f400f4000000e,0x2010001008100010800000100010801000105010041000100010000fa010⟩) rfl
set_option maxRecDepth 8192 in
def r2962 := fixed (E (REN r2812 r2811)) (.win ⟨0x8000400001ffc000010000800040002,0x1000000000000000000000000080010000000022000000220000000000000⟩) rfl
def r2963 := RE r2962
def r2964 := SW r2963
def r2965 := SW (RES r2964 r122)
set_option maxRecDepth 8192 in
def r2966 := fixed (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES r1347 (E (RES r1442 (E (RES (SW (RES r1018 (N (RS (SW (RES (SW (RES r1469 r1744)) (E (RES r1469 (SW (REN r1686 r1504)))))))))) r2133)))))))))))))) r1266)) r2906)) r1247)))) r1745)) r1852)) r1905) (.lose ⟨0x2ca038f038a02ca038a03c2038003f003dffbf003d4000003abfb6c02ba038a,0x40184300000840004300404041104000c000400040003ea0c00000004000400⟩) rfl
def r2967 := REN (N (RE (E (RES r2961 r1506)))) r1956
def r2968 := N r2967
set_option maxRecDepth 8192 in
def r2969 := fixed (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1793 (N (RNS r386 (N (RNS (SW (RNS r1342 (N (RNS (SW (RNS r714 (E (RS (SW (RENS r1746 r1643 r1745)))))) r2270)))) r2290)))))))))) r960)))) r1045)))))))))) (.win ⟨0x821002100210021002100200001fffcb7fdfffc08bd403c403df820a8217f212,0x18014000000000000020041affe0000000200020002040208020002010200000⟩) rfl
set_option maxRecDepth 8192 in
def r2970 := fixed (SW (RENS (SW (RS (E (RS (E (RS (SW (REN r126 r654)))))))) (SW (RNS (SW (RNS r2642 r1357)) r2788)) r2790)) (.win ⟨0x8000f800a000b002a8012000b800001400120011001080104000200010000800,0x4000001040300050000040000145c0000000000000000200008000000008000⟩) rfl
set_option maxRecDepth 8192 in
def r2971 := fixed (RE (E (RES r2860 (E (RES (SW (RES r2388 (E (RES r1985 (E (RES r181 (E (RES (SW (RES r1539 (E r2033))) r1726)))))))) (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES (SW (RES r1343 (SW (RENS r1481 r608 r609)))) (E (RES r1388 (E (RES r1462 r1900))))))))))))))))))) (.lose ⟨0x1c001c001c0016001c001e001d001e801ff81ca01f5c1f001ff9155500001c,0x8020002000200021002000200020082000200400002001000020001faaa0⟩) rfl
def r2972 := N (RNS r2864 r2681)
def r2973 := RN (N (RNS (SW (RNS r2680 r514)) r2883))
def r2974 := N r2973
def r2975 := E (RN (N (RNS (SW (RNS r2680 r633)) r2889)))
set_option maxRecDepth 8192 in
def r2976 := fixed (RE (E (RES r2860 (E (RES (SW (RES r2388 (E (RES r1985 (E (RES r181 (E (RES (SW (RES r1539 (E r2121))) r1726)))))))) (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES r1848 (E (RES r1388 (E (RES r1462 (E (RES r803 r1614))))))))))))))))))))) (.lose ⟨0x1c001c001c0016001c001d001c801c401ff81f001fe01d001f00157800001c,0x8020002000200021002000200020082000201420002010000820001fa420⟩) rfl
set_option maxRecDepth 8192 in
def r2977 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2391 (N (RNS (SW (RNS r1980 r2109)) (N (RNS r185 r2109)))))) (N (RNS r28 (N (RNS (SW (RNS r1980 (SW (REN r1 (N (RENS r203 r130 r2104)))))) (N (RNS r185 r1948))))))))))) (.lose ⟨0x7bc04a8002c0000000c0000000000000000000000000001fffdfd69ffd400a8,0x8b020240000200100002000000000000000000017bd60002000200000002⟩) rfl
set_option maxRecDepth 8192 in
def r2978 := fixed (RE (E (RES r2860 (E (RES r2408 (E (RES r27 (E (RES r1985 (E (RES r181 (E (RES r1789 (E (RES (SW (RES r1341 (SW (RENS r1481 r1244 r1245)))) (E (RES r478 (E (RES (SW (RES r896 r1744)) r1900))))))))))))))))))) (.lose ⟨0x1c0017801c0016001c001c001c001c0017fe1c001c001c001c00140000001c,0x8020002040200021000000200020022000200100002000000020001f0020⟩) rfl
set_option maxRecDepth 8192 in
def r2979 := fixed (REN (N (REN r2968 r2046)) (E (REN r1506 r2046))) (.lose ⟨0x2ca038a038a02ca038a03ca038203f003f003d003d0000003abfb8c02fa038a,0x400842000000400042004100414040104000400040003ea0c00000004000400⟩) rfl
def r2980 := N r2979
set_option maxRecDepth 8192 in
def r2981 := fixed (RE (E (RES r2860 (E (RES (SW (RES r2388 (E (RES r1985 (E (RES r181 (E (RES (SW (RES r1539 r2)) r2351)))))))) r2360))))) (.lose ⟨0x1c001c001c0016001c001e001e001c001e001c001f801f801fffdfa000001c,0x8020002000200021002000210021002000208020002000600020003fd020⟩) rfl
def r2982 := RE (E (RES r2860 (E (RES r2408 r2575))))
def r2983 := E (RE (E (RES r2860 (E (RES r2410 r2575)))))
set_option maxRecDepth 8192 in
def r2984 := fixed (N (RE (E (RES (E (RES r2860 (E (RES (SW (RES r2388 r324)) r2575)))) r326)))) (.win ⟨0x5f0071005900710074007a0077807a8075007f807e807fe07af00000750070,0x8080008080800086000080808080008040804080008020801080007d58800000⟩) rfl
set_option maxRecDepth 8192 in
def r2985 := fixed (RE (E (RES r2860 (E (RES (SW (RES r2388 (N (RS (SW (RNS (SW r373) (N r373))))))) r2575))))) (.lose ⟨0x1c0016001c0016e01c001d0e1e801de01ea01d401fe01fa01ff81ebc00001c,0x8020002020210021020010202120002010201020002008200420001f5620⟩) rfl
set_option maxRecDepth 8192 in
def r2986 := fixed (N (RNS r2859 (N (RNS (SW (RNS r2398 (N (RNS (SW (RNS r1980 (N (RNS r1543 (N (RNS r185 r2286)))))) r1722)))) (N (RNS r28 (N (RNS (SW (RNS r1980 (N (RNS r1543 (N (RNS r200 r2286)))))) r1724)))))))) (.win ⟨0x408003c00200020002000200020002000200020002000200001fffdf979fffc,0x102020000020000000000000000000000000000000000417f56000200020000⟩) rfl
def r2987 := N (RN (SW (RNS r1000 (N (RNS r1077 (N (RNS r200 r2840)))))))
set_option maxRecDepth 8192 in
def r2988 := fixed (SW (RE (SW (RES (E (RENS r56 r181 (SW r2826))) (SW r2816))))) (.win ⟨0x480068007c007e007fc07f807f807f807fc07fe07ff000006000000060002,0x80080008400820081c080008060804080408020801080003ff88000300080000⟩) rfl
set_option maxRecDepth 8192 in
def r2989 := fixed (RNS (SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW (RE (SW (RE r2344)))) r584)))) (SW (REN r2344 r1199)))) r1082)) (SW (RENS (SW (RES (SW (RES r2657 (E (RES (SW (RES (E (RNS r543 (E (RS (SW (RENS r2325 r192 r177)))))) (E (RES (SW (RES (SW (RES r2325 r177)) r2531)) (E (RES r815 r2531)))))) (SW (REN r2329 r1692)))))) (E (RES r2657 (SW (REN (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r1969 r1220 r2142)))))))))) r1679)))))) r1484 r1688))) (.lose ⟨0xf02af0067403d6037103d781f7c1d5a157f0f77b556d4000055af46bf001f040,0x8400c100a00080008840842082208120803080008000ffef00008800a7608aa⟩) rfl
set_option maxRecDepth 8192 in
def r2990 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2391 (N (RNS (SW (RNS r1980 r2234)) (N (RNS r185 r2234)))))) (N (RNS r28 (N (RNS (SW (RNS r1980 (SW (REN r1 (N (RENS r203 r130 r2208)))))) (N (RNS r185 r2292))))))))))) (.lose ⟨0x6bc04a0002c000000080008000800080008000800080001fffdfd69ffd40008,0x8b020240000200100000000000000000000000117b560002000200000002⟩) rfl
set_option maxRecDepth 8192 in
def r2991 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS r1941 (SW (RENS (SW r2126) r1484 r1688)))) (N (RNS r874 (N (RNS r1912 r1465)))))) r2442)) (E (RES r3 (E (RS (SW (RNS r2674 r2803)))))))) (N (RNS r236 r2703))) (.lose ⟨0xff02ff00ff007f003f003f001f001f001f021f01af02b7000055ff47ff01ff04,0x8400810080808040804080208020822084a080008400d5ff80008800a6008a⟩) rfl
set_option maxRecDepth 8192 in
def r2992 := fixed (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (SW r2991) r3)))))) r327)) (.win ⟨0x8ff8fff817f807f803f801f801f800f800f800f810f80d7815b80002affb7ff8,0x5000420040804040402040204010401041104250400042006affc00040004⟩) rfl
def r2993 := SW (RNS r2992 r229)
set_option maxRecDepth 8192 in
def r2994 := fixed (N (RNS (SW (RN (N (RENS r145 r151 (SW (RENS r1 (SW (RNS (SW (RNS (SW (RNS (SW r2462) r2442)) (E (RES r3 (E (RS r2844)))))) (N (RNS r312 r2703)))) r3)))))) r327)) (.win ⟨0x2ff00ff007f003f003f001f001f001f021f01af02b7000055ff6fff51ff1fff0,0x400810080808040804080208020822084a080008400d5ff800000008000a0008⟩) rfl
set_option maxRecDepth 8192 in
def r2995 := fixed (SW (RNS r2879 (N (RN (E (RN r2749)))))) (.win ⟨0x8050c050005000500010000000000000000000000054005a0055005280514050,0x2001000020000080002000080000000000000054000000000000000000000000⟩) rfl
def r2996 := SW (RN r2995)
def r2997 := SW (RNS r2995 r3)
set_option maxRecDepth 8192 in
def r2998 := fixed (SW (RNS (SW (RNS r2753 r3)) r2892)) (.win ⟨0x8e00840080008000000000000000000000000000a00090008800840082008,0x100100009000201000040000000000000000000a000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r2999 := fixed (SW (RNS r2921 r2790)) (.win ⟨0x8000f80000000000000000000000001400120011001080104000200010000800,0x401000004000000000000000014000000000000000000200008000000008000⟩) rfl
def r3000 := RNS r2921 (N (RNS r28 r2788))
set_option maxRecDepth 8192 in
def r3001 := fixed (N (RNS (E (RN (E (RN (N (RNS r2859 (SW r2800))))))) (SW (RENS r391 r121 r122)))) (.win ⟨0x408078804080408000801c80008000800007fff2fd67fff0000580f200814080,0x8000000040080000400200002000106bf5800000008000000080004400a0000⟩) rfl
set_option maxRecDepth 8192 in
def r3002 := fixed (REN r1581 (E (REN r1504 (E (RN (N (RNS (SW (RNS (SW r1441) (N r1441))) r929))))))) (.lose ⟨0x400440040004000400000000000000000000000000000007c0004007f8024004,0x800020000008000200000000000000000000000040080000180800000408⟩) rfl
set_option maxRecDepth 8192 in
def r3003 := fixed (RE (E (RES r2860 (E (RES (SW (RES r2388 (E (RES r1985 (E (RES r81 (E (RES (SW (RES r1539 (E (RES (SW (RES r982 r2)) (E (RES r183 (SW (RES (E (RENS r181 r184 (E (RES r336 (SW (RENS r726 r1954 r1955)))))) r1844)))))))) r2351)))))))) r2360))))) (.lose ⟨0x1c001c001c0016001c001c001e001e001e001f001f801f801fffdfa000001c,0x8020002000200021002000200021002100208020002000600020003fd020⟩) rfl
set_option maxRecDepth 8192 in
def r3004 := fixed (REN r1602 (E (REN r873 (E (RN (N (RNS (SW (RNS r2680 (SW (RENS (SW r431) r327 r124)))) r2972))))))) (.lose ⟨0x20643e742044004400440044004400400007fff6fff507f7bff029f781f281f4,0x208800041081000000000000008008757f80008000800080008400814082208⟩) rfl
set_option maxRecDepth 8192 in
def r3005 := fixed (RES (SW (RES (E (RENS r254 r225 (SW (RENS (E (RENS r24 r510 (SW (RENS r2326 (SW (RNS r930 r2289)) (N (RNS r3 r2289)))))) r929 r930)))) (E (RES (SW (RES (SW (RES (SW r2369) (E (RES (SW (RES (SW r1892) r1081)) (E (RES r709 (E r1892))))))) r930)) (E r2714))))) (E (RES r1791 (SW (RENS (E (RENS r541 r1897 (SW (RENS r2056 (SW (RNS r324 r2704)) (N (RNS r3 r2704)))))) r323 r324))))) (.lose ⟨0xf800f500dfc0fd00ffc0fe80fff0fff0fffe0000c00040008000c0000000e,0x801050102410001006100010011000100030000fffb000020012001000030010⟩) rfl
set_option maxRecDepth 8192 in
def r3006 := fixed (N (RN (N (RNS r2859 (N (RNS r2458 (N (RNS r28 (N (RNS r2689 (N (RNS r185 (N (RNS r1790 (SW (RN r2552)))))))))))))))) (.win ⟨0x103c10881448040807c8040800080008000800080001fffdbffdfffc417d027c,0x81c20502201000200800082002000000000000117ffe00020002000200021482⟩) rfl
set_option maxRecDepth 8192 in
def r3007 := fixed (RES (SW (RES (SW (RES r2609 (N (RNS (SW r2240) r2242)))) r2765)) (E (RES (SW (RES r2609 (N (RS r2242)))) r2765))) (.lose ⟨0x1110009ff05000000000000000000000000000000000000107fc80004400220,0x8000000082800000000000000000000000000010006080000020810000⟩) rfl
def r3008 := RES (SW r2841) (E r2841)
set_option maxRecDepth 8192 in
def r3009 := fixed (REN (N (REN r2214 r1503)) (E (REN r2214 (E (REN r2172 (E (RN (N (RNS (N (RNS (N (RNS r2859 (N (RNS (SW (RNS r2398 (E (RS (E (RES (SW r1988) (E r1988))))))) r2690)))) (SW (RENS r1525 (SW (RNS (SW r1225) (N r1225))) r1524)))) r1743))))))))) (.lose ⟨0x4048004800480040000fffedcecfffe2220a03e2004bc042404ffe44404bfe48,0x8100a0000010008fffb000100010000008101400401000000210000003100000⟩) rfl
def r3010 := SW (RNS r2824 r2892)
set_option maxRecDepth 8192 in
def r3011 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (N (RNS r2682 r1722)))) r2690))))) (.lose ⟨0x7c00080008000800080008000800080008000800080001fffdf9d9fffc0440,0x28080020000000000000000000000000000000000117ff60002000200000102⟩) rfl
def r3012 := N r3011
set_option maxRecDepth 8192 in
def r3013 := fixed (RNS (SW (RNS r2541 (E (RES (SW (RES r1590 (E (RS (SW (RENS (E (RES (SW (RS (E (RS (SW (RENS r2522 r978 r2318)))))) r2524)) r844 r1205)))))) (E (RES r58 (E (RS (SW (RENS (E (RES (SW (RS (N (RS (N (RS (SW (REN (SW (RE (SW (RE (SW (RE (E (REN r2314 r125)))))))) r1877)))))))) r2524)) r1204 r1205)))))))))) (N (RNS r2541 (N (RNS r439 (N (RNS r901 (SW (REN r2526 r1034))))))))) (.lose ⟨0xf805b800fa00fb001881bbc0ea00fbf0eb586bf53b7ea800002bf82de801f808,0x400060205010401844204010431040904018400040005abfc000050041e0412⟩) rfl
set_option maxRecDepth 8192 in
def r3014 := fixed (N (RNS (SW (RN (N (RENS r145 r151 (SW (RENS r1 (SW (RNS (SW (RNS (SW (RNS (SW (RNS r2705 (N (RNS r893 r2328)))) r2251)) (N (RNS (SW (RNS r2705 r2334)) r2251)))) (N (RNS r312 r2821)))) r3)))))) r327)) (.win ⟨0x215001f001400140014001400140014001400340014000055ff6faf51aa1bff0,0x400810080008000000000000000000000200040002055eb800000008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r3015 := fixed (RNS (SW (RNS r1344 (N (RNS (SW (RNS r714 (N (RNS r2489 (N (RNS r185 r2668)))))) (N (RNS r825 (N (RNS (SW (RNS r287 (E (RS (SW (RENS r2280 r603 r2281)))))) (N (RNS r185 (N (RNS (SW (RNS r567 r2664)) r747)))))))))))) (N (RNS r488 (N (RNS (SW (RNS r895 (N (RNS r2489 (N (RNS r586 r2668)))))) r1896))))) (.lose ⟨0xff000b0002000300020002000200020002000200220012000a00005aff6bfe00,0x800080000000800000000000000000200040000000005aff80008000b6⟩) rfl
def r3016 := SW (RNS r2845 r2882)
set_option maxRecDepth 8192 in
def r3017 := fixed (SW (RENS (E (RS r2970)) r2687 r2652)) (.win ⟨0x1002f800a000f800a000b002a8012000b8000015401320111011881140012800,0x404000004000001040300050000040000155c000000000000000020040a0002⟩) rfl
set_option maxRecDepth 8192 in
def r3018 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (N (RNS (SW (RNS r1980 r2482)) (N (RNS r185 r2482)))))) r2726))))) (.lose ⟨0x43c04200020002000200020002000200020002000200001fffdff59fffc0000,0x88020200000000000000000000000000000000417bd60002000200000002⟩) rfl
def r3019 := N r3018
def r3020 := E (RENS r2366 r2932 r2825)
set_option maxRecDepth 8192 in
def r3021 := fixed (SW (RNS (SW (RNS (SW (RNS (N (RENS r984 r985 (SW (REN (SW (RE (SW (RE r2336)))) r1593)))) (SW (REN r2336 r1823)))) r1918)) (E (RES (SW r2843) (E r2843))))) (.win ⟨0xd000fa03eb01b8818bc0ebe0bad08bf86bbdaab6a000002d5824f80650057800,0x603050404000442042104110409040184000400057f58000040041004080002⟩) rfl
def r3022 := SW (RES r2957 (E (RE (N (RE r2827)))))
set_option maxRecDepth 8192 in
def r3023 := fixed (REN r2863 r2864) (.lose ⟨0x3fff800020000,0x80000000000000000000000000000000000000000000000c000000040000⟩) rfl
set_option maxRecDepth 8192 in
def r3024 := fixed (REN r2865 r2866) (.lose ⟨0x80008000800080008000800080008000800080008000800080000000a0008,0x800000000000000000000000000000000000000000000010000e00000000⟩) rfl
def r3025 := N r3023
set_option maxRecDepth 8192 in
def r3026 := fixed (E r3023) (.win ⟨0x7fff000040002,0x1000000000000000000000000000000000000000000000018000000080000⟩) rfl
def r3027 := N r3024
def r3028 := E r3024
def r3029 := E (RN r3026)
def r3030 := E (RENS r2865 r2866 r26)
def r3031 := E (RES r3027 r26)
def r3032 := N (RNS r3026 r26)
def r3033 := REN (N r2869) (E r2869)
def r3034 := REN (N r2870) r2871
def r3035 := RES r2873 r2874
def r3036 := N (RNS r3029 r313)
def r3037 := SW r3035
def r3038 := N (RNS r3029 r332)
set_option maxRecDepth 8192 in
def r3039 := fixed (N (RENS r2863 r2864 r514)) (.win ⟨0x40004000400000000000000000000000000000000003fff9000280014000,0x20000000000080002000000000000000000000000002000c0000000400000000⟩) rfl
def r3040 := N (RN (SW (RN r3039)))
def r3041 := N (RENS r2863 r2864 r556)
set_option maxRecDepth 8192 in
def r3042 := fixed (N (RENS r2863 r2864 (SW (RENS r124 r327 r123)))) (.win ⟨0x40004000400040000000000000000000000000000003fff9000280014000,0x20000000000000008000200000000000000000000002000c0000000400000000⟩) rfl
def r3043 := SW (RNS r3039 r3)
set_option maxRecDepth 8192 in
def r3044 := fixed (RNS r2879 (N r2877)) (.lose ⟨0x8020002000200020000000000000000000000028002400220021002080200020,0x400000000040001000000000000000280000000000000000000000004002⟩) rfl
set_option maxRecDepth 8192 in
def r3045 := fixed (RES r2880 (E r2878)) (.lose ⟨0x5000000000000000000000000000000000000007ff0000040002000100008,0x280000000000000000000000000000000108000000880000000010000⟩) rfl
def r3046 := N r3044
def r3047 := SW r3045
def r3048 := E r3045
def r3049 := N (RENS r2863 r2864 r659)
def r3050 := SW r1025
def r3051 := SW (RNS r3050 r3)
def r3052 := SW (RNS r3042 r25)
set_option maxRecDepth 8192 in
def r3053 := fixed (N (REN (N r2887) (E r2887))) (.win ⟨0x100010000000000000000000000000001400120011001080104010201010100,0x8000020000800000000000000000014000000000000000000000000000000000⟩) rfl
def r3054 := SW (RNS r3042 r632)
def r3055 := RNS r2898 r2899
def r3056 := N r3055
def r3057 := N (RNS r2901 (N r2900))
def r3058 := RES r2905 (E r2904)
set_option maxRecDepth 8192 in
def r3059 := fixed (SW (RNS r1151 (N (RNS r3029 r884)))) (.win ⟨0x8000c000000050005c0050001e0000000400000000000003fff9000280014000,0x20010000100004000000820020000100080002000002000c0000000400000000⟩) rfl
set_option maxRecDepth 8192 in
def r3060 := fixed (SW (RNS r1151 (N (RNS r3029 r1097)))) (.win ⟨0x8000c000000050005c0010001e0000000400000000000003fff9000280014000,0x20010000100004008000020020000100080002000002000c0000000400000000⟩) rfl
set_option maxRecDepth 8192 in
def r3061 := fixed (RNS (SW r2907) (N r2907)) (.lose ⟨0xff00000000000000000000000000800040002000100008000400020001000000,0x8000000000000000008001000000000000000000000000000000000082⟩) rfl
def r3062 := RNS (SW r2908) r2909
set_option maxRecDepth 8192 in
def r3063 := fixed (RNS (SW r2913) (N r2913)) (.lose ⟨0xe000000000000000000000000000002800240022002100208020402020000000,0x100000000000000000000028000000000000000000000000004000101002⟩) rfl
def r3064 := RES (SW r2914) (E r2914)
set_option maxRecDepth 8192 in
def r3065 := fixed (RES (SW r2917) (E r2917)) (.lose ⟨0x21001100090005000000000000000000000000000001f80000010000800040,0x280000000000000000000000802000004020000010000⟩) rfl
def r3066 := SW r3065
def r3067 := SW (RES (SW r2919) (E r2919))
def r3068 := E (RN (N (RNS (SW (RNS r2928 r633)) r2889)))
def r3069 := RNS r2921 r2922
def r3070 := N r3069
set_option maxRecDepth 8192 in
def r3071 := fixed (N (RENS r2 r3 (SW (REN r417 (N (RENS r8 r57 (SW (RENS r1 (SW (RNS (SW (RNS (SW r2853) r2702)) (N (RNS r236 (N (RNS r2558 (SW r2813))))))) r3)))))))) (.win ⟨0xff87ff854f842f843f801f01cf800b000b800200038002000200002affb7ff8,0x4000420042804840406042000030401000004000000040042affc00040004⟩) rfl
def r3072 := SW (RNS r3071 r633)
set_option maxRecDepth 8192 in
def r3073 := fixed (SW (RE (E (REN r2962 (N (REN (N r2723) r2724)))))) (.win ⟨0xa800000000000000000000000007c000020411021007ff009004500230010,0x8000000540000000000000000004008020014080000008800000088000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3074 := fixed (E (RENS r2873 (E (REN (N (REN r2249 (SW (RN (SW (RNS (SW r1355) (N r1355))))))) r2454)) r2874)) (.win ⟨0xa0000000000000000000000000000007c00004041207ff811004ff0250012,0x80000005000000000000000000000004008040018080088000000c8000000800⟩) rfl
def r3075 := E (RNS (N (RNS (SW (RNS r2362 r3)) (N (RNS r2362 r3032)))) r1505)
def r3076 := SW (RENS (SW (RES (SW r2374) (E r2374))) r2898 r2899)
def r3077 := E (REN (N (REN (N (RN (SW (RNS r1212 (N r1211))))) r2938)) r2939)
set_option maxRecDepth 8192 in
def r3078 := fixed (N (RENS r2863 r2864 r2681)) (.win ⟨0x14f800f800f8003000380020002000200020002000200003fffb7ffa83f9dff8,0x20040a04010400040000000400000000000000000042abfc0000000400040004⟩) rfl
def r3079 := N (RN (SW (RN r3078)))
def r3080 := N (REN (N r2941) (E r2941))
set_option maxRecDepth 8192 in
def r3081 := fixed (E (REN (N (REN (E (RNS (N (RNS (SW (RNS r1221 r3)) (N (RNS r1221 r929)))) r931)) r929)) r3077)) (.win ⟨0xa210a2102210221002100a00001fffc9579fffc2001483c6021f820a8217f212,0xc010000100040001820101b556000000020000000210000c020000014200000⟩) rfl
def r3082 := N (REN (N r2943) (E r2943))
def r3083 := E (RNS (N (RNS (SW (RNS r2540 r3)) (N (RNS r2540 r3032)))) r1505)
set_option maxRecDepth 8192 in
def r3084 := fixed (E (RE (E (RES r2860 (E (RES r2410 (E (RES r27 (E (RES (SW (RES r1978 (E (RES (SW (RES (E (RNS r24 r1505)) (SW (RENS (E (RENS r181 r184 (E (RES r774 r2566)))) r323 r324)))) (E (RES r183 (E (RES (SW (RES (E (RNS r56 r931)) r930)) (E (RES r181 (E (RES (E (RNS r357 r610)) r2566)))))))))))) (E (RES r181 (E (RES r1789 (E r2817))))))))))))))) (.win ⟨0x38002c00380039c03800380038003fe0380038003c0038003fffbd0000003a,0x10040004040420040204000402040004010400040004000c00040007e8040⟩) rfl
set_option maxRecDepth 8192 in
def r3085 := fixed (RE (E (RES (SW (RES (E (RENS r2 r3 (SW (REN r2988 (SW (RNS r147 r121)))))) r147)) r2886))) (.lose ⟨0x360038003780248034e03e003f003fe03fc03fc03fc03fe03ff03ff800003c,0x804080000042204300415040e040004030402040204010400840003ffc40⟩) rfl
def r3086 := N r3085
set_option maxRecDepth 8192 in
def r3087 := fixed (E (REN r2962 (E (REN (N r2808) (E r2808))))) (.win ⟨0x7c000020411001007ff021005100690055004a,0x8025000000000000000000040080200140800000088000000880000000000080⟩) rfl
def r3088 := E (RE r3087)
set_option maxRecDepth 8192 in
def r3089 := fixed (E (REN (N r2958) (E r2958))) (.win ⟨0x5e00700058007000700058007000780070007e007e007a007a000000740072,0x81008100800084000000800084008000820080008000800080007d00800000⟩) rfl
set_option maxRecDepth 8192 in
def r3090 := fixed (REN (N r2959) (E r2959)) (.lose ⟨0x2c0038002dc0380038002c0038003c0038003f003f003d003d0000003a0038,0x40804040420042200000400042004000410040004000400040003e80400000⟩) rfl
def r3091 := E r3090
def r3092 := N r3090
def r3093 := N (REN (N r2960) (E r2960))
set_option maxRecDepth 8192 in
def r3094 := fixed (RNS (SW (RNS r1541 (N (RNS (SW (RNS (N (RES r25 r930)) (N (RNS r1077 (N (RNS r185 r2728)))))) (N (RNS r200 (N (RNS r1106 (N (RNS r185 (N (RNS (N (RES r356 r122)) (SW (RENS r2302 (N (RENS (N r598) r186 r202)) r2301)))))))))))))) (N (RNS r185 (N (RNS r1389 (N (RNS r2798 (N (RNS r825 (N (RNS (SW (RNS r602 (SW (RENS r2302 r840 r2301)))) (N (RNS r825 (N (RNS (SW (RNS r1191 r2504)) (N (RNS r1191 r1185))))))))))))))))) (.lose ⟨0xff80058001800180010001000100010001000100010009000500002bffadff00,0x400040004000400000000000000000000008001000002bff8000500056⟩) rfl
set_option maxRecDepth 8192 in
def r3095 := fixed (RES r2964 (E r2963)) (.lose ⟨0x50000000000000000000000000000000010000800003ff800002000100008,0x280000000000000000000000010002000000004400000044000010000⟩) rfl
def r3096 := SW r3095
def r3097 := E r3095
def r3098 := SW (RNS r2999 r2923)
def r3099 := E (RENS r2737 r2932 r2858)
def r3100 := E (REN (N r2971) (E r2971))
set_option maxRecDepth 8192 in
def r3101 := fixed (REN r2974 (E r2973)) (.lose ⟨0x40f8403000380020002000200020002000200003fffb7ffa83fbdff814fa40f8,0x10480042000000400000000000000000042abfc000400040004000420040a04⟩) rfl
set_option maxRecDepth 8192 in
def r3102 := fixed (E (RES (SW (RES (SW (RES (SW (RE (SW (RE (SW r3005))))) r328)) r26)) r2868)) (.win ⟨0x1a0016001a8012801e001f001ea01bf81fa01ff81fd01ffe1ffe1fffc0001e,0x208020000100214020a020482000200c200020022000200060001fff60⟩) rfl
set_option maxRecDepth 8192 in
def r3103 := fixed (SW (RES (E (RENS (E (RENS r26 (N (RES r3102 r24)) r25)) r626 r780)) r317)) (.win ⟨0x16a81a88128f9e0a1f021ea21bf81fa01ff81fd01ffe1ffe1fffc0001ee01a8,0x8200020008100215060a1204c2001200c200020022000200060001fff6000000⟩) rfl
set_option maxRecDepth 8192 in
def r3104 := fixed (RNS (SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW (RE (SW (RE r2538)))) r584)))) (SW (REN r2538 r1199)))) r1082)) (SW (RENS (SW (RES (SW (RES r2732 (E (RES (SW (RES (E (RNS r543 (E (RS (SW (RENS r2522 r192 r177)))))) (E (RES (SW (RES (SW (RES r2522 r177)) r2693)) (E (RES r815 r2693)))))) (SW (REN r2523 r1692)))))) (E (RES r2732 (SW (REN (SW (RE (SW (RE (SW (RE (SW (RE (E (RENS r2316 r1220 r2317)))))))))) r1679)))))) r1484 r1688))) (.lose ⟨0xf02af0067403d6037103d781f401d7e156b0f7ea56fd4000055af46bf001f040,0x8400c100a00080008840802086208120803080008000f5ef00008800a7608aa⟩) rfl
def r3105 := REN (N r2977) (E r2977)
set_option maxRecDepth 8192 in
def r3106 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS r2569 r2574)) r2251)) (N (RNS (SW (RNS (SW (RNS r2686 r2173)) r2334)) r2251)))) (N (RNS (E (RN r1556)) (N (RNS (SW (RNS (SW (RNS r2529 r2173)) (N (RNS r2529 r2328)))) r2251)))))) (N (RNS r701 (N (RNS (SW (RNS (SW (RNS r2569 r2602)) r2251)) (N (RNS r2731 r2251))))))) (.lose ⟨0xff800a000f800a000a000a000a000a000a000a001a000a000016ff92df93d500,0x400000004000000000000000000000100020001016f58000000064004a⟩) rfl
set_option maxRecDepth 8192 in
def r3107 := fixed (N (RNS r28 (N (RNS (SW (RNS r1980 (SW (RENS r1 (N (RENS r203 r130 (N (RNS r1314 (N (RNS r2719 (N (RNS r386 (N (RNS (SW (RNS r568 (E (RS (SW (RENS r2280 r910 r2281)))))) (N (RNS r715 (N (RNS r2667 r1226)))))))))))))) r3)))) (N (RNS r185 (N (RNS r1790 (N r3015))))))))) (.win ⟨0xb0102010300020002000200020002000200220012000a00005fff6ffe1fff0,0x800082000080800000000000000000200040000000005eff80008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r3108 := fixed (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (SW (RN (N (RENS r385 r386 (N (RNS r1556 (N (RNS (SW (RNS r1057 (N (RNS r1077 (N (RNS r302 r2840)))))) (N (RNS r386 (N (RNS r1218 (N (RNS r799 (N (RNS (N (RES r742 r122)) (SW (RENS r2486 (N (RENS r1096 r186 r202)) r2485)))))))))))))))))))))) r960)))) r1045) (.lose ⟨0x480c4008780808081f080808000800080088004800280001fffc97f9fffc0008,0x10000c02800001002000108004000080010000000001b5f60000000200000002⟩) rfl
set_option maxRecDepth 8192 in
def r3109 := fixed (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N r3108))))))))) (.win ⟨0x809000900090089004900280001fffc97f9fffc0009480c4009f808a8097f092,0x18014000080010000020001b5f6000000020000000210000c020000010200000⟩) rfl
set_option maxRecDepth 8192 in
def r3110 := fixed (RENS (SW (RES r2733 r2)) (E (REN r1695 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1794 (N (RNS r1790 (SW (REN r3 (N (RENS r495 r284 (N (RNS r1046 (N (RNS r1218 (N (RNS r386 (N (RNS r1398 (SW (RENS r2486 r1228 r2485)))))))))))))))))))))) r960)))) r1045)))))))))) (E (RES (SW (RES r2571 r2543)) r2766))) (.lose ⟨0x2199809f08db44957fc0001fffcb5f9fffc08014a0c4009f808a809ff49aa294,0xc000182050000020001affe000000020000000210000d0200000142008000820⟩) rfl
set_option maxRecDepth 8192 in
def r3111 := fixed (REN (N r2990) (E r2990)) (.lose ⟨0x9400058000000100010001000100010001000100003fffbfad3ffa800120d78,0x1604848000040020000000000000000000000022f6ac00040004000000040000⟩) rfl
def r3112 := N r3111
set_option maxRecDepth 8192 in
def r3113 := fixed (RNS (SW (RNS r1535 (N (RNS r2836 (N (RNS r185 (N (RNS r1106 (N (RNS r185 (N (RNS (N (RES r337 r122)) (SW (RENS r2302 (N (RENS (N (REN r360 r263)) r186 r202)) r2301)))))))))))))) (N (RNS r200 (N (RNS r2836 (N (RNS r185 (N (RNS r869 (N (RNS (SW (RNS (N (RES r263 r122)) (E (RS (SW (RENS r2086 r1201 r2085)))))) (N (RNS (N (RES r481 r122)) (N (RNS (SW (RNS (N (RES r511 r2)) r2504)) (N (RNS r825 (N (RN (N (RE (E (RES (SW (RE (E r598))) (E (RE r513))))))))))))))))))))))))) (.lose ⟨0xff80058001800180010001000100010001000100010009000500002affa3ff00,0x400040004000400000000000000000000008001000002aff8000440052⟩) rfl
set_option maxRecDepth 8192 in
def r3114 := fixed (SW (RNS r1980 (N r3113))) (.win ⟨0xffc0ffe0016000600060004000400040004000400040004002400140000affe8,0x15000000100010001000100000000000000000000002000400000abfe00010⟩) rfl
def r3115 := RNS r2881 r3046
def r3116 := SW r3115
set_option maxRecDepth 8192 in
def r3117 := fixed (RNS (SW (RNS (SW (RNS r2769 (E (RES (SW r1795) r1799)))) r2909)) (N (RNS (SW (RNS r2769 (E (RS r1799)))) r2909))) (.lose ⟨0xe000401040084004400240014000002800240022002100208020402020200000,0x10102000000000000000000028a00000000000000000000000000000401012⟩) rfl
set_option maxRecDepth 8192 in
def r3118 := fixed (E (RN (N (RNS r3072 r2889)))) (.win ⟨0x42f843f801f01cf800b000b800200038002000200003fffb7ffa8ffb7ff854fa,0x2805840406042000030401000004000000040042affc00040004000400042004⟩) rfl
def r3119 := E (REN r894 r3118)
set_option maxRecDepth 8192 in
def r3120 := fixed (E (RNS (N (RNS (SW (RNS r3071 r3)) r2885)) r1745)) (.win ⟨0x42fa43fa01f21cfa00b200ba0022003a002200200003fffb7ffa8ffb7ff954fa,0xa804840406042000030401000004000000040043affc00040004000400042004⟩) rfl
set_option maxRecDepth 8192 in
def r3121 := fixed (RNS (SW (RNS (SW (RNS (N (RENS r984 r985 (SW (REN (SW (RE (SW (RE r2530)))) r1593)))) (SW (REN r2530 r1823)))) r1918)) (E (RES (SW (RES (SW (RES (SW (RS (E (RS (SW (RENS r2522 r646 r2318)))))) r2711)) r2857)) (E (RES (SW (RES (SW (RS (E (RS (SW (RENS r2522 (N (RNS r2304 (N (RNS r28 r2091)))) r2318)))))) r2711)) (E (RES r27 r2711))))))) (.lose ⟨0xf407d603f103d781f401f7e156b0f7ea56fd4000005ab049f00ca00af001a000,0xa08080408840802086208120803080008000b5eb00000800820081000040c06⟩) rfl
def r3122 := N (REN (N r3002) (E r3002))
def r3123 := REN (N r3003) (E r3003)
def r3124 := E r3123
def r3125 := N r3123
def r3126 := N (REN r3012 (E (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 r123)) r2690)))))))
set_option maxRecDepth 8192 in
def r3127 := fixed (REN r873 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW (RENS r12 (SW (RNS (SW r3013) (SW (RENS r2096 r1945 (E (RS (SW (RENS (E (RES (SW (RS (E (RS (SW (RENS r2522 r1135 r2318)))))) r2524)) r1685 r1687)))))))) r28)))) r28)))))) r327)) r614)) r2889))))) (.lose ⟨0x40fb10189dbbd0ea00fbf0fb587bf53b7ea80003fffb7ffa83fbfff815fbc0fa,0x910485846204230439040904018400040007abfc000400040004000420040a04⟩) rfl
def r3128 := E r3101
set_option maxRecDepth 8192 in
def r3129 := fixed (REN (N (REN (N (REN (N (REN r1710 (E (REN r1012 (E (RN (N (RNS (SW (RNS r2112 r1470)) r988)))))))) r2930)) r1421)) (E (REN (N (REN r1874 r2930)) (E (REN r1816 r2930))))) (.lose ⟨0xa0a020a000a000200000003fffb7dea81fbd7f914bbe01b413afe8a6a0a3f8a0,0x400c00011000040003abfc00040004000400042b040b040a440004004000000⟩) rfl
set_option maxRecDepth 8192 in
def r3130 := fixed (N r3129) (.win ⟨0x20a000a000200000003fffb7dea81fbd7f914bbe01b413afe8a6a0a3f8a1a0a0,0xc00011000040003abfc00040004000400042b040b040a4400040040000000400⟩) rfl
set_option maxRecDepth 8192 in
def r3131 := fixed (REN (N (REN (N (REN (N (REN r1710 (E (REN r1012 (E (RN (N (RNS (SW (RNS r2114 r1470)) r988)))))))) r2931)) r1421)) (E (REN (N (REN r1874 r2931)) (E (REN r1816 r2931))))) (.lose ⟨0xa0a020a000a000200000003fffb7dea81fbd7f914bbe01b413afe8a6a0a3f8a0,0x400c00011000040003abfc000400040004000423040b040a440004004000000⟩) rfl
def r3132 := N (REN (N (RN r2986)) (N (RENS r2863 r2864 (SW (RENS r353 r327 r352)))))
def r3133 := N (REN r3019 (E (RN (N (RNS r2859 (N (RNS r2409 r2726)))))))
set_option maxRecDepth 8192 in
def r3134 := fixed (E (RE (N (RE (N (RE (E (RENS r2766 (N (RENS (E (RENS (SW (RES r2734 r2)) r2932 r2854)) r1 r2)) r2765)))))))) (.win ⟨0xfffe5a00ff000400a0002000fc005400ff80d400ab00cc00fa80da40aba,0xd55300000001000000810200040100000081000001c10000008100400021000⟩) rfl
def r3135 := REN r3012 (E r3011)
def r3136 := E r3135
set_option maxRecDepth 8192 in
def r3137 := fixed (SW (RNS (SW (RN (N (REN r2024 (N (REN (N (REN (E (RENS r611 (N (RES (E (RES (SW (RES r2945 r2)) (E (RES r2945 r611)))) r122)) r610)) (E (REN (N (RE (E (RES (SW (RES r2945 r891)) r932)))) r1505)))) r1760)))))) r2034)) (.win ⟨0x9e02dbe01e001bf01e801a801e801bfe00001eebda9f56aa9a8e528f9e0b5e02,0x202500012010000020080000200220001febe000000020002000010021500000⟩) rfl
def r3138 := N (RNS r3 (N (RNS r2999 r3070)))
def r3139 := E (REN r3079 r2975)
set_option maxRecDepth 8192 in
def r3140 := fixed (RNS (SW (RNS (SW r2989) (N (RNS r874 (N (RNS (SW (RNS (N (RENS r145 r151 (SW (REN (SW (RE (SW (RE r2341)))) r301)))) (SW (REN r2341 r1034)))) r1465)))))) (E (RES (SW (RES (SW (RS (SW (RENS r2672 r2323 r2477)))) (E (RS (SW (RENS r2672 r2322 r2477)))))) (SW (RENS (SW (RES (SW r2722) (E (RES r2 r2516)))) r2271 (E (RES r260 (E r2722)))))))) (.lose ⟨0xfc0bfc03fd01fd80fc40f5e07df07d6855fc3dded55b50000157fd1bfc01fc10,0x21003040282020102210210820882048200c200020003fffc000220029e022a⟩) rfl
def r3141 := N r3135
def r3142 := REN r3019 (E r3018)
set_option maxRecDepth 8192 in
def r3143 := fixed (E (REN (N (REN r2968 (E r2967))) (E (REN r1506 (E (REN (N (RE (E (RES (E (RES r2860 (E (RES (SW (RES r2388 r629)) r2360)))) r1506)))) r1956)))))) (.win ⟨0x5be07140714059407140794070407e007e007a007a000000750071805f40716,0x841084100000800084008200828080208000800080007d00800000008000800⟩) rfl
set_option maxRecDepth 8192 in
def r3144 := fixed (N (RNS (E (RN (E (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (E (RS (E (RS r1123)))))) r3107)))))))) (SW (RENS r190 r121 r122)))) (.win ⟨0x402078204020402000201a20012000a00007fff6ffe7fff100b5102210314020,0x8000000040080000a00240004000005eff80008000800000008000c60020808⟩) rfl
def r3145 := E r3142
set_option maxRecDepth 8192 in
def r3146 := fixed (E (REN r3079 (E (RN (N (RNS (SW (RNS r2680 r229)) r2972)))))) (.win ⟨0xc1f0006018700040004000400040004000400007fff6fff507f7bff229f601f2,0x2090808200004080000000000000000008557f8000800080008000840085408⟩) rfl
def r3147 := REN r2980 (E r2979)
def r3148 := E (RENS (SW (RES r2964 r2)) r2565 r3097)
set_option maxRecDepth 8192 in
def r3149 := fixed (REN r3025 r3026) (.lose ⟨0x7fff0000400020000,0x800000000000000000000000000000000000000000180000000800000000⟩) rfl
def r3150 := REN r3027 r3028
set_option maxRecDepth 8192 in
def r3151 := fixed (N r3149) (.win ⟨0x7fff00004000200010000,0x8000000000000000000000000000000000000000001800000008000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3152 := fixed (E r3149) (.win ⟨0xfffe0000800040002,0x1000000000000000000000000000000000000000000300000001000000000⟩) rfl
def r3153 := E r3150
set_option maxRecDepth 8192 in
def r3154 := fixed (E (RENS r1 r3153 r3)) (.win ⟨0x42004000400040004000400040004000400040004000000050004800440042,0x4000100000000000000000000000000000000008000700000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3155 := fixed (E (RENS r3027 r3028 r26)) (.win ⟨0x20002080208020002000200020002000200020002000200000002800240022,0x800000010000400000000000000000000000000000400038000000000000⟩) rfl
def r3156 := N (RENS r3025 r3026 r26)
def r3157 := RE r3154
def r3158 := SW r3157
def r3159 := E r3157
def r3160 := N (RENS r3025 r3026 r146)
def r3161 := N (RNS r3152 r190)
def r3162 := N (RENS r3025 r3026 r293)
def r3163 := SW (RES r3154 r157)
def r3164 := SW (RES r3154 r292)
def r3165 := SW (RES r3154 r334)
def r3166 := SW (RES r3154 r548)
def r3167 := REN (N r3033) (E r3033)
def r3168 := REN (N r3034) (E r3034)
def r3169 := E (RES r3154 r560)
def r3170 := SW (RN (N (RENS r3025 r3026 r658)))
set_option maxRecDepth 8192 in
def r3171 := fixed (N (RN (SW (RN r3170)))) (.win ⟨0x100000000780000000000000000000000001fffc00010000800040000001d000,0xe000008008000040000000000000000000060000000200000000000010020000⟩) rfl
def r3172 := RN r3171
def r3173 := E (RES r3154 r678)
def r3174 := N (RNS (SW (RN (N (REN r24 (E r3172))))) r86)
def r3175 := SW (RE (SW (RES r3047 r3048)))
def r3176 := N (RNS (SW (RNS r327 r325)) (N (RNS r3152 r884)))
def r3177 := N (RNS (SW (RNS r327 (E (RS r657)))) (N (RNS r3152 r1097)))
def r3178 := SW (RNS (N (RENS r3025 r3026 (SW (RENS r611 r717 r610)))) (SW (RENS r124 r323 r123)))
def r3179 := E (REN r3158 r1420)
set_option maxRecDepth 8192 in
def r3180 := fixed (RNS (SW r3055) r3056) (.lose ⟨0xff00000000000000000000010000800040002000100008000400020001000000,0x8000000000000100020000000000000000000000000000000000000082⟩) rfl
def r3181 := SW r3180
def r3182 := N r3180
set_option maxRecDepth 8192 in
def r3183 := fixed (N (REN (E (RNS (N (RNS (SW (RNS r795 r3)) (N (RNS r795 (N r792))))) r1246)) (SW (RN (N (RENS r3151 r327 r258)))))) (.win ⟨0x38040004080400040004000400000007fff2000500028001000780028005a004,0xc000040010000400000000080006001800000008000000004008000020080800⟩) rfl
set_option maxRecDepth 8192 in
def r3184 := fixed (N (REN r1602 (SW (RN (N (RENS r3151 r327 r124)))))) (.win ⟨0x20042004000400040004000400000007fff2000500028001000780020005a004,0xc000400010000000000000080006001800000008000000004008000020080000⟩) rfl
def r3185 := RNS (SW r3061) (N r3061)
def r3186 := SW r3185
def r3187 := N r3185
set_option maxRecDepth 8192 in
def r3188 := fixed (RNS (SW r3062) (N r3062)) (.lose ⟨0xe000000000000000000000000000002800240022002100208020402020200000,0x100000000000000000000028000000000000000000000000000000401012⟩) rfl
set_option maxRecDepth 8192 in
def r3189 := fixed (SW (RE (E (REN r2794 (E (REN r2716 (E (REN r2766 (N (RENS r3099 r1 r1)))))))))) (.win ⟨0x2ae800003fff96803fc00100280008003f0015003fe035003fc03b003ae03fc,0x840003574c000000040000020408001004000002040000070400000204000000⟩) rfl
def r3190 := RNS (SW r3063) (N r3063)
set_option maxRecDepth 8192 in
def r3191 := fixed (E (REN (SW (RES (SW r3064) (E r3064))) r2)) (.win ⟨0x1020082004200220012000a0000000000000000000000000000000201fc0002,0x201000000000000000000000005000000000000000000000002000402010000⟩) rfl
set_option maxRecDepth 8192 in
def r3192 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (N (RNS (SW (RNS (N (RES r25 r1955)) (N (RNS r1545 (N (RNS r185 r2987)))))) r1722)))) (N (RNS r28 (N (RNS (SW (RNS r1980 (N (RNS r1543 (N (RNS r200 r2987)))))) r1724))))))))) (.lose ⟨0xc00080008000800080008000800080088004800280001fffdf9f9fffc0408,0x20080020000000000000000000000800100000000017f560002000200000102⟩) rfl
set_option maxRecDepth 8192 in
def r3193 := fixed (E (REN (N (RN (N (RNS (SW (RNS r2928 r25)) (N (RNS r2864 (SW (RENS r3 r327 r152)))))))) r3068)) (.win ⟨0x87f003e0397001e0017001600170004000700007fff6fff51ff7fff229f685f2,0x8090c0840000608020002080200000800855ff8000800080008000840081008⟩) rfl
def r3194 := E (RENS r2739 r3109 r2854)
set_option maxRecDepth 8192 in
def r3195 := fixed (REN (N (REN r1934 (E (REN r1803 (N (RENS (E (RNS (N (RNS r2113 r2903)) r1745)) r948 r1058)))))) (E (REN (N (REN (N (REN (N r2924) (E r2924))) r1450)) (E (REN r1940 (N (RENS (E (RNS (N (RNS r2113 r2910)) r1745)) r1350 r1449))))))) (.lose ⟨0x7c5010501050005000100000001fffdbef540fdebfc8a5df00df09d7f4535050,0x80008200200008800020001d5fe0002000200020002158205820522000200200⟩) rfl
set_option maxRecDepth 8192 in
def r3196 := fixed (E r3195) (.win ⟨0xf8a020a020a000a000200000003fffb7dea81fbd7f914bbe01be13afe8a6a0a2,0x10400400011000040003abfc00040004000400042b040b040a44000400400⟩) rfl
set_option maxRecDepth 8192 in
def r3197 := fixed (REN (N (REN r1934 (E (REN r1803 (N (RENS (E (RNS (N (RNS r2115 r2903)) r1745)) r948 r1058)))))) (E (REN (N (REN (N (REN (N r2925) (E r2925))) r1450)) (E (REN r1940 (N (RENS (E (RNS (N (RNS r2115 r2910)) r1745)) r1350 r1449))))))) (.lose ⟨0x7c5010501050005000100000001fffdbef540fdebfc8a5df00df09d7f4535050,0x80008200200008800020001d5fe0002000200020002118205820522000200200⟩) rfl
set_option maxRecDepth 8192 in
def r3198 := fixed (RENS (SW (RS (N (RNS (SW (RNS r2354 (E (RS r2805)))) (N (RNS r303 (SW (RENS (E (RES r2672 r2330)) (N (RENS r1413 r1414 (SW (REN (SW (RE (SW (RE r2329)))) r2154)))) r2377)))))))) (SW (RNS r3021 r2456)) (E (RS (SW (RENS r2672 (SW (RNS (SW r2555) (N (RNS (E (RN (E (RN r303)))) (SW (REN (SW (RE (SW (RE (SW (RE (E (RENS r1969 r125 r2142)))))))) r2087)))))) r2673))))) (.lose ⟨0xfd01fd80fc40fde075f07d6855fc35dedd5b50000157fd1ffc07fc03fc01fc00,0x282020002210210820882048200c200020003fffc0002200288020402020300⟩) rfl
set_option maxRecDepth 8192 in
def r3199 := fixed (N (RNS r28 (N (RNS r3114 (N (RNS r185 (N (RNS r1790 (N (RNS (SW (RNS r1344 (N r2729))) (N (RNS r488 (N (RNS r2798 r1896)))))))))))))) (.win ⟨0xb0003000300020002000200020002000200020012000a00005fff6ffe1fff0,0x800080008000800000000000000000000010002000005fff80008000a0000⟩) rfl
set_option maxRecDepth 8192 in
def r3200 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS r2819 r14)) (N (RNS r2819 (N (RNS r796 (SW (RENS (SW r2118) r2053 (E r2118))))))))) r3)) (N (RNS (SW (RNS (SW (RNS r2815 (N (RNS (SW (RNS (SW (RNS r2686 r2335)) (E (RS (E (RS (SW (RNS (SW (RNS r1867 r1656)) r2071)))))))) (N (RNS r701 (N (RNS r2686 (SW (RENS r2086 r1458 r2085)))))))))) r3)) (N (RNS r701 (N (RNS r2815 (N r2847)))))))) (.lose ⟨0xffc0efc00fc007c003c001c0014001000100010009000500001bffcb7fc9ffc0,0x210020702008200420002000200020000008001000001bffe0000000360026⟩) rfl
def r3201 := E (RES r3073 r3088)
set_option maxRecDepth 8192 in
def r3202 := fixed (N (REN (N (REN r2974 r442)) r3128)) (.win ⟨0x18700040004000400040004000400007fff6fff507f7bff029f481f3c1f18060,0xe00004080000000000000000008557f800080008000800084008540802080808⟩) rfl
set_option maxRecDepth 8192 in
def r3203 := fixed (N (REN (N (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (N r2823))) r2846)))))) (E (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (E (RS (E (RS r658)))))) r2846)))))))) (.win ⟨0x2010201000100f10001000100010001000100003fffbfff3fff8805a88110818,0x840440000100100000800000000000000022f7fc000400040000000400043000⟩) rfl
set_option maxRecDepth 8192 in
def r3204 := fixed (RENS (SW (RES r3 (E (RS (SW (RNS (SW (RNS (SW (RNS r2274 (SW (RENS r2376 r2166 (E (RES (N (RE (E (RNS r151 r2079)))) r2220)))))) r2297)) (N (RNS r2679 (N (RNS r2459 (SW (RENS r2376 r2365 (E (RES (N (RE r2082)) r2220)))))))))))))) (SW (RNS (SW (RNS (SW r2855) (N r2839))) (SW (RENS (E (RENS r8 r28 (E (RS (SW (RENS r2081 (N r2095) r2082)))))) r1945 r2550)))) (N (RNS (SW (RNS (SW r2842) (N (RNS r782 (SW (RENS (E (RES r2 r2367)) r1375 r1378)))))) (SW (RENS (E (RES r8 (SW (RENS r2298 (SW (RNS (SW (RNS r1867 (N (RNS r545 r1633)))) r2071)) r2092)))) r2053 r2550))))) (.lose ⟨0xfe057e01fec0fe407ea17ef13e213e943e4a3625be16be00000bfe0bfe01fe02,0x10801c20101012181108100410e4102c101c1000100010bff00001401060104⟩) rfl
set_option maxRecDepth 8192 in
def r3205 := fixed (REN (N (REN (N (RN (N (RNS r2859 (SW (RENS (SW (RS r660)) (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1794 (N (RNS r386 (N (RNS (SW (RNS r1342 r3)) (N (RNS r488 r2319)))))))))))) (E (RS r1224)))))))) r988)) (E (REN (N (RN (N (RNS r2859 (N (RNS r2458 (N (RNS r28 (N (RNS r2689 (N (RNS r185 (N (RNS r1790 (SW (REN r3 r2552)))))))))))))))) r3049))) (.lose ⟨0x42207d2010201f20142004200420002000200007fff6fff7fff32df529f3c0f0,0x1c0880400080200020800800080002000047fff8000800080008000846081708⟩) rfl
set_option maxRecDepth 8192 in
def r3206 := fixed (RES r3096 r3097) (.lose ⟨0x900050000000000000000000000000000000010000800003ff80000200010,0x28000000000000000000000001000200000000440000004410000⟩) rfl
def r3207 := E r3206
set_option maxRecDepth 8192 in
def r3208 := fixed (E (REN r3040 (E (RN (N (RNS r3072 r2883)))))) (.win ⟨0x87f083e039f00160017000400070004000400007fff6fff51ff6fff0a9f685f2,0x8090c0840000608020000080000000800855ff8000800080008000840085008⟩) rfl
def r3209 := E (RENS r3096 r2565 r3097)
set_option maxRecDepth 8192 in
def r3210 := fixed (E (REN r3183 (E (REN r1575 (E (REN r894 r2975)))))) (.win ⟨0xe1d0011021100110011001100100001fffdbffd41fdeffc4a7de07ce07d68192,0x110204000100000000020021d5fe000200020002000210020502088202020⟩) rfl
set_option maxRecDepth 8192 in
def r3211 := fixed (N (REN (N r3105) (E r3105))) (.win ⟨0x300000000000000000000000000007fff7f5a7ff5002a41ef212a100b0,0x80080040000800000000000000000005ef58000800080000000800002c080900⟩) rfl
set_option maxRecDepth 8192 in
def r3212 := fixed (N (REN r2364 (E (REN r3184 (E (REN r1602 (E (REN r873 (E (RN (N (RNS (SW (RNS r2680 r614)) r2889)))))))))))) (.win ⟨0x11c011c011c01140100001fffdbffd41fdeffc4a7de07ce07de819fe1d5811c,0xc000002000000020021f5fe00020002000200021002050208820202000001020⟩) rfl
set_option maxRecDepth 8192 in
def r3213 := fixed (N (REN r1475 (E (REN r1452 (E (REN r783 (E (RN (N (RNS (N (RNS r2859 (N (RNS (SW (RNS r2391 (E (RS r987)))) r3199)))) r663)))))))))) (.win ⟨0x480048004802480140000fffedffcfffe2016a0062006f8044804bf0498048,0xc000000002000410000ffff00010001000000010001080100010301000000800⟩) rfl
def r3214 := N (REN (N (REN r3019 r890)) r3145)
def r3215 := REN r3112 (E r3111)
def r3216 := E r3215
set_option maxRecDepth 8192 in
def r3217 := fixed (N (REN (N r3101) r3128)) (.win ⟨0x700040004000400040004000400007fff6fff507f7bff029f481f281f18060,0xc00000080000000000000000008557f800080008000800084008140802080008⟩) rfl
set_option maxRecDepth 8192 in
def r3218 := fixed (N (RNS r2859 (N (RNS (SW (RNS r2391 (N (RNS (SW (RNS r1980 r2912)) (N (RNS r185 r2912)))))) r3107)))) (.win ⟨0x2c0408040c0008000800080008000800080088004800280001fffdfff9fffc,0x2000208000202000000000000000000800100000000017bfe000200020000⟩) rfl
def r3219 := N (RN r3218)
set_option maxRecDepth 8192 in
def r3220 := fixed (N (REN r1475 (E (REN r1452 (E (REN r783 (E (RN (N (RNS r3218 r663)))))))))) (.win ⟨0x480048044802480140000fffefffcfffe001682040206f8044804bf0498048,0xc000040008000010000fdff000100010000000100010c0101010301000000800⟩) rfl
set_option maxRecDepth 8192 in
def r3221 := fixed (REN r1681 (E (REN r1012 (E (RN (N (RNS r3218 r988))))))) (.lose ⟨0x10241024102410240224012400a00007fff7ffe7fff000b410201037c0220024,0x8000000022000c0000080007eff800080008000000080008600808081008⟩) rfl
def r3222 := E r3221
def r3223 := N r3221
def r3224 := REN (N (REN r1681 r608)) r3222
set_option maxRecDepth 8192 in
def r3225 := fixed (RNS (SW (RNS (SW (RNS r2901 r1819)) r3057)) (N (RNS r2915 r3057))) (.lose ⟨0xe000400040084004400240014000002800240022002100208020402020200020,0x10100800100000000000000028a00000000000000000000000000000001042⟩) rfl
def r3226 := N r3225
set_option maxRecDepth 8192 in
def r3227 := fixed (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (SW (RNS (SW (RNS (SW (RNS (SW (RNS r2705 (N (RNS r874 r2328)))) r2251)) (E (RES r3 (E (RS (SW (RNS (SW (RNS r2560 r1246)) r2803)))))))) (N (RNS r236 r2821)))) r3)))))) r327)) (N (RNS (SW (RN (SW (RNS (SW (RNS (SW (RNS (SW (RNS r2802 (N (RNS (E r504) r2251)))) (N (RNS r2802 (N (RNS r796 r2251)))))) r3)) (N r3106))))) r327))) (.lose ⟨0xfff815f805f801f001f800a000a000a000a000a001a000a00003fffb7ff9bfd0,0x20040804000402000004000000000000010002000103ffdc000400060006⟩) rfl
def r3228 := RNS (SW r3117) (N r3117)
set_option maxRecDepth 8192 in
def r3229 := fixed (N (REN r3155 (N (RES (E (RES (SW (RES (SW (RES r2340 r26)) r2)) (E (RES (SW (RES r2340 r2)) r3031)))) r1504)))) (.win ⟨0x590071005400720071005fe070005f80740074005400000075ff6e00570070,0x80800086000080800000208000805080008040000080007f0180000000800080⟩) rfl
set_option maxRecDepth 8192 in
def r3230 := fixed (RNS (SW (RNS (SW r3104) (N (RNS r874 (N (RNS (SW (RNS (N (RENS r145 r151 (SW (REN (SW (RE (SW (RE r2536)))) r301)))) (SW (REN r2536 r1034)))) r1465)))))) (E (RES (SW (RES (SW (RS (SW (RENS r2577 r2323 r2578)))) (E (RS (SW (RENS r2577 r2322 r2578)))))) (SW (RENS (SW (RES (SW r2797) r2857)) r2271 (E (RES r260 (E r2797)))))))) (.lose ⟨0xfc0bfc03fd01fd80fc40f5e07d007df855ac3dfa95bf50000157fd1bfc01fc10,0x21003040282020102210200821882048200c200020003d7fc000220029e022a⟩) rfl
def r3231 := SW (RES (E (RENS r2766 (N (REN r3194 r1)) r2765)) r2926)
set_option maxRecDepth 8192 in
def r3232 := fixed (E (REN (N (REN (N r2935) (E r2935))) (N (RENS r3025 r3026 r617)))) (.win ⟨0xc10001001900110011001100110001000500000fffe4abcfffe4000a41e60102,0x10a00000006000000200028000c00080daab0000000100000001080006010⟩) rfl
set_option maxRecDepth 8192 in
def r3233 := fixed (REN (N r1909) r1910) (.lose ⟨0x2000200020000000000000000004000200010000800000078000000420022000,0x800040001000000000040008000000000000000040080000200800000000⟩) rfl
def r3234 := N r3233
set_option maxRecDepth 8192 in
def r3235 := fixed (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 r2795)) r3)))))) r327)) (N (RNS (SW (RN (SW r3200))) r327)))) (N (RNS r2864 r2796))))) (.lose ⟨0xfc007c003c001c0014001000100010009000500001fffdbffddffdfffc0efc,0x702808200420002000200020000008001000001fffe00020002000200021002⟩) rfl
def r3236 := N r3235
set_option maxRecDepth 8192 in
def r3237 := fixed (N (REN r3155 (E (REN (N r2982) (E r2982))))) (.win ⟨0x5900710074007a0077807a8075007f807e807fe07af0000074007a005f0070,0x80800086000080808080008040804080008020801080007d5880000000800080⟩) rfl
set_option maxRecDepth 8192 in
def r3238 := fixed (REN (N (REN (N (REN (N r2658) r442)) (E (REN r3040 (E r2658))))) (E (REN r387 (E (REN (N (RN (SW (RN (N (RENS r2863 r2864 r2475)))))) (E (RN (N (RNS (SW (RNS r2472 r229)) (N (RNS r2864 r2475))))))))))) (.lose ⟨0x36e803a803e002e0422035e056e0000fffedf5aa0fef7fe4568d03ef82a3006a,0xc8118c100414441094100010801aaff000100010001000108010a81004101610⟩) rfl
set_option maxRecDepth 8192 in
def r3239 := fixed (SW (RN (N (REN r1513 (SW (RN (SW (RN (SW (RN (N (RENS (E r3238) r23 r24)))))))))))) (.win ⟨0xb890880d7815b80003fffb7d6a83fbdff915a340fbe0a8c01bfdba00eaf0f8,0x7905250440042006abfc000400040004000420042a0401040584020403040104⟩) rfl
set_option maxRecDepth 8192 in
def r3240 := fixed (N (REN (N (REN (N (RN (N (RNS (SW (RNS r2992 r514)) r2883)))) r442)) (E (REN r3040 (E (RN (N (RNS r2993 r2883)))))))) (.win ⟨0x1bf001f001f001f021f01af02b700007fff6fff51ff7fff22ff68ff3c7f183f0,0xe4080608020822084a080008400d5ff800080008000800084008500808080c08⟩) rfl
set_option maxRecDepth 8192 in
def r3241 := fixed (REN (E (REN r2962 (N (RENS (E (RENS r2677 r2676 (E (RES (SW (RE (E (REN (N (RN (N (RNS r2502 (N (RNS (SW (RN (N (RENS (N (REN (N r2218) (E r2218))) r1883 r1884)))) (N (RN r2487)))))))) r2684)))) (E (RE r2812)))))) r323 r324)))) (N (RENS r3148 r23 r24))) (.lose ⟨0xf800004082204200ffe05200ea00d7c0b600d4,0x6a800000000000000000080100400281000000110000001100400001002100⟩) rfl
def r3242 := N (REN r2364 (E (REN r3184 (E (REN r1602 (N (RENS r3120 r540 r539)))))))
def r3243 := N (REN r3141 r3136)
set_option maxRecDepth 8192 in
def r3244 := fixed (E (REN (N (RN (SW (RN (N (RENS r2863 r2864 r2994)))))) (E (RN (N (RNS r2993 (N (RNS r2864 r2994)))))))) (.win ⟨0xc7f003f01bf001f001f001f021f01af02b700007fff6fff51ff7fff22ff60ff2,0x8090c0824080608020822084a080008400d5ff8000800080008000840085008⟩) rfl
set_option maxRecDepth 8192 in
def r3245 := fixed (RENS (SW (RS (N (RNS (SW (RNS r2354 (E (RS r2820)))) (N (RNS r303 (SW (RENS (E (RES r2666 r2524)) r2568 r2556)))))))) (SW (RNS (SW r3121) r2456)) (E (RS (SW (RENS (SW r2710) (N (RNS r303 (SW (RENS (SW (RES (E (RS (E (RS (SW (RENS r2522 (N (RS r2305)) r2318)))))) (E (RES r2799 r2694)))) r2568 r2556)))) r2711))))) (.lose ⟨0xfd01fd80fc40f5e07d007df85dac3dfa9dbf50000157ed1ffc07f803bc01fc00,0x282020102210200821882048200c200020003d7ec0002200288020400020300⟩) rfl
set_option maxRecDepth 8192 in
def r3246 := fixed (REN r3151 r3152) (.lose ⟨0xfffe00008000400020000,0x800000000000000000000000000000000000003000000010000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3247 := fixed (REN (N r3150) r3153) (.lose ⟨0x20002000200020002000200020002000200020002000000028002400220020,0x800000000000000000000000000000000000004000380000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3248 := fixed (N r3246) (.win ⟨0xfffe000080004000200010000,0x8000000000000000000000000000000000000030000000100000000000000000⟩) rfl
def r3249 := N r3247
set_option maxRecDepth 8192 in
def r3250 := fixed (E r3247) (.win ⟨0x40004000400040004000400040004000400040004000000050004800440042,0x1000000000000000000000000000000000000008000700000000000000000⟩) rfl
def r3251 := E r3246
def r3252 := RN r3248
def r3253 := RE r3250
def r3254 := SW r3252
def r3255 := N r3252
def r3256 := SW r3253
def r3257 := E r3253
def r3258 := RE r3256
set_option maxRecDepth 8192 in
def r3259 := fixed (N (RE (N (RE r3248)))) (.win ⟨0x3fff800020001000080004000200010000,0x800000000000000000000000000000c000000040000000000002000100000000⟩) rfl
def r3260 := RE r3259
def r3261 := N r3260
def r3262 := E r3260
set_option maxRecDepth 8192 in
def r3263 := fixed (E (RENS r1 r3250 r3)) (.win ⟨0x82008000800080008000800080008000800080000000a00090008800840082,0x400010000000000000000000000000000010000e000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3264 := fixed (N (RES r3259 r2)) (.win ⟨0x7fff0000400020001000080004000200018000,0x4000000000000000000000000180000000800000000000040002000180000000⟩) rfl
def r3265 := N (RES r3248 r23)
def r3266 := RN r3264
def r3267 := N (RENS r3151 r3152 r88)
def r3268 := SW r3266
def r3269 := N (RENS r3151 r3152 r124)
def r3270 := RES r3158 r3159
def r3271 := N (RES r3248 r124)
def r3272 := N (RENS r3151 r3152 r258)
def r3273 := RE (SW (RE (SW (RE r3263))))
def r3274 := SW (RNS r3248 (E (RS r256)))
def r3275 := SW (RES r3250 r292)
def r3276 := E (RES r3250 r315)
def r3277 := SW (RES r3250 r334)
def r3278 := N (RES r3259 r324)
def r3279 := SW (RES r3250 r548)
def r3280 := E (RES r3250 r560)
def r3281 := N (RES r3248 r608)
def r3282 := E (RES r3250 r678)
set_option maxRecDepth 8192 in
def r3283 := fixed (E (RENS r3158 r626 r3159)) (.win ⟨0x10a010801000100010001000100010001000100010001000000014a0128011a,0x11000400000000000000000000000000000000020001ca000000010000⟩) rfl
def r3284 := SW (RE r3283)
set_option maxRecDepth 8192 in
def r3285 := fixed (REN (N r3167) (E r3167)) (.lose ⟨0x100010001000100010000000000000000000140012001100108010401020100,0x800000000000020000800000000001400000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3286 := fixed (REN (N r3168) (E r3168)) (.lose ⟨0x7ff8000040002000100008000400020000,0x800000000000000000000000088000000480000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3287 := fixed (SW (RNS (SW (RNS (SW r1150) r698)) (N (RNS (E (RN r3251)) (N r1150))))) (.win ⟨0x8400fa0448024a0148000800080000000000000fffe000080004000200010000,0x28050008010000000100a0001000040000000030000000100000000000000400⟩) rfl
set_option maxRecDepth 8192 in
def r3288 := fixed (N (RE (E (RES (SW (RES r3284 (E (RE r655)))) r1298)))) (.win ⟨0x8d508500840080008000800080008000800080008000800080000000a55094c,0x80000002808800200000000000000000000000000000000010000e5500000000⟩) rfl
set_option maxRecDepth 8192 in
def r3289 := fixed (N (RENS r3151 r3152 (N (RS (SW (RES (SW r1337) (E r1337))))))) (.win ⟨0x100028002400220000000e00000000000000000fffe000080004000200018000,0x2000000000004000010010000100000000000030000000100000000080001000⟩) rfl
def r3290 := SW (RES r1426 (E (RES r1179 (E r1175))))
def r3291 := REN r3288 (E (RE r1301))
set_option maxRecDepth 8192 in
def r3292 := fixed (RN (N (RNS (SW (RNS r3059 (E r431))) (N (RNS r3059 r3176))))) (.lose ⟨0x28003e0028000f0000000200000000000001fffc80014000a0004001e000a000,0x200800041001000008004000100000100060000000200000000100200000802⟩) rfl
def r3293 := RNS r3181 r3182
def r3294 := N r3293
def r3295 := E (REN (SW (RE (E (RENS r1594 r1591 r1400)))) (N (RENS r3151 r3152 r354)))
def r3296 := RNS (SW r3188) (N r3188)
set_option maxRecDepth 8192 in
def r3297 := fixed (E (REN (N (REN (N (REN (N (RN (N (RNS (SW r1242) r1250)))) r929)) r1727)) (E (REN r1678 r1727)))) (.win ⟨0x8014001c001c0014000000100008000400020000001e00080010801fe004801e,0x1402000000020001a00200000000000000001002000008020202000001020⟩) rfl
set_option maxRecDepth 8192 in
def r3298 := fixed (SW (RENS r2056 r3181 r3182)) (.win ⟨0xffd08008800480028000000040002000100008000400020001000080005e,0x20002000200000000000014000800000000000000000000000000000020020⟩) rfl
set_option maxRecDepth 8192 in
def r3299 := fixed (SW (RNS (SW (RN (N (REN r2024 (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES r3283 r111)) (E (RES r655 r111)))) r326)))) r931)) r959)) r1263)))))) r2034)) (.win ⟨0x9000d000100010001000100010001000000014aad29b51aa90a6508390035000,0x200100002000000000000000000020001caac000000020002000011020440000⟩) rfl
set_option maxRecDepth 8192 in
def r3300 := fixed (N (REN (N (RE (E (RES (SW (RES (SW (RES (SW (RES r903 r122)) (E (RES r903 (E (RES r3249 r460)))))) r1274)) r1746)))) r2173)) (.win ⟨0x21f020a020f020a02020203c202020202000200020002000000028a024f022a,0x800000008010001080004000000020040001000000000400038a000000000000⟩) rfl
def r3301 := N (REN (N r3192) (E r3192))
def r3302 := SW (RE (E (REN r3300 r2177)))
def r3303 := REN r3300 r2211
def r3304 := E r3303
set_option maxRecDepth 8192 in
def r3305 := fixed (N (REN (N (REN (N r3004) r929)) (E (REN r3184 (E r3004))))) (.win ⟨0x1100110011001100100001fffdbffd41fdeffc4a7de07ca07d68193f9d18110,0xc000000000000020021d5fe00020002000200021002050208820082000000420⟩) rfl
set_option maxRecDepth 8192 in
def r3306 := fixed (N (RENS (N (REN (N (RE (E (RES (SW (RES r3290 r1274)) r1746)))) r2173)) r2211 (N (RNS (SW (RNS (SW (RNS r2190 r123)) r257)) (SW (RENS r1 r2411 r3)))))) (.win ⟨0x2014301420040007e00400040004000000000000000000000415f216c115f0b6,0x841002048003000000010000008000200000000000004155800000008000000⟩) rfl
set_option maxRecDepth 8192 in
def r3307 := fixed (RN (N (RNS (SW r3227) (N (RNS r2864 r3014))))) (.lose ⟨0x2fc00f800fc0050005000500050005000d000500001fffdbffddfe9fffc0afc,0x402800201000002000000000000008001000081ffee00020002000200001002⟩) rfl
def r3308 := N r3307
def r3309 := E r3307
def r3310 := E (REN (N (RN (SW (RN (N (RENS r2863 r2864 r2796)))))) (E r3235))
set_option maxRecDepth 8192 in
def r3311 := fixed (RENS (SW (RES r3 (E (RS (SW (RNS (SW (RNS (SW (RNS r2274 (SW (RENS r2376 r2166 (E (RES (N (RE (E (RNS r151 r1979)))) r2220)))))) r2207)) (N (RNS r2679 (N (RNS r2459 (SW (RENS r2376 r2365 (E (RES (N (RE r1984)) r2220)))))))))))))) (SW (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS r1161 r2947)) r1082)) r2911)) (N r2955))) (SW (RENS r2621 r1945 r2620)))) (N (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS (N (RENS r513 r511 (SW (REN (SW (RE (SW (RE r2946)))) r584)))) r2947)) r1082)) r2911)) (N (RNS r782 r2786)))) (SW (RENS r2621 r2053 r2620))))) (.lose ⟨0xfe057e01fec06a407ea17a513e293e143e0a3605be02be00000bfe0b7e01fe02,0x10801c2010001218100810041024100c100c1000100010bdf00001401060104⟩) rfl
def r3312 := N (REN r3219 (E (RN (N (RNS r2859 (N (RNS r2409 r3107)))))))
def r3313 := SW (RES (SW r3206) r3207)
set_option maxRecDepth 8192 in
def r3314 := fixed (E (REN (N (RN (N (RNS r2851 (N (RNS r3078 (SW (RENS r3 (N (RENS r3151 r327 (SW (RES r393 (E (RES r3 r111)))))) r3)))))))) (E (RN (N (RNS r2852 (N (RNS r3078 (N (RNS r538 (N (RNS r327 (SW (RES r25 (E (RES r28 r111)))))))))))))))) (.win ⟨0xfe7000400e4008400040004000400007fff6fff507f7bff329f781f281f7a062,0x143080000110004000000008557f800080008000800084008140822080208⟩) rfl
set_option maxRecDepth 8192 in
def r3315 := fixed (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 r1104)) r1246)) r3139)))) (.win ⟨0xe1d0011031100110011001100100001fffdbffd41fdeffc8a7de07ce07d68192,0x110204000080000000020021d5fe000200020002000210020502088202020⟩) rfl
set_option maxRecDepth 8192 in
def r3316 := fixed (RN (N (RNS r2859 (N (RNS (SW (RNS r2391 (N (RNS r3114 (N (RNS r185 (N r3094))))))) r3199))))) (.lose ⟨0xc000c0008000800080008000800080008004800280001fffdfff9fffc002c,0x280020002000000000000000000000040008000017ffe0002000200000002⟩) rfl
def r3317 := N r3316
set_option maxRecDepth 8192 in
def r3318 := fixed (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 (N (RNS (SW (RNS r899 r3)) (N (RNS r899 (N r897))))))) r1246)) (E (REN r3079 (E (RN (N (RNS (SW (RNS r2680 (SW (RENS r636 r327 r771)))) r2972)))))))))) (.win ⟨0xf9d0011039102110011001100100001fffdbffd41fdeffc8a7de07ce07d68192,0x10c200000440010000020021d5fe000200020002000210020502088200820⟩) rfl
set_option maxRecDepth 8192 in
def r3319 := fixed (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 (N (RNS (SW (RNS r914 r3)) (N (RNS r914 (N r912))))))) r1246)) (E (REN r3079 (E (RN (N (RNS (SW (RNS r2680 (SW (RENS r636 r327 r553)))) r2972)))))))))) (.win ⟨0xf9d0011039102110211001100100001fffdbffd41fdeffc8a7de07ce07d68192,0x10c200000040040001020021d5fe000200020002000210020502088200820⟩) rfl
def r3320 := E (REN r3212 (E (REN r2848 r3210)))
set_option maxRecDepth 8192 in
def r3321 := fixed (N (RENS (E (RENS r611 (E (REN (N (REN (E (RENS r3027 r3028 r611)) r3089)) (E (REN r932 (E (REN (N r2981) (E r2981))))))) r610)) (SW (RNS r2856 r3)) (N (RNS r2856 (SW (RNS r2753 (N (RN (E (RN (E (RN r2405)))))))))))) (.win ⟨0xa794379417141784070007e007e007fff7e80000075547b6e7f5571ca595f714,0x800484008602808082208000800180008000ff5480000000800080008000840⟩) rfl
set_option maxRecDepth 8192 in
def r3322 := fixed (REN (N (REN (N (REN (E (RNS (N (RNS r2850 (N (RNS (SW (RNS r707 r352)) r1037)))) r1246)) (E (REN (N (RN (N (RNS (SW (RNS r2680 r25)) r2809)))) (E (RN (N (RNS (SW (RNS r2680 (SW (RENS (SW (RS (SW (RENS r54 r23 r60)))) r327 r444)))) r2972)))))))) r323)) (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 r1213)) r1246)) (N (RENS (E (RNS (N (RNS (SW (RNS r2680 r3)) (N (RNS r2864 r707)))) r1745)) r707 r708))))))) (.lose ⟨0x811001103110011001100100001fffdbffd41fdeffc8a7de07de07d68193e1d0,0x10209000400008000020021d5fe0002000200020002100205020882020200000⟩) rfl
set_option maxRecDepth 8192 in
def r3323 := fixed (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN r254 (E (RN r3174)))))) (E (RE (N (RE (E (RNS r3174 r3)))))))) (N (RNS r2 (SW (REN r290 r1)))))) r1081)) r2)) (E (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (N (RN (N (RNS r122 (N (RN (N (REN (N r3172) r1)))))))) r377)))) r446)) (SW (REN r1038 r23)))) r1081)) (SW (RES r1377 r1379))))) (.lose ⟨0x3c09800f0007c00f400df000000fffe00008000400020000000e8000800c000e,0xc01002104000001010100006f830000000100000000000008010000700130410⟩) rfl
def r3324 := RNS (SW r3225) r3226
set_option maxRecDepth 8192 in
def r3325 := fixed (E (REN (N (RN (SW (RN (N (RENS r2863 r2864 r3014)))))) r3309)) (.win ⟨0x3e003f001400140014001400140034001400007fff6fff77fa7fff02bf60bf2,0x904000008000000000000020004000207ffb8000800080008000040081008⟩) rfl
set_option maxRecDepth 8192 in
def r3326 := fixed (RENS (E (RENS (N (REN (N (REN r122 r225)) r1)) r1897 r3298)) (N (RS (SW (RENS (SW (RES (SW (RES r2496 r2899)) r2837)) (SW (RNS (SW (RNS (SW r2547) r2548)) (N (RNS r28 r2548)))) (E (RES r2 r2837)))))) (SW (RENS r2496 r2898 r2899))) (.lose ⟨0xffbf4025ffa350b158a9d4a552800020a010d000283014000a38053142ac2134,0x40004000400040004000400072a94100010008404000080041400680400040⟩) rfl
def r3327 := SW (RE (E (REN (E (RN (N (RNS (SW (RNS r3239 r3)) (N (RNS r3239 r1766)))))) r1976)))
set_option maxRecDepth 8192 in
def r3328 := fixed (N (REN (N (REN r3219 r890)) (E (REN r3219 r3041)))) (.win ⟨0x202038200020082000200220012000a00007fff7ffe7fff280b4102390318020,0x88004000040010000600040000000005eff80008000800000008400820002808⟩) rfl
set_option maxRecDepth 8192 in
def r3329 := fixed (REN (E (RENS (E (RNS r1365 r931)) (E (REN (N (RN (SW (RN r703)))) (E (RN (N (RNS r3218 r703)))))) (SW (RE (E (RENS (N (REN r1371 r1)) (E (REN r1371 (E r1370))) (E (RES r336 (SW (RENS r726 r23 r24)))))))))) r3271) (.lose ⟨0x409c40954094009c0895c4940280001fffdfff9fffc802d4408240df00880094,0x2180008020a82050000020201fbfe000200020000000200021802020204020⟩) rfl
set_option maxRecDepth 8192 in
def r3330 := fixed (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 (N (RNS (SW (RNS r661 r3)) (N (RNS r661 (N (RNS r3152 r391)))))))) r1246)) (E (REN r3079 (E (RN (N (RNS (SW (RNS r2680 (SW (RENS r636 r327 r391)))) r2972)))))))))) (.win ⟨0xf9d0011039100110011001100100001fffdbffd41fdeffcca7de07ce07d68192,0x10c204000040000000020021d5fe000200020002000210020502088200820⟩) rfl
set_option maxRecDepth 8192 in
def r3331 := fixed (SW (RN (N (RENS (N (REN (N (REN r3236 (SW (RNS r801 r323)))) r3310)) r323 r324)))) (.win ⟨0x4050c04000400040024001400007fff6fff77ff7fff03bf603f3c1f140f0f870,0x40900086000020004000007fff8000800080008000840085c08020819080008⟩) rfl
def r3332 := SW (RN (N (REN r1513 r3331)))
def r3333 := REN r3249 r3250
def r3334 := REN r3248 r3251
set_option maxRecDepth 8192 in
def r3335 := fixed (E r3333) (.win ⟨0x80008000800080008000800080008000800080000000a00090008800840082,0x100000000000000000000000000000000010000e000000000000000000000⟩) rfl
def r3336 := N r3334
set_option maxRecDepth 8192 in
def r3337 := fixed (RE r3335) (.lose ⟨0x100010001000100010001000100010001000100000001400120011001080104,0x280000000000000000000000000000000020001c000000000000000010000⟩) rfl
def r3338 := RN r3336
def r3339 := SW r3337
def r3340 := E r3337
def r3341 := RNS r3254 r3255
def r3342 := RES r3256 r3257
def r3343 := E r3342
set_option maxRecDepth 8192 in
def r3344 := fixed (REN r3261 r3262) (.lose ⟨0xfffe0000800040002000100008000400020000,0x800000000000000000000300000001000000000000080004000200000000⟩) rfl
def r3345 := N r3344
def r3346 := E r3344
set_option maxRecDepth 8192 in
def r3347 := fixed (SW (RN r3345)) (.win ⟨0x8000000000000000007fff00004000200010000800040002000100008000,0x4001000040000000000001800000008000000000000400020001000000000000⟩) rfl
def r3348 := N (RE r3345)
def r3349 := N (RENS r3248 r3251 r121)
def r3350 := RNS r3345 r1
def r3351 := SW (RN r3347)
def r3352 := SW (RNS r3345 r3)
def r3353 := N r3350
def r3354 := SW (RES r3339 r122)
def r3355 := RNS r3268 (N r3266)
def r3356 := E (RENS r3249 r3250 r611)
def r3357 := E (RES r610 (E (RES (SW r3258) (E r3258))))
set_option maxRecDepth 8192 in
def r3358 := fixed (E (RES (SW (RE (SW (RE (SW (RE r3339)))))) (E r642))) (.win ⟨0x25202320212021a020002000200020002000200020002000200020000000296,0x100010021000d00000000000000000000000000000000040003960000⟩) rfl
def r3359 := RE r3358
def r3360 := E r3359
def r3361 := E (RE r3360)
set_option maxRecDepth 8192 in
def r3362 := fixed (E (RES r610 (E (RES (SW r3270) (E r3270))))) (.win ⟨0x12a011a010a010801000100010001000100010001000100010001000000014a,0x11000400000000000000000000000000000000020001ca0000⟩) rfl
def r3363 := RE r3362
set_option maxRecDepth 8192 in
def r3364 := fixed (SW (RNS (SW (RNS r3248 r534)) (N (RNS r3248 (SW (RES r256 (E (RES (SW (RE (E r74))) r328)))))))) (.win ⟨0xc000c0005000700050000000100000000003fff800020001000080004000,0x200100011000000000008000180020000800000c000000040000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3365 := fixed (E (RE (E (RES r931 (E (RES (SW r3273) (E r3273))))))) (.win ⟨0x92808a808680828082008000800080008000800080008000800080000000a2a,0x100000004000400440010000000000000000000000000000010000e2a0000⟩) rfl
def r3366 := E (RE (E (RES r3358 (E (RE r958)))))
def r3367 := REN (N r3285) (E r3285)
def r3368 := REN (N r3286) (E r3286)
set_option maxRecDepth 8192 in
def r3369 := fixed (SW (RN (N (RENS r1322 r3254 r3255)))) (.win ⟨0x8000000000000000000000000003fff90002800140008003c0000002c000,0x2001000040000000000000000002000c00000004000000002004000020040000⟩) rfl
set_option maxRecDepth 8192 in
def r3370 := fixed (E (RES (SW (RES r3284 r2)) (E (RES r3284 (E r963))))) (.win ⟨0x4a7046a0428042004000400040004000400040004000400040004000000052a,0x800100440010000000000000000000000000000000000800072a0000⟩) rfl
def r3371 := RE r3370
def r3372 := N r3371
def r3373 := E r3371
def r3374 := E (RN (E (REN r1264 r3365)))
set_option maxRecDepth 8192 in
def r3375 := fixed (SW (RN (N (REN (N (REN (E (RENS r124 (E (REN (N (RE (E (RES r610 r489)))) (E (RE (SW (RES r489 r124)))))) r264)) (E (REN (N (RE (E (RES r3357 r546)))) r931)))) r1263)))) (.win ⟨0x2014a0002000200020002000200020002000200000002955255ea355215ea104,0x40a9000a400000000000000000000000000040003955000000000000402002b0⟩) rfl
set_option maxRecDepth 8192 in
def r3376 := fixed (E (REN (SW (RE (E (RENS r1435 r1436 (SW (RENS r1381 r1 r2)))))) r3349)) (.win ⟨0xe00a0038000300220012000a0000003fff80002000100008003e000200208012,0x150410000004080000000000500c000000040000000020040000080402000⟩) rfl
def r3377 := E (RN (N (RNS (SW (RNS r3369 (N (RN (E (RN r1322)))))) r1840)))
set_option maxRecDepth 8192 in
def r3378 := fixed (RNS (SW r3293) r3294) (.lose ⟨0xffc0000000000000000000004000200010000800040002000100008000400000,0x2000000000000040008000000000000000000000000000000000000022⟩) rfl
def r3379 := N r3378
def r3380 := N (REN (N (REN (N r2127) (E r2127))) (SW (RNS r3351 r1)))
set_option maxRecDepth 8192 in
def r3381 := fixed (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES (SW (RES r1341 (SW (RENS r1731 r3186 r3187)))) (E (RES r478 (SW (RENS r1813 r3186 r3187)))))))))))))) (.win ⟨0x40e020b010e008e004e002e000affee000e000e000e000a0000000e1004080a,0x1000100010800000100010001000100010001000000010000f101020010010⟩) rfl
def r3382 := SW (RES r3381 r26)
def r3383 := SW (RES r3381 r31)
def r3384 := E (REN r3263 (E (REN r3237 (N (RENS r2984 r931 r2134)))))
set_option maxRecDepth 8192 in
def r3385 := fixed (E (REN r3263 (E (REN r3237 (N (RENS r2984 r931 (SW (RNS (SW (RNS (SW (RNS (SW (RNS r1641 r123)) r1082)) r25)) (N (RNS (SW (RNS (SW (RNS r1644 r123)) r1082)) (N (RNS r1534 (N (RNS (SW (RNS (SW (RN (N (REN r386 (E (RE (E (RES r123 (E (RE (E (RENS r121 r944 r3)))))))))))) r440)) (SW (REN r25 r1034)))))))))))))))) (.win ⟨0xa388aba023d003bc03d403a803fc03f403ff03d7800003abdbdf7af9d39dfaca,0x43100044404140004020402040004010400840003ebdc000000040004000400⟩) rfl
def r3386 := E (REN r3212 (E (REN r2696 r3315)))
set_option maxRecDepth 8192 in
def r3387 := fixed (E (REN (N (REN (N (REN r3075 r962)) (E (REN r3075 r3156)))) r3281)) (.win ⟨0xf9a0002000200020002000200000003fffb7ad2ffa901538f794952e05a60022,0x20104400000000000000040003f7ac000000040000000400003604048000840⟩) rfl
set_option maxRecDepth 8192 in
def r3388 := fixed (E (REN (N (REN (N (REN r3083 r962)) (E (REN r3083 r3156)))) r3281)) (.win ⟨0xf920012001200120012001200100003fffb7ad2ffa900138d794942e05a60022,0x20104000000000000000040023f6ac000000040000000400003604048000840⟩) rfl
set_option maxRecDepth 8192 in
def r3389 := fixed (E (REN r3263 (E (REN (N (REN r3155 (N (RES (E (RES (SW (RES r2343 r2)) (E (RES r2343 r3031)))) r1504)))) (E (REN r124 r3100)))))) (.win ⟨0x38803c003a003d003ff039403eb83e003ff22aaa00003affbf003a8039c02ca,0x43104040400040104000400800004002000040003fd5c000000040004000400⟩) rfl
set_option maxRecDepth 8192 in
def r3390 := fixed (E (REN r3263 (E (REN r3229 (E (REN r124 (E (REN (N r2976) (E r2976))))))))) (.win ⟨0x38803a00390038803ff03e003fc03a003e002af000003affbf003b8039c02ca,0x43104040400040104000402840004020001040003fc8c000000040004000400⟩) rfl
set_option maxRecDepth 8192 in
def r3391 := fixed (SW (RES (E (RENS (E (RENS r2506 r2505 (SW (REN (E (REN r24 (E (RN r2506)))) r608)))) (E (REN r2509 (E (REN r2093 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r3287 r123)) (N (RNS r3287 (SW (RENS r25 r1125 r148)))))) (SW (RENS r1 r1660 r3)))) r2088)))))))) (SW (REN (E (REN (E (REN r324 (E (RN (N (RNS r2502 r23)))))) r2811)) r11)))) r2)) (.win ⟨0x101ad01e001bf000001fffc000100008000400020001081ff40a901ffc0a9014,0xc00020203820000d686000000020000000000000080050200000022000000220⟩) rfl
def r3392 := N (REN r3308 r3309)
set_option maxRecDepth 8192 in
def r3393 := fixed (SW (RNS (SW (RNS (SW (RN (N (REN r2587 (N (RE (E (RES (SW (RES r3302 r2)) (E (RES r3302 (E (RE r2389)))))))))))) r2591)) r2882)) (.win ⟨0x4828e83c08282808280f28080808080008000800080000000a2aa93dc8aaa87c,0x100300401042000110004000901000040000000010000e2aa000000010000000⟩) rfl
set_option maxRecDepth 8192 in
def r3394 := fixed (RENS (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r2494 r3)) (N (RNS r2494 (N (RN r2393)))))))) r2588)))) (E (RE (N (RE r2588)))))) r122)) (E (RES (N (RE (N (REN r2214 r2342)))) (SW (REN r2876 r23)))))) (N (RENS (N (REN r3243 (E (REN r3126 (N (RENS r3025 r3026 (SW (RNS r326 r335)))))))) r929 r930)) (SW (RES r3047 r2))) (.lose ⟨0x209b009de09b40957080001fffdf9d9fffcc441407cc009f808a809ffc8aa094,0x4000702000001020011fff600020002000001020280080200000042000000220⟩) rfl
set_option maxRecDepth 8192 in
def r3395 := fixed (E (REN (N (REN (N (REN r3133 r188)) (E (REN r3133 r3156)))) r3265)) (.win ⟨0xc400040004000400040004000400003fffbfeb3fff9800288794840e04060402,0x120000000000000000000082f7ac000400040000000400003004040004000⟩) rfl
set_option maxRecDepth 8192 in
def r3396 := fixed (N (REN (N (REN (N (REN r3301 r593)) (E (REN r3301 r3162)))) r323)) (.win ⟨0x8020800080088004800280001fffdf9f9fffc8409400c8008780828081f080,0xb80040001800100000000017f560002000200000102020008020000010000000⟩) rfl
set_option maxRecDepth 8192 in
def r3397 := fixed (REN r3122 (E (REN (N (REN r1581 (SW (RN (SW (RNS (N (RENS (N (REN (N (REN (N r3142) r3145)) (N (RENS r3151 r3152 (SW (RES r121 (E (RS (SW (REN r124 r2)))))))))) r121 r122)) r121)))))) (E (REN r1581 (E (REN r1504 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r1053 (N (RS (SW (RES r702 r2)))))) (E r1154))) r3001)) r929))))))))))) (.lose ⟨0x721022100200001fffdff59fffc8001643ca421f0207821fe209021722132210,0x8000c820141ffd60002000200000002000018020a00060200000102000001000⟩) rfl
set_option maxRecDepth 8192 in
def r3398 := fixed (RES (SW (RES (E (RENS r1463 (E (REN r1366 (E (REN r324 (E (RN (N (RNS (SW (RNS r27 r26)) r23)))))))) r3298)) r3076)) (E (RES (E (RENS r1463 (E (REN r1366 (N (RENS (E (RNS (N (RNS (SW r74) (N (RNS r50 r1)))) r1745)) r1 r1)))) r3298)) r3076))) (.lose ⟨0x13500bf0025ffa340314029c025400000308010402020301008083c0434022e,0x40004000400040000000400032a0410008004800400004004000030040⟩) rfl
set_option maxRecDepth 8192 in
def r3399 := fixed (REN (E (RENS r3171 (E (RN (N (RNS (N (RNS r2859 (N (RNS (SW (RNS r2398 r325)) (N (RNS r28 (N (RNS (SW (RNS r1980 (N (RNS (SW (RNS r1535 r123)) (N (RNS r200 (N r2491))))))) (N (RNS r185 (N (RNS r1790 (N (RNS (SW (RNS r1344 (N r2498))) (N (RNS r488 (N (RNS (SW (RNS r895 (E (RS (SW r2287))))) r1896)))))))))))))))))) r3170)))) (SW r3323))) (SW (RNS r272 (N r245)))) (.lose ⟨0xc3ec016f3d69906f1367c14f41cdf140000fffedffefffe63dea6fe22fee83e4,0x4118610c2100310641008101010020ffff000100010001000108010c0105010⟩) rfl
set_option maxRecDepth 8192 in
def r3400 := fixed (REN (N (REN (E (RNS (N (RNS r3043 (N (RNS r3039 (N (RNS r443 (N (RNS r3152 (SW (RES r3 r64)))))))))) r1246)) (E (REN r3040 r3068)))) (E (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r591 (N (RNS r3029 r286)))) r3)) (N (RNS (SW (RNS r591 r3)) (N (RNS r556 (N (RNS r3152 r286)))))))) r1246)) r3193))) (.lose ⟨0x72e803c812e812c802e8008800e0000fffedffea3fefffe653ef0be70feb47c8,0x80008c1004002c100c000010010ebff000100010001000108010201050101810⟩) rfl
set_option maxRecDepth 8192 in
def r3401 := fixed (E r3400) (.win ⟨0xe5d0079025d0259005d0011001c0001fffdbffd47fdfffcca7de17ce1fd68f92,0x118200800582018000020021d7fe0002000200020002100204020a0203020⟩) rfl
set_option maxRecDepth 8192 in
def r3402 := fixed (E (REN (N (REN (E (RNS (N (RNS r3043 (N (RNS r3039 (N (RNS r443 r3161)))))) r1246)) r3208)) (E (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r565 (N (RNS r3029 r190)))) r3)) r1104)) r1246)) (N (RENS r3120 r556 r3161)))))) (.win ⟨0xe7d0059035d0011001d001100100001fffdbffd47fdbffcea7de17de1fd68f92,0x118204800082000000020021d7fe0002000200020002100214020a0203020⟩) rfl
set_option maxRecDepth 8192 in
def r3403 := fixed (N (REN (N (REN r2950 r3179)) (E (REN r3339 (E r2949))))) (.win ⟨0x3c003c0037c03c0037e03d0035003d0037fc00003dffb5002f40356025b03c0,0x80000404000004020000040100000400440003fc2c000000040004000020042c⟩) rfl
set_option maxRecDepth 8192 in
def r3404 := fixed (RN (E (RN (E (RN (E (REN r3335 (E (REN r3154 (E (REN (N (REN (N r2951) r2952)) (E (REN r124 r2952))))))))))))) (.lose ⟨0xa000a000800080008000800080000000e800f400be00e500b780e040a020a00,0x9100010000000000000010000e801000000010001000108010b800041002⟩) rfl
def r3405 := E r3404
def r3406 := REN r610 r3405
def r3407 := N r3406
set_option maxRecDepth 8192 in
def r3408 := fixed (RNS (SW (RNS (SW (RN (N (REN (N r1573) (E r1573))))) (N (RN (E (RN (E r3291))))))) (N (RNS (SW (RN (N (REN (E (REN r3288 (E (RE r1572)))) (E (RE r1812)))))) (N (RN (E (REN (N r3291) (N (RES r1812 r2))))))))) (.lose ⟨0xd0801000100010001000100010001000100010001000000014aad29b51aa90a0,0x11020400000000000000000000000000000000020001caac000000020002006⟩) rfl
set_option maxRecDepth 8192 in
def r3409 := fixed (N (RN (N (RNS r1504 (N (RNS r1907 (N (RNS r1951 (N (RNS r2123 (N (RNS (SW (RNS r3268 r25)) (N r3355))))))))))))) (.win ⟨0x1fffc80014000a0004001e000d001c801fe004801fc0068010800,0x8400000100060000000200000000100210000802060200000102000002023000⟩) rfl
set_option maxRecDepth 8192 in
def r3410 := fixed (REN (N (REN (E (RNS (N (RNS r3043 (N (RNS r3039 (N (RNS r443 (N (RNS r3152 (SW (RES r3 r129)))))))))) r1246)) r3208)) (E (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r615 r3038)) r3)) (N (RNS (SW (RNS r615 r3)) (N (RNS r556 (N (RNS r3152 r332)))))))) r1246)) (E (REN (N (RN (SW (RN (SW (RNS r556 r3038)))))) r3118))))) (.lose ⟨0x73e802c81ae8108810e800880080000fffedffea3fedffe353ef0be70feb47c8,0x80008c100400041020000810010ebff000100010001000108010a01050101810⟩) rfl
set_option maxRecDepth 8192 in
def r3411 := fixed (REN r610 (E (RN (E (RN (E (RN (E (REN r3335 (E (REN r3154 (E (REN (N (REN r3030 r2956)) (E (REN r124 r2956))))))))))))))) (.lose ⟨0x14241c0411e411041900150000001d001e8017c01ca016f01c081d041c821c44,0x2000a01000002038000220001f80200000002000200021002170000820040000⟩) rfl
def r3412 := N r3411
set_option maxRecDepth 8192 in
def r3413 := fixed (RN (E (RN (E (RN (E (REN r3335 (E (REN r3154 (E (REN (N (REN r3030 r2983)) (E (REN r124 r2983))))))))))))) (.lose ⟨0xef00f500ea00ff00fd00ffc0f5e00000e800f400be00e500b780e040e820f40,0x10009008100810001004100210000fab1000000010001000108010b800041012⟩) rfl
def r3414 := E r3413
def r3415 := REN r610 r3414
def r3416 := N r3415
set_option maxRecDepth 8192 in
def r3417 := fixed (RENS (E (RENS (SW (RES r3037 r2)) (N (RENS (N (REN (N (REN r3211 (E (REN (E (RNS (N (RNS (SW (RNS r2363 r3)) (N (RNS r2363 (N (RNS r3026 r146)))))) r1505)) r3160)))) r3271)) r929 r930)) (E (RES r3037 (E r3035))))) r695 r696) (.lose ⟨0xe0c600a40094000000fffefeb4ffea4054e3de5254a81690808a46fff0820084,0x1001010000ffeb000100010000000100000d8101a0030100190001001900⟩) rfl
set_option maxRecDepth 8192 in
def r3418 := fixed (REN (N (RN (SW (RNS (SW (RN (N (REN r1513 (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3202 (E (REN r387 r3146)))) r23 r24)))))))))))) r1526)))) (E (RN (N (RNS r1504 (N (RNS (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3202 (E (REN r311 r3146)))) r23 r24)))))))))) (N (RN (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3202 (E (REN r330 r3146)))) r23 r24))))))))))))))))) (.lose ⟨0x2000200003fffb7ffa83fbdff914fb40fbe0f8c033fc3a0023f02100238020,0x40008042abfc000400040004000420042a040104040400040204000078040000⟩) rfl
set_option maxRecDepth 8192 in
def r3419 := fixed (SW (RE (E (REN (N r3418) r1976)))) (.win ⟨0x828080000fffedffea0fef7fe453ed03ef83e300cff0e8008fc084008e0084,0x8000010beff000100010001000108010a81004101010001008100001e0100000⟩) rfl
def r3420 := SW (RES r3419 r1983)
set_option maxRecDepth 8192 in
def r3421 := fixed (REN (N (REN (E (RNS (N (RNS r3043 (N (RNS r3039 (N (RNS r443 (N (RNS r3152 (SW (RES r3 r112)))))))))) r1246)) (SW (RN (N (RENS r3151 r3152 r313)))))) (E (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r601 r3036)) r3)) (N (RNS (SW (RNS r601 r3)) (N (RNS r556 (N (RNS r3152 r313)))))))) r1246)) (E (REN (N (RN (SW (RN (SW (RNS r556 r3036)))))) r3068))))) (.lose ⟨0x72e803c812e812c812e8008800e0000fffedffea3fefffe253ef0be70feb47c8,0x80008c1004000c1024000810010ebff000100010001000108010201050101810⟩) rfl
set_option maxRecDepth 8192 in
def r3422 := fixed (E r3421) (.win ⟨0xe5d0079025d0259025d0011001c0001fffdbffd47fdfffc4a7de17ce1fd68f92,0x118200800182048001020021d7fe0002000200020002100204020a0203020⟩) rfl
def r3423 := N (REN (N (REN r3234 r929)) (E (REN r3234 (E r3233))))
set_option maxRecDepth 8192 in
def r3424 := fixed (RN (E (RN (E (RN (E (REN r3335 (E (REN r3154 (E (REN (N (REN r3030 r3084)) (E (REN r124 r3084))))))))))))) (.lose ⟨0xff80e000e000f000e000fffef4000000e800f400be00e500e780e040e020e00,0x10009004100010001000300010001fa01000000010001000108010381004100a⟩) rfl
def r3425 := REN r3392 r3325
set_option maxRecDepth 8192 in
def r3426 := fixed (REN (N r3333) r3335) (.lose ⟨0x8000800080008000800080008000800080000000a000900088008400820080,0x8000000000000000000000000000010000e0000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3427 := fixed (REN r3336 (E r3334)) (.lose ⟨0x3fff80002000100008000400020000,0x800000000000000000000000000000c00000004000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3428 := fixed (E r3426) (.win ⟨0x100010001000100010001000100010001000000014001200110010801040102,0x10000000000000000000000000000020001c0000000000000000000000000⟩) rfl
def r3429 := N r3427
def r3430 := RES r3339 r3340
set_option maxRecDepth 8192 in
def r3431 := fixed (RNS (SW r3338) (N r3338)) (.lose ⟨0x8000000000000000000000000000000fffe00008000400020001000080000000,0x400000000000000000000000003000000010000000000000000000004002⟩) rfl
def r3432 := E r3430
def r3433 := SW (RES r3428 r26)
def r3434 := SW (RES r3428 r33)
set_option maxRecDepth 8192 in
def r3435 := fixed (N (RENS r3429 r11 r24)) (.win ⟨0x7fff000040002000100008000480020001c000,0x6000000000000000000000000180000000800000000000008001000040000000⟩) rfl
def r3436 := RN r3435
def r3437 := SW r3436
def r3438 := N (RENS r3429 r23 r24)
def r3439 := E (RES r3428 r124)
def r3440 := SW (RNS r3437 r3)
set_option maxRecDepth 8192 in
def r3441 := fixed (RNS (SW (RN r3438)) r1) (.lose ⟨0x80000000400000000000003fff800020001000080004000200010000e0000000,0x400080002000000000c00000004000000000000000000000200000001002⟩) rfl
def r3442 := N r3441
def r3443 := SW r3441
set_option maxRecDepth 8192 in
def r3444 := fixed (REN r3345 r3346) (.lose ⟨0x1fffc00010000800040002000100008000400020000,0x800000000000000006000000020000000000001000080004000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3445 := fixed (RES r3434 r124) (.lose ⟨0x205020142004200420002000200020002000200000002800240022002100208,0x400200002000800020000000000000000400038000000000000000010000⟩) rfl
def r3446 := N r3444
def r3447 := E r3444
def r3448 := SW r3445
set_option maxRecDepth 8192 in
def r3449 := fixed (RNS (SW (RNS r3435 r26)) r23) (.lose ⟨0x80000000600020000000003fff800020001000080004000240010000e0000000,0x200080005000100000c00000004000000000000040008000200000003002⟩) rfl
def r3450 := SW r3449
def r3451 := N r3449
def r3452 := SW (RES r3428 (SW (RENS r26 r289 r25)))
def r3453 := E r3445
def r3454 := N (RENS r3446 r142 r143)
set_option maxRecDepth 8192 in
def r3455 := fixed (E (RENS r326 r3428 r325)) (.win ⟨0x202020202020202020002000200020000000280024002200210020802040202,0x4000100000000040003800000000000000000000000000000⟩) rfl
def r3456 := N (RENS r3429 r323 r324)
set_option maxRecDepth 8192 in
def r3457 := fixed (E (RES (SW (RES r3428 (SW (RENS r26 (SW (RN (N (REN r3 (E (RN (N (RES r2 r1)))))))) r3)))) (SW (RENS r26 r122 r25)))) (.win ⟨0xe40b44008400c400840084000400040004000400000005000481044084200412,0x100420000001200140004000000000000800070000010002800000022000⟩) rfl
set_option maxRecDepth 8192 in
def r3458 := fixed (SW (RE (E (RENS r3339 r957 r3340)))) (.win ⟨0x212821a02000200020002000200020002000200020002000000029402520230,0x80000020400d0000000000000000000000000000000004000394000000000000⟩) rfl
def r3459 := RES r3458 r1
def r3460 := SW r3459
def r3461 := SW (RES r3428 (SW (RENS r611 r289 r610)))
def r3462 := E (REN (N r3359) r3360)
set_option maxRecDepth 8192 in
def r3463 := fixed (REN (N r3363) (E r3363)) (.lose ⟨0x4680428042004000400040004000400040004000400040004000000052a04a8,0x800000440010000000000000000000000000000000000800072a00000000⟩) rfl
def r3464 := E r3463
def r3465 := REN (N (RE (E (RES r3362 r326)))) r931
def r3466 := E r3465
set_option maxRecDepth 8192 in
def r3467 := fixed (SW (RES r3458 (E (RE (N r963))))) (.win ⟨0x2318212821a0200020002000200020002000200020002000200000002940252,0x800000000020400d000000000000000000000000000000000400039400000000⟩) rfl
def r3468 := SW (RES r3467 r2)
set_option maxRecDepth 8192 in
def r3469 := fixed (E (RES r1308 (E (RES (SW r3342) r3343)))) (.win ⟨0x1aa015a012a010001000100010001000100010001000100010001000000014a,0x15000000000000000000000000000000000000020001ca0200⟩) rfl
def r3470 := RE r3469
set_option maxRecDepth 8192 in
def r3471 := fixed (E (RES r3458 r1296)) (.win ⟨0x84a0868080008000800080008000800080008000800080000000a50094808c6,0x8100340000000000000000000000000000000010000e50000000020000⟩) rfl
def r3472 := REN (N r3367) (E r3367)
def r3473 := REN (N r3368) (E r3368)
set_option maxRecDepth 8192 in
def r3474 := fixed (REN (N (REN r1138 (E (RE (E (RES r610 (E (RES (SW (RES r3165 (E (RES r3154 (SW (RNS r132 r133)))))) (E (RES r3163 (E (RES r3154 r315)))))))))))) (E (REN r611 (E (RE (E (RES r610 (E (RES (SW (RES r3166 (E (RES r3154 r450)))) (E (RES r3164 (E (RES r3154 r451))))))))))))) (.lose ⟨0x85f0842080748020800080008000800080008000800080000000a54095e08da,0x808040288005a00100000000000000000000000010000e54000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3475 := fixed (RE (E (REN r1262 (E (REN r955 (E (REN r930 (E (RN (N (RNS (N (RNS r1307 (N (RNS (SW r3341) (N r3341))))) r323))))))))))) (.lose ⟨0x3fff90002800140008003c0000003c000000200000003f001000280034,0x3a80c000000040000000020040000200400002004000010040000080410040⟩) rfl
set_option maxRecDepth 8192 in
def r3476 := fixed (REN r1 (E (REN r1380 (E (REN (N (REN r1138 (E (RE (E (RES r610 (E (RES (SW (RES r3165 r3169)) (E (RES r3163 r3169)))))))))) (E (REN r611 (E (RE (E (RES r610 (E (RES (SW (RES r3166 r3173)) (E (RES r3164 r3173))))))))))))))) (.lose ⟨0x201d200820002000200020002000200020002000000029502578235c217e2108,0xa2801280040000000000000000000000004000395000000000000000000200⟩) rfl
set_option maxRecDepth 8192 in
def r3477 := fixed (N (RNS (SW (RNS r3369 r3)) (N (RNS r3369 (N (RN r1600)))))) (.win ⟨0x800000000000000000000001fffc80014000a0004001e000000160008001c000,0x2000400000000000000100060000000200000000100200001002000010020000⟩) rfl
def r3478 := RN r3477
def r3479 := N r3478
def r3480 := E r3478
set_option maxRecDepth 8192 in
def r3481 := fixed (N (RNS r2024 (N (RN (N (REN (E (RENS (SW (RE (E r1559))) (N (RENS (N (REN (N (RE (E (RES (SW (RES (SW (RES r3354 (E (RES r3339 r121)))) r109)) r326)))) r931)) (SW (RNS r964 r3)) (N (RNS r964 (N r1270))))) (E (RE r1800)))) r1533)))))) (.win ⟨0x20002000200020002000200020000000296aa52d233ba13d21aea00e2001a000,0x4000000000000000000000004000396a8000000040000000420000d040060000⟩) rfl
set_option maxRecDepth 8192 in
def r3482 := fixed (SW (RNS (SW (RN (N (REN (E r2333) (N (REN (N (REN (N (REN (N (RE (E (RES r3469 r326)))) r931)) r959)) r1263)))))) r2034)) (.win ⟨0x9000d000100010001000100010001000000014aadab355aa92a6508610035000,0x200100002000000000000000000020001caae000000020002000015820440000⟩) rfl
def r3483 := N (RN r3482)
set_option maxRecDepth 8192 in
def r3484 := fixed (RN (N (REN (N (REN r3483 r2040)) r2443))) (.lose ⟨0x400040004000000052bf6adf56bb4a99421f400d400a40074002400140004000,0x8000800072bf800000008000800085608110801080080000800000008002⟩) rfl
def r3485 := N r3484
def r3486 := RE (E (REN (N r2655) r2495))
set_option maxRecDepth 8192 in
def r3487 := fixed (REN (E (RENS r1678 (E (REN (N (RN (N (RNS (SW (RNS r3050 r25)) (N (RNS r3042 (N (RNS r538 r708)))))))) (E (RN (N (RNS (SW (RNS r3050 r632)) (N (RNS r3042 (SW (RENS r1 (N (RENS r3151 r3152 r444)) r3)))))))))) r2534)) (E (REN (N (REN (E (RNS (N (RNS r3051 (N (RNS r3050 r1037)))) r1246)) r3208)) (E (REN (E (RNS (N (RNS r3051 r1213)) r1246)) (E (REN (N (RN (SW (RN r3050)))) r3118))))))) (.lose ⟨0x859c05df311d01df01154100001fffdbffd47fdbffc6a7de17ce1fde8f9fe7d4,0x18219800402008004020021fffe0002000200020002100214020a02030200000⟩) rfl
set_option maxRecDepth 8192 in
def r3488 := fixed (N (RNS r2692 (N (RNS r126 r3485)))) (.win ⟨0x10001000000014afdab7d5aed2a65087d00350029001d006900250011001d000,0x200020001cafe000000020002000215820442004200600082004000020020000⟩) rfl
def r3489 := E (REN (SW (RE r2825)) (N (RENS r3429 r11 r1)))
def r3490 := E r3065
set_option maxRecDepth 8192 in
def r3491 := fixed (N (RNS (SW r2806) (N r2806))) (.win ⟨0x2800240022002100208020001f800,0x400000000000000000000000000000280000000000000000000000404020000⟩) rfl
def r3492 := N (REN (E (RENS r124 r3428 r26)) (SW (RN r2998)))
def r3493 := E (RENS (SW (RES r3420 r2419)) r3297 r2615)
set_option maxRecDepth 8192 in
def r3494 := fixed (N (REN (E (RENS r2832 (E r2954) r2905)) r3438)) (.win ⟨0x275026d0255c200007fff2d7e7fff2200528318027e022a027fc26a0255026c,0x808000004080046bf58000000080000000840003408000004080000020800000⟩) rfl
def r3495 := N (REN (N (REN r3317 (E r3316))) (E (REN r3317 r3041)))
set_option maxRecDepth 8192 in
def r3496 := fixed (REN (E (REN r2415 (E (REN r2651 (E (REN r2205 (E (REN r1646 (E (REN r1364 (E (REN r1245 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r1053 (N (RS (SW r720))))) r657)) r3001)) r608)))))))))))))))) (N (RE (E (RENS r2427 (N (RENS (N (REN (N (REN (N (REN r3214 r3267)) r121)) r3395)) r1 r2)) r2428))))) (.lose ⟨0x200001fffdff59fffce001643de421f021f821fe20d821fe21e8215f21fc2154,0x41ffd60002000200000002100218020a02060200000302000001020000008200⟩) rfl
set_option maxRecDepth 8192 in
def r3497 := fixed (E (RENS r3391 (N (RENS (N (REN (N (REN (N r3205) r1224)) r3295)) r1125 r1126)) r3207)) (.win ⟨0x426b427a026fc200007fff6fff7fff32df529f7c0f14227fd22f427ff22f427a,0x80008080e080047fff80008000800080008460817081c0800400088000000880⟩) rfl
set_option maxRecDepth 8192 in
def r3498 := fixed (REN (N (REN (E (RENS r2417 (N (RENS (N (REN (N r3322) (E (REN r2648 (E (REN r3217 (E (REN (E (RNS (N (RNS r2850 r1167)) r1246)) r3139)))))))) r23 r24)) r2418)) r1)) (E (REN r2699 (N (RE (E (RENS r2771 r3320 r2772))))))) (.lose ⟨0x200003fffb7ffa83fbdff994fbc0fbe0fbf033fc3bb823bc23fe23b823fb23ee,0xc3fffc000400040004000420042a0411040c0400000204020400040104000400⟩) rfl
set_option maxRecDepth 8192 in
def r3499 := fixed (REN (N (REN (E (RENS r2366 (E (REN r1683 (E (REN r1613 (N (RENS (N (REN (N (RN (N (RNS r2859 (N (RNS (SW (RNS r2398 (N (RNS (SW (RNS r1980 (N (RNS r1543 (N (RNS r185 r1950)))))) r1722)))) (N (RNS r28 (N (RNS (SW (RNS r1980 (N (RNS r1543 (N (RNS r200 r1950)))))) r1724)))))))))) (N (RENS r2863 r2864 (SW (RENS (SW r251) r327 (E r251))))))) r683 r608)))))) r2825)) r23)) r3489) (.lose ⟨0x4e204ff04aa140000fffefcbcfffe5204a01e5010fd165400ff84d404ab84e2,0x410180001100a0ffab00010001000000810900052102200081000000c1000000⟩) rfl
set_option maxRecDepth 8192 in
def r3500 := fixed (REN (N (REN (E (RENS r124 r3428 r123)) (SW (RN r3010)))) (E (REN r326 (N (RENS (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES (E (RENS r27 r28 (E (RES r1996 (E (RES r377 (E (RES r1789 (E (RES r1347 (E r2350))))))))))) r1266)) r2906)) r1247)))) r1745)) r1852)) r1905)) (SW (RNS r2856 (N (RNS (E (RN r2189)) r2760)))) r3010))))) (.lose ⟨0x2e2a2f0a0e020fc00ff00fc00fdfc0000eafedbdcaeaae6d4b2bee3c4e2beb2a,0x90c0d010104410311000100050000feab000000010001000100010c010001000⟩) rfl
set_option maxRecDepth 8192 in
def r3501 := fixed (SW (RES (E (RENS r2766 (N (REN (N (REN r3396 r3376)) r1)) r2765)) r2926)) (.win ⟨0x4ebc4fea4aa940000fffefcfcfffe4204a006f804fc04d604ff84bc04ff04ec,0xc1000000010000ffeb00010001000000810901040102010081000001c1000000⟩) rfl
set_option maxRecDepth 8192 in
def r3502 := fixed (RES (E (RENS r2427 (N (REN (N (REN (N (REN (N (REN r3328 r3267)) r121)) (E (REN (E (RENS (E (RNS r861 r931)) (E (REN (N (RN (SW (RN r262)))) (E (RN (N (RNS r3218 r442)))))) (E (RES (SW (RES (E (RNS (N (RN r861)) r325)) r902)) (SW (RENS r1381 r2 r2)))))) r3265)))) r1)) r2616)) (E (RES (SW (RE (E (REN r2415 (E (REN r2213 r2452)))))) (E (RE (E (REN r2415 (E (REN r2213 (E (REN r2205 (E (REN r1646 (E (REN r1364 (E (REN r1245 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r787 (N (RS (SW (RE r449)))))) r657)) r3144)) r608))))))))))))))))))))) (.lose ⟨0x89fd4955280001fffdfff9fffce02d4408e40df008f809fe09dc09fe09fc09de,0x20001fbfe0002000200000002100218020a020602000003020000038200⟩) rfl
set_option maxRecDepth 8192 in
def r3503 := fixed (REN (N (RN (SW (RNS (SW (RN (N (REN r1513 (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3240 (E (REN r387 r3244)))) r23 r24)))))))))))) r1526)))) (E (RN (N (RNS r1504 (N (RNS (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3240 (E (REN r311 r3244)))) r23 r24)))))))))) (N (RN (SW (RN (SW (RN (SW (RN (N (RENS (E (REN r3240 (E (REN r330 r3244)))) r23 r24))))))))))))))))) (.lose ⟨0xd7815b80003fffb7ffa8ffbfff917fb47fbe3f8c1fbfdfa00fbf0f900fb90f8,0x4004a006affc0004000400040004200428040404060402040304010479042504⟩) rfl
set_option maxRecDepth 8192 in
def r3504 := fixed (SW (RE (E (REN (N r3503) r1976)))) (.win ⟨0x35e2d6e0000fffedffea3fefffe45fed1fef8fe307eff7e803efc3e403ee43e4,0x8010001bfff000100010001000108010a0101010181008100c100411e4109410⟩) rfl
def r3505 := REN (N r3404) r3405
def r3506 := N r3505
set_option maxRecDepth 8192 in
def r3507 := fixed (E (RENS r3428 (E (REN r3263 (E (REN r3229 (N (RENS (N (RE (E (RES (SW (RES (SW (RES r2340 r24)) (E (RES r2867 (SW (RENS r1 r2 r3)))))) r326)))) r931 r2134)))))) r124)) (.win ⟨0x75401720971085fe870005f80740074005400000075ff6fef572e73bf595571a,0x880c8800280208010805480008040000080007f7b80000000800080008000860⟩) rfl
set_option maxRecDepth 8192 in
def r3508 := fixed (RENS (SW (RE (E (REN (E (REN (E (REN (N r2663) (E r2663))) (E (REN (E (RNS r2662 r3)) (E (REN (N (RN (SW (RN r2282)))) r2505)))))) (N (REN (N (REN r2638 r1626)) r2724)))))) (N (RENS (E (RENS r3391 (N (RENS (N (REN (N (REN (N (REN (N (REN r3006 r988)) (E (REN r3006 r3049)))) r3289)) r3295)) r1125 r1126)) r3207)) r704 r705)) (E (RE (E (REN r2962 (E (REN (N (REN (N (REN r2509 r2065)) r2676)) (E (REN (N (REN r2509 (SW (RN r1859)))) r2676))))))))) (.lose ⟨0x4df840000fffedffefffe60bea13ef81e2944ffa45ec4ffe45e84ffe4d684fe,0xc10008ffff00010001000100010a4101e1028100080011000000110000003100⟩) rfl
set_option maxRecDepth 8192 in
def r3509 := fixed (E r3508) (.win ⟨0x9bf080001fffdbffdfffcc17d427df03c5289ff48bd89ffc8bd09ffc9ad09fe,0x820011fffe0002000200020002148203c2050200100022000000220000006200⟩) rfl
def r3510 := RES (SW (RES r3339 r24)) r3432
def r3511 := RES r3354 r3432
set_option maxRecDepth 8192 in
def r3512 := fixed (E (REN (N (RE (E (RES r1308 (E (RES (SW (RES r3256 r24)) r3343)))))) (E (RE (E (RES r1308 (E (RES (SW (RES r3256 r122)) r3343)))))))) (.win ⟨0xade09500800080008000800080008000800080008000800080000000a540d52,0x1000300a800000000000000000000000000000000000010000e5410000000⟩) rfl
set_option maxRecDepth 8192 in
def r3513 := fixed (E (RE (E (RES r3469 (E (RES (SW (RE (E (RENS r3256 r1331 r3257)))) (E (RE r1605)))))))) (.win ⟨0x1ab815a812a010001000100010001000100010001000100010001000000014aa,0x100000004015000000000000000000000000000000000000020001caa2000⟩) rfl
def r3514 := E (REN r1837 r3512)
set_option maxRecDepth 8192 in
def r3515 := fixed (SW (RNS (N (RENS r1263 r1264 (N (RNS (SW (RNS (N (RES r3365 r24)) r257)) (SW (RENS (E r502) (SW (RN (N (REN r3374 r145)))) (N (RN (E (RN r3374)))))))))) r1845)) (.win ⟨0x920afa0852004a0002001a00020002000200020002000000028aba4bf22afa1a,0x4010011040480000400200004000000000000000400038aa800000004000000⟩) rfl
def r3516 := E (RENS r1762 r1761 (E (RES (SW (RE (E (RN r3409)))) (E (RE (N (REN r3409 r1762)))))))
set_option maxRecDepth 8192 in
def r3517 := fixed (REN r3423 (N (RENS (N (REN (E (RENS r2060 (E (REN (N (RN (N (RNS r2851 (N (RNS r3078 (SW (RENS r3 (N (RENS r3151 r327 (SW (RES r393 (E (RES r3 r232)))))) r3)))))))) (E (RN (N (RNS r2852 (N (RNS r3078 (N (RNS r538 (N (RNS r327 (SW (RES r25 (E (RES r28 r232)))))))))))))))) r2515)) r3319)) r323 r121))) (.lose ⟨0x723a122a0200003fffb7ffa83fbdff994fbc0f9c0fbd033ff3ab023ff22b423a,0x8000a8400c3fbfc000400040004000420040a041104010400000184000001840⟩) rfl
def r3518 := REN r3428 r3389
def r3519 := E r3518
def r3520 := E (RENS r3428 r3389 r26)
def r3521 := REN r3428 r3390
def r3522 := REN (N r3413) r3414
set_option maxRecDepth 8192 in
def r3523 := fixed (REN (N (REN (E (RENS (E r2697) (N (RENS (N (REN (N (REN r3141 (SW (RNS r775 r929)))) (E (REN r3126 (N (RENS r3025 r3026 r775)))))) r929 r930)) (SW (RES (SW (RES r2880 r2)) r3048)))) r323)) (E (REN r3175 (N (RENS r3429 r323 r121))))) (.lose ⟨0x4e204bf04aa040000fffefcecfffe6220a03e7004fc045404ffe45404abe4e2,0x11018000010088fffb0001000100000081014004010000002100000031000000⟩) rfl
set_option maxRecDepth 8192 in
def r3524 := fixed (REN (N r3487) (E (REN r2648 (E (REN (N (REN (E (RNS (N (RNS r3043 (N (RNS r3039 (N (RNS r443 (N (RNS r3152 (SW (RES r3 r154)))))))))) r1246)) r3208)) (E (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r635 (N (RNS r3029 r355)))) r3)) r1167)) r1246)) (N (RENS r3120 r556 (N (RNS r3152 r355))))))))))) (.lose ⟨0x4bbe623b03be122a8200003fffb7ffa8ffb7ff9d4fbc2fbe3fbf1f3fcfbb0b3a,0x300180401000a0400c3fffc00040004000400042004280414040e04000003040⟩) rfl
set_option maxRecDepth 8192 in
def r3525 := fixed (RENS (SW (RES (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r3332 r3)) (N (RNS r3332 r1766)))))) r1976)))) r1983)) r2)) r3297 (E (RES (N (REN (N (REN r1581 r3331)) (E (REN r1581 (E (REN r1504 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r611 (N (RS (SW (RENS r123 r1 r2)))))) r316)) (N (RNS r801 (N r800))))) r929)))))))))) r2417))) (.lose ⟨0x11d811f09154500001fffdbffddffdfffc0efde0fdf07d583dfe1cd815f811e,0xc02008005020001fffe000200020002000210021702088206420002010200020⟩) rfl
set_option maxRecDepth 8192 in
def r3526 := fixed (E (RN (E (RN (E (RN (N (RENS (N (REN (N (REN r3080 r2831)) (E (REN r3080 (E (REN r326 (E (RE (E (RES (SW (RES r2497 r519)) r2884)))))))))) r3515 r2718)))))))) (.win ⟨0xde001be01e801a801e801bfc00001edfdb5f977fdaf6925fde529e0bde041bf2,0x2039200020100000200420001fd7600000002000200021002180203020382004⟩) rfl
set_option maxRecDepth 8192 in
def r3527 := fixed (E (RN (E (RN (E (RN (N (RENS (N (REN (N (REN r3082 r2831)) (E (REN r3082 (E (REN r326 (E (RE (E (RES (SW (RES r2518 r519)) r2884)))))))))) r3515 r2718)))))))) (.win ⟨0xde001be01e801a801e801bfe00001edfdb5f977fdaf6925fde529e0bde041bf2,0x2039200020100000200220001fd5600000002000200021002180203020382004⟩) rfl
def r3528 := E (REN r2637 r3526)
def r3529 := E (REN r2637 r3527)
set_option maxRecDepth 8192 in
def r3530 := fixed (E (RN (E (RN (E (RN (N (RENS (N (REN (N (REN r3093 r2831)) (E (REN r3093 (E (REN r326 (E (RE (E (RES (SW (RES r2570 r519)) r2884)))))))))) r3515 r2718)))))))) (.win ⟨0xde001be01e801a801e801bffc0001edfdb5f977fdaf6925fde529e0bde041bf2,0x2039200020100000200060001fd5600000002000200021002180203020382004⟩) rfl
def r3531 := N (REN r2783 r3526)
def r3532 := N (REN r2783 r3527)
def r3533 := N (REN r2783 r3530)
def r3534 := E (RENS (SW (RES r3420 (E (RES r3419 r2204)))) r3297 r2615)
set_option maxRecDepth 8192 in
def r3535 := fixed (REN r3423 (N (RENS (N (REN (E (RENS r2060 (E (REN (N (RN (N (RNS r2851 (N (RNS r3078 (SW (RENS r3 (N (RENS r3151 r3152 (SW (RES r393 (E (RES r3 r233)))))) r3)))))))) (E (RN (N (RNS r2852 (N (RNS r3078 (N (RNS r538 (N (RNS r3152 (SW (RES r25 (E (RES r28 r233)))))))))))))))) r2515)) r3319)) r323 r121))) (.lose ⟨0x723a022a0200003fffb7ffa83fbdff994fbc0f9c0fbd033ff3ab023ff22b423a,0x8000a840043fbfc000400040004000420040a041104010400000184000001840⟩) rfl
set_option maxRecDepth 8192 in
def r3536 := fixed (E (RN (E (RN (E (RN (N (RENS (N (REN (N (REN (N (REN r3086 (E (RE (SW (RE (E (RENS r2865 r2866 r575)))))))) r2831)) (E (REN (N (REN r3086 (E r3085))) (E (REN r326 (E (RE (E (RES (SW (RES (E (RENS r2 r3 (SW (REN r2988 r323)))) r519)) r2884)))))))))) r3515 r2718)))))))) (.win ⟨0xdfe01fe01fe01ff01ff81ffc00001edfdbdf9d7fdbf6925fda729f0bdf841ff2,0x2019201020102008200420001fff60000000200000002100218020b020782004⟩) rfl
def r3537 := E (REN r2637 r3536)
def r3538 := E (REN r61 r3537)
set_option maxRecDepth 8192 in
def r3539 := fixed (E (REN (N (REN r3392 (E (REN r3040 r3309)))) (E r3425))) (.win ⟨0x50005000500050005000d000500001fffdbffddfe9fffc0afda2fca0f860fc2,0x2100000000000008001000081ffee000200020002000010020402000201000⟩) rfl
set_option maxRecDepth 8192 in
def r3540 := fixed (RENS (N (REN (N (REN (N (REN (N (RE (E (RES r2961 r1359)))) (E (RE (SW (RE r1359)))))) (N (RES (E (RES r1374 (E (RES (SW (RES r1033 r2)) (E r1352))))) r930)))) (E (REN r1506 (N (RES (E (RES r1374 (E (RES r1359 r1506)))) r930)))))) (SW (RNS r3393 (N (RNS (E (RN r3304)) r2882)))) (N (RNS r3393 (N (RNS (E (REN (N r3303) r3304)) r2882))))) (.lose ⟨0xf71e0714158417079784070407e007e007a007a000000757f79ee5fd573ea594,0x86008210800884028004828080208000800080007d558000000080008000800⟩) rfl
set_option maxRecDepth 8192 in
def r3541 := fixed (REN (N r3426) r3428) (.lose ⟨0x100010001000100010001000100010000000140012001100108010401020100,0x800000000000000000000000020001c00000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3542 := fixed (REN r3429 (E r3427)) (.lose ⟨0x7fff000040002000100008000400020000,0x800000000000000000000000018000000080000000000000000000000000⟩) rfl
def r3543 := N r3541
def r3544 := E r3541
def r3545 := N r3542
def r3546 := E r3542
set_option maxRecDepth 8192 in
def r3547 := fixed (RES (SW r3430) r3432) (.lose ⟨0x109010501000100010001000100010001000100010001000000014001200110,0x280000000000000000000000000000000020001c0000000010000⟩) rfl
def r3548 := RNS (SW r3431) (N r3431)
def r3549 := SW r3547
def r3550 := SW (RE (E (RENS r26 r3543 r25)))
def r3551 := E (RES (SW (RES r3428 r2)) r3439)
def r3552 := SW (RES r3433 r3439)
def r3553 := RNS r3437 (N r3436)
def r3554 := N r3553
def r3555 := RNS r3443 r3442
def r3556 := REN r3446 r3447
def r3557 := RNS r3450 r3451
def r3558 := SW (RES r3448 r3453)
def r3559 := E (REN (N r3463) r3464)
def r3560 := RES (SW (RES r3458 r24)) r3471
set_option maxRecDepth 8192 in
def r3561 := fixed (REN (N r3470) (E r3470)) (.lose ⟨0x56804a8040004000400040004000400040004000400040004000000052a06a8,0x800000540000000000000000000000000000000000000800072a08000000⟩) rfl
def r3562 := N r3561
def r3563 := RES r3467 r3471
set_option maxRecDepth 8192 in
def r3564 := fixed (N (REN (N (REN (N r3465) r3466)) r1263)) (.win ⟨0x4008400040004000400040004000400040004000000052aa4a8d468a42894208,0x811000040000000000000000000000000000800072aa00000000000080000440⟩) rfl
set_option maxRecDepth 8192 in
def r3565 := fixed (REN (N r3472) (E r3472)) (.lose ⟨0x800080000000000000000000a00090008800840082008100808080408020800,0x90000400000000000a000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3566 := fixed (REN (N r3473) (E r3473)) (.lose ⟨0x3ffc0000200010000800040002000100008000400020000,0x800000000000440000002400000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3567 := fixed (REN (N (REN r1636 (E (RE (E (RES r1308 (E (RES (SW (RES r3277 r3276)) (E (RES (SW (RES r3250 r157)) r3276)))))))))) (E (REN r611 (E (RE (E (RES r1308 (E (RES (SW (RES r3279 (E (RES r3250 r450)))) (E (RES r3275 (E (RES r3250 r451))))))))))))) (.lose ⟨0x95f0802080748020800080008000800080008000800080000000a540d5e0ada,0x80a040088005a00100000000000000000000000010000e54100000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3568 := fixed (REN (N (REN (N (RN (N (RNS r1307 (N (RNS r3364 (N (RNS r3274 (N (RNS r3248 (SW (RES r256 (E (RES (SW r106) (E r106))))))))))))))) r608)) (E (REN (N (RN (N (RNS r1307 (N (RNS r3364 (N (RNS r3274 (N (RNS r3248 (SW (RES r256 (E (RES (SW (RE (E (RNS r8 r1)))) (E (RE r89)))))))))))))))) (N (RENS r1321 r1322 r323))))) (.lose ⟨0xa0000000200000000007fff200050002800100078000000780038006a003f000,0x800b00040001004001800000008000000004008000040080000200810000000⟩) rfl
set_option maxRecDepth 8192 in
def r3569 := fixed (E (REN r1846 (E (REN (N (REN r1636 (E (RE (E (RES r1308 (E (RES (SW (RES r3277 r3280)) (E (RES r3275 r3280)))))))))) (E (REN r611 (E (RE (E (RES r1308 (E (RES (SW (RES r3279 r3282)) (E (RES r3275 r3282)))))))))))))) (.win ⟨0x2008201d2008200020002000200020002000200020000000295035782b5c257e,0x281002200128004000000000000000000000000400039504000000000000000⟩) rfl
def r3570 := SW (RNS (SW (RN (N (REN r2024 r3564)))) r2034)
set_option maxRecDepth 8192 in
def r3571 := fixed (E (RENS r2059 r2130 (E (RES (SW r3475) (E r3475))))) (.win ⟨0x52006a0000007fff2000500028001000780000007800200050000c007e0022,0x80008000750180000000800000000400800004008000040084000200800000⟩) rfl
def r3572 := RE r3571
def r3573 := N r3572
set_option maxRecDepth 8192 in
def r3574 := fixed (N (RENS r2000 r2001 (N (RN (N (REN (N (REN (E (RENS r1247 (N (RES (E (RES (SW (RES (SW (RES (SW (RES (SW (RES r3452 r324)) (E (RES r3452 (SW r503))))) (SW (RENS r611 r23 r24)))) r1247)) (E (RES r943 r1247)))) r122)) r1246)) (N (RES r1956 r2)))) r2183)))))) (.win ⟨0x20062004200420002000200020002000000028b7a49ca29d219ca09f20d7a004,0x4000000100080002000000000000400038b58000000040004000000041000060⟩) rfl
set_option maxRecDepth 8192 in
def r3575 := fixed (E (RES (SW r3486) (E r3486))) (.win ⟨0xa0000040002000100008000000780000004000200010000c0006000300012,0x40508000000000000000040080000400800000000400020001000020000⟩) rfl
def r3576 := RE r3575
set_option maxRecDepth 8192 in
def r3577 := fixed (RN (N (REN (N (REN (E (RENS r1957 (N (RES (E (RES (SW (RES (SW (RES (SW (RES (SW (RES r3461 r324)) (E (RES r3461 (SW (RENS r932 r122 r931)))))) (SW (RENS r1506 r23 r24)))) r2)) (E (RES r943 r1957)))) r122)) r1956)) (N (RES r2581 r2)))) (N (REN (N r2582) (E r2582)))))) (.lose ⟨0x4008400c40084008400840084008400040000000516f4939452a4339413e41ac,0xc280000002000000000000001000048000716b000000008000800000008202⟩) rfl
def r3578 := E (REN (SW (RE r2905)) r3545)
set_option maxRecDepth 8192 in
def r3579 := fixed (E (REN r3455 (E (REN (N (REN r3356 (E (REN (N (REN (E (RENS r3027 r3028 r309)) r3089)) (E (REN (SW (RES r309 (E (RES r351 r611)))) r3091)))))) (E (REN r932 (E (REN (N (REN (E (RENS r3027 r3028 r631)) r3089)) (E (REN (SW (RES r631 r932)) r3124)))))))))) (.win ⟨0xf2e0f080f080f880fc00fc00fffefd000000e800f400fe00f700b780e3c0e2a,0x104110811080105410041000300010001fe81000000010001000108010c01040⟩) rfl
def r3580 := RNS (SW r3000) (N r3000)
set_option maxRecDepth 8192 in
def r3581 := fixed (REN (N (REN (N (REN (N r3292) r929)) (E (REN (N (RN (SW (RN (N (RENS r3317 r3059 r3176)))))) (E r3292))))) (E (REN r1678 (E (REN (N (RN (SW (RN (N (RENS r3317 r3060 r3177)))))) (E (RN (N (RNS (SW (RNS r3060 r632)) (N (RNS r3060 r3177))))))))))) (.lose ⟨0x784a004e104e024a0140000fffefffcfffe5016a006f0065004d404ff043404e,0x8000841022000c10000ffff00010001000000010801000104010101000000810⟩) rfl
set_option maxRecDepth 8192 in
def r3582 := fixed (E r3581) (.win ⟨0xf094009c209c04940280001fffdfff9fffca02d400de00ca009a809fe086809e,0x1082044001820001fffe00020002000000021002000208020202000001020⟩) rfl
set_option maxRecDepth 8192 in
def r3583 := fixed (RES (SW (RES (SW (RES (SW (RE (E (REN r2607 (N (REN r2659 (N (REN (N (REN r3396 (E (REN (SW (RE (E (RENS r1435 r1436 (SW (RENS (SW (RES (SW (RES r727 r9)) r1063)) r1 r2)))))) r3349)))) r1)))))))) r2026)) r2926)) (SW (RENS (SW (RE (E (REN r2794 (E (REN r2716 (E (REN r2766 (N (RENS (N (REN (N (REN (N (REN (N (REN r3132 r593)) (E (REN (E (RNS (N (RNS r2986 (N (RNS r2933 (N (RNS r3026 r293)))))) r1505)) r3162)))) r323)) r3376)) r1 r1)))))))))) r1557 r1558))) (.lose ⟨0x2dd7a9fffd55680001fffdfdf9fffca409c03df029f829ac69ff297839fe29d8,0x82000200020003fff60002000200000102120208020442018200000382010000⟩) rfl
def r3584 := E (REN r2373 (E (REN r2564 r3582)))
set_option maxRecDepth 8192 in
def r3585 := fixed (E (RENS (SW r3058) r3545 (E r3058))) (.win ⟨0x4200220012000a000000fffe0000800040002000100008000400ff80000082,0x503000000010000000000000000000000810000014100⟩) rfl
set_option maxRecDepth 8192 in
def r3586 := fixed (E (REN r3455 (E (REN (N (REN r3356 (E (REN (N (REN r3092 r3089)) (E (REN r3092 r3091)))))) (E (REN r932 (E (REN (N (REN r3125 r3089)) (E (REN r3125 r3124)))))))))) (.win ⟨0xf080f080f080f880fc00fc00fffefd000000e800f400fe00e500b780e1c0e0a,0x100110801080105010041000300010001fe81000000010001000108010801000⟩) rfl
set_option maxRecDepth 8192 in
def r3587 := fixed (RNS (SW r3190) (N r3190)) (.lose ⟨0xf800000000000000000000000000000a00090008800840082008100808000000,0x4000000000000000000000a000000000000000000000000001000040402⟩) rfl
set_option maxRecDepth 8192 in
def r3588 := fixed (REN (E (REN r2607 (E (REN (N (REN (E (RENS r1971 r1970 r1981)) (E (REN (N (REN r1802 r608)) (E (REN r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS r1677 r657)) (N (RNS r1677 (SW (RENS r352 r323 r324)))))) r1244)))))))))))) (E r2649))))) (E (REN (N (REN r2715 (N (RENS (E (RENS r2736 r2969 r2801)) r1 r2)))) (N (REN (N (REN (E (RENS (SW (RES r2735 (E (RES r2107 (SW (REN r2607 r2)))))) r2969 (SW (RE r2766)))) r1)) r3578))))) (.lose ⟨0x200001fffcb7fdfffc88bd403c603dfa20e821ff21a821fe21fe21dc21ff2156,0xc1affe000000020002000204020a020402010200000382000001020100000200⟩) rfl
set_option maxRecDepth 8192 in
def r3589 := fixed (SW (REN (E r3588) r716)) (.win ⟨0x42aef80003fff96ffbfff9117a8078c07bf441d043fec35043fc63fc53b84bfe,0x400035ffc000000040004000408041404080402840100070400000204020000⟩) rfl
set_option maxRecDepth 8192 in
def r3590 := fixed (REN (N (REN (N (REN (N (REN (E (RENS r2060 r3314 (SW (RES r1381 r2759)))) r3318)) r323)) (E (REN r3305 (E (REN (SW (RES (SW (RES (SW (RES (SW (RES r2698 r122)) r2807)) r2)) r1721)) r3318)))))) (E (REN (SW (RES r2759 r2890)) (E (REN r3305 (E (REN (SW (RES (E (RENS r2002 r2111 (E (RES (SW (RES (SW (RES (SW (RE (E (RN (N (RN r1962)))))) r609)) r253)) (SW (RENS (SW (RE (E (REN r141 (N (RE r2185)))))) r121 r122)))))) r1721)) r3330))))))) (.lose ⟨0x8ff08aa080000fffedffea0fef7fe653ef03ef83efc0cffceec08ffc8ef08ea,0x8000810090ffff000100010001000108010a8104410241000000610000002100⟩) rfl
set_option maxRecDepth 8192 in
def r3591 := fixed (E (RN (N (RENS r1800 r1801 (N (RNS r3375 (N (RN (N (REN (N (REN (E (RENS r124 (N (RES (E (RES r3357 (E (RES (SW (RES (E (REN r3256 (N (RE (E r850))))) r94)) r124)))) r122)) r264)) r3466)) r1263)))))))))) (.win ⟨0x200020002000200020002000200000002957a57ea355215ea1072017a0402002,0x10000000000000000000040003955800000004000402002b040e800884024⟩) rfl
set_option maxRecDepth 8192 in
def r3592 := fixed (SW (RNS (N (RENS r28 r2445 r2446)) (N (RN (N (REN (N (REN r25 r3591)) r2443)))))) (.win ⟨0x1000d00010001000000014abd2bf51aa90af5083900bd020900150069002d000,0x20010000200020001caac0000000200020100158207400442016000820040000⟩) rfl
set_option maxRecDepth 8192 in
def r3593 := fixed (REN (N (REN (E (RENS r1678 (E (REN (N (RN (N (RNS r3052 (N (RNS r3042 (SW (RENS r3 (N (RENS r3151 r3152 (SW (RES r97 (E (RES r3 r96)))))) r3)))))))) (E (RN (N (RNS r3054 (N (RNS r3042 (N (RNS r538 (N (RNS r3152 (SW (RES r25 (E (RES r28 r96)))))))))))))))) r2534)) r3422)) (E (REN r2648 r3422))) (.lose ⟨0x4bbe4b3b4bbe022a8380003fffb7ffa8ffbfff894fbc2fbe3fbf1f3fcbba0f3a,0x1001b0409000a040043fffc00040004000400042004280414040e04000003040⟩) rfl
def r3594 := RNS (SW r3228) (N r3228)
set_option maxRecDepth 8192 in
def r3595 := fixed (RNS (SW (RN (N (REN (E (REN r1 (E (REN r3492 (E (REN r124 (N (RENS (N (REN (N (REN (N (REN (N (RE (E (RES (E (RES r2860 (SW (RENS (E r2725) r1265 r1266)))) r1247)))) r1745)) r1852)) r1905)) r2545 r2998)))))))) r2897)))) (N (RN (N (REN (E (RENS r1 (E (REN r3492 (E (REN r124 (N (RENS (N r2966) r2545 r2998)))))) r3)) r2897))))) (.lose ⟨0xbf00bfffbfffbf4000003abfbef62bafb9b53cabbcf138afacad38aabc2a3e00,0x40014000400040007faac0004000400040004000430042004000430042544116⟩) rfl
set_option maxRecDepth 8192 in
def r3596 := fixed (REN (N (REN (N (REN (N (REN (E (RENS r2060 r3314 (SW (RES r1381 r2891)))) r3318)) r323)) (E (REN r3305 (E (REN (SW (RES (SW (RES r2929 r2)) r1844)) r3318)))))) (E (REN (SW (RES r2891 r2890)) (E (REN r3305 (E (REN (SW (RES (SW (RES r2929 (E (RES (N (RE r2332)) (SW (REN r2750 r23)))))) r1844)) r3330))))))) (.lose ⟨0x8fa08ab880000fffedffea0fef7fe653ef03ef83efc0cffceec08ffc8ff08ea,0x8000810010ffff000100010001000108010a8104410241000000610000002100⟩) rfl
set_option maxRecDepth 8192 in
def r3597 := fixed (N (REN r3534 r3386)) (.win ⟨0x47d04550400007fff6fff507f7bff329f781f7c1f7e067f8776047ec4770474,0x80000080087fff80008000800080008400854082208180800080408000002080⟩) rfl
def r3598 := RNS (SW r3296) (N r3296)
set_option maxRecDepth 8192 in
def r3599 := fixed (REN (SW (RES (SW (RES r2650 (E (RES r1894 (SW (REN r2415 (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS r327 r328 (N (RN (N (REN (N (REN r3407 r2445)) (E (REN r3407 (E r3406))))))))))))))))))))))))))))) r2771)) (E (REN r3183 (E (REN r1575 (E (REN r894 (E (RN (N (RNS (SW (RNS (N (RENS r2 r3 (SW (REN r417 (N (RENS r8 r57 (SW (RENS r1 (N r2730) r3)))))))) r633)) r2889))))))))))) (.lose ⟨0x27df265f875fc6dfed55ff80001fffdfffd7dfdeffd6ffde0fdf07df83dfedde,0x9820c820582028200020003fffe000200020002000210021702088206c201020⟩) rfl
set_option maxRecDepth 8192 in
def r3600 := fixed (REN (N (REN r3516 r121)) (E (REN r3122 (E (REN (N (REN r1581 (SW (RN (SW (RNS (SW (RNS r3268 r26)) r23)))))) (E (REN r1581 (E (REN r1504 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r787 (N (RS (SW (RES r449 r2)))))) (E (RES r929 (E (RS (SW (RNS r324 r23)))))))) r3144)) r929))))))))))))) (.lose ⟨0x49280500003fffb7ff3fff9c05a8813c81be013b013fc11b013f813f012bd138,0xa040a03f7fc00040004000000042004300414040c04000002040000050402000⟩) rfl
def r3601 := RNS (SW r3324) (N r3324)
set_option maxRecDepth 8192 in
def r3602 := fixed (SW (RE (E (REN r2415 (E (REN (N (REN r3516 (SW (RN (SW (RN (N (REN (E (REN r3220 (N (RENS (N (REN r3328 r3269)) r121 r122)))) r3264)))))))) r2452)))))) (.win ⟨0x24aa940000fffefffcfffe5016a204f206f804fc04ff04fe04ff04f604ae44f4,0x810000fdff000100010000000108010c010501030100000081000001c1008000⟩) rfl
set_option maxRecDepth 8192 in
def r3603 := fixed (REN (SW (RE (E (REN r2415 (E (REN (N (REN r2348 (SW (RN (SW (RN (SW (RN (SW (RN r3348)))))))))) r2452)))))) (E (REN (N (REN (E (RENS r2564 r3297 r2615)) (E (REN r3242 (E (REN r2696 r3402)))))) (E (REN r2771 (E (REN r3242 (E (REN r2848 r3402))))))))) (.lose ⟨0x1157100001fffdbffd47fdbffcea7de17df1fdf8f9fe7dde59ff5dfc11df1dfc,0x8200a1fffe0002000200020002100214020a0207020000018200800082000000⟩) rfl
set_option maxRecDepth 8192 in
def r3604 := fixed (REN (N (REN (N (REN (N r3224) (SW r3355))) (E (REN r3220 (E r3224))))) (N (REN (N (REN (N (REN (N (REN r3328 r3272)) r121)) (E (REN (N (REN (N (REN r3312 r188)) (E (REN r3312 r3156)))) r3265)))) r3264))) (.lose ⟨0x224012400a00007fff7ffe7fff380b510239037c022e025f824f024782430240,0xc0008080007eff8000800080000000840086008280818080000040000000e000⟩) rfl
set_option maxRecDepth 8192 in
def r3605 := fixed (E (RES (SW (RES r3448 r2)) (E (RES (SW (RES r3434 r2)) r3453)))) (.win ⟨0x4230413040a0402840084008400040004000400040004000000050004800442,0x80008004000040010000400000000000000008000700000000020000⟩) rfl
set_option maxRecDepth 8192 in
def r3606 := fixed (E (RES (SW (RES (SW r3510) r2)) (E (RES r626 (E r3510))))) (.win ⟨0x25302320213821a020002000200020002000200020002000200020000000296,0x80000020400d00000000000000000000000000000000040003960000⟩) rfl
def r3607 := N (RES r3606 r324)
def r3608 := E (RES r943 r3605)
set_option maxRecDepth 8192 in
def r3609 := fixed (RE (E (RENS r943 r944 r3605))) (.lose ⟨0x8a408660826083408050801080108000800080008000800080000000a280924,0x8000000100410018000080020000800000000000000010000e2800010000⟩) rfl
def r3610 := SW r3609
set_option maxRecDepth 8192 in
def r3611 := fixed (E (RES r3468 (E (RES (SW (RES r3458 r2)) r3471)))) (.win ⟨0x94b08c7084a0868080008000800080008000800080008000800080000000a52,0x8000808100340000000000000000000000000000000010000e520000⟩) rfl
def r3612 := E (RE r3611)
def r3613 := REN r3512 r3513
set_option maxRecDepth 8192 in
def r3614 := fixed (REN (N (REN (N (REN (N (REN (E (RENS r1678 (E (REN (N (RN (N (RNS r3052 (N (RNS r3042 (SW (RENS r3 (N (RENS r3151 r3152 (SW (RES r97 (E (RES r3 r35)))))) r3)))))))) (E (RN (N (RNS r3054 (N (RNS r3042 (N (RNS r538 (N (RNS r3152 (SW (RES r25 (E (RES r28 r35)))))))))))))))) (SW (RES r1381 r2615)))) r3401)) (E (REN (SW (RE (SW (RES r2650 r2615)))) r3401)))) r3347)) (E (REN r2771 (E (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 r3193)))))) (E (REN r2848 (E (REN r3183 (E (REN r1575 r3193))))))))))) (.lose ⟨0x2efa08ab8e0000fffedffea3fefffe653ef0bef8fefc7cff2eed3ced2efb2cea,0xc000810010ffff000100010001000108010a0105010381000000c100c000c100⟩) rfl
set_option maxRecDepth 8192 in
def r3615 := fixed (RENS (N (REN r2159 r608)) (E (REN r2159 (E r2158))) (N (RNS (E (REN r3213 (N (RENS (N (REN r3495 (N (RENS r3151 r3152 (SW (RES r121 (E (RS (SW (RENS r124 r2 r28)))))))))) r121 r121)))) (SW (RN (N (REN (N (REN (E (REN r3213 (N (RENS (N (REN r3495 r3269)) r121 r122)))) r23)) (E (REN r1 r3264))))))))) (.lose ⟨0xe090a09024900280001fffdfff9fffce02d400de00df009b809fe0978093f090,0x80114004820101fffe000200020000000210021002080206020000010000000⟩) rfl
set_option maxRecDepth 8192 in
def r3616 := fixed (N (RENS (N (REN (N (REN (N (REN r3428 (E (REN r3263 (N (RENS (E (RENS r124 r3100 r123)) r1251 (N (RNS (SW (RNS (N (RES r944 r324)) r905)) r2830)))))))) (E (REN r1 r3389)))) (E (REN r1 r3519)))) r2631 r2630)) (.win ⟨0x1ca01f5c1f001ff9155500001d7fdfcd9d5fdce21657dc6a9e0e5d061e81dff8,0x200400002001000020001fffe000000020002000200021802030200820082000⟩) rfl
def r3617 := E (RN r3616)
def r3618 := N (REN r3531 (E (REN r62 r3526)))
def r3619 := N (RN (N (REN (N (REN r3483 (E (RN (N (RENS r1800 r1801 (N (RNS r3375 (N (RN r3564)))))))))) r2443)))
def r3620 := N (REN r3532 (E (REN r62 r3527)))
def r3621 := REN r3531 r3528
def r3622 := REN r3532 r3529
def r3623 := E r3622
def r3624 := N r3621
set_option maxRecDepth 8192 in
def r3625 := fixed (RES (SW (RES (SW (RES (E (RENS r509 r510 (SW (RENS (SW (RES (SW (RES (E (RENS r56 r50 (SW (REN (E (REN r100 r85)) (SW (RN (SW (RN r2838)))))))) (SW (REN r770 r2838)))) r1081)) (SW r3378) r3379)))) r3298)) (E (RES (N (RE r1388)) (SW (RENS r1949 r3181 r3182)))))) (E (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES r1237 (N (RNS r3379 (SW (REN r1188 (SW (RN (SW (RN r2934)))))))))) r1081)) r3379)) (E (RES (SW (RES (SW (RES r917 (SW (REN r1038 (N (RENS r2 r3 (N (RNS (N (RENS r27 r28 r3056)) (SW (REN r3 r2934)))))))))) r1081)) (SW (RENS r1377 r3294 r1379)))))) r3298)) (E (RES r674 r3298))))) (.lose ⟨0xdeefff4dfeeffecdffefffcfefefc50dfd40000c2da434880eec05a0068c87ee,0x20100010001000100010001000100010000effb0400240121010081288135810⟩) rfl
set_option maxRecDepth 8192 in
def r3626 := fixed (E (RN (N (RENS (N (REN (N (REN (N r3521) (E (REN r1 r3390)))) (E (REN r1 (E r3521))))) r2631 r2630)))) (.win ⟨0x3fc03a003e002af000003affbf903b8839c42ca238d13a18b90c3883bff03e02,0x40014020001040003fe8c000000040004000400043004060401040104000402c⟩) rfl
set_option maxRecDepth 8192 in
def r3627 := fixed (N (REN (N (REN (N (REN (N (REN (N (REN (N (REN (N (REN (N (REN r3112 (SW (RNS (SW (RS (SW (RES (SW (RS r695)) r324)))) r929)))) r3216)) r929)) r3388)) r3278)) r695)) (E (REN (N (REN (N (REN (N (REN (N (REN (N r3215) r3216)) r929)) r3388)) r3278)) (N (RENS r3261 r3262 r374)))))) r3454)) (.win ⟨0x100003fffbfad3ffa900138d794942e05a72023f921c920a1207920212011200,0xa3f6ac00040004000000040000360416800c8400200040004000000040000400⟩) rfl
set_option maxRecDepth 8192 in
def r3628 := fixed (REN (N (REN r2783 r3536)) r3537) (.lose ⟨0x3fc03fe03ff03ff800003dbfb7bf3affb7ed24bfb4e53e17bf083fe7bfc23fc0,0x4020c010400840003ffec00000004000000042004300416040f0400840304020⟩) rfl
def r3629 := N r3628
set_option maxRecDepth 8192 in
def r3630 := fixed (REN r3543 r3544) (.lose ⟨0x200020002000200020002000200000002800240022002100208020402020200,0x800000000000000000000400038000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3631 := fixed (REN r3545 r3546) (.lose ⟨0xfffe0000800040002000100008000400020000,0x800000000000000000000300000001000000000000000000000000000000⟩) rfl
def r3632 := N r3630
def r3633 := E r3630
def r3634 := N r3631
def r3635 := E r3631
def r3636 := RN r3634
def r3637 := N (RE r3634)
def r3638 := SW r3636
def r3639 := RN r3637
def r3640 := SW r3639
def r3641 := RE (N (RE r3637))
set_option maxRecDepth 8192 in
def r3642 := fixed (RES r3549 (E r3547)) (.lose ⟨0x111010901050100010001000100010001000100010001000100000001400120,0x280000000000000000000000000000000020001c000010000⟩) rfl
def r3643 := E r3642
def r3644 := SW r3642
set_option maxRecDepth 8192 in
def r3645 := fixed (SW (RN (N (RENS r3635 r48 r49)))) (.win ⟨0x800000000000000001fffc0001000080004000200010800840040002c000,0x2001000040000000000006000000020000000000000080010000000020000000⟩) rfl
def r3646 := SW (RNS r3645 r3)
def r3647 := SW (RES r3552 r3551)
set_option maxRecDepth 8192 in
def r3648 := fixed (REN (N r3556) (E r3556)) (.lose ⟨0x7fff00004000200010000800040002000100008000400020000,0x800000001800000008000000000000400020001000000000000000000000⟩) rfl
def r3649 := N r3648
def r3650 := E (RE (N (RE r3649)))
def r3651 := RE (E (RES r931 r3643))
set_option maxRecDepth 8192 in
def r3652 := fixed (RN (N (RNS r930 (N (RNS (SW r3548) (N r3548)))))) (.lose ⟨0x1fffc00010000800040002001f8000001f0000000,0x8000000000000000000600000002000000000000080200000c0200000802⟩) rfl
def r3653 := SW (RE (E (RENS r3458 (N (RE r3606)) r1296)))
def r3654 := E (REN r3562 (E r3561))
def r3655 := REN (N r3565) (E r3565)
def r3656 := REN (N r3566) (E r3566)
set_option maxRecDepth 8192 in
def r3657 := fixed (RENS r2000 r2001 (N (RN (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RES r3428 (E (RS (SW (RN (N (RNS (SW (RN (N (REN (E (RN r92)) r1)))) (N (RN r207)))))))))) r324)) r3457)) (N (RNS r1247 (N (RS (SW r620))))))) (E (RES (SW (RES (SW (RES (SW (RES r3428 (SW (RENS r1 r142 r3)))) r324)) r3457)) (SW (RENS r326 r23 r24)))))) r1247)))) r1745)) r1763)) r1967))))) (.lose ⟨0xa01620062004200420002000200020002000000028b5a49ea29d219ca09f20de,0x6140010009000a0002000000000000400038b5800000004000400000004100⟩) rfl
set_option maxRecDepth 8192 in
def r3658 := fixed (N r3657) (.win ⟨0x20062004200420002000200020002000000028b5a49ea29d219ca09f20dfa016,0x40010009000a0002000000000000400038b58000000040004000000041000060⟩) rfl
def r3659 := REN r3573 (E r3572)
def r3660 := E (REN (N (REN r3573 r1)) (E (REN r3573 r2)))
set_option maxRecDepth 8192 in
def r3661 := fixed (RES (SW (RE (E (REN (N r3659) r27)))) r328) (.lose ⟨0xd4500000fffe4000a00050002000f0000000f0004000a0001800fc804540a4a,0x10000ea2b0000000100000000080100000801000008010800048101000011000⟩) rfl
def r3662 := SW r3661
def r3663 := E r3661
set_option maxRecDepth 8192 in
def r3664 := fixed (E (RE (E (REN (E (REN (N (REN (N (REN r2263 r2108)) r121)) r2495)) (E r3659))))) (.win ⟨0x1fffc80014000a0004001e0000001e00080014001f001f8019e01df81faa,0x1fd5600000002000000001002000010020000100210020802060200820022000⟩) rfl
def r3665 := N (REN (E (RENS r26 r3633 r25)) r2902)
set_option maxRecDepth 8192 in
def r3666 := fixed (REN (N (REN (E (RENS r2417 (E (REN r2373 (N (RENS (N (REN (E (RENS r1678 (E (REN (N (RN (N (RNS r3052 (N (RNS r3042 (SW (RENS r3 (N (RENS r3151 r3152 (SW (RES r97 (E (RES r3 r109)))))) r3)))))))) (E (RN (N (RNS r3054 (N (RNS r3042 (N (RNS r538 (N (RNS r3152 (SW (RES r25 (E (RES r28 r109)))))))))))))))) r2515)) (E r3410))) r121 r122)))) r2418)) r1)) (E r3603)) (.lose ⟨0x200003fffb7ffa8ffb7ff9d4fbc2fbe3fbf1f3fcfbbcb3febbfc23be3bfb22ae,0xc3fffc00040004000400042004280414040e0400000304010001040100000400⟩) rfl
set_option maxRecDepth 8192 in
def r3667 := fixed (RES (N (REN (N (REN (E (RENS r2834 (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1793 (N (RNS r386 (N (RNS (SW (RNS r1342 r25)) (N (RNS r488 (N (RNS r1196 (N (RNS r1218 (N (RNS r1094 (N (RNS r1398 (SW (RENS (E r2688) r1228 r1390)))))))))))))))))))))) r960)))) r1045)))))))))) r2905)) r1)) r3578)) r3589) (.lose ⟨0x2dff3d57fc0001fffcb7fdfffc8abd42bc607dfa3de82dff6de82dfebdfe6dfc,0x200020003affe000000020002000204020b0204020142008203c20102010200⟩) rfl
set_option maxRecDepth 8192 in
def r3668 := fixed (RENS r957 r958 (N (RNS (N (RES r3358 r324)) (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RE r3361)))) (N (RN (E (RN r3361)))))) r257)) (N (RNS r3462 (N (RNS (SW (RN (N (RE r3366)))) (N (RN (E (REN r3462 r3366))))))))))))) (.lose ⟨0xfa12021a020002000200020002000200020002000200020000000296fa52f232,0x10421000d0000000000000000000000000000000004000396a80000000400⟩) rfl
set_option maxRecDepth 8192 in
def r3669 := fixed (N r3668) (.win ⟨0x21a020002000200020002000200020002000200020000000296fa52f233fa12,0x421000d0000000000000000000000000000000004000396a800000004000000⟩) rfl
set_option maxRecDepth 8192 in
def r3670 := fixed (REN (N (REN (N (REN (N (REN (N (REN (N (REN (N (REN r3211 (N (RENS r3151 r3152 (SW r1154))))) r929)) r3387)) r3278)) (E (REN r3175 r3278)))) r121)) (E (REN (E (RENS (SW (RES r2880 r24)) (N (RENS (N (REN (N (REN (N (REN r3211 (N (RENS r3151 r3152 (SW (RES r929 (E (RS (SW r364))))))))) r929)) r3387)) r3278 (N (RNS (SW (RNS (N (RENS r3262 r23 r24)) r3)) (N (RNS r3346 r23)))))) r3048)) (N (RENS r3345 r3346 r23))))) (.lose ⟨0x228000003fffbfad3ffa901538f794952e05a7003ff9a14020e030e028bc24e,0x240183f7ac000400040000000400003604148008840020004400000040000000⟩) rfl
set_option maxRecDepth 8192 in
def r3671 := fixed (REN (SW (RES (SW (RES r2650 (E (RES r1894 (SW (REN r2415 (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS r327 r328 (N (RN (N (REN (N (REN r3506 r2445)) (E (REN r3506 (E r3505))))))))))))))))))))))))))))) r1844)) (E (REN r3183 (E (REN r1575 (E (REN r894 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW (RENS r12 (SW (RNS (SW r2818) (SW (RENS r2096 r1945 (E (RS (SW (RENS (E (RES (SW (RS (E (RS (SW (RENS r2325 r1135 r2143)))))) r2330)) r1685 r1687)))))))) r28)))) r28)))))) r327)) r633)) r2889))))))))))) (.lose ⟨0x7df27df87dfc3dfedd5ffc0001fffdfffd7dfdfffd6ffde0fdf07df82dfedde,0x9820c82058200c200020003fffe000200020002000210021702088206c201020⟩) rfl
def r3672 := N (REN (N (REN r3403 (N (RENS r1287 r1288 (SW (RENS r1 r2014 r3)))))) r2310)
def r3673 := N (REN (N (REN r3403 r2352)) r2310)
set_option maxRecDepth 8192 in
def r3674 := fixed (RNS (SW (RN (N (REN r28 (E (REN (N (RN r2448)) (E (RN (N (RENS (N (REN (N (REN (N (REN (N (REN (N (REN (E (RENS r26 (N (RES (E (RES (SW (RES r2537 r26)) r2868)) r1744)) r25)) r1420)) r3179)) r3669)) r2352)) r2310)) (SW (RNS (SW (RN (N r2833))) r2034)) r2445)))))))))) r327) (.lose ⟨0xb7fc00002dffb5ffaf7fb57ca5ffbc1fbc0d3c07b7f43c03b7f53d02b5013d00,0x40007fffc000000040004000420042e0401040180008401c0008400800004006⟩) rfl
def r3675 := N r3674
def r3676 := N (REN r3673 r3137)
set_option maxRecDepth 8192 in
def r3677 := fixed (REN (N (REN (N (REN (N (REN r3493 (SW r3350))) (E (REN r2617 (E (REN r3212 (E (REN (SW (RES (SW (RES r2650 (E (RES r1894 r2419)))) r2617)) r3210)))))))) r1)) (E (REN r2793 (E (REN (N (REN r3534 r3347)) (E (REN r2771 r3320))))))) (.lose ⟨0x200003fffb7ffa83fbdff994fbc0fbe0fbf033fc3bbc23fc23fc23be23fb22ae,0xc3fffc000400040004000420042a0411040c0400040204020002040100000400⟩) rfl
set_option maxRecDepth 8192 in
def r3678 := fixed (E (RN (N (RENS (N (REN (N (REN (N (REN (N (REN (N (REN (E (RENS r26 (N (RES r3102 r1744)) r25)) r1420)) r3179)) r3669)) r2352)) r2310)) (SW (RNS (SW (RN (N (REN r2024 (N (REN (N (REN (E (RENS r611 (N (RES (E (RES (SW (RES r3103 r891)) (E (RES r3103 r932)))) r122)) r610)) r1763)) r1760)))))) r2034)) r2445)))) (.win ⟨0xbff03fa03ffc3ffc3fff80003dffb53faf7fb57ca5bfbc1fbe0d3d47b7f43f42,0x4001400440004000c0003fffc000000040004000420042e0415040984008401c⟩) rfl
def r3679 := REN r3 r3678
set_option maxRecDepth 8192 in
def r3680 := fixed (N (RENS (N (REN (N (REN (E r2942) r3232)) r323)) (E (REN (N (REN (E r2940) r3232)) r3349)) r3638)) (.win ⟨0x443c441f443d04351400003fff92af3fff940029079c043f04150433e43f4426,0x20418000a040b040a03eaac00000004000000042000180400000284000401840⟩) rfl
set_option maxRecDepth 8192 in
def r3681 := fixed (E (RES (SW (RES r3552 r2)) (E (RES (SW (RES r3433 r2)) r3551)))) (.win ⟨0x4230413040b0400040084008400840004000400040004000000050004800442,0x80008004800000010001400040000000000008000700000000020000⟩) rfl
def r3682 := E (RES r943 r3681)
set_option maxRecDepth 8192 in
def r3683 := fixed (RE (E (RENS r943 r944 r3681))) (.lose ⟨0x8a408660826083608000801080108010800080008000800080000000a280924,0x8000000100410019000000020002800080000000000010000e2800010000⟩) rfl
def r3684 := SW r3683
set_option maxRecDepth 8192 in
def r3685 := fixed (SW (RN (N (RENS r1756 (SW (RNS (SW r3555) r3)) (N (RNS (SW (RNS r3443 r3)) (N r3555))))))) (.win ⟨0x60008400000000000003fff80002000100008000400020001003fe000002f800,0x401380042000000000c00000004000000000000000000000204000001040000⟩) rfl
set_option maxRecDepth 8192 in
def r3686 := fixed (SW (RN (N (RENS r1756 (SW (RNS (SW r3557) r3)) (N (RNS (SW (RNS r3450 r3)) (N r3557))))))) (.win ⟨0x60008600020000000003fff80002000100008000400024001003fe000002f800,0x201380045000100000c00000004000000000000040008000204000003040000⟩) rfl
def r3687 := E (RE (N (RE (N (RE (N (REN (N (REN (E (RENS r2832 r2932 r2905)) r3435)) r3634)))))))
set_option maxRecDepth 8192 in
def r3688 := fixed (REN (N (REN (E (RENS (SW (RES r2733 (E (RES (N (RE (N (REN r1802 r1915)))) r2622)))) (E (REN r1695 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1794 (N (RNS r386 (N (RNS (SW (RNS r1342 r38)) (N (RNS r488 (N (RNS r1196 (N (RNS r1218 r2701)))))))))))))))) r960)))) r1045)))))))))) r2905)) r3438)) r3634) (.lose ⟨0x24fe16de8cabfe0000fffe5afcfffe4504a556307cfc1ed414ffb2f510fb1ef8,0xc1008000010000d7ff000000010000000108000681000100a10041006100a000⟩) rfl
def r3689 := SW (RN (N (REN r3629 r3538)))
def r3690 := E (RES r3550 (E (RE r3632)))
set_option maxRecDepth 8192 in
def r3691 := fixed (RE (E (RES (SW (RES r3549 r147)) r3643))) (.lose ⟨0x486044404248414840084000400040004000400040004000400040000000504,0x800080000000000b00004000000000000000000000000000080007050000⟩) rfl
def r3692 := RE (E (RES r3610 (E r3609)))
def r3693 := N r3692
set_option maxRecDepth 8192 in
def r3694 := fixed (REN (N (REN (E (RENS r26 r2918 r25)) (SW (RN (N (REN (N (REN (N (REN (N (REN (E (RENS r3428 r3384 r60)) r2347)) (E (REN (E (RENS r121 (E (REN r3263 (E (REN r3237 (E (REN r124 (E (REN (N r2985) (E r2985))))))))) r60)) r2492)))) (N (RENS r2000 r2001 (N r3577))))) r2433)))))) (E (REN (SW (RE (E (RENS r1 r3 r3)))) r3537))) (.lose ⟨0x7fc87fe07ff000007f7f7fff7fff7fff5bff79ef7c3f7e1f7fcf7f8c7f9b7f8a,0x8031801480007fff80000000800080008400860082c081e08010807080608040⟩) rfl
def r3695 := SW (RNS (SW r3587) (N r3587))
set_option maxRecDepth 8192 in
def r3696 := fixed (RE (E (RES (SW (RES (SW r3511) (E r3511))) r3643))) (.lose ⟨0x484044404278414040004000400040004000400040004000400040000000504,0x800080000000400a00000000000000000000000000000000080007050000⟩) rfl
set_option maxRecDepth 8192 in
def r3697 := fixed (SW (RNS (SW (RNS (N (RENS r1287 r1288 (SW (RENS r2280 (N (RENS (N (REN r1288 r3464)) (E (REN r1 r3464)) r1008)) r2281)))) (SW (RENS r1854 r3570 r1853)))) r2455)) (.win ⟨0xa100fd0019001d001100110011001101110091005000014aa92bf51aa90afd08,0x20500000200000002000000000100020000020001caa8000000000002000010⟩) rfl
set_option maxRecDepth 8192 in
def r3698 := fixed (REN (N (REN (N (REN (N (REN r3493 r3386)) r23)) (E (REN r3597 (E (REN r2771 (E (REN r3212 (E (REN (SW (RES (SW (RES r2650 (SW (RENS r2417 r1 r2)))) r2771)) r3315)))))))))) (E (REN (SW (RE (E (REN r2415 (E (REN (N (REN r2348 r608)) r2452)))))) (E (REN r3597 (E (REN r2771 (E (REN r3212 (E (REN r2848 r3315))))))))))) (.lose ⟨0x200003fffb7ffa83fbdff994fbc0fbe0fbf033fc3bb823fe23f823bf23fe22ae,0x43fffc000400040004000420042a0411040c0400040204000001040000008400⟩) rfl
def r3699 := N (RNS r126 (N (RN (N (REN r3629 (E r3628))))))
set_option maxRecDepth 8192 in
def r3700 := fixed (REN r3632 r3633) (.lose ⟨0x400040004000400040004000000050004800440042004100408040404020400,0x800000000000000008000700000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3701 := fixed (REN r3634 r3635) (.lose ⟨0x1fffc00010000800040002000100008000400020000,0x800000000000000006000000020000000000000000000000000000000000⟩) rfl
def r3702 := N r3700
def r3703 := E r3700
def r3704 := N r3701
def r3705 := E r3701
def r3706 := RE r3703
def r3707 := RN r3705
def r3708 := RN r3704
def r3709 := SW r3706
def r3710 := E (RN r3703)
def r3711 := SW r3708
set_option maxRecDepth 8192 in
def r3712 := fixed (RNS r3638 (N r3636)) (.lose ⟨0x8000000000000000007fff000040002000100008000400020001000080000000,0x400000000000018000000080000000000000000000000000000000004002⟩) rfl
def r3713 := E (RE (N (RE r3702)))
set_option maxRecDepth 8192 in
def r3714 := fixed (SW (RN (N (RE r3705)))) (.win ⟨0x80000000000003fff8000200010000800040002000100008000400028000,0x40010000400000000c0000000400000000000000000000000000000080000000⟩) rfl
def r3715 := SW r3712
def r3716 := SW (RES r3709 r2)
def r3717 := SW (RNS r3714 r3)
def r3718 := REN (N r3641) (E r3641)
def r3719 := REN r3649 (E r3648)
def r3720 := N r3719
set_option maxRecDepth 8192 in
def r3721 := fixed (REN (N r3651) (E r3651)) (.lose ⟨0x8a808680828082008000800080008000800080008000800080000000a2a0928,0x8000000000540010000000000000000000000000000010000e2a00000000⟩) rfl
def r3722 := REN (N r3652) (E r3652)
set_option maxRecDepth 8192 in
def r3723 := fixed (SW (RN (N (RENS r1756 (SW (RNS (SW (RNS (SW (RNS r3437 r14)) r3554)) r3)) (N (RNS (SW (RNS (SW r3553) r3)) (N (RNS r3440 r3554)))))))) (.win ⟨0x70008000000000000003fff80002000100008000400024001003fe000002f800,0x401380040000000000c00000004000000000000040008000204000003040000⟩) rfl
def r3724 := REN (N r3655) (E r3655)
def r3725 := REN (N r3656) (E r3656)
set_option maxRecDepth 8192 in
def r3726 := fixed (REN r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS r1677 (N r1676))) (SW (RENS (SW (RS (SW (RENS r1 r3715 r3)))) r608 r609)))) r1244))))))) (.lose ⟨0x200438042004000400000007fff000040002000100008007e8002007fc02a804,0x400800044001008000200180000000800000000000028081000040800000608⟩) rfl
set_option maxRecDepth 8192 in
def r3727 := fixed (RN (N (RNS (SW (RN (N (REN r2132 (E (REN (N (REN (E (RENS r1836 r1837 r26)) r3654)) (E (REN r124 r3654)))))))) (N (RN (E r2473)))))) (.lose ⟨0x200020002000200020000000295035682b54254a200f2006a0032001a0002000,0x80000000000040003950400000000000000002b000080004400200004002⟩) rfl
set_option maxRecDepth 8192 in
def r3728 := fixed (REN (N (REN (N (REN (N (REN (N (REN (N (REN r3243 r3289)) r929)) (E (REN (N (REN (N (REN (N (REN r3012 (E (RN (N (RNS r2859 (SW (RNS r2288 (E (RS (SW (RN (N (RS (SW (RES r608 (E (RS r1001)))))))))))))))))) r3136)) r3289)) (N (RENS r3248 r3251 r608)))))) r3456)) r977)) (E (REN (N (REN (E r3394) r3456)) (N (RENS r3545 r3546 r646))))) (.lose ⟨0x9b40957080001fffdfdd9fffccc41407cf009fa08bd09ffc8ae495609b3c9de,0x2001820011fff6000200020000010216800a0204000042000000220020000200⟩) rfl
def r3729 := SW (RES r3662 r3663)
set_option maxRecDepth 8192 in
def r3730 := fixed (REN (N (REN (N (REN (N (REN (N (REN (N (RE (E (RES r2961 r1444)))) (E (RE (SW (RE r1444)))))) (N (RES (E (RES r1446 (E (RES (SW (RES r1145 r2)) (E r1443))))) r930)))) (E (REN r1506 (N (RES (E (RES r1446 (E (RES r1444 r1506)))) r930)))))) r2695)) (E (REN (SW (RE (SW (RES (SW (RES r3550 r2)) r3690)))) r2695))) (.lose ⟨0x4e2a4b2f4e0a0f080e080fc00fc00f400f4000000eafef3d8bfbee6c4b2a6e3a,0x104190409080b001105410041000100010000faab000000010001000100010c0⟩) rfl
def r3731 := E (REN (N (REN (E (RENS r3543 r3544 r1)) r3579)) (E (REN r26 r3586)))
set_option maxRecDepth 8192 in
def r3732 := fixed (RNS (SW (RN (N (REN (N (REN (E (RENS r23 (E (REN (N (REN r3428 r3385)) (E (REN r3428 (E (REN r3263 (E (REN r3237 (E (REN r124 (E (REN (N (RE (E (RES r2860 (E (RES (SW (RES r2388 (N (RS (N (RS (SW (RENS r1 r102 r3)))))))) r2575)))))) (E (RE (E (RES r2860 (E (RES (SW (RES r2388 (N (RS (SW (RNS (SW (RNS r102 r3)) (N (RNS r26 (N r79))))))))) r2575)))))))))))))))))) r25)) r3574)) r2433)))) (N (RN (N (REN (N (REN (E (RENS r26 (N (RENS (E (RENS r3428 r3384 r65)) r2514 r2653)) r25)) r3574)) r2433))))) (.lose ⟨0xbfc03f403ff03d7800003abfbdffaf9f39dfadffb8dfba1ebd07bbc6bd443a80,0x40004010400840003ebdc0000000400040004200430040604040400840284022⟩) rfl
set_option maxRecDepth 8192 in
def r3733 := fixed (RENS (N (REN (E (RENS (SW (RES (SW (RES r3327 r1983)) (E (RES r3327 r2204)))) r3297 r2615)) r3347)) (E (REN r2771 (E (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 (E (REN r873 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW (RENS r12 (SW (RNS (SW r2721) (SW (RENS r2096 r1945 (E (RS (SW (RENS r2295 r1685 r1700)))))))) r28)))) r3)))))) r327)) r614)) (N (RNS r2864 r614)))))))))))))) (E r3599))))) (SW (REN (E (REN (N (REN (N (REN r3380 (E (REN r2432 (E (REN r2259 (N (RENS (N (REN (N (REN r3236 r988)) r3310)) r323 r324)))))))) r1)) (E (REN r2417 (N (REN (E r3525) r3347)))))) (SW (RN (SW (RN (SW (RN (SW (RN (N (RENS r327 r328 (N (RN (N (REN (N (REN r3412 r2445)) (E (REN r3412 (E r3411)))))))))))))))))))) (.lose ⟨0x3eff7efffe0000fffefffefffefffef7fef07ef83efc1eff6eff3eff3eff3efe,0xc100010001ffff000100010001000108010b8104410361008100c100c100c100⟩) rfl
def r3734 := RE (E (RES r3684 (E r3683)))
def r3735 := N r3734
set_option maxRecDepth 8192 in
def r3736 := fixed (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r3685 r3)) (N (RNS r3685 r1972)))))) r2193)))) (.win ⟨0xa8000000fffe0000800040002000100008000400ff800000be005800e1004,0x881000054030000000100000000000000000000008100000041000001010e000⟩) rfl
set_option maxRecDepth 8192 in
def r3737 := fixed (N (REN (N (REN r3676 (E (REN r3672 (E (REN r611 (E (REN r3403 (E (REN r634 (E (REN r2950 (E (REN (SW (RES r3154 r634)) r1420)))))))))))))) r2443)) (.win ⟨0x7a086a007a006ff800007bff6a7f5ebb6af94b7f783f781e780f6f8a78096fc8,0x80300004800880007fbf8000000080008000840085c080208090000080400000⟩) rfl
def r3738 := RN r3737
set_option maxRecDepth 8192 in
def r3739 := fixed (RENS (SW r2258) (SW (RN (N (REN (N (REN (N (REN (E (RENS r3458 r3607 r1)) (N (RES (E (RES (SW (RES r3460 r2)) (E (RES r3460 (E r3459))))) r24)))) (E (REN r26 (N (RES (E (RES r3468 (E (RES r3467 r26)))) r24)))))) (N (REN (N (REN (N (RE (E (RES (SW r3563) r124)))) r610)) r626)))))) (E r2258)) (.lose ⟨0xa00120012001200120212011200920050000296fa53f233aa13b21a2a0002000,0x4000000000200040000000004000396a8000000040000000420400d04000⟩) rfl
def r3740 := N (REN (N r3691) (E r3691))
set_option maxRecDepth 8192 in
def r3741 := fixed (E (REN r2607 (N (RENS r2717 (SW (RNS r3640 r3)) (N (RNS r3640 (N r3639))))))) (.win ⟨0xfffe00008000400020001000fc005400ff809500ff80e400eb80fd00aa,0x80550300000001000000000000040100000081000000c1000000410000004100⟩) rfl
set_option maxRecDepth 8192 in
def r3742 := fixed (N (RNS r3695 (N (RNS (SW r3598) (N r3598))))) (.win ⟨0x280024002200210020802040202020001fe00,0x100000000000000000000028000000000000000000000000004000401020000⟩) rfl
set_option maxRecDepth 8192 in
def r3743 := fixed (REN (N (REN (N (REN (E (RENS r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r776 r123)) (N (RNS r776 (N (RNS r307 r456)))))) r679)) r1244)))))) r2125)) r3081)) r3715)) (E (REN (N (REN (N (REN (N (REN (E (RNS (N (RNS (SW (RNS (SW (RNS r1089 r1166)) r3)) (N (RNS (SW (RNS (SW r1164) r1166)) r929)))) r931)) r929)) r3077)) r3081)) r3680))) (.lose ⟨0x887e087e2800007fff255e7fff2800520f38087e082a087fc87e885e887b887e,0x4081e081407f5580000000800000008400030080000050800080308040804080⟩) rfl
def r3744 := N (REN (N r3696) (E r3696))
set_option maxRecDepth 8192 in
def r3745 := fixed (RNS (SW (RNS (N (RENS r1551 r1552 (SW r3739))) (E (RES (SW (RES (SW (RES (E (RNS r8 (E (RS (SW (RENS (SW (RES (SW (RE (E (REN (N (REN r3573 r24)) r27)))) r328)) r695 r696)))))) (N (RNS r2464 r2449)))) (E (RES r29 (SW (RENS r980 r2449 r979)))))) (SW (RENS r1580 r2445 r1579)))))) (N (RNS r2542 (N (RNS (SW (RNS r2019 (E (RS r2045)))) r3481))))) (.lose ⟨0xf78ab601e502f4c237e6262af525a6a2a00007fff6a7e56776a7e535f781c400,0x8100844084400240808080008000800077d58000000080000000840081a084a⟩) rfl
set_option maxRecDepth 8192 in
def r3746 := fixed (REN r3702 r3703) (.lose ⟨0x800080008000800080000000a00090008800840082008100808080408020800,0x80000000000010000e000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3747 := fixed (REN r3704 r3705) (.lose ⟨0x3fff8000200010000800040002000100008000400020000,0x8000000000000c0000000400000000000000000000000000000000000000⟩) rfl
def r3748 := N r3746
def r3749 := E r3746
def r3750 := N r3747
def r3751 := E r3747
def r3752 := E (RN r3749)
set_option maxRecDepth 8192 in
def r3753 := fixed (RNS r3715 (N r3712)) (.lose ⟨0xc000000000000000003fff800020001000080004000200010000800040000000,0x20000000000000c000000040000000000000000000000000000000002002⟩) rfl
def r3754 := SW (RES (SW (RE (E (RN r3702)))) r3713)
def r3755 := N r3753
def r3756 := SW r3753
def r3757 := SW (RN r3756)
def r3758 := SW (RENS (SW (RS r3756)) r608 r609)
set_option maxRecDepth 8192 in
def r3759 := fixed (E (REN r3720 (E r3719))) (.win ⟨0x3fff80002000100008000400020001000080004000200010000800040002,0x1c00000004000000000000200010000800000000000000000000000000000⟩) rfl
def r3760 := SW (RE r3759)
def r3761 := SW (RE r3760)
def r3762 := SW (RE (SW (RE (SW (RE (SW (RE r3761)))))))
def r3763 := REN (N r3721) (E r3721)
def r3764 := REN (N r3722) (E r3722)
set_option maxRecDepth 8192 in
def r3765 := fixed (REN (N (REN r1802 (N (RENS (E (RNS (N (RNS (SW (RNS r1492 r3)) (N (RNS r1492 r929)))) r931)) r929 r930)))) (E (REN r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r1048 (N (RNS r359 r718)))) r1367)) r3758)) r1244))))))))) (.lose ⟨0x7008100810080000000fffe4000a000500020001000fc005400ff80d100b1008,0x800088002010080c003000000010000000008000401000000810000004100800⟩) rfl
set_option maxRecDepth 8192 in
def r3766 := fixed (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (SW (RE (E (REN (N r3725) (E r3725))))))))))))))))))))))))) (.win ⟨0x800840082008100808080408020801080088004800280003ffc000020001000,0x8000000040004000400040004000400040004000400040054000000240000000⟩) rfl
def r3767 := REN (N r3726) (E r3726)
set_option maxRecDepth 8192 in
def r3768 := fixed (N (RNS (SW (RNS (SW (RN (N (REN r126 r2443)))) r612)) (SW (REN (SW (RE (E (REN (N r3718) (E r3718))))) r612)))) (.win ⟨0x2400140001fffc0901088088404820201010080844042002140108009c004,0x2000000020a0e000000020000000010000400004000800002010000820060000⟩) rfl
set_option maxRecDepth 8192 in
def r3769 := fixed (E (RN (N (RNS (SW (RNS (SW (RNS r3697 (SW (RENS (E (RNS r3 r2970)) r2687 r2652)))) (N (RNS r3697 r3017)))) (N (RNS r3335 (N (RNS (SW (RNS (SW (RNS (N (RENS r1287 r1288 (SW (RENS r2280 (N (RENS (N (REN r1288 (N (RES r3370 r122)))) r1009 r1008)) r2281)))) (SW (RENS r1854 r3299 r1853)))) r2455)) r3017)))))))) (.win ⟨0xbe8028803e8028802c80aa8048802e0000a55e95fa8d54857e865c83fe810c82,0x1010000004100c0014000010000e557000000010001000008010400000104⟩) rfl
set_option maxRecDepth 8192 in
def r3770 := fixed (E (RN r3769)) (.win ⟨0x51007d0051005901550091005c00014abd2bf51aa90afd0cb907fd0219057d02,0x2010000820180028000020001caae0000000200020000100208000002080004⟩) rfl
set_option maxRecDepth 8192 in
def r3771 := fixed (REN (N (REN (N (REN (N (REN (N (REN (N (RE (E (RES r2961 r1631)))) (E (RE (SW (RE r1631)))))) (N (RES (E (RES (SW (RES r1631 r2)) (E (RES (SW (RES r1426 r2)) (E r1627))))) r930)))) (E (REN r1506 (N (RES (E (RES (SW (RES r3290 r2)) (E (RES r3290 r1506)))) r930)))))) r3306)) (E (REN (SW (RES (SW (RES (SW (RES r3550 r122)) r3690)) r3716)) r3306))) (.lose ⟨0x4e0a0b0fce0a8f080e080fc00fc00f400f4000000eafef3d8bfbef6c4b2a6e3a,0x9000f00010803001505010041000100010000faab000000010001000108010c0⟩) rfl
set_option maxRecDepth 8192 in
def r3772 := fixed (N (RE (E (RENS r3704 r3705 (SW (RES (SW (RE (E (REN (E r3241) (N (RE (E (RENS (E (RENS r2965 r2565 r3097)) (E (REN r3130 (E (REN (SW (RES (SW (RES r2965 r3097)) r3207)) r3196)))) r3201)))))))) (E (RE (N (RE (N (RE (E (RENS r3209 (E (REN r3130 (E (REN r3313 r3196)))) r3201)))))))))))))) (.win ⟨0x2bfb0d5500000fffedf7aa07ef5fe652ef806f84ebfa2da82ffe2d682eed2d7c,0xd00010000eaff00010001000100010ac102c1029100010011000000110000000⟩) rfl
set_option maxRecDepth 8192 in
def r3773 := fixed (REN (N (REN (N (REN (E (RENS (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r3686 r3)) (N (RNS r3686 r1972)))))) r2193)))) r2197)) (N (RENS r2532 r3450 r3451)) r2609)) r23)) (E (REN r2610 (N (RENS (E (RENS (E (RENS r1802 r1922 (E (RES r2017 (SW (RENS r1997 r23 r24)))))) r2932 (E (RES r2720 r2610)))) r3435 r1)))))) (N (RE (N (REN (N (REN r3020 r3435)) r3634))))) (.lose ⟨0x1fffcb401fe00880140006001fa00a801ff01aa017c01fa01f701ff0154,0x81aa86000000020000010204000a020400010200000182010001020000008200⟩) rfl
set_option maxRecDepth 8192 in
def r3774 := fixed (SW (RE (E r3773))) (.win ⟨0x2aa800003fff96803fc0110028000c003f4015003fe035402f803f403ee03fe,0x840003554c000000040000020408001404080002040000030402000204000000⟩) rfl
set_option maxRecDepth 8192 in
def r3775 := fixed (E (RENS (SW (RES (SW (RE (E (REN (E (RN (N (RNS (SW (RNS r3723 r3)) (N (RNS r3723 r1972)))))) r2193)))) r2197)) (N (RENS r2532 r3440 r3554)) r2609)) (.win ⟨0x3e002a8000003fff800020001000080004003f4015003fe025002f803f003a,0x80008040001540c0000000400000000000014040800020400000304000004040⟩) rfl
def r3776 := N (REN r3775 r1)
set_option maxRecDepth 8192 in
def r3777 := fixed (REN r3740 (E (REN r326 (E (RE (E (RES r3644 r3643))))))) (.lose ⟨0x10921052100210001000100010001000100010001000100000001414121a1112,0x8000002c0001000000000000000000000000000020001c14000000000000⟩) rfl
def r3778 := N r3777
def r3779 := N (REN r3778 r1275)
def r3780 := E r3777
set_option maxRecDepth 8192 in
def r3781 := fixed (E (RENS (SW (RES r3736 r2)) (N (RENS (E (RENS r1802 (E (REN r1744 (E (RN (N (RNS (SW r1491) r1244)))))) r2124)) r3443 r3442)) (E (RES r3736 r2407)))) (.win ⟨0x403f002a0000003fff800020001000080004003f0005003fe015002f803f003a,0x80002040801500c0000000400000000000010040000020400000104000004040⟩) rfl
set_option maxRecDepth 8192 in
def r3782 := fixed (RNS (SW (RN (N (REN (E (REN (N (REN (N (REN r3455 (SW (RNS r2997 (N r3115))))) (E (REN r3455 (N (RENS r2980 (SW (RNS (SW (RNS r2845 r123)) (N (RNS r2399 (SW (REN r25 r2875)))))) r2997)))))) (E (REN (N (REN r3455 (SW (RN r3116)))) (E (REN r3455 (N (RENS r2980 r3143 r3116)))))))) r3053)))) (N (RN (N (REN (N (REN (E (RENS (N (REN r3455 (SW (RN r2996)))) (E (REN r3455 (N (RENS r2980 r3143 r2996)))) (SW (RE r3749)))) (E (REN (N (REN (N r3147) (E r3147))) (N (RENS r2594 r2595 r2879)))))) r3053))))) (.lose ⟨0xbf003f003d003d0000003abfbcf72faab9b52dffb8e738afacb738aabca53820,0x40104000400040003eaac0000000400040004200420040004000420041004142⟩) rfl
def r3783 := N (RNS r3714 (N (RN r3751)))
def r3784 := N (RNS (SW (RNS r3715 r3)) r3755)
set_option maxRecDepth 8192 in
def r3785 := fixed (RNS (SW (RNS (SW (RNS (SW (RN (N (REN r3618 (E (REN r3531 (E (REN r195 r3526)))))))) (N (RN (N (REN r3618 (E (REN r26 r3528)))))))) r3)) (N (RNS r126 (N (RNS (SW (RN (N (REN r3624 (E r3621))))) (N (RN (N (REN r3624 (E (REN r182 r3528))))))))))) (.lose ⟨0xedfe80000f6fedafcbbfed7b492fef294f05ef020df9ef008df6cf42ed414f40,0x10011febf000000010001000108010c01018101c1002101e1008100c00001002⟩) rfl
set_option maxRecDepth 8192 in
def r3786 := fixed (RES (SW (RES (SW (RE (E (REN (E (REN (N (REN r3074 (SW (RN (SW (RN r3454)))))) (E (REN r3074 (N r3417))))) r3649)))) r3650)) (SW (REN r3759 r27))) (.lose ⟨0x54bb129540001fffdfd69ffd480a9c7bca4a9f02d2901148dffe145013fc99c4,0x20001fffe000200020000000200001b020b40060200320002003a0010000⟩) rfl
set_option maxRecDepth 8192 in
def r3787 := fixed (RES (SW (RES (E r3733) (SW (REN (E r3677) (SW (RN (SW (RN (N (RENS r327 r328 (N (RN (N (REN (N (REN r3416 r2445)) (E (REN r3416 (E r3415))))))))))))))))) (E (RES (N (RE (E (RENS r2771 (E (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 (E r3127))))))) (E r3671))) r2772)))) (SW (REN (E r3498) (SW (RN (SW (RN (N (RENS r327 r328 (N (RN (N (REN (N (REN (N r3522) r2445)) (E (REN (SW (RE (E (RENS r26 r28 r25)))) (E r3522)))))))))))))))))) (.lose ⟨0xfbfffbfffbfff80003fffbfffbfffbfffbdffbc1fbe0fbf07bfdbbfcfbfcfbfe,0x4000400040007fffc000400040004000420042e0411040d8402040304030400⟩) rfl
set_option maxRecDepth 8192 in
def r3788 := fixed (RNS (SW (RNS (SW (RN (N (REN (N (REN r3533 (E (REN r62 r3530)))) (E (REN r3533 (E (REN r195 r3530)))))))) (N (RN (N (REN r3620 (E (REN r26 r3529)))))))) (N (RNS (SW (RN (N (REN r3620 (E (REN r3532 (E (REN r195 r3527)))))))) (N (RN (N (REN r3620 r3623))))))) (.lose ⟨0xdbffc0001edfdb5f977fdaf6925fde529e0bde041bf3de011bed9e85da809e80,0x20003fd5600000002000200021002180203020382004203c2010201800022002⟩) rfl
set_option maxRecDepth 8192 in
def r3789 := fixed (RES (SW (RES (SW (RE (E (REN r3741 (N (REN (N (REN (N (REN (E (RENS r2366 (N (RENS (N (REN (N (REN r3132 r683)) (E (REN (E (RNS (N (RNS r2986 (N (RNS r2933 (N (RNS r3026 r521)))))) r1505)) (N (RENS r3025 r3026 r521)))))) r323 r324)) r2825)) r23)) r3489)) r3637)))))) r1558)) (E (RES (SW (RE (E (REN r3741 (N (REN (N r3499) r1)))))) (E (RE (E (REN (E (REN r2607 (N (RENS r2717 r121 r122)))) (N (RENS (N (REN (N (REN r3020 r23)) r3489)) r1 r2))))))))) (.lose ⟨0xa7f9f555a00007fff7f5e7fff2b02700f38087e8b6a187fca6a8e7fca738b75e,0x80008000fffd800080008000004085800290811000608000006080000030800⟩) rfl
set_option maxRecDepth 8192 in
def r3790 := fixed (REN r3748 r3749) (.lose ⟨0x1000100010001000000014001200110010801040102010101008100410021000,0x8000000020001c0000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3791 := fixed (REN r3750 r3751) (.lose ⟨0x7fff00004000200010000800040002000100008000400020000,0x800000001800000008000000000000000000000000000000000000000000⟩) rfl
def r3792 := E r3790
def r3793 := N r3791
def r3794 := N (RN (E (RN r3792)))
def r3795 := E (RE (N (RE r3793)))
set_option maxRecDepth 8192 in
def r3796 := fixed (SW (RN (N (REN r2001 (E (REN (N r3763) (E r3763))))))) (.win ⟨0x2000a0002000200020002000200020002000000028a824b422aa21a520a2a080,0x40410000400000000000000000000000400038a8000000000000000000000150⟩) rfl
set_option maxRecDepth 8192 in
def r3797 := fixed (SW (RE (E (REN (N (REN (N r3764) (E r3764))) r2004)))) (.win ⟨0x28000003fff800020001000080004003f0000003e001000280014000a0004,0x8000000140c00000004000000000000100400001804000010040000000000000⟩) rfl
def r3798 := SW (RNS r3796 r2016)
set_option maxRecDepth 8192 in
def r3799 := fixed (REN (N (REN (N (REN r1802 (N (RENS (E (RNS (N (RNS (SW (RNS r1529 r3)) (N (RNS r1529 r929)))) r931)) r929 r930)))) r3757)) (E (REN (N (REN r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS r1544 (SW (RENS r26 r608 r25)))) r1244)))))))) (E (REN r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS r1544 r3758)) r1244))))))))))) (.lose ⟨0x201020100000001fffc80014000a00040002001fa009801ff01b20172013e010,0x9000c0201018006000000020000000010000a020400010200000182010000000⟩) rfl
set_option maxRecDepth 8192 in
def r3800 := fixed (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES r3647 r24)) r3681)) r3682)))) (E (RE r3684)))) r1564)) (N (REN (N (RE (E (RES (E (RES (SW (RES (SW (RES r3647 r324)) r3681)) r3682)) r26)))) r325))) (.lose ⟨0x413041b04000400840084008400040004000400040000000516f492f453f4332,0x8009820800c800000010001400040000000000008000716f000000008000800c⟩) rfl
set_option maxRecDepth 8192 in
def r3801 := fixed (RNS (SW (RNS (SW (RN (N (REN r3693 (E r3692))))) (N (RN (N (REN r3693 r123)))))) (SW (REN r26 (N (REN (N (REN (N (REN (N (RE (E (RES (SW (RES (SW (RES r3558 r24)) r3605)) r3608)))) (E (RE r3610)))) r1564)) (N (REN (N (RE (E (RES (E (RES (SW (RES (SW (RES r3558 r324)) r3605)) r3608)) r26)))) r325))))))) (.lose ⟨0xd04c1068500a500250021000100010001000100010000000145bd24bd14fd0cc,0x200220820030200180042001000000000000000020001c5bc000000020002002⟩) rfl
set_option maxRecDepth 8192 in
def r3802 := fixed (E (REN r124 (N (RENS r1533 r1534 (N r3801))))) (.win ⟨0x500a500250021000100010001000100010000000145bd24bd14fd0cfd04c106a,0x31200180042001000000000000000020001c5bc00000002000200020002080⟩) rfl
set_option maxRecDepth 8192 in
def r3803 := fixed (SW (RES (E (RENS r2766 (N (REN (E (RENS r2739 r2932 r2854)) r3435)) r2765)) (SW (REN (E (REN (N (REN (N (REN r3775 (N (REN (E (RENS r2736 r2932 r2801)) r3435)))) r1)) (E (REN r3776 (E (REN r2766 (N (REN r3099 r3435)))))))) r716)))) (.win ⟨0x4ff82fb80abfe0000fffe5a00ff004400a0003000fd005400ffa0d410be08fc,0x81000000010000d5ff000000010000008102000501020000a1004000c1000000⟩) rfl
set_option maxRecDepth 8192 in
def r3804 := fixed (SW (RES (E (RENS r2766 (N (REN r3194 r3435)) r2765)) (SW (REN (E (REN (N (REN (N (REN r3775 (N (REN (E (RENS r2736 r3109 r2801)) r3435)))) r1)) (E (REN r3776 (E (REN r2766 (N (REN (E (RENS r2737 r3109 r2858)) r3435)))))))) r716)))) (.win ⟨0x4ffc6fba4abfe0000fffe4bfcfffe4004a4063004fd045404ffa4d414be0cfc,0xc1000000010000dfff000000010000000108000701020000a1004000c1000000⟩) rfl
set_option maxRecDepth 8192 in
def r3805 := fixed (REN (SW (RE (SW (RE r3762)))) (N (REN (N (REN (N (REN (E (RENS r3458 r3607 r1296)) (SW (RNS (SW (RN (N (RE r3612)))) (N (RN (E (RN r3612)))))))) (E (REN r1563 (N (RES (E (RES r3468 (E (RES r3467 r1563)))) r24)))))) (E (REN r1 (E (REN r3744 (N (RES (E (RES r3468 (E r3563))) r24))))))))) (.lose ⟨0x4201410140814041402140114009400500007fff4a7a467f627e534348004400,0x1008000800080008000800080008000f2d78000000080000000840c05a08200⟩) rfl
set_option maxRecDepth 8192 in
def r3806 := fixed (RNS (SW (RN (N (REN (N (REN (N (RE (E (RES (SW r3560) (E r3560))))) (E (RE (SW (RE r3653)))))) (N (RE (E (RES (SW (RES r3653 r2)) (E (RES r3653 (E (RE r3744)))))))))))) (N (RN (E (RN (E (REN r3744 (N (RES r3611 r24))))))))) (.lose ⟨0xa0002000200020002000200020002000200020000000296ba53f233ea13d21a0,0xd0400000000000000000000000000000004000396a80000000400000024206⟩) rfl
set_option maxRecDepth 8192 in
def r3807 := fixed (SW (RN (N (REN r3792 (E (REN (N (REN (E (RENS r124 r3633 r123)) (SW (RN (SW (RN r3053)))))) (E (REN (SW (RES (SW (RE (E (REN r1 r3702)))) r3713)) (N (RENS (E (RENS r611 (N (RENS r2980 (SW (RNS r3016 r3)) (N (RNS r3016 (SW (RNS r2879 (N (RN (E (RN (E (RN r2595)))))))))))) r610)) r2995 r3046)))))))))) (.win ⟨0x3f00bd003d0000003abfbcf72faab9b52cafb8e538abacb8b8abbcaf382abf08,0x4005400040003eaac00000004000400040004200400040004200410041404014⟩) rfl
set_option maxRecDepth 8192 in
def r3808 := fixed (RENS (SW (RE (E r3698))) (SW (RNS (N (RENS r125 r126 (N (RNS (SW r3738) (N r3738))))) (N (RNS (SW (RN (N (REN r328 (E (REN (N (REN (E (RNS r3 r26)) r2448)) (E (REN r124 (N (RENS r3673 r3137 r2445)))))))))) r933)))) (N (RNS (SW (RNS (SW (RN (N (REN r328 r3737)))) r3)) (N (RNS (SW (RN (N (REN r328 (N (REN (N (REN r3676 (E (REN r3672 (E (REN r932 (E (REN r3403 (E (REN r945 (E (REN r2950 (E (REN (SW (RES r3154 r945)) r1420)))))))))))))) r2443)))))) r933))))) (.lose ⟨0xefffc0000fffedffebdfef7fef7fef07ef83efc1eff5efe3eff9cfe1effdcff8,0x10001ffff000100010001000108010b8104410361008100c1000100610021000⟩) rfl
set_option maxRecDepth 8192 in
def r3809 := fixed (SW (RNS (N (RENS r3632 r3633 r3226)) (N (RNS (SW (RNS (N (RENS r3703 r2915 r3057)) (N r3595))) (SW (RENS r649 (SW (RN (N (REN r3752 (E (REN (N (REN (E (RENS r1 r3633 r1)) r2902)) (E (REN r26 (N (RENS (E (RENS r124 r3321 r123)) r2824 r2892)))))))))) (N (RN (E (RN r3752)))))))))) (.win ⟨0xf3e0fbf21bfffbfffbf4500003abfbff73fafb9f53cafbcf53cafbcbdb8afbc2,0x413040404000400040007faac00040004000400040004300420042004300424⟩) rfl
set_option maxRecDepth 8192 in
def r3810 := fixed (RES (E (RENS (SW r2822) r3261 (E r2822))) (E (RES (SW r3502) (SW (RENS (SW (RE (E r3496))) (SW (RNS (SW r3788) (N (RNS r126 (N (RNS (SW (RN (N (REN (N r3622) r3623)))) (N (RN (E (REN r126 (E (REN (N (REN r13 (N (RNS (SW (RNS r2631 r25)) r2780)))) (E (REN r26 r2918)))))))))))))) (N r3785)))))) (.lose ⟨0xf9fd7dffa9fd7dfffc0001fffdfff9fffdef6d65fde52df0bdf869ff3dfc39fe,0x20002000200020003fffe0002000200020002100218020b020782004203c200⟩) rfl
set_option maxRecDepth 8192 in
def r3811 := fixed (N (RENS r1533 r1534 (N (RNS (SW (RNS (SW (RN (N (REN r3735 (E r3734))))) (N (RN (N (REN r3735 r123)))))) (SW (REN r26 (N r3800))))))) (.win ⟨0x83628002801280108010800080008000800080000000a2de925e8a7e867e826,0x10410019100040021002800080000000000010000e2de0000000100010001000⟩) rfl
def r3812 := REN (N r3790) r3792
def r3813 := REN r3793 (E r3791)
def r3814 := E r3812
def r3815 := N (RN r3814)
set_option maxRecDepth 8192 in
def r3816 := fixed (N (RNS (SW (RNS (SW (RNS (SW (RNS r3715 r14)) r3755)) r3)) (N (RNS (SW (RNS r3756 r3)) r3784)))) (.win ⟨0xe000000000000007fff00004000200010000800040002000100008000001f800,0x400700000000018000000080000000000000000000000000000000004020000⟩) rfl
def r3817 := N (RENS r1755 r1756 r3816)
def r3818 := RES (SW (RES r3797 (E (RE (N (RE r2004)))))) (E (RES r3797 (E (RE r2225))))
set_option maxRecDepth 8192 in
def r3819 := fixed (SW (RNS r3798 (N (RNS r3796 r2227)))) (.win ⟨0x4800e800080008000800080008000800080000000a2a092d08aa88694828a820,0x1011000010000000000000000000000010000e2a000000000000000000000054⟩) rfl
def r3820 := RNS r3819 (SW (RENS r1820 r2436 r1819))
set_option maxRecDepth 8192 in
def r3821 := fixed (RENS (SW (RE (E (REN (E (REN r2415 (E (REN r2651 (E r3397))))) (N (RE (N (REN (N (REN (N (REN (N (REN (N (REN r3214 r3272)) r121)) r3395)) r3264)) r3345)))))))) (SW (RNS (SW (RNS (SW (RNS r3689 (N (RN (N (REN r3629 (E (REN r26 r3537)))))))) r3699)) (N (RNS (SW (RNS (SW (RN (N (REN (N (REN (E (RENS r190 r2918 r28)) r3537)) r3538)))) r3)) (N (RNS r126 (N (RN (N r3694))))))))) (N (RNS (E (RN (N (RS (N (RNS r2918 (N (RNS (SW r3732) (N r3732))))))))) (N (RNS (SW (RNS r3689 r3)) r3699))))) (.lose ⟨0xf7ffb00007fff7fff7fff7fff5bff79ff7c3f7e1f7fcf7f8c7f9f7f8b7fde7fe,0x8000ffff80008000800080008400860082c081e080108070806080408020800⟩) rfl
set_option maxRecDepth 8192 in
def r3822 := fixed (RENS r27 r28 (SW (RENS (E (RENS r3446 r3447 (SW (RENS (SW (RE (E (REN (N (REN (E (RENS r2754 (E r3517) r2755)) (E r3590))) (E (REN (E (RENS r2754 (E r3535) r2755)) (E r3596))))))) (SW (RNS (SW r3674) r3675)) (N (RNS r3 r3675)))))) (SW (RNS r2788 (SW (REN r3760 (N (REN (N (REN (N (RN r2642)) r3678)) (E (REN r1 r3678)))))))) (N (RNS r3 (SW (REN r3760 (N (REN (N r3679) (E r3679)))))))))) (.lose ⟨0x3bff73ff7bfff3fffbfff80003fffb7ffaf7fbdffbdffbc1fbe0fbf47bff7bf4,0xc400040004000400040007fffc000400040004000420042e0415040984008400⟩) rfl
set_option maxRecDepth 8192 in
def r3823 := fixed (RENS (SW (RES r3585 (E (RES r3501 (SW (RENS r3189 (N (RNS r3 (N (RNS r2790 (N (RNS r3592 (N (RNS r126 (N (RN (N (REN (N (REN (E (RES (SW r21) r38)) r3591)) r2443)))))))))))) r3134)))))) r3191 (E (RES r3634 (E (RES r3803 (SW (RENS r3774 (N (RNS (SW (RNS r2922 (N (RNS r3592 (N (RNS r126 (N (RN (N (REN (N (REN r123 r3591)) r2443)))))))))) (N (RNS r3 (N (RNS r3592 (N (RNS r126 (N (RN (N (REN (N (REN r3483 r3591)) r2443)))))))))))) r3687))))))) (.lose ⟨0x3dfff9ff7dff8dffc95ffc0001fffdfffdfffdaefd487df0bdfa09fc1dff69fa,0xc200020002000200020001fffe000200020002010217820f4204420162008200⟩) rfl
set_option maxRecDepth 8192 in
def r3824 := fixed (RES (SW (RE (E (REN r2607 (N (REN (N (REN (N (REN (E (RENS r1802 (E (REN r1744 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS r746 r123)) (N (RNS r746 (N (RNS r307 r421)))))) r679)) r1244)))))) r2125)) r2948)) r3715)) (E (REN (N (REN (N r2953) r2948)) r3680)))))))) (E (RE (E (REN r2607 (E (REN (N (REN (N r3767) (E r3767))) (E r3799)))))))) (.lose ⟨0x21fda00001fffc9579fffca001483ce021fa20b821ff21fa21fa21fe21fe21fa,0x820001ffd6000000020000000210000e0204000142000201c201020102010200⟩) rfl
set_option maxRecDepth 8192 in
def r3825 := fixed (E r3824) (.win ⟨0x43fb400003fff92af3fff940029079c043f4417043fe43f443f443fc43fc43f6,0x40003ffac000000040000000420001c04080002840004038402040204020400⟩) rfl
set_option maxRecDepth 8192 in
def r3826 := fixed (RNS (SW (RNS (SW (RNS (SW (RN (N (REN (E (REN r3703 (N (RENS (N r3730) r2881 r3046)))) (N (REN (E (RENS r3716 (E r3771) (E (RES r3709 (E r3706))))) r2875)))))) (N (RN (E (RN (E (REN r3703 (E (REN (N (REN r3455 (SW (RN (SW (RNS (SW r3044) r3046)))))) (E (REN r3455 (N r3540))))))))))))) r1032)) (N (RNS r3710 (SW (REN r182 (N (REN (N (REN r3710 r3731)) (E (REN r1 r3731))))))))) (.lose ⟨0xefc08fcaafffefd2a0000eafef7dcffbef7d4b7bee3f4e2bef2fef0faf094f88,0x100e1014100010001febf000000010001000108010c010401040108010821056⟩) rfl
set_option maxRecDepth 8192 in
def r3827 := fixed (RNS r3819 (N (RNS r3798 (SW (REN r3762 r2433))))) (.lose ⟨0xe8400820281028082804280228012800a0000fffe92d08aa8c694a28a9204880,0x2010000000100010001000100010001e2a7000000010000000000000d41052⟩) rfl
set_option maxRecDepth 8192 in
def r3828 := fixed (REN (E (REN r2876 (N (RENS (E (RENS (SW (RES r2590 r2)) (E r3009) (E (RES r2590 (E (RE r2746)))))) (SW (RNS (SW (RNS (SW (RNS r3714 r14)) r3783)) r3)) (N (RNS (SW (RNS (SW (RNS r3714 (N (RN (E r3707))))) r3)) (N (RNS r3717 r3783)))))))) (N (RENS (N r3523) r3717 r3783))) (.lose ⟨0x80001fffdf9d9fffcc441407ce009f808e809ffc8aa09ffc9ee89d7c9ff8954,0xd1fff60002000200000102028008020000004200000062000000220000002200⟩) rfl
set_option maxRecDepth 8192 in
def r3829 := fixed (REN (E (REN (N (REN r2827 r1)) (E (REN r2827 (E (REN (N (REN (E (RENS r2042 r2047 r2758)) r3351)) (E (REN r2895 (N (RENS (N (REN (N r3399) (E (REN (SW (RE (E (RENS (N r1233) (E r1233) r1400)))) (N (RENS r3151 r327 r156)))))) r323 r324)))))))))) (SW (RN (SW (RN (SW (RN (SW (RN (N (REN (N (REN (N (RN (SW (RNS (SW (RN (N (REN (N (REN (N (REN (N (REN r3507 r2347)) r2493)) r3658)) r2433)))) (N (RN (N (REN (N (REN (N (REN (N (REN r3507 r3811)) r3802)) r3574)) r2433)))))))) r3626)) (E (REN r61 r3626))))))))))))) (.lose ⟨0xf00007fff7fff7fff7bff5b7f79ff7c3f7e1f7d0f7feb7d877f9b7f0b7ece7fe,0x7fff80008000800080008400860082c08120803080108058802080408020800⟩) rfl
set_option maxRecDepth 8192 in
def r3830 := fixed (RES (SW (RES r3022 (E (RES r2957 (E (RE (N (REN r2827 (E (REN (N (REN (E (RENS r2042 r2047 r2601)) (E (REN (N (REN r3223 r929)) (E (REN r3223 r3222)))))) (E (REN (SW (RES r2601 r2757)) (N (RENS (N r3329) r323 r324)))))))))))))) (E (RES r3022 (SW r3829)))) (.lose ⟨0x6dfdadff79fffc0001fffdfffdfffdeffd6dfde7fdf0fdf87df43dffadf61dfe,0x82000200020001fffe0002000200020002100218020b02048200c20042016200⟩) rfl
set_option maxRecDepth 8192 in
def r3831 := fixed (N (REN (N r3812) r3814)) (.win ⟨0x4000000050004800440042004100408040404020401040084004400240014000,0x8000700000000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3832 := fixed (E (REN (N r3813) (E r3813))) (.win ⟨0x3fff80002000100008000400020001000080004000200010000800040002,0x1c00000004000000000000000000000000000000000000000000000000000⟩) rfl
def r3833 := SW (RN r3831)
def r3834 := SW (RE r3832)
def r3835 := SW (RE r3834)
set_option maxRecDepth 8192 in
def r3836 := fixed (SW (RN (SW (RN r3833)))) (.win ⟨0x800e0000a000900088008400820081008080804080208010800880048002800,0x10010e0070000000000000000000000000000000000000000000000000000000⟩) rfl
def r3837 := SW (RE r3835)
set_option maxRecDepth 8192 in
def r3838 := fixed (SW (RN (SW (RN r3836)))) (.win ⟨0x200f80002800240022002100208020402020201020082004200220012000a00,0x40103807c000000000000000000000000000000000000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3839 := fixed (SW (RE (SW (RE r3837)))) (.win ⟨0x20801080088004800280003fff800020001000080004000200010000800040,0x800000004000400040004001c000000040000000000000000000000000000000⟩) rfl
def r3840 := SW (RN (SW (RN r3838)))
set_option maxRecDepth 8192 in
def r3841 := fixed (SW (RE (SW (RE r3839)))) (.win ⟨0x8080408020801080088004800280003fff8000200010000800040002000100,0x80000000400040004000400040004001c0000000400000000000000000000000⟩) rfl
set_option maxRecDepth 8192 in
def r3842 := fixed (SW (RN r3840)) (.win ⟨0x40ff0000500048004400420041004080404040204010400840044002400140,0x8100707f800000000000000000000000000000000000000000000000000000⟩) rfl
def r3843 := SW (RN r3842)
def r3844 := SW (RE (SW (RE r3841)))
def r3845 := SW (REN r3839 r2443)
def r3846 := RNS r2313 r3845
set_option maxRecDepth 8192 in
def r3847 := fixed (RES (SW r3818) (E r3818)) (.lose ⟨0x15000b00050000007fff000040002000100008007e0000007c002000500028,0x2818000000080000000000002008000030080000200810000⟩) rfl
def r3848 := SW (REN r3832 r2791)
def r3849 := SW (RES (SW (RES r2650 (E (RES r1894 (SW (REN r2415 r3842)))))) r2771)
set_option maxRecDepth 8192 in
def r3850 := fixed (RES (SW (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN r3627 r3649)))) r3650)) (E (RES (SW (RE (E (REN (N r3670) r3649)))) (E (RE r3720)))))) (SW (REN r3760 (N (REN (N r2632) r2634)))))) (E (RES r327 (SW (REN r3760 (N (RN r2634)))))))) (E (RES (SW (RES (SW r3786) (E r3786))) (SW (REN r3761 (N (RN (N (REN (N (REN (N (REN (N (REN (E (RN (E (REN r3335 (E (REN (N (REN r3155 (E (REN (N r2978) (E r2978))))) (E (REN r124 (N (RES (E (RES (SW (RES r2356 r2)) (E (RES r2356 r124)))) r1504)))))))))) r2237)) (E (REN r1 (N (RENS r1533 r1534 r2014)))))) (N (RENS r2000 r1785 r1786)))) r2433))))))))) (.lose ⟨0x9c73dffddddfdefbd7d5c0001fffdfdf9ffddceade7bde4bdf03df909ffcdffe,0x200020002000200020003fffe000200020002000200021b020b4206420032000⟩) rfl
set_option maxRecDepth 8192 in
def r3851 := fixed (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 (N (RENS (E (RNS (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW r3204))) r3)))))) r327)) r3)) (N (RNS r2864 r540)))) r1745)) r540 r539)))))))) (E (REN r3849 (E (REN r3183 (E (REN r1575 (N (RENS (E (RNS (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (N (RENS r90 r25 (SW r3311))) r3)))))) r327)) r3)) r2885)) r1745)) r556 (N (RNS r3152 r258))))))))))) (.lose ⟨0x4fbf0fba8dbfefafff80003fffb7ffaa7fbdffb9dfbc7fbe3fbf1fbfdfbf4fba,0x9040b04070400040007fffc00040004000400042004280414040e04020403040⟩) rfl
def r3852 := RNS r3482 r3845
set_option maxRecDepth 8192 in
def r3853 := fixed (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 (E (REN r894 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (SW (RNS (SW (RNS (SW r3230) (E (RES r3 (E (RS (SW (RNS (SW (RNS r2560 r2820)) r2803)))))))) (SW r3245))) r3)))))) r327)) r633)) r2889)))))))))))) (E (REN r3849 (E (REN r3183 (E (REN r1575 (E (REN r894 (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RN (N (RENS r28 r57 (SW (RENS r1 (SW (RNS (SW (RNS (SW r3140) (E (RES r3 (E (RS (SW (RNS (SW (RNS r2560 r2805)) r2803)))))))) (SW r3198))) r3)))))) r327)) r633)) r2889))))))))))))) (.lose ⟨0x4fbf0bbf87bfdbbfff80003fffb7ffaaffbfffa9ffbc7fbe3fbf1fbfdfbf0fbe,0x9040b04018400040007fffc00040004000400042004280414040e04020403040⟩) rfl
def r3854 := E (RES r3571 (SW (REN r2567 r3838)))
set_option maxRecDepth 8192 in
def r3855 := fixed (RNS (SW (RNS (SW r3820) (N r3820))) (SW (RENS (E (RNS r3 (E (RS (E (RS (E (RES (SW (RES (E (RES r3571 (SW (REN r2567 (SW (RN (SW (RN r412)))))))) r3575)) (E (RES r2 (SW (REN r3660 r412)))))))))))) r2709 r2707))) (.lose ⟨0xfbc203017a8153e133f3133d1bbf93f5f80003fffb4b42aaa35a528a2bc81200,0x404042204220412040c04000400040003fafc00000004000000002004140426⟩) rfl
set_option maxRecDepth 8192 in
def r3856 := fixed (RES r3634 (E (RES r3804 (E (RES (N (REN (N (REN (E (RENS r2834 (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (N (RNS r1793 (N (RNS r386 (SW (RN (N (RENS r495 r284 (N (RNS r1196 (N (RNS r1218 (N (RNS r386 (N (RNS r1398 (SW (RENS (E (RES (SW r2553) (E r2557))) r1228 r1390)))))))))))))))))))))) r960)))) r1045)))))))))) r2905)) r3435)) r3634)) r3825))))) (.lose ⟨0x7dff3dfffdffedfffc0001fffcb7f9fffca8094b7ce039fa7db83dff6dfa3dfe,0x820002000200020003fffe000000020000000214000f0204820142008201c200⟩) rfl
set_option maxRecDepth 8192 in
def r3857 := fixed (RES (E (RENS r3479 r3480 (SW (REN (E (REN r24 (E (RN r3479)))) (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (SW (RN (N (REN (N r3724) (E r3724))))))))))))))))))))))))))))) (SW (REN (E (REN (E (REN r324 (E (RN (N (RNS r3477 r23)))))) (E (REN r176 (E (REN r3479 r3480)))))) r3843))) (.lose ⟨0x2f000fffe0000fffed000a800d400a200f1008080b040c020e010c0088004e,0x100010000ffff0000000100000000080100000801000008010000100130010⟩) rfl
set_option maxRecDepth 8192 in
def r3858 := fixed (RENS (SW (RES r3585 (E (RES r3231 (E (RES (N (REN (N (REN (E (RENS r2834 (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 r2849)) r960)))) r1045)))))))))) r2905)) r1)) r3578)) r3589)))))) r3191 (E (RES r3634 (E (RES r3804 (E (RES (N (REN (N (REN (E (RENS r2834 (E (REN r1683 (E (REN r1613 (E (REN r1072 (E (RN (N (RNS (N (RNS r2859 (SW (RENS r961 (N (RENS r27 r28 (N (RNS r2203 (SW (RN (N (RENS r385 r386 (N (RNS r1556 (SW r2691))))))))))) r960)))) r1045)))))))))) r2905)) r3435)) r3634)) r3825))))))) (.lose ⟨0x2dfffdff6dfffdfffdfffc0001fffcb7fdfffca9fd49fce0fdfa7dfc3dff7dfa,0xc200020002000200020003fffe000000020002000216020f0204820142008200⟩) rfl
set_option maxRecDepth 8192 in
def r3859 := fixed (RENS (SW (RES (SW (RE (E (REN (E (REN (N (REN r2827 (SW (RN (SW (RN (N (RENS r3446 r1 r2)))))))) (E (REN r2827 (N (RENS (E (RENS r2895 (N (RENS (N (REN (N (REN (N (REN r3203 r392)) (E (REN r3203 r3160)))) r3271)) r323 r324)) (E r2894))) r121 r122)))))) r3649)))) r3650)) (N (RNS r3616 (N (RNS (SW (RN (N (REN (N (REN (E (RENS r23 (N (RENS (E (RENS r23 r3389 r65)) r2514 r2653)) r25)) r3574)) r2433)))) (N (RN (N (REN (N (REN (E (RENS r26 (E (REN (N r3518) r3519)) r25)) r3574)) r2433)))))))) (SW (REN r3759 (N (REN (N (REN (N (RN (SW (RNS (SW (RN (N (REN (N (REN (N (REN (N (REN r3520 r2347)) r2493)) r3658)) r2433)))) (N (RN (N (REN (N (REN (N (REN (N (REN r3520 r3811)) r3802)) r3574)) r2433)))))))) r3617)) (E (REN r1 r3617))))))) (.lose ⟨0xdffb97d5c0001fffdfffdfffdcefd65fde6fdf0fdf87dfc3dffa9cf1dffc9fc4,0x20001fffe0002000200020002000218020b02048200c2004200620002000⟩) rfl
set_option maxRecDepth 8192 in
def r3860 := fixed (RES (N (RE (E (RENS r3704 r3705 (E (RES (E (RENS r3209 (E (REN (N r3131) (E (REN r3313 (E r3197))))) r3201)) (E (RES (SW (RE (E (REN r3087 (N (REN r3209 r3711)))))) (E (RE (E (REN r3087 (N (RENS r3148 r3711 (N r3708))))))))))))))) (SW (REN r3832 (N (RN r2644))))) (.lose ⟨0x55ea12a940001fffdbff548fdebfcca7df01df09d7f45b505ffcdad055dadafc,0x800020001dffe000200020002000211820582052200020022001000220010000⟩) rfl
set_option maxRecDepth 8192 in
def r3861 := fixed (RNS (SW (RNS (SW (RN (N (REN r3792 (E (REN r3665 (E (REN r3754 (N (RENS (E (RENS r326 r3321 r325)) r2824 r2892)))))))))) r648)) (N (RNS (SW (RN (N (REN r3792 (E (REN r3665 (E (REN r3754 (E r3500))))))))) r3815))) (.lose ⟨0xdfffdfbf80001d5fdffb9fd55cfa9657dc7a9e57de5e5c55de179c055f909fe8,0x200020003fd56000000020002000200021802000210021802020209820622002⟩) rfl
set_option maxRecDepth 8192 in
def r3862 := fixed (RENS (E (RENS (SW (RES r3585 (E (RES r3501 (SW (RENS r3189 (N (RNS r3 (N (RNS (SW (RNS r2692 (E (RS (SW (REN r28 r612)))))) r3488)))) r3134)))))) r3191 (E (RES r3634 (E (RES r3803 (SW (RENS r3774 (N (RNS (SW (RNS r2922 r3488)) (N (RNS r3 r3488)))) r3687)))))))) r2921 r2922) (.lose ⟨0xf7ff67fdf7fe77ffa57ff00007fff7fff7fff6b9b521f7c0f7e8a7f077fda7ec,0x800080008000800080007fff800080008000804085e08390811080588020800⟩) rfl
set_option maxRecDepth 8192 in
def r3863 := fixed (RNS (N (RENS r1551 r1552 (N (RNS (SW r3806) (SW r3805))))) (N (RNS (SW (RNS (SW (RN (N (REN r3779 (E (REN (N (REN r3740 (SW (RN r959)))) r3780)))))) (N (RN (E (RN (N (RENS r3778 r1275 r1276)))))))) (N (RNS r2024 (N (RN (N (REN r3779 (E (REN (SW (RE (E (RENS r1 r1552 r3)))) r3780))))))))))) (.lose ⟨0xe8402820281028082804280228012800a0000fffe94fe8cfec4fea69e901c880,0x2010001000100010001000100010001e5bf000000010001000108010b61042⟩) rfl
set_option maxRecDepth 8192 in
def r3864 := fixed (RENS (SW (RES (SW (RE (E (REN r2471 (E (REN r2266 r2469)))))) r2669)) (N (RENS (N (REN r3 r3770)) (E (REN r1 r3770)) (N (RNS (SW r3826) (SW (RENS r384 (SW (RNS (SW (RN (N (REN r3792 (E (REN (E (RENS r1 r3703 r3)) (E (REN (N (REN (E (RENS r3543 r3544 r26)) r3579)) (E (REN r124 r3586)))))))))) r3794)) r383)))))) (E (RES r2 r2669))) (.lose ⟨0xbbfffbf5b80003bffbdffbfffbdffadffbcffb8efbcbfbc7ebcafbe3fbf0b3fa,0x400040007fffc000000040004000420043004300410042804300414040a0404⟩) rfl
def r3865 := SW (RES (SW r3847) (E r3847))
set_option maxRecDepth 8192 in
def r3866 := fixed (RES (E (RENS r1842 r3377 (SW (REN (E (REN r24 (E (RN r1842)))) (SW (RN (SW (RN r3843)))))))) (SW (REN (E (REN (E (REN r324 (E (RN (N (RNS r2058 r23)))))) (E (REN (E (RNS (N (RNS r2058 (N r2057))) r3)) (E (REN r1842 r3377)))))) r3843))) (.lose ⟨0x2f000dffe0000fffed000a800d400a200f1008080b040c020e0108008e004c,0x100010000efff0000000100000000080100000801000008010000100110000⟩) rfl
set_option maxRecDepth 8192 in
def r3867 := fixed (RES (E (RENS r2263 r2264 (SW (REN (E (REN (N (REN (N (REN (N r3568) (N (RENS r1833 r121 r122)))) r1)) (E (REN (SW (RE r1774)) r2263)))) r3840)))) (SW (REN (E (REN r2471 (E r2655))) r3838))) (.lose ⟨0x2cf00adfe0000fffed000a800d400a200f1008080f040f020f410fe08bc0494,0x10000f6ff00000001000000000801000008010000040102010000010100⟩) rfl
set_option maxRecDepth 8192 in
def r3868 := fixed (RES (N (RE (E (RENS r2771 (E r3853) r2772)))) (SW (REN (E (REN (N (REN (E (RENS r2417 (N (RENS (N r3524) r3352 r3353)) r2418)) r1)) (E (REN r2699 (N (RE (E (RENS r2771 (E (REN (N (REN r2364 (E (REN r3184 (E (REN r1602 r3119)))))) (E (REN r2848 (E (REN r3183 (E (REN r1575 r3119)))))))) r2772)))))))) r3836))) (.lose ⟨0x7bffbbfff80003fffb7ffaaffbfffbdffbc7fbe3fbf1fbfdfbfcfbfcfbfebbfc,0x8400040007fffc00040004000400042004280414040e04020403040304010400⟩) rfl
set_option maxRecDepth 8192 in
def r3869 := fixed (RENS (N (REN (E (RENS (SW (RES (SW (RES r3504 r1983)) (E (RES r3504 r2204)))) r3297 r2615)) r3347)) (E (REN r2771 (E r3851))) (SW (REN (E (REN (N (REN (N (REN r3380 (E (REN r2432 (E (REN r2259 (N (RENS (N (REN (N (REN r3308 r988)) r3325)) r323 r324)))))))) r1)) (E (REN r2417 (N (REN (N (REN (N (REN (N (REN (N r3425) r323)) r3539)) (E (REN r2648 r3539)))) r3347)))))) r3838))) (.lose ⟨0x3efffefffe0000fffedffeeffefffee7fef1fef8fefc7eff7eff3eff3eff3efe,0xc100010001ffff000100010001000108010a0105010381008100c100c100c100⟩) rfl
set_option maxRecDepth 8192 in
def r3870 := fixed (RNS (SW (RNS (N (RENS r3512 r3513 (SW (REN r3766 (N (REN (N (RE r3513)) r25)))))) (SW (REN r3844 (N (REN (N (REN (N r3613) r186)) (E (REN r1 (E r3613))))))))) (N (RNS r3514 (SW (REN r3844 (N (REN (N (REN r3514 (N (RES (E (RES (SW (RES r1841 r2)) (E (RES r1841 (E (RE r3562)))))) r2)))) (N (REN (N (RE (E (RES (E (RES r3469 (SW (REN r1837 r23)))) r26)))) r325))))))))) (.lose ⟨0xea002900288028402820281028082804280228012800a0000fffed5feadfed50,0x10a810001000100010001000100010001000100010001e55f000000010001002⟩) rfl
set_option maxRecDepth 8192 in
def r3871 := fixed (REN (E (RENS r2193 r2191 (E (RE (E (REN (N (RN (SW (RN r3817)))) (E (RN (N (RNS (SW (RNS (SW (RNS (SW (RNS (SW (RNS r3756 r3755)) r3784)) r25)) r3816)) r3817)))))))))) (E (REN (N (REN (N (REN r1802 (N (RENS (E (RNS (N (RNS (SW (RNS r3178 r3)) (N (RNS r3178 r929)))) r931)) r929 r930)))) r3757)) (E r3765)))) (.lose ⟨0x40340000003fff900028001400080004003f0017003fe036402e403fc02f403c,0x8040a03a00c00000004000000002000100400000204000001040204000002040⟩) rfl
set_option maxRecDepth 8192 in
def r3872 := fixed (RES (SW (RES (SW (RES (SW (RES (SW (RE (E (REN (N (REN (N r3728) (N (RENS r3704 r344 r345)))) r3793)))) r3795)) r3848)) (N (RNS r2641 r3619)))) (E (RES r612 (SW (REN r3834 r3619))))) (.lose ⟨0x9b3dddf5db4bd575c0001fffdfffdfffdeef5487df0bdfa09bd1dffc9ae4d572,0x20002000200020003fffe000200020002010217820f420442006200020032000⟩) rfl
set_option maxRecDepth 8192 in
def r3873 := fixed (E (RENS r1833 r1834 (E (RES (SW r3857) (E r3866))))) (.win ⟨0x11e009e005e001fffc0001fffda0015001a8014401e201010160818041c021a,0x20002000200020001fffe00000002000000001002000010020000100200000⟩) rfl
set_option maxRecDepth 8192 in
def r3874 := fixed (RNS (SW (RNS (SW r3863) (N (RNS r2542 (N (RNS (SW (RNS r2019 (N (RN (N (REN (N (REN (N (REN (E (RENS r124 (N (RES (E (RES r3644 (E (RES r626 r124)))) r324)) r123)) (SW (RNS r964 (N (RN (E (RN r944)))))))) (E (REN (SW (RE (E (RENS r26 r1288 r25)))) (N (RES r931 r24)))))) r1533)))))) r3481)))))) (E (RES (E (RS (SW (RENS (SW (RES (SW r3787) (E (RES r3348 (SW r3808))))) r2999 r2923)))) (SW (RENS (E r3822) r2789 r2788))))) (.lose ⟨0xfbf57bfffbfdfbfffbfffbfffbfffbfff80003fffbfffbfffbfffbdffbc1fbe0,0x408040004000400040004000400040007fffc000400040004000420042e0416⟩) rfl
set_option maxRecDepth 8192 in
def r3875 := fixed (RES (SW (RES (SW (RES (E (RENS r3750 r3751 (SW (REN (E (REN (N (REN (E (RENS r3073 (N (RENS r3497 r3646 (N (RNS r3645 r1)))) r3088)) r1)) (E (REN (E (RENS r3073 (N (RENS r3497 r3646 (N (RNS r3645 (N r3707))))) r3088)) r3750)))) r2792)))) r3848)) (E r3860))) (SW (REN r3835 (N (REN (N r2447) (E (RN (N (RNS (SW (RN (N (REN r2024 (E (REN (N (REN (E (RENS r1287 r1288 r26)) r3559)) (E (REN r124 r3559)))))))) (N (RN r2241))))))))))) (.lose ⟨0xdffbdafddfeedbfdc0001fffdbffdfffdebfdca7df03df09dff4dbd0dffcdbd0,0x20002000200020003fffe0002000200020002118205c20722001200220010000⟩) rfl
set_option maxRecDepth 8192 in
def r3876 := fixed (RNS (SW (RNS (N (RENS r2136 r2137 (SW (REN r3841 (N (REN r2257 (E (REN r1 (E (REN r1846 (E r3567))))))))))) (SW (REN r3839 (N (REN (N (REN r2358 r2267)) r2461)))))) (N (RNS (N (RENS r2136 r2137 (SW (REN r3841 (N (REN r2257 (E (REN r1 r3569)))))))) (SW (REN r3839 (N r2670)))))) (.lose ⟨0xe820281028082804280228012800a0000fffed5e4adfed5fca0fe907e882e840,0x10001000100010001000100010001e5ef00000001000000010b0000810041002⟩) rfl
set_option maxRecDepth 8192 in
def r3877 := fixed (RES (E (RENS r3634 r3635 (E (RES (SW (RES (E (RENS r2766 (N (REN (E r3110) r3438)) r2765)) (E (RES (SW (RE (E (REN r2607 (N (REN r3781 r1)))))) (E (RE (E (REN r2607 (N (RENS r3781 r1 r2)))))))))) (E (RES (N r3688) (E (RES (SW (RE (E (REN r2607 (N r3743))))) (E (RE (E (REN r2607 (E r3871))))))))))))) (SW (RENS (SW (RES (SW (RE (E (REN (N (REN (N (REN (N (REN r3494 r121)) (E (REN r3494 (N (RENS r3545 r3546 r23)))))) (N (RENS r3704 r1 r2)))) r3793)))) r3795)) (SW (RNS (SW (RN (N (REN r126 (E (REN (E (RNS r3 r3)) (E (REN (N r3424) (E r3424))))))))) r612)) (SW (REN r3832 r612))))) (.lose ⟨0xf7ffa7fff7fff7fff00007fff7f7e7fff7a8273ef783e7e1f7e0a7fdf7e8a7fc,0x8000800080008000ffff8000000080008000840083c08020805080208030800⟩) rfl
set_option maxRecDepth 8192 in
def r3878 := fixed (RES (SW (RES (SW (RES (SW (RES (SW (RES (E (RENS r3750 r3751 (SW (REN (E (REN (N (REN r3509 r1)) (E (REN r3509 r3750)))) r2792)))) r3848)) (E (RES r3772 (SW (REN r3832 (N (RN (E (RN r2727)))))))))) (SW (REN r3835 (N (REN (N r3727) (E r3727))))))) r2727)) (E (RES r125 (SW (REN r3837 r2563))))) (.lose ⟨0xdffddbd1dfffdafddffedbffc0001fffdbffdfffdebfdca7df03df29dff4dbda,0x2000000020002000200020003fffe0002000200020002158207c205220012000⟩) rfl
set_option maxRecDepth 8192 in
def r3879 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS (SW r3745) (E (RES r3 (SW (RENS (SW (RES (SW (RES r3729 (E (RES r30 r3663)))) (E (RES r3729 (E (RES r81 r3663)))))) (SW (RNS (SW (RNS r2445 r1579)) r2641)) (N (RNS r2464 r2641)))))))) r3491)) r3)) (N (RNS (SW (RNS (SW r3855) r3491)) (SW (RNS (SW (RNS (SW r2835) (N r2835))) (E (RS (E (RS (E (RES (SW (RES r3854 r3575)) (E (RES r2 (SW (REN r3660 r3836))))))))))))))) (.lose ⟨0xff78eb603f502f7c2f7e7a67af77fa7ebf00007fff6b7e57776b7e535f79de40,0x810084408440824081808000800080007fdf80000000800000008400820086⟩) rfl
set_option maxRecDepth 8192 in
def r3880 := fixed (RES (SW (RES (SW (RES r3865 (SW (RENS r2781 (N (RENS r2 r3 (N r3580))) r2782)))) (E (RES r3865 (E (RES (SW r2706) (E r2706))))))) (SW (RENS r3066 (SW r3580) r3490))) (.lose ⟨0x217f90217f5140294015400b40054000007fff024042202210120808047e0200,0xc0800080008000800000000000000002a1800000008000000004000300812000⟩) rfl
set_option maxRecDepth 8192 in
def r3881 := fixed (RES (SW (RES (SW (RES (E r3869) (SW (REN (E (REN (N (REN (E (RENS r2417 (N (RENS (N r3593) r3352 r3353)) r2418)) r1)) (E (REN r2793 (E r3614))))) r3836)))) (E r3868))) (E (RES r3348 (E (RES (SW (RES (SW (RE (E (REN (N (REN (E (RENS r2195 (N r3615) r2204)) (E (REN r2373 (E (REN (SW (RES r2198 r2412)) r3582)))))) (E (REN r2417 r3584)))))) (E (RE (N (RE (E (RENS r2417 r3584 r2418)))))))) (SW (REN (E r3666) r3836))))))) (.lose ⟨0xfbfffbfffbfffbfff80003fffbfffbfffbfffbdffbc7fbe3fbf1fbfdfbfcfbfe,0x40004000400040007fffc00040004000400042004280414040e040204030400⟩) rfl
set_option maxRecDepth 8192 in
def r3882 := fixed (RNS (N (RENS r1287 r1288 (N (RNS (SW (RNS (N (RENS r3372 r3373 (SW (REN r3766 (N (REN (N (RE r3373)) r25)))))) (SW (REN r3844 (N (REN (N (REN (N (REN r3372 r3373)) r186)) (N (REN (N (RE (E (RES r3370 r26)))) r325)))))))) (N r3408))))) (SW (RENS (SW (RES (SW (RES (SW r3875) r2641)) (E (RES r125 (SW (REN r3837 r2446)))))) r3299 r3845))) (.lose ⟨0xf7c277fd76f4f7ff76f477fef6bf77fbb6ff700007fff6fff7fff7aff729f7c0,0x81c080008000800080008000800080008000ffff80008000800080008460816⟩) rfl
set_option maxRecDepth 8192 in
def r3883 := fixed (RNS (SW (RNS (SW (RNS (SW (RNS (SW r3827) (N r3827))) (N (RNS (E (RN (E (REN r3335 (E (REN (N (REN r3155 (N (RES (E (RES (SW (RES r3382 r2)) (E (RES r3382 r3031)))) r1504)))) (E (REN r124 (N (RES (E (RES (SW (RES r3383 r2)) (E (RES r3383 r124)))) r1504)))))))))) (SW (RENS (SW r3850) r2631 r2630)))))) r3491)) (N (RNS r3428 (SW (RENS (SW (RES (E (RENS (SW r3810) (E (RE r3067)) (E (RES r3345 (E (RES (SW (RES (SW (RES r3602 (E (RE (N (RE (N r3604))))))) (E (RES r3602 (E (RE (E (REN r2415 (E r3600))))))))) (SW r3821))))))) (E (RES (E (RENS r3345 r3346 (E r3830))) (SW r3859))))) (SW r2916) r2918))))) (.lose ⟨0xfefcbefffefffefffefffefffefffefffe0000fffefffefffefffef7fef3fef8,0x103010001000100010001000100010001ffff000100010001000108010c0106⟩) rfl
set_option maxRecDepth 8192 in
def r3884 := fixed (RES (E (RES (SW (RES (SW (RES r3865 (N (RNS (SW (RNS r3098 (N (RNS r3 r3070)))) r3138)))) (E (RES r3865 (SW (RENS r2781 r3138 r2782)))))) (SW (RENS r3066 r3098 r3490)))) (SW (RENS (SW r3877) r2921 r2790))) (.lose ⟨0x2dfffdfffdff7dffe9fffdfffdfffc0001fffdfdf9fffdea49cfbde0f9f87dfc,0xc20002000200020002000200020003fffe000000020002000210020f02058200⟩) rfl
set_option maxRecDepth 8192 in
def r3885 := fixed (RES (E (RES (SW (RES (E r3880) (N (RS (N (RS (N (RNS (SW r3852) (N r3852))))))))) (E (RES r2 (SW (RENS (E (RENS (SW (RES (E (RENS (SW r3007) r3545 (E r3007))) (E r3583))) (E (REN (SW (RES (SW r3008) (E r3008))) r2)) (SW (RENS (SW r3789) (SW (RNS r2922 r3768)) (N (RNS r3 r3768)))))) r2921 r2922)))))) (E (RES (E (RENS r2 r3 (SW r3862))) (SW (RENS (E (RENS r125 r126 (SW (RENS (SW (RES (SW (RES (SW (RE (E (REN (E r3828) r3793)))) r3795)) (SW (REN r3832 r125)))) (SW (RNS (SW r3484) r3485)) (N (RNS r3 r3485)))))) r2642 r2641))))) (.lose ⟨0xb7f7f7ffa7fff7fff7fff7fff7fff57ff00007fff7fff7fff7b9b721f7c0f7ec,0x80008000800080008000800080008000ffff800080008000804085e083d0810⟩) rfl
set_option maxRecDepth 8192 in
def r3886 := fixed (RNS (SW (RNS (N (RENS (E (RN (N r3879))) (SW r3601) (N r3601))) (N (RNS r3809 (SW (RENS r3662 (SW r3861) (SW (REN r328 r3833)))))))) (SW (RENS r3854 (SW (RNS (SW (RNS (SW (RNS (N (RENS r3748 r3749 (N r3782))) (SW (REN (E (REN (N r3576) (E r3576))) r3831)))) (E (RES r3575 r3664)))) (N (RNS (SW (RNS (SW (RNS r3807 r3794)) (N (RNS r3807 r3815)))) (SW (REN r3664 r3833)))))) r3575))) (.lose ⟨0xfefcf6fffefffefdfe0000fffefffcfefef7fcf7fef3fcf3fef3fee2fef2fef8,0x10301000100010001ffbf000100010001000108010c010c0108010c010c0106⟩) rfl
set_option maxRecDepth 8192 in
def r3887 := fixed (RNS (SW (RNS (SW (RNS (N (RENS r1836 r1837 (N r3870))) (SW (RENS (SW r3878) r3570 (SW (REN r3839 r2618)))))) r2456)) (SW (RENS (E (RES r2 (SW (RENS (E (RENS (SW (RES r3585 (E (RES r3231 (E r3667))))) r3191 (E r3856))) r2921 r2922)))) r2829 (N (RNS (SW r2451) (N r2451)))))) (.lose ⟨0xfdfafdff7dfffdfffdfffdfffdfffdfffdfffc0001fffdbffdfffdebfdcbfdf0,0x2050200020002000200020002000200020003fffe000200020002000214020e⟩) rfl
set_option maxRecDepth 8192 in
def r3888 := fixed (RENS (N (REN (E (RENS r26 (N (RES (E (RES (SW (RES (SW (RES (SW (RE (SW (RES (SW (RES (SW r3625) (E (RES r1791 (SW r3326))))) (SW (RES (SW r3398) (SW (RENS r3067 (SW r2814) (N r2814))))))))) r328)) r2)) r2868)) r1744)) r25)) r1420)) r3179 (SW (RENS (SW r3885) r2053 (E (RES r2 (E (RES (E (RENS r2 r3 (SW (RENS (E r3823) r2921 r2922)))) (SW (RENS (SW r3872) r2642 r2641))))))))) (.lose ⟨0xfde8fdf0fdfbfdfffdfffdfffdfffdfffdfffdfffdfffc0001fffdfffdfffdee,0x217020f02040200020002000200020002000200020003fffe00020002000200⟩) rfl
set_option maxRecDepth 8192 in
def r3889 := fixed (RNS (SW (RNS (SW r3882) r2455)) (SW (RENS (E r3884) (SW (RNS (SW r3846) (N r3846))) (N (RNS (SW (RNS (N (RENS r1800 r1801 (SW (REN r3841 (N (REN r2018 (E (REN r1 (E (REN r1380 (E r3474))))))))))) r3845)) (N (RNS (N (RENS r1800 r1801 (SW (REN r3841 (N (REN r2018 (E r3476))))))) r3845))))))) (.lose ⟨0xfdf8fdff7dfffdfffdff7dfffdfffdfffdfffc0001fffdfffdfffdebfdcffdf0,0x2070200020002000200020002000200020003fffe000200020002000210020e⟩) rfl
set_option maxRecDepth 8192 in
def r3890 := fixed (RES (SW (RES (SW (RES r3873 (N (RNS (N (RNS (SW (RNS r3695 (E (RS (E (RS (E (RS r3854)))))))) (N (RNS r3695 (N (RNS (SW r3594) (N r3594))))))) (N r3886))))) r2478)) (N (RNS (SW (RNS r3695 (E (RS (E (RES (SW (RES (SW (RES r2457 (E (RES (SW (RE (E (REN r1782 r2266)))) (E (RE (E (REN r1782 (N (RENS r2263 r1 r2)))))))))) (E (RES r2457 (SW (REN (E (REN r2471 (E (REN r2468 (E (REN r2012 r2264)))))) r3838)))))) (E (RES (SW r3867) (E r3867))))))))) r3742))) (.lose ⟨0xffbfffbfffbf7dbfffbfffbfff80003fffbfff3fbfbdff3dffbcff3cffbcffbc,0x4000400040004000400040007fffc000400040004000420043004300430040⟩) rfl
set_option maxRecDepth 8192 in
def r3891 := fixed (SW (RES (SW (RES (SW r3890) (E (RES (SW (RES (SW (RES r3873 (SW (RENS r2246 (N (RENS r2 r3 (SW r3864))) r2247)))) r2478)) (SW (RENS r2646 r3742 (E r2645))))))) (N (RNS (SW (RNS (SW (RNS (SW r3874) r3491)) (E (RS (SW (RENS (SW r3881) (SW r3069) r3070)))))) (N r3883))))) (.win ⟨0x7fdfffdfffdfffdfffdfffdfffdfffdfffdfffc0001fffdfffdfffdfffdeffde,0x802000200020002000200020002000200020003fffe000200020002000210020⟩) rfl
set_option maxRecDepth 8192 in
def r3892 := fixed (N (RNS (SW (RNS (SW (RNS (N r3888) (SW (RENS (E (RENS r2 r3 (SW (RENS (E r3858) r2921 r2922)))) r2829 (N r3876))))) (N r3887))) (N (RNS r3335 (N r3889))))) (.win ⟨0xff7fff7fff7fff7fff7fff7fff7fff7fff00007fff7fff7fff7bff7bff7dff7e,0x80008000800080008000800080008000ffff80008000800080008400820080⟩) rfl
def result74920 := r3891
def result74922 := r3892
def eastResult := r3891
def swResult := r3892
end VepirCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363120.main) := by
  apply Game15.refutes
  · exact VepirCertificate.eastResult.valid _ (by unfold PositionRules.Fit; decide +kernel)
  · exact VepirCertificate.swResult.valid _ (by unfold PositionRules.Fit; decide +kernel)
