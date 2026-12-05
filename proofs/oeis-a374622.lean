import OMAStatements.S_oeis_a374622

namespace MixedRing

section Walk

variable {G : Type*} [AddCommGroup G]

abbrev Vertex (G : Type*) := Bool × G

def step (e u v : G) (start : Vertex G) (chord : Bool) : Vertex G :=
  (!start.1, start.2 + (if start.1 then e else 0) +
    if chord then (if start.1 then v else u) else 0)

/-- Directed steps follow an arc or traverse the incident chord. -/
def Reach (e u v : G) : ℕ → Vertex G → Vertex G → Prop
  | 0, a, b => b = a
  | n + 1, a, b => ∃ chord, Reach e u v n (step e u v a chord) b

def phase : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => phase n (!b)

def evenSteps : ℕ → Bool → ℕ
  | 0, _ => 0
  | n + 1, b => evenSteps n (!b) + if b then 0 else 1

def oddSteps (n : ℕ) (b : Bool) : ℕ := evenSteps n (!b)

theorem reach_counts (e u v : G) (n : ℕ) (b c : Bool) (x y : G) :
    Reach e u v n (b, x) (c, y) ↔
      c = phase n b ∧
      ∃ i ≤ evenSteps n b, ∃ j ≤ oddSteps n b,
        y = x + oddSteps n b • e + i • u + j • v := by
  induction n generalizing b x with
  | zero =>
      simp [Reach, phase, evenSteps, oddSteps, Prod.mk.injEq]
  | succ n ih =>
      unfold Reach
      cases b
      · simp only [step, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, add_zero, phase, evenSteps, oddSteps, Bool.not_true]
        constructor
        · rintro ⟨chord, h⟩
          obtain ⟨hc, i, hi, j, hj, hy⟩ := (ih true _).mp h
          change j ≤ evenSteps n false at hj
          change _ = _ + evenSteps n false • e + _ + _ at hy
          refine ⟨hc, i + if chord then 1 else 0, ?_, j, hj, ?_⟩
          · cases chord
            · simpa using Nat.le_succ_of_le hi
            · simpa using Nat.add_le_add_right hi 1
          · cases chord <;> (simp [hy, add_nsmul]; try abel)
        · rintro ⟨hc, i, hi, j, hj, hy⟩
          by_cases h : i ≤ evenSteps n true
          · exact ⟨false, (ih true _).mpr ⟨hc, i, h, j, hj, by simpa [oddSteps] using hy⟩⟩
          · refine ⟨true, (ih true _).mpr ⟨hc, i-1, by omega, j, hj, ?_⟩⟩
            have he : i = i-1+1 := by omega
            rw [hy]
            change _ + _ + i • u + _ = (x + u) + _ + (i-1) • u + _
            conv_lhs => arg 1; arg 2; rw [he, add_nsmul, one_nsmul]
            change _ = (x+u) + evenSteps n false • e + (i-1) • u + _
            abel
      · simp only [step, Bool.not_true, ↓reduceIte,
          add_zero, phase, evenSteps, oddSteps, Bool.not_false, Bool.false_eq_true]
        constructor
        · rintro ⟨chord, h⟩
          obtain ⟨hc, i, hi, j, hj, hy⟩ := (ih false _).mp h
          change j ≤ evenSteps n true at hj
          change _ = _ + evenSteps n true • e + _ + _ at hy
          refine ⟨hc, i, hi, j + if chord then 1 else 0, ?_, ?_⟩
          · cases chord
            · simpa using Nat.le_succ_of_le hj
            · simpa using Nat.add_le_add_right hj 1
          · cases chord <;> simp [hy, add_nsmul] <;> abel
        · rintro ⟨hc, i, hi, j, hj, hy⟩
          by_cases h : j ≤ evenSteps n true
          · refine ⟨false, (ih false _).mpr ⟨hc, i, hi, j, h, ?_⟩⟩
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, oddSteps,
              Bool.not_false] at *
            rw [hy, add_nsmul, one_nsmul]
            abel
          · refine ⟨true, (ih false _).mpr ⟨hc, i, hi, j-1, ?_, ?_⟩⟩
            · change j-1 ≤ evenSteps n true
              omega
            · have he : j = j-1+1 := by omega
              rw [hy]
              change _ + (evenSteps n true+1) • e + _ + j • v =
                (x + e + v) + evenSteps n true • e + _ + (j-1) • v
              conv_lhs => arg 2; rw [he, add_nsmul, one_nsmul]
              rw [add_nsmul, one_nsmul]
              abel

@[simp] theorem phase_add_two (n : ℕ) (b : Bool) :
    phase (n+2) b = phase n b := by simp [phase]

@[simp] theorem evenSteps_add_two (n : ℕ) (b : Bool) :
    evenSteps (n+2) b = evenSteps n b + 1 := by cases b <;> simp [evenSteps]

@[simp] theorem phase_even (n : ℕ) (b : Bool) : phase (2*n) b = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show 2*(n+1) = 2*n+2 by omega, phase_add_two, ih]

@[simp] theorem phase_odd (n : ℕ) (b : Bool) : phase (2*n+1) b = !b := by
  rw [phase, phase_even]

@[simp] theorem evenSteps_even (n : ℕ) (b : Bool) :
    evenSteps (2*n) b = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show 2*(n+1) = 2*n+2 by omega, evenSteps_add_two, ih]

@[simp] theorem evenSteps_odd (n : ℕ) (b : Bool) :
    evenSteps (2*n+1) b = n + if b then 0 else 1 := by
  rw [evenSteps, evenSteps_even]

theorem phase_even_or_odd (n : ℕ) (b : Bool) :
    phase n b = (if n % 2 = 0 then b else !b) := by
  split_ifs with h
  · rw [show n = 2*(n/2) by omega, phase_even]
  · rw [show n = 2*(n/2)+1 by omega, phase_odd]

theorem reach_pad_two (e u v : G) (h : e + u + v = 0) {n : ℕ}
    {a b : Vertex G} (w : Reach e u v n a b) : Reach e u v (n+2) a b := by
  have hh : step e u v (step e u v a true) true = a := by
    obtain ⟨p,x⟩ := a
    have hz : x + e + u + v = x := by rw [add_assoc x e, add_assoc x, h]; abel
    cases p <;> simp [step]
    · simpa [add_assoc, add_comm, add_left_comm] using hz
    · simpa [add_assoc, add_comm, add_left_comm] using hz
  refine ⟨true, true, ?_⟩
  rw [hh]
  exact w

theorem reach_pad (e u v : G) (h : e + u + v = 0) {n N : ℕ}
    {a b : Vertex G} (w : Reach e u v n a b) (hle : n ≤ N)
    (hpar : n % 2 = N % 2) : Reach e u v N a b := by
  have he : N = n+2*((N-n)/2) := by omega
  have aux (q : ℕ) : Reach e u v (n+2*q) a b := by
    induction q with
    | zero => simpa using w
    | succ q ih =>
        rw [show n+2*(q+1) = (n+2*q)+2 by omega]
        exact reach_pad_two e u v h ih
  rw [he]
  exact aux _

def DiamLE (e u v : G) (N : ℕ) : Prop :=
  ∀ a b : Vertex G, ∃ n ≤ N, Reach e u v n a b

def Covers (u v : G) (a b : ℕ) : Prop :=
  ∀ z : G, ∃ i ≤ a, ∃ j ≤ b, i • u + j • v = z

theorem diam_even_iff (e u v : G) (h : e+u+v=0) (r : ℕ) :
    DiamLE e u v (2*(r+1)) ↔ Covers u v (r+1) r ∧ Covers u v r (r+1) := by
  constructor
  · intro hd
    constructor
    · intro z
      obtain ⟨n, hn, w⟩ := hd (false, 0) (true, (r • e)+z)
      have hp := ((reach_counts e u v n false true 0 _).mp w).1
      rw [phase_even_or_odd] at hp
      have hnodd : n % 2 = 1 := by
        by_contra hne
        rw [if_pos (show n % 2 = 0 by omega)] at hp
        contradiction
      have we := reach_pad e u v h w (show n ≤ 2*r+1 by omega) (by omega)
      obtain ⟨_, i, hi, j, hj, he⟩ := (reach_counts e u v (2*r+1) false true 0 _).mp we
      simp [oddSteps] at hi hj he
      exact ⟨i, hi, j, hj, add_left_cancel (by rw [← add_assoc, ← he])⟩
    · intro z
      obtain ⟨n, hn, w⟩ := hd (true, 0) (false, (r+1) • e+z)
      have hp := ((reach_counts e u v n true false 0 _).mp w).1
      rw [phase_even_or_odd] at hp
      have hnodd : n % 2 = 1 := by
        by_contra hne
        rw [if_pos (show n % 2 = 0 by omega)] at hp
        contradiction
      have we := reach_pad e u v h w (show n ≤ 2*r+1 by omega) (by omega)
      obtain ⟨_, i, hi, j, hj, he⟩ := (reach_counts e u v (2*r+1) true false 0 _).mp we
      simp [oddSteps] at hi hj he
      exact ⟨i, hi, j, hj, add_left_cancel (by rw [← add_assoc, ← he])⟩
  · rintro ⟨hx, hy⟩ ⟨b, x⟩ ⟨c, y⟩
    by_cases heq : c = b
    · subst c
      obtain ⟨i, hi, j, hj, he⟩ := hx (y - (x+(r+1) • e))
      refine ⟨2*(r+1), le_rfl, (reach_counts e u v _ b b x y).mpr
        ⟨by simp, i, by simpa using hi, j, ?_, ?_⟩⟩
      · simp [oddSteps]; omega
      · simp only [oddSteps, evenSteps_even]
        rw [add_assoc, he, add_sub_cancel]
    · have hc : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      refine ⟨2*r+1, by omega, (reach_counts e u v _ _ _ x y).mpr
        ⟨by simp, ?_⟩⟩
      cases b
      · obtain ⟨i, hi, j, hj, he⟩ := hx (y-(x+r • e))
        refine ⟨i, by simpa using hi, j, by simpa [oddSteps] using hj, ?_⟩
        simp [oddSteps]
        rw [add_assoc, he, add_sub_cancel]
      · obtain ⟨i, hi, j, hj, he⟩ := hy (y-(x+(r+1) • e))
        refine ⟨i, by simpa using hi, j, by simpa [oddSteps] using hj, ?_⟩
        simp [oddSteps]
        rw [add_assoc, he, add_sub_cancel]

theorem smaller_diam_cover (e u v : G) (h : e+u+v=0) (r : ℕ)
    (hd : DiamLE e u v (2*r+1)) : Covers u v r r := by
  intro z
  obtain ⟨n, hn, w⟩ := hd (false,0) (false,r • e+z)
  have hp := ((reach_counts e u v n false false 0 _).mp w).1
  rw [phase_even_or_odd] at hp
  have hneven : n % 2 = 0 := by
    by_contra hne
    rw [if_neg hne] at hp
    contradiction
  have we := reach_pad e u v h w (show n ≤ 2*r by omega) (by omega)
  obtain ⟨_, i, hi, j, hj, he⟩ := (reach_counts e u v (2*r) false false 0 _).mp we
  simp [oddSteps] at hi hj he
  exact ⟨i, hi, j, hj, add_left_cancel (by rw [← add_assoc, ← he])⟩

theorem diam_odd_of_square (e u v : G) (r : ℕ) (cover : Covers u v r r) :
    DiamLE e u v (2*r+1) := by
  rintro ⟨b, x⟩ ⟨c, y⟩
  by_cases heq : c = b
  · subst c
    obtain ⟨i, hi, j, hj, he⟩ := cover (y - (x+r • e))
    refine ⟨2*r, by omega, (reach_counts e u v _ b b x y).mpr
      ⟨by simp, i, by simpa using hi, j, by simpa [oddSteps] using hj, ?_⟩⟩
    simp only [oddSteps, evenSteps_even]
    rw [add_assoc, he, add_sub_cancel]
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    refine ⟨2*r+1, le_rfl, (reach_counts e u v _ _ _ x y).mpr ⟨by simp, ?_⟩⟩
    obtain ⟨i, hi, j, hj, he⟩ := cover (y-(x+oddSteps (2*r+1) b • e))
    refine ⟨i, ?_, j, ?_, ?_⟩
    · rw [evenSteps_odd]
      omega
    · rw [oddSteps, evenSteps_odd]
      omega
    · rw [add_assoc, he, add_sub_cancel]

end Walk


end MixedRing

namespace MixedRing

abbrev RingGroup (t s : ℕ) := ZMod t × ZMod s
abbrev LiteralVertex (t s : ℕ) := ZMod t × ZMod (2*s)

def advance (t s : ℕ) : RingGroup t s := (0, 1)
def plusChord (t s : ℕ) (d : ℤ) : RingGroup t s := (1, d)
def minusChord (t s : ℕ) (d : ℤ) : RingGroup t s :=
  -plusChord t s d - advance t s

theorem voltage_balance (t s : ℕ) (d : ℤ) :
    advance t s + plusChord t s d + minusChord t s d = 0 := by
  unfold minusChord
  abel

private def double (s : ℕ) : ZMod s →+ ZMod (2*s) :=
  ZMod.lift s ⟨{
    toFun := fun i => 2 * (i : ZMod (2*s))
    map_zero' := by simp
    map_add' := by intro x y; push_cast; ring
  }, by
    change (2 : ZMod (2*s)) * ((s : ℤ) : ZMod (2*s)) = 0
    have h := ZMod.natCast_self (2*s)
    push_cast
    push_cast at h
    exact h⟩

@[simp] private theorem double_int (s : ℕ) (i : ℤ) :
    double s (i : ZMod s) = 2 * (i : ZMod (2*s)) := by
  simp [double]

@[simp] private theorem double_nat (s : ℕ) (i : ℕ) :
    double s (i : ZMod s) = 2 * (i : ZMod (2*s)) := by
  exact_mod_cast (double_int s (i : ℤ))

@[simp] private theorem double_one (s : ℕ) : double s 1 = 2 := by
  simpa using double_nat s 1

def encode (t s : ℕ) (a : Vertex (RingGroup t s)) : LiteralVertex t s :=
  (a.2.1, double s a.2.2 + if a.1 then 1 else 0)

private theorem encode_value (t s : ℕ) [NeZero s] (b : Bool) (a : ZMod t) (i : ZMod s) :
    (encode t s (b,a,i)).2.val = 2*i.val + if b then 1 else 0 := by
  have hi := ZMod.val_lt i
  have he : double s i = 2 * (i.val : ZMod (2*s)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i, double_nat]
  change (double s i + if b then 1 else 0).val = _
  rw [he]
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      using (ZMod.val_natCast_of_lt (show 2*i.val < 2*s by omega))
  · simpa only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using (ZMod.val_natCast_of_lt (show 2*i.val+1 < 2*s by omega))

theorem encode_bijective (t s : ℕ) [NeZero s] :
    Function.Bijective (encode t s) := by
  constructor
  · rintro ⟨b,a,i⟩ ⟨c,a',i'⟩ h
    have ha : a = a' := congrArg Prod.fst h
    have hv := congrArg (fun p : LiteralVertex t s => p.2.val) h
    change (encode t s (b,a,i)).2.val = (encode t s (c,a',i')).2.val at hv
    rw [encode_value, encode_value] at hv
    subst a'
    cases b <;> cases c <;> simp at hv
    · have hi : i.val = i'.val := by omega
      have hix : i = i' := by rw [← ZMod.natCast_zmod_val i, hi, ZMod.natCast_zmod_val]
      simp [hix]
    · omega
    · omega
    · have hi : i.val = i'.val := by omega
      have hix : i = i' := by rw [← ZMod.natCast_zmod_val i, hi, ZMod.natCast_zmod_val]
      simp [hix]
  · rintro ⟨a,j⟩
    have : NeZero (2*s) := ⟨by have := NeZero.ne s; omega⟩
    have hj := ZMod.val_lt j
    have hi : j.val/2 < s := by omega
    let b := decide (j.val % 2 = 1)
    refine ⟨(b,a,(j.val/2 : ℕ)), Prod.ext rfl ?_⟩
    have hv : (encode t s (b,a,(j.val/2 : ℕ))).2.val = j.val := by
      rw [encode_value, ZMod.val_natCast_of_lt hi]
      dsimp [b]
      by_cases hm : j.val % 2 = 1
      · simp [hm]; omega
      · simp [hm]; omega
    exact ZMod.val_injective _ hv

/-- In Definition 10 of Reyes–Dalfó–Fiol, arcs increment the position.
An undirected chord adds (1,c) at an even position and subtracts it at
an odd position. -/
def literalStep {t s : ℕ} (c : ℤ) (x : LiteralVertex t s) (chord : Bool) :
    LiteralVertex t s :=
  if chord then
    if x.2.val % 2 = 0 then (x.1+1,x.2+c) else (x.1-1,x.2-c)
  else (x.1,x.2+1)

theorem encode_step (t s : ℕ) [NeZero s] (d : ℤ) (a : Vertex (RingGroup t s)) (k : Bool) :
    encode t s (step (advance t s) (plusChord t s d) (minusChord t s d) a k) =
      literalStep (2*d+1) (encode t s a) k := by
  obtain ⟨b,g,i⟩ := a
  have hv : (encode t s (b,g,i)).2.val = 2*i.val + if b then 1 else 0 :=
    encode_value t s b g i
  cases b <;> cases k
  · simp [literalStep, encode, step]
  · have he : (encode t s (false,g,i)).2.val % 2 = 0 := by simp [hv]
    simp only [literalStep, ↓reduceIte, he]
    simp [encode, step, plusChord, map_add]
    ring
  · simp [literalStep, encode, step, advance, map_add]
    ring
  · have he : (encode t s (true,g,i)).2.val % 2 ≠ 0 := by simp only [hv, ↓reduceIte]; omega
    simp only [literalStep, ↓reduceIte, he]
    simp [encode, step, advance, plusChord, minusChord, sub_eq_add_neg, map_add]
    ring

def LiteralReach {t s : ℕ} (c : ℤ) : ℕ → LiteralVertex t s → LiteralVertex t s → Prop
  | 0, x, y => y = x
  | n+1, x, y => ∃ k, LiteralReach c n (literalStep c x k) y

theorem encode_reach (t s : ℕ) [NeZero s] (d : ℤ) (n : ℕ) (x y : Vertex (RingGroup t s)) :
    LiteralReach (2*d+1) n (encode t s x) (encode t s y) ↔
      Reach (advance t s) (plusChord t s d) (minusChord t s d) n x y := by
  induction n generalizing x with
  | zero =>
      change encode t s y = encode t s x ↔ y = x
      exact ⟨fun h => (encode_bijective t s).1 h, congrArg (encode t s)⟩
  | succ n ih =>
      simp only [LiteralReach, Reach, ← encode_step, ih]

def LiteralDiamLE (t s : ℕ) (c : ℤ) (N : ℕ) : Prop :=
  ∀ x y : LiteralVertex t s, ∃ n ≤ N, LiteralReach c n x y

def LiteralDiameter (t s : ℕ) (c : ℤ) (N : ℕ) : Prop :=
  LiteralDiamLE t s c N ∧ ∀ M < N, ¬ LiteralDiamLE t s c M

theorem literal_diam_iff (t s : ℕ) [NeZero s] (d : ℤ) (N : ℕ) :
    LiteralDiamLE t s (2*d+1) N ↔
      DiamLE (advance t s) (plusChord t s d) (minusChord t s d) N := by
  constructor
  · intro h x y
    obtain ⟨n, hn, w⟩ := h (encode t s x) (encode t s y)
    exact ⟨n, hn, (encode_reach t s d n x y).mp w⟩
  · intro h a b
    obtain ⟨x,rfl⟩ := (encode_bijective t s).2 a
    obtain ⟨y,rfl⟩ := (encode_bijective t s).2 b
    obtain ⟨n,hn,w⟩ := h x y
    exact ⟨n,hn,(encode_reach t s d n x y).mpr w⟩

theorem literal_even_diam_iff (t s : ℕ) [NeZero s] (d : ℤ) (r : ℕ) :
    LiteralDiamLE t s (2*d+1) (2*(r+1)) ↔
      Covers (plusChord t s d) (minusChord t s d) (r+1) r ∧
      Covers (plusChord t s d) (minusChord t s d) r (r+1) :=
  (literal_diam_iff t s d _).trans (diam_even_iff _ _ _ (voltage_balance t s d) r)


end MixedRing

namespace MixedChordalRing

open Finset
open scoped Classical

abbrev Point := ℤ × ℤ

noncomputable def box (a b : ℤ) : Finset Point := Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b

theorem mem_box {a b : ℤ} {p : Point} : p ∈ box a b ↔
    0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b := by
  simp [box, and_assoc]

theorem box_card (a b : ℤ) : (box a b).card = a.toNat * b.toNat := by
  simp [box, Int.card_Ico]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def projection (u v : G) : Point →+ G where
  toFun p := p.1 • u + p.2 • v
  map_zero' := by simp
  map_add' p q := by
    change (p.1+q.1) • u + (p.2+q.2) • v = _
    simp only [add_zsmul]
    ac_rfl

noncomputable def kernelPairs (f : Point →+ G) (r : ℤ) : Finset Point :=
  (Icc (1 : ℤ) r ×ˢ Icc (1 : ℤ) r).filter (fun p => f (p.1,-p.2) = 0)

omit [Fintype G] in
theorem mem_kernelPairs {f : Point →+ G} {r : ℤ} {p : Point} : p ∈ kernelPairs f r ↔
    1 ≤ p.1 ∧ p.1 ≤ r ∧ 1 ≤ p.2 ∧ p.2 ≤ r ∧ f (p.1,-p.2) = 0 := by
  simp [kernelPairs, and_assoc]

theorem exterior_le_kernel (f : Point →+ G) (r : ℤ)
    (hA : ∀ z : G, ∃ p ∈ box (r+1) r, f p = z)
    (hB : ∀ z : G, ∃ p ∈ box r (r+1), f p = z) :
    Fintype.card G ≤ ((box r r).image f).card + (kernelPairs f r).card := by
  classical
  let M := univ \ (box r r).image f
  have hnone (z : M) : (z : G) ∉ (box r r).image f := (mem_sdiff.mp z.property).2
  have hy (z : M) : ∃ y : ℤ, 0 ≤ y ∧ y < r ∧ f (r,y) = z := by
    obtain ⟨⟨a,b⟩, hp, h⟩ := hA (z : G)
    obtain ⟨h0,ha,h1,hb⟩ := mem_box.mp hp
    have ha' : a = r := by
      by_contra hn
      exact hnone z (mem_image.mpr ⟨(a,b), mem_box.mpr ⟨h0, by dsimp at ha; omega, h1, hb⟩, h⟩)
    exact ⟨b,h1,hb,ha' ▸ h⟩
  have hx (z : M) : ∃ x : ℤ, 0 ≤ x ∧ x < r ∧ f (x,r) = z := by
    obtain ⟨⟨a,b⟩, hp, h⟩ := hB (z : G)
    obtain ⟨h0,ha,h1,hb⟩ := mem_box.mp hp
    have hb' : b = r := by
      by_contra hn
      exact hnone z (mem_image.mpr ⟨(a,b), mem_box.mpr ⟨h0, ha, h1, by dsimp at hb; omega⟩, h⟩)
    exact ⟨a,h0,ha,hb' ▸ h⟩
  choose x hx0 hxr hxz using hx
  choose y hy0 hyr hyz using hy
  let e : M → (kernelPairs f r) := fun z => ⟨(r-x z,r-y z), mem_kernelPairs.mpr (by
    refine ⟨by dsimp; have := hxr z; omega, by dsimp; have := hx0 z; omega,
      by dsimp; have := hyr z; omega, by dsimp; have := hy0 z; omega, ?_⟩
    change f (r-x z,-(r-y z)) = 0
    have he : (r-x z,-(r-y z)) = (r,y z) - (x z,r) := by
      apply Prod.ext <;> simp
    rw [he, map_sub, hxz z, hyz z, sub_self])⟩
  have hi : Function.Injective e := by
    intro z z' h
    have hy' := congrArg (fun p : kernelPairs f r => p.val.2) h
    change r-y z = r-y z' at hy'
    have he : y z = y z' := by omega
    apply Subtype.ext
    rw [← hyz z, ← hyz z', he]
  have hc := Fintype.card_le_of_injective e hi
  simp only [Fintype.card_coe] at hc
  dsimp [M] at hc
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hc
  omega

private theorem card_le_of_rect_periods (f : Point →+ G) (surj : Function.Surjective f)
    {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hA : f (a,c) = 0) (hB : f (0,b) = 0) :
    Fintype.card G ≤ a.toNat * b.toNat := by
  classical
  have him : (box a b).image f = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨⟨x,y⟩,hxy⟩ := surj z
    let y' := y - (x/a)*c
    let p : Point := (x%a,y')
    have hp : p = (x,y) - (x/a) • (a,c) := by
      apply Prod.ext
      · change x%a = x - (x/a)*a
        have h := Int.emod_add_ediv_mul x a
        omega
      · rfl
    have hfp : f p = z := by rw [hp,map_sub,map_zsmul,hA,zsmul_zero,sub_zero,hxy]
    let q : Point := (x%a,y'%b)
    have hq : q = p - (y'/b) • (0,b) := by
      apply Prod.ext
      · change x%a = x%a - (y'/b)*0
        simp
      · change y'%b = y' - (y'/b)*b
        have h := Int.emod_add_ediv_mul y' b
        omega
    refine mem_image.mpr ⟨q, mem_box.mpr ⟨Int.emod_nonneg _ (ne_of_gt ha), Int.emod_lt_of_pos _ ha,
      Int.emod_nonneg _ (ne_of_gt hb), Int.emod_lt_of_pos _ hb⟩, ?_⟩
    rw [hq,map_sub,map_zsmul,hB,zsmul_zero,sub_zero,hfp]
  have h := card_image_le (s:=box a b) (f:=f)
  rwa [him,card_univ,box_card] at h

theorem card_le_det (f : Point →+ G) (surj : Function.Surjective f)
    {a b c d : ℤ} (ha : 0 < a) (hA : f (a,-b) = 0) (hB : f (c,-d) = 0)
    (hdet : c*b-a*d ≠ 0) : Fintype.card G ≤ (c*b-a*d).natAbs := by
  let g := Int.gcd a c
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left c (ne_of_gt ha)
  obtain ⟨A,hA'⟩ := Int.gcd_dvd_left a c
  obtain ⟨C,hC'⟩ := Int.gcd_dvd_right a c
  change a = (g:ℤ)*A at hA'
  change c = (g:ℤ)*C at hC'
  let α := Int.gcdA a c
  let β := Int.gcdB a c
  let h : ℤ := α*(-b)+β*(-d)
  let v : ℤ := A*(-d)-C*(-b)
  have hH : ((g:ℤ),h) = α • (a,-b) + β • (c,-d) := by
    apply Prod.ext
    · change (g:ℤ) = α*a+β*c
      simpa [g,α,β,mul_comm] using Int.gcd_eq_gcd_ab a c
    · rfl
  have hV : (0,v) = A • (c,-d) - C • (a,-b) := by
    apply Prod.ext
    · change (0:ℤ) = A*c-C*a
      linear_combination -A*hC' + C*hA'
    · rfl
  have hh : f ((g:ℤ),h) = 0 := by rw [hH, map_add, map_zsmul, map_zsmul, hA, hB]; simp
  have hv : f (0,v) = 0 := by rw [hV, map_sub, map_zsmul, map_zsmul, hA, hB]; simp
  have he : (g:ℤ)*v = c*b-a*d := by
    change (g:ℤ)*(A*(-d)-C*(-b)) = c*b-a*d
    linear_combination d*hA' - b*hC'
  have hv0 : v ≠ 0 := by intro hzero; simp [hzero] at he; exact hdet he.symm
  have haV : f (0,(v.natAbs:ℤ)) = 0 := by
    by_cases hnn : 0 ≤ v
    · simpa [Int.natAbs_of_nonneg hnn] using hv
    · have hneg : (v.natAbs:ℤ) = -v := by rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
      rw [hneg]
      have heq : ((0:ℤ),-v) = -((0:ℤ),v) := by simp
      rw [heq,map_neg,hv,neg_zero]
  have hm := card_le_of_rect_periods f surj (show 0 < (g:ℤ) by exact_mod_cast hg)
    (show 0 < (v.natAbs:ℤ) by exact_mod_cast Int.natAbs_pos.mpr hv0) hh haV
  have hc := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hc
  rwa [Int.toNat_natCast, Int.toNat_natCast, hc] at hm

private theorem kernel_collinear (f : Point →+ G) (surj : Function.Surjective f) (r : ℕ)
    (hbig : r^2+1 < Fintype.card G) {p q : Point} (hp : p ∈ kernelPairs f r) (hq : q ∈ kernelPairs f r) :
    p.1*q.2 = p.2*q.1 := by
  obtain ⟨pa,pa',pb,pb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨qa,qa',qb,qb',hfq⟩ := mem_kernelPairs.mp hq
  by_contra hne
  have hdet : q.1*p.2-p.1*q.2 ≠ 0 := by intro h; apply hne; nlinarith only [h]
  have h := card_le_det f surj (show 0 < p.1 by omega) hfp hfq hdet
  have hpq0 : 0 < p.1*q.2 := mul_pos (by omega) (by omega)
  have hqp0 : 0 < q.1*p.2 := mul_pos (by omega) (by omega)
  have hpq : p.1*q.2 ≤ (r:ℤ)^2 := by
    calc
      p.1*q.2 ≤ (r:ℤ)*q.2 := mul_le_mul_of_nonneg_right pa' (by omega)
      _ ≤ (r:ℤ)*(r:ℤ) := mul_le_mul_of_nonneg_left qb' (by positivity)
      _ = _ := by ring
  have hqp : q.1*p.2 ≤ (r:ℤ)^2 := by
    calc
      q.1*p.2 ≤ (r:ℤ)*p.2 := mul_le_mul_of_nonneg_right qa' (by omega)
      _ ≤ (r:ℤ)*(r:ℤ) := mul_le_mul_of_nonneg_left pb' (by positivity)
      _ = _ := by ring
  have ha : ((q.1*p.2-p.1*q.2).natAbs : ℤ) < (r:ℤ)^2 := by
    by_cases ht : 0 ≤ q.1*p.2-p.1*q.2
    · rw [Int.natAbs_of_nonneg ht]; omega
    · rw [Int.natCast_natAbs,abs_of_nonpos (by omega : q.1*p.2-p.1*q.2 ≤ 0)]; omega
  have hb : (q.1*p.2-p.1*q.2).natAbs < r^2 := by exact_mod_cast ha
  omega

omit [Fintype G] in
theorem kernel_multiple (f : Point →+ G) (r : ℤ) {p q : Point}
    (hp : p ∈ kernelPairs f r) (hq : q ∈ kernelPairs f r)
    (hmin : ∀ q ∈ kernelPairs f r, p.1 ≤ q.1)
    (hcol : p.1*q.2 = p.2*q.1) :
    q.1 = (q.1/p.1)*p.1 ∧ q.2 = (q.1/p.1)*p.2 := by
  obtain ⟨pa,pa',pb,pb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨qa,qa',qb,qb',hfq⟩ := mem_kernelPairs.mp hq
  let k := q.1/p.1
  let a := q.1-k*p.1
  let b := q.2-k*p.2
  have ha : 0 ≤ a ∧ a < p.1 := by
    have hrem := Int.emod_add_ediv_mul q.1 p.1
    have hnon := Int.emod_nonneg q.1 (show p.1 ≠ 0 by omega)
    have hlt := Int.emod_lt_of_pos q.1 (show 0 < p.1 by omega)
    dsimp [a,k]
    omega
  have hab : p.1*b = p.2*a := by
    dsimp [a,b]
    linear_combination hcol
  by_cases haz : a = 0
  · have hbz : b = 0 := by
      have h := hab
      rw [haz, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by omega)
    dsimp [a,b,k] at haz hbz
    omega
  · have hapos : 0 < a := by omega
    have hbpos : 0 < b := (mul_pos_iff_of_pos_left (show 0 < p.1 by omega)).mp (by
      rw [hab]; exact mul_pos (by omega) hapos)
    have hb' : b < p.2 := by
      have hlt : p.2*a < p.2*p.1 := mul_lt_mul_of_pos_left ha.2 (by omega)
      have hb'' : p.1*b < p.1*p.2 := by rw [hab,mul_comm p.1 p.2]; exact hlt
      exact lt_of_mul_lt_mul_left hb'' (by omega)
    have he : (a,-b) = (q.1,-q.2) - k • (p.1,-p.2) := by
      apply Prod.ext
      · rfl
      · change -(q.2-k*p.2) = -q.2-k*(-p.2)
        ring
    have hf : f (a,-b) = 0 := by rw [he,map_sub,map_zsmul,hfp,hfq,zsmul_zero,sub_self]
    have hmem : (a,b) ∈ kernelPairs f r := mem_kernelPairs.mpr ⟨by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, hf⟩
    have hle : p.1 ≤ a := hmin (a,b) hmem
    omega

theorem card_le_of_quotients (S : Finset Point) (q : Point → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (inj : Set.InjOn q ↑S) (bound : ∀ p ∈ S, 1 ≤ q p ∧ q p ≤ M) : (S.card : ℤ) ≤ M := by
  have hsub : S.image q ⊆ Icc (1:ℤ) M := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr (bound a ha)
  have h := card_le_card hsub
  rw [card_image_of_injOn inj] at h
  have h' : (S.card : ℤ) ≤ ((Icc (1:ℤ) M).card : ℤ) := by exact_mod_cast h
  rw [Int.card_Icc_of_le (a:=1) (b:=M) (by omega)] at h'
  omega

omit [Fintype G] in
theorem square_image_reduce (f : Point →+ G) (r a b : ℤ)
    (ha : 1 ≤ a ∧ a ≤ r) (hb : 1 ≤ b ∧ b ≤ r) (hp : f (a,-b) = 0) :
    (((box r r).image f).card : ℤ) ≤ r^2-(r-a)*(r-b) := by
  classical
  let S := box r r
  let D := Ico a r ×ˢ Ico 0 (r-b)
  have hsub : D ⊆ S := by
    intro p h
    simp only [D,mem_product,mem_Ico] at h
    exact mem_box.mpr ⟨by omega,h.1.2,h.2.1,by omega⟩
  have him : (S \ D).image f = S.image f := by
    apply subset_antisymm (image_subset_image sdiff_subset)
    intro z hz
    obtain ⟨p,hpS,hfz⟩ := mem_image.mp hz
    let T := S.filter (fun q => f q = z)
    obtain ⟨q,hq,hmin⟩ := exists_min_image T Prod.fst ⟨p,mem_filter.mpr ⟨hpS,hfz⟩⟩
    rcases mem_filter.mp hq with ⟨hqS,hqz⟩
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hqS,?_⟩,hqz⟩
    intro hqD
    simp only [D,mem_product,mem_Ico] at hqD
    have hq' : q-(a,-b) ∈ T := mem_filter.mpr ⟨mem_box.mpr (by
      change 0 ≤ q.1-a ∧ q.1-a < r ∧ 0 ≤ q.2-(-b) ∧ q.2-(-b) < r
      omega), by rw [map_sub,hp,sub_zero,hqz]⟩
    have hm : q.1 ≤ q.1-a := hmin _ hq'
    omega
  have hD : (D.card : ℤ) = (r-a)*(r-b) := by
    simp only [D,card_product,Nat.cast_mul]
    rw [Int.card_Ico_of_le (a:=a) (b:=r) ha.2,
      Int.card_Ico_of_le (a:=0) (b:=r-b) (by omega),sub_zero]
  have hS : (S.card : ℤ) = r^2 := by
    dsimp [S]
    rw [box_card,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ r),pow_two]
  have hn := card_image_le (s:=S \ D) (f:=f)
  rw [him,card_sdiff_of_subset hsub] at hn
  have hc : ((S.image f).card : ℤ) ≤ ((S.card-D.card : ℕ) : ℤ) := by exact_mod_cast hn
  rw [Int.ofNat_sub (card_le_card hsub),hS,hD] at hc
  exact hc

-- A least-first-coordinate kernel vector generates an eligible ray.
-- The number of its eligible points is bounded in each coordinate.
omit [Fintype G] in
theorem kernel_ray_bounds (f : Point →+ G) (r : ℤ) {p : Point}
    (hp : p ∈ kernelPairs f r) (hmin : ∀ q ∈ kernelPairs f r, p.1 ≤ q.1)
    (hcol : ∀ q ∈ kernelPairs f r, p.1*q.2 = p.2*q.1) :
    ((kernelPairs f r).card : ℤ)*p.1 ≤ r ∧ ((kernelPairs f r).card : ℤ)*p.2 ≤ r := by
  classical
  let K := kernelPairs f r
  obtain ⟨ha,ha',hb,hb',hfp⟩ := mem_kernelPairs.mp hp
  have hm (q : Point) (hq : q ∈ K) : q.1 = (q.1/p.1)*p.1 ∧ q.2 = (q.1/p.1)*p.2 :=
    kernel_multiple f r hp hq hmin (hcol q hq)
  let qval : Point → ℤ := fun q => q.1/p.1
  have hi : Set.InjOn qval ↑K := by
    intro a ha' b hb' he
    rcases hm a ha' with ⟨ha₁,ha₂⟩
    rcases hm b hb' with ⟨hb₁,hb₂⟩
    change a.1/p.1 = b.1/p.1 at he
    exact Prod.ext (ha₁.trans ((congrArg (fun n => n*p.1) he).trans hb₁.symm))
      (ha₂.trans ((congrArg (fun n => n*p.2) he).trans hb₂.symm))
  have hpos (q : Point) (hq : q ∈ K) : 1 ≤ qval q := by
    rcases hm q hq with ⟨hqx,_⟩
    have hqpos := (mem_kernelPairs.mp hq).1
    change 1 ≤ q.1/p.1
    by_contra! hn
    have hn' : q.1/p.1 ≤ 0 := by omega
    have hh := mul_nonpos_of_nonpos_of_nonneg hn' (show 0 ≤ p.1 by omega)
    omega
  have hxa : (K.card:ℤ)*p.1 ≤ r := by
    refine (Int.le_ediv_iff_mul_le (by omega)).mp (card_le_of_quotients K qval (r/p.1)
      (Int.ediv_nonneg (by omega) (by omega)) hi ?_)
    intro q hq
    refine ⟨hpos q hq, (Int.le_ediv_iff_mul_le (by omega)).mpr ?_⟩
    change (q.1/p.1)*p.1 ≤ r
    rw [← (hm q hq).1]
    exact (mem_kernelPairs.mp hq).2.1
  have hyb : (K.card:ℤ)*p.2 ≤ r := by
    refine (Int.le_ediv_iff_mul_le (by omega)).mp (card_le_of_quotients K qval (r/p.2)
      (Int.ediv_nonneg (by omega) (by omega)) hi ?_)
    intro q hq
    refine ⟨hpos q hq, (Int.le_ediv_iff_mul_le (by omega)).mpr ?_⟩
    change (q.1/p.1)*p.2 ≤ r
    rw [← (hm q hq).2]
    exact (mem_kernelPairs.mp hq).2.2.2.1
  exact ⟨hxa,hyb⟩

/-- If both complementary rectangles cover the finite quotient, its order is
at most one more than the cardinality of their common square. -/
theorem rectangle_cover_upper (u v : G) (r : ℕ) (hr : 2 ≤ r)
    (hA : ∀ z : G, ∃ i ≤ r, ∃ j < r, i • u + j • v = z)
    (hB : ∀ z : G, ∃ i < r, ∃ j ≤ r, i • u + j • v = z) : Fintype.card G ≤ r^2+1 := by
  classical
  let f := projection u v
  have hA' : ∀ z : G, ∃ p ∈ box ((r:ℤ)+1) (r:ℤ), f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,h⟩ := hA z
    exact ⟨((i:ℤ),(j:ℤ)),mem_box.mpr (by dsimp; omega),by simpa [f,projection] using h⟩
  have hB' : ∀ z : G, ∃ p ∈ box (r:ℤ) ((r:ℤ)+1), f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,h⟩ := hB z
    exact ⟨((i:ℤ),(j:ℤ)),mem_box.mpr (by dsimp; omega),by simpa [f,projection] using h⟩
  have surj : Function.Surjective f := fun z => by obtain ⟨p,_,hp⟩ := hA' z; exact ⟨p,hp⟩
  let K := kernelPairs f r
  have hext : Fintype.card G ≤ ((box (r:ℤ) r).image f).card + K.card :=
    exterior_le_kernel f r hA' hB'
  by_contra! hbig
  have hs : ((box (r:ℤ) r).image f).card ≤ r^2 := by
    simpa [box_card,pow_two] using (card_image_le (s:=box (r:ℤ) r) (f:=f))
  have hg : 2 ≤ K.card := by omega
  obtain ⟨p,hp,hmin⟩ := exists_min_image K Prod.fst (card_pos.mp (by omega))
  obtain ⟨ha,ha',hb,hb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨hxa,hyb⟩ := kernel_ray_bounds f r hp hmin
    (fun q hq => kernel_collinear f surj r hbig hp hq)
  have hg' : (2:ℤ) ≤ (K.card:ℤ) := by exact_mod_cast hg
  have hbounda : (K.card:ℤ)-1 ≤ (r:ℤ)-p.1 := by
    nlinarith only [hxa, mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ p.1-1 by omega)]
  have hboundb : (K.card:ℤ)-1 ≤ (r:ℤ)-p.2 := by
    nlinarith only [hyb, mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ p.2-1 by omega)]
  have hprod : ((K.card:ℤ)-1)^2 ≤ ((r:ℤ)-p.1)*((r:ℤ)-p.2) := by
    rw [pow_two]
    exact mul_le_mul hbounda hboundb (by omega) (by omega)
  have hcover : (Fintype.card G : ℤ) ≤ (((box (r:ℤ) r).image f).card : ℤ) + K.card := by exact_mod_cast hext
  have hbig' : (r:ℤ)^2+1 < (Fintype.card G : ℤ) := by exact_mod_cast hbig
  have hred := square_image_reduce f r p.1 p.2 ⟨ha,ha'⟩ ⟨hb,hb'⟩ hfp
  have hh := mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ (K.card:ℤ)-2 by omega)
  nlinarith only [hcover,hred,hbig',hprod,hh]


end MixedChordalRing

namespace MixedChordalRing

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- Two independent cross displacements allow each nonnegative representative
to be reduced into the square by a strictly decreasing linear weight. -/
theorem independent_cross_square (f : Point →+ G) (R : ℤ) {p q : Point}
    (hp : p ∈ kernelPairs f R) (hq : q ∈ kernelPairs f R) (hdet : p.2*q.1 < p.1*q.2)
    (z : G) (hrep : ∃ s : Point, 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ f s = z) :
    ∃ s ∈ box R R, f s = z := by
  classical
  obtain ⟨ha,haR,hb,hbR,hp0⟩ := mem_kernelPairs.mp hp
  obtain ⟨hc,hcR,hd,hdR,hq0⟩ := mem_kernelPairs.mp hq
  let weight (s : Point) := (p.2+q.2)*s.1+(p.1+q.1)*s.2
  have weight_nonneg (s : Point) (hx : 0 ≤ s.1) (hy : 0 ≤ s.2) : 0 ≤ weight s := by
    exact add_nonneg (mul_nonneg (by omega) hx) (mul_nonneg (by omega) hy)
  let good (n : ℕ) := ∃ s : Point, 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ f s = z ∧ weight s = (n:ℤ)
  have exists_good : ∃ n : ℕ, good n := by
    obtain ⟨s,hx,hy,hfz⟩ := hrep
    exact ⟨(weight s).toNat,s,hx,hy,hfz,(Int.toNat_of_nonneg (weight_nonneg s hx hy)).symm⟩
  obtain ⟨s,hx,hy,hfz,hs⟩ := Nat.find_spec exists_good
  have minimal (t : Point) (htx : 0 ≤ t.1) (hty : 0 ≤ t.2) (hft : f t = z) : weight s ≤ weight t := by
    have he := Int.toNat_of_nonneg (weight_nonneg t htx hty)
    have hl := Nat.find_min' exists_good (show good (weight t).toNat from ⟨t,htx,hty,hft,he.symm⟩)
    exact hs.trans_le ((Int.ofNat_le.mpr hl).trans_eq he)
  refine ⟨s,mem_box.mpr ⟨hx,?_,hy,?_⟩,hfz⟩
  · by_contra! h
    let t : Point := s - (p.1,-p.2)
    have htx : 0 ≤ t.1 := by change 0 ≤ s.1-p.1; omega
    have hty : 0 ≤ t.2 := by change 0 ≤ s.2-(-p.2); omega
    have hft : f t = z := by simp [t,hp0,hfz]
    have hmin := minimal t htx hty hft
    change (p.2+q.2)*s.1+(p.1+q.1)*s.2 ≤ (p.2+q.2)*(s.1-p.1)+(p.1+q.1)*(s.2-(-p.2)) at hmin
    nlinarith only [hmin,hdet]
  · by_contra! h
    let t : Point := s + (q.1,-q.2)
    have htx : 0 ≤ t.1 := by change 0 ≤ s.1+q.1; omega
    have hty : 0 ≤ t.2 := by change 0 ≤ s.2+(-q.2); omega
    have hft : f t = z := by simp [t,hq0,hfz]
    have hmin := minimal t htx hty hft
    change (p.2+q.2)*s.1+(p.1+q.1)*s.2 ≤ (p.2+q.2)*(s.1+q.1)+(p.1+q.1)*(s.2+(-q.2)) at hmin
    nlinarith only [hmin,hdet]

private theorem collinear_of_missing (f : Point →+ G) (R : ℤ)
    (z : G) (hz : z ∉ (box R R).image f)
    (hrep : ∃ s : Point, 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ f s = z)
    {p q : Point} (hp : p ∈ kernelPairs f R) (hq : q ∈ kernelPairs f R) :
    p.1*q.2 = p.2*q.1 := by
  rcases lt_trichotomy (p.2*q.1) (p.1*q.2) with hlt | he | hgt
  · exact (hz (mem_image.mpr (independent_cross_square f R hp hq hlt z hrep))).elim
  · exact he.symm
  · have h' : q.2*p.1 < q.1*p.2 := by simpa only [mul_comm q.2 p.1, mul_comm q.1 p.2] using hgt
    exact (hz (mem_image.mpr (independent_cross_square f R hq hp h' z hrep))).elim

variable [Fintype G]

/-- For an odd half-diameter near the square bound, a missing square residue
forces exactly one eligible cross displacement. -/
theorem unique_kernel_pair_of_missing (f : Point →+ G) (R : ℤ) (hr : 3 ≤ R)
    (hA : ∀ z : G, ∃ p ∈ box (R+1) R, f p = z)
    (hB : ∀ z : G, ∃ p ∈ box R (R+1), f p = z)
    (z : G) (hz : z ∉ (box R R).image f)
    (hbig : R^2-R+2 < (Fintype.card G:ℤ)) (hodd : R%2=1) :
    ∃ w, kernelPairs f R = {w} := by
  classical
  let S := (box R R).image f
  let K := kernelPairs f R
  have hSsub : S ⊂ (univ : Finset G) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, by
    intro h
    have hm : z ∈ S := by rw [h]; exact mem_univ _
    exact hz hm⟩
  have hS : S.card < Fintype.card G := by simpa using card_lt_card hSsub
  have hcover : Fintype.card G ≤ S.card + K.card := exterior_le_kernel f R hA hB
  have hg0 : 0 < K.card := by omega
  change ∃ w, K = {w}
  rw [← card_eq_one]
  by_contra hg1
  have hg2 : 2 ≤ K.card := by omega
  obtain ⟨p,hp,hmin⟩ := exists_min_image K Prod.fst (card_pos.mp hg0)
  have hrep : ∃ s : Point, 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ f s = z := by
    obtain ⟨s,hs,hfs⟩ := hA z
    obtain ⟨hx,_,hy,_⟩ := mem_box.mp hs
    exact ⟨s,hx,hy,hfs⟩
  obtain ⟨hx,hy⟩ := kernel_ray_bounds f R hp hmin (fun q hq => collinear_of_missing f R z hz hrep hp hq)
  obtain ⟨ha,haR,hb,hbR,hfp⟩ := mem_kernelPairs.mp hp
  have hgi : (2:ℤ) ≤ (K.card:ℤ) := by exact_mod_cast hg2
  have hgiR : (K.card:ℤ) ≤ R := by
    nlinarith only [hx,mul_nonneg (show 0 ≤ (K.card:ℤ) by positivity) (show 0 ≤ p.1-1 by omega)]
  have ha2 : 2*p.1 ≤ R := by
    exact (mul_le_mul_of_nonneg_right hgi (by omega : 0 ≤ p.1)).trans hx
  have hb2 : 2*p.2 ≤ R := by
    exact (mul_le_mul_of_nonneg_right hgi (by omega : 0 ≤ p.2)).trans hy
  have hlo : (R+1)^2 ≤ 4*((R-p.1)*(R-p.2)) := by
    have hla : R+1 ≤ 2*(R-p.1) := by omega
    have hlb : R+1 ≤ 2*(R-p.2) := by omega
    have ht := mul_le_mul hla hlb (by omega : 0 ≤ R+1) (by omega : 0 ≤ 2*(R-p.1))
    nlinarith only [ht]
  have hc : (Fintype.card G : ℤ) ≤ (S.card:ℤ)+K.card := by exact_mod_cast hcover
  have him := square_image_reduce f R p.1 p.2 ⟨ha,haR⟩ ⟨hb,hbR⟩ hfp
  change (S.card : ℤ) ≤ R^2-(R-p.1)*(R-p.2) at him
  nlinarith only [hc,him,hgiR,hlo,hbig,sq_nonneg (R-3)]


end MixedChordalRing

namespace MixedChordalRing

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def flip (f : Point →+ G) : Point →+ G where
  toFun p := f (p.2,p.1)
  map_zero' := f.map_zero
  map_add' x y := f.map_add (x.2,x.1) (y.2,y.1)

omit [Fintype G] in
private theorem flip_kernel (f : Point →+ G) (x y : ℤ) :
    flip f (x,-y) = 0 ↔ f (y,-x) = 0 := by
  change f (-y,x) = 0 ↔ f (y,-x) = 0
  rw [show ((-y,x) : Point) = -(y,-x) by simp, map_neg, neg_eq_zero]

omit [Fintype G] in
private theorem flip_singleton (f : Point →+ G) (r a b : ℤ)
    (h : kernelPairs f r = {(a,b)}) : kernelPairs (flip f) r = {(b,a)} := by
  ext ⟨x,y⟩
  have hrs : (x,y) ∈ kernelPairs (flip f) r ↔ (y,x) ∈ kernelPairs f r := by
    rw [mem_kernelPairs,mem_kernelPairs]
    dsimp
    rw [flip_kernel]
    tauto
  rw [hrs,h]
  simp only [mem_singleton, Prod.mk.injEq]
  tauto

omit [Fintype G] in
private theorem flip_cover (f : Point →+ G) (a b : ℤ)
    (h : ∀ z : G, ∃ p ∈ box a b, f p = z) :
    ∀ z : G, ∃ p ∈ box b a, flip f p = z := by
  intro z
  obtain ⟨⟨x,y⟩,hp,he⟩ := h z
  obtain ⟨hx,hxa,hy,hyb⟩ := mem_box.mp hp
  exact ⟨(y,x),mem_box.mpr ⟨hy,hyb,hx,hxa⟩,he⟩

omit [Fintype G] in
private theorem flip_missing (f : Point →+ G) (r : ℤ) (z : G)
    (h : z ∉ (box r r).image f) : z ∉ (box r r).image (flip f) := by
  intro hz
  obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp hz
  obtain ⟨hx,hxr,hy,hyr⟩ := mem_box.mp hp
  exact h (mem_image.mpr ⟨(y,x),mem_box.mpr ⟨hy,hyr,hx,hxr⟩,he⟩)

omit [Fintype G] in
private theorem edge_pair (f : Point →+ G) (r x y : ℤ)
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r)
    (he : f (r,y) = f (x,r)) : (r-x,r-y) ∈ kernelPairs f r := by
  apply mem_kernelPairs.mpr
  refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
  change f (r-x,-(r-y)) = 0
  have hv : ((r-x,-(r-y)) : Point) = (r,y)-(x,r) := by
    apply Prod.ext <;> simp
  rw [hv,map_sub,he,sub_self]

omit [Fintype G] in
private theorem missing_row (f : Point →+ G) (r : ℤ) (z : G)
    (hA : ∀ z : G, ∃ p ∈ box (r+1) r, f p = z)
    (hz : z ∉ (box r r).image f) : ∃ y, 0 ≤ y ∧ y < r ∧ f (r,y) = z := by
  obtain ⟨⟨x,y⟩,hp,he⟩ := hA z
  obtain ⟨hx,hxr,hy,hyr⟩ := mem_box.mp hp
  change 0 ≤ x at hx
  change x < r+1 at hxr
  have hxr' : x = r := by
    by_contra hne
    exact hz (mem_image.mpr ⟨(x,y),mem_box.mpr ⟨hx,by dsimp; omega,hy,hyr⟩,he⟩)
  subst x
  exact ⟨y,hy,hyr,he⟩

omit [Fintype G] in
private theorem missing_col (f : Point →+ G) (r : ℤ) (z : G)
    (hB : ∀ z : G, ∃ p ∈ box r (r+1), f p = z)
    (hz : z ∉ (box r r).image f) : ∃ x, 0 ≤ x ∧ x < r ∧ f (x,r) = z := by
  obtain ⟨x,hx,hxr,he⟩ := missing_row (flip f) r z (flip_cover f r (r+1) hB)
    (flip_missing f r z hz)
  exact ⟨x,hx,hxr,he⟩

omit [Fintype G] in
private theorem neighbor_kernel (f : Point →+ G) (r a b : ℤ)
    (ha : 2 ≤ a) (har : a ≤ r)
    (hA : ∀ z : G, ∃ p ∈ box (r+1) r, f p = z)
    (hK : kernelPairs f r = {(a,b)})
    (hz : f (r-a,r) ∉ (box r r).image f) :
    ∃ D, 1 ≤ D ∧ D ≤ r ∧ f (r-a+1,D) = 0 := by
  let t := r-a
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have htr : t+1 < r := by dsimp [t]; omega
  have hs : f (t+1,r) ∈ (box r r).image f := by
    by_contra! hmiss
    obtain ⟨y,hy,hyr,he⟩ := missing_row f r (f (t+1,r)) hA hmiss
    have hw := edge_pair f r (t+1) y ⟨by omega,htr⟩ ⟨hy,hyr⟩ he
    rw [hK,mem_singleton] at hw
    have hc : r-(t+1) = a := congrArg Prod.fst hw
    dsimp [t] at hc
    omega
  obtain ⟨⟨x,y⟩,hxy,hval⟩ := mem_image.mp hs
  obtain ⟨hx,hxr,hy,hyr⟩ := mem_box.mp hxy
  change 0 ≤ x at hx
  change x < r at hxr
  change 0 ≤ y at hy
  change y < r at hyr
  let C := t+1-x
  let D := r-y
  have hd0 : 1 ≤ D := by dsimp [D]; omega
  have hdr : D ≤ r := by dsimp [D]; omega
  have hc' : C ≤ t+1 := by dsimp [C]; omega
  have hzero : f (C,D) = 0 := by
    change f ((t+1,r)-(x,y)) = 0
    rw [map_sub,hval,sub_self]
  have hc0 : 0 ≤ C := by
    by_contra! hc
    have hh : (-C,D) ∈ kernelPairs f r := by
      apply mem_kernelPairs.mpr
      refine ⟨by dsimp; omega, by dsimp [C]; omega, hd0,hdr,?_⟩
      change f (-(C,D)) = 0
      rw [map_neg,hzero,neg_zero]
    rw [hK,mem_singleton] at hh
    have hae : -C = a := congrArg Prod.fst hh
    dsimp [C,t] at hae
    omega
  have hct : t < C := by
    by_contra! h
    apply hz
    have hm : (t-C,r-D) ∈ box r r := mem_box.mpr (by dsimp; omega)
    refine mem_image.mpr ⟨(t-C,r-D),hm,?_⟩
    change f ((t,r)-(C,D)) = f (t,r)
    rw [map_sub,hzero,sub_zero]
  have hC : C = t+1 := by omega
  exact ⟨D,hd0,hdr,hC ▸ hzero⟩

private theorem pos_det_lower (f : Point →+ G) (surj : Function.Surjective f)
    (a b C D : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ C) (hd : 0 < D)
    (hw : f (a,-b) = 0) (hp : f (C,D) = 0) :
    (Fintype.card G : ℤ) ≤ a*D+b*C := by
  have hpos : 0 < C*b-a*(-D) := by
    nlinarith only [mul_nonneg hc hb.le, mul_pos ha hd]
  have hh := card_le_det f surj ha hw (show f (C,-(-D)) = 0 by simpa using hp)
    (ne_of_gt hpos)
  have hh' : (Fintype.card G : ℤ) ≤ ((C*b-a*(-D)).natAbs : ℤ) := by exact_mod_cast hh
  rw [Int.natAbs_of_nonneg hpos.le] at hh'
  nlinarith only [hh']

private theorem affine_cap (r a b : ℤ) (hr : 3 ≤ r) (ha : 2 ≤ a) (har : a ≤ r)
    (hb : 2 ≤ b) (hbr : b ≤ r) :
    a*(r-b+1)+b*(r-a+1) ≤ r^2-r+2 := by
  by_cases h : 0 ≤ r+1-2*b
  · nlinarith only [mul_nonneg h (show 0 ≤ r-a by omega),
      mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ b-2 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ 2*b-(r+1) by omega) (show 0 ≤ a-2 by omega),
      mul_nonneg (show 0 ≤ r-3 by omega) (show 0 ≤ r-b by omega)]

theorem extremal_kernel_relations (f : Point →+ G) (r : ℤ) (hr : 3 ≤ r)
    (hA : ∀ z : G, ∃ p ∈ box (r+1) r, f p = z)
    (hB : ∀ z : G, ∃ p ∈ box r (r+1), f p = z)
    (z : G) (hz : z ∉ (box r r).image f) (w : Point)
    (hK : kernelPairs f r = {w}) (hbig : r^2-r+2 < (Fintype.card G : ℤ)) :
    (f (r,-1) = 0 ∧ f (1,r) = 0) ∨ (f (1,-r) = 0 ∧ f (r,1) = 0) := by
  obtain ⟨a,b⟩ := w
  have hw : (a,b) ∈ kernelPairs f r := by rw [hK]; simp
  obtain ⟨ha,har,hb,hbr,hcross⟩ := mem_kernelPairs.mp hw
  change 1 ≤ a at ha
  change a ≤ r at har
  change 1 ≤ b at hb
  change b ≤ r at hbr
  change f (a,-b) = 0 at hcross
  have surj : Function.Surjective f := fun z' => by
    obtain ⟨p,_,hp⟩ := hA z'
    exact ⟨p,hp⟩
  obtain ⟨x,hx,hxr,hxz⟩ := missing_col f r z hB hz
  obtain ⟨y,hy,hyr,hyz⟩ := missing_row f r z hA hz
  have he := edge_pair f r x y ⟨hx,hxr⟩ ⟨hy,hyr⟩ (hyz.trans hxz.symm)
  rw [hK,mem_singleton,Prod.mk.injEq] at he
  have hz1 : f (r-a,r) ∉ (box r r).image f := by
    have hx' : r-a = x := by omega
    rwa [hx',hxz]
  have hz2 : flip f (r-b,r) ∉ (box r r).image (flip f) := by
    have hy' : r-b = y := by omega
    have hh : flip f (r-b,r) = z := by rw [hy']; exact hyz
    rw [hh]
    exact flip_missing f r z hz
  have hv (ha2 : 2 ≤ a) := neighbor_kernel f r a b ha2 har hA hK hz1
  have hsw := flip_singleton f r a b hK
  have hh (hb2 : 2 ≤ b) := neighbor_kernel (flip f) r b a hb2 hbr
    (flip_cover f r (r+1) hB) hsw hz2
  have hone : a = 1 ∨ b = 1 := by
    by_contra! h
    obtain ⟨ha2,hb2⟩ := h
    obtain ⟨D,hd,hdr,hp⟩ := hv (by omega)
    obtain ⟨C,hc,hcr,hq⟩ := hh (by omega)
    change f (C,r-b+1) = 0 at hq
    have hpdet := pos_det_lower f surj a b (r-a+1) D (by omega) (by omega)
      (by omega) (by omega) hcross hp
    have hqdet := pos_det_lower f surj a b C (r-b+1) (by omega) (by omega)
      (by omega) (by omega) hcross hq
    have hbnd := affine_cap r a b hr (by omega) har (by omega) hbr
    have hd' : r-b+1 < D := by
      by_contra! hle
      have ht := mul_le_mul_of_nonneg_left hle (show 0 ≤ a by omega)
      linarith only [hpdet,hbnd,hbig,ht]
    have hc' : r-a+1 < C := by
      by_contra! hle
      have ht := mul_le_mul_of_nonneg_left hle (show 0 ≤ b by omega)
      nlinarith only [hqdet,hbnd,hbig,ht]
    have hw' : (C-(r-a+1),D-(r-b+1)) ∈ kernelPairs f r := by
      apply mem_kernelPairs.mpr
      refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
      have heq : ((C-(r-a+1),-(D-(r-b+1))) : Point) =
          (C,r-b+1)-(r-a+1,D) := by
        apply Prod.ext <;> simp
      change f (C-(r-a+1),-(D-(r-b+1))) = 0
      rw [heq,map_sub,hp,hq,sub_self]
    rw [hK,mem_singleton,Prod.mk.injEq] at hw'
    omega
  have hnotboth : ¬(a=1 ∧ b=1) := by
    rintro ⟨rfl,rfl⟩
    have hw' : ((2,2) : Point) ∈ kernelPairs f r := by
      apply mem_kernelPairs.mpr
      refine ⟨by norm_num,by dsimp; omega,by norm_num,by dsimp; omega,?_⟩
      change f (2,-2) = 0
      have heq : ((2,-2):Point) = (2:ℤ) • ((1,-1):Point) := by
        apply Prod.ext <;> norm_num
      rw [heq,map_zsmul,hcross,zsmul_zero]
    rw [hK,mem_singleton] at hw'
    norm_num at hw'
  rcases hone with ha1 | hb1
  · have hb2 : 2 ≤ b := by omega
    obtain ⟨C,hc,hcr,hq⟩ := hh hb2
    change f (C,r-b+1) = 0 at hq
    have hdet := pos_det_lower f surj a b C (r-b+1)
      (by omega) (by omega) (by omega) (by omega) hcross hq
    rw [ha1] at hdet
    have hb' : b = r := by
      by_contra! hne
      have hle := mul_le_mul_of_nonneg_right (show b ≤ r-1 by omega)
        (show 0 ≤ r-1 by omega)
      have hle' := mul_le_mul_of_nonneg_left hcr (show 0 ≤ b by omega)
      nlinarith only [hdet,hbig,hle,hle']
    have hc' : C = r := by
      by_contra! hne
      have hle := mul_le_mul_of_nonneg_left (show C ≤ r-1 by omega)
        (show 0 ≤ r by omega)
      rw [hb'] at hdet
      nlinarith only [hdet,hbig,hle]
    right
    subst a b C
    rw [show r-r+1=1 by omega] at hq
    exact ⟨hcross,hq⟩
  · have ha2 : 2 ≤ a := by omega
    obtain ⟨D,hd,hdr,hp⟩ := hv ha2
    have hdet := pos_det_lower f surj a b (r-a+1) D
      (by omega) (by omega) (by omega) (by omega) hcross hp
    rw [hb1] at hdet
    have ha' : a = r := by
      by_contra! hne
      have hle := mul_le_mul_of_nonneg_right (show a ≤ r-1 by omega)
        (show 0 ≤ r-1 by omega)
      have hle' := mul_le_mul_of_nonneg_left hdr (show 0 ≤ a by omega)
      nlinarith only [hdet,hbig,hle,hle']
    have hd' : D = r := by
      by_contra! hne
      have hle := mul_le_mul_of_nonneg_left (show D ≤ r-1 by omega)
        (show 0 ≤ r by omega)
      rw [ha'] at hdet
      nlinarith only [hdet,hbig,hle]
    left
    subst a b D
    rw [show r-r+1=1 by omega] at hp
    exact ⟨hcross,hp⟩


end MixedChordalRing

namespace MixedRing

section Cover

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A generator represents every element by a nonnegative coefficient below the group order. -/
private theorem bounded_generator (g : G) (generate : ∀ z : G, ∃ n : ℤ, n • g = z) (z : G) :
    ∃ k < Fintype.card G, k • g = z := by
  obtain ⟨n, hn⟩ := generate z
  let m := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  have hZeroNat : m • g = 0 := card_nsmul_eq_zero
  have hZero : (m : ℤ) • g = 0 := by simpa using hZeroNat
  let k := (n % (m : ℤ)).toNat
  have hNonnegative : 0 ≤ n % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hk : (k : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hNonnegative
  have hLt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  refine ⟨k, by exact_mod_cast hk ▸ hLt, ?_⟩
  have hRep : (n % (m : ℤ)) • g = n • g := by
    have h := congrArg (fun coefficient : ℤ => coefficient • g) (Int.emod_add_ediv_mul n (m : ℤ))
    change (n % (m : ℤ) + (n / (m : ℤ)) * (m : ℤ)) • g = n • g at h
    rw [add_zsmul, mul_zsmul, hZero, smul_zero, add_zero] at h
    exact h
  simpa [← hk, hn] using hRep

/-- With generators in ratio r, division by r fills the square except for the
single residue r², which has a representative on either remaining edge. -/
theorem covers_of_cyclic_ratio (u v : G) (r : ℕ) (hr : 1 ≤ r)
    (hCard : Fintype.card G = r*r+1) (hRatio : v = r • u)
    (hGenerate : ∀ z : G, ∃ n : ℤ, n • u = z) :
    Covers u v r (r-1) ∧ Covers u v (r-1) r := by
  have hRep (z : G) : ∃ k ≤ r*r, k • u = z := by
    obtain ⟨k, hk, hEq⟩ := bounded_generator u hGenerate z
    exact ⟨k, by omega, hEq⟩
  have hSmul (i j : ℕ) : i • u + j • v = (i + j*r) • u := by
    rw [hRatio, smul_smul, add_nsmul]
  have hCommon (k : ℕ) (hk : k < r*r) :
      ∃ i ≤ r-1, ∃ j ≤ r-1, i + j*r = k := by
    have hPos : 0 < r := by omega
    have hi := Nat.mod_lt k hPos
    have hj : k/r < r := (Nat.div_lt_iff_lt_mul hPos).mpr hk
    refine ⟨k%r, by omega, k/r, by omega, ?_⟩
    simpa [Nat.mul_comm] using Nat.mod_add_div k r
  constructor
  · intro z
    obtain ⟨k, hk, hEq⟩ := hRep z
    by_cases h : k = r*r
    · subst k
      refine ⟨r, le_rfl, r-1, le_rfl, ?_⟩
      have he : r + (r-1)*r = r*r := by
        calc
          r + (r-1)*r = (r-1)*r + 1*r := by simp [Nat.add_comm]
          _ = ((r-1)+1)*r := by rw [Nat.add_mul]
          _ = r*r := by rw [Nat.sub_add_cancel hr]
      rwa [hSmul, he]
    · obtain ⟨i, hi, j, hj, h⟩ := hCommon k (by omega)
      exact ⟨i, by omega, j, hj, by rwa [hSmul, h]⟩
  · intro z
    obtain ⟨k, hk, hEq⟩ := hRep z
    by_cases h : k = r*r
    · subst k
      exact ⟨0, Nat.zero_le _, r, le_rfl, by rw [hSmul, zero_add]; exact hEq⟩
    · obtain ⟨i, hi, j, hj, h⟩ := hCommon k (by omega)
      exact ⟨i, hi, j, by omega, by rwa [hSmul, h]⟩

private theorem covers_card (u v : G) {r : ℕ} (hr : 1 ≤ r) (h : Covers u v (r-1) (r-1)) :
    Fintype.card G ≤ r*r := by
  let f (p : Fin r × Fin r) := p.1.val • u + p.2.val • v
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨i, hi, j, hj, hEq⟩ := h z
    exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hEq⟩
  simpa using Fintype.card_le_of_surjective f surj

/-- The two rectangles prove the upper diameter bound, and the group order
rules out the smaller square. -/
theorem diam_of_extremal_cover (e u v : G) (r : ℕ) (hr : 1 ≤ r)
    (hBalance : e+u+v=0) (hCard : Fintype.card G = r*r+1)
    (hCover : Covers u v r (r-1) ∧ Covers u v (r-1) r) :
    DiamLE e u v (2*r) ∧ ∀ M < 2*r, ¬ DiamLE e u v M := by
  have hSucc : r-1+1 = r := Nat.sub_add_cancel hr
  constructor
  · simpa only [hSucc] using (diam_even_iff e u v hBalance (r-1)).mpr
      (by simpa only [hSucc] using hCover)
  · intro M hM hDiam
    have hPrevious : DiamLE e u v (2*(r-1)+1) := by
      intro x y
      obtain ⟨n, hn, hReach⟩ := hDiam x y
      exact ⟨n, by omega, hReach⟩
    have hSquare := covers_card u v hr (smaller_diam_cover e u v hBalance (r-1) hPrevious)
    omega

end Cover


end MixedRing

namespace MixedRing

private theorem ring_basis (t s : ℕ) (d : ℤ) :
    plusChord t s d - d • advance t s = ((1, 0) : RingGroup t s) := by
  ext <;> simp [plusChord, advance, zsmul_eq_mul]

/-- A common cyclic generator for both chord substitutions generates the
whole voltage group, since the chords recover its two coordinate vectors. -/
private theorem chord_generator {t s : ℕ} [NeZero t] [NeZero s] (d : ℤ) (g : RingGroup t s)
    (hu : plusChord t s d ∈ AddSubgroup.zmultiples g)
    (hv : minusChord t s d ∈ AddSubgroup.zmultiples g) :
    ∀ z : RingGroup t s, ∃ n : ℤ, n • g = z := by
  let subgroup := AddSubgroup.zmultiples g
  have he : advance t s ∈ subgroup := by
    have hb : advance t s = -(plusChord t s d + minusChord t s d) := by
      unfold minusChord
      abel
    rw [hb]
    exact subgroup.neg_mem (subgroup.add_mem hu hv)
  have hBasis : ((1, 0) : RingGroup t s) ∈ subgroup := by
    rw [← ring_basis t s d]
    exact subgroup.sub_mem hu (subgroup.zsmul_mem he d)
  rintro ⟨x, y⟩
  apply AddSubgroup.mem_zmultiples_iff.mp
  have hz : x.val • ((1, 0) : RingGroup t s) + y.val • advance t s = (x, y) := by
    ext <;> simp [advance]
  rw [← hz]
  exact subgroup.add_mem (subgroup.nsmul_mem hBasis x.val) (subgroup.nsmul_mem he y.val)

private theorem diam_literal_of_extremal_cover (t s : ℕ) [NeZero t] [NeZero s] (d : ℤ)
    (r : ℕ) (hr : 1 ≤ r) (hc : t*s = r*r+1)
    (hCover : Covers (plusChord t s d) (minusChord t s d) r (r-1) ∧
      Covers (plusChord t s d) (minusChord t s d) (r-1) r) :
    LiteralDiameter t s (2*d+1) (2*r) := by
  have hCard : Fintype.card (RingGroup t s) = r*r+1 := by
    simpa [Fintype.card_prod, ZMod.card] using hc
  obtain ⟨hUp, hDown⟩ := diam_of_extremal_cover (advance t s) (plusChord t s d) (minusChord t s d)
    r hr (voltage_balance t s d) hCard hCover
  exact ⟨(literal_diam_iff t s d _).mpr hUp, fun M hM h => hDown M hM ((literal_diam_iff t s d M).mp h)⟩

private theorem odd_chord_ratio (a : ℕ) :
    minusChord 2 (2*a*a+2*a+1) (a : ℤ) = (2*a+1) • plusChord 2 (2*a*a+2*a+1) (a : ℤ) := by
  apply Prod.ext
  · change -(1 : ZMod 2) - 0 = (2*a+1) • (1 : ZMod 2)
    rw [nsmul_eq_mul]
    have hTwo : (2 : ZMod 2) = 0 := by decide +kernel
    have hNeg : -(1 : ZMod 2) = 1 := by decide +kernel
    push_cast
    simp [hTwo, hNeg]
  · let s := 2*a*a+2*a+1
    change -((a : ℤ) : ZMod s) - 1 = (2*a+1) • ((a : ℤ) : ZMod s)
    rw [nsmul_eq_mul]
    have hZero : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
    dsimp only [s] at hZero ⊢
    push_cast at hZero ⊢
    linear_combination -hZero

/-- For odd radius r = 2a+1, two rings of length r²+1 and chord r
have diameter 2r. -/
theorem odd_extremizer (a : ℕ) :
    LiteralDiameter 2 (2*a*a+2*a+1) (2*(a : ℤ)+1) (2*(2*a+1)) := by
  let s := 2*a*a+2*a+1
  let r := 2*a+1
  have : NeZero s := ⟨by dsimp [s]; omega⟩
  let u := plusChord 2 s (a : ℤ)
  let v := minusChord 2 s (a : ℤ)
  have hRatio : v = r • u := odd_chord_ratio a
  have hc : 2*s = r*r+1 := by dsimp [s, r]; ring
  have hCard : Fintype.card (RingGroup 2 s) = r*r+1 := by
    simpa [Fintype.card_prod, ZMod.card] using hc
  have hu : u ∈ AddSubgroup.zmultiples u := AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  have hv : v ∈ AddSubgroup.zmultiples u :=
    hRatio ▸ (AddSubgroup.zmultiples u).nsmul_mem hu r
  have hGen := chord_generator (a : ℤ) u hu hv
  have hr : 1 ≤ r := by dsimp [r]; omega
  exact diam_literal_of_extremal_cover 2 s (a : ℤ) r hr hc
    (covers_of_cyclic_ratio u v r hr hCard hRatio hGen)

private theorem even_chord_ratio (a : ℕ) :
    plusChord 1 ((2*a)*(2*a)+1) ((a : ℤ)*(2*(a : ℤ)-1)) =
      (2*a) • minusChord 1 ((2*a)*(2*a)+1) ((a : ℤ)*(2*(a : ℤ)-1)) := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · let s := (2*a)*(2*a)+1
    change (((a : ℤ)*(2*(a : ℤ)-1) : ℤ) : ZMod s) =
      (2*a) • (-(((a : ℤ)*(2*(a : ℤ)-1) : ℤ) : ZMod s)-1)
    rw [nsmul_eq_mul]
    have hZero : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
    dsimp only [s] at hZero ⊢
    push_cast at hZero ⊢
    linear_combination (a : ZMod ((2*a)*(2*a)+1)) * hZero

private theorem covers_swap {G : Type*} [AddCommGroup G] {u v : G} {a b : ℕ}
    (h : Covers u v a b) : Covers v u b a := by
  intro z
  obtain ⟨i, hi, j, hj, hz⟩ := h z
  exact ⟨j, hj, i, hi, by simpa [add_comm] using hz⟩

/-- For even radius r = 2a, one ring of length 2(r²+1) and
chord r²−r+1 has diameter 2r. -/
theorem even_extremizer (a : ℕ) (ha : 1 ≤ a) :
    LiteralDiameter 1 ((2*a)*(2*a)+1) (2*((a : ℤ)*(2*(a : ℤ)-1))+1) (2*(2*a)) := by
  let s := (2*a)*(2*a)+1
  let r := 2*a
  let d : ℤ := (a : ℤ) * (2*(a : ℤ)-1)
  have : NeZero s := ⟨by dsimp [s]; omega⟩
  let u := plusChord 1 s d
  let v := minusChord 1 s d
  have hRatio : u = r • v := even_chord_ratio a
  have hc : 1*s = r*r+1 := by dsimp [s, r]; simp
  have hCard : Fintype.card (RingGroup 1 s) = r*r+1 := by
    simpa [Fintype.card_prod, ZMod.card] using hc
  have hv : v ∈ AddSubgroup.zmultiples v := AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  have hu : u ∈ AddSubgroup.zmultiples v :=
    hRatio ▸ (AddSubgroup.zmultiples v).nsmul_mem hv r
  have hGen := chord_generator d v hu hv
  have hr : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨h₁, h₂⟩ := covers_of_cyclic_ratio v u r hr hCard hRatio hGen
  exact diam_literal_of_extremal_cover 1 s d r hr hc ⟨covers_swap h₂, covers_swap h₁⟩

/-- The odd-radius construction in terms of the prescribed diameter. -/
theorem odd_radius_extremizer (r : ℕ) (hr : r % 2 = 1) :
    LiteralDiameter 2 ((r*r+1)/2) (r : ℤ) (2*r) := by
  let a := r/2
  have he : r = 2*a+1 := by dsimp [a]; omega
  rw [he]
  have hNumerator : (2*a+1)*(2*a+1)+1 = 2*(2*a*a+2*a+1) := by ring
  have hSize : ((2*a+1)*(2*a+1)+1)/2 = 2*a*a+2*a+1 := by omega
  push_cast
  simpa only [hSize] using odd_extremizer a

/-- The even-radius construction in terms of the prescribed diameter. -/
theorem even_radius_extremizer (r : ℕ) (hr : 2 ≤ r) (he : r % 2 = 0) :
    LiteralDiameter 1 (r*r+1) ((r : ℤ)*(r : ℤ)-(r : ℤ)+1) (2*r) := by
  let a := r/2
  have hA : 1 ≤ a := by dsimp [a]; omega
  have hEq : r = 2*a := by dsimp [a]; omega
  rw [hEq]
  push_cast
  convert even_extremizer a hA using 1
  ring


end MixedRing

namespace MixedRing

private def coefficient (w i j : ℕ) : ℤ := (j : ℤ) - (w : ℤ) * (i : ℤ)

/-- For negative coefficients use a multiple of w and its remainder.
A nonzero remainder moves to the next row of the square. -/
private theorem negative_coefficient (w n : ℕ) (hw : 0 < w) (hn : n ≤ w*w) :
    ∃ i ≤ w, ∃ j ≤ w, coefficient w i j = -(n : ℤ) := by
  have hRem := Nat.mod_lt n hw
  have hDecomp : n%w+w*(n/w) = n := Nat.mod_add_div n w
  have hDecompInt : ((n%w : ℕ) : ℤ) + (w : ℤ) * ((n/w : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast hDecomp
  by_cases hZero : n%w = 0
  · have hQ : n/w ≤ w := by
      calc
        n/w ≤ w*w/w := Nat.div_le_div_right hn
        _ = w := Nat.mul_div_cancel_left w hw
    refine ⟨n/w, hQ, 0, Nat.zero_le _, ?_⟩
    unfold coefficient
    simp only [hZero, Nat.cast_zero, zero_add] at hDecompInt
    omega
  · have hN : n < w*w := by
      by_contra hNot
      have he : n = w*w := by omega
      rw [he, Nat.mul_mod_right] at hZero
      exact hZero rfl
    have hQ := (Nat.div_lt_iff_lt_mul hw).mpr hN
    refine ⟨n/w+1, by omega, w-n%w, Nat.sub_le _ _, ?_⟩
    unfold coefficient
    push_cast [Nat.sub_le_iff_le_add, Nat.cast_sub hRem.le]
    linarith

private theorem square_coefficient {w r m k : ℕ} (hw : 0 < w) (hr : r = w+1)
    (hm : m = w*w+r+1) (hk : k < m) (hne : k ≠ r) :
    ∃ i ≤ w, ∃ j ≤ w, ((coefficient w i j : ℤ) : ZMod m) = (k : ZMod m) := by
  by_cases hSmall : k ≤ w
  · exact ⟨0, Nat.zero_le _, k, hSmall, by simp [coefficient]⟩
  · have hAbove : r < k := by omega
    let n := m-k
    have hN : n ≤ w*w := by dsimp [n]; omega
    obtain ⟨i, hi, j, hj, hCoeff⟩ := negative_coefficient w n hw hN
    refine ⟨i, hi, j, hj, ?_⟩
    have he : -(n : ℤ) = (k : ℤ) - (m : ℤ) := by dsimp [n]; omega
    rw [hCoeff, he]
    simp

private theorem square_misses_coefficient {w r m i j : ℕ} (hr : r = w+1)
    (hm : m = w*w+r+1) (hi : i ≤ w) (hj : j ≤ w) :
    ((coefficient w i j : ℤ) : ZMod m) ≠ (r : ZMod m) := by
  intro h
  let q := coefficient w i j
  have hHi : (i : ℤ) ≤ (w : ℤ) := by exact_mod_cast hi
  have hHj : (j : ℤ) ≤ (w : ℤ) := by exact_mod_cast hj
  have hMul : (w : ℤ) * (i : ℤ) ≤ (w : ℤ) * (w : ℤ) :=
    mul_le_mul_of_nonneg_left hHi (by positivity)
  have hMulPos : 0 ≤ (w : ℤ) * (i : ℤ) := by positivity
  have hQ : -((w : ℤ)*(w : ℤ)) ≤ q ∧ q ≤ (w : ℤ) := by dsimp [q, coefficient]; constructor <;> linarith
  have hMW : (m : ℤ) = (w : ℤ)*(w : ℤ)+(r : ℤ)+1 := by exact_mod_cast hm
  have hRW : (r : ℤ) = (w : ℤ)+1 := by exact_mod_cast hr
  let shift := (w : ℤ)*(w : ℤ)
  have hCong : ((q+shift : ℤ) : ZMod m) = (((r : ℤ)+shift : ℤ) : ZMod m) := by
    push_cast
    rw [show (q : ZMod m) = (r : ZMod m) from h]
  have hRem := (ZMod.intCast_eq_intCast_iff' (q+shift) ((r : ℤ)+shift) m).mp hCong
  dsimp [shift] at hRem
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by positivity) (by omega)] at hRem
  omega

private theorem opposite_rectangles {w r m : ℕ} (hw : 0 < w) (hr : r = w+1)
    (hm : m = w*w+r+1) (k : ℕ) (hk : k < m) :
    (∃ i ≤ r, ∃ j ≤ w, ((coefficient w i j : ℤ) : ZMod m) = (k : ZMod m)) ∧
    (∃ i ≤ w, ∃ j ≤ r, ((coefficient w i j : ℤ) : ZMod m) = (k : ZMod m)) := by
  by_cases he : k = r
  · subst k
    constructor
    · refine ⟨r, le_rfl, r-2, by omega, ?_⟩
      have hM : (m : ℤ) = (w : ℤ)*(w : ℤ)+(r : ℤ)+1 := by exact_mod_cast hm
      have hR : (r : ℤ) = (w : ℤ)+1 := by exact_mod_cast hr
      have hCoef : coefficient w r (r-2) = (r : ℤ)-(m : ℤ) := by
        unfold coefficient
        push_cast [Nat.cast_sub (show 2 ≤ r by omega)]
        rw [hM, hR]
        ring
      rw [hCoef]
      simp
    · exact ⟨0, Nat.zero_le _, r, le_rfl, by simp [coefficient]⟩
  · obtain ⟨i, hi, j, hj, hEq⟩ := square_coefficient hw hr hm hk he
    exact ⟨⟨i, by omega, j, hj, hEq⟩, ⟨i, hi, j, by omega, hEq⟩⟩

private theorem odd_single_coprime (a : ℕ) :
    (2*a+1).Coprime ((2*a+2)*(2*a+2)+(2*a+3)+1) := by
  rw [show (2*a+2)*(2*a+2)+(2*a+3)+1 = 4+(2*a+1)*(2*a+4) by ring,
    Nat.coprime_add_mul_left_right]
  have hOdd : Odd (2*a+1) := ⟨a, by omega⟩
  have hc := Nat.coprime_two_right.mpr hOdd
  simpa using hc.pow_right 2

/-- The sharp single-ring construction for odd r = 2a+3.
The square misses one residue, supplied by the extra row or extra column. -/
theorem odd_single_extremizer_parameter (a : ℕ) :
    ∃ d : ℤ, 1 < 2*d+1 ∧ 2*d+1 < 2*(((2*a+2)*(2*a+2)+(2*a+3)+1 : ℕ) : ℤ)-1 ∧
      LiteralDiameter 1 ((2*a+2)*(2*a+2)+(2*a+3)+1) (2*d+1) (2*(2*a+3)) := by
  let w := 2*a+2
  let r := 2*a+3
  let m := w*w+r+1
  let q := 2*a+1
  have hw : 0 < w := by dsimp [w]; omega
  have hr : r = w+1 := rfl
  have hq : q+1 = w := rfl
  have hm : m = w*w+r+1 := rfl
  have hmPositive : 0 < m := by dsimp [m]; omega
  have : NeZero m := ⟨hmPositive.ne'⟩
  let qUnit := ZMod.unitOfCoprime q (odd_single_coprime a)
  let v : ZMod m := (qUnit⁻¹ : (ZMod m)ˣ)
  have hV : (q : ZMod m) * v = 1 := by
    rw [← ZMod.coe_unitOfCoprime q (odd_single_coprime a)]
    exact congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) (mul_inv_cancel qUnit)
  have hV' : v * (q : ZMod m) = 1 := by simpa [mul_comm] using hV
  let u : ZMod m := -1-v
  let d : ℤ := u.val
  have hd : (d : ZMod m) = u := by simp [d]
  let plus := plusChord 1 m d
  let minus := minusChord 1 m d
  have hPlus : plus.2 = u := hd
  have hMinus : minus.2 = v := by
    change -(d : ZMod m)-1 = v
    rw [hd]
    dsimp [u]
    ring
  have hW : (w : ZMod m) = (q : ZMod m)+1 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod m)) hq.symm
  have hU : u = -((w : ZMod m)*v) := by
    rw [hW, add_mul, hV, one_mul]
    dsimp [u]
    ring
  have hCoeff (i j : ℕ) : (i • plus + j • minus).2 = (coefficient w i j : ZMod m)*v := by
    change i • plus.2 + j • minus.2 = _
    rw [hPlus, hMinus, hU, nsmul_eq_mul, nsmul_eq_mul]
    push_cast [coefficient]
    ring
  have hCover (x y : ℕ) (h : ∀ k < m, ∃ i ≤ x, ∃ j ≤ y,
      ((coefficient w i j : ℤ) : ZMod m) = (k : ZMod m)) : Covers plus minus x y := by
    intro z
    let k := (z.2 * (q : ZMod m)).val
    have hk : k < m := ZMod.val_lt _
    obtain ⟨i, hi, j, hj, hWord⟩ := h k hk
    refine ⟨i, hi, j, hj, Prod.ext (Subsingleton.elim _ _) ?_⟩
    rw [hCoeff, hWord]
    simp [k, mul_assoc, hV]
  have cover₁ : Covers plus minus r w := hCover r w (fun k hk => (opposite_rectangles hw hr hm k hk).1)
  have cover₂ : Covers plus minus w r := hCover w r (fun k hk => (opposite_rectangles hw hr hm k hk).2)
  have hSquare : ¬ Covers plus minus w w := by
    intro h
    obtain ⟨i, hi, j, hj, hRepresent⟩ := h (0, (r : ZMod m)*v)
    have hz := congrArg Prod.snd hRepresent
    change (i • plus + j • minus).2 = (r : ZMod m)*v at hz
    rw [hCoeff] at hz
    have hCancel := congrArg (fun t : ZMod m => t * (q : ZMod m)) hz
    exact square_misses_coefficient hr hm hi hj (by simpa [mul_assoc,hV'] using hCancel)
  have hr' : w+1 = r := hr.symm
  have hModel : LiteralDiameter 1 m (2*d+1) (2*r) := by
    constructor
    · have hUp := (literal_even_diam_iff 1 m d w).mpr ⟨by simpa only [hr'] using cover₁,
          by simpa only [hr'] using cover₂⟩
      simpa only [hr'] using hUp
    · intro N hN hDiam
      have hSmall := (literal_diam_iff 1 m d N).mp hDiam
      have hPrevious : DiamLE (advance 1 m) plus minus (2*w+1) := by
        intro x y
        obtain ⟨n, hn, hReach⟩ := hSmall x y
        exact ⟨n, by omega, hReach⟩
      exact hSquare (smaller_diam_cover (advance 1 m) plus minus (voltage_balance 1 m d) w hPrevious)
  have hdlt : u.val < m := ZMod.val_lt _
  have hOne : (1 : ZMod m) ≠ 0 := by
    intro h
    have hVal := ZMod.val_one'' (show m ≠ 1 by dsimp [m,r]; omega)
    simp [h] at hVal
  have hVne : v ≠ 0 := by
    intro h
    exact hOne (by simpa [h] using hV.symm)
  have hWcast : (w : ZMod m) ≠ 0 := by
    intro h
    have hLt : w < m := by dsimp [m]; omega
    have hVal := ZMod.val_natCast_of_lt hLt
    simp [h] at hVal
  have hUne : u ≠ 0 := by
    intro h
    have hz := congrArg (fun t : ZMod m => t*(q : ZMod m)) h
    rw [hU] at hz
    exact hWcast (by simpa [mul_assoc,hV'] using hz)
  have hdpos : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hUne)
  have hdend : u.val+1 < m := by
    by_contra h
    have hEnd : u.val+1 = m := by omega
    have hCast : ((u.val+1 : ℕ) : ZMod m) = 0 := by rw [hEnd, ZMod.natCast_self]
    have hAdd : u+1 = 0 := by simpa using hCast
    have hNeg : u+1 = -v := by dsimp [u]; abel
    rw [hNeg] at hAdd
    exact hVne (neg_eq_zero.mp hAdd)
  exact ⟨d, by dsimp [d]; omega,
    by change 2*d+1 < 2*(m : ℤ)-1; dsimp [d]; omega, hModel⟩

/-- A single ring of order 2(r²−r+2) attains diameter 2r for odd r≥3. -/
theorem odd_single_admissible_extremizer (r : ℕ) (hr : 3 ≤ r) (hOdd : r%2=1) :
    ∃ d : ℤ, 1 < 2*d+1 ∧ 2*d+1 < 2*((r*r-r+2 : ℕ) : ℤ)-1 ∧
      LiteralDiameter 1 (r*r-r+2) (2*d+1) (2*r) := by
  let a := (r-3)/2
  have hR : r = 2*a+3 := by dsimp [a]; omega
  rw [hR]
  have hM : (2*a+3)*(2*a+3)-(2*a+3)+2 = (2*a+2)*(2*a+2)+(2*a+3)+1 := by
    have he : (2*a+3)*(2*a+3)+2 = (2*a+2)*(2*a+2)+(2*a+3)+1+(2*a+3) := by ring
    omega
  rw [hM]
  exact odd_single_extremizer_parameter a

theorem odd_single_extremizer (r : ℕ) (hr : 3 ≤ r) (hOdd : r%2=1) :
    ∃ d : ℤ, 0 < 2*d+1 ∧ 2*d+1 < 2*((r*r-r+2 : ℕ) : ℤ) ∧
      LiteralDiameter 1 (r*r-r+2) (2*d+1) (2*r) := by
  obtain ⟨d,h1,h2,hD⟩ := odd_single_admissible_extremizer r hr hOdd
  exact ⟨d, by omega, by omega, hD⟩


end MixedRing

open Finset
open scoped Classical

namespace MixedChordalRing

private theorem no_large_cyclic_kernel (m : ℕ) (r d : ℤ)
    (hodd : r%2=1) (hm : r^2-r+2 < (m:ℤ))
    (hA : projection (d : ZMod m) ((-d-1 : ℤ) : ZMod m) (r,-1) = 0)
    (hB : projection (d : ZMod m) ((-d-1 : ℤ) : ZMod m) (1,r) = 0) : False := by
  have hA' : (((r+1)*d+1 : ℤ) : ZMod m) = 0 := by
    have h : r • (d:ZMod m) + (-1:ℤ) • ((-d-1:ℤ):ZMod m) = 0 := hA
    push_cast at h ⊢
    simp only [zsmul_eq_mul] at h
    linear_combination h
  have hB' : (((1-r)*d-r : ℤ) : ZMod m) = 0 := by
    have h : (1:ℤ) • (d:ZMod m) + r • ((-d-1:ℤ):ZMod m) = 0 := hB
    push_cast at h ⊢
    simp only [zsmul_eq_mul] at h
    linear_combination h
  have hdA := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hA'
  have hdB := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hB'
  have hd := dvd_add (dvd_mul_of_dvd_right hdA (r-1)) (dvd_mul_of_dvd_right hdB (r+1))
  rw [show (r-1)*((r+1)*d+1)+(r+1)*((1-r)*d-r) = -(r^2+1) by ring, dvd_neg] at hd
  obtain ⟨q,hq⟩ := hd
  have hmp : (0:ℤ) < m := by nlinarith only [hm, sq_nonneg (r-1)]
  have hqp : 0 < q := by
    by_contra! h
    nlinarith only [hq,sq_nonneg r,mul_nonpos_of_nonneg_of_nonpos hmp.le h]
  have hq1 : q=1 := by
    by_contra! h
    nlinarith only [hq, hm, sq_nonneg (r-1),
      mul_nonneg hmp.le (show 0 ≤ q-2 by omega)]
  have hm' : r^2+1=(m:ℤ) := by simpa [hq1] using hq
  have hro := Int.odd_iff.mpr hodd
  have hmeven : Even (m:ℤ) := by
    rw [← hm',pow_two]
    exact (hro.mul hro).add_one
  have hdiv : (2:ℤ) ∣ (r+1)*d+1 :=
    dvd_trans (even_iff_two_dvd.mp hmeven) hdA
  have hh : Odd ((r+1)*d+1) := (hro.add_one.mul_right d).add_one
  have he := Int.emod_eq_zero_of_dvd hdiv
  have ho := Int.odd_iff.mp hh
  omega

theorem odd_cyclic_cover_upper {m : ℕ} [NeZero m] (r d : ℤ)
    (hr : 3 ≤ r) (hodd : r%2=1)
    (hA : ∀ z : ZMod m, ∃ p ∈ box (r+1) r,
      projection (d:ZMod m) ((-d-1:ℤ):ZMod m) p = z)
    (hB : ∀ z : ZMod m, ∃ p ∈ box r (r+1),
      projection (d:ZMod m) ((-d-1:ℤ):ZMod m) p = z)
    (z : ZMod m)
    (hz : z ∉ (box r r).image (projection (d:ZMod m) ((-d-1:ℤ):ZMod m))) :
    (m:ℤ) ≤ r^2-r+2 := by
  by_contra! hbig
  let f := projection (d:ZMod m) ((-d-1:ℤ):ZMod m)
  have hb : r^2-r+2 < (Fintype.card (ZMod m):ℤ) := by simpa [ZMod.card] using hbig
  have hz' (i : DecidableEq (ZMod m)) : z ∉ @Finset.image _ _ i f (box r r) := by
    simpa only [Finset.mem_image] using hz
  obtain ⟨w,hw⟩ := unique_kernel_pair_of_missing f r hr hA hB z (hz' _) hb hodd
  rcases extremal_kernel_relations f r hr hA hB z (hz' _) w hw hb with h | h
  · exact no_large_cyclic_kernel m r d hodd hbig h.1 h.2
  · have hcross : f (-1,r)=0 := by
      rw [show ((-1,r):Point) = -(1,-r) by simp, map_neg,h.1,neg_zero]
    have he : (-(-d-1)-1 : ℤ) = d := by ring
    apply no_large_cyclic_kernel m r (-d-1) hodd hbig
    · rw [he]
      change r • ((-d-1:ℤ):ZMod m) + (-1:ℤ) • (d:ZMod m) = 0
      have h' : (-1:ℤ) • (d:ZMod m) + r • ((-d-1:ℤ):ZMod m) = 0 := hcross
      rwa [add_comm]
    · rw [he]
      change (1:ℤ) • ((-d-1:ℤ):ZMod m) + r • (d:ZMod m) = 0
      have h' : r • (d:ZMod m) + (1:ℤ) • ((-d-1:ℤ):ZMod m) = 0 := h.2
      rwa [add_comm]

end MixedChordalRing

namespace MixedRing

open MixedChordalRing

theorem odd_single_upper {s r : ℕ} [NeZero s] (hr : 3 ≤ r) (hodd : Odd r) (d : ℤ)
    (h : LiteralDiameter 1 s (2*d+1) (2*r)) : s+ r ≤ r^2+2 := by
  obtain ⟨a, ha⟩ : ∃ a, r = a+1 := ⟨r-1,by omega⟩
  let f := projection (d:ZMod s) ((-d-1:ℤ):ZMod s)
  have h0 : (r:ℤ)%2=1 := by exact_mod_cast (Nat.odd_iff.mp hodd)
  have cov := (literal_even_diam_iff 1 s d a).mp (by simpa [ha] using h.1)
  have hcA : ∀ z : ZMod s, ∃ p ∈ box ((r:ℤ)+1) r, f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,hij⟩ := cov.1 (0,z)
    refine ⟨(i,j), mem_box.mpr (by dsimp; omega),?_⟩
    have he := congrArg Prod.snd hij
    simpa [f,projection,plusChord,minusChord,advance] using he
  have hcB : ∀ z : ZMod s, ∃ p ∈ box r ((r:ℤ)+1), f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,hij⟩ := cov.2 (0,z)
    refine ⟨(i,j), mem_box.mpr (by dsimp; omega),?_⟩
    have he := congrArg Prod.snd hij
    simpa [f,projection,plusChord,minusChord,advance] using he
  have hnot : ¬ Covers (plusChord 1 s d) (minusChord 1 s d) a a := by
    intro sq
    apply h.2 (2*a+1) (by omega)
    apply (literal_diam_iff 1 s d _).mpr
    exact diam_odd_of_square _ _ _ _ sq
  obtain ⟨z,hz⟩ : ∃ z : ZMod s, z ∉ (box r r).image f := by
    by_contra! hall
    apply hnot
    intro g
    obtain ⟨p,hp,hp'⟩ := mem_image.mp (hall g.2)
    obtain ⟨hi0,hi,hj0,hj⟩ := mem_box.mp hp
    have he1 : (p.1.toNat:ℤ)=p.1 := Int.toNat_of_nonneg hi0
    have he2 : (p.2.toNat:ℤ)=p.2 := Int.toNat_of_nonneg hj0
    refine ⟨p.1.toNat,by omega,p.2.toNat,by omega,?_⟩
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · change p.1.toNat • (d:ZMod s) + p.2.toNat • (-(d:ZMod s)-1) = g.2
      rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, he1, he2]
      simpa [f,projection] using hp'
  have hs := odd_cyclic_cover_upper (m:=s) (r:ℤ) d (by omega) h0 hcA hcB z hz
  have ht : (s:ℤ)+r ≤ (r:ℤ)^2+2 := by omega
  exact_mod_cast ht


end MixedRing

namespace MixedRing

open MixedChordalRing

theorem even_multi_upper {t s r : ℕ} [NeZero t] [NeZero s] (hr : 1 ≤ r) (d : ℤ)
    (h : LiteralDiamLE t s (2*d+1) (2*r)) : t*s ≤ r^2+1 := by
  obtain ⟨a, ha⟩ : ∃ a, r = a+1 := ⟨r-1,by omega⟩
  have cov := (literal_even_diam_iff t s d a).mp (by simpa [ha] using h)
  by_cases hsmall : r = 1
  · subst r
    have ha0 : a = 0 := by omega
    subst a
    have hs : Function.Surjective (fun i : Fin 2 => (i.val:ℕ) • plusChord t s d) := by
      intro z
      obtain ⟨i,hi,j,hj,he⟩ := cov.1 z
      refine ⟨⟨i,by omega⟩,?_⟩
      have hz : j=0 := by omega
      simpa [hz] using he
    simpa [Fintype.card_prod,ZMod.card] using Fintype.card_le_of_surjective _ hs
  · have hc := rectangle_cover_upper (plusChord t s d) (minusChord t s d) r (by omega)
      (fun z => by
        obtain ⟨i,hi,j,hj,he⟩ := cov.1 z
        exact ⟨i,by omega,j,by omega,he⟩)
      (fun z => by
        obtain ⟨i,hi,j,hj,he⟩ := cov.2 z
        exact ⟨i,by omega,j,by omega,he⟩)
    simpa [Fintype.card_prod,ZMod.card] using hc

theorem literal_reach_cast_congr {t s : ℕ} {c c' : ℤ}
    (hc : (c:ZMod (2*s)) = (c':ZMod (2*s))) (n : ℕ) (x y : LiteralVertex t s) :
    LiteralReach c n x y ↔ LiteralReach c' n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      have hs (b : Bool) : literalStep c x b = literalStep c' x b := by
        simp only [literalStep, hc]
      simp only [LiteralReach, hs, ih]

theorem literal_diameter_cast_congr {t s : ℕ} {c c' : ℤ}
    (hc : (c:ZMod (2*s)) = (c':ZMod (2*s))) (k : ℕ) :
    LiteralDiameter t s c k ↔ LiteralDiameter t s c' k := by
  have h (j : ℕ) : LiteralDiamLE t s c j ↔ LiteralDiamLE t s c' j := by
    simp only [LiteralDiamLE, literal_reach_cast_congr hc]
  simp only [LiteralDiameter, h]

def multiOrders (k : ℕ) : Set ℕ :=
  {N | ∃ t s : ℕ, ∃ c : ℤ, 0 < t ∧ 0 < s ∧ 1 < c ∧ Odd c ∧
    N = 2*(t*s) ∧ LiteralDiameter t s c k}

/-- Reyes–Dalfó–Fiol, Conjecture 3. For diameter 2 the chord is represented
by 3 so it satisfies the stated c > 1 convention; its residue is 1. -/
theorem multi_exact_odd_radius (r : ℕ) (hodd : r%2=1) :
    IsGreatest (multiOrders (2*r)) (2*(r^2+1)) := by
  have hr : 1 ≤ r := by omega
  have hpar : Odd r := Nat.odd_iff.mpr hodd
  have hm : 2*((r*r+1)/2) = r^2+1 := by
    have h := Nat.even_iff.mp ((hpar.mul hpar).add_one)
    rw [pow_two]
    omega
  constructor
  · by_cases h : r=1
    · subst r
      refine ⟨2,1,3,by decide,by decide,by decide,by decide,by decide,?_⟩
      have hc : ((1:ℤ):ZMod (2*1)) = ((3:ℤ):ZMod (2*1)) := by decide
      exact (literal_diameter_cast_congr (t:=2) (s:=1) hc 2).mp (odd_radius_extremizer 1 (by decide))
    · have hc : (1:ℤ) < r := by omega
      refine ⟨2,(r*r+1)/2,r,by decide,by omega,hc,by exact_mod_cast hpar,by omega,?_⟩
      exact odd_radius_extremizer r hodd
  · rintro N ⟨t,s,c,ht,hs,_,hc,rfl,hD⟩
    have : NeZero t := ⟨by omega⟩
    have : NeZero s := ⟨by omega⟩
    obtain ⟨d,rfl⟩ := odd_iff_exists_bit1.mp hc
    have hu := even_multi_upper (t:=t) (s:=s) hr d hD.1
    omega


end MixedRing

namespace MixedRing

theorem odd_diam_upper {s r : ℕ} [NeZero s] (d : ℤ)
    (h : LiteralDiamLE 1 s (2*d+1) (2*r+1)) : s ≤ (r+1)^2 := by
  have hcover := smaller_diam_cover _ _ _ (voltage_balance 1 s d) r
    ((literal_diam_iff 1 s d _).mp h)
  let f (p : Fin (r+1) × Fin (r+1)) : RingGroup 1 s :=
    p.1.val • plusChord 1 s d + p.2.val • minusChord 1 s d
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨i,hi,j,hj,h⟩ := hcover p
    exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
  simpa [Fintype.card_prod, ZMod.card, pow_two] using Fintype.card_le_of_surjective _ hs

theorem odd_diam_extremizer (r : ℕ) (hr : 1 ≤ r) :
    LiteralDiameter 1 ((r+1)^2) (2*(r:ℤ)+1) (2*r+1) := by
  let R := r+1
  let m := R^2
  have : NeZero m := ⟨by positivity⟩
  change LiteralDiameter 1 m (2*(r:ℤ)+1) (2*r+1)
  have hcast : (m:ZMod m)=0 := ZMod.natCast_self m
  have hz : ((r:ZMod m)+1)^2=0 := by
    have he : (m:ZMod m)=((r:ZMod m)+1)^2 := by
      change (((r+1)^2:ℕ):ZMod m)=_
      push_cast
      rfl
    rw [← he,hcast]
  have hratio : minusChord 1 m r = R • plusChord 1 m r := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · change -(↑(r:ℤ):ZMod m)-1=R • (↑(r:ℤ):ZMod m)
      rw [nsmul_eq_mul]
      push_cast
      have hR : (R:ZMod m) = (r:ZMod m)+1 := by simp [R]
      rw [hR]
      linear_combination -hz
  have hcover : Covers (plusChord 1 m r) (minusChord 1 m r) r r := by
    intro z
    let w : ZMod m := (-(r:ZMod m)-2)*z.2
    let k := w.val
    have hk := ZMod.val_lt w
    have hkw : (k:ZMod m)=w := ZMod.natCast_zmod_val w
    have hdiv : k/R < R := (Nat.div_lt_iff_lt_mul (by dsimp [R]; omega)).mpr (by
      simpa [m,pow_two] using hk)
    have hmod := Nat.mod_lt k (by dsimp [R]; omega : 0 < R)
    change k%R < r+1 at hmod
    change k/R < r+1 at hdiv
    refine ⟨k%R,by omega,k/R,by omega,?_⟩
    rw [hratio,smul_smul,← add_nsmul]
    have hsum : k%R+k/R*R = k := by simpa [Nat.mul_comm] using Nat.mod_add_div k R
    rw [hsum]
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · change k • (↑(r:ℤ):ZMod m) = z.2
      rw [nsmul_eq_mul, Int.cast_natCast,hkw]
      dsimp [w]
      linear_combination -z.2*hz
  constructor
  · apply (literal_diam_iff 1 m r _).mpr
    exact diam_odd_of_square _ _ _ _ hcover
  · intro M hM small
    obtain ⟨a,he⟩ : ∃ a, r=a+1 := ⟨r-1,by omega⟩
    have hsmall : LiteralDiamLE 1 m (2*(r:ℤ)+1) (2*r) := fun x y => by
      obtain ⟨n,hn,w⟩ := small x y
      exact ⟨n,by omega,w⟩
    have cover := ((literal_even_diam_iff 1 m r a).mp (by simpa [he] using hsmall)).1
    let f (p : Fin (a+2) × Fin (a+1)) : RingGroup 1 m :=
      p.1.val • plusChord 1 m r + p.2.val • minusChord 1 m r
    have hs : Function.Surjective f := by
      intro p
      obtain ⟨i,hi,j,hj,h⟩ := cover p
      exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
    have hn : m ≤ (a+2)*(a+1) := by
      simpa [Fintype.card_prod,ZMod.card] using Fintype.card_le_of_surjective _ hs
    dsimp [m,R] at hn
    rw [he] at hn
    have hl : (a+2)*(a+1) < (a+1+1)^2 := by nlinarith
    omega


end MixedRing

namespace MixedChordalRing

/-- The single-ring order formula at diameter `n`. At `n = 1, 2` it gives the
two padding terms of the published generating function. -/
def crmOrderFormula (n : ℕ) : ℕ :=
  if n % 2 = 1 then 2 * ((n + 1) / 2) ^ 2
  else if n % 4 = 0 then 2 * (n / 2) ^ 2 + 2
  else 2 * (n / 2) * (n / 2 - 1) + 4

/-- The coefficients start with 2, 4, followed by A374622 at its offset 3. -/
def crmCoefficient (n : ℕ) : ℤ :=
  let q : ℤ := (n / 4 : ℕ)
  if n % 4 = 0 then 2 * (2 * q + 1) ^ 2
  else if n % 4 = 1 then (4 * q + 2) * (2 * q) + 4
  else if n % 4 = 2 then 2 * (2 * q + 2) ^ 2
  else 2 * (2 * q + 2) ^ 2 + 2

theorem crmCoefficient_eq_order (n : ℕ) :
    crmCoefficient n = crmOrderFormula (n + 1) := by
  have hq := Nat.mod_add_div n 4
  have hr : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · rw [crmCoefficient, if_pos h, crmOrderFormula, if_pos (by omega),
      show (n + 1 + 1) / 2 = 2 * (n / 4) + 1 by omega]
    push_cast
    ring
  · rw [crmCoefficient, if_neg (by omega), if_pos h, crmOrderFormula,
      if_neg (by omega), if_neg (by omega),
      show (n + 1) / 2 = 2 * (n / 4) + 1 by omega,
      show 2 * (n / 4) + 1 - 1 = 2 * (n / 4) by omega]
    push_cast
    ring
  · rw [crmCoefficient, if_neg (by omega), if_neg (by omega), if_pos h,
      crmOrderFormula, if_pos (by omega),
      show (n + 1 + 1) / 2 = 2 * (n / 4) + 2 by omega]
    push_cast
    ring
  · rw [crmCoefficient, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      crmOrderFormula, if_neg (by omega), if_pos (by omega),
      show (n + 1) / 2 = 2 * (n / 4) + 2 by omega]
    push_cast
    ring

private theorem crmCoefficient_step4 (n : ℕ) :
    crmCoefficient (n + 8) - 2 * crmCoefficient (n + 4) + crmCoefficient n = 16 := by
  have h₄ : (n + 4) / 4 = n / 4 + 1 := by omega
  have h₈ : (n + 8) / 4 = n / 4 + 2 := by omega
  have hm₄ : (n + 4) % 4 = n % 4 := by omega
  have hm₈ : (n + 8) % 4 = n % 4 := by omega
  simp only [crmCoefficient, h₄, h₈, hm₄, hm₈]
  split_ifs <;> push_cast <;> ring

open PowerSeries

noncomputable def crmNumerator : PowerSeries ℤ :=
  C 2 * X ^ 0 + C 2 * X ^ 1 + C 4 * X ^ 2 + C 2 * X ^ 3 + C 4 * X ^ 4 -
    C 6 * X ^ 5 + C 8 * X ^ 6 - C 2 * X ^ 7 + C 2 * X ^ 8

/-- The denominator-cleared form of the published generating function for the
single-ring order formula. -/
theorem crm_generating_function :
    mk crmCoefficient * (1 - X) * (1 - X ^ 4) ^ 2 = crmNumerator := by
  let S := mk crmCoefficient
  change S * (1 - X) * (1 - X ^ 4) ^ 2 = crmNumerator
  have expand : S * (1 - X) * (1 - X ^ 4) ^ 2 =
      S - S * X ^ 1 - S * X ^ 4 - S * X ^ 4 + S * X ^ 5 + S * X ^ 5 +
        S * X ^ 8 - S * X ^ 9 := by ring
  rw [expand]
  apply PowerSeries.ext
  intro n
  simp only [crmNumerator, map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', S, coeff_mk]
  by_cases hn : n < 9
  · interval_cases n <;> decide
  · have hn' : 9 ≤ n := by omega
    have h₁ := crmCoefficient_step4 (n - 8)
    have h₂ := crmCoefficient_step4 (n - 9)
    have he₁ : n - 8 + 8 = n := by omega
    have he₂ : n - 8 + 4 = n - 4 := by omega
    have he₃ : n - 9 + 8 = n - 1 := by omega
    have he₄ : n - 9 + 4 = n - 5 := by omega
    rw [he₁, he₂] at h₁
    rw [he₃, he₄] at h₂
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos hn',
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega), add_zero, sub_zero]
    linarith only [h₁, h₂]

/-- The same identity with the factorization and indexing used by A374622. -/
theorem crm_generating_function_oeis :
    mk (fun n => (crmOrderFormula (n + 1) : ℤ)) *
      ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3) ^ 2) =
    2 * (1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 +
      4 * X ^ 6 - X ^ 7 + X ^ 8) := by
  rw [← show crmCoefficient = fun n => (crmOrderFormula (n + 1) : ℤ) from
    funext crmCoefficient_eq_order]
  calc
    _ = mk crmCoefficient * (1 - X) * (1 - X ^ 4) ^ 2 := by ring
    _ = crmNumerator := crm_generating_function
    _ = _ := by simp [crmNumerator]; ring


end MixedChordalRing

namespace MixedRing

open MixedChordalRing

def singleOrders (k : ℕ) : Set ℕ :=
  {N | ∃ s : ℕ, ∃ c : ℤ, 0 < s ∧ 0 < c ∧ c < 2*(s:ℤ) ∧ Odd c ∧
    N = 2*s ∧ LiteralDiameter 1 s c k}

theorem single_exact (k : ℕ) (hk : 3 ≤ k) :
    IsGreatest (singleOrders k) (crmOrderFormula k) := by
  let r := k/2
  have hdiv : k/2=r := rfl
  by_cases ho : k%2=1
  · have hr : 1 ≤ r := by omega
    have he : k=2*r+1 := by omega
    have hF : crmOrderFormula k=2*(r+1)^2 := by
      rw [crmOrderFormula,if_pos ho,show (k+1)/2=r+1 by omega]
    rw [hF,he]
    constructor
    · refine ⟨(r+1)^2,2*(r:ℤ)+1,by positivity,by positivity,?_,
        odd_iff_exists_bit1.mpr ⟨r,rfl⟩,rfl,odd_diam_extremizer r hr⟩
      push_cast
      nlinarith only [sq_nonneg (r:ℤ)]
    · rintro N ⟨s,c,hs,_,_,hc,rfl,hD⟩
      have : NeZero s := ⟨by omega⟩
      obtain ⟨d,rfl⟩ := odd_iff_exists_bit1.mp hc
      have hb := odd_diam_upper d hD.1
      omega
  · have hr : 2 ≤ r := by omega
    have he : k=2*r := by omega
    by_cases hfour : k%4=0
    · have hpar : r%2=0 := by omega
      have hF : crmOrderFormula k=2*(r*r+1) := by
        rw [crmOrderFormula,if_neg ho,if_pos hfour,hdiv,pow_two]
        ring
      rw [hF,he]
      constructor
      · refine ⟨r*r+1,(r:ℤ)*(r:ℤ)-r+1,by positivity,?_,?_,?_,rfl,
          even_radius_extremizer r hr hpar⟩
        · have hr' : (2:ℤ) ≤ (r:ℤ) := by exact_mod_cast hr
          nlinarith only [hr',mul_nonneg (show 0 ≤ (r:ℤ) by omega)
            (show 0 ≤ (r:ℤ)-1 by omega)]
        · push_cast
          nlinarith only [sq_nonneg (r:ℤ)]
        · have hre : Even (r:ℤ) := Int.even_iff.mpr (by exact_mod_cast hpar)
          have hh := (hre.mul_right ((r:ℤ)-1)).add_one
          convert hh using 1 <;> ring
      · rintro N ⟨s,c,hs,_,_,hc,rfl,hD⟩
        have : NeZero s := ⟨by omega⟩
        obtain ⟨d,rfl⟩ := odd_iff_exists_bit1.mp hc
        have hb := even_multi_upper (t:=1) (s:=s) (by omega : 1 ≤ r) d hD.1
        simp only [one_mul,pow_two] at hb
        omega
    · have hpar : r%2=1 := by omega
      have hr' : 3 ≤ r := by omega
      have hsub : r ≤ r*r := by nlinarith
      have hF : crmOrderFormula k=2*(r*r-r+2) := by
        rw [crmOrderFormula,if_neg ho,if_neg hfour,hdiv]
        have ht : r*(r-1) = r*r-r := by rw [Nat.mul_sub, Nat.mul_one]
        rw [mul_assoc,ht]
        omega
      rw [hF,he]
      constructor
      · obtain ⟨d,hd0,hdm,hD⟩ := odd_single_extremizer r hr' hpar
        refine ⟨r*r-r+2,2*d+1,by omega,hd0,hdm,odd_iff_exists_bit1.mpr ⟨d,rfl⟩,rfl,hD⟩
      · rintro N ⟨s,c,hs,_,_,hc,rfl,hD⟩
        have : NeZero s := ⟨by omega⟩
        obtain ⟨d,rfl⟩ := odd_iff_exists_bit1.mp hc
        have hb := odd_single_upper hr' (Nat.odd_iff.mpr hpar) d hD
        simp only [pow_two] at hb
        omega


end MixedRing

namespace OMA.S_oeis_a374622

private theorem literal_reach_iff (s : ℕ) (c : ℤ) (n : ℕ) (a b : Vertex s) :
    Reach s c n a b ↔ MixedRing.LiteralReach c n a b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [Reach, MixedRing.LiteralReach, step, MixedRing.literalStep, ih]

private theorem order_sets_eq (k : ℕ) : orders k = MixedRing.singleOrders k := by
  ext N
  simp only [orders, MixedRing.singleOrders, Set.mem_setOf_eq, Diameter,
    MixedRing.LiteralDiameter, DiamLE, MixedRing.LiteralDiamLE, literal_reach_iff]

end OMA.S_oeis_a374622

theorem OMA.solution : type_of% @OMA.S_oeis_a374622.main := by
  constructor
  · intro k hk
    rw [OMA.S_oeis_a374622.order_sets_eq]
    exact MixedRing.single_exact k hk
  · exact MixedChordalRing.crm_generating_function_oeis
