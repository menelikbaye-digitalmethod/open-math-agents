import OMAReductions.R_Green14_W_3_19_R3_H3_R1
import Mathlib

namespace Green14W319R3H3

open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical

-- The replay soundness proof is adapted from the Apache-2.0 reduction
-- Green14.W_3_19.R3 (lefttosolve2/open-math-agents PR #120887).
private theorem certificate_sound {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true)
    (first : w 0=true) (last : w 348=true) (m : ℕ)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true)
    (b0 : ℕ) (shape : ∀ k : Fin 349, b0.testBit k.val=true →
      k.val=174 ∨ (0<k.val ∧ k.val<348 ∧ m.testBit (k.val%19)=false))
    (cert :
      let bit (x : ℕ) := Nat.shiftLeft 1 x
      let full : ℕ := (1 <<< 349) - 1
      let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
        (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
         if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
         if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
      let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
        let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
          ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
        raw ^^^ (raw &&& bit i)
      let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
        ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
      let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
      let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
      let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          let poss := row ^^^ (row &&& s.2)
          if poss=0 then tail
          else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
          else s::tail
        else s::tail
      let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        match stack with
        | [] => []
        | s::tail =>
          if token<7000 then forceRow s tail (token%349) (token/349)
          else paint s (token-7000) :: forbid s (token-7000) :: tail
      let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
        Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
          (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
      let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
        ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
      ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P (initial b0) →
      (∀ n c s, P s → P (run n c s)) → P []) : False := by
  let bit (x : ℕ) := Nat.shiftLeft 1 x
  let full : ℕ := (1 <<< 349) - 1
  let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
    (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
     if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
     if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
  let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
    let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
      ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
    raw ^^^ (raw &&& bit i)
  let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
    ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
  let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
  let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
  let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    if 0<d ∧ a+18*d<349 then
      let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
      let poss := row ^^^ (row &&& s.2)
      if poss=0 then tail
      else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
      else s::tail
    else s::tail
  let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    match stack with
    | [] => []
    | s::tail =>
      if token<7000 then forceRow s tail (token%349) (token/349)
      else paint s (token-7000) :: forbid s (token-7000) :: tail
  let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
    Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
      (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
  let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
    ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
  let red (x : ℕ) := x<349 ∧ w x=true
  have red3 : ∀ x d : ℕ, 0<d → ¬(red x ∧ red (x+d) ∧ red (x+2*d)) := by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩

  let blueOK (b : ℕ) := ∀ j : ℕ, b.testBit j=true → ¬red j
  let planes (v : ℕ × ℕ × ℕ × ℕ) :=
    (∀ t : ℕ, v.1.testBit t=true → t≤348 ∧ red (348-t)) ∧
    (∀ t : ℕ, v.2.1.testBit t=true → ∃ k, t=2*k ∧ red k) ∧
    (∀ t : ℕ, v.2.2.1.testBit t=true → red (2*t)) ∧
    (∀ t : ℕ, v.2.2.2.testBit t=true → red (2*t+1))
  let good (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := planes s.1.1 ∧ blueOK s.2
  let alive (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) := ∃ s ∈ stack, good s
  have mergeOK {x y : ℕ} (hx : blueOK x) (hy : blueOK y) : blueOK (x ||| y) := by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have added (v k j : ℕ) : (v ||| bit k).testBit j=true ↔ v.testBit j=true ∨ k=j := by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have planted (v : ℕ × ℕ × ℕ × ℕ) (hv : planes v) (i : ℕ) (hi : red i) : planes (plant v i) := by
    have bound := hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (added _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (added _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev : i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (added _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [plant,if_neg ev] using ht)
    · intro t ht
      by_cases ev : i%2=0
      · exact hv.2.2.2 t (by simpa only [plant,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (added _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have excluded (v : ℕ × ℕ × ℕ × ℕ) (hv : planes v) (i : ℕ) (hi : red i) : blueOK (exclude v i) := by
    intro j hj
    simp only [exclude,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _ = _ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq : i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban red3 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have painted (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) (ok : good s) (hr : red x) : good (paint s x) := by
    refine ⟨planted s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| exclude s.1.1 x) &&& full).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact mergeOK ok.2 (excluded s.1.1 ok.1 x hr) j hj.1
  have forbidden (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) (ok : good s) (hr : ¬red x) : good (forbid s x) := by
    refine ⟨ok.1,mergeOK ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d : ℕ) (hd : 0<d) (bound : a+18*d<349) : ∃ t : Fin 19, red (a+t.val*d) := by
    obtain ⟨t,ht⟩ := hit19 a d hd bound
    have le := Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have forceOK (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) (live : alive (s::tail)) :
      alive (forceRow s tail a d) := by
    unfold forceRow
    split <;> rename_i bound
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩ := packed_row_hit hit ok.2 bound.1 bound.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,painted s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have nextAlive (s : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c : ℕ) (live : alive s) : alive (step s c) := by
    cases s with
    | nil => exact live
    | cons h tail =>
      by_cases row : c<7000
      · simpa only [step,if_pos row] using forceOK h tail (c%349) (c/349) live
      · simp only [step,if_neg row]
        obtain ⟨v,hv,ok⟩ := live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr : red (c-7000)
          · exact ⟨_,List.mem_cons_self,painted h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,forbidden h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have keep (n code : ℕ) (s : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h : alive s) : alive (run n code s) := by
    induction n generalizing code s with
    | zero => exact h
    | succ n ih =>
      exact ih _ _ (nextAlive _ _ h)
  have start : alive (initial b0) := by
    refine ⟨_,List.mem_cons_self,?_,?_⟩
    · apply planted _ _ 348 ⟨by decide,last⟩
      apply planted _ _ 0 ⟨by decide,first⟩
      simp [planes]
    · intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have empty := cert alive start keep
  simp [alive] at empty

/-- The four red masks describe reflected, doubled, and halved red indices.
The last two coordinates of a search state record red and excluded sites. -/
abbrev RedPlanes := ℕ × ℕ × ℕ × ℕ
abbrev SearchState := (RedPlanes × ℕ) × ℕ

def bit (x : ℕ) : ℕ := Nat.shiftLeft 1 x

def full : ℕ := (1 <<< 349) - 1

def plant (v : RedPlanes) (i : ℕ) : RedPlanes :=
  (v.1 ||| bit (348 - i), v.2.1 ||| bit (2 * i),
   if i % 2 = 0 then v.2.2.1 ||| bit (i / 2) else v.2.2.1,
   if i % 2 = 0 then v.2.2.2 else v.2.2.2 ||| bit (i / 2))

def exclude (v : RedPlanes) (i : ℕ) : ℕ :=
  let raw := (((v.1 <<< (2 * i)) >>> 348) ||| (v.2.1 >>> i)) |||
    ((if i % 2 = 0 then v.2.2.1 else v.2.2.2) <<< ((i + 1) / 2))
  raw ^^^ (raw &&& bit i)

def paint (s : SearchState) (x : ℕ) : SearchState :=
  ((plant s.1.1 x, s.1.2 ||| bit x), (s.2 ||| exclude s.1.1 x) &&& full)

def forbid (s : SearchState) (x : ℕ) : SearchState :=
  (s.1, s.2 ||| bit x)

def initial (b : ℕ) : List SearchState :=
  [((plant (plant (0, 0, 0, 0) 0) 348, bit 0 ||| bit 348), b)]

def forceRow (s : SearchState) (tail : List SearchState) (a d : ℕ) : List SearchState :=
  if 0 < d ∧ a + 18 * d < 349 then
    let row := (((1 <<< (19 * d)) - 1) / ((1 <<< d) - 1)) <<< a
    let poss := row ^^^ (row &&& s.2)
    if poss = 0 then tail
    else if poss = bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
    else s :: tail
  else s :: tail

def step (stack : List SearchState) (token : ℕ) : List SearchState :=
  match stack with
  | [] => []
  | s :: tail =>
    if token < 7000 then forceRow s tail (token % 349) (token / 349)
    else paint s (token - 7000) :: forbid s (token - 7000) :: tail

def run (n code : ℕ) (stack : List SearchState) : List SearchState :=
  Nat.rec (motive := fun _ => ℕ → List SearchState → List SearchState)
    (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c % 8192))) n code stack

def snapshot (rs : List ℕ) (b : ℕ) : SearchState :=
  ((rs.foldl plant (0, 0, 0, 0), rs.foldl (fun v i => v ||| bit i) 0), b)

theorem board_of_replay {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 → ∃ t : Fin 19, w (a + t.val * d) = true)
    (first : w 0 = true) (last : w 348 = true) (m b0 : ℕ)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true → m.testBit (x % 19) = true)
    (shape : ∀ k : Fin 349, b0.testBit k.val = true →
      k.val = 174 ∨ (0 < k.val ∧ k.val < 348 ∧ m.testBit (k.val % 19) = false))
    (replay : ∀ P : List SearchState → Prop, P (initial b0) →
      (∀ n code stack, P stack → P (run n code stack)) → P []) : False := by
  apply certificate_sound no3 hit19 first last m support b0 shape
  intro bit full plant exclude paint forbid initial forceRow step run snapshot P start keep
  exact replay P start keep

end Green14W319R3H3

namespace Green14W319R3H3

private def decodeAction (dictionary : Array Nat)
    (firstBits secondBits thirdBits code : Nat) : Nat × Nat :=
  let symbol (index : Nat) : Nat :=
    ((dictionary.getD (index / 48) 0) >>> (13 * (index % 48))) % 8192
  if code % 2 = 0 then
    (symbol ((code >>> 1) % (1 <<< firstBits)), 1 + firstBits)
  else if code % 4 = 1 then
    (symbol ((1 <<< firstBits) + (code >>> 2) % (1 <<< secondBits)), 2 + secondBits)
  else if code % 8 = 3 then
    (symbol ((1 <<< firstBits) + (1 <<< secondBits) + (code >>> 3) % (1 <<< thirdBits)),
      3 + thirdBits)
  else ((code >>> 3) % 8192, 16)

private def runPacked (dictionary : Array Nat) (firstBits secondBits thirdBits actions packed : Nat)
    (stack : List SearchState) : List SearchState :=
  Nat.rec (motive := fun _ => Nat → List SearchState → List SearchState)
    (fun _ s => s)
    (fun _ next code s =>
      let (token, used) := decodeAction dictionary firstBits secondBits thirdBits code
      next (code >>> used) (step s (token % 8192)))
    actions packed stack

private theorem runPacked_preserves (P : List SearchState → Prop)
    (keep : ∀ n code stack, P stack → P (run n code stack))
    (dictionary : Array Nat) (firstBits secondBits thirdBits actions packed : Nat)
    (stack : List SearchState) (holds : P stack) :
    P (runPacked dictionary firstBits secondBits thirdBits actions packed stack) := by
  induction actions generalizing packed stack with
  | zero => exact holds
  | succ n ih =>
    let next := decodeAction dictionary firstBits secondBits thirdBits packed
    change P (runPacked dictionary firstBits secondBits thirdBits n
      (packed >>> next.2) (step stack (next.1 % 8192)))
    have advanced : P (step stack (next.1 % 8192)) := keep 1 next.1 stack holds
    exact ih (packed >>> next.2) (step stack (next.1 % 8192)) advanced

private theorem preserve_packed_eq (P : List SearchState → Prop)
    (keep : ∀ n code stack, P stack → P (run n code stack))
    {dictionary : Array Nat} {firstBits secondBits thirdBits actions packed : Nat}
    {before after : List SearchState}
    (checked : runPacked dictionary firstBits secondBits thirdBits actions packed before = after)
    (holds : P before) : P after :=
  Eq.mp (congrArg P checked)
    (runPacked_preserves P keep dictionary firstBits secondBits thirdBits actions packed before holds)

private def unpackSites (count code : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ)
    (fun _ => []) (fun _ rest n => n % 512 :: rest (n >>> 9)) count code

/-- Reconstruct the exclusions forced by red sites, then replay the extra blue decisions. -/
private def compactSnapshot (b redCount redCode blueCount blueCode : ℕ) : SearchState :=
  let red := 0 :: 348 :: unpackSites redCount redCode
  let geometry := red.foldl paint (((0, 0, 0, 0), 0), b)
  (unpackSites blueCount blueCode).foldl forbid geometry

-- Each frontier entry stores two five-bit site counts followed by its nine-bit sites.
private def decodeFrontier (base entries packed : ℕ) : List SearchState :=
  Nat.rec (motive := fun _ => ℕ → List SearchState)
    (fun _ => [])
    (fun _ next code =>
      let redCount := code % 32
      let blueCount := (code >>> 5) % 32
      let red := (code >>> 10) % (1 <<< (9 * redCount))
      let blue := (code >>> (10 + 9 * redCount)) % (1 <<< (9 * blueCount))
      compactSnapshot base redCount red blueCount blue ::
        next (code >>> (10 + 9 * (redCount + blueCount))))
    entries packed

namespace Board1342

private def dictionary : Array Nat := #[
  0xe1527cf7a5c52e0f2cc7809bbfe177021464200e221ce433fc17dd6489967cda6dfc23598eb1cb5a327437c1c2ce05b91a638e00109ac198c7c503950da37bcf1e58f328965ce3278426ece4a35e,
  0x26c8ea863825f1250893835bccba9d77a3e0799e18b7b4ea41a1df8ef2deb262825107ac35a618191882c705c3d6e26ee1e705b4e15eee94a21c5df0dcc5e694a9e0cb3613abbe50ff711a670b44,
  0x647a8bd4106702798c266a8c5150618007482ffe326fd63c6a1a4e107456cc7172668c483b1c659b12c64eb8456e202dd945684a32670fb80e211dde5ce9e8edb031c13d77e8e283a69890b6bbcd,
  0xf4074b79ef6b4de9dc0b424ef1da0d1463c25a12608c438f3528df18687441abe1fef7f777bb9798b3a8c285b9121874c365c783c297689b821e4e7216c902239dccc1894427762e2f1537e7bd4,
  0x6da2d0140c9972e60ea04d223710ef14f8311de7c836a996a8f64311c4c97439517d0bab8c7c0ddf3ef89c0471228991a088831012306b372845b1990c2c4ae2450d76f3a6bcf4d6ee0c7c5f220e,
  0x12c87e4385c41a3e3d11e42f0d5aba91543683e37f93fc9e04b61cb870437fba7dc92ccd09e73d3931980c9648d1a48884339c058f0bdf5bb4c8b5b3ad40e706fe315933c9922200eaf1b292f07c,
  0x1db0cc461426b0f271db783ba899e4cba426b2c4f0a340f0663729291b88d245d1b88d60640258dd74249c18b784fca7351a88983a49c1071c37e10571a993ab904571ea4e024a923f11f07b435c,
  0x1c90c305f02f6df96e9690147d98cc20e0d8f937a5b1ad740b9c578a6bd3527892ca93b89c033618e8a3c4ac24411986f835e189993c6fd5f49aa44b2228f2a63b2fa177cbb05a82d313b4994435,
  0x22b90c86f61fae105d0abe95e8aee425a11ef05709ae31412906472220cdd44c724811ec8f43b81c809a841a1ed0ed716785b0c88384191ec0b6452c22e8f767603881bc4c4a6012ee14a08fa458,
  0x574a70107078b28b129c9424912380cc05d82300ea0700369ba69a64ce9e04de6657ad51640b0d57921c10b88493cc1cdcc805ef2e3923879033317e89c03f61e6b97d751c40e1f4fa2174bb24b4,
  0x1b58b9846818cdcb62426c132c834bdb1b84cc563231356d8b1a58427d53789a747e1d74e96613303976cb6c5822be138896e3b71d28e106962d2136887f8a3c1bb9fc1f5e66cb2625addd636b04,
  0x17bcce664331883f37a1baacc15b1ad453c49a845521d4f7a71436a14046d226c0cdee6e8ef0607a33c95914c4c503a78d372908474a26cf9e7973bc1dc4ec672c38318f8bda5ec24791a88823ca,
  0x4f922f11508973b79c64ce866633217fcb765022338fc06aa2320f3861616d0a484841960bae346e1b3ad9aeb0b582a8f93a699c4672254e4e7233769baccbc64e302929094044a2218df06d8346,
  0xa4ed20a64131d98d4726130f817b73c39baec775bfa7d93988e347023450e286f3d61b80cbe6532d014987dc3d01e70e846de3441680a478675daa3d51e66513268e23c19bdecae6442bb148ea05,
  0x991480a3df1c6865c295e8af35793b899ba8dc16d732c1918c7e627ad95656b1850ca77d39e98d4392120ebe68430896ccb645a32c815e09d846b2228f707463591ab0d0c5a82c40ccf1eb8cf5e0,
  0xbddd56bf15d8a3c4dc66bf1c58dec2e20fef737b8b6b5b4eda463b2ec175eb6a57c2bc147ea1c4ca23e916086e41b1cfce746152f5940098c4bc25a915486037d19c0a4030fc90e336e1ae77730,
  0xf285e6bbf4aba4d4c923b70dc851c1aa0cce15707371db50cfd67db19965ab075752999430a0e4cd239d17c8bd3b99d94ebc6db36c1944c9a64a28a14209664a324a11205ce2c61498a14506247,
  0x8e746f214505e7b6bd69eaef03722b6d9962c7963c3149724b895a92c5d5e6a6752aa8b93749954c9a6491e88a744220c906279c3c31dc8ea074c39b1848b9058e2c015d8a064db20f0f784e41f7,
  0x52927ed31c91c48d243d212907466a2050788303cf1c00c745a224b0ed4722357e3bdccebd55e4af1d74690d485a3b4cee4131dc]

private def base : ℕ := 0x7fd60ffac1ff583feb07fd60ffac1ff583feb07fd64ffac1ff583feb07fd60ffac1ff583feb07fd60ffac0
private def frontier_0 : List SearchState := initial base

private def frontier_1 : List SearchState :=
  decodeFrontier base 6 0x144103214410a68ecc851084763a188c056642893451a70ec743015990a24d188a4863e8e8602b4821cf97636d90c251275389a310f0ad

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 8 0x2882064288213b3214411431d0c8511d84386271d0c8511d8448a431d0c851270ec22c31f51474321449c3b08d147d3a190a24e1d807
  let c1 : ℕ := 0x161c9cae602b5b7c8cf8f54fa1c776249e65e69dd59bbbfd4215a5d6ca9100b412d7374830dd5aead2ac542ae98e51bed2da0b26b62579636bed52d9bb5771502be66e69d8cbc613d8fb4bb9a7af2fd0302bc137ac72646164df23b85f70d7915f4cfb8c8ef925fe9b04044d33ee323b9bbbbb483cc0cb37916c30c64df632f2b5f8d2d7c6cb187712c30db7352d85f72bd74134a3564af5f6cc837e58aadd6c5fee48f6cf66caf5f6cf701e8548542d36c36e4d6b7158b56898f883c2dd5e45750ab247d530daddcb234f6c90e4f40f914f77182106ee810b41a13a0b407ca8ebd85a05746ee810acd4abf22614b808a3a24a6cfaf0f2911461f7549228fd5243b36eadd3afa9f46614852cfc340c61805858134078b143d8a7d895cd0d4cfb524f55f126ba5fff8460d3cd9ce28e8371febad5215443ace51930cc96055a0ce74dfbf0af36fa8f21da26ad7e8b926bf5672218cbf602ad8cbc35403a3a024f5409b0fb43cd2cd75183d9761dfb7416340cd2e861def674d32ca9867f964f30f360487e57516fa969c66585623f85306167938c874f5a467f843cc1d6b653a16431867258c0c61384836bf63f460116fab9cfe4592e0cd9ade94c3cf70d9f9a2cdfbc5be932cf97cee79e26cc4e381dbcefece009acdad54b64368590d20192cd0cffce15883eb9e7643237310b316fa0654ec13610e04d3d1a5d9c57d3524a2d1de837efb9c734e4461b03544e4a575b2363b5fe6e10ee73c63e8f9a3297eb40ba371840acb6f313da663d5c53de4604deddfb9a6fff3d84e15d4a2c66f1ed50b6d3da6731fae04d0220f6ce0214b408f6c8d4b4fbe9f9413a147afa11341b84ca93999f5b02610f32998f5712db1ebe854ec414ecf63f1cc59a19902b1851effeefa59a3373813d931ebcc7714b5e8d80b6d2cfd5ca731fae23916b4302cfd53732346134bdab20351915bdfd7
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0xa208190a2084ecc8510450c7c3a1cec8511d883863a1cee57c32144762123d0c7d3a1cef872b214476295b6d444479f8f872b5990a2501d8e8353513a878f3f1f0e56db59a6c859a8940993b1d06e
  let c2 : ℕ := 0xe95c02c9aee4d232cfa2dd132eb89ed2d40b82a52d440ab7f34ebb8025fac18d812d5559b7da0de8feeca37cc2af609efa2e65d80abdf341368380f4b4255ba7bb011525ec35b442e69df54ce19f5cd44665532f151f7133452b0c44ac42d72e33e8f4ce99a0c453e66729b6c4ec18d72f7ce326ef41023e9e3b5f2842caee5ae111b031c5015faf4132c492ab17296c387a5322e46ad28c4ec20c18f7d521704b563373207655233b563813713f04dcd9b7f2b31fad622062bcd254872ce52cdcd2518240b74987bb16e7dd2d20f44dcc18d8352da8d4ecdcc5b40dacdd58a3209f6b524a736ead4dce2115527e7c120b05b24ca7e444fb124063ad4dcf8f3d6125240b7492d61eec5f0b9b294f3dbeb6377e90dc4ee79ea2d3ac16deb96f06e0aee14ae036033977134826706e0ace4d38dd6e2ce2ac019f331cf80bf638b3889f4e4d5d4c3f2be60ec33150255b8fbe9ad21c45eb018d469cf6e0ace4d2b8822f8f3c82cb59a4d10b4e4fa2fe6ee0d10b6c9210c0e4013db39358455a5916cd6db7afdb3dbc507075989dc4f919d82dd125215e49482d521284e2b776d22d5555c4c2254c68e93d10c7275513b608eb244e3455f55e5addcb54b6b3fe30a7e8333dac3397080f3e3bc167d953f45a5e03fae973df0204830c3f4430494311ddacd60abb0f76e30c8686cd153879370b36baf3ea684d3d02b8c643c1415667d1454b9d8c1520c30c20dacff8f76e31c8d3d6c4a0d590d0081c477f2060cb4b63348a90c7255938fe81881bbc0fa114bf8d3d0552cf95e8bfe318f04317a4abf3546c9ee029ee8fdc16c6ec9951b4886f75330820a14928fdebb7f6101fe32e52b8902f0fed7e5c8ce4ca77d25ab38c4f415e8b38799953a15ebcde457ba0718c553a13b139321bfb87e881f9867f5c701775183e5aeb393a520664dac35e9499ae305b7ef024
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x2882064288214d1d990a2108ec742b321449a18e18a03b1d190a24d15884862b4ec7464289409a2b10b14861d8e854642b544a04d158a6
  let c3 : ℕ := 0xf4227f044fd089fc60124fb11801a60224f8339cf38cecd0a0565b247f6d9b47f955a6e86154ee81c6eec9acb22a7316ebd1e01fe59c4281682eda69d232e9b630cf126f6bd135bbafdfaedf34b8c424f29c9804d8b0ed89175303793fc356eb60bb9980b6c5e53036b6395fe09170b10dd5593df7cc3ace5c83f44989d123543bf30cc9601f8548fd56ea13f4490c12d72f1175490ad2e365a036dda01c81783b5b3b62695435fd2242911e25c2eba0c6375460fb9110bb37323461083f4560d0fe1e0a02eb247c7734d565b13e782511ca07c175055fbf84e2c90a1f5605f550b820c7c5ef810996dd55d49076cbab2cf9424ef9672e71c90eb2fa0bc3cf96c32c97d54250176c9737a0831d22dcaef157b92b363aab2eb6f31bb4db70b57b5a4f9f03a1499b5fdfda93f967196fb98b8b68dd557b2e183f853bd52eb373326db22dc07ca6b0c8014ebf8248e57dc32c83aab6251ce9091f2b16e81c9136c1d588f777f5353650553b761cc9170b21cebaff8d0dacd85e0944612257220dd585e70c434283a7acb0c923d5c7911842acf92b55a9aa4c2d8cb32922c944e8d89d350d5e334ae30eefb7c543fe5c566a4e20f40d636989a550d54247090ec4032e618f32c76f2f53e00cc95f02d3a630fb0b3f9597eb363cde12e0cc9746d0db25b6e9cd5a14dd112425b6db567412242950e956c7c88968bd4db800d6e8c6c3ed64b0c487aaa4cbb14f57f80fab1abcc902dda387b45548b5200e482ddd6f4fe03dfbdf34e308604ebaf3754d15bef9f3346237d4ebf5b4058e448de852d0c0b42171240b768cd2c16dea3d8c374b7a36dbdc6a9215ec508df5215c314071b7125b35bd249115125482dd03208f4f63da5cf73161fac61485787b925ebe6ee0d1a7b0cd83de757af68b15374
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x247f7c1265a9b6785f356b9f04e8d6114c31bbb041137266b8da92d6db11dd6150e8122ce1e9615d864d653b5bb53995e17f8089033363fc314ab72bcd5fc0a785fa933e72522ff0d56c522e4d6531c5a0a03729f0d5bafc7857ec3156c5ed313144848cb2b8cd29539b0a1c8b7c10c5150c430111db1006363e06aae95113480c45cc735573b923b61c0c8d54a2d2855a51bfbc2322e25cb9f7173a56f11cdc0356852d8120135527448f0d8d776f558f8f6ea00e1a36bad3523557235c2c60c44483341a004fc356e83870d5fc1006a0ba87bd25a92d6d99ede4d89a0bc3ea3da38a6385cdcf8972700db6061bb8f8f49492f0e83996829b59c0ef5cce6e95003baa04e45b6f589a54dd9d6991b785f92bb3b0cd7c7b0417b7fb4d5f04b29c984a3b04421bbd04f6c31805ca1654da9b664bee520f82b1824205b6f55bac038c480cb60045519ecc9f9422c7f1db41620dd56b31b631c94b3fa20ce2ef1a5318322ee2e9ca5e767bf9748c33e2e923d0c552387338b183bafc6cb2e7c59edd571b73d5f160757a72eb18483a158202e20c9081e6da52343b6cb7e509e09789c73c255c04b406747c507f94bafe187338b183284aaebe351fe116955d48ef1f859edb6dbbd0b962b70bceb6080bcebca370be0acbb8760d2b8c9801bcbdf6f1355b2e71fa66d8ede5f435788c3ce94d0eeebd2979db2ef1888e3815214c9f88d9cd753150a05355a6e4cd64da36af0ca1f95e4e85421bb4db793473ac4209314b303d460052dfd1a80d933550898e21356e86d485672535356ebf160e18d0ef88dda05123e5008b607f334525226e9e2385d657dbbc5e200bac831e39c05c73dfd05b2b4a192645d936a4b5b6317516f4f7db520f494618311bcba13125215e42ec5b24d5f03c4490e016961ba035114b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 7 0x288206db214420c3990db51084d564439b6a210d909b47a261cdb6aa88846430d5e9b44c39b6d55123ca5642bd127733d5e1cdb6ab0d448f3989ca9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 10 0x2882064288215626910766428882612b13476642891041be9589a3b32184a244108ac4d1d8c43a7d32184a2440b8a657ab13a9a3b0e9f4c86128910621718eac4ea68ec541d3e990c257a89106217190ac4ea691276348e9f4c8612bd4488311505c74a691a7634be990c257a89128839988c054170508d
  let c1 : ℕ := 0x2f9369f2e680eb85376c833e7f033253edaf530c8e411b1f96f18cb1a0eb6444ece2f4833b8c0d9178085f4db4dfac4ef6940097c945f6d75c472efa188d1df428b54408115fb394b1bc28b38ec59205dba84d4be3b79302623ef339432de0a4fcad854c6796cbb6d313bfe2e68da9c3e7c66b7884b83bf1922c4bcfd8f91e0180cd413e887fb518e788e498e7848a5cbb2145808b098fd152d94c2ebc579c7058b32ec28ce5e5edf03019e5341c5d4e2eb122fcfd4f2b258b562c8ab355b6495ec8ac34ec6f20c00ee9bf5d7d22bb0844402d05f4accd522b6d67d37f8b8dee90ec42f195b2ebbc7fb6cd86c73701d6b6cc70bafb53e5f110daff8b8deea61aab6c785f13cd9cd853631ca5577843cd0edb2d0d5c3ab24302336b3652ad511a6a2c996cc9601285fa511cf95acfd2cead70093d4a834cd58b4f88189a550d95b3ab0a411ed488ef92c4d8df176c7382512b3357051a02a04e7e53a5abd57d6233202444d03178d0d0a0e444eaf4d2151dba0439b514e3d4db270c693e3e5f158aaa4d92e49eeba41f19418b0128e9d72c09ae6f535620dd58e0fba2c0230845a9952f40dacde4e48e00b2eef1e3b88eeb0a2a8b6cbe52e614c85fc180ceced4180853c83c33c7b109243752ec034d7d22b34501085c2c5eb343b3bba1f6b3785f47430b3fb6a95be0e5c4cc2da56ff97355b64b4d85323bed5413ec7b3a3fe78402df8c3325ed7517c504e2a217f834d41fe7b1e10cac6b60034fbadad08197f9517843004cdcc992e6d4f2a4d80ac360d3033317f1fe2a587c8b4494872f170bad3e4bfe215815ac00db1944a193594d41fe4331d593455f55e4d56b772f92c3239314d95cb818521210c6434b3d632e48d5813b6c7f00d606c5010cfce25c469c3032a5d97
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x51040c851042ac4d220ecc851104d6612b1347630ce990a244218c56b2b134769d32144884318486
  let c2 : ℕ := 0x2842083b5ae38e572f1ad3b1bdc310b966c65121516d94d41cd49ad70b315bad016927f8c4a312348e908eeebb5d834ae313bc54c0d81bd0ef83ad36f5899c3a0a5516f29689a1380d38de8feef20c614818c544ed81e1788e5ebdc9afb58c5c447af72a65a73f111b0332546ae3e28639c3ed65bc2e9ad83f11204d3de570ad2270fb57af7feb481765970093d40d3037c4e3b80c374b0c746c31c97c3f0326b43b617e51626b8896485792418c42f3031a9c8b3f45921b59d89e8bf9b2226127292c5f8e30b01019392836e564e410391008e259705a3122cee70e5b84fb57af796f876ddc883873701c98f80db0837599434448974faf41e65dea5a16f1ad1afdac71ff1acc73ef4e38e3db9afe2396f9425873026c0cece39ce31f33e41adf8d41b824dfaef4d7ce7197491781f396245e07ce395db8a93e26ff3837596b38c48115113cf616cdefff6121d031b7a0c4776f970596b057485fd6e90af784f545e17bff02705d83c65ba2ed9b9effe391f25262b5e1708874170b2590d56bacb42d04ab487e33e2eb98432d803325d1b436214ab48567701fe5368cb1a6a4c0cdd341a6a7114d742e71cbc3ff9b1947e38f773f5b2312183d0fdfe26565f8d70093e6e3d6dd4e94fe60c452cda9b1634cb82982857730616022cba793514e0094ce84c5ccb0432ed52e5cc1131b8c487730cc9568f2ee20f9f1580deeb133643723ac0c375a9925ed914b56a442ce1348c6a5ed4bb0e215bed20b3f82d50542499b7cb02d340c5e313b7c40a67a73bb6c1658f57ed920016e0b4b56a4adca54c9c7011815f8fe148387f7e6c303ab8d2283e1ff3c94b258b05873e1bc6510240d4e62695436653db1648f324823458bbe588e930f3967db0a97b3030eb78ecc2ceb
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x1441036d90a21061cc86da88426ab221cdb51086c84da261cdb6aa886464224eb0e6db55449b195908920c39b6d55126cea33321130e6db55449b3a90447
  let c3 : ℕ := 0x1770045053db438e0d35bc608288bb1404b715f09cca2eec851af70ac5c7c3594fd31f1fae4eb1e7b65d4a3844887ab9d0cc3f20829d8f6f39698c1efdabc3f038fbcad20300aa89402ea0e0dc6b03b994f98df8e33d8ffd3d75e6d0ef38e0168a632245b1983650fdc0401a35ea4bd319b5f3823661d35b563ae448e1d36441f09ec012e0dd65a29b38e08d91006876f4f593b3dbff977db9d3e714e26c9aeded06c90023009c5642ec0febefe0ce10c77bce0edae26d58ef4c66d7ccb932065fb4482962e423d12c70adaded4f84a1d00b1a8cb1006ba974eb1f7f1f0f35bd6a690b505760972c12e26e0cf16dede4461c40fb3d8fe67c37ed3ba97276eeee2e1db8b546b11497c0b1f0f1edf8360cdc51ab260de3ff174d9656162edc6bff4cfa5ce0cce7e157e0c7d9cca2c111a89488c059c67d70cd704b837b4ff4dfbd6e2100f53432071cf5cb3e8f483ae833ab409f812f14e26e5d7d38cbe84c87c5bb6bfd3e45fafef24369b04b0240519b5f304638da0e5714698976d71bfc5fcf21e059a12989488fa270e2401900aa00be859dfc0a0e529a82297e971af82e838e3662719b160e1c7f609f5ae64db5480221119a6c040855fe73ce33d8f486ffc37f502f9cc5106412d233e220cce0c7dbc7c7c12ea8510a79cf38ed0ef9fdd242eddc8b1bd52c51881850f0e3ff2b4457608ba9b7eb2b3354b192804c87853d37bdc33c7b21418a0fd2c8ed4188bc7b2f37d581798ddf78079c354b8ddf8c2e4dcecede01e2156e14c85fc180ce31ca7c3e12062c5b1803030e32456803b28ea11698f9c34d8b1ec8decff9504852c04069e8d33ea7beeb133b14cecb977ba73e93624ff950dcdb940c2cfed346bf9315f1ea39c36d4fd80ab727a473150d06cdb1bbc08c67a59434adecff1fe501060335065bd4c32f9d1b21672f15c0404180cd4150da3e8b563e5e93d2b96133
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2c0fd09afbfbd319b5f3339f843b6b89b36b1418314c714b77e43dc8bab4500206d20d70c29311a42e9942dae26cce7e34c6d183b7b6736d65a491b6697d7adfb156ef5b3d4d0f181cf1d7a492c06fc9cd0a0e140036b570dc6ecae5d3e2f8d55ad22bbd4e0c86b113031b3387935280172729b487159971dc65155e58060f8dbc1e878bc9cdb0494c04e3d8c3246db158e00b336db8b191b582d019cbec3ec1b501ba0fc250186812d64c6d6402adcd4a300d892aed01448b2ab2c665734f892fc9cd7a61148b9d8087c89af49926990842129d1919ddd70df927b063a6420e613932c108c7bbfd8bb187bbedae10f917e92de9d400fbf0714f718d2c58b84bd94a1f9bc32e001c17b9d4004bf876d0a05da3405104fdc04cf85fe01af88b000d4c20f6218dbe9f8084ab45402c2953b1106dfc78d800860815306bc57009a7a31462ada576375e8d1e6a0db71579a4c765bd74020a25848e134917abd13b04faecf9b0f540270a6bbd6c5321cb275fc8228b2c8e6e9ed480660950eadcd03b2ce856b58f52086c66c419db69ed3139196e70de814326e70d143e065e05174b7b404e30506cc1ec1ccd9ed2e354a639b0fec1b5ed467f507e532df82381d18a048b5082352123561f9c4d953dea5f908bb3e67e48d413c8989a824c107e968b2454d554c35e6088ee402184006ab260500b0d7404c26d05016375cfacbee098150ecec04fcacec26c417e4c09b734c8387018c87b3ed1988b15352ecb2454d5130d79e017b7361001ab894273402c128dcd0e1c1017b2c7fb2d54125254e87c9cd7c772c04f81594c54f24429bb54c8210a4015512465323f4d0e1c68bc8be467c598c4c75c10fbe698b0e1c82e63474b1cb4218433b127e4a041
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 7 0x51040db642884187321b6a2109aac83d439b6a218daac861ad5328d8736d447a311aac861ad51a738736d44993d18ad56430d6a8d8736d44993d1cca6

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 10 0x288206db214420c3990db51084d5641ea1cdb510c6d5642361cdb511e8646ab21610e6da891a7a195aac832439b6b051234f433354a90e6dac1448d3d190476b355830e7c36d60a2469e8c854138d50e7d3e1b6d6692d560a2469e8e6642a09c0f
  let c1 : ℕ := 0xb0b183015d14e27448de19eaae4dee082e609016bd155d14e6e3ed64c685aa632c3a261905312203148bbeb70eeb109b1e3715f09cc8516851af75d54e73ce47cd8a1e5d09b00bc2a6369b1e3947ab68ae15354cb6e1330f026e83ea0c5d3d480daa518a1d88ff39a63cb478f39ce354593835235dce39b0f6e681750068d7a91ed974835c5cc217d3ce63b593b3710f339f8356cf38d53b20da6fd3ce67153b078c88c5cc69c56a615923db51875db25a9fa78f5403430fb44013d1438c26c918ed438005a3445441adc864e153e3d14cb394bd800f81f33c424c54eeaf9ad68c7ed1e7ebce3db4ba25112eccd01342f8124600294f1401770339d3bbabfb312394a2604e055470864da83913e00253711fb426691c42e0b03b577ffd3549c17564c7cde3a03872903db5bec3b426507cfc113e940dc47ccaee080078bee5064d6b53e07ed09577f1c2c7a1ec1f39486354796f96ce50a07cc5d0f678cc8529d064b8e50a2019cb24b6b55250aa8924b4bb3e6c11a7099a102c6d2f3db640190020d0c614705f507be80e141a2c64dc63e073c3bdb640c10fec50491948ca6514900640179dac500312e83f50b0f72c0821b18612e2e7ed253353e87c9cd4ebef61e31c6a9a661a1362b79a46d2f392fc5099d1c30957250f9484b45d4d36ebd010b9cd8ebf93b612ba97ba0fd6c4489f4edaf0e8ebdf0991a6a1804f91413d4fd68ebd0a32df153b32d321ab2610051e353943f6c93edc4c4a362bb601301404c016069c509b1c3a0b6d5dceda18bb18c85176d08d8ac4863894286321a0033ba4b758321418791465a0a0f5da7d4dad205814e3051c4d2312b1715f09cca2eec851af468e92a0c7bbe3309c2ead77b28466d7ce38da2dc2eb854c43c9a6
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0xa2081b6c8510830e6436d4421355907a8736d4431b55908d8736d447a191d0d5642c1110e6da891a7a295f0e86ab2160af39c821cec6dab1448d441e8e97c3a1aac8581ce410e7636d5eac5126d1a883d13ccc
  let c2 : ℕ := 0x3e2f1da1c16c695b9449ac559cc4256d11a517812250b84d0002e0e626e07eb333b4d3e57b9dcfb0badb5589a3c840ec2504949d4ecebefad59ffe739c41b9e963b3794e2fb809da34d3ee6e083d62e0a303eb36c52ede5e57b9dcf5820f6ac89547522ccb405088c11944d8d88d29215b103bfe040e296c94860ab812208321ad006406fe23580d00c452f52f428381aab37ef046810a2d48bd041ec1cd35d6ca002c4cb424d653524514839a64500120fc10c4c8521955492f3ec8158b28123847990c406cd8c202bfce09d1236ad42930440a71496e2a002630a6751c937e2c2ce5440e3a44311c1009494832284af57051027048f1994c455246f0e680b47b87460c2ebc3888259a574d6fbc3ae66fe369017088b81d20379bb7b1a3af61d93409d1543076eec71d128b22352588e251624f2e3a8b5aeca52a114afbce586379d71a3af480e1d7940907434e0a39b9a74259d1e72b4279d8c6c3e295bd8b8384d498b692def6df09ed05d7449d2232674a174e8ae2adaede55434e47949a4b79d72e3a222a9e9a47bace11076015e9cda58754c8a09a5e7ee6207522d1d084549d0a08282a641557eff860c579cb825628ac47e3f860cb82562824f9b6da920e0914be614b8ab48254860d0e1df88e642dffb92c392203bee083a2e6090e6d00994d4984470681008687041845609611af574e8ad3a71b9b81e2818e6a0914f414531733ef8543a2bcabef62378835ea439156d2d216368aebdb7b3808c17c9316f741e4404338b4008645e874525ccd08487c5eb3a2bf8daf02846514e32d88ef6c5b3c579d05ffa0e10a3ddcb8e154cb14352ee958c53536af9d4e295624279d274c86afbc8d9de21133818467b0e102522b0636ce2c05825ed1e
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 12 0x51040db642884187321b6a2109aac83d439b6a218daac85aa361cdb511e88486be1aa8d8736d6aa23d10b0d6aa651b0e7c36d6aa23d10d0d6aafd1a60873e1b6b551264f453c35aabf57a6d1a73873e1b6b551264f4603a21ad55fa34e6671dc39f0db5aabd449d4c9e8c075435aabf4e1cc770e7c36d6aaf51275327a33980cb868ee1cf86db196aaf51275389944218f467300f050
  let c3 : ℕ := 0x2e6f4341ca50df5157daa3a25dc9fdaf68a147dcc80a218e5dafb44f2814e51938b3f26a59317430dc111a895db69ed1ef22e401ed244e52eb2894f59c2e3a8461b7d8b389421c23473944b8ea8da93847727dbd3865b82402252a1161148d06bc885d2902f7690e2752955dbe3a82c5afc5a7fdccc73e9353023172b345c7cafbcecc0a757863d208efa5135991b1bb8efb4a13c47edcaf9d160286003836d8f9d33ebb8bd64ecf7d114a5667c869d11a002880f8547a11a52bf2d6a4b3454df04f02e3d54bf96f2dab7d3433d5027862b544255abbdad510956a2872dce465fd34d491ed6b9779cc1d0e34409bda2463973fc6152a74db013f81fb1646bab833f193fb3afbf33b4b3b397464fc9262fb3ebb8bd64ece0ad0da8bec64d5102e6b72b8244c14f1295a85dda400eb000a5128df2a4b860082cf3caf20295b004a3b9b125007445c09e20862e2e7cbd9d6c10c00a2c21bfb4a4298b319421bfb523935491232238450ec50b09b1c312328559a81d09bae778c62c6913478c70f00a949b4c62c4d3f402eaac89fecd4c26c68b914895c59e6e3d600e21119b10364fd763a4744e009aec1d763d9558d20e2804c66d34dd17154ad7a7845648fe7429e81a62576558eb12ec142d67f74488716c4190ccdb4c1ac02095217016dae157fbce78a561441bec1d19b3f536c31baa7b99718c054b5636b30b461b6b1064283437b6d100b6486c59242d86ef24004838c3b649451e651a70849714c7b7cccdc846daec501cf19eab3e3cf642b6690828b24bbe7a069894e80a4b05277dd074de7f516234e4297d35a781e24295a5bedd0e0c8694213ddbab0439006661d15c98249e542d74d6f6266bb3f45809036cc5809beca270630369dbc1616db25528de96e6518e61d94639
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2727a09140cba23023f6370bab661825cb5fba2326afefaeef2439e9f35cef7540ad0eccce3802c32fc0f18b9ddbb936fbc0914f6e724790b4ed388d4d16300ad0ee31d173beba71f465a3269885cb43b6cb135b4e25e23f24443b3f70102720115508c60c2d70b1099b01656dc2d7ee08e95c90e2008d9f5e3a20d3ce015cba2388302b99b754056a169f82f8960158d6733659ef023a633302388406cb1eef3f6b80acccc08dfabebc40b91a63172dbbc24000190e7106ace809b9100614ae5b8dc57d3653454a861483d00b3a570e58d9a1002b8cf0bb0310ab520d2df840f55f9551b185213c424c6ac8128c4d939537f3e6431c4908a080071328f4574c0274cf8e41c4d3b919f28c8c1b05a4b16b93ddb7d39d7b8253e3c02ac8b0ab8c63e7b032e914417ac10fad135c4c392066dda2110585003ad91b3336d3c1469c144002759ebaa7814335db47fad16cf8c57af00c6c5ce46f1ec335d353e350124046024d0c83dcffd494cd98c800d97dccdef1178c25f2be8aea42ed33c5125fcf997a6a8ef6cf85d513353ac92f8d8900623025938e296a5d6402e38456a2031c37633d4a9183900462c4d1e3197f014d90438875910143a06ae405805d8ccdb4dd8c69ec6a50bb0b03bf81c3cb478f39afb36684c1ccb1be699872cd258294b5fbeb498fd844e13cde5d10a436729d97d446aeccb446e2ac1010daec118dd7eb671765f511ab2d28445c044f22463a5d4db916b93d5f25d4adc5dcb4bbf286a4b79d7543dcb8031b48be9b6235db43766c0092d0de8384c4d75ab95437259b4db8a6e536d82c5000a07b492eacbd9b4e6c8dac1433cf8092e92de75cfad0c5be487efecf591a1462372471fbf249a386ec22f2ddabfbebbbe70a8adb48265dd64ecce0fdce92ded3d6ea9e92959d4007ee2ce258e1a08
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 8 0x288206db214420c39ccc86da886287320e8e66da88638732136877336d44742121cc84ea651a873ab99b6a24d9d0e5873213a99439f0eae66da89368d3a1cd0d6aa7532873ab99b6c05126d1a7c3a0ecc9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 8 0xa2081b6c8510830e6436d4421355907a30439b6a220daac84c9ea1cdb511808486be1aac83d439b6a24c980a59c4d240f86ab20f50e86b6d4499301cd347dbe1d8d5641ea8d3887435f8e76db19449945180ec
  let c1 : ℕ := 0x6a0958bd962874d58d998661b40685268894e3783c1ad5528c4bf06852d12a46aa36c3dec4b46199c758bb9a9ba74cf17919c44ed1d1a414660a6cb5744896751b14de0f1dc65c1b4744ab68f081f001469aa2ed28c02095dbb4b159ef86c891a3e496d3cdf59168cb4f0b3664d94b8ed399598d6c306400fa3d4cbcdec91765c12c5cc89da66eec9ae74e497900f4a3ca661896e87db54cba977e3c189e841e34a5c1535cefe2302b43bc53563744092a2cf0579ba587a41f73bf16a1ae404efb1a30f02c817e074ca4a81c840b19d2745820b2bd562a1542d0a726d51ee48b101df33a90922cd8261e33f79aeb9a3478fc8a5a41a33f5c80841e8e7100629808de8c2adc8352c046647fc2c219d6a404b2e4f391004392558d5d04b3686ef66553b16cd702202f610102bb03d440b2d3eb5c9c4019d9373916172f5b30d570215900a102468cc73c429173be7ce88ee4c5138022c6fb1c3c5570580a683e0b1bbdf229468d5d40155e8dd1af468f39a4025b9d8d72cd4e914054ae39499f302bc55390e026a342442c4dabcf12959db0c01563868d4d9d840040f74c2d490aff0e15ef15dfd449ac3d461f4a06bf7638a5715d11a84b2f8547a39d8e26b4416a9480094ec98399ad880b47b5a31620ff09b3c4a5a43f40f0c052be9b2345098fd801bdf2188e89473c86848d9da239f3155bad1a546acb02135a92fa38fe66d67bcf1a231541d3800323e01968de87c892d66c36e5ee18e000d91964e72044ae7c9486167bc90e38a845243d151ece5074283b6202d7ed1ef0172e88e92ffdf15c4f99be3242e0bb8fb7a4baa30e455896f9f239411b935c6f9f36cb0457ece56d1ff03d8407d13a6cb24339411eb5e8c09b2881230289528ebd102be3ef7a3145939e01187e
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 10 0x51040db642884187321b6a2109aac83d1821cdb51106f86ab21328f3d439b6a230188d5642651e8d44218f475873e1b6a23024ad5642651e8944218f475873e1b6a246981266ab21328f44218f4763ac39f0db51235126049daac8582651e88431e8eb0e7c36d448d449d8c0943559099479e8eb0e7c36d60a246a24ec733013ccb
  let c2 : ℕ := 0x16ae0931197668f64b4895ab737036dd01a76900e3b3950562432fc8c0eceaeeabb3c91c2042c33638e65cce01111767cfc902578ed89f2303b3abbac03cb22ad40d3bd7e500b4a596f5a92e2cda0c02cf3e2c2d28cc9d8de1f668322b1a401e002c4ec214730c47aab68368d4d63662b8e789ebcb46926014f329416ae2ade5625053c1a0cb7862b835221dc011b50de339278d400297450a42b2c95adb86ffc4313b78114bcca08908c821cdb0cb2650f1b6f41000a53c6e60064c81cd89f1bcdb3cca8d77d41488d290cb78d6804a84860694a40cd2d2016029a58ecd4d28358276b1a6fbd93ac12f14fc2e7dc6af73ed29b2253cd7ec08cccdb4dd8c691361ac5ef0cf89bac6545e1ef54160dcd37673533c00c64e08267fdd18ed3ae49984dadd18ec12c0d76bdb669414e5c93d83530334cfb76592558d62fd1e03540cd08acee5d6b27668023ba36b18b6d37631a4a1a40841108acee573700f55f48ac34d50f2931df6f50553231968d1a9d596e381da8fbdc213420c8d42c10275ad5904a35c6f58381d2d3044f52a970b390cf1424a984d91bedb5444e43eae910abc65b6d2390cf06aca00261fcc5cd012f3cdb13ba43c5336dbd57f8ec5e4378490d84edd931191278718586929320d0c614002976dda7894a4296c31d34a48311390877e004c4fbcb074dd2c32cbcd42ee7be30c1ad054a35b76280cb32414b0111940004832cc850836d583da670212450876d052c04c490583bafcf23083a85c77f24d0afcee9d1426e14b2051839dea87c8c4d2f350ba5432d69473f445a2df23563761828363cb29d3488d5e032d42e1d8d7000369284a95d44710953cb45e958ba6689c414469e0f0511b1936af7194c8bb0e45574b81b73b0138a563b4
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 10 0xa2081b6c8510830e73321b6a218a1cc83a399b6a218e1cc843b99b6a23a0c8c860b99b6a2439d04564224eae66db0544873a0ccc83a99dccdb60a8912873a0cefc641d5ccdb60a8912873a19c68642811a7c3abf1ccdb60a8912873a19ca9
  let c3 : ℕ := 0x944e5024b4dbb8d6ada6dc841c861b2e373952d6812541da647dd0b105bcbef7ade0194fd06bb8408fd72104113e3e263117701b8a9b0dcc34500240c92c6945a4458e6ea19a30133e0007b55438f9924e450c91114985f8cfb1241e0cacf1d8eba7b6ab23b4b461451a002a9a328b0db45002a1140092d44f9525a2c892c549d67c330f5437b76bf38bbaa5264500b746118db355b6488ed418eb223e13217e8db59f20cabc54561ed3ae2941717c574b013563e2fbc288b78720ded1e97422583989b5768adb59fe02910a6f510e626d4cc3d3eafb8e0668b2689b7b511423fc4f5363636f397bc344517488732034c291a2c541a2e22d357cf15dcdd2c04f20dadf27d08d0bb0820603678636f51546005ecd5f44d711deb5b4a8326b7459daaad602c79780976479d1f4dfac2dd4cb0b876f95248879ed97480de6c19834d90d652a0c02f2d783543d7601401a3af5bec80c85170e9eed16e5c582570c55a83ed3c674b013446017936b5bcc57deb123bcdbb0a26502025005e0c414c960940182c8bd29ed5e9dad0e798d0e7321302f534fb88b10953cb45e939bc8c600dea8713b2c5010cf2a146c64db2d0803b321ac14932d11b64143be3c6530390071dc65e9763cb62ade5d64aecc86aacc226e9c9dc7446d4378e69d1323c145ed6e684c8643ef2dfdb249ba7c7799e6783c8202c31e3cdb786c500308b0e89875e12939a321a90af9c76db469da730d2046fdd29378d53414f0ca8ed293d432ee2f598342bdfdd1b61df8268d700495b7b1131044387013f1e1310aff2bb627c6c0ef00f2c8abc078ca6cd9fc76014ccdb4dd8c6954c25ab734a6de5a564095f1b39540acee525410d5564f9db640e0a128c028ee3d043676182141bff6
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xdf40168ba0ae42529c24532ab0b3247608b24302f7e4e8ebfb8f50fc04168c2815123909be4c836e3cf9d00b142082ab4110fad49e4b0d3bc79d784f939db71583a3411247088ac65a3771ceb894a13d73ac007270de155b98c81cdc33a31768050c10904709fd8dd7f74a0c419e5e3924e792cc3f5a02870891e1aa9cbb7549aa001e24321a8400b7b33e6a94900564095f48ac34e1850e35b70c71e1a04a3b242ac78dac97350838894cfb6bbbc901d61bfa3c4b246939a0024415f78034cf8c0a18e35b70d56c26dfd8e3fa068bd73047b54e4a0c41657004504539d7b9334ab4e51d887892c5eb5740913553b0e6c124ac1085f465991fcc4e49fad4a4228dbd740e02870849e74e21394acc0905ae086fd7ae839718b9f7374d002482193504b8140d976d8edbee0d08885e5041439ebdc62163b7960d943f576ff8122102422a8c41d43aac9340bcf47194080eb476694ae7ddc77c46f10cbbf79a534578e0ac2242d3ac20fd025cbe8f33aef008b647a5b9d756f3ee7dc0d4a5197642ff417f5fbc331c59d7bf7cc377b994f98df5e3405efdee4c3af17abe8324519eb62154d7ad0960fe4c5ef1ad157cb0c7cdead54c91c2dc68d43bf2c31f386bb274da35d50e8606b1f32a8dd7da24b085d1147ac73444645d24831d21bc5395e2fb027e9dcaf0a620dd5a53e45d9a8798ffee85b736371afcac66c62429c40efdbf39641aebc3ff0e54f99713aa766931f8ffc8113334d271ace0dd9fc3aa3586bc3d05c2eb57dd9b024e466cfadb81ed069c5da2445d88aa8235b103bf5c91c95aa205f108a07a491f832c711c843e97ca77bf7106994279e03c6b50fae637deadc67c20211def843f93c6ab4d3490890bd130934a491c20e00cc085e3bd4e54a652cd2e1e553cdd200cd053941ac24d5cf3248c19e03fa1
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  decodeFrontier base 6 0x51040db64288418739990db510c50e6421cee763a9d1ccdb511e8ce72b2110763a9d0c2e66da890e7a3398cc83b1d0c2e66da893288439e8ce632b1348b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let s1 : List SearchState := decodeFrontier base 7 0xa2081b6c8510830e73321b6a218a1cc83a399b6a218e1caf4ea6ceee66db0d447432104a7873555e9b47b99b6c3511dce864209510e69abd1ee672b6daac35fa88ee74321048b
  let c1 : ℕ := 0x616552560d7e7b422f36cdacbd833574f51eb0c3cc548cb18e04b2f65dd64ecf2924026e2e1da43a3c6b2bf8be7a0698979d4a766fb5944e8c4144551be7a0698963ccd069492234465548490a6cf91625ba9728c85de5270ce8f4ded4a0c415e5474d46308a97096af717a46bb088ebc3fccea9a8c0919518c080ccd6cc2da8d5d52759a1410d24dee02bef91b3e618d51c23029b3e5107cfe9f2639091a4e6aa2efb151ef7090d2c42ff5838436fcf5417462cbac914d60b4356aec953730c0d299c5b64b35313f724001eb90b1255d5445ee56d25446a8b143759c53036974e670f0b51c5125959e54ef44d2fbc21c59d084bdb2a5f78f32f49204ee71dc5cc5e1767826dcdd4434a1024f529446e2ac78c10dcd75b3c593df5157c68bd4ebdf79acb3ffe2a98d82f03cf24bec64d689a79c77f24d8ee153da580be8364b37716e0a02dd0213c2f70add0213c2f45d9a5f7e0939eb035333c787f96592e1ed82e0924833c9354ba44920cda8d5963aed9040cf18df8746a8814e0ef85231032cd8194a13caa6995de33861e04b74a443df24821a8df20e00bf4894e44369fd34e8c5ec850d3ba97e335f7e143504b4d1f3593425f1f30e1cfa53ac4140b14034dd4b6e45b5756a82cf02e30d6cf30797dfa3d18866791474cddf1431bf58d34b8bb0eba00ed35dcc4cd76c79d108e9174241e46fb4c2d0a61683e434ef5b3d422e914473733b4d89436e1821e34bbdf610be0dbfbd2fbfa5eb1e0877be3e9c5d574983d00d37e0f7d1058d6edfb7563dae74ec3aa636e7dcf1d1fb7df750a05195f1023085397468be6b30b360a5e8c2cee008cc2cb231575db036aaa21976bfbc90da6c6918bd0c644ffb52638fc55c23971a0577b7c422e6126b7ab583aec24a509a3402f57959cd7cdbb9d7626bcb
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_4 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x288206db214420c39ccc86da886287320ea747336d4441c39acc860ab112741e399b6b3511d5059c439acc860ab112747336d66a23a8f106
  let c2 : ℕ := 0x73f4b825306406fd355bbb36bf923b975932a0c292f579935410651d2ad210502e41d11c6a978d5ec1cde8d939e4003e0d41608d784ea0cf0d35931f8daa8d35d435b4281494e2107b1c4d0a16cd506cec96747bd48907b0730055731958ebcc34aa3c4cb8b2bb183f8a42a9ecc42ccd002687107b654f132aa9939a80ee8d224ecd48e90f5bc50efd0bfc295d460c68bd83655305f1ea3d28db902416ae9f955f1b14c4eb9d0208125376f1319dd00113ef3458d0c361478fda534512c802242eb8811279b20823de835bcf9540d4d6a878fd85004d10b3d6b4c40090218590bffbaece956d1d1f5b5858419d740238fdc100d7690a9192dbb820747a3cc54b188db966557ecc42cdd11c4190082183343aab8740232c48a536747e8307b07300d2bc3837460d131f93941ccd5ae5530636c3afad784f2674a48c74b554c7f8274ec3aa6363d06b72b634ae00d756adfb7df75a564b1eb13f7a4c763ba53bf4f0e0d33120aa30bc53e24293c01bd5736cbd06748a942995dda767d742e179c74cc0d6ef4fb550749a0ee5d663531793e3477f9cd7eadc6d3198340687594f31965a4e35c858d505e03c8a9e1df86538d568f8abcec96cd3327d86545163bbd4ef3d34596dcc31103ca08453b2a106ad371bb1b1e141b3c65f34a1148193453b6354d573b9406f5567b34375a9b8064d005aa4aa1b5315c44d902eab31a9054a0819f749005444fbc4f9f1ce6830d12cc18255769004e206e0493234da6e819005a98573cc48652fd126315412cb6df53549ed807ac39a5f73260b8c366df37b913e46f1240d6ec09544fdcd6c902cd21c2cdaf598b32f79d153746733b3614435ad6ae5d8e15374bab790b364bd00379f8e1537418335b57540996acbd2db1432cc834d9b8
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0xa2081b6c8510830e73321b6a218a1cc83b9d8ea747336d4461c39908f3b9d4e8e66da88ec6243990773a9d0c6e66da891e7631590c1469dce8e66da891e873b18ca7
  let c3 : ℕ := 0x2434c400f50916e8e77b4246dd4aab04f706f6e425f003c29a3b8a64b6f311eb536b87107b44ece4571b6377c66e193f49092678513bd9a4b6d82d52f3205096efa730d2193d83486d1236c5c6d6cf519ccd2d4b44c8a9f51b909175a0a557519e632db38337b345ecf1868014cf1a8ed33c1a8bccc982c9331723694c8d1a93234188e6357074a55b8127298f8f4a610f30dede91ec9b9730dec00fa55035d8c17cb4130734a4a4c06cb8da9b8c437154913f76a6e10141c8e84da9c69ebae2490b016c5ffb877e291293d207300c6692d0a4f68d962556a3fb0055588def9e81a488d29073735390db0af7b07fafa8f49c12632fb23be436cb417ff332fb5a13491b1ba34e58e691d8d8a5e8b9498c2aa8710046748821860a1263e1720cf493317238ed7d56b6e3940bccca6e365cc05502ea9007a47600e63964b90d7452d3332c80d44b6e4d6fd1eb0b3696d95002fdcc6b0797e90ccd6f3d6cd315cd5000e1ab30ddb6206a8d37844ea995be3c15a5b8d740138c1cd55654494e4e36a415b685e7b739cb4a4531f06e351a7a2179cd15ce7d19683a2b0d074e97dccef3d5946040c316a6b8d1b8d4d5736e3349ad036b36a73de2b544a491c2148cd0c63f402c62f358e6352a579286a9596a8d79c23546fdbe549293455f5d0b5e75849d1b0a0e4e373b346a415083f16ccdcee97df7be15129332aa33458c66c6c1cc49f432024b80c35374938c72d14e3ae1563e3f9a1d8e66815c238d5195672184207d6ecc40e8581b9a3bf5f514b1eb6e3674f341eb34140e2f6399aca5f53ebb3149ac4f784d21cb4439b65731eb46aa303548f530636d24c85100647472aaa5b482455b477b22199558d2208601bb04e0c2ccc4e5ad0c019da20382a18bf5d11c6a8da597e44b
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x210134912a9d3805b4503ae1b41100b5100b23fe5484bf900e814bfb614c52c6c3d1424c87f97b3104a12a5e275e9377bba078f6fa63833f6ab79d7f24cbbc8064f0ee89e852d20168276f74dfbe60d031501b0db3fb0745371379f37772c9f02445e75292933777cd51d02379f36af68308531fd551241bf527a0698963aa9d1e8e401d5abdf7dddc406d12c52c0242ecc62f5ed18f81144937b3c802d75099d3c0048a0d99333f741dc53022e74cca32d530bd74c2d320a82dab28092a77dfb3193a26eae0cfe409c6a5d8c90065e1683002844ba0b1adf452df0457434930b3696903c0a84f59c2b321a0e46d0c36944aa2d01a21142e89833f71555945abdc77df75823859c6fc107b545e10eb2bb2a77101b068e1b7c994193a2786f5d5575023e14c874e587436e508023e976c8422cf941a0d02c6dc22f3dc735683fab003522bb015a0d5178709f2390993771746499d5e4d29ae82da851797210a53f332fbecc259ef99b75bb350a3f78c500208aefc919308b286090034016892bbdc45d26d4003c2604554ec01e4610ebceeae890f7c0a05d6e2a4a541b16cf157a4f15983e7529293e43377747772d4902e890463480cb321a02b56cd02253321a3034c2432450b600112c0be98e1b72a6b08331eeccf137ef02528435b6016b544ee554c1b5f5c2396f90eb81400e70ce8f31bf4b6c31dd8cbd097c74f0afd35bcc491d8c2da8f21ae348c5355cf3dc5baecc6e030c4916fa54982b179be4692238eb3442193cb1fe0cf9ad5d7c5cd18dc6cdadc86ff90d06fc5cc208351e1fed55e721dc1f882a49ae2cbdc5bbe46989639bd3d05171f06b7807ceb243284a94cb8c16814b1ff9ad5d7da1b8f940bcd1294c66ff0ed510a606b1349150b427441cf4c490ecd18b1b4ccd31a23b37603d674516cc62d0148a1
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_5 := by decide +kernel
  have h4 : P frontier_5 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_6 : List SearchState :=
  decodeFrontier base 10 0x288206db2186a2185d2db6430d443136d909a3e3a586a220ddcdb4d3a586a23e0c8db61269dce961a88f832b6d348d773a586c2511f0666da8134ee74b0d84a2469f0676da6912ee74b0d84a250234f834269dce96330d84a250235127c3490c2c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_6 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_5) : P frontier_6 := by
  let s1 : List SearchState := decodeFrontier base 6 0x51040db6428841873b1ccc86da88828739990a04d3b1b6a228e1ce6693216aa08f3b1b6a24d264c6873996aa03a479d8db69289349945190a9
  let c1 : ℕ := 0x34bd09d64f75a064b8380089b9b05ee25cb958adee54135230476915374262bb4c7f06ecb810e49ee53d6e896cb892d19a325b3348127440cdd3046193dd682522d54252201bd637654e06cf51d70de2fb825e4aa44ad1065e909489b925462c07d2e0948ae5ba224c006c02fd04916c48c80d6868ec2cb8e82522733bad55ad973b94213633a7cba43fd645b2a4f4e0a68cd522d55ad09588317f3b84902522207286eda8c17cbbad2e634d4ab695e9f80d5223ad55ad067d3f1e1aa2100b763032a61388425225ab8f6fd245b8f3d6115e9255b98f732d1064aac16161fb41dfc649393234f8b2e793ad525e351fc649394cb7084c4de7cb19d7514532c6c0a1ac468d1a5345c802551b5e27522b17b426f70112cc11a6f402c21190ea45ac4dbcf7c50831030c5bda00ef838e401bd125b515beb00156e133498c55b6093a44a8f73254da5374e078006358c0b18cb455f08134a86a001152b34402d01e1400155281da84e3a86a874cfd92ecb8f4c8c30ea061d2ecb58494ed1b806fd73234f8b2e790b850ccaa000d245accf7c54db0831030c67eeb1a5000e536ed80ae3d1e00694ddd4021eac0054ac9fb006eaa7306081b802381af96f52ebc46a14e3ecb38ac6a91430e3d1832374bd600125793add36461a62552465004835bd66e2e1da4d000523ef38f3aafc41b35ae4682a1148452963950f72e02b9084d05013815ebe38fefade9c4ca30014b7696e306c68f8f9812c52c5020a009694d0009514bc4462109139588fc1ac4d9d37cbe880b07cccfd4c3cf39d3d4197a2013ab90a02b04658e0721273402144736f4db83205001c113410849c70311cda5dc84278416f46504123a9384fa5c138a3b2fb6a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_5 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x288206db214420c39d8e664309b6a228a1cfa76399a4c844b6d84a238e1cfa7c3b1ccc844b6da4c2511c91287431f4ec7332112f86db4984a24161d0c7d3b1cc9c893e1b6d261288c68743216fa76399ad127c3b9b6d261289409c3a61cec9044a16fb7c3b9b6d46930982a2502704e
  let c2 : ℕ := 0xc7659054597495c35490497b9ca45d9444d3b2aa92531840bb6c4d160228971d344bc0c4f73d47cfbcc699d9440cb861d93bf47af312539aedb3d47cfb6c3100afa024b46950f11384cba734b0b86128af3d47cfb9a3103caaa59903461791e7f2cd62f1cc754a696999a1531d36c31abf0619cf71cc61ffb1d39a1eb03599634b8c1d1d619deca440d4dea4d17e6e08d607ea8574bbf5951ab0f52b881d604b6c754c125f9b834475474ca098c36084bcc8ab8b846162d818af059920562990b3694392353dea475c42e376fb04163aad5c1a4b76076acf51ea2faf10ea2923bc2ee44ef2e0b8d81a8d23aff668ea1913036714b337b8a5d3a81f6e06329ff590f18c40cd9544228495d3a81f699ee1d731e5b5e64604f2de10c75ccbcca430f31e5b74372643a818634b8c1d10386778755369958f076b2b06c8e11f8b342e790b86ecb008c876d05ee2c6fb0cb3e540444512eccc805808581c19057fb1af8f4787c7a8c299231607063222d28c44a7af923b8f3d2b9608202852cc80118889795b4802a184ce821bf9ea07d3202b33e2b5367dee34d2444580819ac6c08158b206042016023a095799174ea134d04f69bc0462220025419960958b49317820cc988d2d125480d5acbd3888570d0f9939f3349316138aad0cba1eec63cc0b36958b49d9b8133ca40aa578ee100616c63b8cc244f85fa1ee5862d2766e04cc43293e203aae64de86e524bf8588883871daeb6c7b4088a0e8aec6e51653507354d4a9e9d222844e6fe7a81f6b182492c5115345e485061a44d47412ccefd0e6d1c52073ccc6d45ba1f5e468a0ca156581252ba3a3055e9de0f18e728ea8e3ce51a2bd49a22e2b73b53798d351f4f4caec89fc22
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x51040db6428841873e1d8e66a32184db511c50e7c3b9d8e664309b6d4511c70e7c3b1ccc2431d1dcdb6a288e491439f0ec733090cee6db5144743961cf8763a5ccc2913b9b6d4511d0c690439ccc2604e244ee74b6da8c657a89407c3a09cad
  let c3 : ℕ := 0x1a8c023aa86d1c6450cd1ab7a481cf6f321959c644ec37b6ac5039c5528fa1f650c31d3a6bde3d3bf4b6fbb4aea5de14d346e0f42321503f0a85c3095d0ccd0c324088677a35e639f6d52f38e424aa16be153fa922bdab36cf1537465bd34d10e402710f4fad09c843bad550b1b5b0de3a001b912d40e153d02a95e1264282086c68f490a6dcacda4ff479f8f796fc3d984cebebed6a3746138441a3a0eed03d9788dd1efb546c7dcf4e3c2ecdf6448f461cc584ea74821b19b9e1b27b3afa557f08927bb4b3c73ccc6d45304695528356fb693fd123d186a07d4e1abb5545d032083002a9a1400024418431cf72b3160a2a22984c7d4db845d079011b43d90113063375f9b4ba6718f902003b825b4bb43641257a55756415cf922a7dcc58f6a824ee0074364337430d7538b485c3b56e6e92ed0d6151ba808385af6363d4cbc737418431cacc58423aa732a329281218a654dccb8185258f44061597c1ce8ad2461ba4b30bbfaff4614ef4b445c6c4190a1bf9ea07d237fd0bba67925012e2892eca5c11d5810554dcc15540fe9810379ba91d43d72a4cf9334ab34540d8160cece524e62bafd7f382b6a5abb39136644d54ec503f06f3999f730cd536a88538b6b5a9152142549334581d932e3527d57912679c160713658f5c8b8e933df9154d1503664a1bb0d7472c42e31d4fa3cd18eefc4beb60599ce494cd2e328bf4cd153747f3beb1435030343d52a7eb7bd2fb5234e470cb29029323d7b4e4d84d3eb3a475399e721090346a94a9c295433b424d1503ea6a92929e782bf0906e6817502c19115edbb6b59be5b7436430c3375a5edb1a540c6511abda359bb544ec18cf51d32fb6f651abb56e6bc1a51e13d2570d8130493cb782b9f5257f3ab3
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x3a8e477f5d8d9a2c99041386b1340cf8b2e790bb8d386e149615d84e190ad628e93257acc02d3a7490bb282b424db9e36a0c1c63055656d440e9045c215d85810bb30718c61650c1255940ea0a73c259538ad6329e77f391382b44bba33a442b8d1a3f7705aad813a4ccd64d3046131003efb3a660e4d2f5412430560d24cbc3cf1103a5c0e60e892e8ff9934c1185aee09584ce9913c91db210c432e0d1a88a7ce4f7607138d325aac2a40622ae0d1e35bf7e5921bec54a7fc0194a7fb13a490a128b064c4605483ed3a52e62b99265b006ca8fb88838e9d009025360e34c96ab3aa64c5e18a9b88321b44b2659edc8e3e3e22856e495b4644fd153bf0428a8cf196bed337b78478fa521b596f2f7d005f0de1537bd859ee490b430b525b70000c5e91d22f41c03727b13a5c5f07652e34fb34bb4b8e34c6857860bbb388e6014280d59422d61924b525b2e3dfbd84a75f04f02da4ff2c996933a791bdf860ffb04d9ec1d25b9640d2b7c373ed9c4d0c3ec14ef8821b193d9a82503a8fa0542ef93e8b95abb8346992e32dbde235f9cf532f6ac39d9780f3d9a321aca54df06e3083867995963fda81f778d14dcc2356139eb1d103dea5d12a89d632086447ac7c552a898bb1f5eb1f2179dba940865771b094d0e83b1580cd4aac38e1f52c75ab9935e2c51a14c1103bf466c28038ae99a81eb58ba677a44fc2f20ea697aa8df2f20eb915ca868d05070f157e58add1188fc0118c64df9d0263ac834141eba8274d244d3a1168c6c1a5cdb0d8a894939f4500140c390f616be153fa90f401ead763d4a7f309d6c3be3de10ae741e348dbf1b94d040988ea4d33c0e9689321a5efdabea6d114decca885af0f6153ceb2179998537503083de3a58b124f5fef018cde5b78b207a90ab
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_6 := by decide +kernel
  have h4 : P frontier_6 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_7 : List SearchState :=
  decodeFrontier base 8 0x1441036daac861a88817db6d90c36aa88826db21869b7db554441b6da6c861b04e6fb6aa89366236da6d264305f6d55126ce652b6db2d3643057eb5563edaad259a89367341db6d3643057eb556271f6d96ab4966a24d9cd08

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_7 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_6) : P frontier_7 := by
  let s1 : List SearchState := decodeFrontier base 5 0x51040db6430d4430ba5b6c861a88626db21849a431f1d2c351187127d36d90c24d1f2751e74ba186a2430e8e8
  let c1 : ℕ := 0x2c5eeb1332a3d87dcfb1eafcb384e0e5ae1596bd86e0d19a611a365af61ed39a4abd6e23f2fab61f05808e96d06d2f3a6b0e30fb9362865a3628cc030a94982d60eb6cf0c0006d2f35eea8a60b2c579ae6deea0ceda17d844657936233e300a031a5fb583453d04a142ca2a793423426680c4182cb9143e3805d6395142c0178d89aa91206026f33637fb1c2b31002564e953b04d62522cd8ed6c1325125f611194accb906d76e0e5ea3611006a86936d5a0ced9380accb9b51343106c484cc58e8c8cbc3c913f440197ad60da106c4992a4eb926430ea62fe34fbcdaa2da36f6d88de03d0d52e3a805ae05e59110063232e0a0222464bc4b39162e10c2eca8bdb2a561323a03acab58aef6e381f44fc8f573408e97ae92def6db568d65036d136d4f583160a7ab553921a020840959d53d04f8c18e5921c2cdad64e690c16805e6c28418596fe94f3575493ba3c43bfd73631789b9767a2098fb012ae4cd53b354f41d2432fec42f44d2ac70c297ae9968c2954cfb253d4a9fdc634b3966e0d12a3d8561e53a7072b755c0c252a36f3f1064f2b54b9a615d84950c8462ab17c62ab1368243065a8e67f5658876b2bcbdf40182432dcddcc328b6158f03a0e00401dcc4cd76e34fe2c2ecb952d87100158d1b6fd71486700c152d450001d5856449fd6fb08cb579865b015c032d6cae490b42ee50136198bdab1ca2723080fbe60c127f2ce1383855601d644306a6312b5705a8faa8818104cdc8c2341173d4d876ac983ec01e6eeba2621cd4b282a560fb98c40f5d5dfbea287e421790e743004fd644013a3f62a70401b7ee60a73c4ffccdaee637ca77bf73b3aebafb96afafd85b36bd1a9bfe1a5a64ae894e5c0ea697d7ae9ae391c49b56933353970
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_6 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x288206db2186a2185d8e96db2186a2209d2db642813a887630d4461ba5b6d664309409d433b186a244208e96db5990c259a813aec61a891086415d2db6b321409d7d3b186b3512210c6731184ca
  let c2 : ℕ := 0xb7b7e303323b25680d0876d052f7d00cfd3022d26127abd1343b63b96fe94021aa0926c8c754f413e399baeb43b9a4305964e18c32051017b820cf42bb8c499617917161dbbfbf2624e20fa7b0076d0956d25703327cad52ed188f0c3619a5f1ac624df12543159fd59621d960d052151d96c937aee64fe88430c1f1ea3c34c510061b6319e0aa6b2984aad083b4ddc362040e1c0338a3306d67220e1c0cdc0798419620e1c0c282ab7c2541910bc14ad00f34196141188895a59fd5d3046222006eb743051b59f6dadb06578a0fd2c8edb1e8264d051895a0c45b4e2a0e0020da4893e513d0c5b0401e984c514820318974e8ac53b9880179384a4818e0283808d5ae4c56b44ac8d7dbd410306bd0c5477bbfa33590c16887f8d01038a56a5a5230e0242bc4c5762a79170c7c49bbef1945915f6c2c8d7d9c22458082979644401a21fe04e95eab16e422da04ac1d2b6d591a95f19a314f0bd6a523315db98ab5ac809a8826b161314b00700c50de49342248b1d1419e2756f61276cf8d90e8c1908aadf1059b44021d6cc99db2835e7a5e735082e48efaa48c12f751fc5394d5f38d007035db8397a56fc236f34292b6d443a88ec409992139000b94231532df61f6be35c0c402193a9b8a0e9dad100b40500189a070380e021a6f690feb4c055644a49496c4e5159db7cb27aa00e6f64a80c6d705a648990e6c3456450a13b8dac4d280fe2cb9e4d25c0eb1265b0b9437a1bcd42eb2c8ad76f4afe55ea9be4002e5b8baa11af057a265c215a851af0596bb9cf339f857b2d2071fc6ffd1ad65f96a3b2dd2e01e41cc8e2d18e3cf004eb74d918821b18c1b12cfa8b984476d0a050c8d32a
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0xa2081b6c861a8861763a5ccdb6430986a2309d8e97439dccdb6430d84a238e1aec74ba1ccdb64225cec36128904773b1d2e66db215a8986b9d86c25120b34763a5ccdb56a269b0d7739d86c251264e8
  let c3 : ℕ := 0x9613ef3c57384be541b96f919c46faed92b93ecc5bc0ac4245c4b43c265b091707a88807c269374402d494c98a1d552c557085bb894b36bab521bcfc0ae12fc0402d2861444e41c25906321b3262ae11d561d8ad21b48e4827e76100561d20c0e7a91d4439006c4eea00aca8c3209e4fa10a6956090ca8523457142354ec2458d9a6a1064376a834b18956093afa0ca81d6225ac40017e7483039604cec6ffea006c94d82a2f93aed52a266e7d1bff33b01bc9310a6286a82432a1486199e6b2d8b766bafdace1b469325b6e710959aa24760d1e28c22853e9037d41ee8bf6e6a1019a14836d7041efc1cae66442030b5e4496d05042f3eaa294dc522c5ce09b0154f4654d49aa2f50239b7d53be9496fc198ece65d249080c127c260cb3fd05bbb72b553f130a75021d93016de8050cde5330e8233c44091c45d9e1fc5726d1cd33c608e19e63c5201890d01549499204e9ea61490e2fb153bb45e9101bffe600566f7b1ce1823915c59ecb525b51b1005402f04e38682334e196ca9be61d35167b46bcc5160d2c22d61765d50e1cb26cdde9a6abb453124080f5e967b207c0985138a005d93e45c280e60196257f6b29b0a86b247cc41484e9d74a26a0b50c500289f1e9458d1b03350c1914b1a38bcb693955914cb27eb261a893da176d980db4a4f0e5707fc7333396be95711c7f18b2f61802090a2a33a4ad86c6a965921b9032553840ce15c422ce1e962063280d64b0b4b54846ffee8ebcf30d90058d37bb5c704e850e7117b73de9a587a657738d2a39a133167e203aac4c9ea2f4996ca8b4825b924b529f08b0c04ea145656049892b32224b4e5f611194821b1b456137a87b62256690cd1416c215ba842cc0205032f9
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xf3485a2396caa656b82c13005404b9b2f98ff707fadbea9c75aded586600ba356e6d4336e4ff6711bc4d0654ec433a5b295004d09b06d6b2c5ed7653ee1cc4d09b707fb3bd6b3c356bc34081bc8283b0dfa061e4649a99497a7243890c7943ccf2dfccce0e1aead9832cff0a476f1059ba7db93d05500f3ab4c4e310936444adfa96c4ae6858f90a0e5c34d3cd3f2bb97708cd38c5e849a146b4cb2cc8b6cf6202c02f6572f2a5d3c388595b84566422c821b1891f26a0a324c1608dbb34bdc93fa240a2a3686c184feda76fbd810cfd9f39b462fb196beae9471fd71974d938b70306b0010467f85af289740b4351bb4ba4364f749769aeb1bff807a94238662703ea8673da8346c0c61423a9aad08cf57e19e5b5d9fd85018d9a5e14007117ca3293f63103d5fb36407e66f88e9cd02a2d5831a82645081ca09300546c402391c0faaa19934b6850cf2cd25e56d0f30fb53aae4e96367ccc1b167bc08e9ae12faee914856fbce9689a5f6f3f8e475d33a44009b0311b8ab04305702c39005d6c2eca75cf0dd537905001accf3aaa6faed46c61c0f1000e4011defebb51b645d2fe2710cf0c174c996c144e9e58424e1cd3cebac0ac821b7dcd3de9157ea764e50188358d767fc13ed1350d2f12530fb7fd4f44039007a9e64fb2e6a030499a20da7506161804ad282086c6613a76fbda23b85a9ae391e69813857618a1d524f3a6026dc0086a76dd312fae28496048d6c387a5a80c1246d9254d9f72df2a890644d2e28619968432e14fb766bacf05cf1b1bf3eacf993ca6cd3383664d1ff43311f915401c144da361124441b5680633262b24c28c0996ca867b0b749281871df11b7ac41d62a94d520141b1defebb7e4559e6409391476ca88a67b0b5211091629218807778a79c3d10f05b399
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_7 := by decide +kernel
  have h4 : P frontier_7 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_8 : List SearchState :=
  decodeFrontier base 8 0xa2081b6d56430d4440bedb6c861abd36636aa88e285b9db6c861a6cc6d557a88e374b9db6d36430d366385b557eb357a890673b6da6c86330d366385ba5aabf59abd4483bb9cedb69b21869b85ba5aac65facd5ea2311d2e76db4d869b85bb9d2d5632fd66af51188aa

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_8 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_7) : P frontier_8 := by
  let s1 : List SearchState := decodeFrontier base 6 0xa2081b6d56430d4440bedb6c861b55444136dacc861b0936fb6aa88c36db5990c360a6df6d561288c46db59a4c84dd1df6fa6ab0982a250270a9
  let c1 : ℕ := 0x146bd265b2f6fbd137098a1d66de96e6001b8d29b246ad7b7d93a573f4eee24e96ca505b7a2b4da41a1423f2b7f4b8391cc10317a12aa518a85d1a3a45e6eb2a86d1c49033424b92143d3af4951400f0431ff32c66d427032b95aa4191d7b3138cb95a1bdd8b48edb1a908230c7c726c9ea90eb1c0996c163bb1464158d86181be7ace7052d167a2536001b7d5aa49c340e00b69b95b13eca07b53471b89f73d7a3fb6f6fd2b37a98710d8aead3bb044a2dfedc059b120df2c4e1112d29500a96f6d2dd0f14c2d85b374e17a2636b018655e13fb3c4e90d0290fef6f4b3a63fd1b7f2e83f489db9ef38f15e8d91a34dc15ae38e5d0cb5f346b6812bf67cd54d85c97624d3d1e96ca51817468e91bd38f1440deb4b3a63480db23ee624dbd8b1d3a4b73bbf5b46b182a451d23a147889340ca4987ab138a4c8d0e11c61cd5ad3cd3ee459f466c716f474dcccacc18d7b39e99d3234983ab4db678703561bd367479917bb385f8a9dc4c4ea29221bfa27cec67430b2593cd5ac3cfa0d2920167907700a0c2f3ea766daff2ca5313a95f127be8492f710db1956f3ce0d3ec9acc4e157edee69105a61502a4ef138161ae28c23fad60cf0e31449871b160c6a316ca63fdd933b6d75acf0cf5dc4d84ad9d235ed9879bb7b86b9b3fab61b485c121bf7cdc4f0c8d0bbad7215010561f3b143c35ebeaa210b474b011f18672b32041047154260842e8145457a9a63e7921a6e32c448840078f9b25eda592a09153acf0e16d959c5398d145c1fc31a8f0e127e09e5315b0b012315426b202591254800a1ce5d19b10b3c3f6414e298880996c433462b4710a6851ae08318888116970463e05e988c16a8b6fce3cf2ac851e53d89666278735d7602b0dc8b68b
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_7 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x1441036daac861a88817db6d90c331b5544513edb6d46430d84d55118cc37dba5b6d46430daac25118cc47db6da8c861a1cc8e96ab094463395f6db6a32186ac44191d2d5612890e63419f6ec6db5190c33242dd2d56128940884398cac753edb6d46430cc90b763a5aac251281108731958cb
  let c2 : ℕ := 0x46afdfbbb0e2a77431adbae84283915522a696e15c054c9e45b67661cd4a9c04ee50a0e263435ca9adad6a7dddc4ae1c90346c0c1463dbd282a90de3fdeee4373adec9434a2c7b6905d5e7e59498cba2137b917f0d3edc9935294de6c52debb06c2d7221b6e430b1b506680dc89aa90a56372e2b44f4fc5ce4ea62b75a71b2144710c63571c05dd144717730b5d92e00e4b6957b82b2ccf148ef78be5528cd7d52946ea890059a6d6ba082be16d58b24ee197f8e36903f8f6f78b6d52aa80512093645e2b4a0a594340480e0cffecc16cc4f10e50ca93bbf667acc2c7167696ca5146bd8a9f4e1d5b265b0516103aa8b917a6844cc2dd261eec5fcb384e0fb105bfcb38585ec4c4d58c4f9c839188cd3594a1603921c4ad48d4866a09aaca0800d08a26b51c35c046222a3bb2b96b13dc98b0e1cce98bebe309b9a82a4572d7c5fd5c0b59537cca423284661b0cc2bfd88cb1f7b20ffce572cad66e72c02d7253a3d03d23b62873ebc02a1a3af6c4ecafdec36d454759d5151d701c5953d3522a4aacfaf49006750879eb22db172c3df265d145b0510066c42c7192342423d2b50b80ce44da44d578a0d84aa9269a5f5eb30b994d1a0700a5acf6c3864938321ba6203d6554db5766bae96dea293bb144d2f48e92c4d3edd95d78d82c2a6aa0c6d5a97ac29e9a4eb10c528a4eedc45c76d64d8af0ece1a0702ca03144daead48575fa082832296933bb6d56348f4de6cc4fe141b86bc6bce2c39f4c4ea57c554c3cc98a964430e168508e28b82a80dc2b146144f4ebc3d7efade37c9c2eca24083871aab92c7f90a260613552407dc67c911a3766baf8db0488ba5970237e9195d620eeec1222ead59adf8d7eafb020a062469b8ffe785d5e9c3848d6862b9970
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x51040db6ab2186a2205f6db6430d36636aa88c285bedcedb6430cc6d55126ce37dbe5cedb6430cc70b6aafd449b395f6db6430d1a6385be5aabf5126cc67db6d906321c2df2d55fa89368d29df6db6419cc70b7cb557ea24da3486543edb6c831c2df2d55fa89368d3390c89
  let c3 : ℕ := 0x14154da0d2ddd595e91e45422c47d517a3cd3abd066d0aa21a693955eee059b79003e835a53d80b486e59dc9a6f0a41141bf1739b469135413edd9aaf33329647dc96407c0876dcac65fc7b5ad61612684707bb4161af127c2cee212c12cdec51ab34f47b7e12f958336cb64f422931d9ade34e0bfc2edd05fcced2ad82191e55f8d414905db5e876c5d991fc882e5554f8fffc1747d717d70c2db6767a93d6cb64ed6b56b6f3fb6723ec5d9064313db685b0b3c6b584e4fb88385b0861442989a08325906015e2fa94f475ee0ab62c4d3e531ef132c9f0a4b01076fc4d48fb0b0110550e83564688595b07d84b146bc3c337267ff9537bec1732c7f645237e12fc4d0505be53993adba2db40d1db17424df8cec184d540a411ec6c1f4514ab1c5717e12c3537bec4e98a1d6211c56b3cb011196558c958ba82ceb230f90756222461738f35d1f1f799265b0def954141198ff4935046d98fff4b68e575f2c7fcf32694b2fb0a7e95e9ee3cf3e2b44560b0c14a747d613654d4cb828e9c6000e3a75dac9ecacc7818c283818c8002dd7a0a1e000377173fd2b9018fd838c14ce90e3644f78b4ae4467c3606f6a9eb700048b82bdb459db893313f448840edd0fb825643e22e0a0fb77729b0738dd77772711ea4780e7a0fbce063d1bb6bbb45755c45c53c56a7d25f35e9a9e8b90d0eb95cad9dec489b591b46eeef5560c4749454495a43adba14486385bb5a9fe336afc7867253c47015a9fb34f99a566c3ed7b3a0fc4aac384103501317a68302839a146b5c696e24fe92b89910f35c650f7226cc4e15775a10a46b5c61582402a5e9237c74c312b3ae1b6765155bba5b3264665d2352a714692c4d654f4760c4695bcb90d7c35e364bd782c150d150e1055030b818d8040cd250eda452e
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x64d4569c629775b07d6a2f0f2cc3b6fdff645ac038e9d76b6c1f52b5eca4e8862c691364cc70c35d147ad0ce128356d7f5a35c5030179303ec14ef9e59334a1b4019d1e887a12b9184d95847a870c38fd070d949c9b515012c8c22116c1f75ed45522857128c887df6679591a9118b9cbe81f47901e2d3ba43fd17a838e4cf2d03bd42246be369ccd6fdbd1b53c70c0ef5b508b9b88995860484d8e3c5e171006747b3970a26c6936d5013a43d4f75da6406c651e3f0b3b9ef46965c16cdb2593ee83f6b53b787008f0660cdc03a8b86ec7c1b346352712656dc7e596bb3d50114a7bd1356cc62f419b4699eb02353a4501d3b5bb8a5000ed7275a56bb3c99a0a1e80538af63472cd7051dad1838c7d7547153bb430f6655150895b868953b14c6b755451c595807b1907668fdc3df01c4516b3f1cddee67fe6509331518e91e3534edcc95c338d4f1014ff1e17216ca0dde924b468631fbae29e74a85b0cbc336d933b16fdfcb3470fea652f455bb66a76617e0b223ce47eebb3c99141f529f2532dd78a9c56f8c578863193f2470fe950a24baf6ce657807b0bc39d618c64f82c88c7ef39123ef650a90d7e95a265bb353f65bb2e53d284ae257424e23ecd015bb8a4a4fef07ab89005336d970c2b8946c05294f8d3181c669fc1ac9212cfdee08ab310369f0bafab3240828664bd88ff8ffdc43d747dd50d440cfd1c3933ce561767993c47d265b279655626a3570b1e50f7c9864f0d501ce47a017ef03e2b7684ae15c04cd16ae9ff65bf7dbcfce9b434d31c57ce1cdeaccd2c041c553d9da72a6265c768c02b2e6ffcec885d06bd75e34805809a6fedcbb0a554d48da6d5eeb03392eba7d5d7c69f663106b728830d4b2653d5d7fd94a506bfcedb4bde572bbf4996c0a6653fad2c6f16beaf3b43a1368522c841
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_8 := by decide +kernel
  have h4 : P frontier_8 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_9 : List SearchState :=
  decodeFrontier base 5 0x288206db55a4c861a88a173b6daac861a65a4a2309b6d56430d3699439d4e6e7692891a9236daac861a650e753999dced25126d1a893a18d28

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_9 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_8) : P frontier_9 := by
  let s1 : List SearchState := decodeFrontier base 4 0x1441036daac861a88817db99b6c861abd36636aa890273b4d6a9b4398e4f0b7335584bf59a89409a3489ccc
  let c1 : ℕ := 0x1851e3585911c629775a4e24d713f6c9a66716c0c53bcb5c0d1b521b5c659d44eca7e12bf66a2cc5b95c2d010c994c2e3080e296459d2c681b15b7f59251582cc99d14848c591427997d45a3b75c1eb3886e45101c645101e265fbc0f898add23a4b138135c5187e1bfeeadc67e50ce137b9083428293a5c47dba7d65409c4c2e29364f172d4b021c496ddd7bf74fb68648f79b673b3716d2acd93c41ad430188b346821ced5b9b486dea52f016e486ffc383384bb05f5c416e42dc2c17f62ff0e16c86c96cd9e535c7c000d9d8b854e1883e7e719f1831c5c93cd9ce62fd68dc8dddc70e4cf6ffd8579b5870177634eb854eacd8585bd5bf8471724f367361470dc8d979b58502d5ce6d21b7ad74003269747e080d94b6ee46f2b4d6f313f5c57d39b5b8cc9ecee1e555ce6d38640ef1647c5674d095d24d99b5459e193e59565972945e858bcc698c20d5cc2114c7c1b0c440d5cdecea13361ae138795864fefb59461c9cad066db05f854e1e63c4af3f6b794d9860277b0f3574c8c65cc5710269b2f0f3654165dbff84709661521bf84195a336706fc35016dea4300c3818f52193e16c86ef0cdc03384c4da51e966151262311aafc271d8140f304b96aedf8e57e6b5a38542ce858f8f364d6f925f119eecee79daad910a146e7124244c780081711951b707c0d3e7ee3ff262a7723ddfdb451f604d71385c08814c7d5359d265b03df6d2d8b532f710f2db461e18b2dbefb405e34b05b4f49079716c385c372c17ebf7e1512bc0496f38913edd97578ddb480902016c4af9b07d62e218a2411451e3835fb9bfa8bd405bdce635378be44a0a6878d7af85443144bf64c1e6b06857669cfb016deb718d5e5c462c32c4de76754a5a0710546520d7835f41bf173d7b041976ffe979d4c9c3eef0cdee28df70ec7729cfbefd92c1fb4a5c959
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_8 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x51040db6ab4990c351142db6ab21869969288a273b6daac861b49449928df6db6ab21869b439cdced257a89327a419b6c861a6d1a8739bedced259abd44993d1d0db6430d368739bedced259abd4499469e8c9
  let c2 : ℕ := 0x1a22966690e5e870ad11b96b745c64478492f28656447a00db92d09e7688e593cd853c4fafddbcb585498e502a60475056fa6001074411149d1e40691bb47a63fd260e45560475fa0567df6982747901adba41ff222e29a401b2465bba20051ec1be878e89aed28726ed3276002b99f35c6fd3b16593203a136ac61141be80224c780328e89961a618d168a697c31c13c0bb25c5f47bbdb4e5c0e818789aedf09c30d046914e32d237d4ddc47623cd3000e455e2b813b9f463eab87805f0c4ff45348df5345ccfba6f11bca0ca92b6797814c38c529d61314461d5a185738752b62a4838c8edd6f4d280eb146b278be4636295c701774a0513d30731a638d0cd283597632ad414111a4f512b777d9c239690e50ead2035bb402c38e570d4985d1a7a1c250ead2030f435ce41cc3536419d8699665088f9cc3568433f347a52ee1e55287cd8a1d05c88172076c5daedf223b05f3d4280078a2ebb7d68dd824e789a64be25e0b2230d5a0ded0cfcd5bb403e2b468e9238e72e60c290d629c05dd3a4012310f0ee9d76b414e9485f3ecb001283429313856caad48e2575fa9dce981d7b1ae1530e3b8b85e19da59dbe0b5c596f1e03c38ddac0d461eae0a014cdb628697b16fdf78b4ae4184531732b73cd88d5ae50d018c991f0f343b6cb549dbfa060e0443ce9b639128d96e26ea480a68920119ce44a400d752c1194834d93137763dbd0290de3ffd8eaf411aaed5b9b7cd775ccc76f894cb741bfd0795d5b9b7cd5bbc0635e25c808d9508a56540661703b835b5fc11e26500ecb0cd9267e9eb30b7a5cb890026d41217662fc1adca290a7017756ee29733c1b06153335cad8d93f6cac36cc19468262b6eade5ca30a41140834c125650d9267e7c58610a95e4f30f3
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 10 0x51040db6ab4990c351142e76db5590c34cb49446136daac861a650ee769288c37c36daac861b0540993a39da4a243a490c7c3b1b6d56430d82993a39da4a25021d45863e1b6d66ab2186c14c9d1d8e7692894087519d2db6ab2186c14c9d1d8e76b34944a043a0f358a36daac860a64e920763a5ced669289408742628db6a9d26b2086bb9d8e973b59a4a25021c8c
  let c3 : ℕ := 0x2d855e46f1034dba0426f545d0469c99c5391a6a556aa2305f2c782b3ed480d36becebb3705e95c2ce44a1a361541d5142871f2fa6d953bba47cdd5570a8c0100096a6b03bfb6d2c3f1b1a24751eb7faad482870ed68a919ba6b18dd955a81901b2536e305f2c60acdc8a8c65a34e8291058e6d1cc6a4ac122b128397d2b2b3020a9486b057d94d0382fb042aad4b504104b295920a6fb084a0ec15c204cd893c00eb52cc9e9b5a676f3a2160daa4d53b04d143bc0608762d73966c4dea13b18465eec952c9b4ccefacb01d22b02001c944beca9a2a1ce4e943f401076621b208218b010b94a7f4ad504d07481d919e497a20741078952c984e036c0a92b4b8e87a92451d991c14cb8eb10e92451d2800623ddef9cbc928629224f99b8490f14f47309c5c552b4ca5b12b326451de2c7ac74d28392db5343ee62f928019cb468e0f009cb4a18724a9857016369269ed3c38935f3703bb42394e8530ca9b9f203ab4b97cc68e92ed9c6955e16fe34d4acc18dac3a440a5b12bbd31d30e6c0d1acc916b3131e8cd43cc539d74793f080103bee9bc9236e0d1f143915621f4cb6d4d42f751522c5ac0079eadb53f0aaadbce4acd8f119d18cdb3d5ecbeea4fe9b21733ee9b849fd7402685ad11a99f4c9001ee4fa1def383b27e36bf15ef92bbfbc21e88e0b20d75e4435d9a16b0e308c2eb401c8bbb6203ec14ef89ec65449cb460eb99b3244091b27edb9f084a0dc92a599fbba978a69b8501d3b5a9f1bb20dab00f6e5644fdcee11d661efdf214cc9ec3915700ca1c38894fd15cef53bf7464d091fbf7464e39c1b8e32fdd19329d78eca3c541611809316bbb788087ee35983e74cedeed0929525e6699747fc09ba6d88fd518e992f9a7f8d70aca8dc00a907fbac7008a2ca87ef9d
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x8e509e7622eed1e8e4a4cf0f5f134336f3f41708e59568b45d5b9b479013a4a13c3050115dacc17014eb6d811d73810ef1e530076612e1c094c010a8b0f93c303646b23e488f0c1aefecebede5303a44511b47bbb533453a7a818cf93c306bb4aeca43f30948356fbdbac8c918d3b62b834e911b47bbb4a0f9903c30257f0f0c01ec1cc39e62a316b5c5f5bb7955cd70c262f9ded7221004667f7eaa630e0dbef488cc30ac999a6409c763867f1a307867ae9f56b68b88b8dd7ea0756ad717fdd56bf6301e7bb26cabb7c85809cae64e0bfdc8fc299a52835cb663fcc93a4f0c07a714337bb42e55c26d3cdc507e82000459cc34daefddcb440c01df7b0db09b38d75c843b009867f5016b40a411b8ab04372b00ce4c32d807ddfeb4c528354b4a6c896db5cc650126bfeb36123c307a25bcd3255e96e40d0d622cb18b380b47ba2390a34a8c1adc8005ac21ca9a961e907d012af6224df8dbadc2b0eb575fae9fa58702a41f6656aa50d7fa67fe647d5d7f890820ef78cf8904feb3c3017629664a95ddada4893c30f6d1669bd1efd8d8ec08c46e2ac10d61b2d806084ab5cce479c819d8eeeed63b2c884783d62874337e1a3324e93c301e43311671ec7da910807b0f740e00888893c3062b2c073a456919bbc6e9cea0cf0c1dcfb8e8b0790ce2adc378d1ec2cddc018e8789b6a59d0380238b9430d57010d0ccd2d6aed28bfb223c5c383007b0732a316b063a00a24934c52d29b22689a209b783105f0f0c048c00fb1a808cb1c8fd857685b7206255e8e0c01ba0bfd6a9902730006dad5e4051e2ac46fe0b31b9b4ccf82db4d4d34bd260475bece52a73a2430752ef05afcd0f692ef2ed88054a276e1808e828c171df0437ac16e1336bebcccca75f56d32def0cd
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_9 := by decide +kernel
  have h4 : P frontier_9 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_10 : List SearchState :=
  decodeFrontier base 7 0x5127040612893820b0558a24eb0938413e182a24e9ccce4f612d5589c391f0c151274e6671d3096aac4e13ce57c305449d3499d84b5562709e3a319f0c151274cec25aab13869278e8a7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_10 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_9) : P frontier_10 := by
  let s1 : List SearchState := decodeFrontier base 8 0x51040db6ab4990c3602718ca2389cedb6ab4990c360319449c38e6adb6ab4990c3601528ee7632893882cd5b6d56932186c03ad1dcec651270a8834d5f4e66db55a4c86051dcec651270ea5441e6af876399b6d56932181477d39d8ca24e1d4a8943b1b6d56932181477d3e1d0e7632fd449c3a950cb
  let c1 : ℕ := 0xf68a18846d09170118889196191ea8a45ac86df8f37300f899f698f68a18846d09188897011187df2b0498ea8a45ae9cecce553a7d102b63b1fb192ff7561d426965fb7391bcadcaae36ab964cbbddd5c7eed183fa526d79db613744ebe846daed6cd6f3cf4c35954c9b4a771908d1d4e5c179b2f05818aa656a76fb39814e2b5153dd8cbda4af4b8ebf908478de5ffb326d17159812f76a97de3cc46d8888f9326d224c75854c9b49c48d62ac97529dd2812b75b855747c75746fdc0b8216ba4cf4a1407ebb75b7e5979940302f750d811d4b8ebc0fb4ebd326d159188d48fa4ae23a6851aded454faf4e9a146b12bac362b85c0e7111561285ac94d2c7d64b2d4f79d32cbd12b774f0c9b5c71747ceeba7ebc3c16da4ed3aa29b13460fc045aeed12b776b0dbad0995b7195ec34c3e43b936e4f326b0fbef4ab4dab78c0102347b777c90237eb935762083bc217d3e9ba3635000a42cddba7e387cc9ac3efbd2ad36ade300408d1eddd8b30237eb935762211b4d153d093c39446e69bc0010de14844577bcd6dea2858d5a9fc06b0ddd00438c584afd93c3636755c2c7e6d1154015c3f60db5c7b6c2c4ae9ddb7d9da6549aedac3f64f0c1dac7001a133b5aa43d15eb728a90c287059a16aef4f0eca6a90fc111dd15a19eb63676c46c6d47bd1728f0fcee0d7dba7e9cc6d00300beea7aedb48ea2829780d004a9999053a7410d28e800c9ea6af34950657001391ab6e1bff4ecc4f28d8ac46e2ac10d51292c3c32671a4c2de30a7dd2a502ad483cb034a7b18ef6a647d283557615f660d4c872f6e2c4ac45c2ecef44ae0d48325505d666c9aede5854750d55014e2adaefb1e55c4632499f9a1183ce53e459050abd3b8a4f0c39d1e5a9f7854708f0c109296919cc5ad70c196ef16bb
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_9 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x5127040612893820a893ac24e084c3513093a9c10d80a246c2d86c256275383331980a24342dacc3612b13a9c468f889
  let c2 : ℕ := 0xa0e98bfc20b3379182b021c5a56bf304326ef16709fd41385475584b79376726ef167090a9731c04dbb41a7d0485fcdb5f794d66d567c68a338fb36d71cb5bcf967f8138afa209ac5111677537510de0c8c8d1e48838f9eab0a663f366ef3f366061e599323695683f32c199848a99c5e654d0c09b2cabb6d0190e33d3a454d083777a568699b4529dd124a17aee27d40455eaa2e9455703208a324fd0d6d0ad264c1f5a4c86d183fa54442dd25bcfce92b6290e7015d45aeedb41b660cb3ff5d7917ae9fa2c06316369a55fbbc05b84512b156b0c5acadb41566dfbb21b460fe9698dcbc4c11f19f3933ae9b4f3b1486b812a5f08c4ad7e26dc6c0cb4929e30f34d3af69502229035d3e8b0d4991f70ec0812f83558240805bb4dcda514c0eee3080cf2bd03b02ac3bb6d3450e3053a740ecc9625c468a4f1029d76b326d09a29b4dcdaf2b0041d2c0410bb4eaa2a608464f04584454f12bf669cda1ac3c06fd265dd004f4f8af88b62c592842ea1de98c5bd8bace64996ab306190fbe6367e1f43910bc067d16bbb6d3cec5920013c38a69b70f0c5a8d088a416ed07d182a7a59034d3af401ac1f5469f714dd530262e2903a9ba1648d1d06773494200bc5e467da514c2455ee13c7f3bb6622a99f09e85e6669e200451a76d008550c54de2005485cf05e63d4c0816efb9846d70f3d8c9b49a47d187276b925c512825b8a4940851f17919f1095a03cea8a45af7211c19110062d661e9314f946fc316f9f8c1ad85128e6894f0c2605870cee5a2ce8d92b075cac0117274d39c586bdc5664cf1e2192fe7564c5a91f262504490c797f02cf169b11673696913bcaec26c38c5b895d1b41b454055ed74c48f0c2f85b45beb4f6265d35a1f451be9820c6
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x1449c10184a24e082c151275849c189a8a24eb09829c18df4a24ea21a8c260a70847c2893ad4613053888195449d433e1a8c260a711033289409d7c35184c14e2210c33a88cef86a30982a04e2210c73311504b
  let c3 : ℕ := 0xf4d445ef6ecd8d98cad40d84860aa4afc8e0ba4102844389cc7952b9059abef59fb66163f3b166038065bd63a1da1ab5c9b1e93516f5f78271484861685c9f150fff55b9e0bd7eda87784158286e6f428db3f8196fd504143b968cd70ec1f57b82518af5b93c11897d9835f541cb70390425040aa6454f2950cfcd15bb0bf56a5f9b4b3f34f4ec1b2373332b0e09411ed5c72ec1a5418294a435e401ea55f49d3abf553916d78b50e04a97d5263437ace14ed9fd41159a467f853b72f4d9abcb83825b641160a9f5780d5049052cf79e0e37d544593e1b64590458433f34f4ed904f8748ec4e7add1bc3f3733b6709a941158a9dcc94b2d916662c73b91cbc9b17b30b1256f8748ec4ec2ceedccd5afd5bd472c5b09900f314aaa5c9b1c2d7fd106919fe1954733a62a5d61cb028cde5f1ba322b65cce757c4b83825225e582a42d0a915cb897de0f5540e54e08cfcf04cf4d10e63de44fb825ca3455f3137332033b488b898c8872d2ed3967fded26ca6727ae73f26e89fc1c27344479de4c5ce8ade4c5ac51a6512c26415aff319b0e021e4edee7fd1c16ab5987968c9b5db924b59145ef89186fa49eb503bb733442fccbc9b32b3239c64ccb66c9b5812789752b5f35496bef63ec18790a0ec9b59610a55e5034a20b8cbc0bb1c160a71b1e691513b3780717bdd59818851b5981b797c9c995aedcccf2e2f2ccf3db057f4b925bd5ed91b59996e28c5ce5672596cc2a6f584af506380a904083b0990732e8cd78496a98ccdb4dd8d514aced0eee479a56f8233397ac925a5434b5916b2a91208bc9b661e5a042cfcc283879506492eec59242de4c259a8ce979d604a98f5361e7b96d1642838ed9027d65eee3265a871010599259120b6499456c4840197d003c1b7131e60ac59
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xc962d8c43ce1d8c1e58880ded0339b63ecd0fb91e44598b040e1ce44b50bb3e4c51664a9429bd626824898c1bb95b7753cead3916e03f15b54104164653eb7373bdeb64593fb19589a941380eb1859810b4f33dff2d6a1ce643656724dad41e16ad166a52cfe4f3507f904ac5f33850deeeb999459266b251653234f0d56c6531591eec45433f3456d612044941b1a54eac283850d7d2210b46b917fd648f2c68013b9d34791c027210753045a40879de74d1ca57790245b68645641bfe779fd425fe040ed37e0fc55f442c791336142dbebc26b10a436a9ff78547409c840f91e7c94d3126fcfa43753626d93ab985d9a19116d7d0b42ed85994590a1064143de6d916428e6e5cd457531e410d8c40f958a9f1427262c38738547459295b13ab44485e14295945bbd459062161ad06f79fe56d16785995413efd6d9c26baccc3139bfa37c721626d9726b90630a9bd65012b530406383b4d9ee5f12c67516d4ce00935681c1e4450a0f38e61ade541b376d9c2408d2afd8ffb79b6709453634f16641a9bb5339b04565854049f0614b099042aa5628a76568482e62b5143625f6f38d324f4dfd2a133a94ed1e470116119069f8572196f57c4400a56d111335f670f4d113738a36186e629418ddf047c1e5a1e3534c5a61fad76ea52c046c41858087279684556a335f6a5f547966906c59242dfc1e4e009689cd10c199a41214cac483d2f454d321c0cde0fe009cdf192401c892e0a904599988df82a9bd4cac895f39040a016b8140d850ea17a65ae417b57df3ab5a1f377af056ffd107fce416a7fd32b163de906f1909cdfda8709906eb09907f1f0514d338021e751e34b8719858d789cd14efdc3395bae0b78d7c534cb058cc6d985939b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_10 := by decide +kernel
  have h4 : P frontier_10 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_11 : List SearchState :=
  decodeFrontier base 4 0x51270406931984a24d270a163309449a4334938513a18cc05128134ee6a349609c431f0c7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_11 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_10) : P frontier_11 := by
  let s1 : List SearchState := decodeFrontier base 5 0xa24e080c2512693830b0980a24e268626931984a2602713441b1984a2431d9a4c04e268a4
  let c1 : ℕ := 0x4f6b0b0fe8aeeb13db3463e864d6a82f51b369dbef6b35d5003da4c15130f7e8a06ec58d187c85935310035b456d5d46546cdd05791e2c58d986d334f89d187d64f32c58c30de3539365b36f7334f89e933fda758d462d2550b9b1826854f885e1255938634bb6f4dd9c7a1c26d306287a4cf96544d12dcecc137424ecd3349125ba077431bb4bb6f4dd7664125e8e57f45b60052e0ee9ed8b8910f21a7504e35fd5c0cd4aff4aed288d273b73de588083ba3b5c0462225431cbc84a0edf9383b221cb5130f77afaf1aafa950305372415a7b065b718cdda4710db6c72c1a0ec3d3fb32b2618122eb1cb1c3b570118888cade25d195995fb567bf3ac08c05167099053ef78e00bf0fccb82a7ec69376795b6d31375206e4945bf32e7a931cbad06c4979613802ba3f32e0a7db5d7a4c2a9a41c0ba02ee5752e0abe51cf80bad7541be412c2422d9858d888811e9f54f96a479c663ae491e6e8f9186635a4598c30e38c26413f33b5689cd10c50ea162c71e3907092e4f80bd7caeb8062a93616029145990709baa849ccaa01a3364618e3abfbdeaf44c90da6ce552be80eb8e78aed96fcf645b2fe96632e4f789731b3f33b49cd10c1ab2f821afaadf6dfd32b1276014caed9c95aacc0d952b3f3ee4c6c590e32b7897c05b648eaed90a0e5b7f592b6506c4a999858d10ed91e5dcecad88881098ff55373042c12dd84589b6506efcca93afce1164967dbe9344361545bd43ff3ad9bc6a49cdfd79b41b86b42816931df6d43795a4d5663301e4fcc9cd10d54d65ac915d9143900f6fcf5a0ff5346b4fb64e23de544d75ceccb3f366388aa4da0165450c728dbc61ac50c728dbd5695b4e263de512a41bfe4599043b898e4b5ff52123482e16fefade6d62f52d47944398f70a8fb2d4dcff10464ff7940ec48a871b1314ecfd4ef564
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_10 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0xa24e080c2512693830be1d0d46430980a2562713471be1d0d46130160a243321589c4d208f874351a4c2602890cc8582b1389a41640e861300ecee6b34990b5582b1389a3d0f8ab
  let c2 : ℕ := 0x6c56df34812633abd80a0e77b687fd427c8a6c00d86f052d482e68d2139382bdbb5b40d175190ac85793059c2482f80331c13f9993bc87b9362d9e3569944856d113016641c24e6f85224d53b41ee910ab6e6650c449913e28d8957af973743b5099d456c49278d6958628cd715d913e28c5990709148fba0a3f7d8f1b5b5c17f6816d1e0ab0a0e463b49d9bb5ea04feee9db5c107b65b8174dba66ed315066180736ccd0ad715df1913e28d067eea5ef59f4397bafb8c9c9a66142b663cbba6dd8eb9bb9e3ba49afcd715ff6f00e3e3fd0c9d3b678ee95a15b003bc4a4f80d5a01c3b678ee946565c5760b16774e41c2697be82d04ff12800ca0dd9fdc783ef61e0aed3113ef49685823dc711773bd2213d842b9b3d25d4aed3129bb9516f1d3930a3db0fb7f78cd75deb2e0a46275680d16b2a3003ad3a6a59731bf2366af2ab3c458e61deb3cb4367a08e06caad310c47a17dde2c35213421ef4fc7842b76ab3e40c4906ee36d6a959f94f83cd1ed8c0e457185e4ce60c5cec849f3d87be072665273706f3a4dd24bc4b322205b99e3ba6d4c8a9d0956f69c76020ecedf93033a471d8083bd634c691c430ab4c676f3bfb3c4419a377e3ed00f84a65785fa1bda6198eb8083b48ba05b658ec98e3fe1397ba555196357511b03b554cdb0980ac1639638e3277512bbfa055ee58f68a2f85a567e88fbceb24336b8f773c5a9f356136462e21784bb435bd5c4cdd85334f49ed9abd19eabb53783fe3328b21366632f50e85668afb708ce74a2e58fa0edeab80565e28c3bb733274c4fce9bc3babda4c400e513a3546c16da458ad99518d6385fb980681ba6f2ed1ed84cb770178a2bc5eba5ff5b6774c9eee50a0e263d47d044e9d8e572ef42230163da617dcc6f8cfb94bb6f568cade25f7ccd9662bbda48bf1e0c6d099f8cd2eda6fb922e4b9d458da168d0d92dd
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x512704063309449a4e102c2512690c7a63270a27430980ac51268f4c64e218e3602b1449a441e9d0c64e218c4602b1449a3d3a18c9c44218a5
  let c3 : ℕ := 0xab9ab1e1099d45625a779b837fb9634d500f9eec5ae7028cfb8085bd7376f144d66fdb3844c72c58d98d8a2a956556d5edfeef9cf3dd79ecf9952c9f22a755b9932c7f1b5bb5355b91b7fb0338fbbe7f12a995b930632f2299456c1321e7b59578e070c71d50665785f5b7ead31fd75a64c5ecb15a6d6ed4df2f8e5cd456e41265c85595212d9b9fbbe7f41188889cf50c15ac1138665af192e9dca2c81c200fb8a9fb91b046222ba3cc3f7b08bc056e9dcb05f2c22f1a9ba4aa64c8a46d4521274731727e063ecdd6e61ed43fcfee46e4d628b41034ff922bb6345b521262b63af17a3bd05c6f3d9b4737b3d73b5b8b4701188889db2322ba5742111975916d7938b19f6ef81386e9fd6bb3e6dae974d4ed273a2c82044369b08c23293217f1e0485e1535903b639e3ba6d8dd0c58f3af0b58e073fb1865448da5cde7dc260f6ed0945023633e5bd7e04311db15b6d6e4d59b201b3fc7228882efab58db7868b228ac9db63741638fb533bc0bbde15b281068aefaccea2eccefb885a8ccc2c485dacaf17b6377b1602185a127448d793a2d4c50b200db823483ba49d1234e937810c47e672062c692464db5b8d7f136b7a40fdd4f3b568cfee5ee58cb19d45c8a23eb0cc7020cc7a2c886dbb3d6f0e11a22d07bf88638021b3a7644ff20e2e9289c3b5c10db376e91cb124d542fdef810dbba458e3ec15864e58e17a2c82027548455bd7903fdbba4232044c82190dbba481c9fc636f81113aca220ba5351630c6190d520f3d4536e07be6c464bef921678f014ceb1c9fc54cc331e8882138178fffd7b961ba220ae9743bface1392315e7a220b5b7c4d54b925d6399195a561e0a0e147a64a82c6d310032631434cb0479850ffff6b566473933db2741898ceee30590a0e363a56f53b473895919913c9cd10d111642b74e41c252ecf1483
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2cad66c8ac34e037b8034c22036590bf016c5bcf24fad750c779fb0bb6d6a92071d521775b08e4b15d90d35b50900c50c79ded46cc5bc8ad41d580cc308a664b9bb14207b6221c936a3355b003105cefb9b2837661f8db823711773b403ac64b723e41bbcf410e08c207bab628ffc23da61deb213343b9ba9b54b84458f7ac84c7aa918e60db2ab163b7bdeb43608e06e8cd00d3a8186f751bec592ec57236a790dafcaac4bbe7d21274bb627aa9ed66f30f38414033042191d0f381527b4034e376c13ebb3d6cc8ecaf5caaff92159b305c1cebe056199c36c65eb33fbe53f6184ea6eab5dbb07909eedb958e9d4c072ec19147706f9f576cd89ed9cfee6fdc1bec15e7d0544166730e1807656d22bac27be53f67af705598cc23909660f444f1cf3af9b540316f1c7f983420f4cad09269650bfd98c61bd096d60164e2bf9ebe30d3dd4c1d4522d6d50beb3dd53914cc6d9cfd987d893ff99236bfb9a7ef366df28bc3352b30197b2fbcd683fc9a45bb8570dd4a2f1ec2cde64e592bd7705137c08b1b7f9152fee6f4b0dafe56c859246775c7b06b3b3a37cb04f017bccad20535c081bde056b061bd2930f691471828cf53608f3afb30c1527b726403f49b04c1535199cfd987cd2ea96544978821b1afb3a6274ff55a528c23ac50cb5de28c76fa19db719864a399bf3d98dd4e6ce62d88887011f28b2056c413fbba76985f7d334e2f779830b0f782227500ce2ecad66ee9b9b23420b55131b500f1d660eb8535a51cdf6fa0b19b50a7aee0d35403da36995655d00c84d9ae9115bd5ec1b23845a511381b0c5cefacc6591b224639735a51cfe4d0956d08c837d44ec122044d500cf9deb35ee85b43008e7bb5b21359578b5c9ba46ee9162b403f41159b1d1135957403662138fb42ba1b44b30544e5117bde68ed698015bdc177c724db9ed9b0ccc118ce6d56e86d694734037b3a1be7b59578b6e9
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_11 := by decide +kernel
  have h4 : P frontier_11 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_12 : List SearchState :=
  decodeFrontier base 2 0x63309449c4d140c25128138618936d8cb056a6d147c3a90caa

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_12 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_11) : P frontier_12 := by
  let s1 : List SearchState := decodeFrontier base 5 0x51271343031980a24e2688160289409c30319589a28d90a24e1e9d8e8632b1346021990a24e3b1d0c656268f4693015069
  let c1 : ℕ := 0x322756aecde9e1b9bbba7349d8d5695e9cc8b2c6bd0d3c1cb2f86c18f856d11323b49cd10de9b08493b83475163198f2c84d5544176eb742bc44f2f19329bb52705e03d08c8b2c6ae0c94e40c0cf2c61badd69984c926c6ac210f6d819ab3cb55530ca2e6dd31b835e6e5b9b77c4f072cb3b40cd796332cb4c5a8c64bc1931315e19ad9a64e35547598063303727d552cb9c126a381556e64ced49bb055484e31998ccb2c453e3656ba31cb9e581c1304ad3bf64212336eb47b99b63ba458add5dd323308b4cb6e2866364c3555f5d460edc1ad4f6ee8c72e79903f0697b39350598e9fd2a31137ad4f6edd40b9b97326b5243db644ff4312581c17cb2737cbf462531e41669ade0c2c2ed26d99588cc4821dd34c5c8e9b9b766da7390675349b3f36eba6732dbadc99e2628328362a98f7f429b51bb3459233b9b7664c355406df5186ebb67fd09790359e48d6eb1678b74e933d90f6ce4c755e30462226b6793db606716ebb6494dad186ebb6774ee8e79284cf8be42e094592339e5adf9b4add3cd4dbf5233060037cb783f4a1f758cace8d5f41607669e68974669e55eeeda834a575f2f5bf09ad26c8cd9a795a32b7897b759110fb98b8bd072e796b742c72f58cade25d591995fb750f409cd10d6f5c151c743a0c38ade65e8ef54cfef69a6b661fe2b70471be9d3d03531c405b9b2e301471408ddf1220592a9fd453b6c3a81446bc5eba5d6f5c56cc05cbfdc821b1b229d63e783b5d588a0b844f3975bc0577281b2b513c8a29fb2e63e74c0ece98c76197079afa907d4a7cfad093338eb7e6e71c50d21de724781be628d334736637539b364ff463fd594d14c85dc33e61b5aa2c815b46441d63a06f104dc91d10dc19b30e20bbc41370681b771d20b98f7b048b02d0a046138be5d6910044abcb450fe23a79d50f5b545322f8bcde15b38b
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_11 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x184a24e2688060289389a61102a24e26910763a3098061289388a441d984c03a146d6511f0ecc2602bd588a3a19087
  let c2 : ℕ := 0x6035f58888bac4ced6c1050c82c41de6dccf994302f5f0e486acfecaad80d3959b075302b339f8433453cd32d756643bb03a3a7417f6cb886a3bebb834b554f69989d30d556037d4ed166e0d2ddd48ccf8e3a58dbad26f752836033a3474aac8cd9b7cd1185a1746f8c406ac8ecc0bd2837c33b48cf753fb7fb476aec28f215652b0c37f13892e16aef60c28dbac599736b6e8fd2eaee00c094c4666b052e0a054aace16d40bcede2830569380e024664bcfc4e25ec52d355032f5d0e1f4cb83944d80f580d233cf37c3d2ee440187921526fb910069e167258033f36630fa70504e6cf750eb85310d7366331b3b50951333976c35a0f6892b1f3045285af9186f76ac175f0593b5587966ce30bc74316526d9b38c1c905448d8f8a995b2cab44a7c4b7fbc233cb90a064ec94d82619e66ac84dbd5d89b042b253d549d1239abdeb9e64ed6bd19813ef217fc36693d0a1d4e82a71d431b34f4286b58d78d15c3456d48b4cb2d111e6e9c84e8101663df58c6cf0d6e34c528656cc2882e606ade0ea0faad8d3cccc8142ba1bc6701bd5e810144ec60b4d83d1bd5d0ae1950786d24d3168bb052d973d673f534a2179db8e48c57dd2120b6b5318cb7d54160f442b9ab3cbf455790a28193b90bf0b32139e4c1e0d759ab4cb7786e81d687509e767993b68bed5e0e6ae7993bb74c2c0819e66ba0615c0699fc06b729e5e0dd4c7bddceb9ab344bd4c3a064ed9ae401e3928b4c7538059ae4ec097eb64e752bcc66ad30d9add4e8193b98f766b52f4a64b8c2884f0115f775331b7f457df1976ca53022dc5424a2ebb7ec2d3d1c7b6238eed9c5d1f5bbc05e089f45568193b1ed83cb2139e661c65ece86d50e79c85d930892e38a3c3549fad86d419abb83cba064ef42db961bc3549f9a0b4c4956579f5d0b441766b3b526c8cd10d11565b9b09e31cb94d54f07062cb
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 5 0xc251271344031980a24e26914c230580a24e269145463308c260289389a451e98cc24c950c460289389a4531984993d150a5
  let c3 : ℕ := 0x168b2cf9598add8cc94d81c107b90c7776c4cd04d02f12d8cf191258056ed5555507162d2a19bc057784ed02f125de0710ac94cf2c056336c3d959b2afc2d98e101e99e97656656083286e352bc4b6335a034ab2af12d8d3cb4e03113030836e338029d5c532b4c366b78225a0b4c49d65e466037d742d9ae6e5c886acfec117d8cb2d30a31ab185a1387c35e33fb7c3942c321785c8729465b9b0b5712a17a66e5df15f4e8882db8ae48428c8d7a0a31abb56e79c1991197a6e79f0dddbc7712d557a70e3a4636204edc4b7adf52a794f43cfb075e0ff6f58ed5eab062d3cab97316fc64b0b3697c0f8329154d53d51b9a1115493100624553bd2d3c3419b0ef03d9e0ecab2c3941fb6ca0dbbe26b4d690a3493c2322f43c855e9e101e6ec28c0be8fd0c6cf854d4ed562a5288b0674b15c6d3159b6eb73cbdc3c37dedd2b5d5760e79de735c4b63336a335a9ab20b71bae74fa3acab2d39b371b1b30674ad472617c4455828da5acfa061b3455f0c52c6cd78c0dc346cc8870e3b9ed485377706ace0473a8c8a9f811c54b95b9c44611a6d18e62f850cd7100688bee45dae74503731c446b9ee4186ce31569e52413041eb6067ef796e340b36af2c67cd760f793e8f9e47ade0cb4d8cf299fbda12711fe735e15486cc20f2aef37add360e794b306c4b9452075e0ee0490c3c341938d15533505d4d78d62e06c28cfd63360475056fd28cf493ee67958f2d811d4850a3ae74fa0a5136fe75aaa4fb9931597d742d9aebd3049b06041648cca96b6e8cb028eaee00c6cff95653144ca8dd90484760e79603803dd48cf7944b073306015536323b75f6df0c213f36eb49b233abb1e428e00f752339244bbd096eb993302f45ef32dbadf6cc8d419149ba58766663b0579636eb0877568803474216eb49b5228312ac4391df832abac4e8a0d70ea5
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xc336637997213e45b574287228b1b60e796038030d532db53ce5f03ad327622e385cf8e3588b2766e5f72d8e385f6cc28f81d2b322cb9404af17ac0c39b978e179e2762d58a2c820cd4c93c1e9de058b400b66c59fecf916ed8c887381275793aaecbddebc5c42dd356db385ee398b2178569be04716a8b2080580bb8ea90a33b7b986d002de6b07ee51b389e168b234cfb8e62d069f854768b23f5c4b13076507ef8915b36f761bfa3dc3e06c6d86e2dd0648db028e8b2321841c5a64df62221c7c105a159b63e7b08526d105c8ced8d655cb2d26cf9f5d0b66b0a3564494864bc18c59d4bcc3084da8d0ae86cb2ccb9ed655e7591b46331b57b1727a1b2cb441763e752598212334c3555f5be658c15662a6571120e70b1f0c37ea544885c29425a468b2e1100d78bddf1969b54eddb76957b46339b6333574073185ad55a4ed64df1c1066edd0dbadd949cf6d9882d82195d8adf22dd15bc64c5786830ab40bb26d55544b2ef8ecf2c711cc84e6cc714b228b1882f1dc6579633806018124c564d95b4812aee00e0dbf7533bef5683c20dc0cd4f4699abd2d661f4b53d6f366c9b457ea3ace4f28f7edc0e11d57164ff6e4f0931664206eae313d2e33931d686d2d125d8790eb5a64aee0f7512362d32cb44a74447533493bc4943504428ca4df988b6640815d204abb803fab42b033218fdbb1e569413ac04508f8feaf750a708e82e0d2d7c1e5e15ed0af1162598a3b56a3acb0a508c2de3758c4493562695dd52d45b36322cb1a4417a3f74c5d4fb91006abb1e600d2d162177046050a4405be957b6f3ee7756f57663cb72b5e43add2305aff5cc2ebce6d4968f8ee82d0aef966b4c4401883ff5cc2ebce6ef942ba1bb745a6cd68ea2eb12d3d55d8b4791db4142ebce6d837542b316756f3060336a3dd5554c366ba6b2a8b598a048d968f5ceaac851006abb803
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_12 := by decide +kernel
  have h4 : P frontier_12 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_13 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_13 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_12) : P frontier_13 := by
  let c1 : ℕ := 0x286cf2c6998f75b24b4cb2d111e81133c14150530852b22d9a58ef239c56c31ab053c8b0534c3cc340725909ee01e100c9ad1926d550536638066eab525e1f6d3966b8380c0403682337c3073513a44dd67776628f4b7e3dd4f9958032ff72f972086c60fba74b8eaf932e815d588b8e8fce81661cbde235b0c6ad3d485d6d923fe914c28c42b9d25b228b356339e5d128409b4cebad9360c7a213119288f77791778677bb556f2816038eb1e6339e53242feaadcc7b79b8c28c780d9b97ffb777b10c3bccfbe6528c47bb12d37ea2c8aa2d3b833cb213a0508d62f7a614ec15cfb423e6525d4e2cfaeab7902c6cd32e19ce52791705595aa77290d2be962fa93930bbad48dfaeb4b4c853e361b1ab6647ed518c85e1580e79533cd4a58b7e9646674cce9153ef335633047ab21455c36435e7ed88de48fe08542679062a9e1cf866cfb8e40d80f3561b0a3e1789603c87813b681e17894d56919dca2c815b10593ffb2ed4d493068edece0155a0580e19c44b4d20c30e6af7adf0d44e0ede65f90c0f79c7575b7b28d834c1230171b3413cd60ec1ef4102ccae06edcc51664a4e3d0de0c32855681603d0b3a3fd712cb4ce8cdbdfb946361bb1b849b3d333a32abb00ecabc4b143bbab5d6e14e4ac74f0d2c3c75937cfcd9ac2ac3afe8c54dd3f6d15a5ef0ab440270d5a5e1b3cd5f5be3d0302f5f0ec195283cab2d3146e070a37d56f5d9512524e567b0c1101f7b
  have e1 : runPacked dictionary 7 8 9 399 c1 frontier_12 = frontier_13 := by decide +kernel
  have h1 : P frontier_13 := preserve_packed_eq P keep e1 root
  exact h1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem replay (P : List SearchState → Prop) (root : P (initial base))
    (keep : ∀ n code stack, P stack → P (run n code stack)) : P [] := by
  have p1 : P frontier_1 := group_1 P keep root
  have p2 : P frontier_2 := group_2 P keep p1
  have p3 : P frontier_3 := group_3 P keep p2
  have p4 : P frontier_4 := group_4 P keep p3
  have p5 : P frontier_5 := group_5 P keep p4
  have p6 : P frontier_6 := group_6 P keep p5
  have p7 : P frontier_7 := group_7 P keep p6
  have p8 : P frontier_8 := group_8 P keep p7
  have p9 : P frontier_9 := group_9 P keep p8
  have p10 : P frontier_10 := group_10 P keep p9
  have p11 : P frontier_11 := group_11 P keep p10
  have p12 : P frontier_12 := group_12 P keep p11
  have p13 : P frontier_13 := group_13 P keep p12
  exact p13
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (1342 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true) : False :=
  board_of_replay no3 hit19 first last 1342 base support (by decide +kernel) replay

end Board1342

namespace Board12350

private def dictionary : Array Nat := #[
  0x59f1c4f779bb07192cd91045da1d20e684065fe2e470d96cc4bf10147977984a13cc8eb0cd01f9e11180b8b9c50830577b7ace464386fa9b4c8be2fb0d1091e1fb3a6f043890727de24c737f9362,
  0x31d18c09662160db866e90f217597278d1a07391c70d606751cb840129043a75c105f193855bde3b98da37e5bce90642914568323050d38629c40df16f8160c4ff1a30c0b834b6e4390ed06d9c2c,
  0x17b0984450215e1f70d77e34ad99e42d9f02f3578433613d69bb48d22a91407853b4161061820e0f7efa773d0928323d6c6c030a17d08c43d1c52e176fd372cb7630917904b3c1be024d111d8898,
  0x51ba2e90a87542f716409324902348f005dc2430f3877436dc6ee15f03f811896aea3d65e8ec755b2284541070133017409ca4b72468df84ae2470f8701f7fbbb186e2c696209d7446163098e455,
  0xde1d762120f0f6f3373195ec635ce2e516f4a054f0a73d19c8b24251d80e002f8173093c3aa1abdf9dcc66e50b86f9286d3e699e41a1c7093039011087dc3b81a4e3b70b775133a98d2e315e4af0,
  0xdfae23ac115e09af4ce265132699043320d10626fd323189eb825aa2ba93fa9ea48923f91b08c644b22510cc8403d49e0cef476f3979c989da4ca23f11ec76c23c106874437fc49e20f08f82fc05,
  0xd786b43461910c2ef877bfbd7afa4d5a38f088798bc35c40dfc64ead213a09c54dca3811788a841b1f38f1a7703af9d74e827363929c40ce050b28111308823861900b705a42300c4f16f8a7c51,
  0xf207078a9c3de0ceeeb771b8aa3fd1e269d1c06ef36c19aec9b62d31356b8a51517a8654129ce43d21b8f7e7823aa9ce8e125b4289936494649123991607943a21c90b4057824e11488283a81ca,
  0x1f70dec6e636b1978c784e826212308d046621e0e486738f1bb9dd2d82aba5322901c3021350747b1bc89e2ede8644aec96449bd4ca9d08e6e7243891908c5062428093707903b81ba0ccc4d21e5,
  0x12c08ec3a61c2e336eef6f189ac4c51f26c13258dfc3220d4f33790b811964ca7636b12d680b18584289138890647b23d117a88d3bd9d2ce466f633e1938c3a5dc2ec16f8b4059827792d490a45f,
  0x8f3472614d07e8363ca9e52f02780b8399facf35c52dbd65aaec516a8413ea90a42420c0f2a74a3a49c50dd46db33a1958c8661c2be134898c4b6239119c7b43d21bf8cec66432818e8b5059025a,
  0x42e2130f1c7723841bb0da668632618e0c2a5b62d513e09924be25012388fa46b226910c8723b51c88da46c23451a18c7057c26d12289104401900c46f2f729894c485cbebc94829b54c9263d318,
  0xbaadd4ee6f600afb576a96b4a9a4cd25a8fb4759ba47b63891c28dec6ee1a90ae82f3e49edaf507833759b84ca65bc2ddd6a6b515a4acb1646afc52aa90546c9df4e6a6a52108e4468a335106867,
  0x1aa8bbc5c827d13a8958334175e4170ff79bba9dc96e0b13988c]

private def base : ℕ := 0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0
private def frontier_0 : List SearchState := initial base

private def frontier_1 : List SearchState :=
  decodeFrontier base 3 0xc0081ccd660082bf52248e86c3218cc4d660218ec733096107

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 7 0x60040e660042c15624510e660104d66530570ac441d0b12a7330122891020cd660ae158883a19254e6653012289101ced660ae158a4441d254e665301228932080e86b30570ac3a4a9ccca60291228932080a9
  let c1 : ℕ := 0x12d17040a2349a19598932fe6010210285a2e20c51dc76d665016d4e46ba87bb76a9fe5d522419ef4487a31247ed47a6f4703163a9241e087a2276d03531dff99d7c9a9c0ea8d330a42a49d16004dc29611f0f21d8b3bb4cc4916d1343d1c06e8143d6c16b5a4d166397d75cefd1d62abb45bfc67077e101163cfa9e151db9a4f3a0786287c8cfa318fddb73695c45df8405879f53c2274217bf7a47f1c676d626cc4173a21cf710d4514251db03272ee7c39b01916cd19d250ed840e5dc4d0f698dfc2dd5b20798a5cc91acaf963b9775e7204d0e6db9f72ee8c9f0f0a180e31a6205cfc2b1d07c1faf60b5ac75d9c488562b5843a9ca0b60cdc4978fb822bc17f4883562307ceac942cc0297e81a20600cf7a24ac3cac1e85b1a7c061c25177f4403999f2b0c0b57674673f8b509ecb51773de707652d703fb1d1758d5266e99ceb2414491ee324817a0f59f2a4dfab589739bc8af5aa7213d8ad4c829e523538c8d02a4198ec479c2b1e6181c3aa317c349bca2ead6c5bf16123524f5217ec439cae46728475fdbd413ef5929ca99730cc19121e6b6b2aeb1a63419127206502a6204ba24235442fc079ec64fd99ca3206f90fc4ade7953c4c90c9bd703e51f52655e64de4f0eb69227dbacafb4aa8b9bfe78f624762c11d1215d8f2ead471f4e43a5c55f12a844bd35bbd651a873cc52ffbf103900ea41f0470afb289735dbf5c63cb73233795f4d5851201da751278bc390afb074886af808d761f1a6d9863563499f67c60e47e1e12b67e4cd9106583a46618db07949a89067b356980e7c336368f0664a38ad301d1a86ac6bf0113232b4c074832c263a56980e1406448092168b594451f159fd8a3fb10121e1c0c74fb42de0c7
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x60040e66b3004173191acc0109cc74310f9acc032106e63a189acc0320f864
  let c2 : ℕ := 0xd29a453bd628f246c904a25058165056ec26218fa009eb4476dada20d8f1d5fbc495d6d0f19c2c78e2aa537a6b69ebb21f72192bb612dc3ea8b1655d10744a01ace2ca0ba475442810729c2cad89eb2187e2c004404669f2946010b2985920cd1b2d62a9d50ac60c8f320d0a11002bb829860adce0e1334bb7d2b5acf00e7298b5492413f8268d36d5bd9207b3ceed8ab103173d006286284a8acd87b129baf50f4d7e9d6f45edcc617eba3e97fc2ddb379eff2ef7e1ab35042d95103704323f1f85c12f91c8e59fe1ed39fc13469b6a69b0c87fd84b254d2b7194b344fe581cbacb56a8818bfb4ae178dc5f122158d4c9dc078ff61b26453cec02db4ae140d0a8e3fc0bd032243d6ee43fe19de3312f01650e7d99a28f90f38e8d0f751b4fe8188a2430614a468c1b85189335958f73a72bb042e7a4ca2ad2278f3a22de5d5aca8ab5964410a040d81caf0cee8811ca3cfcbd1128c38fc589ccca129e9dad8eaf730a9ebbe942b90272d62e326c9162c24201bd125bad83855a8f0ccdecc4ead301df98040ffa2446f6d802f546c936801067b659a4373974586a94daf3b58cc3fa0e055e52ad9e69c63fec231706595851778e6a099ffceae70af4bd2a0e29d74bf73aeb9c2ad39b486e7c2cc5b964ea7d2e02116902c10290e8b1dbba85af81b7a80200ebc3eba3e3e1ca54e326c838c45a41a27403e816471d815177a390d4377c91b8115774cb7bd75fe4381d39ac69b1fd03d9291b6f405581cb03b44580ac48b22822c58d2d9c333360295176a2fa20028e1d0672bb0459f394e1247b4f9bcc91bebf475069b6a85fef48aa2db6c9055d82637a0e7a73c0ff21c0e029d0e64360b434eb719ffe601024cf57edaa373adc28e2c750ed4083e0050569549b05177
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 11 0x18010399acc0105cc74323598031398c8581e359807420dcc9b43991acc03a16084732b53664230c9acc0439d0b062b995a9b320c854d66021ce8582318d04732b536641935980873a1608c2a31dccaf56a6cc8328235980873a1608c2a321ccad3218c65046b3015e873a1608c2a2a5ccad320ca08d6602bd0e74319608c33150508c
  let c3 : ℕ := 0x1067a637ad31a4abc9f521c7d9215ee41be315eacf31b376862d5b22276b63cdd6de8d60bd321c5efde01d3b1e71aea3c9eda0c2b4fe121873147889f45a3c2ff2b1ac8764d9bcc461f35b81e11315e13e6dff3505321ea9419f5a69ee8879752177b69b796aea3c42fe2d1f6d38fe1187aa0cbc89dd5bdcd3b203b1bbcc364e0919d4b968f793425f5d735ce39b684bebacd30062828a0cfa12fe950a43af96d3330ebb3ec93e13717c507c86a2d1fcb7597579898a9eab3906dd6db70ff0e6b213fcc6935d599b5fd1b36c839dd1ee77cd31f724e0e4a2ae9599878e0f1c702d447ea93a6dc21484e6089b3a60820c0ed84c406fbc9989bd85756051f09bd5801b6cb1e9c8f3664b22f7b6cdcd9d880b637083a75064cb3a84741e14f1dba081128e60a181f2c82864c10a08ad0b1dd71217f0befba6c4d1d893e4edd64143267ca8a3ae39046f9d7334826bb4d8f0f6b8c251d66ede444ea2d4a00ae376081e01575ac660e1163bfd488597d420dd2bdd03a6eba0bf6533fd01c28fc1ffd78bbc20ac124ec1998bf989fa731c54197b0dffecb9bdc28b851bcfe7c803047ba851d600ae34e608b704142ba08089c248f8ae70b90cf5b11fa0383ff833ff47116e8fb3d59b6d496bda555b7b58dffb229ecc5fd9206ebeb089394d026eb96f7a43b4dcdba29facaf963ec2e7cce39b3bc866585a9a64f91361616ae418e309baffe31cff3585414cbf3a6722641be418e309baf97b92f0b86bc17b37922c768faf699a00ce17b42529573b8cd284890165994105e1782f391f5ed94541710562df244491f5ed6fcf0540051297b3c98c39ac62bc617dd9c72b834b546fba439ca63b93be7652c1b2861c92b6ceea82ca249da541d2b4f4c1d5b4075ee111e715c1bdd9ad31840141bc1fb9b14ecea578f766e86b419a08df7dd372955ddcaf16520f96614326029c2f4fe74c08450f6009490c19c8eb2d7ed
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xe99c40f97159af9a7b248470a057ce11924c18e3ab6d1bee3cb41f08ea4921ef69aa7114a226e5925a0f040154b697ce11d418569bd6b378b311220ff5ab3756dad129a7bccdd4ee8cadc479a45d97b3009f35ec4201c8b1bcfcce0b34034276cf2a34f9add1c2a97712ed95dead422e01967a8b1dba4cde880374abe6114c99f226c45083cde4804083a6dac4bca82428fed39edb25080f50dbe54d9976c810b014810d34a6558242153d4a52552051a0301207941bc2ced2a2a0224f516a28a8492cddcb53cc10406c14d14756b313803504d8005114ecda441f4d55399f7965e723ee89903141912266357200f280554077941c8219851803abbc423e1e561008c539a71cd33ac840d320b030b579a356998b93dbee75de84a107f7c97c1af3649e8b4605a422a12c89dbe93c394307716954bb90628dba9ff5da5d31079d833de6d5506e694bccc802cd970256728d26162c0e6292b38fb915f1ba9d34ff6995622b1b317987db821521c8c4190171a1347de23c8df398a893a0f5a6a94f93eb02bbbc380c456ffaff9082a6483c44f0256930aabea02b97ed88dde9222ff961ace78cdd8adc0706c45609f319ab721abc600490144155884f1be156e03833a7d22ac06f2fb20fcd7434674a834695b833f4074ca4b98d1aa08835d409bb6f3fc773b2ebf4b48c6d66668bfa9a9ea3af389fea18e1cb035b731658f1239c710a3525627fe91282c9fef8dd2295b762a9f5c54e799de36530be3a3e8f24584d1066d7e06d2b96ad3c66994f74afaea530cdcdeef1316e79e95dc5fea2a4a78cd329ef16f7b8bf28fcd1363b7f81a2be4f25fd135c598745900f4ca7df6c9b2eb86497c3d8dc0eeadd1ada94e114f72da55e0fde9c8b241e0082b24f842d8c578077c
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 4 0x6027040743013820b01489243189d09c288ecf874359709c492290e75321182b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 4 0xc0081ccd66130061733590c7661300827c3c1d0e66b1d9bcc260218c4
  let c1 : ℕ := 0x1318a709c01127271ee73c37f68d585f8a84fdc04dbe1f5a87191d288a6e53659341c028e1c7b9cc9821709b3073b59e5f20afba5936b8532e90af82555cb3b969a9866253e2c1503191a1b5f633c48270ebb8f082af76f0c1e40fe3e8c1a2821f918a0bb6b2b148d513fce5fe0ca40928bd654b3247853d10c2a5a10ba98d5b5fb5f693497491acf455f2f71a85ec4da09346adcc7c05684cd8d1852fd46907f86dddc16a2847b3ff8854a09336be3451d0a73ddab1c3f86dc784157bb78369dc723e932f5fd246b3d059e1bade78e87af3a68f24ac5383681717f16d3fa469aaa30d63519614bd6f3ce99d819cb21691f1e7fb3be68066401dc3fee95c1942d0be4c7209dbbb82d450b51b83bb82d46f9e02829ca4e18a10a0cc99f052853f5496eb95b982306bc24ace5930a2527db9822af88180328408c537178512140449583629e53f8f706b1a9b61b79640be1d2856d9efb25206b70638340b8262767e286d04d5ba17cf08408c531e9f1e3f5c4f13f7c363c8a6bfdb296655ef0a94b97b5689336be346891266d7c68a3a1285356e51a27042e2ab70fc7d67c18cae49dfa7440a51b2c210176112cd5dcedc757c40953fecc198c5d10cb7c96cf87982d269a48959f1bc169372dd37c98853e28d6d3dcbe789f4bd6842c56e4d90f8fcf8c2c98251677e66c0efe99e63ad252f8c7e08cb71ae6dae1bdcf51e8592305514e4c3647511d13642365f58a70ae9704c740c89ddf28d13113ddb0a9898e026df01ce530a557c508ee7b46cf3e8f3cc728571d6f3cb75e6232eb9feb4e5b824c7f1be6842555514c722f5e7e147dcfdea672d355e41589abc31e7c76a12d02aa9325198f8f08425b9972fe2aaca9125085a61e77149606842d81a621abd1224f911775
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x18010399acc24d300816b35196c258291bac04d1871e6b35196c25837580a44d188d66a32d84b043479bac052268c582359a8cb58479bcdd60291348629daccb5847a08f86f37580a44d21869
  let c2 : ℕ := 0x72a5414e411d021361168826ea7cc3a88c154ea61c40338a109c99fa38c7b7764b4e4aa5272cba2813054951a68144f200e0495f17dad55850457e38aaa28250123e5a4011f9e52c7c7a8b8d79d10440589998ecab885ebc9895f680b45ea9832bb216255f4875cdfdcf280d5357e6e73d595322083312b0500438e4f026af826d203040449bb6601eb35f78c0b2977950701deb147cfac688256903ab26806f571c406448c03d04202b7e95960d50906721192762320284426454c3fd98479827b3fba926c9841a19d4c5414aabacf657a0b3a9939131190a6c9814e314b86d43a19d68f8b7490227db50e7072dad2d36675108310a168b54427c4684226df8290cec236084c6159c1ed13f635bcb6cda26c956c132884e4018cf9452640a51118229119fbb898ee31ae00032b96981303d382cb1b71e3ddc634464ecfb898c12337c4f3200705a403515e7153e7f7172898b0a4aca0f10341085067989282725662ae6ee3c64455f26b14045f69998606a92398132a0e3f9332508026611234ac41a0134c1213146395a8a4474d88248d332c29318ba65ba6e400a474d3cb7a61e519c6d8685e13400c8d13b90f51cdb0b0136f82e64c04dbe11d282b755125bdeaa08b036f192a688d704323c4f7914130105e08968ec019b1a31e66e2cd50c515a40d044c3600028a056cddaaa25c4436dadacabac49e8f282bb1dcc225d1a23988aafa44389988ba4a042aaf01b8713f45128f705702192881f06dc348204a009ac2141b8233228fd1c47bdf51f6b96753add73a174c3135f33049e92a2a82bb31284d22eb638b0548808ea351677027275247bde598a689345854c
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x1809c101d0c04e082c043189d09c189a4c0313a1388618e41047c300c4e8692710c523e1aac16018a08e8692710c52b00c52a94c7e1f0481bc1d0e672b55a49c431144f
  let c3 : ℕ := 0xa77d0e819d328572866cea20ee93791c78c7d439d19ae7f9a0fc1a26bef2e814641da43b74048010de0817da549c38f8312a70e216b3284927152253010bc43978d3f4d9e4f0e20169d94bbc610d93233284b524888cd92ae40c289290ec754200ef3524a2a8d8ea9fa71028c6b15a62a29345aa9c40ac50d6879e56cbd7cbc7c43fea041f808b925440b263259f65d10b24e14d662ebdd140bb3d5d4522cd7ef2056286b577ede296a4077984149aa9c51d8106652c41d68ff101a1911b88a7adee68b2a8a25586637d2f1a82d653ae007311bee3d20009708b15a84c4322a0e38b34a620e9994fa3ef5ecb57773ceb05522f32046acd188b10e30e623730063f3421375c21c2c7689b12c33d31ac65bc394a2be30ac4df043145982005936db32646085c39699dea359ea4d74626c9832df5d8571a20aca829d49157057f1fdb7d72a29797c5c5a8edb35162ac5b964a8e8b9dab51473ab6a649d20a3623c78224f5309e50574c228e216155894d09f019d5e9376fdc923626927c24f479415d24e95c07cd8858943f5651e9275d89f9cc9bfbd06f07b8c45b03804895a9a3eaf0d8b98ba6e5905f8b2e7fc9b5e97dcee3d098324dde4dae771e66ee7fd19e8e45736a8429e026df09cad3010f62d2f4afacb2a4db3029dc7d21bc0a34c93367c5c5a7e982f0045422ab321a2b4c150522173307c5372b9364d08c668e15ca994d1497330789b116610848e73b7b2c595769da980acc93fec7dc9b978e08fa3146431c9ac164039d562d5e0c192903e61dc4ccc7655c4307cf999cdb5ae99541d730bd57992961c980ac4c7c7a2becd42a1c32712b93d09671f9e98d93dd8efe0dd75bc6b68361d4d12a0505712d9
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x5d6ecaa395453b44fd1172ffe66d5f24f72d4e32939add18601ff2d8d481ba356d587b9b76b9247d39acb496888429102a965a4676c9fef09f04f8d92435b0bd7dd9dc482f887b4c7f7b6b519492dccb124e2313646524b2c47e7870846348f1a06c31bd88077c90ea87b620ada1eb924a6ae6b69f0c5030e0b0234b9c5219d2d9bcd481ba356154ee4f57b6b8b5b5cfa2439a9222c6cdadae735f458491a77007de2b460c39a4b54e9b3b47aef89d95c6f5dcb93b2a5a3a75e9dd7678bb1ce288b060c5cffa54ec7937ea9eb6ed1ad81eb171403346ccae9115d0fa6362ce3e7eae6be154b2975dbbc1ebdbdb6ed6ceaf35efbd239da1cb2571763db671582a926959c54da1a3acf56c7795b6a965235c9621c8c6eadd02a9fbed6f620081da432406c7d6c8290d9e1c53480d8cc23f39f98b880da5b4100e71f3921992f2290bcedb4bc97ca91b545c0469a88e290b2b64cd467817dfd33a573438fa2c977754e48668384740e9d943364d3511c4d9aa281faa305459f6241387a5a4bb7855f6491552915b904b2fb24e96e75e5df9691de51f76aa81c846588fe628d92b3a2afa467afbaa9a7179daf21cc75a73d2052464813f80132f6f72741e7bc348d9837a9466a308a8edd399cbbd73eae6b5d1e5c5e5d1e04cad9727fa3ff779903068848d677f90926a42a075999767974797278cbc6d8be8a8bc53e89f382bf6da5f2a46d517013b39a0ea134884936bbbb779a12b40e96a128d31dde56ead306f446f79e43937eac831846b3b88d59f901439d5a91fb61808bed627e2c9058bc231e7be0db33e2dc01b0c8a28327948d5cffdc466f2f651c4d92760af5a9ce0d0170c0ebb412089e7828ffee38b1eef40dcdf7691ce76f25f5a60a0b29cf
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 6 0x180b04e0c0d26027114b020580ac4e26914d258144c05bab1388a3f349609a4c89cc572b7580b756ab1388a692c134993f09d0672b016ead5627114dd692c134993f09ce7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 5 0x6027040783a1bcd4602b1949c309d0de6a30160ac783293861ba1ccde6b35180ac431d9e0ca58270fc92bc5d0de6b35170863b561e0e6652c1389a3f18509
  let c1 : ℕ := 0x401cd68e30cbf498dd70c76e56a699c9881d9d10b551910d55b40d029e871b69482fd0a7a134caa4109503a7d09bd1b95a6b75b4d40243566aef29b1e0ecbadc936f2769aa56a1274fa06034416a151dd0cb1f0024be2706614f50768034c7f4c77587356b5716e425cd2c4b69030bf84b4e3418c7bffdb498e7cd01c8659d6286d4b53448697c1c656b7c951d6e1692c8a618f0d0ba979c1363b58b6f2d68b2d874fa036b16a7868e0f8da8cae186a00e18e84dab0c7869c94fd2ecabe805c22eaa38ca232978caa4006123cfdabb27f0f0e55b3d8dcf7873953ac519a3f52dc87351d66509654b1201d8723ab5321f300c2ac618f16df233b329009b000a6dc22d47ae3ed7392873390b51323e9f58baad5dc651194280c44975b99d6d526642a1b70c7feb542d3467602bd074d5f4977a951152b650305dbcdc7844ddfb9a6a001be8945915c9a3e690071fc70fd911e5117688ba24cc05905f9d54605391ad548cf2296dfd787b16d7315ef71054fd8216060931e7e0c80d8498eb1585cccc13cbdbc39ca645e631b180431e2dbb671d53595488c04511d9468519a046d93f706c68319a1a4b55ad69a208cd8ad479e57c6fa0ec750e4f69e2de37f796e1962456370d236218f16df2339322d70c61aae4d8a00896fa85da7b265ab1dc6511944428c69d5b549626f12d43df2346865184148c8ceaee15acb0d310b99f045c04d7d01299259d1ba7bdbca09b1c94ed414b024b66f106c33ab6a5af1103ca681d192c0118785c9e5fadb00e232307adb0acdac214855a6d85145b1804d334bf902ee593d8d1f4b002a134822bb19c4952450e8c144db0915c606d3a2cb462c1d2b7d2a0199a158e1f
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x602c13830301388a580c2c056271608a189ccd26027160ac45106d2602712287732c1588a291a4c05ba953887732c158914518ad25ba913887732c158a548a28a6692bd0ee6582b14aa448a2912343490ee669ac15eac52a91228a449ac4b
  let c2 : ℕ := 0x35634696c40865980ec258dc76c514405cf62745a04c20c320731407aafc58503e0ac4d5f29a5a04a072374e53fe4b5e1a99158d1973cddee1a0e942eeab96b881374b88c3aad2f91f02d60bfe58a0a4640bf6e98bc082fd6e5e8dcbbf5c942db80e687c63ddf1554a4509b116658fddda1a0e143f6842a62f7f0c2f59188826012b50590074bb096a8f4953b0c31027c5b59cb6765ad8075af569da7dcd590ed876ab73a66842096b4c0a16ca5c0525cb3abee9979435c9efc9ddd39312767ca680a1b579435fa934470fe050c4002978c8d13369910420542802f753c94cbc1810f197d73dace4683991ca689c42ea4a9747dd9c42a62b4a90c88726112a7e4fcd207deb04e3b9fc273e1b2c38d3d2c1831321a9d5741c213a54ae44612e7dec2986468f91e1cd1c8ca0513bbc110a8e1e82c310b5e08b1d20cc6b818c2a401cdca15d382d2db5152985686037037e691813da125b378dfbf3d8460115094ea2119036f500780ddbefdafa6ede54e793740159060c79275ea5ea854ae608bde5bec09d291fe901d12bf7daf2a15a8ccdd81658e95e2b70849e327e80f1590696f9158521df751b80fbefc5b20cc822fe949d6cae31df011bfe7c55c3170ed015c025674154ae8d7e1c4ee0b6bd21ce56148539206d4d597a644f7861c82206f36e6c9633b16a672e0ac92ab5da64e692d624dde4d1f0c7928d54e34eb9282a0e2028efffe3716f6bf40cd339ce3b923922494ef1b704921d07622482dbc097e0c427cc8b944d0a58669cf981d882a974a9c3aa80e8ba7534cf281692687432300c31e082062a1fae5a2e20c3950c7f7443bddccf952324570dc8015054917ded6db51853c7bbb220cf734d863c40680d5493d07ac32d46d1
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 3 0xc058270606027114b0185bcca5627134769e479d0b8582451489230f8ca
  let c3 : ℕ := 0x35366842b84e8228a887cf719bb5e467a686a9b065263108a6ce8747c357c559623fee4a428dd376bde4f4d0d06a47fdb694b42f4a1032e9863ef3bcc8035e9d3bde5001d98d0dfa41038c0b0f9d8b016c7aeb8b8e9d061a37059afcd8af375502e860bbe55827de2606436931cb09dfcb36c5420df7b6184f584d5227e84c0c7acd1ef2c32af537b84b1baf73dee4cf86c2f5552632da09d06694f705134022a5c36d290e30603a88ac0d710f01d8b76ce1767b7b02d60bed2bb7b81e0dd37f56604c5d1e5b5e04ce5613533d13d9a6ed1933fe85dd3040050d2606ca479de88747af62d5369226eafdf78e333c62f9e5a1e6e3f84e93b36842c2621aa0c5d5eb2aeaa4d008ab7a5c7556ed16677893173a4540dc959c2d6627f71a2e00dc7d397558d8b30d78cdc9094315fbc81f6b356a968ce27376ceb09887eadc18a695f517698b8c4f0307ef015346d92b74658acb20de72c3c2ba4797366496d5ac0da1823be786a0ed0436e0d1b290627be3a2eca0bb6b80850271ddf1c3efc90a232ed036c058739ebe21adab0ec2bfcb2a119c944ee612bd63a7b1e73865875fafce81712b62985862ef6838b1f158752cd204dd162354b6dc0e5587668ceba82544186b170ee7b4085974b11623b7c14f1eb852b0c69a308014e73caacc31e01375e410cda1aa5b30b1103927858f2b0226c1ba1cfeb62c6b335d072062ca5f94e689b92c385178d66189b188e570016d0bfcb06b691929d4bdcf681a357a5299627b78b787635b590b1a8ceabd204f69c5d8605987e6c1d432a745b52cf0c363fed8d4e67658fc769083330fb62de8db80dc537f72062661f6c5150a026e95a603bb868dd6a2307007a54ec74e672fbf625645f3cdddc8c1c2fdc614d3f
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x14d20f9732c7202fd0c75bee0bd8284df6c269a7f546871f62c80b97ab590e0c0233667a9ecf35a74d5348571977ee93bd6f22222a0df8913427078ed948518f4497506e4620c71bbda7834ab3a1966fa9ab0aa1a20ae2259ada130c24086304d4eab20b45150f44ad0c09841d6ed63d84526a63acdb9097cb507ab924d673f2947fc6c51e52da1eca0ae165b2844020c66ec49498930266d77a16248686037eb94cf0f68b09661ae897ca4893a3dcf42c759e7598936e38ab4949df4a164c5d000c6fde24c481a61c6c1d24748e8b98aee5a9bc17f07234474a418e4d6b715144e0e9801641542151057d3d591907a19354a43ac9aa6ccea29c839fd5f6004172a646a796e70d5a1cb8d84dd90a72d7c4ee5a82f526b915fe835cb8a6b68f6a4a16d98bfb8583af3b08959c8295e79d91a8428b87263805c87341a2a8c497c36e2a059edc497df413bd4d45af0050e78aeeb7c9f235e0c1c822a2615aa559b848669163d6885b48d9e43e6c186949651e12c854355685354cb2f665d32525976886bb0f0583d7422fa691426c459b2258f318d5117b04c034c85892e32d3c5ea288a90b79dff5aa8cfe2c417178cd5fbeab370149e2ef8a7cbad2928b14a417014b2212e7dbe25aee27de0af58974304b96c4f77d9e1e3a4d5645927fa960614c81e54ba3e184e7d3d0f1aa2640f2a65019a1381a0ea80c480858a6587a3405300f1e6b48db7ac8ddca2547fd25645c12a430b90ea8e464689a86865725b13d6867878683aa28bfa661c58ed222fa64331d41325a1125c8554180324ea2aa03d645f21431200e45470c13e8f34684e391bc0d77ce5e07f49c13fd5a81af049319c510da3498cad16639f2a33118d2436f72a093
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 4 0x7430980b8582bd589c652fd5aa441184c05c2c15e9c443a194bf56a90e561b0960af4e3a194bf56a91148829d84b057a71d0ca61afd5aa44522088

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 5 0x30160ac4e100c0582710cac205f0c058271588620980b04e229f0ac43106c05c2c1f0e9743095eac4521868
  let c1 : ℕ := 0x2f9ea405a04e3238053bb2c6cced6a78bc3f80464adeb39e2f739b536c80829d423ced71eb97aa18ec8068dace81231383818e6c39be54cbc11a43f6208c660f8a7089588afaa3a36f77b483acd2cb011453c460219d181cd80c2e5d8a24318f28abd0d7b85159fa97fe812dd35f9e80f229b8c8a7fbcf2669ecfc1d7fba045ea0b226e64d13a2d48188c75357919af07e48e45a87d56695f80a474fc71b977ba8c96250b03f468f81b2bb9e552c4a19e91520511a75484065d936c8cda2141b558e031ab63bf64658f468718a69202102285a9362891489363df274996a44ee12c326436bc5cf8fcc9125c64664c43e6f4a9926cc48e8ed643355921704a4081887318499a626e66dd04dd282680fe322343d20eb5c45cab0d1ae54ed994f38681372c2b15a1000278c8fb51a2ec46220c61b4c07d1043d8a0d62087a36cd0438dac50b56efb56e0774596589420c8816c99319c35dd8d9e5054b1a5a52129763d376d0cc606b352c6898188929ac56980e8f72d821a26204957ff301a8655c4d526f4cd56da5435a5234b5dac7bac2810a81c29042a00d30e45e77990c712fa1c04d449975d65f0c0194cd397a0aca79400af8602e2929b429fd86a8f0088254d63ed651be847ab9383363da80f601cbc2da1a0d553d247a1b80145bcd8f21a80830604b90ebb12d79ab366d6b0c75c9c292022ca8672ec94b3c892dce1b769c533ac842ecb92f1c79b281c06ec5a16414cdf204fa549d0090d10449484e971d654180247e4c9ac8030b3752fe5a8286b132177aedf805c8af5d65ee57ebbca5151e5c6fb56611ec4d538630d570941bee13f030bd63adf86dc5d435f6a07f1d50e5281e40f
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0xc0582b1384034984c0582710cac305ccd461301609c692b0c27d3a1ccc258271e0d4692b0c4
  let c2 : ℕ := 0x2662b0ed36aaec4d21da48b1e38ac9dfb340e3c30293bcd86c13b4a92373cce0494873f5d36682e852ab47ee2c90e1d3c6c1541c49d8623ce464a8857b11a683aeeb305d1e4296907ef699378a4ffb0a3f8f9bb4bf2956145dc9219ba18bba0ca8ff4a0e62aee87692e8f016c93c2bcb703916feca1684e055522a5fdd832c8cc0fd432588538a42c652662dbc84183a60adf27c5dd96c81404943750830e0682ed623ac238670645cdad968869fdc776868f0a51d9cfdf11defbe197e184d9ebd83729d94ea50a02bea19be4219fb40080cd15758bb8768ad3d8ba14ec88fea32a22bd394ed135471188b06f0218ba1524aaaf1a2a68434c82658a1ba7017419b42001202c397c65edc079685e27bf82900f483f2937bf68543728041536df2a6c1a02e118121cb8051410b2f7f969863c8b610d861a1e53c96645efadca664e8ff0501250dd78b4224675c19ff863eb11fe2c7ad6680400b11551d810c1120093087a5222519efbd2d521572d9a13b9b5450d9b2d220cbb0f09984fce7b1e3a4e09cb2a390033870a8fe84bb4f9215a783caa5ed51f63af75e4c13e0fbe0cbe70e021d98eefcb40da6589910caa897bfd283498b7f67201d2793d9c93c350bbfc64589c303f56eef36186664589c05290ba10e30f10d4f9ee3352341ffb60df535411852c4cd0bb1418589c032202265c6c5dbe525805e260c44a68d433811fad967783128ba1418ec5891c1640008a28739a48380b4219d3403409187e9c381c8c545199128139d6b53c3c35c90f7b41b4823073a59627025f4a5bae119d1166d534f1488c16445dd6f92e5a216c0b8323bb2c28dea1cffde67c9fee0cf6ad4b1380a221840f6
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x180b8582b1385030160ac4e26924b830580b05627124883a2e1347135180b0522712474362e1348840dccd45827124741e2e1489a441c8d458271243c732e1489a440e8a6
  let c3 : ℕ := 0x910b78d54f27576d9366581730376318732b03a75b4440954b84298f231080898d360a48a80008610444bcc95e82a5c31cb6ca341a2382a482104536793199274a1686093d6ef08d93085b063286d3319444a09994d944a81c31e13b7098226ef58812ac0aea234b14e13ebac4157d540fe3dd9a5e93b48886eb1c5cb031c9223c8ac40c01b71f07e2891f27230ef0091259e33f4cc92763bc1bf2243c4cb331c0414d6eb5ffb0c8f122a477d03092ba169d45142c0c32708da61ec68b73b3408e0494949c261474f49a8ef81e66b938f94e1a92d0a6bd4e38e885f43c49f7bad09c0511494f0c34f174a4c0396074cf8d3e02865f28f73e14472442af67e87ecc2a13a1c26fccbba9c5e30af7399c3d671d66abd3a35cfff1ad4ad3c0113a5ad293052709ae8c133d157593a9f4e5cc40b5e43115192a0a9f638ebbd881d9f8c421c31082e244285d092602e6d59338971d1e81a206180cf88add59fab849e83ef527f28c3528d1c140590ec3818e22f0cf921d50f2bb0bba6e6d1464cbbaa5e4a4b285566dbe4218d5417b4878e904430e857921d50c9f44c93340962c488618085c6593f5d0c302a5de2d65ece7052bbf06258867823d99a18225340211e50fc397bdd631b0ca960b17b5542ae15e025a2a1ce285811e22462e9ebd595460e9b2c9db5870a1f9dd4c9120836658943f476c3338c23028aeed873dd771a2875b00d8b0116250851105aca960b2642044f1422cf8d31550618600c0c5dd5e8e705b05332a390051488f1517794c10df1aab20be1564a51f1ef10acb93d8edc317741885086bc9984aa857338c6eed72f22b428e2bb116258860a053234
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x190a4e8f12c95097a802a4113c30d493ab86270e312654863e926e3b3a080bf47056ddd767411f5d9601871c1fd40a70c034f16b38eb3525a6a2496c82fd8b20585b94e96c4b7ad1ce8e0df1b03f472c5bfc4967ec63ebf2f958383e18c651174601840964afa7065cf57f9ed65da8589328ab3d2aa94b3724d78a0f3ca5763b270e8b2c953cc4032c0446230f56d093d3289376bd5feda7ce65850f3a4c28d093d587c7176e24cb2a8aa8dd0ce1c7432c7c12ba0535359813c8aa0c44f0d4356f1ec09c054d2c9877eef02248017812c17240ba18b0579bb3ae9239432b8cb0870524576a2cc1925e3d78255666f0f5f2187fa844e3097874885ca0e0cf608400160208b8e5d47bc848b46305786505c7418eb589432a4e920cad20a1fa86759a9aa54e86ecb8d2484654d8bc13e6b1e46021bd40c2499f83f73582fc0435225d38d3fc2116353f182b5214db8ecaeb172b91c30bced74ab81ae39e0a587eb7a8924f21da21c69fe2685992aa2c70f907f9d7b96473166085c5e187e41ee78b0b8e6069648bcc804969646d19aca82162433b2e675eefcd3c1f05a9b4773d908c5d1f38ab8535020b47b5469aded7a4590504164140239a54591dd2e6721754f811d2480218f0600218f248f9e41de15d13fcb7bce13c445787738501dc0b0c505abaadc55d99bd989da829666f32458001180659a61291373833d8210817464a9bdc4c5a213c2a46a778b21da9c33d4854c6092680302cca3474209b66519134aa98261ba55dcfca9db84468e2a2353b1183893e38925ad9e2e51a3be5e26e2aedb8e0c16811156b8654a1d8f739cf31dfa5a3c80022f432a5743e0aaf573b2c32e6b6b9
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let c1 : ℕ := 0x31f4804cb839e186a4a8d61fc663cbc7f45546442e70e4a0c1046aee536f4ba4bf40ba847bff18
  have e1 : runPacked dictionary 7 8 8 29 c1 frontier_4 = frontier_5 := by decide +kernel
  have h1 : P frontier_5 := preserve_packed_eq P keep e1 root
  exact h1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem replay (P : List SearchState → Prop) (root : P (initial base))
    (keep : ∀ n code stack, P stack → P (run n code stack)) : P [] := by
  have p1 : P frontier_1 := group_1 P keep root
  have p2 : P frontier_2 := group_2 P keep p1
  have p3 : P frontier_3 := group_3 P keep p2
  have p4 : P frontier_4 := group_4 P keep p3
  have p5 : P frontier_5 := group_5 P keep p4
  exact p5
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (12350 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true) : False :=
  board_of_replay no3 hit19 first last 12350 base support (by decide +kernel) replay

end Board12350

namespace Board131390

private def dictionary : Array Nat := #[
  0x3b18d138c1c2a7a3acf9e10af0105f022bbcda62508d4b7a531c8e58d19b5074d26687af8285dadef2cbb8a5c3a0e2f0b37f0b06e286ef26c477f0fcefb9456dc4df027cf809c2e392b7d9c00237,
  0x790b7695e47703ae9207889c40e05c241f02e4672127351308701c771a96ec8d043917b8b984f31c10c805f4211e0f6f89e3cbac5a2229041dbc87b5a820b203b40fa6f3b758b8658f2724e54a19,
  0xa54d276678b6450d87ec3ee1c0dd137a1b60ca25b3233894846722d8d7066c31e18807a3835c01de66ee2e5f3385a8274137a7371d208cdc64b5458221f8eb873639399c060c2f8e2a6fc7775062,
  0x1bf0de04ba2430ddf1db82ede66752ce96589a846a1e0cebe74b314177091a46e0ff70f77970925b02d011508363ac98d06641d1dfae25a8f9352786b7a9b54b084551ce4b6858c1750af04801bf,
  0x106f0fb80f5daa4bb881baca154e71990c1c5f227792c08ee368118881f84fbf2dedef3dee2e266e12e41630a4546517608fc2f6122873833fc1bbaaada96548ae43117f89c04b62598ee0750392,
  0xdd44c9264131e91342da0e0f31785b7f1956c635a92be13469974852208ee671726b123c8ac3f012c895c48fba6b99c1f20c8e0c63ab199738b8a595aba91c871132618e0c244ed1db0b505a4234,
  0x657ade9636a414efa2450687923c29c50e264c926392dc9223a21960910449c78dfa6e526dd36099346fde0cdd466c32317189e34d523e91e08963d79ea4c306021c80c7061830a10d06bf863bdf,
  0xea8708312179df9dcc6c115e08f8c2f1e96f336e832c9896b1a528a8c943e9bb4251e24ede7603a51cf4e466242f413c09b24641cf0dbc383c4ddcb57a2bb95d49af4c8a198f2270837e9b68dae,
  0x3d29d18e026ff2e115e09d235814188b43a7c66e32710783389286c3c95b48c8b628a7d53de8ba44221310908323c31dc4e927263789968c945c82d0137498c4c31ed0db06d635618c8b904cc232,
  0x47b22550b885b3ca9dc8ebc7503a61cccd0063e3089280888369123074835a1ab0d4718f85bc2be02ef96e8134e99d46fa10107e8363c09c44cd5644b17d740af4502a4591ba8bc45da2ad10a83c,
  0x22c11047bc3dc1e70f287883951bd8c345cc2c41600af84d220a0f287877c3bb5c485d4ebf15d8a4151fe69932c851425a0c0f7d7b6bd65e18e1c65ab1396aeb3d532a8f94129f94f32771378993,
  0xde6e272bc55d2a3bcc6a3bb1dc8e2c7021b908c8343db9eb6e3470736b1982cb064f326d914c5058a2bb13ec9f245ba1b90607ac3cb9ce8e247003771bacca264e31d1850b6c5a62c713b099449d,
  0x4f026d934e98c48d23811368814279e64ed86fd3301804b925b229113f09b44a2248123891447c23591a872238f1bf8d1468633f18e8b4052625a12c094c44222010f07983a81b20cd8668319c3f,
  0x724339197cc8f632313588ec465cead45682b3f533a8fd4049f4]

private def base : ℕ := 0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0
private def frontier_0 : List SearchState := initial base

private def frontier_1 : List SearchState :=
  decodeFrontier base 4 0x18010399ac74600c2e66a2f160746b300a26a2c138833a190a8e26b301788d380b8e7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 7 0x300207330021441d8e8e6600c49c441d1ccc03b0c6d63a151ccc04e1d8c8329d0a84a73359809c3b19066691d1ccd660270ec64250a848
  let c1 : ℕ := 0x13cc85fef2c03a102a903d45e720ec3ff4babf45e83500b7fc64e059467ecd6daf4911064de13782f2c734c61426abb5b11deb48f7fc165519e64c3c9e1d15a2802182b3642e1868ad3f120cfa3d772585986f2f07fe0d0b1b70ac65a0e55adea31c1f0a5fbce430d676f6f3e7066eb4dea9fc1d03d2dea9db52a4d9fd6e85fe91b642c1ddc175147589b62e901fd1783f1d68c9803ae4c75a326080dea9fd19c382b469e0a60543e916dc3e43206404833720df185c9a2b4841c48445c7154110f061db87177553f747de9e9b2f4d7ae430c9238fa13465581f9faf4023641331d99c6e6685d0d3e85743191f18ffd65f9a8bba935b5931ff190b14b166bdef9d614b1ae7d75ee5254a1439094212ece228a2ee36c3282d346cc9a93d651964681931f85f3b828d314ae337014f7a90dba3a07d6a2ee34e5d9c542bd6aa040995508ddfc76c8e6a71290dace23bb95b2d6ebd3cc757720c3b6d4f50c55d8d3906ecce791ca44d9dd3c9b3dee0485f99bde902c251c3906cd04f232eda2cf2ba9fac5ef4f5993a8ae30485f9eb24216708ca76fdbda216fcc9bba8f6f8254b1fd8edb87725e19ab500126da689dddaf20832a13f9dd5c9c916ee8e6435e2cf25197217f3ecc93d75ec31736cad8b8055dec12b9b494c8e074b5e7b8ee9b8b20f8250a145e2d88a37140996210dd3dc977e619ab0ad9c236d7de82aeae7da13b502c41959f60ed559ebc86059b3ea712f8e7f919c9a911260db6b056116af9c72788c3af6d32a7c84f5def55dfd4bb58024da4ae2d348b1a79305bc2815711098c98fef146a780f846b2de6ece9adc9fc53c3d10f0586d8e0db42e50ed20cffc451b90eb727f11c1f76e1fb8a2f1c47733529127618145195db893dc51b4188db2807de3e9c10da188a5ad6a8684439b9e0c7
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0xc0081cc7460082e661300e821449f4e672b09807420e3d127d3e1cd487e39584c03a060a7893e9ad48a2c7a16fc72b0980740c0086b
  let c2 : ℕ := 0x484772430fdc82115f51ea74bcbda505547569eabb3b0e67a8f152e286bb831e633e86d8c93c40160d2e79da2f85d0c51051d39180d0d1832696ce2c619258d14405a93c1857b1800218c5f219e4d3bacd2d8a0ca7a38000d3460c9e2e5b38b0c51050a071bd298de246eae28dc91d18649df5013c43820359d85fdbc6400fda3aa0068e4e31f671e0a86ff38f05da7b99e64d101b79833f79c742efd451db6a52e21ab4f61d88b8e9ab468f877b8f136cd8bcec83eaf19b0b2c2030d4469e2477be3a9ece360ae7ce8da337a0f5a7eaf79dc4f9d04337ae435b9fc67739feace52a55de8b7f7498f886d7ff8db1f4521914e7d60162e50333f340b8410cd4cd2a914fd42260a1949cfad234f3b59cfd510b535d1340e7dbb67c9500b535b475b45bbfea42e00d0d6d1a3d99cad16558712b956bcf2693eabc22beacc7c9d89e2014bff4b0ef9e4c19ba2063eadb81980c83a705123f5445c82b26b77fd422805728f4ec6bbb54c71eb0ebb378992bede5ed278e31536ae8085340f3fd44f52b58981b831b571cbedb87ddabf026e7c614c06d855e5dd7c8e863f8b41548f7e9578573260920702daa5d5fcaf4bb5483c128cb20461c82e5b9bf834f4ac23a50b4514dcfdc90bb7047841bb59346418f843b56e13a4c6a14522bc1fbfb73680e4d817930269f638961859c13126793a844a02898b87d1cf64b5b1f446d70de934f86d46585af675941303a756918a2b56a4b002209d57b2418f60cbdf5901776d79f6bc73fd4a05cde1d122902c802dad42454caf6d60cddb2ae78b9992b9b1c1ea58fde851539f530714b1c9987a7d99b550dcbbc08b4c21a8223266627e0ad41c8ab4f48e175cd685654d9a7a65ee02df09ec9d5a5eec5285a8fef46415c889519cb511e3b
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x3002073358e8c0185ccb03a35980313e9cc746b3016031b9978763a3edf4d6602c0856a431f6fa6b30160963d1d8c84a140082d
  let c3 : ℕ := 0x3e6444914522be9df5705153c491b04af9c5baa60155e67f3cb740c45004a6ecc05e2645498113406d4218c13c68dc9862d13cbc84f7d84a482c8302086927c84c658597ba6a2a83372fff3c4029d029e686c6579dda1b6a5a4e8b20dd39326922370667b093c84adc8ebd63a5b8c207efad906e9a9a0a051e544a23478e893546828c3d3659dc7135eb5822403463442a1ae81225513659c03020835a32b516cfae5a67a68cb900e90c7ca22d41051715b8d3b5b93b70e8eda7d021a3c051a2e782201c651c2ed3a7ec13850962d3f7b6e59b541359dc4a239b8d8e0181040086110db29614b18597748e3894ea9e8e0a346816a8260488b80a8ba004854d8044a9c4a4f470c3c34a0f9e96b3e09711433c2e490d8ca7833cd06bb064498c325af6148b1d466524d5e004063d90001e0c445186b92850b00eb9393f4c8ae0327edb859369251de171432fe18a025aa26239482f028329b2528cd00c2268a291c8a520eab748a0e062e5a29b61a30d2160d16e0e3b4a5199c5a950a0b7560c8890b597e681712ab9fd2e422c8ca65280b234eeb21a9662748630b90dbe145906056a987242008e8b324e63b300faa61fbdc62512c29b9b12d11093c7189050a8f84dad501186ecb9298c4d83574d60cb28da7d088c23c5a830b221e12390a36a9064225aa4190786430d6a900c14a21e075d308117442b94b284a0a1ce447e15bb686bf5693b834f7c27b26e1c7ae6ccb5095eb1e59b6709dc76c30fd04add76f900d64ef1447d6d4729b0085301a696f6b486fc4f49e8b50c747642d0185d233dd3f852f9a7000d30b0571f488e9de7217442b94b21ce6193ffa12a61e4eca2bccd
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2ad1fb907fb14f90b406879e8fb13caebf6d6b524401e07251d705b5323472070a12bd3466a03c421c851f425c17119943b734e079356741bc2ef5d601231eea1a97cbaf271eb9e776415b647a78b5993134fac76698a680d0b8f055fa50b5080cc5c37a903dd8f71e01d9734a8f11160dc6221c5b6f0e9f15e5f748cc3b04fa0ca147c1ce53203bc7d38d830b700ec9556bc2e3073e3c2d6a80ef4c22ad41cb728014a07601d92a79974e62dc4b4a50459e4b1c1e0aa8ac2a6aa2e294151744e52735e8da380edcefee0bbf380d08039b0eac3db6af554148e7004473994b01f82fe2175f9ce11a5003fecb461b20091cfec5dfec09a50c284d429003d76994d2508522c79c6973da9eb34abb29614dc37d5c4fe877588a9ef33d378edbafd73ff21b16687e84cd3375f90dcf3b11939dc73ec4ce5dc71909734a88af0e93d11430fc323dfd790a5123b7db83d063c1620a09f754eee113cf0d6326e6bc9eb0b6bb0eee91070627a0cefa80babf6acca8a284f965296e14ce8c80c245007525928a14206671e0799194b64a00436557692001b4c3921274c0cc922abf7932d5e578581ae812ae54b758031eff8e893a6d3559e558403a4329901de00287b1645c200b5305ca27a68fb805c2d47019340f3ffa6871d127692429001534942d08b490a40432e1e8887fcd20130e0169711e32a66e55962c063a22a7bcaf05fea24e95924256e0065be99bdd66c0080ad536e3689b2b6f382e3f493abd65a170bb47961abc5217fce7229b5f80240ec9145014609f828ca426aa0bcd7896f0eb3cca1a025a774566d6c76fd8f0585bf858ffebcaeeef8a5cd383b92d3087f9b5ce3fd37b648f636a127701c71b2f98f23bf2e0d7406103
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 5 0xc04e080e86a301589c205f0e86a301589c20a1ce86a301f0ac4e106e86330a1cf86b33d60ac4e1e868

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 8 0xc0081ccd6631d18040b99acbc501d8e8c660184e67135940763a31980bc30df4e66b34952a03b1d244e2633017864419f4e66cb59a4a03b1d244e26330178a93220efc7d399acaf501d244f5713658cc05e2a536643a9ccaf501d244fc7dbd5c4d96330178a94d9908c
  let c1 : ℕ := 0x5563093b62e62977616d82dad0be1a6cb284d413ffd6b33a73d7dd8ebf023a50564e75bbff275aefa78ce626b973455ac796015dea68b96c6005328ed6ce1db3a3ceaf277768cd2db45b5f763afd712a2832ab68c1f54a2a2479ce52d75005471d848522500bee9ac07110484db638d7e0b7c8a395db45a14f7be2001acf72458e189f8f9099b0e363cf441fae4c26e71274f06f6f6f1f1acf806c556e4ac9cd40812b1360a40b717d9e32dc161256087e55cdb1fb8cf3a24132a29cb58e8f38d2e5d9187c2ef26c230f728c0f0e376ef0261298c32bf0589228e4a9838ac24e9848e268bf2d564afa24e8becda782a81d86c40408a895312570b992506914dd75c6a2777160e8076665ac24b8471bb6b1afb5f4da7828a558f75c1d05d009e8ed8e35f8d87deaa38d6aecf0a3ac49d5455af759b07ab918b17316b1df8269b92c4b900cc5a5d083c65b1c6bf754b314bf340eef1d467a68e19791422a26e613c4029d91405efb00026f05d1e246d5b2fda00e6751d00d79bb6b1d4826651242dfde9146258ac8494e8c1cdbfe8465a99b90a238a0a6478587cdbc369ab0350786c49a8a0700d7c2c5a229d254e175d24d787c84db130281b611c2627a461402a933db5aa135198e1dc9639e2ba0056a0d29de1d6714a0e997143360ba266d3ae6a5663ba542ade4ca3882822885ba7438914039f7358e74838cd4826058f6feefd0b585bc3aceb078981c64b406f3625d708e2c28c69183da0edda6460f6e7003a92d46cc9a93744cda74bae5246a2286785c99a69206e79df84d7fa01885d4206a08a2843978743ef006b919061b14a166ca8a9c4511c22d4bb52182665386e506d530677abe9ee9
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 3 0xc0081ccd663258e8c0285cce26b3498c7460258c2
  let c2 : ℕ := 0x7c120c1ae84841042b1d40424456459089b7dc40b55684dc23899521fb1b5004b2f0d1af940a78c82835b739e0410387c120c1ae836ee60184bd57b8beacb50641e0a74c14aca922cc876b5c4300dc602a4ca2d3621738d179b0fcf2cf3e063957d3d793d2a0485230903fa69c933e2724c0830153eab7f640d3b9c7207f4e05501476d221c566ab2ea5e6a015f4bcc9f1c266d3a00bceeab3babc42cf595121d2b0fd2416e6351b2ec4ba40a73ad25d430c88038d6f1b64ba8e3328eace4b75f6a55390660712864573370bf6cb060c8a3579919458d524712cb998763d8241ae36d375cb18ca48f3370923c413126698cbcc9223805d4908bb502e7612df26cba4e9a80865a18c49f480e5d6cb33a458d3e33d86dd15a862e23afc420d8e3a57919229932073458537835717662c9865fd12fcc1ff0675282d4193d08e2f9b540f64b4c4b991b2203ca30cdb6842be9c7a952c724d48508d70534140a1e381eba5b405a6873cc70d126e0e8d13312f7868137038c3a9e415c7ae1af60d8b57ca244df69d3c43851a24c0d82a70a5a403463442a1ae81225661a8714c885c5abe511538a441c7fa651f61e599711dc0913d17897b2ba43a0583624fb1db0270524ea42900fdf7d1e36d9790a56d5c605dcc3761a56a596b2b6c2fb1da68a66bb5a28d42ec81bf630651c0a403a4323bdc35932fb9d7875269f09325191ca8ce3e8f899952b021a063844c7c34475e4712dfbe8bc4be75e491d4e328c09b855871eac1409c46f19db2676010ded076ed5c62b2299b909b84ac1c58d732d12624db3bb16792e3afcdfa2c2498452eee116d6b5e7b6d9ca0e8af57aa7cc866e77f7dce3c
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x6027040743013820b1980bc583a1384130178b03d3a18c9c20d80b032181d0c656270f442bb160e86a319589c3d18047
  let c3 : ℕ := 0x1328167274f39644e38c2816cbb265815551c286850d62b83331ed35a6b15918cc45ca78c1d04886441a3afe37bc208d9467944fa41bd73509420ef4d860d599bd5cb5469ab81dc5b3dff9970afd326f9b545e5ce790dcf18a2d43b3162b866333fc4c409b4401b30086d28e8181046f915df1517f7d55583bcc4052120d60d7d95dea5a2a7c23fa221cd43806d22c9dc53ce618355d599884651165739a9624bec327cb1a29633442e3628f7273d2f786463d6032258cd485e8883314ac6a2ff94c495e33e0f843a16c79615302ff8fa4e71ecb8afc35e84b019827bb369f0f3f3042cee5d5f75e542ae23648d324d6852d496e11c455983494227994365ed4aa67b3f076b97373199767c451fc7dde19a8704164d685251c4a77ca6bc4fff31af1f75700f67e0edcb0a3fc116e9b313f5a70b2f4c11bd39d6ee5b84aaf198276b4d5113e7ad41dc4b3e6f5dcaf89f250baacaa5b5a86b0160ab435cb44d5d1d66cb3b46a33b6d45a6424461138b45cc339e086325a227cd42d0f218c754ec6eb32d4cad37599898f0530e5111567dd6c9dc63ff79ca133033b6c299e7390d5652e5d42302a987a3a9bb553ab327c96cb1bafcffdbf6515df8377838a191f439594d12e600b535c7949bbe109a6dd94815882aee648a6eacb485d3686af4cb5d3c24b60d0eecb9bf00750512e96c1753501cf1f788bec481b5066d18c6e029d2c26f1be4be24f91eb9baed05d4c2ad3d4a2b54101cf808b834617d0f27375f1ce7299baedd41c9033250da8e2143703fd3c8a371699dc613e4bcda7cb28a12332b0bb669c0386e4b31e173f36cb67e2a89ba4e819a4491fec8a427e06a1074738d0cd36599f6125dcd01a8f4e7aab35ad08afa980fd8ca473b8dbc3a436492edd5
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x222eab03f0afb108a3f94eb97b2a5f13c17267f0c750b5090b7aaac50faba537ac2219988045f23f2cec68fd4b5317b640c87ea5b10dd3e47c48c782835acb07a5fc9a2c9841701cc2b7898d25d72b61de28fbe4a965d167bf9a707e719a98787ae0dd196551cc1d23dbcc313da6cf7999e3685472ca4b7d59cc10882c08e21d9eb72b438ee3712a69dd516f28cf63520deb9565cda89a66988f5765776346331cc6343372b9dd869ce457218f20138709678ea910695355094238d64ba95598889f78030e59b7d5128af556a3bf56a4b666008a9eafdf294ce98645711be773f9df39895372cf18a2d2db7610ef0969450cc54334eeb9a38d64bb54ad2543714795563020cda24014a2390a5302dc9421c8534445261c10c06505406173cf512b7707474c0c8d9795a60949ce0c32cadc0a5aca56df7154b3efb78afc8879fd853d15c94b775cd136b25d5a4a2a86080e49d8d7ca3edf289cda88c82531e99acec0145be49c53aa82fc004a672ca88b129d90be55df7cb369f730d23a2ca72028130fca903f806ea72cb1c2e1c8f0d3c25b80c0fca44841470ed3809cb3c70068c9ab568a1ed9f240d26e7cda6059806041688421b2d620eeadedee295a14d1e3bc13b8a38db57c97ddff2eec56595dc45a2a7c23fa221cda270dfc0605820dc52a6f6e7d5d5683809298f419286e88026e7c8b369433e604a9c043f5d19cf5435e310656a72a14653d287809422a25369f3d003ba78b36fb3b6040078a9b091920b2dea741358a0a59bc9ed39b19924607f313dcfbfdf8f14af9d991f7705438a1a03204e940204387b7bd5cd636f57122ac752657d6c5f8555287ec4ca4dbd8073af1b394889185856c9ecaa943b22e5062815ce676f8ad5f0aaa0530f5b
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 5 0x18cc04e0c0c050270a8c620580b0502718c5420980a04e228eac658150a36028114c6582b132883a95067

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 7 0x30138203a1a8cf602b25c9c28a10ec74301592e67a70f452421d0c05e2c1592e7633d387a31610e86b30178ac504b9d8cf58270f473421d0d65e2b0c92e7633d60a04e1e8c7843a1acbc564b9d8cf58281387a32180a9
  let c1 : ℕ := 0x140708ac9415006a899c218a19454e999d3ec3848865084c3f660b45c09a2d56b2e9fe193de5ad97e9792c85e82cc47aa2e94858b98f765542fbba065efee19921a0d9979775b2f5c66125913a384e8ddc6915bdaa0b3173be8ec38caca8a41d1c04b60d3f4b0f9287020dd27f6f61cacb511cf36cc81559372cdaa1021efdf7dbe31e8132000e0cb32370cb434aeab0f535f49988011c0d743824eb1b62b24203181c34957a300c0238769f95cdee6625eca019bd18061c210b49886f998156633e131b9384b19875aaf55663eb9c43eebe378d1cbbe30e2595ad723251f7890d75ac441f1e0de1b110180e736324d4c98270762437928083b5d11ceec8c6d599c43d2a19c96832eeff932329dbed4a871c3d6eea19ed4a9330990c09c394453aa80aaa0b2033da502a18585704e495a6486c22e2f5c1e6b63621297389f60ae8a932e86621e28f375a1187f772f8afefa405cf05cddb97f6dcffb9bc8e0ba39ca9a38a7fe6b866ad3d7898e1f37453ff35f1dfc4274e655a22e637c609d22e3a99985e590f4dda674aedc4d09c8dd734c34fa8fbbc439ae1d001aa6d66f929c16e7d6c7da1fb6aa19008e7a6f462ad884a0e9228eee4f5cb702cddee44929f8a3aa9a3c4255c8cf78cc08779420cd81a61a7d4d09c7d5d20fee2658eef8ec7d52f46e00fabe20effdf72b8dea2cecaf8841d176456e17dbd78970423713c177a3806484e996004ee409ce57d685292fe3d7e507745c1b3dfc3bff6abb97488650957a0c362e08367289d1c3ee08904b6e56db2bae97528ab919e1955c6bab4bd9fb351ac1ddf3292f3c6dc9612390c89ccc1050bebd1569a13c6b18649e46e07b24adbea44525e0ef941e387d90c128d9b3df8d2717baa673919e1bc96a90be2188c0
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0xc660270606028138c6185809c3a319403130138962a319407420da4c04e1518ca04b1d0846a30138872e951a4c650258e827319a8c04e174a8d2632812c873a09ca7
  let c2 : ℕ := 0x140d3abc089988b330b68524945ed0df7dcee6935c750b4606d3e6e8c1945a94c5305c9973a4d71d42d2404387a7e085502f8d605389f990b48f00f86caf5efaea52110e464d4f2d6f498b5c69a9e08e23cbb96236a653aeb6c5792b461a1951626895a9dd4798e5cd486341c82d37caa107cdf1a6a782262cb13e6549211231c2dbf3c8d366eb95c643d8be786fb9dabacedd45b17160ddd2868204a4c5b80e54d8faee9e2811461692511bed6aee228628449d250c1c571c04c45856c95bebc266d00365a4bdbf4b19841d5e064ac52c8958b460b25a7185378357225119875515d408a310c218464cb1f2cc6b9190ad96333db3a6af0b321e9e63b1a7efaa28445ecab2c66224cbc8697c382ca2627f62206468998dfefaeda696a803438107094224b8863e5116a5e8d740f3b34c7858e00366c9663edbd9b3f2789ae00eaa2331d488b738eb0550044bb367511827ad7f770ee5b825a6fc00a66ea233072f31e187a3110d6a7e85faa1140ef1584a76530bcd386679f2048bbaad64c27c81326f0111b61171ee098edc294c4203968ca420580b3f511b3affebb9bf3f5218877cc22266c03f28dea402a18d04182caa3d4019a419991736ab8cfc20e52258d0f475661fca5153d591848370f4cdb1ae1f8acf147d02590ed4bc4b258a47329f31bf1eae44a0b32c45a870fc1e658f9850d7a065ee93757f07969bda1c10fa48d9fbff24000fd5a5b5d9a6244851ac93da185f6201195647ccab3ba7fd142002226a60a355b15d5b221888c1290bcb3b9120673024e810b891ba94cd025d198f762cb429a96a00dee3df2611d489c3afa7cdc7f3138787663fdccb082a8032226e77e61e1ab29cbcfe4b32c98120ca21b66375197add845538460b065
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x319809c18180a04e318616a301789c3a1518ca030a10d460270e854632f14061b0138743215210c65e280a4602c138742a4218cbc50190a54e258e8548431978b050190864e1d0a83c8431978b050258c843ab13854843a18cbc582812c642e8f06a
  let c3 : ℕ := 0x3fa349b2a0fec6055d2289838b4641ac034842b7330cf656ca2269707234724d49ae3aca230a0de0039b52dca216bdbbcbd486eb687bb5d9b4083098283ce32f08805b1365a01da180d4113210936179f15402ab1d482605965261ee0d6f6552351b413a01bca660def71b777658647f6579966f4b959c60e24e246f8962d7fca37cb01612938098519d2e2374201bcf94890d6758b5499d30742fd4696f85778b433bd0d1fe58883e258c1f4fc746d2db04914765cb6c20f141945364fb153c2f6435f64e0397c8f7a79450bdb24fa50c118d949591ff300627ad25b453d9be97611f51ed8a4f40151a14dc01200238f8307b6e8891a5b1cc95435b0a42ec46f3f82d22662146956ec3ddf2b487244c9b1d99003c34e642ba47126acb602865c6f7b0186472a24974ed496550465dc478aceaa10926ff88abc55923dcfd315a640880e005215e0e9803f4dedaa0451a904101518a518d2015184197539585f6678aa55ebbbff60f5bec4c3cd8dfea4d3adf188202a37b14a02a33daf54988e0e21785d44ddea28fff89308348f68eb7ec54a5da7d6549703aa0f81fe2158bd035a4be7ee877cfc8ef15f64e401e07d899896d14494a9ff7b076db8c962108dbc06019cec549e97ef2931714902c460688430855dd06c12ec4b955dd06811f485f8e0940efb70b1931a84d4d5e98a4952b63690b491c85abc0ca2d4a629826cf8214368f2fedd54a349136cbd2717bf8cb28ffde0394c5e33cbb87baec6d624f067a04f05e6944d60744a8b6e1f184f380f671e2066f3f2d65c349f6c85879b53a5b78072f791da66d9e6d4fa8c3d316a51ef0376f4b6a2c707802f2033c54b628efb36d
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x7d232e5fb1c6a5bc89bc4408e33d63742ecd921aaf106c36587b3862bb652f73095b949476d0d1b3462380afadba9ee0153a6ed6101c7bfa644ffe18110213e3c4917a20e094acd6b4d17d479f90c7c55244114768cbbd8d9e8a4a3b693d1c333feafc379af0c8537e076efd1aa3f0cd10242c47c78ac175fac365d679aac2f8c011a1b891b0008204e0bde0cfd49addb4d15a0a6c14f017549fb58c5e0bb98b3137371fba1da5cf85a703df193d87bb9e333fe882fe06cedc4704a574fc5a6439010286fe85de06d751079ed64fcbd7ca5f16044040ac31c565bcbfffa1855207d03bb9f89e080c81f901421347b2f8a0455c1f6c1310673c6268fa5fb0e844c6a5e75209996a5d8355eb1e3a418aa28ea41332cf4753261648020c74cd9494797f639beca8a842e934f9fd8c846249603c73b0e126053636869085806011a391a489bc1563996216fddcd21143db971c3ed2d21723485c003e4f8317bf8d67df254c62eb10601574b83d14ec694e19830ec61e5213536af94626983c826d85e1feeb441a4965a62b6dd67238626b531d59d9b7d8de14d7e5ff384de1a4124db5c75dd4fba708693c210f69139204b7f48d57fc10252af6840378745afe00f029cd2402510651d5a3da835f82ff1d71aa9e71db004814577815d77fd9ba1e452942eb087e055a3af208f7f8f0f8e3f3763680a96e89041ed8691e1301d841542dd23ac36d199d30780216d772cf19a1adebd600087d634b4b2dc8c55d3360cad7f532bd31dc51ec3ac20976c39cf419d75b0ac258c1ff533b0857648a60ff89b357a7419d7f569965e806f0559333ad2aba28cb3da9aaf583a08a5a9a43262e675fddb43a7946914858e55dfe631e9714512c07e5541a913032bac4d69
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 5 0xc6602712c4031980bc4e25881843a1a4c6602b110fc5e258e3843658cc0443f1acbf5e2b12c5346e10f863301114885bf1b2d66aafd78ac50258cb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 6 0x319809c18180a04e1518c40b0178b0502710cc656150c361b0178b0502718cac43150c45e2c1409c4431986ac43150a55828138c661ab12c884315067
  let c1 : ℕ := 0x4521c9897023ac2e79899f34ea0d5573a4a6e9cd0dc39e20151b41dbea325546986903c05202454a0de2845b7b0b9b0e670ed9ab8ceb15ccf40151a97bed88de2347eb109d3cae5d9a9cce36b8cb5ff81d07c4f81fe1f78839235d94bc2f10151ad1616551883ff2f5f901f2779dd017cf044608d281f2777b6274c13d6f5cc6a8c5b6cece28138c429e2782f7a611235751e5b6013a9e620c297639711717832562f411623b650c088bc0d9dac588e385d0985fa465c781f2d781882516925e8e188d902e26c6ca05c0dc12924b2ecfae6e780fee7188eda3d1c3149ba8f4da9b004b17a7f482348d25ddb4a5518a79e9ee3c6b2a2a409d982348d4dda092cb7c81f952115d8814ac6cabba09620890234184c18a4ae2f1b6de04e681749cfe10da1b3188edd27340c22966ebd09a7b4e7f217f2c7fd364480008d9b12c53d6e5efdd5961b02b51027fa9632d7f40905e03cd10ec72d6bade03d4940dc97516b149d9661a753d813a253483f48ca829b3b109f3f8814e46b93b1d87e6c497a071745658ba2065a3f9ec0d922198ffaad2acd733cc9deb4a560be91e226eba03ea71d5435b454f920c833b9abd060467b0379aac2fb623b4278f0de4e0cd8d6d39b903f72600f48e9326f41d8e19e0f89c9306073d1c1e200053cb080470f32300630f4701c9b652055dec99b1372438f958366c3f3a063f742c370b4b52027a8c716c6ba028499afc09e8d9036115045d9a92993dd1bd21faea8164fc818c74e21459262f65740c45411396ccc323f3b2c6b9b86e2ff0cdeb1ef1524a5eb65405a78afd0585439565812aebf8677dceeb9047d90e5392663e77eafbf52e7658bd0221494f8a7f1329ff55be26152648c8207d14fc4af5caedcedba
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0x18cc04e0c0c050271345463142c05e28138602a319589a30d789c2a3b18cac4d18065
  let c2 : ℕ := 0xb57d808c09a54291626639245e65d19583d5bc727561025490a458203d468edfbf65ad9f56b383821eafa2c628dbdc8cf03dd83ca0bb364cce226a73ae768c63ad59fd0aced9003ad28e7613a41e69d2aa18d7b197c475ca766f14dd3fbbd85cf03fc75ac1a85cf8eb129026ee6e9d81eb1d4faf161a0eb09a04f818f3085350b74ceb33b12b0396a66e99c409162e7c1157efbb6d0e849027006f93eb0c5b0259d8047a10f69333b1caf4c2fed85836a6a9a3d7027e980e65e264b98edf6468f7e8a8e8798ef98dfbfa54b5b1c937044b08bc1d89efccbcaa851d3aad60122c62973cc4ce3222c969c58c59b620eb26bc48fa04873dabea32674cbb2ef8d8592d192e290c12931353ca559f13456553364a3f20db9d2ba8183ef46d0fa6f5394dbf35212fa1771970c2142d0b86451e445e2e0ed8f70a04220823f0815c30eaec4ef7c49092bcaeda3c3d0391127458e7742171cddfd553b095b00a35d06aef52546ba0d5dea90a111a98adb290cfd041acb0204619fc210faab492a28451e448f1c2e52db3c469ccf1c2e841c94da017d52e7810721b9b97515d86fbc4dbef5235e8dc054869e2fa0108821d60dca76b3c56ec9e2fe82ef5980240a6438d107aa843e80a8c4ef2b740ce6265b93170b9f07dfd48c19bca5d11efe55191f862f0e5d9e3fff10bb7aa8ef7345694c5f18a41f7c197ae3015196d3451afd9cbe0c49c5af9d842089623ce403d8dd035df48c738edea424acc205e68bbbae6ba265007bb89001522ecf02044e021e6ac65af184284b2ec3e16e453ed2c7f9765165518a8f67e10ce4014b8bd39008de77d9275030dae32e2fc56d1f15ad5a4619409b5a4eb7a9dce8d200f670a132b2a3383da6b7d9843a5573a4ac132dc216449538b1
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 4 0x633013830301409c4d2591454631c2e269301409c4d228a90863258ba8234980ac50271348a2a421c4c64b17505
  let c3 : ℕ := 0x32d061005649c8a472d3a6e0c78496cdb2611705140f2fec4b1435d024182da420f94528d232381005b0838bd120640a275da6335559318320240d0e06045a306516914eff50c47a25228f5f5d84aa2f91b8b175d1b9e123b3b9b11025ac1747134784b4a2c1c649092a9d14e898f0830802bcd18bc46ea2a8a61c030256a80f32b0403a1528eb24043175f0b8ff091ae8120c16a210280b5592049d025355e82516122f7b8211025ac175a50b45838cb79e75bfbdbd3f794c315f313f136f4ce018104095366f798150632084c5e9fa39b8f784184015487f2e53f741301853e35814e02d425162e781b858183910f121257701040e0b01e894b6400a8423bb2efb91995c1dab52a7049f5a96ce26e06247f88abd3513720401571539fcb1169196db2308633464ec4ee6629786750c3961e126431c1ba0a0ce6ef9bb0d169a3eff87d8bc268f1e4751ced899274db3fb15d6c2c9bf9b46168e94aaa9b9f80bd8b0b34049f6c01df041766ce831932aac730d77b35319f62a02de79b9897b3c4309db653a251a400c416a402c6ef88b80b3519d7939d190f141a5f6d2013b14c882d683051e0b82949476d3a100108040e018256e041034f54b1c4b7c182028f9e0f1582194e2c5d5269deb0ba12bc021c1a5139514680944cc67bd3fa4753b41120d1f1e4b68e7d9e4d04123b029b1c80da8b0613628412039321230819050bddb479de69d06326555255d2d1df0f24ea424ae1aadb84a3e82e392412747977aa323f90dc006a6f3b51aa61d2f114690149cad1e3d7e44a1315a78ab62ef98339095c35004b9ab1a6a494e40a0cfa0dea77038cf8aeb0c4
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x33f7e4378d79c871cff6bcceac117f589ef47a85603e42add69580f91e6eab2ba8cad0a6cd42420910d1e4394d60f81575db76b0990a55a7b33094c0245dd576950608f4cd90da4a9c1dc9cda5e1b015234b4a48866789b91c4ac91bb4b45c37b706258d086a48d6874a8d4876595614c1e914f53728c02b0dc37101f27921d80cd74692dda278aae3897070179740ea9cd8f7a5a44a2ded989d61ce0f041ca844438d2871cb565dd424cd24dd695d7699b7465ab2053c44afad150a61f28d1a08f2f69566cb9965a34598c225307181ddc06a008902963c9a2976b2d8b3e5814db092f8d6a358065ebb6e8019a02fb5314c11a55d585ad8e3752507753d431c999a69aa43b3586354c421c00a3545bc09245e60a34290d627e02d9fa2c62936eb489f214c032f5db75513345b11b83e579a8a01da8b18ad4be368ddece7028220b11b83e47d60aa6780599a7e8b18b9ecf06b90528c6edc68109c38b23e428898e06b7553db8f8555764a63d08909f7717c802a214c5ae17801dc0b243226544816e4b3e582993de4214ca07e15b875595496496098ad190a1c37841840159481522b9cc380b2230f2913ef97d472b847bffce2bd8b714be0f2d095b8bbfd39d27a0c4e697e8fc5d700062b1ca3ebc037420240622292f85aa5326e23c955a4b6db84de23a4ddc862bf55c67e54140ab70b17288200a85352bdac2e8b372b37ac2e88247626360a20aa4bc0dd9aa2b94b3bb08842d25cd7294cb74c7fc21f43969455f1493575bc1306386d3159afc4229a537c92772528a862cad20711391106a5796d80265eb4a525b36c80ae105786c32b48356ead04140dc6d094c5ee44
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let s1 : List SearchState := decodeFrontier base 7 0x319809c4b100c66130178b04e258c16b3498cc2602f138b04b1c4e56b31984c05e2cd38d2582590374b95acc661301789c692cd6096411cad66330980bc4e229d2d259ac12c82b958cc2602b1409c8f3b1d2d259ac15296451d4ea
  let c1 : ℕ := 0x205e51aac256a4da3cd391a7e82457ec81cdc8b1ab1008f34ec4c15b23ad3b686ba9126b04687046ad14fc25c2a9cd4db6a8ce202a1089d752b68306933fa536917acd0059f0695a888109441a0a0812616418104089018eb28a06936eb4173ca44e9910563d6fcd8bd3318fdc5e8cb4af6577a5b4b2eb74cf079b7ca7196ad60dcc4152b0a6a1b476fc8c48d2251c9e82d9cfd4d1e358527c458431d82f74595660ca3847d1ab12d8c69904b1eea186ac1f78631270d9274c6585624a5242033b8438856510b01098d0a6c6ab0b630c4bdd87ca22d7f8c1dc792e094d0ee464a24354dd14495a8a495852699006af98d21d89643cdd391897c2d46991f8d5689e3f5f09c58a3b9317178c08e011e44d2374352f23dfd0d1e4a209996a5d886478527534e9b4a96a1a3cc8712b0acbd29c9d6a27682cb618c02d6182be2415c850a16c81fe2b19055c86b1356b3b52173f42db04c9316a961b73517a15e68508eaaa3060ab9315ab235609b1c6b0564f18fd82b26b0ef390a942079435fdcab677065dbb318e34b40625ed4a8ae42355656190e26bde3590e2c774c39761cda0a10d1e54db06aca121ada30588601b8b2d05c0616f9336a7b3248de94c4bce1f248d22610e515d40178859d2b173dfe2fc943479b354d2464886cf94d3a7275131fc98912e726ebb5e5655537b95dd043de23bbf72a18d4b4abfa8f4d4395d87eb0005e6354de54936d82605964ed0a9761fa01537403993ffb12bcf338d2c48f1fe06f158cb74f4f73c3511796aa04f3132868f25cd6792605e3c95b2ac7be6af2cb62d83a875de3e07c739394cda83d50d3ddf567e52ab34592b589f66c0e09fb3845ae9ea615e605eb79e3ccaac4fb390
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_4 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0xd26330138962818cc04e2652cd2285c4c6602c13896441d0a0d24ca29236330160ac5027110747134978994520af86330160ac4e220f4e2692f140994520cd663301609c441e9f0e2692f14099451cec66027240f871359a4bc502651a8a380b86c
  let c2 : ℕ := 0x5521274d2840f45163ccbc293a0b8e2705718eb39088bf2a9aa7c12b275023166545550b38e1b9274f8aa1ab32a1d2da1450448ec4ffac2ac633ae695269c44d3f4953b8c4400d0a6ca49d648da918803550a54c046a979e6cd01ac4eaa8d087b6de5850cb24724993e92bc8e1a08e312c94676cf09d326a550f26890997c0966952d025381c664891e218890f3d9fa78b8f3f06c98c710718ae2d6cda200d5429533b801013eca03521fc7f8069247d3c76b90bb81310027ae012e94081060e5ab62cf4a5ea501be4c98e6c051ce200d1e75c98cdd0c080d5424a7165a1ceba8686ff5db4cc57dd9a5a337cd978b2eca1af80e8d9d62cb13593f0e5493136c717cf1aaf88ef750d75fd7f950dd8e55b60bdc080d543c16e0d9620080d54fc42fb6110e4447c458d26a189be791b8386f5380812171e09486b1e45cd997bb35fa81f9d2050ad7b685e2a2463bfe6e9495ac66e5c4f3c41a1cdb62e4ce9022488b2ae607f0a05c11b88559cfcf1c91f023710ade286a9ba0f0655f633aaca940fb8dba1bd49cb7863c8fba8dabc54dfd608a9b85429941beab125785642be3ddd258b5c1c224aea28f215f1eefb2b234828074f6f9e32f6cf043568a019c28f84b2eff7682f715664d51bb3a46148b5a599bd05a3171899f0ee2161988798579f4b997f8b3452b886b649a3dfa337ac1796310c0869a27249aea7a8f0e9407aa380ce5a17a5e84c6fc4adc10e1d1459ad4a39eb2778b0d226ae02cc9bc455453d7a37305b63c79ee388fa36ed51b22288625bd3d911cd5eab453f096b67ed2d79e931639685887aadb54c525b4b1dbffa5da0914fe230976395a1503faf627ff10cfee50ff0caf0b2ed1e6c4019d9495ba90d798ca03cc188f362ccf97d6a7390dec99fdde5af7a4b43e090d743dfbd29bc4240f80322e4372ae64d5
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 4 0x6931984c05e259f8cf4ca28c46b3498cc260259f8cf5e2651462b51a4c6613012cfc6b33d78994518cc660259f8d66a33d78994522068
  let c3 : ℕ := 0x352481065e69348b06e7034e39b970767583709e42820d9c842ac92a0d29e135248a1ec0df8067501187b1c29675b6708cdb5d90be389cd5a765010a771036814ba1968e1e5baa86a83299a00d188420cd73e206d003551308a65e459870290bb0095497664e389e79b2778bb3ce01831e5a2ecbd863338d716e67df243494fd17dd129d599be9915cb748503650c0359d59fbf72686181bd8c7e140f5207b18577410e2e228f402a229a2bea136311add39cd7561115c062352822601f58057904601deb0552593da487b548a47adb1e227aec6b3ddf2b676d8efedd93a857c8b05a3062913315a11efc0d5509dd2429a1184f664e92168c18aa858146558a4cd0f2614636a2a15b441fb76aeead8bb5762c31f86cf4f72db137e4d846d7144474623548622d9a5411422356c6448d26878b0c8003037b9a224a3d08908311a550b0d0f05521af8a909f8d75decf435695992a426dab35e8cc3834c2938eac69fac6a9b5b8357a6092bf4546666642d52e1c8d5e16122b2046a8d8c6923668a858c04497a6ef61e4264902a1a7a16330fb641458687934a9a9fd36a13f408fc3548b62b15436916682cd63dd59295b73d46b9b99ba7327a1f234542c22615604dec7dbc5944d6cf0803a3fbe393c41c925161a264bc63bec590604102cd447d0a9a3410542c25d7d269790b3af9abf00960954782c691c9e5edfe9fad911c898c5cf19d7e087da14d0b190f13979659a082a161e1410b24649084a7f24c4dbf736bf1c9cd2a182cc0ca28ab6afe3c041e5ab15fdf9ecb8dc337646b32a05675e79a3ed099a274b93c6b74a1931779a0b505cf010d675a4042ca36699b7c452b72d9b3
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x5f4d033a85819d4f92c756a1d76ddb6262006a4b5418f1087182d9096606
  have e4 : runPacked dictionary 7 8 8 27 c4 s3 = frontier_5 := by decide +kernel
  have h4 : P frontier_5 := preserve_packed_eq P keep e4 h3
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem replay (P : List SearchState → Prop) (root : P (initial base))
    (keep : ∀ n code stack, P stack → P (run n code stack)) : P [] := by
  have p1 : P frontier_1 := group_1 P keep root
  have p2 : P frontier_2 := group_2 P keep p1
  have p3 : P frontier_3 := group_3 P keep p2
  have p4 : P frontier_4 := group_4 P keep p3
  have p5 : P frontier_5 := group_5 P keep p4
  exact p5
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (131390 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true) : False :=
  board_of_replay no3 hit19 first last 131390 base support (by decide +kernel) replay

end Board131390

end Green14W319R3H3

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H3_R1.H1 := by
  intro m hm w hw
  rcases hw with ⟨first, last, support, no3, hit19⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Green14W319R3H3.Board1342.closed first last support no3 hit19
  · exact Green14W319R3H3.Board12350.closed first last support no3 hit19
  · exact Green14W319R3H3.Board131390.closed first last support no3 hit19
