import OMAReductions.R_Green14_W_3_19_R3_H3_R1
import Mathlib

namespace Green14W319R3H3

open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical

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

def initialState (b : ℕ) : SearchState :=
  ((plant (plant (0, 0, 0, 0) 0) 348, bit 0 ||| bit 348), b)

def initial (b : ℕ) : List SearchState := [initialState b]

def applySeed (s : SearchState) (decision : ℕ × Bool) : SearchState :=
  match decision.2 with
  | false => forbid s decision.1
  | true => paint s decision.1

/-- Apply the additional color decisions in their original branch order. -/
def seedInitial (b : ℕ) (decisions : List (ℕ × Bool)) : List SearchState :=
  [decisions.foldl applySeed (initialState b)]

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

-- The replay soundness proof is adapted from the Apache-2.0 reduction
-- Green14.W_3_19.R3 (lefttosolve2/open-math-agents PR #120887).
/-- An avoiding coloring determines a valid branch after any assumed decisions
that agree with its colors. The replay rules preserve existence of a valid branch. -/
theorem board_of_seeded_replay {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true)
    (first : w 0 = true) (last : w 348 = true) (m b0 : ℕ)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true → m.testBit (x % 19) = true)
    (shape : ∀ k : Fin 349, b0.testBit k.val = true →
      k.val = 174 ∨ (0 < k.val ∧ k.val < 348 ∧ m.testBit (k.val % 19) = false))
    (decisions : List (ℕ × Bool))
    (correct : ∀ t ∈ decisions, t.1 < 349 ∧ w t.1 = t.2)
    (replay : ∀ P : List SearchState → Prop, P (seedInitial b0 decisions) →
      (∀ n code stack, P stack → P (run n code stack)) → P []) : False := by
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
  have initial_good : good (initialState b0) := by
    refine ⟨?_, ?_⟩
    · change planes (plant (plant (0, 0, 0, 0) 0) 348)
      apply planted _ _ 348 ⟨by decide,last⟩
      apply planted _ _ 0 ⟨by decide,first⟩
      simp [planes]
    · change blueOK b0
      intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have good_after_decisions (ds : List (ℕ × Bool))
      (valid : ∀ t ∈ ds, t.1 < 349 ∧ w t.1 = t.2) (s : SearchState)
      (holds : good s) : good (ds.foldl applySeed s) := by
    induction ds generalizing s with
    | nil => exact holds
    | cons decision rest ih =>
      have h := valid decision (List.mem_cons_self)
      have hrest : ∀ t ∈ rest, t.1 < 349 ∧ w t.1 = t.2 :=
        fun t ht => valid t (List.mem_cons_of_mem decision ht)
      change good (rest.foldl applySeed (applySeed s decision))
      apply ih hrest
      cases color : decision.2 with
      | false =>
        have blue : w decision.1 = false := h.2.trans color
        have notRed : ¬ red decision.1 := fun hr =>
          Bool.noConfusion (blue.symm.trans hr.2)
        simpa only [applySeed, color] using forbidden s decision.1 holds notRed
      | true =>
        have isRed : red decision.1 := ⟨h.1, h.2.trans color⟩
        simpa only [applySeed, color] using painted s decision.1 holds isRed
  have start : alive (seedInitial b0 decisions) :=
    ⟨_, List.mem_cons_self, good_after_decisions decisions correct _ initial_good⟩
  have empty := replay alive start keep
  simp [alive] at empty

/-- The same replay rule with just the two red endpoints. -/
theorem board_of_replay {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true)
    (first : w 0 = true) (last : w 348 = true) (m b0 : ℕ)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true → m.testBit (x % 19) = true)
    (shape : ∀ k : Fin 349, b0.testBit k.val = true →
      k.val = 174 ∨ (0 < k.val ∧ k.val < 348 ∧ m.testBit (k.val % 19) = false))
    (replay : ∀ P : List SearchState → Prop, P (initial b0) →
      (∀ n code stack, P stack → P (run n code stack)) → P []) : False :=
  board_of_seeded_replay no3 hit19 first last m b0 support shape [] (by simp) replay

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

namespace Board25662

private def dictionary : Array Nat := #[
  0x90ff0ab7650605aa0ee043d5de86671737bdc249b14d10e3a330aec71c0bc83387b9efe98d68f49af4c60665bbc5b3711868cb10df157bb811bd899138ca16c638de70d110e0f47de670ba64dbfe,
  0xfcf08295b1cb7b22844bb45ac2470c2b7e8785afa57523e30dc2da0c083f7c54de22cb0e0c34e102714386cda6660966062c1e790b9e0ce4e5a8844286d3d70c2799e24972c854e3b712b7d55dc,
  0xe03f1037e55f864521a10947991db0c83774e4658417708e624ce088ca0c3c3a4a4ccc71b74a37baab8a173872cc485cbd412701e36710782106c64e0eab75cf5958370137c13609a638096c85c8,
  0x8ef4249e30ca459f28953fe74339c99a8c7430c1150744371c5da5fcdc9eb67963ae0c4ae6cf0d5d822a8ccd4877841c4cc146021d770f56b8a2b4451d48e9a37ce16ef8713d354320098c442200,
  0x1c70df836fc2c99c419148287a3cf1d08ce83b411a71e38a5894c4757aa138f3570337e9724b364f417188f83c013589a44be2431100797915c2be02efd6c10b7a4f1a78523465e17d096b7cf203,
  0x640ad256344dd2468c785a81ede1bf06b1415e48f83e259aec9b5bb281d1ec8da32719303e3c82e32714f837bd7ba5bcf968c8fc33e13e4397c51e0bef523c6f605a92bc0b204f526d1300790392,
  0xdd352d68fb0b883b38ed976c9d57d27d520089844b1ea0f2e78f37b93fc8f61e80ef71eb75188c9a73c799d6b8c51a27d92149063b79958c765be2d01370720245114882835bbf1904c71195eca7,
  0x4749ea49dc46b17670364190a671033c10e475d2ff17b85b82260e9e269c1cdb05a52860e20670286123c7a033c12808cc3ef60aa47cc924031ef8edc6fa0f8f1750ca8209ca25910f880c3f5c19,
  0x3b89d94d08644309144ca104e2265124074439a1ac8be04881d50da718f847496857b861b80b825acabc90b87b53d59d80e5e6ea264921c70823de19ef7e67531e8dec241edaf2171637c96f2908,
  0x5bfac914a29cf4dda6711c684c4211efcb9c5822510f5069e34b1734189ec6f4d791332992aa2c4ef9ce0c024c725b91a45ec2f0dca6272e7f4bca464daa45506a71133355d4a52516a2f109083e,
  0x1f70e6c6d3bf3a4151de65120d8ea4702376dfc659314147c9c24caa1b8f9e78b38e190cc344f025492688e84611ef0f707b43971bf89a84721d2e4971df8cf898999479dbb8cfe644aec9714b83,
  0x64a29093aa8d14582284e9472432698c4c16515281928c8fa3e612388c83ba1d40d786bb8b3740a54c84e3951c77bb3cd1e0ede66312cb93d89c64d9a0c0ef87703af1ce8e4a64b292940896a491,
  0x127871f92dc3fde5ef16bb52168573e05eeef50722b751b48cc46613145752b6f596aca93f69f4470233917a8a83c31d30cba64a2c613bc99e49922e89c84da2310f36e7a6733277bf3dade88f2b,
  0x41c1e54ee47263701980ca662530a97b48ce4562268fc071e257]

private def base : ℕ := 0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
private def decisions : List (ℕ × Bool) := [(192, true)]
private def frontier_0 : List SearchState := seedInitial base decisions

private def frontier_1 : List SearchState :=
  decodeFrontier base 5 0x73300213e3998011451f8fa77399807c20e28fa773a1cad67e399807c3123d188a3e9dce86b3f1cce5601f0e5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 7 0xe6600427c733002277399807c08e28fc7d3b9ccc03e0c9147d28914887e3b9ccc03e14afa5828910fc77399808a3e10cfa5628910fc7739980b0451f087
  let c1 : ℕ := 0x5176d97a84aed192e02cc1a1eec1a4817e485dd347ad741f753f32e3acdbca44fd7c44186acaeddc91a45281d812096e54761b768e51b4513b1d34fe15459f44bfdb7c2f9ae9afb1bafd6464ca15dc778d1051a5be53a52a94866f4105403f971d8bb332852f18014666d9ad77b4463604e13cd9c9aec84d0ccc92a2ca88ed944ed049a29066f9ab0259066e1acf00cb0dc410c60cdd68aede8031dc1728fe066551181934b868d261a11dcd26353626963ae970f4893dd74b8122aa968bd4199e490386d31f38b6aadcdf99a4128e1b73cf32d00372738962a6186d07434d7e997392bc9cccd5e120579eff3bc76c4c6e8b3ed2fad387abfc3535fce7ff0d1b63a31db55b1cae902f5e2135d2f4cfbb2807697b0e996f4f9960af8cbccd973eef9d5eb61e64128e1a1c8f7642165332a3530500e29bee19f86d32f0f3d69f2e1d834963af173348251a6c3589fdd599680186d7cc8c23d15ccb717ea33fd74be82888accb4d785c3491c2c0da6a0e7410798900a757849c25955561b6837a1a2bb889b6aaa5cd00858fa8ba633156689b8725edb6d702a58c40b2bb3aaa80199ade01a035e443676d14b6268c2891f2f86ee487b0a9d57141dcad14ecb4777ad3e7652f24e395e37bdf3a16883b2e02746ca1420bd98bb27b3ea21c32c7a1222c2a14341ccb288845cbc289e85aa47bbfc6f7be745d1076db548f9b10434369d4ad14ec2c10483cd5b6148cd2d9ab10596811993b40eea0abcb400a532e3993b4020b8084ed02717ef312356701420bd2c83493d4e633a890515a29d94010f0d774e04829dd10765c4a0cd76804081db4d1a2e49431366aa80a4a93a9c5ee68ca7940399693b6c2bd2f29b13404d077891e9e1f7
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x39980109f1ccc008a28ee73300f821bb9d0c251451ccc03e108ee6b30944868a3a1ccc03e14b3a7735984a28a3a1ccc0431f0a66b34984a29d451e4e87339580a6431f08a
  let c2 : ℕ := 0xeef9ac76f072eae96a3990001124d70ad6b695249cff852d4fe0bdabb062abc15f02b5d18626df2416be1b59c78e8830822615e6d97cb641bffc5068bab4d6943cd0cf25b55e4e25c48033d6418040e6e99c2d226e33d3d6f45e114ec933674ee9aced9b2231af6246e88c93a744ebf5de615a348a13aec2162b9aa4d8dcebe0a6efb5735f99c6947d75a9084e41bf1b83806c48dd11b17e14175e0a26d420df852737e0c4fcc27c43b1d217e83b9dac60f5adb4e7752ac489ce5038347189e3549f3b55a671d2b5982be082ccfee02a3044a124bcd5b111f80852166bcabb836817c85681b37356c447e341ca6f7c906e0b5eef32bb79a705efeef6983603498f322e89115d6a12eb4ff080626cc51cd3677ecd8cbae6dab52b7443701b3d04347c1cb6cd6f0df2127e31be719d75e9df35ac62baf81b32f1a1f062289f12ee3586145eedf23ad7f1001baf115f0ed1f91d3a3aeb5d563826f7d360ae77b8d425d098445d5e907b7ccf5368bebdb081a120a0b7249e0f220f89e88bf14e8eb0836330f82745979797370ed625dce65963d3daf69d12a45f1b00f345e91150f87cff5659d3926cf4f2ef227f227a1fc6ee7c7127a13f1accfde9efc16a768fecfc16a01988ebe32f844399677ac12a6605dd0debc111481e87d434e8a6ab6ce80f98d95df55a354268fba86ad79e8b86a907cbd597e686091f240ec66af3bab4b89ea8a4d03b2f1403a2a94da59e49afcdd06cd5af6eb8269daa4ead2c22e17649578d9a93215e3a1e5ae8bdd6a8d2f85f2403459f8c73abfb924f211fe5c003827680b225b9645d0368aa929f3b7ab024e2f087491edfa4feead6e38970c378e4d4f826fec3882f280f88018012997a02abb98efb85595f5e1a5e0ddeda92caff605b007e
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 11 0x73300213e3998011451f8fa77399807c20e28fa773a1f8e6601f0849947a28fa772c1f8e873300f862cca28fa772c1251e7e3a1ccc03e18d4599451f4b08f3f1d0e660248f853cca28fa581428b1e7e3a1ccc0491f0a8994520afa585163cfc7439980923e140a999451f4c8582b28b1e82bf1d0e660248f85032a65147d32161458f415f8e87330158923e140ab
  let c3 : ℕ := 0xcc6e16970290bc306e5e4ef6266fe628246e7bbfd0a0a838154cd75e8b016f8a5ae42d3a16b2dfe239aff48974496cd0448de9ad1ab390c8454492079978f6acd81a418902d17c06798f227f480598a5af02e25dc4f921561456211e7b8cc9ac37bf3b501c44428dbb11588553c1575b1f8461c69a061daf88c057c6cec0b790908a15be08c321452f8eade91f96588b2c85b4a661a0e660c3b04d56628cd12ebb6bee6242ef240de36103ed4040bab32de0309b7b7785cfb57518b6a2d32357fbec0b5aef142fd054b5dd1e32f280fd36a2c5b2a6f8ee76b37640d92bc5ec1b82d02b0a6a7d92fa8addb834e0b80371b04a2d971f32a6912fd0f0505731464095ddf8bb5aa20a6946f265756828bb5a02ccd7c4aeef45543c0d10a47d37c6a297500d33e485700375ab03df69d226d8a0b09f244a111a3fe362656cdecba121173d0b7dac6069ec2ea021559a40f1836c20d05e7b842090a6946c8817566512ecf06d0fd835e4c672749a352ef3a658e2db2c38f07d9b5e7bff28df454714b5ec18a238a17f2739ec7bdffbcf79403973a676dc148f147f6c7d760ce238f69cb128077247e4e77c6e91ca065ce12c9e5a3cebeb907072760ccd83481bb6e34fcce59b8623af5f15ff8f7bd4970cf3d173d6769668f9d8e5d9fb257a9dba4007030818354cff9d666b70690bcea99f8e26b30c4aecfc710b2e6409d367c0d4d6555048f921642db73a91df92b2a24ee33452d8b0bd834d8b120ced4cd97212c85c7370619ac20e010d89b4120a734e952101a04ea4e9a95f2fca4a18b4b257188809053bbe6850915a295ebb5032751563bf37b7337203014a40924b166bbb62918ad2ed8ebe050c48022e4c25760d312c482be0f9121c3657141dd924936366404be02b412b45048f9
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x10d90ab0f3b8517b6326e3ee768e285ea2a64c688587280e01505a22a88fba0568e3ef2186abb753f649fa2811c2ed060cd4a6017482b214511951485b686f730515c14c9f63f5360af80042d2988af6fb009154477069c7ded053b06885ce529b267a7924ad336ec6c12ce4da0051da992b1dc0734f990a5a79053b2c9de31dec58fdb8903c0c64e3121707eed99019890002deffc6d79ef7612b4c85664d348018005a691fe211f8ded93a9ac8594740d1acde0f98d76069161e151d5a5698b699879be5211c544f5c0b945680f11122cea4c4d07642739c1735a468bca0525b63729382ebc46b29a1a37c63b74222690acbccb67e9acf189b515ed7872c8baecf8e9ba978630ef1280d0c68f7fd9e1f9bf6edb2024f0e434d6e1e7e57d902e570d5af29ed9a32f40a01e0d62695226f293a7afedda60d5a34180666a84f79ec5be7dd1c547090ea4d9a13c0c49123ed170adf0c1b4366768fc0e6afdc2bcbefdf1ee3b03f591f7c7c6f3dfed38d73fd157c61f0c10f7e93de71e6fc89f389f7e233de7b370595712721d925ba99b946fb02c5cee233de7625a5b325bb977707686ce0af9ee8e104a2ededa2c8a393c513d457e194f6e1f7b72139bc1e51bef8a2e23625d628c32183f459b4831dfbe28b88e2118533f663c6404cf6fec0a0fdff1f649383f70f5c07391214e61d7d6c1cf2729c7dd11c85f5da0dce5e52236227b0d22fa05998834ab2d034aab76d26ca06bda7489acaec90e7222890d33d0f9652acdddb2691276d89bdb29576cd4894856508934899652b39864024138bdc1656c346a67edeccd52a7596c09e3ba4556562673ff4980e25029070885b1f31190ae01bfeead69ecc1681a469bdff8c3973390aa0712e4110d183f7db57d9551539ff1e
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 7 0x3998010ab1107c733006244218f874733015841b597088431f1ccc0561d0a45c22910863e1d9ccd6602b0e862ae11488431f0b4e66b30980ac3b1d0c75c218f8e66b30980ac51200ec742d1386b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 8 0x7330021441f1ccc0109f4c25c1f1ccc044107047d308f8e6602e110423e984a68239980b8440cafa6124a08e6602e14c88199f4c21e411ccc05c299248819df5047330170a649220e84e1e0382b
  let c1 : ℕ := 0x13934e50fdb100266d2b581b086a7c3fb609f34e672e42f51643189939cb8781836819d38195c9412b7032b924c6712e7ecd0730034836654912598bcb020c1f93a6bd802184858c4f34b166cb20d119a6802304b6d5b07380889f89078113259387c865ab6c01def34ae68308137490b01db8779ed551dfad8ccad891b12bb7546c432e101b35f22d3072f7acdd7d46d648fd963072cdb6c705ef9d35e295db8375328ec788e9f765cd81e92e5bec6bdb5373d35f9296a9b43642d497b6a2c70e930eff62e71cd1ea8b3377b4ca9806895e3d1acb17c724154b402c0b995ccb098614bc0587b5ee24f2053a1e99fb337628c4d9787b918319688a67f78b1e7983a6bc624d03d3776cdd2229a01b41d52f03c606ed871c69fc18918b9d7835cacb2059ab38a9852f7c17bef236ad75aa6a92defea574cda01edbbe896c27af308095d732642386b2a0eaa3fa98d8885003a2140c49636d70b0260302a00e0e4c7169ed62910786db76c3698b340d99b9254932da3d884a31308f09030c5b4d9696426cddd9441b1636cbc200c48609cdc2e3397444107ece2a6020e2c0db3b36ba58796f0b39684d9bbce88362c6d8401893b5ef3ebc23def3ddf736e4cb949ba638cedadb12692cb0b95c6bd0a79374472c15b67eab456d9ca9987c365d73467cce2f94ecb1f6af1a2eba2389ae6727389a3efc10b886e068d1d9c71535d9a3147404ebab482842f615b4cc707dabe48a321642a4015e4639cda1cffe236502e08aaca9550e7346dd8c73f126afd495d4cdee73cf79ecd363b6c4c9b4ccfcd00173b1a7408c90b10ac28ad421dd9405c2842a5193f3541dcd9b3120fdff1fe2da851a348c598ed1e136f9ef390b3468ece38a97cebb
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0xe660042ac441f1ccc018910863e39980ac18dac883e39980ac430c8883e399acc05621845
  let c2 : ℕ := 0x112b30e1f2196e5ded57e629ebb2e3265d188050b4858a6d12bde59d6877e20e838c68e8f7d11a0d088402a104a42e797d99da38b473f1758000726ef6304aec1d8640528fef3865f8e561b9630b405c3d766eb6dbc2583bb775e52800db87d41644c6f24461c9d9d40dcdd32742b137cabbadd0dbd88832a8322220d7012cb106e9211020f3f3fa3888af280fb192c69a78ce02107b178d9748799a3116885e765b08965c78c4989192f29b317943dc8a15b1c8cfef2a9219a8fc918ef5bb6c73ceea1c625664c598a0112ba437d7718806a173ca2848682c4acba312e3267828c542c1086a12b514d91563b7988e5c85b186196543bcc928273776c183835095d13738e8ce9da954202e6165d41025774af234ca1e96d6cd04350959eb704abfbf8814b3b0704dc375f382d427a811eb673f004921588530dfdd79c7579bdb83faba50ad10b44551255f102914f4ec75071c895e509ea50398ed7a8890b18985c0004c8f816c174dc8f8a66a4b2bf1c9e6acb9d869ad2239aacbe0869ab2a4bbc069ad66a297408f7fe34c05a426b30b28a3b17120c3aebfa3e747af85bf8e398766b7e3ff285405399507eb0485e495fb78ef4b3897285adae0007294e8ccaa0daed8edf87285216311cb90b63583a2a13b12d1165eb5991b6a1540476acc77a93468ecf7ce809642f26950f73dd7692e3f807e77219952c4cd42aa22ba024bcd42083001a8dab3178679334c51c90b06b90b63302253abce41fbf0595f9c77e150b3bb15adbbbb4d0ae86aee73ff1284118179f36b6d3c8ad287ec212dd0a24d26ba5bd6696c0bcee83e886d56943f6f92fa09ab5e71da3e7d6756bd70ad30032e3f2f3b06025673a49ddb66506115b5
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0xe660042ac441f1ccc018910863e39980ac18dd0d6441f1ccc056218846b2993892441f1d0e6602b10c62b59389244200f8e87330158a64318cd64e24914883e3a1ccc0562990c8031e30d6491f2891e7e3a1ccc0562993a8a432008c
  let c3 : ℕ := 0x3e8a5e2a9d0f65cc2908a1e0f0c00752033e50d48481d46a6c053a11c5016b745378d2aa1bde145c618e1b212bc1a3057a8522ae5a7101817021ccc2482eb11521621620e639c6162c92503e5ddb7688dd09bb16990e6d3f075e4ed4247eefccbbf034f91ee2a088c935215506de405ee99bfd786b2fc9c8a7d8a8880b9017ba3c6d2cd5af2cca92ba387a33f983629d247eefccbb19a8a4ecfa9125cd4edaa580d999974abf202fb6b530ac6163b206edacc83121a14b5e54b69bf3fe891f2facf31c8e16bc17b7b7c2e639588b3ea5b97478f8df0674aebafefb3662c523f7974c278d9b66709ed4bb2f2a44868d2d90004939d2a9ebe1d5bb7b1bdf4f771e1acbff5987c255a5e19fbdf925626883e3eae06b06e3d45dd699fbdf9a273cc6be953d23639f329c907f126f464bb2cea793744c3a9d1d4715c6b0427216595f01600ee8e313a29aea24322a572eeb2bf0acf1d8a91cf24b834b109d324fc981b925987fc9b8443f1ec97a1cf51ce6a2ee375f6adf5b03ad48d7d658d9b0aa236ae8f9f89767f710177ce5d9c53530448f90b71878f49e8b4f1b080aba89f2bc6458a7aa5d4904f42a2a9831849bc5cd8c9e159ea62c18fefa5ccb129167a6a48d2e22705cd7fbb1400b66602c5a6730c932e7d482c5494a150523ee7bca73e3dccb5257b35155264aecb157712d405a6b1878828017b7c8b280e314c0f3b8be27a7d1e7bdfee8bbd4a2aa4f1545495ed75ef8805a257ad4fa0b0f5657cbd501cdc5352c7a0469ae8055281c52608e5167df0564aa2bdafdd8f6fb77aea917bd4c4a26a2b10cbaa9d4aec4d1f750c235a8bb9537478ac9f52bbe84c18c0242660eb089853c4268fbf175d0f1462cafaeba6845a738f57aefafe3318dc4f567ef496819f7ef1156325d28661e
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x1f6f2254b4e41c60749eae8a8bd08fbfeacb787e58cdea586ef629130a841e2f3203094292c3d6e0399c2519ee32bd2ace165ea6ef624090783c0941a858c417925591f062de285281d0b0a25ec9862a5a2e58ee80cf90953df8a816508189e57cf8cd438103719d693577503c92e62a33681952f96475d90a40fe3661f3444095cb30a2fcec4ade218b6eb149f29974d71ec11b9b14622b357e9b236199824acb851225f79b5485f37a9257c9ce6cc0217834b2e9aca65c11a6bc8ce276f73ae5d50823447b5c37b90a40fe3661fee44095cb310871e0db746bcd2b8ca4b2bb4c9d65478fd296a8c88a3bba0f74b05909f5a941bd5a82a8238164aa455103a9ec9ef7e2a60661ffce250e7601fbae0380b3001194cb99cfea1407c53b67b8d07d227c7997a51c89e8ecbd2eee7a8fd5ea969acb279b4cad14923f5f523545de9d123e42d884b3bc4828e965ef5156b4f15f3b37cd4340805e1ba9612b2c7aeba74d07992b13443a19d54b35a5f77e4c3a167668568a5ab4e9fb4add4fa8a61d46d9e6edf4e9fbbd6699b576745636befcf8222814045363275164a29beb2fff4a45d1a9648d39ff0464a0f738e7b1e2cba3753fd4a53e616699bda8c216d5f345b1a3934db751517f5a6b2c4531f157e4494e51dc6b7d71c1fba8a4fb331d6fcb1183d0dcb916f442c72c4052408ea94bdcfd4e7812fffd561cc941de87855283cd448a0b26581cdf9a00a515b262894c728412d30a010b3110a041f0fd4ce3860f82479c5b1228b7ce62d9a5cd3dbb93716c61bf204f90f734e02cc1330f5b2f51c7115f9dc2b59515680092290de75eb602e1a9272449a564f316d004c3350bb2d3a1e25f044520509e97909691a90254225c2bf9b69d22425c79814eb222524cd9445dd3e50d1450224d1359c4e6019921
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 7 0x1ccc260082f173309802146208fa733c584c020e08fb7d39a30f1613008499411f4f273461f6f878b098053411e4e6454ca30fb7c3c584c021e08f2734ca3d187dbe1e2c26022869

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 6 0xe660042ac441f1ccc018a28a64e24910863e1d1ccc056207144e2491086401f0e8e6602b14c8245184b84e24910863e1d1ccc0562990092ba1849244218f87474b9980b85629944803111cea
  let c1 : ℕ := 0x8956740b9a45655039da57a7eaacd0564b5120a526a14510449a2a02b2c8c00773377d5317e5399cd9e4b431f832f509b6a83b587b99bb040ca45ca5dbeb53f90f509b74c651160ccd240c39222081fe6d02a0ef30b5eab0fe562ecde161823475131853e52c029bad0503c6eb47aab4e7060399aaa69c09e947c9e2f5ac867d8deb96f38d115f7884f07b4656d557a754480aa6a67a0681d7297242b2b7caa03bb0b917349e4780a8c18bbd7cbb194699b2599662387c865c02a06509bc56682b3c8c4140912b807c8e43c8d90930ab2eede24f88054b928a74551188df56d9a396f3a1109ad442b284449436b4eac3aa759104482ba084b41c6885c8d12783913115868a237439100a8065bce34621b18839189677b35f26391f49b7cb190acab0a59eeac20eaa151466b6550029ce72f24c3bcbc3ca90000b1eb1e9962db6899c2cbd47a5da4372a2c2141d6575d951670280e75662f9c1c5a656817a9030547272f51eaa3c1e4dd842099425b960bdd71c2166e5bf63d4c6570b4334481d30994b04d87bb6ba402a2434bf790a033b3e0972da130a56140d44c63d1156e892cb2ab662a13e27669e0f64341cdb5ab7d4c6319dc6741fbd92b28021a8c89fa0acbda27d5181cc78a08220bd8a758cc845951603b6ada63b60ccba058ee6862fdb60f8bc8ad0c074ba9c8d0fa2afd74833e6185fe2ad4f900b2bc7ef82cf4e24b237545d426d92c358a8bba737684be2b6b4e9113ee33da31516f5926330745d09634818e24f967399596202a03a2ce412ecb384d0a0869cd01801c3e4b8f72dd45a83b96f02ec91e7a8730a6c8b57b700fca20f5564033d187b7ccfed69cca59a00ecb39b6b4fc5
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x1ccc0085d0b856220f8e660144b856220f876743998051ae1589c441f1d0e6601d8a45cae16aac441f21f0b7cba1cce56fb015aa64e1d8cc
  let c2 : ℕ := 0x2e27c538e579f19512bff9999b37250de1b3d111bffe6cc6be41ca20ce25d1d503a6791d3226622840faf6bf23b3dbc48d4bc2c5a282d1d2b450f190e928451e29162f12be9d1539de2083318b1335043df3a4b9ae316c6e2285f6467927f16a98a10fd24d157ec24d1639874b5f0795c7eb4678912904aa0e0e4756a689bd51da15fb79f35c2a4083eb625404c523e8ea247cda4eb42e6bb49c4bfdbbd6925261ea4a010e25f69b00fcb7475e84e9181940e5728b615677dba44c8037a042e99a94f943b0b02e4cd1f3b44a4e4ae6c72e96264d44df4d9ddba1d2f2291811667ae874b5070042f65d2296f725ca01089fe3498526a10894da7059caf05faca3fe24898bbe3cc9416afc2414b4ca9b15fd942c689fdd056a26264d0762cf2111e23a6acfee0c7d39dd492d8b34441de830b300844ff141a260c3bb26fe35312c0948c4637fde6ba7e856a539ddd0395c8fdef592e96d17eb87a10e622d0afdc8ce3eb2342c1afac10ab92e85055f932920a6d873a15a93cea7dcce582936d17e847f1f91d9ec35a90eaa5082c09e57a75e60eb2aa8a783b22f8544254dea6c38a0c8bfb0952fce115a7dce3074a1fb18621f6d1b8781000d1648935f982e1c2160c1f70ae12ae4bab8b7792e8f1e8be752c41df26c296c1518604c002bc776781027541a74f6189f68dc320d69f72e4980687557f2808214fbb6e86453849e0fc8c074d30020d7b77ba7d722b0611e2030bc0145a2e1458ee1ca1397a84bc0b420b9280e02b09d2d09dc303341488a2caf84fed81353e112181094037991b56e1265ab77287753cf5881b6b01193d5b338398c4444bc8a13d342a5244602213811761a5054708cbe5a89e3917d484ff3a166361
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0xe6613004178b9984c010a08e678b098021b99110478b0980224c9ccd6823c584c0440cae6451d8d90478b5984c04418887
  let c3 : ℕ := 0x92f62c907a58ccdb94600eb0749953124bb7eba00b020c1309670641d5220fb360cd180f02734fa106a934a54bccd74d643016b801ba01e3a55852d22800e24744d72933893e59196542d6074bcbc9539790fb106bd40412a910f16032fa32d7990c2729418387cb1859a9256786761c0a90b0d250817b2aa84e3599f1075d2f3506a524ace06b95824553424c8335d481d63ec5c9747e194a9004aeafde4385a0312cc748b6c6eece8a865d06854a2650ba310892159798f55c1d5fbc958e1f2d012726c4cb54f6e9f20c7e159e3df45d4a98003a4dcfe63d74d16f2561a154398b3f151d24682c8fed373ae1cf319437c7ac42e3e460967319339c736c39f2617022c1ece32272a900731ebe7a2fba0aac41da027b883847a45e9b86dfa8f5d288fdf7d3ab746680fca546d22b4df23e11000a60db2832f06efeda9a263ae9e637e0646dd95a9ec5fa4a71d12069420c9eacaf8b13363b7881afa481b90b633bb6a649e43d7656a7725d0001f83daa044ee4c34a9006d3aef4dd1ecd684e4385a0328c3a687e222a17bc4150cac91c8cff40d8ddd9d150cba0b228ef73a03eb87a1d46470ae9068c6854a267941ca27960e84530e2ba7a2fe27e2d741f21d5f0b5c87ea4f258989418582a6785588a88fd68f94b555eb0454ca1b3881d7f3c9111c3a64551123e4e921936d17eeb4c075123aeb4892e34984e7f999813a5894698753e273ac83067ef3a58042d531f8f12a5a08e922116853d9f7a24dc4fa4f1efa84182cfc3c1cf1128c442e80c0255a539b81c47908a2cfdc4e5acbeac8fb193ac2a200b83a883196b0fd3094752cb04f8874911ae65da3
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2b1e4d601334f38cf926218a27b8b5268028d6228ff26dd9c727aeb36587bc141d10a7376d9b88e8945bad079eefc2e7c9b1e7dc28ff26e218a279f47f273930d0f3243278a1738ecf4f7cd9f7ed99e9ed1de1f4389ff89f7d16b27032551faf738fbc1f7cca29c49cd0d7ad0e89d783bbe766c853b3d3db0e5104b1559e9ea879f1e7f227f2ae2ec78605b03254388f9824e6972c6b617ff946fce2686184099c800c852d902a80c55402a4cf0b45f7ddc750c4d9bb6f40df42388e6024e6b4a1af7a309ab5c91c67af3aa716c1d8eeb805e9602e1fa5cdfbb2d00cc532892340e55b7b1228071240d4889f3a214acad91db2c55ed6c48c52ae971f9c5e405c11b5862fd5294eb49d9a04350e1649198e56f4f8b5a9b149f32e42599b6a8a6013c28ff2a691c9cfec704c768eb7eb7eb26f9d3e2d6a6aa053a338cd7b8db5ab2f6c3d7a7cce7bc65e005c824c095da85ee7c18b5083517505f3d0a218983c8d501ad56415a81bb13fce310627cd6ce217bc53944eba0630eb6280f230d62687b6ad86f4b5c5309bdb0d8935db59b1399508a92aa1236c4027809786910b0b58d17c22d0bd5aaaf476cd68a8efe2aa02d94d1101b10ac4ccf3b21a8aa342cf81d2c6c5e6968571db8c9320c4c9d8fdedc34d4f924006559d9474ab00092c77ab686d8bd269a9f9e950307156423ab0749d2c5a9c2baab5ae41ab3b360048b255f95cce5d26723e40f018a1d005602419a57a2b4313780a048f4f4aa445404d0ec20155f681339b478a13b190a66d40b8580380dda063e3f08545499f42198c0e93a58139a7d0835652a5396c141a815d633886ba1bb666f58526ae7e78273766af280f3e4c31566af280fa1748db18526bf86075719318cc15c742460
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 9 0x39984c0105e2e66fb098031411f4f278b99bec260146fa793c5ccd664411bec260188fa793c5ac888237d90c26014afa78b58e86c8237d90c260220a67d3c5ac742b11a08df6430980883618efa78b58ec7423411bec861301106c2b190fa78bb9ac863a0ea08df6932184c0441d8d8592b0c0ec

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 7 0x1ccc260082f173309802146208fa73349e2c260147278c45219047d39a62f1693098072c9e31047d3e1dce63fcc628f169309807441e4f18823e9f0e63f98e8b318a3c5dcd261300e884c9e31047d3e1cc7fa2cc628f17734984c03a18cea
  let c1 : ℕ := 0x6eefe1b2408556da8579ba768cdc0bd69d5942fa856215e6ff1ca710a131aeab5df0f92e5ae53f07c699cf8c0faebfe2b4de71187f763ae196d618eb653987b78cbe115e680a3b3d8aac1cd72f096a4850bf19bc76cd1c86b04e114d1ad4ba0c75bd39716293f0ec41b6a76ff1bb5619f1407043532132334e79553795715a980aaac6b907db2b2339cb645f3a8c03795717133cbfff59f96cd5f2efab67dfa36cc34c82aa9ae296b5ea666bc1649173ff63c3950065ac3146c42e5922a1dc253966602a500700e224bbc6a52e3d756c4d81ba9605dc626b6cacebbc605df766d8d313faa5258fb1a752c040bb8a24ed4f919c49d4540067ed4b69faeaa5c7e18d9b1c741d13f0a975acdb377bdc2357c775284bb16848038061906409408006f0ae4958cdee3ff5c9d7348cc957868999334bb0a3fc02d777bd575201826c06681c456103545ef500088a4529cf2e4c1225f919de41f7da8a541c0cc4c95d26cb0f008cd61746c9a71279e70108bd00ec640845cf3265201879358c1c6eab8b52758053910bc2ec81a04bd732dc8d178d40233b8301a2fee1ea89c6f94eb8488e3d85e9ebc784359ce04365402a9ebc92500a9c59b319a4ced146952e47bfb711d9059a2ef7aaea7c402c4c95015b20819116c8d56cae46281265b926957590947197ff85a9a7fbee15048092e0402d00a024ada173d1d812c24c8f240326b19ecdcf381b69009cc9ba77e8cf77d633e113d39785021dc1f7d3bf462ec009a72e4d83ef1e16425a6bdc9bcf26ab37ca7717ccc513d49a07a5daacfe376ac30ebc7584d4047a89adbf46b7f1bb56189a4c3c1dbcff108d5f342716e061dd009c9b210f4e912a726f10797039644b405ae355c5b13256727ba59c51efe71b063b8d58b53926c4515d1
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x733098020bc5ccdf61300627d3c5ccdf613006378b99aca67d37d84c0211e2e66b169f4df613014c42bc5ccd657be9bec260298b4433e5e2e66b321f4df613015ea62d14ef978ba5cce56b3e9bec86130172af53168c9
  let c2 : ℕ := 0x62dfe0eba8bbe2edc3f59a5f9bafa4611c1cd2c117befb198a2c8f2f31e22dbf3cc52c671de0fdcbc2c4b8b369c36aeeaaf887ab401647c02c95972a71c082d037e7653412e718c764c5dc032719e8134061c14bd062e550d43849c281b4033c062c1910035001b3d68b0f66006b684536a096101fbf4480a03bba89a5d0acde549de282d6ab742101b5a9c56da14261087631c183430ac02376b4ccb8ed62b3c21c181344019d96095b3902c8191ada6ab1b0071bb527caa1b388d35205c1054501d24c4394d414e5a54d6b69812f39eb195f962ce7e4eced4ca9db3b77cef2bb07d91e6110ee11036056065958e5538bca852800c8632a560e5267918b91cd759eef8a478a3ffc36068ad3d735c3fca75e49b06f8f77257cd3308f1c78749a0dba2b1e6e79fbadd6b6e03a5f6ef85be78614bea5b6a7ace7b1f7d215f9ce9db6a62f1e7ae2023a1f1cca189638e97963b9c7fe7bde4cf45805c18c9c4d0cb250415a5386cd8a1d52d0bad8157e20150306348738f52eb6eb9b701e63155846b0963286ce2b34a893ac9eb9bd234607742e24b2b504561016eb04612009a20f48367a80886138046b05af6a1b388ce6f99b9a3c1e24dbad6dc3783d31dc30589046165df8ae62d5413660d258437c35525a63ae6e3824d4ad5eb1cd56577d892a2cab8c314493251d91c3fc40a34c49de7f646782626f37b7aeb7b74d52387b96a58dff4c6f88ec1350492465524eaf7a8906ea63ec4d9eb09425a3b7c4966afc1db46a4b2387e0604700da8496498f9a0b891dc6ff8304a05d2eedfb52584a30b119bbbeccce8423e892a900daecd8b6a5246bd9cd8d8038ed41ddf3b370dce3076ecd314e6ed3b700f08b230c870209d9f4eee71cfd342dff3b480313810
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0xe6613004178b99bec2600c4fa793c5ccdf61300838c411f4f1733c9bec260149047d3c5cc9c8c3c9bec26014b1e823e9e2e68c3c9bec260270a6823e9e2e643190ad1e8c3c9bec260270e77d3c50c7c8f461e4df61301389a401588a
  let c3 : ℕ := 0x827e73504e8bc68459735a4d3734910e1d8d09a3cf4e9083223f839b42936a97733fdc08d28551036e964b3110ee1e2866aa3cf2736e7240444ca7583f66fd0a668419b6e1d9f400ee156e1da60026c1b930c2653958682582d15b9c44bdf7032814ae6b387a4995f01ef7f7294b851548e932e2ff330744b5b30aa7db1789decd8254cc0f7bd60bd85a8eac5f3f42ae894bec69a9d0732c98c93452847e1ca029b14b35a29b5f14a1e8b36476c6a20188b342382ac77d5d5b4367151fda1804d0b419a594f5d18858eed05846af58d02ca114ba4341a87134739e7cdc5b9b3fc02a779b88b6f8fb38a986f244d53ac345619ab67654e90b3aed06e559b741859952b3c57adb928de17740b4ba8da31c47b47a886b646a7365c8d7ac052402566dd06bd76eb936ad2627d1ac672ddb8accf695e26e4a9b75799ab9e2a521d2b280d74859121daf454fb05f9e4ba3db55c6c1f659abcf55f159623ec018632863a1fbbbe657e3b5e27de258f2493b3b39fb53ce612f5a192a748bfbba83aa0b8a218ea5b465042375316f8cdeb0775fa6101446c9076bd72820ccd3ccd3fb7a24fe32db7714caffe9892ccda8fbf951ae2b150370a651b9f2a35c1232ce35740a6dabc2e1ff2cd1e7ca1f1ffae27803fb6f6ff5d548c1f557496651c89fbbbe2c983281024da32c476fc497274d1aba224b5b6a6a76ef4580b1e65d1e24b731f6daf1e7b12b914c0bfd639e8bb76bd0ca432737ce7f0e3591b06445fa340371ff4c0b74583ad809519cc42680541d14d713c45e5604106aa696b717e9d3373125c1897a6f0c1534c50c7907aae90dbd376e2a9bf4da119cc510d8e2e383f53f41588036f122977b55c662e4f552470625f15c4fd27378d4a88c1e3205963a5b3
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xf1421bdf6dc9767618029224b1637cd5899e8f5cd9283b4af8988e1cc58b43c41b67b317eafab90692c8e1f4a20016ea3d7a2631626dc912f1ed987c014d649360e52b711f19cb1170a1864e697e6cfc4952401a94001b2af2527ac2097d222c6068575b85b6df83d08829dd63b9d796ae19b74aa0cb91420701bb41920e0cd054e57142208170a4ad7491fa94c970002d123065035f36e9927273bd2db9c8f9c53b01531e397b38a7a4c79b595c9703fb66afee68e1ec4ea92f7b92f08a0557a20cf00aba2ab1006b24caf832a6daeb858159c69ec193745794bdd2af2cdab8fc96d50f142fb352ab82009b5f064d7b326d8200b16fba25926a5268fecfa600080122716bd17f28f5c83d5d83a7057d55622c019af549329c9c12101697b3e0c6ebc7079b5bf031b8a6118350ecb02263223ebcc7e01dbbe57b959b276c39315b5be7a8bab328e65a88053be4607de14761d96b1e8725052ca8ed885700a76db5267e67918f07a89da2192d926abad07c0073f21152d9b78a993e3812ac1055800cd16ea10acd4a062b6a76f7524600a02199eb912e62860cafde11dafe3539389e6b59c46ebcb3189f6d98edfdbb0c45da4619087a779e185cf341fe55b9a993e53e5760c227b357fb2d4eddf1a110b9ec48f38770967713a1e84de60a344c5887aead2328097014f26c80a4c76b443b8019c8d218a836e6cae358315130867234b2f4ec294cbd49df54513360d4a1098dfe10bcc5826fb8d0c082f405e16f8996d9c795b48684d10c2b25c71d6e094323d71e471d994384d02103b779e44ab81247b8119b3010cd88dcc563279a6488142702445e46a0372efafa54609bd43d980cf0d1272c78fdc8fd18fc4d10786151cce7cad713651a090279e76c52b
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  decodeFrontier base 7 0x39984c0105e2ee7337d84c0209e2e66fad4ecee61300a37337d14883b1d0d8ee613016a86395ccdf4ca2910763a3b984c05aa18d873399beaf45220fe763a435dcc2602e56a99431d4da6c42dccdf45220fe763a435dcc2602e570b557a650c75369b0ed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let s1 : List SearchState := decodeFrontier base 5 0x733098020bc5ccdf613006286411f4f8793c5ccdf61300e38f43208fa793c5dce67c37d84c0412651e8a43208fa732b245187c3b9bec2602c108
  let c1 : ℕ := 0x2a0bb33dd25499c074c284e0ea02586d8a88da8ee2f4a1ea45ba9f9e65446c0ba82e1acc846e9d2ae29d0e8c28b5248b6416712214c6ff82b927641289065c56aa9356441940034917456425e658f7d7302182e0e9495e00282ee4e87c0751a828c2ba528952ac260423162ec95a8c02a23701b97ac05715b459c015037f66076f1204380ada24ae3dea8a7eb3a12813f3b0b04ed08ea74b16aa977b2479aa0598ce8737902e3eded974357b813c1a8b0580dc9320c6aba1183a2afb247bcab813d1283ed40b356d9cce4425d82fd76f85269bee8184203368e1e8cfe80a575021830544bc7fe13a5b398c4f8cbea211a639202eadb6b23b9d718ed7b6568250c61ade0cddab1431b16a9ab29801cde28bc0bd6154313b47a5c2748092a27c0a72148524148431b686b516cf50f6626a5078cd1833be16cf2aece114948eaa62844f25d1f9aca34d2da0cd5268063524604fab3cd2ce2acb960b60e0c0ea6160b73962e5e2dd6ca81d4318d683e765cc557340954f033409d338b80c1834aad2a8333cd8786abd723891daf40e05bb695d6f4086ac40c9527cc25d54533460eb905864b47abf54217b776cc87444a88d40d1d58f1f2172c9a1826cbcd2a04052a9e914719231afab68f55d0c16d6cc8445b5d8b99e5d1536a99f5b02075fc8ca81a04d2b62aa88d4c538326e6e93b5eb55325b76138002248d5ce5b94a90dac324b3d5b47aa19c2cfba6623f2c3b5e9ad31700e000892357b96f10524877e526d066a993c88a743a58d89478822cfb4c1b4677835c9930c9ad14900135539dc45ae201b92e86862826c50d99f681423982d356a5af6dd157c6c52b7126e1830c8f20df
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_4 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x39984c0105e2ee7337d84c0209e2e66f9d9dcc260106f17337d72ee61300ec423ede2e77337db6d57730980b93b1cafb72b7db71e7cbe1dcde6ab0980b9431d88b
  let c2 : ℕ := 0x13421b8d38e47b1b98ebb54be3984e47e89438f6e4f4e775c7ade3218d526860dabad4743c9f1d917f05a1dfaf3db3ae260ca380b16b8f1bfd9250ea95f6b77f28f15ec3e37f0a6988f22ebc2b9bcff1a24e45d96a93236c7429f1a5a36e0ffc71aa480ca65a0a3a1ff2fa3ae18af556697e6cfc28895e950d5f0a223ad2037e516775b728ec24fc1ffcbb3777379f104c93147441e0610802f6eb38154c357db73c68bc49a5b222a990f9b5f86df855f9566f3ec82e4ca7a00b33c4dddfbc6013d22c4cfdf5f0f52dfa7913cc170627de3dbe3c9f54b39fd25fff294ee25dafb59ff5341d52af7b4711f698c663df0dca3fd67fd107fe56652f7f97fecca7971f8c978f359fff97e9304084b31846c4f263ba05881354fcb4c4f989056f3e216f29127753eaeec015ab9f66560f4ad0d47bf5d129717ad8f9717ad4f8f3415edbc566ff123cde7cdfbe6dbcabeebdd3f6dcfe66252041459176f198655aea5d12efafffa96eb3d07ea20fcab2e897e9bc44994b459f7c8fca505857b1ca34cecf50c9ccc2557ece33e61ea1ea002324f661b40c3f10da06225465ebf7154e959b6a8c29815cb32f76b92daf0defb1accd6ab195269f96d7d2b54d999fbbc1e9a7e70afbb1e9458e3510aef66c5e97b50ac00182baef68d4e5e6b0547e2831107f1b3f599d2a7ed0532b0f55d8b92dca3479d7c87db92b95e7ca8451187ff6f1e0379d76f7faf0fb00f79d7844bffc79554b1e75f903d4b71da92c8e04315113ccf2269fa3b98791e07f74bce1e9115b9826a8caf5fc508b0827b92e441eec58e8f90fdef3ca4140219fe0e24a275d5fe0c71803aabb46a6c2010e02b69f3e571908658f336eac20e5c95353f808d756bc0d249a3a2e363a9f109e2dfa46d442302c09542942708f47171146cb79e2e763bde62c7db895b91be286646982cdde9ac31c4bc8ef21d1431d5c0bd54146147bced22f9ae5120b11c2
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x1ccc260082f177399bec260104f17337cecee613008378b95beb95aac1dcd569b098076319e2e56fad53a9977355a6c2602c0ec63bc5cadf5fad53aee6ab4d84c058264ec643c5beb54ebb9aad3613017eb04c9d889
  let c3 : ℕ := 0x1eda475d6348d8631a156cdbb7068f3f0b5f88fef8dcd7cb3da948d5e330efd7760095d446f32aedf0f27c7747be24ce15fa2f1c763ad0f7dedae8e4645d996a22ed8c9f2986c1655eccef7db9b9a262f58fd117759ac70dd11c8f0ac131771d4c9c5e77bfacc02417ee3ba98d509e17db934857297c5297b5059e72912788fe04d2d80bad65d8108b7aa0b05faedf4c7794ce9298d92dccc2f2aea0c685d43bf25a75165bbf474f483e8ac3de86e68d976948ebd6459e40c461f2ca64941c5a1c28e33dd599562bb711d5d1a9f6655497b2ed60bdd91aaf036c91c531fe755a30f91ba6428d5eaa997e1ecbb1aaf2378eed2b0de1ed9386c325cc58571bfe14c6b4db7a7ca38e47b25311d62cd223c87938cc7a1efd1efd762bd87f2e1b7cb7fd09c16d4e8d80bbe795f23eb5ff6f98d4c6345e885fcca19fcabb9e7c5614d294c6a58b224c723dc1d1b78691d56325eaf3e1e4f6087bfec88df5d0cca3ad68da30f80b1c8f636e6bffd78462bdb4ff99be9aeb618315fbfde62bb2068531e6a5cf394db2dcc308b21db27946fc5b7b0caa7dd315d9b246bf99f68c3e371e9cce8cc217994323cf1ba36391f6cb8d394b8658dbe9a855fb56beec94c7f99f68c3f0c1eb89e650c8f22ed2282fd3513086171c17b81308f213d4cbd65a155224e0a9b9aa5647d365c89203e37b7dd4f2e4a002e689cb6a87684bcb005728343fedb252dc01c150647863b9bb3c0110faf6e338b34a7948a61bc6fd97beee60f01035b246f0a184424718e8514b3cf26aa230e7066b827679c3631100ac393e150f905d5a00d24b40d6a6a932b24b59175dd17baca1c36fc2dfcd9f9bcf9bf78b2f8e5dd4b0a6375edeeb5ca4498fb80e43b8d759236e0ffe6882fd8e36481a6417fe644e6edc9e06ee0fca30a7c6d05f166189707eefbb05f946dc9e5bbe85df89bfc6e0ffe6c3e68bfa289106a5f1b1b7b9fffa9f373b278da0a3cdf1a4531ea
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xe83d79449426fab6dbaea10b529c5190d12d49d2a33a28862a388ac6e2cc74981cc2348cb7e215f23350dc859981896988cd3400a7cdb9ea104c7f8a670aec5be8eb53d0a8b98a408a9ddce89895048ec49ea1f539325a1a25bf39a711325ad5567984b58730c0fcbffcc90d61dc85d1cd39cdc7508da54bd9423b14489c111bccb4d05efcdbcb36c14d6902550f46b54ab3b5630c88d89cae8adb29425aefdf5581b1048288f55a188fcc9087112adad844e5016fb45326c859d2a76a5aea55f5abea00a920084436e3c6fe52c0136c84edb331c8fb8b36a254b0a282d11d9d0e5d86f57e64d8302b180423aa9a8ce2993105099cb96552c4a64b0212310ed9868ca5803a86f6edd10f1780ae560388d4924066445b3441616c6dca64db88e7bae9e6d8ced9f7b8dfa08cbd7f89a0d4125097b468bd1d8875214816faf8936e6f0f52b32bb2879963fc1334480a1185b804092ff6952244bff95bdbc2749e9ee223cf714232fffe9626a79144a14efafb63c64fa2185298c723dbddfbc4de262dfe8a6f7db354cb45c8b11d20b7fee329ee22e83c940531e4b721869571006f7a80b0ea9d27b87fb857963421e942ecf00532012685756f478e47027b18e8831451970a1dc518a17ba9577080a0381926677104650cda32ff44c1185204d0a523dd6f711ca16db7b8783d375084c8a1736c1bad9b5ac773a52bcb406ed2530086a23354748d8c9f8554734730ebc7ea5200a026472d35f0a61479e7b1ea4ffa44afede2e8f3f8f3d7382498379ed865332812b9eafe2255cf3ceb288057255c22e223f5dc39132492d5b69cdb1ad07a65fad4c348cfd41401018506fa4213bdf5b58dbca66d98ed658db6661507aeb1a355e857ca6ea1a53a3dfe4e272100
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_5 := by decide +kernel
  have h4 : P frontier_5 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_6 : List SearchState :=
  decodeFrontier base 5 0x733098020be9e2ee74399bec2601851e7d3c9e2ee7337dd0c2601c7047d3e1e4f177399bec88f3a184c049208fa78bb9d2e66fd1275278f3edd0c86130172ad53050ed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_6 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_5) : P frontier_6 := by
  let s1 : List SearchState := decodeFrontier base 8 0x733098020bc5dce66fb0980413c5ccdf5aa64ecee61300c378b99cadf69ad4ecee6130132723c5cadf6aad4ecee69b098099315e2e56fb6d6a7677355a6c260264c67dbc5bec35a9d9dcdb6ab4da4c2602fd6099329e2c35aa74ecfb7736daad36930980bf582994499369b0af
  let c1 : ℕ := 0xb65ba14bd4dd7230edfcb34a6192365ecf88df4147211abf856394a9e0dc1a7deb852f46ac421a13fce63b0cf91e7d4c41fea646abe0ebe95fe32ac5059f0428c0ae605b1753172511bd67fd5d094dd9c29b757147fb8727aa8c9c2717f7b748e38dab1b0faaa16dc58048c872b99212a335a66c43297985a1e385f80e33e385cd85a1f8dd32949fb5aaa855059f66424109b2661f468e97944b8e366ef42419766e6a10906a6471ee3e3fce7245d1a4e2b5bbf2fbf8e74750d004babc94f5388261dbd3240c1e8010623048aa48bb2c4feead22c5e6ab0cdf5748dfe1c41277beb0912489a0eb1a66d370a3fadaac717d4c92468594ae8f5a8d1b792836ab661b5f1b0f9affc467686745f696abb2bf61ae99ee91c8105a67f5a1df925b8d578606b38e32c746197da41e8d42b89df0a3e38989feeb6f4ffd636e147c607cea0dd2bf2eebb2567fda9943aa4712041531fe2374cbd33376d87bfac7118af46441f72432cb6d9fa30df474f05df88bfd6c3d1a6f4f684a67ec1ba648dc26fb72aed9328e158530f5311d6608b31ad0d94a46c1b2f43135fdbd3e01437251aee9dfb7d445d54cd7a43d8d6b0f0bd6f73ff2bf5aab849f83ff08900746c94e03d7a624315f2466bd3ad535fce13c1f929d849f4a701e6b4de9e01a6f850c2360db13ce6945f5d016481a11b969d8e70af06c313d78053f61192623fa3a7aa2f63538e492ad6aa9687dcdfda1c20a8192f2424fbea700f06c9d9e71a87c99caf42294011adfaeca4a329a3a61c03dfa9d9f097980c2809aba8cb92749f1ad4281b9ca1ebab2892016e9b931ac45817e0a96bde0daf87b1c8e14c6b2a194b479a461b020ba5805a9f4e519e42ac04d125ee71dfb92aaa46c586512ead05ee6fac374b009ca337640d0ab1641e8a3be086aa417ad942732240ecc33b2a904f82cea930ae521c94b66775849fc4
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_5 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0xe6613004178bb9ccdf613008278b99beb54c9d87cee61b0980723c5ccdf5aa6510863b3b986c2600f905
  let c2 : ℕ := 0xb8812dafae4b04b6b16384a14b1639134208d0f7e09b3325c0eca0b44e3a018cc1a95a266123f7c85f5856c47f36e158b2eca0d3f01b252c9546b16483f9edc3087259620862f6020dde3b67312deb650951c6c20bea8d80cfd06ba6a0c41517468127679927ab9296f5bbc6fad7332209787a8351794ba3c83261ae91ca4fe5592a8c6c9d9e64f035b04175054c4941df5c074ed1b94a320beed1587b3342a25a340985327fdb3e8cd0cd7c52d0f72b72de75915534683af7076cfe1a953e4ba6c6d7fbdaa5e138a7d0a3c70261eea3bdd04272552a7a41f4a5c867dd8c27e7245d0201eddb2a5d85a84a7ab65f075e01fcf88e1f886b27ac82e1ec41e922b97d09e8037092237be1ec6a8e9e907dd841d25d87bca36d850123bd4a9ebebe931d296bbc6f7e0ebc3d806e2cbbc6e06190dbbd1b9c7bf638cfb2cd72388d8e274455024e6eb2207a1efd72bb478e38c28f8db6c65c7e2c9012b90d1871415f10f571bcc23ff97842071a87030bc73476fde0bd4a9cb10b651eb2e573dfef30efb8ae6d6902cfff7be2f15edb0a6883e2f9e309fb4ff2dfbeb65eb95f08c297c1d7b2dfb778bd87a4b73575f19f75ccc888458e3a4ef3e37faae379fa6c60905736b48c1f123d71bd182d805738352a725795547699217bff9539dcf9b98dbcba6fd9183872beea28c438590a30a278e0fee05e1cae325f06f123d72be11826cc94f6f8b7065bfe5dbe8edf0a3ffac23bef15cdb1c4810566ef2e3f1046d81b361ec8f88b294d73f1640049135cdf11c7f95caf5c6ff176cc76fd75ff123f495f704a9538edfc8a38ed7a13329f04ac36488352f8ffceb1180615efb1c70184dfce6098656cbc3d7c7396e55483a2b9ad97ee7237f53fea663a51cb35e2365edba09a3c76808101c6c68d879deff1269b0cf31c723f898546821ac264c684304d24718d482b82189a218495c4b1a01fc00ba4b3aa68d8e360f39
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x733098020be9e2ee7337d84c0289e2ee7337dacfa61300a378bb9cee66fbe9acc260148f177399bed569ad5f4e973b6dacc2601cef177399bed569c11f4e973b6dacc2602d4c9
  let c3 : ℕ := 0x87d237bf7c58840f079eb3d2351273ab74c5f2c26960285001a758e76b40d38bcf570081c526581d459f9d6a026c737d183a9008768d09ba64b4f54b8d397285b7d2c91e36e3f5f494c4d0385dec608c2b32496e2092d3b331d92a3382a4c7327945df7b3c99372e4ee64b06d0551792a83667f84009d9613920837109aff7edcefe037b6728794e4a5a0174de55ee5d1d3b727bcabbda5e1e20a83517cccb1e8c996535a8fc7b30f99b94c32f86ef6b33bfdf1299a58e8cfd2e68234b3bb763cbd537d2b69fb933c9747ac67ee34245db93d2976663b5541951777ad7177893e82ef07e001b893f62f1dff0025af4eb5d37fcc012f509ec64b4e2cc222ef55fd6f4e1b7e16fe09b80bbe8e571d86d628e9e895c589d1ae4a5b091ef4fac6a7ee671ff953fc42731ca599e6b99fbc17708c333c943fd75ae5224d9d62660b6d1be0f23082f725b26113e115c4b619fe3987a3a718af79577a686eb5fd62ca5378d6d895199b3f7c8f104bc3d45a83a4764708094f25c86414c96b73def86e5d893ecc3ea5ae8f7e84e24fbe331c79e3ca56ff7e52c6ac364c64ea6e1a398d409e5975e61c49fdc5167ad975ded9c8141ff00373e26d98e204a578723d8d517ecf39b9645e84163541807f434f2411c9486a2eb3258b8a8b5079489330a37384de576caf43b4c8ba9488276e8becd458d0f262b2c70fcc3bf2912788de2d0901119af497b3ced64c2bad640668bb00f04a5337292da34b08a61334758f33c972143204c21e4e52e18c9c04c87a242f7cc5e0798f6547877089c3d2ccefaf979787b59778d1d3cc6780a5eac67a12115ad2300f04794b770c3bdbd87b59658f2912f107444aaef8330c34016211a22b0d46845457cce9bb255de67c1294cd7b72879c461588b0c186f876f4e432045794b737a622c87b00cc9c9669fc1f72588790c32630a5001bbd
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x61d5bad07eab70cb93d8134611609cd53a735897903dff72db984ca34c76f0930610ceca6f403409aaf8da8fb081a678eea0535773e3919ef1609da11d4e96108c5ac78a6a3af3a66aeeb72e0015d534b6633a10bd3c5d365604a68c7b7a356e594c0c4e87a42b67c0d5a81a283c8c0255a519da4b7caf6945c2db556efd21840fb814d5c8908a0f771f9c91d6746a9364313824bd9827af834e7d085c04446fbc7115e9d2e48eb85664d7afc1eac5e0d4b263374623d2fa229b2db3ffaacd5a250ac8684bee633a24d219d2be982b261347b3e840eb1984b3af109513eafa386ce8c7b1ca35c5ab461e38b5e957e182faac980835b8eb114691fe0eae2f513e473b628c3b087a4ed87612cefa2db2a4d146088494ac586146d81dcdadcad41c78e2b523ab6d39662d62aac1d60260032072388e1af9d655f04965474bf72950378adab31bf486e6f13bcd8d3b298a81b6951dbf9db7619426d1b936243970f45b7589a210acd4390784dac39bd2697313f746f559d00e670728ffb4760c9be766362b12273995783c81b7c9a0f1e0f126c1ea368f9dfc407c0e6f531895c6ad8f01c476f795946bed4d5bbf745f1da090d34c599f8353a87c8a0ec784636358acaa7d3a2883477a018d4f43cdd8ebf8b1e1d0d30919b99181cb2b66945bafba8756d592db7e4505bd887b593054e2d29d2a006e3330106c5ea80e422f95ea997ecb1e0ff96bed4083dde478b618e5106bc6fe2ea835a82b2f71913b7658705620cd262f6ee58e7348738b4bd4e6cc0482dc636b7375a5198dfb4a58fcb0744196ff5848f9ef3530b638f761b694c6ff582da56cae8921e2be21778dfc49cdd63ddfb26e661c43c1fbc588bb0cee2d77acb459fff4b1
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_6 := by decide +kernel
  have h4 : P frontier_6 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_7 : List SearchState :=
  decodeFrontier base 6 0x1ccc8613006173331849a431f190c0309ccc24d218f80e663218061b9984a64d218f8cc64300ee0e315ccc24d218f8763a33190c0531dc1c733990c7631159a8cc643014c883b9d0c23e18038ac

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_7 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_6) : P frontier_7 := by
  let s1 : List SearchState := decodeFrontier base 7 0xe661300417d3c5dce873395bec2601c51e863e9e2ee74399bed68c39584c0492451e863e9e4f1773a1ccdf8c395acc26028b1e863e9f0ee7337e451872b5984c039a3d0c823e9dce66f990b5228c3e1cad661301278f399be743248a30f872b5984c04ca1900762d0f0ad
  let c1 : ℕ := 0x365d2e2f13c12ad375562a3b945d470a1255ba304196b8b79736beb05d4f267a241c5508d74f4bcd4307151a84ac1a8760b288cba5ad42f7c3724ebbe4ee8d946a0760bfae850e1b2f338392a83074abbe9b71a206ca80c7277ff2383cf812814f71a84cd914463604d104636533733998dfb74eb9b7f6f13c07752c541b3dd18c8097c9e87be28278dc124750a82f952cc183f37c6e569084d12d5e8b65fd01940afb71edcb75c3c61daff6c7d96a4cdcbe0706280930604212a2e1210f2838fa24e12ceec5e09bb0214500b48e36d6790e4249835eba72df3b8126029684d1f45b745dc50b49e30c0d7dc544cdf1e5221e0256359b00d07261e32782b372a65fddacd09517218278235a1df41bb975d40135b762f010f1b4a04e02ccdb97a228ad6690fd18c59986b35403218478026ba98306ab22bc538a1998e3d7409ec4ab2945789225184f90e4cf8db9b60954094c3c4e5d58068103a319b21babd9932475298b90827197049182282b9fff2d7df4131cb855fd37ac86272e157c74bfe97a6919e24d4cbe8b71847f23a5e1080d1295798282a6215d10abf3ed7a451d9f7e79865a9e12cef227ae10b9cc649b46aaf451364736331313f315399e4513de9d23dcece659cb7a7dd442c8c331a2b5634dcc1485ee4c1ae11e2a27d9c13ff29cfa6a160efa5d66003b95f2278ba0838346d98a024f8ebefbb10986878f33a8a69065583115762f13190c3f19d0d64c6a9d6928810d6bf49325ce74d1d132991590e02b6842840483346e0b9e8b5b3ba2d6ce3ff183c3a5b278f5c2536c5e17274b61eb78a658a81ae268480e8c13012321d1e601f88b6b9c8ba81681087e235b7539
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_6 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0xe6643098030b99847c6430062863e9ccc264300f841c31ccd4611d0a1447d321807c0a18d187330a89207d3a198c860298f876280506c
  let c2 : ℕ := 0x181902c7f4c0a414d7f4aac778a78804027968f4134c5cb28d31c20cb90c3dfb9696375665137b0693c40d287216808eab13f8b438601135cb300ceada17212c581ead8e70535956b7e8adaa6255b20e02424fea00cc90ca8d452d8b0b649d9f1dce1078c8241f2c0a02d83c20d05bc1bf347738d2c0b648671e2f3deae80242d27bcf709d834b0300b7bf502ddb90504e238f1008a3c665b238b9bf286c8cf1627f1e8058124e14309a40a1bc0f9e2013287243c9fccbe29e24cc6f35fa80785ff3c1be32aed16931da2a3262ac1791ba16948d1b63f0b37278e4f0a57498f1ce8168bf9e7bfbdb933ed5d24dbc7dc5fdc97b9e74197606d6d0b6edc170d6e5a6946bd9eb504169ecc5b43673282f913d8037159cfe4d9c0bb8e52ef00535ba41590ab4b9616ceb8ace7e00b8bfadf0d2089818360f4a1886d61814adcc3f867aaff5fae4b52d7b37b800c136879ef4f634803867d028d11a41164004f9feb432ad735a50c5e6eec67c8226a345ae2da86a52470808bd135dbac16570a345a86904402d240e98e57adc74dc33d6741193852272670c69009107a6670c0dceffa5f3866b30dba1080118f77c56fa1e5616e1defd1bb35fd7bdc7e787005ca1a92312d8c3af4de6836f4d571724c0543fc56555b5327124d2f028e380b3bd82a55970b96c065cdd6b04b96e72d16bc1d3c05a56c826c0668dc165078cce0bc368f8cc4ffa0dabcbc6f7d5a75de3716a64e3b5fac9e8deffe215aaaabb3ceb65e53bdf18b4b5531d1a378480bfcde11a177e97b7fd6b6884940e155d94930ef8d0850fc1d6330967471766f0cd26d094d4478685adf9cd677352bc41e4c59010ead5b426978a11e778648dbd4a70c48eb98b6a1505f169247c0d64e6c01394
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 10 0x1ccc861300617330934863e321805139984ac4d1f190c0431471e77399849a3e32180ac43188ee73309449a3e47990c056218c573359849a8f32180ac51218867e399849a8f35990c0562890c43b9984b94d479f8d66430158a243200897330934468f3f1acc8602e558a2432008a7324a3cfc6b32180b9562891086401184c
  let c3 : ℕ := 0x1127ad7d9c62c67fc05300868cc7c89a5d49b4fcd7770089a4464b808ad14fb55dc8208cea42331f042af50ad2061ae9aa1e24cc4a869a5620b027ac9a03f0a64f1e822991c8b63397d15316b51531c78b25100511330ab1391408b43566b2dd57bed6feda3443c0ce685a8b61621d94ee6fec383ecddcf39bb3cc336648feb6b8dc931de3ede8f9cc578ff384fb55718e7a916878dff606dc091f6e34c4455e12b4304506df73ff79beb17d145c18068ebee857ddb9418db21b0235ea831b7052186b67735b22f85303af410c1da1eac2b5b0569b336019b62f0b04f29b0b128d30b43c6ffd72f568ce8229530d71b903b64fffa3475568744ce86b6768a28118c00deccb94623d797028b382ecd8d824115328f1941af55a328ce27b68604d4568a10bd8406d20822db3f23389a3eea65b0bee90a8382d0b6228678d22fb20814840352e2d6f4ad9347b56d30d356d37605b0d6d401e9884156d3481e3208c02324820434c265ad84df4eaa4bcb5b185891bbe250245a1c861791b42c21f5aeaa4ba862d676316c488383ffdd910308b6fd1ad142e2b46957731f0a184476e6102ead5a0090f404444acd3ab690812100045a6e124e7e6bba1964aadadff77e80a70f89a475789a4dc07054e1325e911995a5292b48abac08b93abbc4c027804a85a987795ad8a52d002e42bc2863aa8c975248205c2861115a2834c031d56f0ba4755200348338522f668ad45d1384d2228568d3d6864780b1caeeadcf69000d887323f66ebee82b7094d28a83bbc1bf8a56ead82657ae836e57af04f901523401fb023a5e841d0e0cacc31a3f6dce8ead7ae46377f68e5b1f2b77d568d073621a924c061c20b8e9fe6b44f190484f79ee10f1
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2ade5b82c628c289836153e7c15027e707fd9b6fa743bc2794b8cf4a398b60819eb381281663abf0dd1665ac58e8012dca0d0bee6fee8ac19d4ade9520cb883a43c439fa6a0e003776cdd227960e850ad2551951435bb98c12114437e8c0d19ad19eaa582a652d11d7e8c061d72d0c55c71e2accf91dfd146a302d631913325baa6690ac7d45b312c30d0e938de6933785f143a6628fb3d57219cf4a3c3939a60189fcc82d5dd7316ecb7464ce68357d0ddcb7148a68abfeda568c333a96580e06782f10d316fa8b5c10cdf6d5f030cf0de39990505b8325daf762d7318d7b6ec14ddab3187d6b3457c0b353605ba8c3596a15062da96e85bea2d0e661e0513d6758670cbf8c2cdd1cb9060a15aa4803a8d0c08bb7ec9abadc50d7895664add55b8a5487b748a1005a534c5bd1efc018a70cdd1cbfaa8f72a8d8bba4994d4f2feb5dc3103dcd7290873157cd8b4cf16db1cb75cb4f9feb52d0c7382ccae7b515f69145ea962e4d6faf51517aba96e41b716426f408c3b89e171165e41b7860793cae7e1f3b5904e9696c5be59d64692414351978022e1378d5036904294179ac1b8f7ad75688d78ea1567ade8f91d8d9b3e4f919e3062f51563886d51877752c77fccf9a340412810b4aa1cea831e324a2f0045cbcd33d7540d9904619d8b6601275f37ad123e40a39f8156445e832f580486ef21d14c41f0f128fab8d6343f8204851478236698c3048cfa0d640a8b20bc348411ba61292c276f187f1542ac479c61fc4f7da86b201070f0a33a1ade5fd21bf68ab9040ab239a6de64118f8baeaa4316399eac78ce5d1946925919fb45825068c4278163060c7ad8dc822cc231aa13062ae39aca4
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_7 := by decide +kernel
  have h4 : P frontier_7 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_8 : List SearchState :=
  decodeFrontier base 8 0x1f0e66a32184c0285ccd4643090cf860144e66a34990c27c3010c51b99acd464309f0d260218a47332184b97c359a4c04310af27332184f86b34980b94310d187332184f879359a4c05ca18879948a30f879359a4c05cac14c9a431902d

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_8 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_7) : P frontier_8 := by
  let s1 : List SearchState := decodeFrontier base 6 0x399a8c861300817d39990c26a3008273321849a7d3518041b2184bf4da49f4d460268a46f35990c24da49f4d4602fd3462bc9913a95451f4de6a32d80bf4d1884b
  let c1 : ℕ := 0x1a507401e47c3685c84b4079cf4919c15589f39870d1e8c7e6c5cf59306f98f3148d022f49c98c9149df86ed4abd505a5ac42325a0202dfc2974893d86d4e11e72e75e8a39c5c315d155fbfd1673ff862975601460ea6ad2a72ebf08a3b69897463291265cd38479ebd145f5e26f0cfb4cd17e837b6377636921d55524498da37793124a4415047b6e186332419820c4f9a0a5d27a5c548618c6994a88d07d2c36d78bd03f4c9ee18c4829d19c519fd0a89af338628e613975146d4f8b236bb6f8513e913bde1bb661b3a7d1b3968085b6a64815d1c54c01da560bdeb2b14e875c5cd5ade6941371609d799f30a4228387f0c50c4637b7b0fe2dae809050af39f2d304cafe96899717d4b45d27e5ed671075c121a5756c17554b6984e6099c147cf89d65c5f19bba06771a089b037daa43f03ee561d9a5e2316a281d8a6635d754cb836df37f7407b0c4344d026d2e268857af028e7338ad2aa2899d1440e635caedfea052bb7aeb77162b3d5a5d6293e3f72cc41ab0ad89c232f92bd3d75b9a2d0cd3f8ef32015e493600755bb0052acab0c3f994257541bb1934f5976a6de55d3a1e17de4dd652922d26cb38f59d72096667439671621a84f725f4962a6589d65cdb14dafb942c34f09ad0efe5d8822ca6f5985f73061820b10b253b0e08c31c65612e5bf6874e0126f7e765b168b395d1d32c720afb30c28c6667b0626787acebd45590258d19b97128a27afc240923ba4f9d5596336843089923c812f0f8954c9f99a1796ec929780c3272048d7dff6c2baa0d951534bc1032c15684d8b1e39107ce98e0f63652a31ab8e0f3c7e8d201a74391b70af37f7cb7ece3870b1a9996a795758cffa1d7bfdee0fd1787e5ba674162ca14455e5ab075a5f900e11969c
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_7 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x7335190c260102fa7332184d460104e66b32184b84d3e9a8c030dccd66129934927d35180b8311e4e66b3093492313e9a8c05c298e579399acc24d248e8fa6a30170a6311cd1479399acc2493e9a8c05c298e86231de4d66124a28fa6a30170a63a18888
  let c2 : ℕ := 0xde06055abbd40024befd23bf61bb5a862cdd003674d596a4c451565b6ded02597314c80112e93fd19bd8198bc4c2b32dbd3ccdb336075cd99c2b94f25a6182f57ed4a06facdaad2cd6df41454ce5c04a48ad26dbf58c0e7ad4c902b16d060e713f27e7214f82a106713b9c79c5e7bf69627a792dd465d41dfe5c5f6715b63087448f99c77b699c457c3316ff4616a739c58b19b4a74aabeb4286ebed8550754d71532a1f2432b9735c389c2a4eef296653e7d225d4d70fe691f4520498d7070add2700af928c70aa38aa73fa0ea4ac08a284aab4157b2618ab8beafc2d028995b51a0aa6b950edb29201c2c68db8036555a1d9ad796b1ba4c6dd43056e019e99c778d315c96feaa20e893c976ccfbfb8d1a2a8dae2c3a3c4812c6daf173a4f1b7b87155b257aa8c32b8abd69c38a10ce1f44789088e154e568daf541a05d99c27c48b20da6edff0f06f3542441a5d34917e1af1720f61b5b5df7eb5e2ffabd5f8633485f7f84e5d1b13aff6ca6d0cda70e8f7de9228e6cb7e6cf893da9b24bb18c9d545514375246697144ebde93e5061d62b698046afa7960e9727c7411353ad41ca694124199192e4900db4876d1c5ed68db706dad8d696bdb05f6494abe38a9bace26fc37ff1bf8f2988b236a72eb228e18d414e6258aba2600e9a3030a127341d4c771a5fa1877791faa4a56cf8a5cb4c9410c525146b49e8794538402236cc8917540580f43fb5047d128b68a4fb941d906a45e2593dc31db7d686b7b2213e131769cecce18c0a32a581d98db18d4c84d220f9064dfa7c8940e5a72ba56192d07c46ae189f413d24740504629494f859641b6c0f908ed2b7361e6ecfb4cc6fba2aae0e4d8f2f9caaa8e31f9f58fd1a73327e97c789b06052f4790c9d6479000549141
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0xe66a32184c0205f4e66932184d4601450c7d3b9ccc861351a4c030e3d0c7d39990c2441d1dcd469301048f3e9ccc861299107c3b3b9a8d2601d1258f3e9ccc8612210c7c3b3b9a8d260298e89339990c25c220f8767737da8d2602990c743a1ccc2441f0ec5a7737da8d2602e14c863a192e661220f8767737da8d2602e14c863a168aa
  let c3 : ℕ := 0x2d6d4325007a7fb200c4fb82bab59c0b03ffb1540de04af41f769e986375754e3ecd5fdf52653a9c0fbdc9111a3fa33284f15065ee69ded1f7b934da0e060c4f8c5e5b8df8eaca5be436f4f92101401e1a4028dbd8704018f01f036b0b3aecd69d9c3cb47d2a381b7699a4b820bd101edb2cd06472b6bf88a2568d228b4a99d6c88238c3345d2a6eb0b13ae8982ca244b376b9d21b25dc30caf96aa2a845e196c3003a9a0bc64a6a933174c2fbda0434f7e95d969a30766f1e3b802193a93afeaa2a8642878ee64992e2866ecdf2af8803142b581303275b34fdf6b87c00ac01b00a1a6f25035931a6bbd8a58c6193af82265acd944848ea5c83b4310df462376fb0691940021a44bda352213ab268b54d36934f7a28b51a02af510d3b1d55f7b1dce54e33e844c0e90530359b0b540ac5b5d8348ca844db4840fbfb766a0276f6100b4fb6e02278b5a66d189f8dd7981fd83c4ec384a4b89204cc4901d62d2de13b26eceb1bb4a93ed8631b5131a38ccd1c38a1b7ed8835e7b0747d227fb0936d310627c341ab243ab9d8348ca7cb4faaa892b41d27a9ae872e5452a69ca92fd43a7472a9afefaa4ea61da72a957803442722468a62a25a240a4048aa452189f7f3b0d4d6541dfa547c13db63f1610edec4ddfab67a47247e15427595ba629b9e774c967aae4ebfa9876ee443fcab3f08a62b2ba14e5d630181d22cc7e480a847c769a5db2659122053b4881d381b6d2453d17ae660edd29492e11231f842fbfc274fd743d6f05fb6c0e8f0da4974da03b6ca0f17d1952afbbb9153e7deafce5f4b5696ee64233a0dd7c8a7aaf6cfe83b92f121acfc87cd83d241a01c56aded4a195fb5ca5a
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xe4809d7026c9d2f2169d2028c2ee126a78c9fc08b8951810e02b69bb0c40a42a06eeec9b742ef2d1be088fe8a1a0cbcd5fd748964ea206b18c42d3eda18d50c5ae093ac1c0feaca6ed1aeeb400265b6fb23095c00bb88024ef2bed5e2fb8993c80acc2d06b8d7c0093aa4a42fee5aa88f1258b6ebbac2e281138d193acedc7def9b1719e5fa272a41454f330a520f27737d11e4093a60cd5f4a24f228ec9fea4e0be1d274cb5176468137cd8b16ed37ad4849f0a95a76952bd7749c953b2c098c66980400595118059fdb02740979551fa677bafe8822c45dcf7a06bfa5571093f94db32354bda09995cbbd1348795ce2424f717eeebe816e31bb2e8a570fa0b294c10d8adfa90bfa5ede5347e48000624dacf632cad9338832d79bf220ca01228e23cee6da5043a49565617ec9862ae0a9b5ece977585c5226516b50c6797891eca96f470070679256261d4ca963d6a0c7a0ab8004a648c7d8abe51d9c2d860f0ae9799a3ff8a43d435a7f2fe2c1c65f84e825b785c57f91ad3b0fe35aeed96dcb04f5a4912d743587926a94d155678eeb4da0fa48e299a310447d4e3e5d4e955861b53b1e3999122a4c33702f8c68ec32a253238804ed05aa53fd06cc312754d5255380f95df83a0e3fcf58a5a9384b20dbc48e22af83a2aa94f5991c9057a1250c469891f45030710f686c23a391250a044f95d9131673a8dbc885ee140aed0a236fea4af822642aa70349c30e173278ff2ecf1442649b83214d4741226cdbcc7ba653a24ad1432d0401f197a5442b401bcf4b6003494113e14401b624a089f070fabad57a2a3f7441163b48b11543e6453975607e6476bbd40203e5452491644537939755c4bb3f75f4dd571
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_8 := by decide +kernel
  have h4 : P frontier_8 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_9 : List SearchState :=
  decodeFrontier base 5 0x823e1ccd4643098060be1e4e66a32184b02b411d2c049208f879399acd464309610474b012456415f0f27335198c8581b208e96b30124802b20ef879399a8cc642c208e96b301248036158e8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_9 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_8) : P frontier_9 := by
  let s1 : List SearchState := decodeFrontier base 6 0xf87335190c260142e66a32184867c300a277399bcd66a34990c27c3318086411ccde6b351a4c861289f0ee663010c82b99acd469308e8f87733180a24318cdf6b3094c642847e3cf87733180a245218ec7439968cd
  let c1 : ℕ := 0x1b6dea9cca0572a6b0a6393f590856544680cb0dcb45fed546b466d92f45e32fe262f16ea9efafe7bfc502cbc9626691a655170ec9f43794b1f04c0086a1411813c3b852f45f08c2116446b294543bbe04eb816f0795325d063424187adda610adb8099b269f14e46912f5090909e6a288d2144140669c983c40b0bae97d27accf1ab13b7895bf53204280f70229c88981aeb30671893b7b150b0c10e02b694a6448ebb08cdedea0e15d71942148af42abdbb992e384754408225dace11b11e15e3994d5f2b1107ae36e32aa44d664ca7264bb605d22d4abeba5ca0a504421817e0c2c6187314b2a77a3a68930bc64c49dd4223e9588fce98edd48b172dc531c16343ee4a5852ea3013c0789384b1985e9ab2911d38c9d218cb29e2426134f842b6e0260ac9dee8b09197a0058bba81a04ed2617dfff3497f04e9a7404e78e8097a3a026eb05a300352b5df4cdc9bb91fd26472f5d9174d1a22675dde8d48a3883c51b044de8e04fbb81063c64fe04ee51ab9c2447ace3d47673a0a5758eb9646fdd9847ae228acf7883a0ed3bb546464ae69e29a7133f0cd9c79b96a4404bc3075ff0e4a1987556d25a88d916a4e8cb100914984b5c28a6baa713256d3b46781f2216a3e746e477000c185b40ca685af8c9f1d1991ee7c3b1cc33c7793632ffec9537c4b53226519389a7c5daafe29df8e68d30cd94e39664884cb23849c0034490ca84af85739088d51eb22a88b39634f2b6f1cb31cf469866c9e1232073caab2a3749c6c92a784893b44619ac9ca892b5c85b8c9d3ea37027974e158beea7322051caf28c75c0d72c478904d3e04c1a9cbedf1aa2a4812ac2c1880a3003f20dbc52d51563a4e6a40999650e11eb6281a0db4d2c51
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_8 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x3e1ccd4643098050b99acd46430934867c300e27335190c25826924867c3598081b99a8c8612e5609a433e1acc049208e66a3318486403e1acc05cae1247410190867c359a4cc602e570923a1688c3e1a0802e
  let c2 : ℕ := 0x50e241a7840a5200d029e387c9cb8873414809b4b38adab528de8e60c595f0a1028357d618e4e6e33836fa1686305784c128b9b474adbb108f09031c4b6f13d24ddec7ca5bf988e1f2c04aaa239745c85b1825a640686adb0883764572785f4aadbed781c64eea92d0ee23a4ddcc71050c2f93c432d61e041fdb19622e22c3719d8865b163c44d2800090340830b55331500fa245bbb185a89b9a95a862395dad6f352b00636080884277be08f5513d30b1cc6e29ed45a7c36c2f5a72aa847695b79630b51323ba2b42c417e58602c3b32c9a0e6402d63476458e5c95b0161c8c5b95f14ba52c2c87122e7420e8ea9df905ef0c6c8223aab0cb0451d4173cea8f2291279dc033442284208f50c38161349ebf8d12d4c154549ff5f6fd084256d0bf28881fc25cc55e85ca450859038a12330395c89ba1d409d430b2f624ac99a6d63cc14c6fed6ab67ab904b7603d51cac316c6a82255aed6b79a5800d301a88e5e05b19b9684939b9ba6eb0b4bf8b443922934f93bba5d1724891471e13f44e1fc20e8eb75e83ad0b6677d04158a617f0e5993920322934f93b8fcfac6155905ef70d102ab8dc9ed0e041ac09a6c2e279f13ac5c61d444cdaa739c58614f008bcc4a8828006011b4481ac6b39ad1498db7e219bfba0b6ae2675c2de03d62e5004457772079c82dc16d1c295c16d1ce6183e419ec7314a38b9a4095f6e599ca8c81962da01c4e9b32598835fa7964ed11a42894810b0b9166490e43865b611dd3519856f015b421334ba11d20aab2c31411350842d8ce560d4d3332476709fe6fd0b45cd1924686825ab96a910f1ca2dbd17f9b335390911309999a1093bb9cf
  have e2 : runPacked dictionary 7 8 8 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x1047c399a8c861300c17c3c9ccd465b218504601c4f87335196c8612e208f2601c6f87335196c25cc11e4c05c188f87335196c23a411e4c05cae0c57c399a8d265b0841047930172b83a140e7
  let c3 : ℕ := 0x1a1ea30a51a3d9b459a93b1cb500864afc48d1d809d16570e5c03569aa7e9dc88a1cf45f3a8b11191c2b909ffa5fa14916339b7cddfa3ec61f40022ee461793f22b8246670cc3a18888d1d1bbac19177222adb4d580f07b51ede3837f6d3252179531c32cfb4529b5ccc28b5d0196c98f2d4309313232c7456a3220661eee71c11724507918539f8411876b59a161afddb7c1b2833e8d24994e6a8f4bd1048be560027b9aa241876a5d1c4a5dc6cb1ef44f601a39f4ea59a800610e529175c19aea544cfca50f8243f2943e0c2a237a90f80158441ba499432b929f3f0142c30334e2640bc3e528675860c777e5797185009bd34ca0874d06c66e8e84663c4551589400641859cffc1132228394a566f720a1395d28f9d015c6117c86c2161c94740159b90da3b5492a4321db73befaa337131ae8830fd6422450b93df3e03c1b4282230a4ac9a086a343ad30b1447e1a0e90dd13e89b51956c2713288045440e5a8b4f3cca5817486f7aef286875c316633b5b6e0812659228dd094299a50181132ea81b6132861fe05ca1d6ed342326460e1e22d6ea328ec7a98cb34ca0963fe2b0f0a405c1a056a74d07f48b4e30b5137108a40e10ea44b888e2b518c2d44cc4c9b50956fa5e2d6941ba70f63d188f4a54448ecbe2b14a96d6acdaf091d659700159719f387478ec6f7dba4ecfde4e1e11d3eed6c2650ae30264bbe48b07036d22345a7d47e470d2053db39d3c5287af69e0e12354809ca4e6e33cd2f0c6585217befb478e38eea7211b1cd63336b43c5682c38f3029247828f1c0d02005a06235c82a703909e922ad0d377b1f29663670f92f378387ca50fdcf3f33af296d2447c414b6dbe10434def
  have e3 : runPacked dictionary 7 8 8 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x96ec5c1905070435d25e1236504d245d7ab6c135d72bedf06120142033428108b04e01106e9c2c8db8305a6dc45a18f629d0c01705dd5273e80250c3232e0334ec859551da58158940e4034d707ea2d8272c6160c144f59d59180349ae50ad3bb1ee4d14274f5042c4012e340024e5551f0154010cae461c5652577bf0bea8cf7331ae8830ba41142028e26482bf800e30245b28de9cb02ba7d4c6ba328830c13a121626497b8256a51796c6046694814e56f40911f5915d090cafde01df5b03220f7d7a69b1fb67071b7a2c8b7ddefe1b24b18dc8b104616859cae99008a212b7c00ba3ae4c5c121bf0b3412dcc2d710260686fc234e8d54455ba6274d05585048a0d4689b3d254e387c865117a1b83da64ede290c4ccaa745d8d2032cd830598069a1067e6cea198dddee911339b7128f5c323c99cdbb2d50f0dbbc4f152dc6d9be37296e2300140225033d8c35ad187650669588e522cf163756ac2f327605048b5f2c4b0c22293b362804489ca4247b2336276e1a691b5c728b0c8c2170106a8f7d1d3646c3563653a9e58c0107f6c65b5ade8ff8089fb765625848f9d36454636281afe0d4f0a994c630185c9f9e21e322e413afc58c57ec32e4b2d608a1133be162b4654756003939e7db042058106958e1197c8f19b71b111567c4ea89e31cc77f8d1e8426f3920d13b0b4c8a5eca11fc1c94c8dc8f108b566bd1f52a43d776c6cf18f6059e581a1e0d6a9703949539223d7964d84e6d7e959037e6e536e36137b77fe7dabd26736973523a4f307ca72e70ae134a4781149f9e1297519248b3c641869a55d9e0a79f5197ff686722b630e305ae5dcae61a5004dc79b68666bcb21461
  have e4 : runPacked dictionary 7 8 8 512 c4 s3 = frontier_9 := by decide +kernel
  have h4 : P frontier_9 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_10 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_10 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_9) : P frontier_10 := by
  let s1 : List SearchState := decodeFrontier base 5 0x411f0f27335190c2601c3047c399a8cc64309607479301228c411f0e66a33190c2583f1e4c03a249047c399acc8612c230fc79300e872c11f0e66430973187e3c9acc03a158c7
  let c1 : ℕ := 0x90761a10246eed46504141fc0878200c247cab34234d3409e03503094079531f6d1ea8f49a7dc24cbfd7df1aa3ffce8ba6efb550770a2b453b05a793e7c2d9f45a7ac8e0c580a38bd22e82604f74adc5a85a80823e0ed9eb216ad77edb457acedbc2616d2260bdb22a8e38baf486a4806e7d58670e1c1b8485ac8c980de9280c046f2e0847ebb41c703e404f01a85a776cd3508890a7e06107c526e92a17a2aa7070b4492386c532e913ece9ece0e532e907f749c2290e4ed425dcde57c95fa09e30ba68c232f60d270f92856b6b472c9051c3e620b67d0c4fbe5f3bc69cb67df51ff6a7848728428b41c3233c175e904ceac5a3a55b7e8d6cfb8e17a4d740541defdad6470f483eeca1bd16596b4bf281b156338c4de3ec1de9283b85b48d011e540609ae2e69d01db73ee27f8f778a03997fa02a38e2e8706a11d8328d2c8c05f62ecfa4a3c764748c61a899adbe1d405323ec261d8aac8c9dc8a20d1831f6fe165014565e5f84dc90f7a05efb2d77cbb58c75987ec64fd2f69206a3cb90ea4a18f0a191ea5314ece247de6b6d6809335283b93bce682c80615c97c16a8e3c3b0a6462ee90461327704823ad80168225d04a3a86cc77f3070ba3c481a9e0c330344d988fa58e3d7964d087d48ec098920ddb4f70840189f0324a188d4c0830e0fcd4219449925c4847f79a8424c7d28b1662dadd5d03076aec3b5db9bdffb4233984caed1960455245b6699603b50e064d220e2ab0248c2d8521321792507c928d43a90c886e50e5c86f625c8633f36f472c3743403c9bd1c89961bf0b0d65241c137749784804d94f63deafe907da162c79b54a558839458b82de8cb1c2f7486dc487fb8a06905a18a46232b7b12c959dc9a194724ecff270799373ee0f18274df29a8a
  have e1 : runPacked dictionary 7 8 8 512 c1 frontier_9 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let c2 : ℕ := 0x5a8768c256c314da2016a041db910eae6aa9f3e9c5fecced184c955cb40b50614ac80210886196f54144207552c7a821144d9e8e4e8c6e2030c7a4d88188fb1e930876b189347bb08dad40184873d2c4051e8c349009d0ed519c068786e608556f6a26cc80a76081e2e3b6631ebcb26505b47525a794e808660d822f5fa39ae6501d7116d9ed59a41a7c641ddeb0f5f9ef334f2da21aa8551f05b50a189303c098ccd1b08452233c6418f49a3b998ca86d6041c328687d8348cbccc91567d2f79ca054ebccc910b56d9c7aedd62841d8ea69b43ac752b0d749a80061a6421a1da7608450eb18ec19469140c20a08c528613c431759048010313e4a7202830f6053369c3e42cf92a8e30e1464478a23
  have e2 : runPacked dictionary 7 8 8 231 c2 s1 = frontier_10 := by decide +kernel
  have h2 : P frontier_10 := preserve_packed_eq P keep e2 h1
  exact h2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem replay (P : List SearchState → Prop) (root : P (seedInitial base decisions))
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
  exact p10
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (25662 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true)
    (color0 : w 192 = true) : False :=
  board_of_seeded_replay no3 hit19 first last 25662 base support (by decide +kernel)
    decisions (by
      intro t ht
      simp only [decisions, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl
      · exact ⟨by decide, color0⟩) replay

end Board25662

end Green14W319R3H3

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H3_R1.H2 := by
  intro w hw color192
  rcases hw with ⟨first, last, support, no3, hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192
