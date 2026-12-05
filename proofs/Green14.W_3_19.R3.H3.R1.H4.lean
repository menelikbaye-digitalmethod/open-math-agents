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
  0x6d31d48e9672778438a0bfca21df957d167dbe0dea711b7bcb829ac4c61b8573658d4cf13c3c2cde64c9abc84a159b0eab7fc882799bd1e6bd32e326714b8a088e98e6f137d44ad19c70438415d4,
  0xc49184b8c9354831084f8a90600f6f02379d374322176b7c531a90ba7fcbdc204e202d48d0824ce176eeb128a4b17b123f750dcc6d8246a63cdaeaec1d34e023b658328bf86cba0e1f70937b03b8,
  0x1e0627267471d3303d35e307301da574942260a2520db20ec5a8dfeefaf76547f8e5ae596542175976ef23c6cc14681d7243e9bb3cc98c075c1f9e153d6f8e1227a43893f8d98969a22d2b8cdc4a,
  0xe5d7896806701b4074f7e94ad63f21c0e381f15b37171948c8a3a1990377189a906b7590b82fa17371e2e873201e50c0b8f50907839878b20e325d41e08eaa6e0e0dee78e73c76e0d23f0e6e4b6,
  0x7b1bc856b2243e20f08e14c5ce28f8c705d988e5a4abe938a7732df07ee9591db6dd27091b462d0eaabd11c83289b14249eee884272efc6bbd3388523cc5456269e1bf03771932270c278c9fe26b,
  0x37b877b82f5e09b93d656f07aa33a16809dc26ddefe262e5f0c2786b27d6b8aec51695e0640263e32f0f780fbe7dcb480e3cd1bf8353cd53b23c8186717782360086a41916f4b202d6140f867731,
  0x79f326d90278bdebc831c1ca254251d24dd467c25f8dc442c1d2b9e471e388ce1631adb117c84241f1e789b35ee79eb3299768483bd9c18c504f923388a83a3bf5df9c705c8ccc3644ae28ed273a,
  0x86442d9b48c9d5b22c6140a9f547b23390647832350d105a9b88a3ec271bc0cae5c62d1948e8c642a123471c31e84db39d40c9d544b1d089c4316110eebb13d34c86e2c1137a8c3437171b1210be,
  0xba9d28e91932884433cd89eb7050c2824f0a7653929998c0446912f89137c34757bebd91e2e9e84d9a0d8f2a72636d96609ea39a10686bf857c05de6b881938c6b41a1dc0ebe4c71ea0b738334b5,
  0xaeb51ea8f11ef85c3819be4ddc6282d4146ea1b4f9a7613989b94832380f2e71224188384161bfe1fef2f74db92b9fc261ea0de65ce2dd94489a932197709cc4c025992a48f84741cb8e40664250,
  0xa54cc923e0f7f706329d8ec9cf3ab1720a264ed269123874437519808c8371c63e29dcde91f2158e146fa0bcf3463aacb13788ec459a1c8e465b42be132874831217c091f915c51de2e232e775f8,
  0x1198898383c8ce24f0b6e97732a55d1f24031dd7a8b87d9aac775b7a9693fc9084801c4cdfc6072f616c869e272dc058223e31de787b3156feb634f5a2c115072f3088bc03ee1e40ed0750369b82,
  0x19e06fb74b741aed526a1990cb8343c15c7ce3b65d2d4d39c88a4341ea0eba71032b17d0b0c4d325a91cc7a02c612c07e835bc67baa5829e54f2778f32bd6f2af051f28e13c073f37b163099e37b,
  0x7ad33f99d4cd8658a955484a1a45d22a8f1e771385182cbb049123e8f707b43841aa8b485941dde2cd7aa9651e783f41b1f26f737a238b19f6b51599abb91d28c739b19a8c9c5a229294208f63ee,
  0x3c71e18e484701ef0df86ac30a13507c0357c96dbc57da6c10d18653c19bf8da7675b1e18deb2b4689f1cede74a38c984cbb658e26d928c9204611b10d5c5c823d11e7273905b94a4cd20a400f92,
  0x4e6a2810f47a239c1978ca663b31b9794b0450225012587363921b48d1863e2bc122887436fc92e44f1df77372ea3bc215eecf606fd2e7d706b244fb27c93d8997489233d17889842620e0f7e7ab,
  0x5c4ac6d4ca9af4d3a67111a8303a617b4bb25b62bd13b096e44d1c38d6461a2be12b89183ce1c7de7eea6e914bf9994c763811bd849c19a0c6f897b5bcadc56e226e036d99aec47504281d3f69e2,
  0xd28638312187e37eec6e6b36a8ddc289f0cf817abb2c18c8c4958cac414949d045a1eb0f427683761b4c9f04dc25a12b08ae37f1be8dd06b026c11a08c0415b9fb9ecdc66972167a2bc0d99aca8,
  0x85bc2d60e4f917b6bd21e08f006ea32518a2c4e625ad054249df470a25cf767a93849928c626142f214e4a184c925112645a01c2]

private def base : ℕ := 0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
private def decisions : List (ℕ × Bool) := [(192, false), (162, false)]
private def frontier_0 : List SearchState := seedInitial base decisions

private def frontier_1 : List SearchState :=
  decodeFrontier base 6 0x602b144303014486560c2c05127114ac431050e6f301448a562710c51c3980a245189bcac4e218a48bc39808a18415bcac532710c6c31184a24f230d0ad

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 9 0x30158a218180a2432b0616028914ac430c4f860289588a430c734903f180a27c2b11486292411e873f180a29a3e1588a4318b3290439f8c0514d23cf8562290c63481f8c05c29944769a4ca3cf877331588a43118ea903f180a6511da69328f3e1dcd6662e1588a43118cc
  let c1 : ℕ := 0x1104385beed94021b2c73575396aa0512cf884b1006922e632b145dd4b6e5044a1220fd17a0f0500c6b9c32e3d465306b223106ba3d03a35ac82ca16fb8fbf8e8f6bdb7401114862254cde3a0ec5d6e6bdc144104784cbac5d3d7b1eddcf9fe3efa35345106451c69e875766c82c5d223970978fa392e5076a91f87153a5b5f30db7233b07123adb4738fb873bc3bc418f310fbbc37cb7a6979dad465a9ecf981d40a3408d70c1d13b796f0f80e3900f93e2e5076a9e82c44b3d7b1a9b9346e5d96f1ce745d5074aae1294d8d9529750c4eef17e4b80a38e16a6e5213bc41d1fb10bbc1a2cbaf6d305bc58ec50baf381d2a1d7a2c5ec1d1a4527e96ea16f4b80992f008de17d50ce57e51d5152cca13855889e6368b5a408e5cd92cb2f39190c166d319c173bb19ec9510706e3903b073312f909f68b2637d09bb37b3b9740d00747ec92d00ad312f30ef253cf3b7bdab44b52b1e7f98ef405d6b5911dcc5f2d8ed61d02ebcede13be8c2b037991d744b2f6534696ef07ec518ef40ed33b05319bdab037508ae513b9db7461968d9239e53b5911f6ac239962f0f59db64476463bd0824676ffdc5cc618d5841d16e5e63b469bd5834484c11a87ec69bd580c4527c14e68eb9b9e6b6f77a8902303500de59a3ec6e442cf07cdbd9a371568f79b0dbd23b2ebaaf6e6d9066f0e5de2d3d9b17b6d6d0d4ea906545dc1ec5edb51a022264854994857bc416f208c3ec516f62ac78006961d5433009eb040450160f58ab12b975d1653b466ec0342160ed123385ed0043310b76468a802bb450b38f554dd91a2cb3b4094b358386e8c4d1a6645430edc1558bad6afa294e5dceaf44acedf0584236dbc0b3b4f50a8ab797b154d616ec68a80008f52c026d218ef0780908eb1273fc508e95d2622efeb212a242e027
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x180ac510c0c0512195830b01448a56218628c3f1f0e860289588a43186fc7c3a190b051461f4cc562290c633a171449a461f4cc642b114861d0104b
  let c2 : ℕ := 0xa80068b0195834bc12442c14e49586a64b38a334f469ce488108918925bd0e6f339aa7e8e70cf9fd3000333f8cc11645b978bf178cc19222e6682394084910bbc1aaa4110e5a9b9394494f6b94df954000688ab090b9d23e3e493982d3e4f884c883f45b9433084158bce5c02ddace4b091f34991b042cf34022e54b40d58b72411640b5c3393e5c910b7cd2240b411dae6c0b95f02dc25d396734b0d1c6456c6290ca1866e562d00068193c29b06649006eb042216431b928460b0b96218635dec3d585e83583453dcfb30af4d9759370afc6450cf56f4111e0204411e5913581433d5912c022ea840131ed0c4d1e83ac82034218db478b5874508fc8f8980a808c868b0719c3863f449138591e33044911e1436e6979c48d8259635ceb8a12248888d300219ed5831273b5156229b92462b8aad4f3958046041411646b8a122244693000b2d5556d4da19842d0bfcb8ebd50785f0c44dae4d4fd2850ccc868b08933b025882915ac6f73dbc047e5e8b6546078c49d15a85b92227579f07328618c89222c2e14331273d44afa196b5315b5804ecfeb26f4314332a535616d7a069bc786718ec2705ee317bd445dc23384a510b3e5a8b86a316e77173556c395645ef149f148f226f0117a3149f825a36f5b964ba37a19506638692232b2e396bd035581186b583d5d171bca4befee010cd1046390a25408db0c791b3bc7643955b6a413b07ecf1113e871ba03e8534717a441abb0e799dd1135346839abb64b6d5611a411e81a11cfb847e1c89a34b0b9e1a4422d02386a58cad91c0c8e15162110b0f478550ad9d4b43955babb7752d285bedc113b27873b0706b1043939798e12c6e56042f36e7ac110ac3964a23047aed31bd756e4f2d940
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x602b144303014486560c2c05127114ac431050e6028914ac4e2188351228ea6c315361cde562710c6318150a2451d4d84da6c39bcac4e218c66218152a2451d4d94d8737972ac4e218c662268c08b
  let c3 : ℕ := 0x159dae3239d1b57977b489a8ad5d966ffa0b2d94dcdc7b60b43b80bda3c6b8e4700b14120042d7444186961e8eb29bc771ae3100408419238c05b82b17369bb8bf4bac545a7b5f3033517b6eb15161d6b6bcbf9ae32da6d9ecb91fb33355770b1db61bd93cfc8ed4430bb134591201b5269b8cb8257cdfcdb133367b5e33e302ca8663ae80e173d48ed025b2e60da370b1223d086f63e419f23b5a0098cac505d46e42ec6d13459473287cb26d05627c85961b2e31c49ce5ef420a300a3ade910432d98dde26e52f0e186dbda53de618c4d114f6c502cb9dcd1738e258e50f76fccdb99037ebe6bcfb6612a253d403b5f33ed8ddd004a5a38ed406447c4e4300f3f4697cfcf9cff93e9f79133134c09bbfe29ed7156702f1527b05fdbbe539017e54f83ef5b347b26ef58394bcbdb863134453f10f92cb9dc1a5b9a256edc8e2ddc5009e1d5971f9bbd5f9cfb6a4f8c7ec4a89c4065c8e5a38ed4dbc4e47b6772365bdbb134c0c8e90be3af60f12fd02995175acf31f016cd1ee80e3afb6e0cbc9bbc4ed911c115f3118f3d6b1bc06ba64453f91f9c4bf6a77ce52f294e18c4d114f8ebac3c9bce502f7136ced06658ed4dbc41a505137a6c69414ed4e128e864c8f450cfcc3468fe6ff0ef341710d2752d089b6e5f9c48e6a760e0bfe2078333ea0fa0ac72c82f66ea9d877ed10e894760ec482cd11e8a621500cfcf1251228edf777f783e0ac72f60f717d13bce0ef9d71bd6bbebebe1ad4a3cf17c0b64cf75a36a0587e1d78d19a6888645ce0af60c72c5df87c126a058fa1acf11eb99304578c82c4994ef8cf1a621711205cc72e0aeeef096037e6a95622afbc7e51d516a9065b5785f85472c9982b1cbdc5f454f543516a28951411aa7022361bc62df56e8b6f545724722313640c488ec16c54d93eb08e5ce2cb5135150588da16a63d7a1dcb5bb07bce790cf69ef8ef5ce5eb1d1932
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xbb2cff785fac352dc3220f613e003bd53185c4d2c91005cdf065334b2cb3727524c6fc7b5c451158e6b0e8ad5d7ca6d69218f42efebb59ff76b5a346672c415a50d3f6992e35a600eb0e26f8ef2ec5d0c8e2f525a78ee26ee128e8acfd76b105cd645d15226b34b46467777fc186026e09102ec9e84a3027798e67af689001b90332e62d6cb946422024231450dfe3998bf5a38e2faf31f4eda369d8b4410e621153d13be0ad9244f02c653f1ad49b95690b89b2203b8e43cf218b490fd06c586d8036c49aee7dcb9dc5bbfc33000b37ff19b8b510c48305d14826cb222f4ca797b9eb6cb52198f629737ffa2b14ae9fb2508e7ac1ac410d27173f2cff2d1f8147ae00c952b63ac099c322a75a4d55c38033a362df222f4ca73a3042336e600fc14a58edeabc7b62dfa7688d68f70d4baef5ce8acdaff3d9cb3fd4a0a155d38e5905cd8c41fb3da7643b1c80368db67ac63800802d1b805b3d8a5c41ebb417f65b36bf4ca76cb233dddf923a460ad13be36e396e7a1c9458f5526e63112f6864c6f785f2db0b490b2e530552734f11482b0e448594c24168c4010205b913a42f104ccfa1058e47dbb14197f5689b417f6e55986c3ae8ede36e3985cff9b832f0ba7857fdbb90803218f3f68aeb0c4ae381691607ac32e3b2b86c7699de588df296a7a108d94d10f6ec52b0ddb7058b9024682de0f0c174fd52764d52e318ef61b89bcbb433ff9b442fef34a3ca3b538e2f525a568cfdc7bdbbe829ba2b233ac35a465fc8a2d38076e409860ade0f8e7eccb7fcc4fc8cce8e999017efb86e4dbbc0e8be46a63af13fcee5d49483ec9b9c77c10ff3338e2f5267b57312965a32d5fc6b29b5a4ed2e390171a2f4a39c3c1b8441089c5a5f705b5d3edb8c6a353023af50e3c4dca730fd8fdf25631b7b4b0c80db8c2ee60ded28588f90654bd889aa2dba816384f3e812ca4ece1988d097ff2d96d58c6c4189b61bebb5286104b8d67fc9ac2ef1afa0db93b62d2282
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 5 0x30158a218180a2432b06166301449c452b10c514f9f0a55154264cc5624d0c6c271113e57a954550a44c9f0cc5624d0c6c270148b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 10 0x602b144303014486560c2cc60289388a56218a260289388a2d331588628ea0c05127114cc562950c5a29664c0512711550662b14a862d14d227c301449c4554264cc562950c5a31e451e8c301449c4554264f8662b14a862d1d1348c3f190c0512711550994823cf8662b14a862d215348c3f180a24e228e950994823cf86632158a5431690b
  let c1 : ℕ := 0x1bd3da75178cf32df928afe45fe338237e4db1dbd83b2e023c6f8cf79cf69d48032913e7e4ef51732c86de2cb1450a5e340d4de2a43b823cfb583404760ee21b214710a94a528d4e1a74408f3bb34848d6ca86b5db546b32cf89cf6bd494566ef6c54099ac24a61cb2abc005f96a700743cdc4cedd3c4511a9937fbab3c49452a36f13810d4c08e64cf1af41ad4512b857b049e2e387c0191524365d416e11ace4b1a90ab8d367d77934051121bc203a5e76c6a2ef148a86b5dec44b41a52447a04b4a02e30eb9de4b1a9384b171ae51d0f35c630f3ee21ac58851b2214caf951ca3e99145bbb56a35717d9ad38d1d94527b676a454fe6e11fd153e0add0c71fdba7c90cfac1ddfb5c4337fe0ebb3ff2e1931bb46b93eb1c7f5c6b947451c4cf1cb45df24b85b8ed17043b785fdfba643cbdf9c03f9411794fada91445ce3ae0aea9c2550df95143ef5cd647f3ec1947615264c8e4d5d42d1670c6b89bc4a3709aa780d4945125f199b11d2474730f712c3b44196e3c4565c6f6f7173528c3cbeb92e6a5104b485ce0af6892f2a97e6e18e380744b09a36a9e0352543a345edb11d141538eb264f8c2d1670a371092d12c33a35c44b4b60d751535d390549e63e419f21030b3644768b105b9073134a1224f15282b5a44d8db5a333b0e63978456dd9786712e744f90654a819e3b86e38e6b50b30c5a7804d33bcc3520bba2b68b2c3ae5cb30ed56c3067ccfa30292dd31fea8091054833781965366ed3836b3b0f9066c9423b6660c5236e39f5b0ccfa9b727b64d025a0b17a30cc0f231389b7b4b0c398577203cc372e0446e3805b97b58ba37ae01d415898a3de3c7680ab1144304d025cbdb78f59ebc7409e8eb5fc779050251cc9cc09c00ec80c2ee36fda3942ff222703b3f64d6e33d5ed5f3473024410cd22230a820e57
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x180ac510c0c0512195830b3180a24e229588628980a551228b4cc56218d852301448a2d13998ac52a18d852cfa1ca22d4c998ac52a18d84e21e310e514fa64cc562950c6c270d10e51269253e9946198ac52a18d862309388b
  let c2 : ℕ := 0xe0f2e824e33613254506904428190e3d428e3a14ed2a23fe4f10b5c8fcb0cc7513495165e38bb0e2cf240256909ec8c690442895e85e14ed2c8c222bfe20583941a075752412b1a48670d647ebd3ca3789211eb43b5834088683a76c9e0d4d1d767c537dc121cc4e19bbd433c3ed28f8ab6f0950bc3aa6e17346975127a748529944500012d331d74c644029949f92a12bc148e87ae5852b5b0450bfc116e774fd8168c2998b2e6d455d440c1d40243c42d4ca7903af1fa6b04578dc050c1a9da35847af823c136835d5453c76af0111470521a2aaa7e145266d9bcccb600459b42d050dd188885807809623acb0241103c7560014331a322cda3e30aee26ca654811e29c50d6061891bb0e9ad852c886e69e76c9cc40d50df9244534188b8594532afb389d5bde8b009a7762c44825b6a15340046a220f8fadf8df91e566e61f90c01736a9ac20b12aa51120ba621571a6b133c44825bd05c528c7d0d27d00ce75537e5950c770e39a9847f82ff0c003d86f10efa2a913482f096d4115c5012222b945aa689ae046a9c08748ee4125b6ae4ffc87362ad30f1975c3410148581bcfc885f32d28dcd514b195feb620a14578ca01d4941b0c97d4a96c06c4a991ad279bda1a66b88a83ea2594d28d48c8510cc9ce76df95658b50481d2737e676d21141ace77573653114810856f59ac6b11209925b3ebbbb2e4f123f03836fb2b4036037e3d5bc4a370947652d12dc9a97e59ae2aebd763dc480fe0db8dc8f9fe9a216eeba05763125148ae019646aa8c6dd8e9af32e211a52ae8461579b9364116da6dbb5b41401941a44b677982c9f049d2880065069b6ed9de075c33f94ef8ca25dbd5178f3d211a5155cef06b652addb353f8ec1cb8eedb14607ebde4a3295592a
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x602b144303014486560c2cc60289388a56218a28737980a55122998ac49a18d862cfa1cc051229bccc5624d0c6c29a30c05122a7cde662b126863610ec05124914629f461bccc5624d0c6c2a1cccb51249153e8f461bccc5624d0c6c31154e651249153e8f461bccc65ab12686361888b
  let c3 : ℕ := 0x6a6e0f52ccab5226b7c43689945a495909fa455cc50499a308a9cfdfa400c9711a2c347d9bad5543490833e18fd805c1c67d8fdcc73da0393448f5ec0ad2a236a143c64ecdd1c64d1ac68b52286185a982ed61b952a3dfde69a58ca2c496968bb6073f27fb6d4b8ca6d6916555d94f312b846652da308ae1745616943df443a62ebc64e1eddc18c316e6dbdd50707190e322ac221fa4070732c2e4e1671efa0d86f196e431585269b38075c4c73ccc3c00f6af41365d54c66d3d56b0ab6cda36d45ec4a53c95540bf97192db35378317b124ecb3226e42ecb0d8b960d1ec35a5d8ad2565d12134c868db1d86ea2fa17640557489576bbab85cfa0390b2560db66238a3f621271e4830a8252444a186bc0e3f268b166f0114d97257420800e8f3e28d48a1860c658fbefc9a2c59212748e71e0c5b53d71922256d2498e37c6569db77d08223bb65d3bc720f116045e8c861fc86886e992232286322e3cc41cfc859b6162c7847de0be02e362bc067c813c960c1136c784bf0b172f784f20c78a4849d20c958222b7c386efa038a3522861814de17cf9223defc1bca4887fc859cab6c94f2528a3556f02dd94f9623664e3c4584d3d7d8782a0adb814af0110a613046387f31046387fd10b67525570e86de10e94c33643613a61a09bc67b170c95a1bac20c7f2e3336c784bf0b0b45869f34a29483256088acc8e88f08a2bd55337ff286182d7442cc8abcf1a61e32e4a3f2161a28b41478c1ccb8da2c4d1646800791e9404528c837f83bcde8e3dbd39054231e1360949b61a7a2f0f12565ce51a8edd440febb0744d854c75d603a523891614af1b0694f5b058c038191a2544888536911b65614af05302990ed89254f170362a521ad266c8da360b4590ed89254f11270424f36d7eeb52
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x5c325783a01dcdbac43ed71145483b511a17b22e336c30e4ebc43a50190fb5c791be1512c81a414002ad0168485c18011520c562f138d4d01b04b3c883edb1482dda16384b1a230db0115243bf337c3cb063796c8f8c3989254f116874510454a29254f52c6c7c25438125383cad1c8d711a2c705556eb3f588ce01d98693d7b02888f2d5e85550643879da3bc0a38124ed2a23fe549de73d4141d6043b579775b1b62369f01d9ed483ec547cf91c531e91abb3c70583330af43bcf5e50fbb2121441d793b662ac995c4fd673cf50251f1551eb582f389eb6c312ba24493b49c3e2d71cfbcc6f17c32b42ae1ae29a2121a735c6f31cfe2b12a45c6cf6bd4ae2e203ed712c0b61d86efa03cc42aca63c4edcf89c7c7e1bbda6e80ee2e80d715261680e4ed1ce999db0a52ef83b68370123c84f2fb0f29c674ed10f6fb6d1ffc66e6ed9a9e30d1d5d2fcc43ee202adf0496088683b27154b40a37d6cbda6c3eca37d6cbe8e9d4d783a45c21bbef1264c73cf8e208ec5244e80ef185cfa650cc4904add003ec4a99bab4b35a568c66dc1402c220d774b3627b4da993b59ff443a60fb700745a9b683159ff14c73c7941c4851c0a3cf003da2488f4b12b712cf320bb5aefaeaf9833f41d4430fb866aeed9dea65b0d0349e0d6bbc3ec509983b1223b71b844fe46f963784f8e47379f221ff207319bff36d42ad5adad86ef357f0ee85d8b9d629dbc68ae3218d158521e300a658522625c2e0006a99f2582231a322c21879834cb722a7223620a8205b17721e4e453cd1003974fa3fd8c6d0ab4052132b7060a44d82d2416151f7cb66a70038336b7310fb1b630db004db2d8a5d490ed496106fd13cb063796c90ef4ed08ed9406a65d0fb3c608dbed484b3c3ec6140b677b8ac521d32c754b5ad003eec978c48513e419f20fbde6453cb078d713d56329b0bda3003ac2c
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 7 0x30158a2181a4c0512195840b0980a2692b062903a180b05134984ac28e40fc7430144d2612c158524c5d0c057a891f3e7e34984b05611cc798c61d0c057a8a7cfc6930960ac4791cc8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 7 0x180ac510c0c0512195830cfa6acc60289388a32189bcdb61ab12686360c1289f4d598c051271146428119bcdb61ab126863618860a4cfa6acc60289388a321409ede6db0d5893431b0c446182953e9ab3180a24ea71146d321409ade6db0d5893431b0c44f230c18b9f331809c3f9b4c8de6db0d589d49a3d0c7c36188a24f230c0ef
  let c1 : ℕ := 0x192f0e57ceb576f5a72d4cb7a854ad0bbcfde3bfc321bf31b2f0f192f2e3dab4cb7f5b0c5daf74fc594f3f77650c5b9345636ae643fd6d854374cd5af2cdb5dcbbb34f328b32b9b440f52bd44ef9d321daee9d0400b221a32103c74090a828ca540944302418c31525876024ed0d773f77ae1f26bb4f3bb3de5b59d41089d8093b42bb2f1de2d3902440ba54ed0e30c4107ef7a8940077790513bd3bde585ac451136b1416643e50d4871d232d3bec30c6501085120749ced9793002d32cac6d9151fb0baeafa455ad08eb1661447197b8034732e54860f70ef9fe2ceda5466fa04adc310412d2c0de55490d2e953b77a894055328bca77831f8b5b3990fc8b7a790cd1021344a59a0093b41ef4cd617e3e44676acd1e436f4f6f9fe400b28b3229440f6ad49880866d60f519a2f69b6b7436ad54c31db5fedb558352a671120105391bf210ef4ee00f84e08d8dfcb5cb6d4c2bcc03e92dcd12d35a386ef75385cf6c5e18b57cdd4e405de97e3465c8cd12f0fa41f300fdeac4eedcccf4e2d03314705f3465ad84505ac56160b1ac452683b76dc9b774485299606dbba3a66405ed9125b6ee8e194354b136d14ca96063125622d24b312f6d5f8e80f68de544b63bde3b790b00b4cdb5226a549b059dd706890344ed0265ed5ce9928b32c45297bfc4395cfd61b645f2945326c280b51c876d901794c452046876024ed9157e3ba676d8b70af78113b2802fd1723585f2d55283beab94c4db5adc63803249033300b9017a649ac694b75b557cd4d12649a55ad2e5f32ac3ce9566864093b512e2dda3e4b522c026a54840d12cb8c68eda562da6751487f69b8fb6b5dd9452c4a25b0f6d4e0412d2a232808bf31016da222f5234486f7982c9f049d2883daf3f6d5a63d46ab1416f01114a66221779d6d80f14431a44736e715c7a33122d2
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x180ac510c0d2602890cac20584c05134958313a180a2693095831b01449a4922910e8693095862331808a30141f8e869309589a401fcd85a2891cac
  let c2 : ℕ := 0x3290c41cc8abf9d59bf75c6c35dcb2bd3cd39843f354ce3a9c1cd618a08415ed0eeb2f06c21eee792824b560dba73635eede5fc174b51c4c2a2db0b49309f341cd6eee8e160c0dce29263356189913b7128b2a4c6210ee203ea8f35718625621ee0c3345adf51c10cabb4adee62b1c10854a2157ffedd4cad62b1c6e2624a83e16b4a241a40521806a830ad64fe28101c8ed434470cd18482bef34fb12b58ac703222adb04eec2070cd103e6e2fb0c62be4c2a105646835ddf4d8ac70332849f7412c86c28ef9267f326b34b664e94fbf3511f19a0bf19d62b1c3c3573886f34a2b772d143e6916b46472a0cd4a3f6c1ab7153ebb5994934fbf360bd3b11c2810c03ec4715ae205afbdec472150c1448acee09882808101c8e7cba0aa824da6f3dfb0362148449d2b2d49a52b74deed16d612d5eb264a3c34eb036b812ecceb1bcc5ae694eba84a7c0aba6c6a36e56e01abf97e369583adeed16d60a1187bac1ab5cacbfffbbe57c24144f930abdd7c820aa8da247c60b2db399cf4aec6eab21da22031c088fb78828ab6c1e75dcd9afe8e90ba3cd128073364ced84d3ed96f56db8fac41ba9033e93962be42bd54fad9d4c00f74492488264a040d9723f93e017358ba42f08824abdd12499282d60810e49eadf1f75cac99d4b345f0928821c6c0d6750af354e500d2ec98dcfce55b234f3883174a2cc82048e36e9210cdc8336690421be29031397d499f0d2d916ea2628c489613758d158627c868c840f1d803760251828a107376024ed22af9633f5b5bb30bb82160704f2b2b21472bb2d5f0cdfe0b6cb86346bfbdc8e80db9fc31a615b528bd45b5c7b6b41088d5379f5a50ec9af6d0e5700b2d5f8e4721bf629f5a72ee9da2bd2b2f0f0955fbd69
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x602b1443034980a2432b0816130144d2560c5207430144d2612b0837dbc9d0e76028a40d2612b0c48fba1cedf6028a8f2085bc9a4c257ab0c8
  let c3 : ℕ := 0xbcbaf34eb255bce64cfbd0a4dc74be09ec5feff11dbe04a2b5bccf8d1ebf93bde4c4fdfb18847af14e95bce097c0746cf484f1c7fec6097937a5d0c76e101ceec31ec4c0c74bdc5e45f494723c66e4eec0fc74bfd120fec94a6b5f2f18deccf9bccad82636cee5f9ac4b5de4ec91dba731d2f827d8d9eca4dffede9bab3b32ef0c5e870152b45081deea159b0a21ee395d58432a158645db33e2b824b9cc6e2c4fdfcac74bc60c15dc5608281002825dec80e91b8e583bca4770098c8b9882b7892aa0c09240cceb1414150616b2b6a29b68dccacc15dcca448f42cc9be5afba483ff84b33441deea860cb9dcd2c072690492e69a20491c824f0d284977bc5073397336abcacce5cd0deccfd1a5e782469054a29fcaed0f7328508ec14dded0541bf40f472b37ca79bbb86b3e2445bbf57b3293b7cb5fbdc533f148f71520fdc8c48de98d48cf82498cbf8f95293764866c94eb4141585776c464d58c8713390f28c1a91301ad40f8b72d4ae64d7ec02d138ffe11893dd3d74dee5ef79e21a728c9166c15dccab5bb261923bfc6dee16c2145b6b3063a5994fb03420cac14335c33f524fbd0c4e42bcd204a5ab06616ed087e1617e150db3293e2b24936880da87a26396052e083d25dec15d25dec21dcac0816bad6c8c212b4a09c047621a3b3e88533ffb382795dcca142b6d6c1af81512609e5464c82b819def9528b1c62b0afe88f758c5cc8f0acf68cac8c86c0842ad057e086c10cd4a3f347bf710fc4b20b70415f36b5bf6c1ed3b5bf941bf08a1d057956c53ef12bfcd6317323cb86ade7770758407634152e044421615533f21b1a69849f75acfcd91bfdb2e7e132043a46e263828e75325f8211623c38c286922573e224dcaa84485083b8595327a88533ff779514483db26448de75c734928bb535bd39e749204e751dec1afa9cfdd
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x63b1f624defdebec5d3a30843ce54f3cccb8913f1b2449f3366eff3684efb88d3d9a58ef5ec3ce9cd143fd129e7323fc59bd10f3e553aefd3e7f1447634c910a79cf6c85d284642cad4c9754462d5aff19bb41b3448135e05a6e0359ed2e69c558daa67b1dbe07c621687cfc58d3db866ed209a664edecbffd2996c809b496b3254317ee05035a95db5bbf57b16b8a402486d7c0f3e56d13e8f68ffb41b8ea7733f4825a08d06b16b6cb4406f4b00206c3e32f88cbfee6ecc81ad13f1b2774c76d256c1486f73e8f8273ce66ebadef5ac6c3ff9255fb03664d195db4eb953321db1eb3e2750cf6352b88f6d7ef95405143da0b0c89cce0d0595306b7b440c410b1d4f88d3d8d312749a9623cd1bc341b450f893726945c9a979ef4c3cefd06bfc42166e3ff846ced8331b27d0cdba6c5628773634432a4edb1c48f773636f2ebce6ac3cfd166736c1c4af4fb637cdd46fda73ab43acc8f1114062ee10c6d2ddeeb8eed286d184980198b563529594042f2cc97d14d4018f6c310c4e41306c0dfe35238d350b77311cfe5482fd56497cd77340789a030c8f001294a04440c57acc9218d33a33ebe03e21b433d16a5dbe54f128e8d7ad58401870c8f29349bee5589a3f1f76901033097b54020992b53091b5f506aa25f749644f0b9ad856cab168f90c76cadcc41512505acfc65ef956c4ccec16317fc4f068c8033815044f64114fd143c5ec7acee5cf31df2d3ad1ebc723d3affee58d40d24e1547bfc61946476db0acf7114debe13d684c90e9d75b8c9212b88cacd58c92a990ee5c84de0d17bd14c49dc12788d299092b11dcc6fd2db4ae2023c240645b344c97cf06ac8c87b45514e8cab8ab52e498e506b83b444ebe43e236617884f5b1ec4154a7247e1cce5f95ec622ccdad14f96b958423ede20e020e8decdbcec98661d
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 7 0x180ac510c0d2602890cac205ccd46130144d256145207330944d4692b08398b0945206a34958323a184a298c81a8d2560cac251248ed4698c820af274351a4ac532688b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 6 0xc0562886069301448656102c260289a4ac18a40e86430160a26933184ac3124118873f1d0c058289a4cc643095882c82310e7430160a27e34998c8612b0e6
  let c1 : ℕ := 0xb2006f8a868b130a8f2e8c801181d57adddc420c92c4926cce224b7c2466828a4a9ca2935b8c1a492c98b53974b141d61b8992bacea4e4880917734a1669130a9388acca4858c224f95bd404c80f91347d324bee2a4c807f1f0b2e2b55ec5aa05939401613004c1a690c859ba90993000ca48c08ae923080a6d28d46353d1a4491733674938709497895e3e5502d054857a4c76a0f10dfcf51dec62e0956080e4813a9348ce592bc02e4491a5b1e56e0d4c9e09af30e48279d241833d0cd084a562ebcc413ac6c3c9dff351c827896f3ec6091c7a6cce32ce8e9023898251d8ec0d2318a42677533e301f8b764d277fbf78884ca118a426394024cd12c8f5ec60c697c0f357b1b5fb7b47632e9cf18e0ed62c22c9dff894c001c0869099dd2307d146075455f41323073a632d010737c4698460a4cc25804d5c54f191ca2e7a5988d3e8f3fb5ed2693293af5ae32c695618a408499dd4c5a57ecad4ae55b1b838eacb9934eb64b18310321b085ad66ca3e357ba409484c01dd6669128c89928d10884aea45e87b4a448f9ec2bfa32e9069104e58b2a15c2badc84f7481f2a0cbbaa0e540b24261a124529afd3c358b924c1a449f7562d8d1a53d4a2179508be2517bd157df001a03cf8899f348696749ede9668ea7c56a2909929e6d9d50b9ab335f140460f15edda0160b77bc0333596e15146ab01f28128bbea44a267c763222c2ba643a3f357862cb9917c98dd82f1ed917db81ce69aa68c5664ededdefa2ead06c5489a928106ebfb56b176193c2c60b2336f33b070877b6a431453045bbf57be552bbdea34ebf77393de3ff001b5a382fc5fc79508540d105ac03bdf549cc00b1e5528473d7eee88cca1293d1db3352b95495c51402
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x30158a2181a4c0512195840b9984c05134958413f184c051399a4ac20dd0c2602c144873a3f1ccd266321589240050e9
  let c2 : ℕ := 0x16003b89d84186291d47911f0591103ee29552d95260f33af7b6316546cb8c8f0b1be50400aadd6562061644f0b85afbd0c4014184b1efeb9a3c2e8564d995b19997594c6d15bdf65987b54b9a06504d06184093bb5b828e082959847f0e3a454b065043000a80a5d1b5eec2ce90d3941c0188b6caae81130a8f0bb5dd29b418cb7d5049914d16c9914c21291cca9a26e936c97345ba27bb583dafa83e93e6b3be7d45bbcd301b142fba3d4bd37268fdc71fcf516ed53317400041b324d7eab4a6117da7770d42eccdad5f4a154d5adf2f4c82cf6c886cc026a48e1d2572fbaadbf3cd94b384356316d22486260885507221505cfdaca020432d601ad08826cd3647f32a4c2db447c262c5457b2604887a4d8223e2cd5be101c54ca5e30a965c74540f39dbac508c9cc7a68024ae9a191b8997d84356a0fd16744210c4fc9ae834ed0f6bf34d1df8b5cb100c421ba39dbee266b7e938c95171d18388b1273c566a06cb051644f0024ae9a2f8314337b6d2683146001a2c5eba43f49ac10f37c3cbad264aedf3eb7db674a0d9105f658c31f01c004cbe68640c4c00b4253667726681ecf5e5a20852ba739633c64b1a2628b4002603688b54e937917ca426653403208e1f8826a446c17c1d8d1efd9d1020546e1eab6763033790e37057af9da4065453a6cfd0efc32e375c381ddcee61c82387c98c6c2a11c93ee9ab263d234a5885d0004acb2662c15b2b3d76650f37bf7493733c3a13334f132aa91a3be264ad2cfadcae017c5012b4f0bd7c20dcaf5548647141cf2156750accd3c5bbfe235b084caddf06fd0834750132b2a933166c0f3423334f16efd01273bc31a484b130a8f2e8cbbd336f9316003f134335912e62b33
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x30158a2181a4c0512195840b9984c0513495841431f8c260289ccd25614744873f198c2514320ae6692b0c5913f184a2a84d6190573379a4cc561688a
  let c3 : ℕ := 0x3fb1a31b35bbca696c8579b0e6aec9ed93897cdc333a5b1f37f00f39b5f29592909adcfc7c26d686ca55f25b951e88fdad1ecc9716d5042281c83be5708d523a7b47b9277460d60d7d74ca714cce484fbfaad48e9ed1ed76d896ee6d1839b9f1b0f5ca48ea7174f0e02d66de05e6ac9931ddf026aec939a5ddf8ff668677cec1f3d5d71c8ca51e6e7e11f8263945dbb7e33d5e10f8e6afe79313fbe573291947ba7b2018b54b9ad25d3709860e02d92ef9ea37eb18390dcf04663ed39c52f56d7766a43c23ab140c8ccd7d26a4d24eaf9dbd5f0cf0d42333069222357dd2425e531464992d0f08750931b4a850f5d1607f8b74581fe07b40ed2c59f16e71fbae291e483a8347c9a37e294f062e68103354e907572b9c468f00e5cc69eee3611591f583821eb7612fc5ba17dcb8fb4c37ef8644c816eddf04fee91f9e2e88916543cd40f410abfe20d51b17485674a03cd9a9bf17bbe875235f2f8e2111f06695d78b180875add8cf63dcadb89860e50a063275bcc7c1a48b08a80a6d0e076ef8333b45bbe2b6cb49a3db58d135c330f357495471562d6de2b18337ff5535bb7a48860c4384d3501b57b56b3de75b3f5d3d0c03ea3144f857ccc517c0a2db444895b4d8c01102f56d740c2a029663bd0887c59d280f484fd136ee20f3d6be37e1e923794dda90d5142f7eb71761c21b500f883cdc5cc67422df34b05f0f8264b4a1263ee4a4c4df1c19b3d13fe367651235e9a7b2359df63d0507eb717003371c1bfbd008b7eb23481d8994344c22c501d434034fe19d7a4851b45ef4034fe19d08b7cd2641749a90f16d5e181d468dc818f098e582342746146c0009d1517066df2c0ceacef9d95aad48e19cc183c9399cff82683b4ead7c0bd745b4436102caac933ba342732024591147bd4c
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x3495bb545c2f558a0201080f870bd54b0c0a183ccab6c1504bde13086336882cd07cce7e09563873293767d708bf43c3f46338262384d50c537fd15afb1875e9b43ba3db4a545c2f46354d32bcdcc30133cc72a30563775044071e54e1557ac1506a192aa5acec9930da0b45b94db389713220008333e7f7ca5ef889936cd13a0709e2e35d0f8a236cfe05d7a6199a01be6b45301be6b91b2eeed6b7c4e1a46c3ceacca6818a51e20f9ff8b5dcce6b2c545dfba1af8a0edf21d3e340b242e621f29d529142b24cc7ccdb7c543656372d292db484f70623aaef0cc97ea2dc1bcb716b172fc0a8093a0ef087ee21f29e9142b0fb774915178d30a8b6df091925b48bd745b4a1eed8442117ac2cd998c552c9d847277318ef8f542f50d88b8b54ead5534958bac582c0cc9ccc102d41dc42e17668a56b554f0449b571d15279d4384a17d0d9a7c8e23d73655d896c1f038e87b9f7eab7c265f6a0dfcec2e794535237c92b62b49e3327d60939291c7c34bb415bf03cb4d4d2ea0f92c4b3f36e0afd19a92b15b17553aae13494366972d0d6da3f7d47bb5061ac685cc40281ec204094fc2957b57d26ccafef28b0c4409a0ec0cdf166c98c8febe6ec110289533dafa83c43d9399cf063aa176b13b2d5c745400b96ca79b45b2db925236ab3b971c269a27ba56c2ebcf056bb15b86b3b975b471300a38517c58325c5b4701811414b3ba170e7c131f19277669f05c5b7490e56ee696ec1ec713b298ad0e6d741892a549b15189a8e27b4c774bd745b441117e326b9f78a420b50e53b28398a66801dd04f0745c687679b56b1c80b960e40ce4bfd8a4a111ca260e732b50e535d931cbe602e5a194ea551128269acc22777fd17b096680098e527b04176b2790531437c
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  decodeFrontier base 4 0x180ac510c0d2602890cac205ccd46430980b051201e4d256206e66a33190c2602e160a27934996ac4008126

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let s1 : List SearchState := decodeFrontier base 10 0x602b1443034980a2432b0817335184c05134958514821d0c7330944d4692b0c39043a0ae66128a18d4692b0c490439ccde61299450c82b51a4ac3964114873a1cccc514320ad4692c158a639e410e74399447f8a4320ad4692c158a6322410e74399449a44182290c82b51a4b056298fe6c42a1ce87328a290c82b51a4b056299107f361888c
  let c1 : ℕ := 0x1522695f4054e10060e280856a42f06fc2d72dca9b6bcca2bfcae0986b563339f523633f2b2f570709edfd7a37b33826f2e43b1523851f523ec4f6e1d6f3945c9907778ffed0e5b6ce6150cc03651955759861df4406ea5f79633cc1449ed9089fda8783d058563d95c69e9305db3cc5bb22216650065928783abb029b5a9e9ba545c74687f418059a41b564a8408100a0cb2604341bf092ff45a88126d9216644f3e7418a2f6528b880aff6482d745c5406d24ad568408100a04ca4ad957269920b571d150057f41a68add5324428132aaa5b0951d1714cc83313aa01b3191295171d04019d163b10015bcd39a8f9f5cc9a06017e920087a0548936558eeca0b54a6b02820c15280810d8544f64c158fb7395bccf99302ab415170bd88da102f450cbed70c5adfd3739a362e69529dcec8ceec2040281329e815563d4eec63067bf754cc0833834149cca17de4c20401951ecca17d44ec91834e442f66972d4c9c40cd183bcbf4bac56efc523defdd501882e6871726967fcd870bd716b1b433db147036aadb866a6ed1c7fc8d06d58ef950a6c2172d0de4c7ad0586594f0ab2a2401a6ab1414b1ad35abb06ade24451390263e040ada640e7620f42f695033e75fdb880b1c2638c0ea7b8255904f12ccdf4ec41587412bce96c50de0d621ce84c28cd97b6472b840834528bd5cec48a96fd02040158577123e9591aa19083d133f398529d4c155b3033a7be25133e6952a61702fe269730897eebcd58e1cf80cdce96c1b3284c28856a64cc78ac60d1b3e97bd454acc5c5f7a476d701940d4546cf293751574cf6e19a43224d53e20765132b3783208733ed97ba0916b3d8f51ffb0bffb1653ac6296c98d985460f30850471512e9ed7f541
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_4 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0xc0562886069301448656102e66a30980b0513495861489ccd46130144d2582b0c3
  let c2 : ℕ := 0x1300170c84210e2904e2bd776c052e2e7729892adb040584e3402b6cd93a47acd1322d5ba92312805043060cbbd547fdc117b0a35371b5163ccc8054c021a53d22ba640834c0072a44aae276291d6abc52746146c9863455b7c12e2e7d14d6795e7f462e68bd745b5296342043918c4102839994a28081000631655b8e58253b2b7185ae79d29b495fda47684e34d94e625186e0a4aa664c0545c74453dd47805f4590e11cf4405046c36c7954c002c5b0cf00532ab79d0cbbe45ede0c10d5ee3034d3d26061c01669aa6c300020444745c54f47d24ec71fd069a4eb1c63498a02040280d307c0028810f090f454a1810f008285ff45335f4a17c708ad28d4c40a2a85d82539300144e84db8bec315e4953ad21f46c98865d14690594a64c0b2216b06120d027b9a4a326fa4562c22db3b1f97522104b43b5857148f2b851f5d37a4882d16da705c74546c792e979f24cf4c70f2d3ad5ee32dad9fb69420c10c0506444eb20b7f7501b02696156ee281c08100a04957b820c41d9a269445513bb2e015fd10045f48933440093a6dc2bd40430c6c11c9a9a4a1b0550e53352951d17041a520d9718e957f3c04e9fb573697401828c0510d9bf828f3551061008560afc7f354749697facec107171d153515bb957501958a0204340281002c8a5b29629284d2860f49523694eaee0f0e6d294acd410159060c8517b9c6953c30a22a4789cf39530d39a37f4059a5ddff49ed119a9a695ca33529a010e551930d39a5fadf1ccf4946f2c9ee32dbcf30516b5ddff446f38618e432e690e0e62974023674573123c0441fd06fa5f55d104e1cf8844d7d2795f4195171d21971d8ef5fa
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x180ac510c0d2602890cac205ccd46430980b0513495871399a8c2602e560a2693215871b99a8c2602c144746932172ac391ccd46630980b05134990b9561d01c73399acd461301609c6f34998c85cab0e846071d2e66a30980b06f34998c85cab1387423038aa
  let c3 : ℕ := 0xe52fb4a0ea46ef14d6edda9309698c8a56e51bb23a4d57141f90e9820f92d3de9b11cff45b1b2321268ce1166fdcad39a603b246902511b0c84b041663bb8c78fbad9cc90b0d0e51269a981c86dc134ee311b17b0eb1a53d12776d70fccc14e68e68f0c828d0c8f0cd9a9a382c0baaa64924b9e502263733c54a1a439db60ef684cbed297298b91e8efa1aee7b4d0b9a63953002bad14c7936c915b48910d4b455f8f6f5b53d1a6f816c91b83e56312d59920a438c6a8bd5b5d03329a56e4d6d1123125eaca58c440d2deac98c615471d867d3fc795655229030716d005e9933fb254494f66a7ec25ae87bb63b6b99b9a564e5cec0ec9d8a46118ba31555c74544db86cd480323f4ad8d4a486f64ca0b59ad938a4d146f70b900a24af0002e669ab499e7d01880a2099e7d1fd06fe8f3dc00d17e0c1aea8a2d421b7336355820801b722925438028bf34088104f9df2d64e78e455cd4c712b7209d6b288cb10a5544d994a2810953545fd0c04f0dc7c6518cb084b6a0d043fd3234005f5994a28ca082d7d1334a124679c8334ee394093003c0c4f36d0af89f35a933500eb6d24d2557bb4324934948eea0f09292d209a74030208a5a1d4e9af96d022912eb109a9157827894e7c07370958f749283fb9a344c5b4bd57b535fef499a0410085eb6ec7720c7269912daf78ff9d38f5951c2534e3972a09d9b4d4915e009e63cc197d9a1cfe028ea892e2dd34c5136f3403945015d5f1bc3e24eba8277f2657ecd1a2693537eb716ceccd28bce7651334320244612680011a0d0f8e5c24ac14f0ca03db292d0d0f8c0dda693001d828323a993000b0f0b8c9914c27360b4a3462513af30c7654a0004b264c0
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x1b36ad1286050d93d035dcce8ee79b4eec20429da4da344a1864040239258ba19b52882101520b2292795545c744a963c545c015c16e013275c109356014596415525b13596fc034e3941ec92d413ab0168cd580d84336e1274d3f25921df1e3f155804e082959b83695419243000a8157aa44a084ad29616c156656ce49255ea9d229b55d18b505514f5c1bfd6ca592480a1eed8a31e45590a96ca1d486c613bb35b9b5e8933ccfacd1a51269a2935b84ba408468cd9274609d0e18b9a0c51b18668fba69a5db87ba64924b8126dc763d3418369aca29431417f5f50565942df263427400b5ab67d726644001ee4a4dd76e8ee7b3eb2fb4a7a966cae90cb9a634275592a0074284a7e564158eca2d589dcc78c9a7d7d3726660972a08290c02312d66daa9b7e1013b75faf8a57a3326e465e656ad5c9b6a8302930a9faeac78c20eec41593a524c351c394a8123249467394c2a504054a6e5b5e1001a2c32a6396adb0571d0cd181c5332fb0c34ba6644912733433bd54beeed22bf543002caf988b932742fb4a649260828a56e187bb00a6d2b1eb48155f96d545c34b2e4d92fb334d2e6a9990d94cafa46e64498fd54c7c2c594caf2200b2463200584c39a42682925529800e58c601e33bb0e347d37a3ab180e84964d09829b991599250abe9967bc381e8fdd29ba68057bb24867d751e9590e2e6a888d1d2b0e0734490c16e595666d180adb3700045e356440bd5b5d0dcf4984b5c325649bb66810326d7a2f5d16d57462d415453d8fb553846958a6a3126564281290e31505994a514d5924542da5629253a5b28bd745b4eec7508f1518311fbadd4c75184d6c126d7a71a7b9a7a43af79a369491
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_5 := by decide +kernel
  have h4 : P frontier_5 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_6 : List SearchState :=
  decodeFrontier base 7 0x180ac510c0d261301449a432b0c16933180a24e2691486612b1026933186c0512713486612b11481c81a4cc60289389a4337986c256229057434998c0512690d206f30d84ac451cccc602890d34903e1d0de61b095892452008b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_6 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_5) : P frontier_6 := by
  let s1 : List SearchState := decodeFrontier base 11 0x602b1443034980a24d2195850b99a4c051219589a289bcd2512290ce656268a369289388a431b1ccde56268c47c349448a431d8d86273379589c4d20af8512290c803b1b1ccde562713462399f0a245218ec6c34b99bcac4e269006239df0d35aa8914863b1b1ccde56271348034989087c34d449345218ec6c733796aac4e269006931213147c34d98a2431b1ccde5aac1589c4d24d006931118ec
  let c1 : ℕ := 0xe73329f50a46193bbf119a83f441af783d8a3009764cafa830b4f97c64679273160077142f4a18353ebaaf168664c0aa8fb7a273a265aa6cf186b0e448e51b459da5d3c6b141409ca1286b88db5c102748e6cdd28a56893e54cf715102765434255455d128c6e0333c643b04090330b33abd6b3e6f15cb625f63ee00c091b7736d38301bd28a6998fb121676308c167f0356e7c5827958097a4c51544f9024ddba3e93db43158135765db8090a961bbf60a5cae60dba10d26d5d6707847d88a195e7d24e26c316e414d5d4f3229e45939b374a3657457d575d10532c5750d38689235f2413c9adda4aeb0db1e3d904f58ecba8566f298431463219b960b6c6d9278675c502d5d00df4f9704f563b623bab983a242b4a0bf191a1db72b16449cc091fb120d42cd5102658e50c6a9f49d343731850b3e6a156c393ab386fd064f090a85a297a3f1701596fbf73191cbb3c2aba93358003c053b2822b32434fbd57b860291436255b0e4f130f524d7d55b8294c5824d7d55b814fb18848357c499d1df40ec04c018518e440941263e5c91c2d45b235a6c2d5833e6c2c935e5ce8172566d60fa4cf952ef06314530a8edd2626a326b95b2c96edeed16d604d96bf542f0ce290e489c3b0c4fb8e2fd638e3f8820a499854d6ecdc6e36cc94cceacf993469680e731c0c08956f98391a1fb3c4b9da34b9336a00024b91fb963e74295f31049ae5bac26232632bf49a4d8e3035c4cd5095edc03ee26fc0a4f391e63bfbe74f188c30d5034cb9d3e64d2260065910a499e51bbb2aca2664e15bdc9b6494a15ba6642b39a4c8d9f34cd4a7432073cd691567cd023d4042292456e5856d53734932f5d545cf95f2cd12eb8fb75db07b4d6d239f87ef392907bb44e3127
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_5 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x180ac510c0d260289348656142f87334990c051219589a389ccc86028914867c2b13461b99a8c86130160a2431d1f0ac4d22924
  let c2 : ℕ := 0x8ab2d3de075d163b1b350415587014309eb267a0a47ecf5ec5813694ee5ce7a0d7e12d30744fbef18ece9144cb3d4f17c796ce126755eede2670a373b556ede8e62642e0979d7350cf9182db47ecb2d89306ec7ee94d24ce04acb4e7ac05694250e3c0a405493f68214642eaca212e450ccd8c3110a4318d5326360b03323384befb5c3246d88926bc4538e10491e6fa10ca006d9eae57b52add21358200a7e1395ed50b1058fa6a5820aa82624c2a0934b6482dbc6a4fbd516788b6740d2a15aa4ef1ef7d085c8da264c11879bc863114f4534f63b0db6e644a72a2d526c9a79d536561096ef268d5ec78e10ce6d856ed55959e49b55164dd0a589398a46149b6367f1129d49b6e6d14befd36c9a7965429574b0d956968d5fb076fd5d6418348990623ac25560d4b0e8d05441863e6ca72c77ba0be95df8510d95c7582d32bc5985324489ee5f609a8e59f79a52cd061215ce1656e5d160d7d5e835f84793a5a57007448ce0253a631923d22425ac12213b95e879c04056959208294c6f99b49322620e76c98eac935d8b557d486fce078f777ef1d638f4f025acd5361365461f9614f191c0498e54c9fe33d560101478edddddff0b1e326804eade8d20e0bb4e88b80b9afce4152429009e532bf7cc98353b689114f26ef96c36dafcc9880cd95335f750d2cee134364ead2cec10caab64c2ad6349b55345542c98f0bb20dd10318269e526d12bd13bdeddef6e62c3adf02d528fe6b9b31cb44ef847e2792f7f01b94542d153e1105b82b17376181dbaa48de533c6485ae20f9d862a92142d933907cee3e86b12d24e4e5153fa64c220316b50ba83e4334c50b12374d9106e5f79cf91247e103be460b5dc9429180d428fb8d2c417d5459c98dd143dba7998b244092e42d
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x30158a2181a4c260289348656182d266301449c4d21984ac389a4c053289389a4333184ac38da4c05127134862d33184ac531c8d260289389a4333184ac53168c5
  let c3 : ℕ := 0x3e8899291eb0de6d23ee6e094891fb0e4b9267a246012a9eb133240e4999029263d435eca4c36d9eb98982859382c365bbd70db67a0d79ad949bd404e41a87d3182b33fb203f35f4d78dcc21194f99bccbd5f4ce8c3ac691630a9666d13bf2ee3123e99088e513694f9af19eb1bbdc6ade4abcbc52af2fce46db9bd1ea2f706edfd545d9932081aae5dc1bb2cba2717da1af3b8e5c2b97736d10765976f144d90535dbf3de44a7ce31279b68dde8f42ccc0f3a3d0b30274afcd129c6eeb37009e6b96597d762cbbc5bb237a28e119ee3d7f73944c512944f7a38d0cd14392609918bdd4f75d4aa53a67651314337644efad5e874ab58e2177a2acb4dc0406d1bb9b5a39969cf39a2fbf6613a4790d3bca8535aa49a02d64143058e5b9b76d02779a8db6f6d7f695d2ac39bc8de7f57d983575f5c75b2d2cc257d4b2eb0df55460b0ac598c376116141544b0f52e7d5b95d0a7a3b560887c250bbac6e62fcf046eefcc414ce197d7f459b652551575b94cc1cd414434c3d42b4ece0a260eaa1b79fd5f4e1696155d54425582cb4dd71ede38648518a30596a4c875c32177780fd3bf16c1544ecc359d5d2fb96368b5748990eedc3bfa53110d5d2560828e184cbed5d5d910e4c563224b7af0bec29888ac823dbd1199b4dbc507b4511005b816d2914d42f7bbbd9a95d9e6f2bd744e1fdbc657b961883ac4ae2ad51744bffd12df999bc507586214934ddfa64526d8354cb7457dd23574343e180ec3989590e4dde5f748d5dc22cb574054b314ac3b4098e70ac054b32cb626aa3776f199e5950a4013b5d11cb0a441444badbaeb2f1eb3835c3798984da534cb7448be8297d55d4435f49bba94f98357a4cb3d5908a08e52d3581fba3796f7d
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x1a0c47edb25899b945da2004c3c71a7580a420d30f1ed3ce7615dfebf6dc69c14f08c68f09cc1ddc79d7b4f34ab020e76c011ec53648f17754e3a7e76c012d323309364601823c147b4d7850f553d563b293b89a06facd90c93e0ce938ba6bdcb2446442b684cdd202fb4a243f5759950f6325b2db4c1a28b61518a9318afa41fe606e29853202445980450cdd10320c7448f0b8dd20bb4a3b19a909069d12d37477bb04ac01c7424c08bee84d84c017b4004ac31582733c05307324676e012d33cde8ab3d7b0512e16529300156791da35b2a3c81b7bb45b582db2a7b7bd2db4c28b6174af82890914c00616c13c2c4557acf2c11831bc03ac46c50780591189a4663c1d0e47890fc40c4a06cf0bb38d16d91569218143d7446fcd3d5d13c4395e11b81b85776212ec66a222b334b049208532c6675b288049068a2adb04b57cb47fcd8233448d58908182f99888edbf9804a1debab75b1a07581b6ead07328113ba223206a77bde764acdd128690d62c122414cf1950a41d2ce3b345853c72bba6f4608acb8750a7c5373da3435b2d40b7b5d4c2a45bf140930e01647141d30a8b6d310cc4916c88f2ee08ca8ce010a4f0b290d5b0cc00a10cab6c1004c37270a58d5a31aa33324fbed382223aca2ac4f15e336f1655712c44853b67783efe3a4cf1660746b4890ddb6f3429e23cf83ed3b677a38c894c35e12748cd373b84a10e556d9a8979f1aae8ddb61448aa248a400d15880f3d5ef430c75e7ac6892f8b19883dddeaf4a3b3f906524d9860eb60653392ce330b49ba6b055d20682a61426d7b38cacfb0b50622bc85f54cc1a1a32d883c1c23c5e907e0ce93a398b49b3eab46938bf360be0e1146a5e731d7133aa72ec18dd
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_6 := by decide +kernel
  have h4 : P frontier_6 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_7 : List SearchState :=
  decodeFrontier base 5 0xc056288606f34984c053289348a432b1249134984c053289348a43059bccc56295245a2724ed2613014ca24d2291087404c5bccc56295245a27059496930980a24d229108798b7998ac52a49005a270590a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_7 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_6) : P frontier_7 := by
  let s1 : List SearchState := decodeFrontier base 4 0x180ac510c0d261301449a452195870b59a4c260289348656228e26930980a243200e8626b2b1248a3b88106
  let c1 : ℕ := 0xab6c1e74f960015d5c9b064d2fb0ee0c7803a1b24021b0abfcb37bd553560b45b815140abe5336e1bb7d6e5bfbde004d191353ab16578606edfd4733ab22bc0627ae640754b2df5213e6c0f84419b4eadfdd55954b35a33cb6706d04c2934620ed90534e4eac19ce3e2b3181338e30a489155fad94084b11bd439c4e9b440ec50104846d58290932f5f198f3eb4c3f07558e32252028596f4b1c328f06cd19a37f6d9014553c3ebaaf3ab065988ad90b9d16173902657e3b59aead954b3b95d57a9236e3b73b0dce6e5d1408157a0d708c690e385300927030ce400a478d85560e0a614e491800a1be8701344e1bd0a68d38755cbb40b444cf013ebaafb6429c03c33340b677a65927c5981d92ce6f5f1c85c050c374fdc36b5d3a73b55747b26ac790214dd5ce5f14d755644506024d7b5500448295e4c314338413b18990a8c916f6ad958b95d5345587b19246cb945d403ee44557e70afb66e540120a96165d13b73b686cccb81d13b59860f8e1c8425155f96d05425b65d511b0933a638c3960d6f91ce22054501048398dbf80d3e5b192f11bc049509559a61e321bf0035b460292d97217030055d54822b8c8ea29637a374b4fb0c1a90ddd237aee6e328439b0732851cdf533bdeecaaac5052fbfab9b7208ac286ec42fcdbbaccf56f58ad61bde82e6b084d2db944af4556f85e8357d6e215dd0556e75ced04d2544b27a0f1ed65b423147b89b56d5b450d3b244adcef4500028fd7fc4f00012aab0294c2a4537ab3370d58384016db363182a4c826a12b6e267d4935ef95ad6196fdb1f16026be4331137cd28459a584ac35ecb21bb2e5e9f091b25800ddd4b450c14f707edd16f473b371a76f448156f7a07ecb9ac6db6fb
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_6 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0xc056288606930980a24d2290cac385acd2613014ca24d219588a409e4d66933180a24d21958a645207227d359a4c0582893486662b14c8a49244f86b351a4c05828934867d33158a64528b226b35190c05828934867d3e198ac532292691359a8b8582890c749a3e9f0cc642b14c8a42244d66a2890c749a3e9f0cc642e158a645010ca
  let c2 : ℕ := 0x44c3a701095a501b1e455dcb5e3c2c503c055879a3469040a3a425064f198b808498ece8e61e130d3927c7217030141e6a9504a8b3a1ce77d1a2b378b32be5040068b0690e3f444cdf6ea94439409985879aa4b3a1a6ce4992478b0e33c2ae27881ed62f8aca01dc4c3cc4cd56de9d7739cabfdb2eb40648b4e6565b91bdfb3f38c95501ccfdb786480a96c54ebd9868ef433099c84c2ebe97e1550ada6d4d004cbc0bc847911bd55a2eaef51ff341356c05410154d097a271737010e8e356bc31a68d4cb0db4fa78e3e3469bd7e17eda9fa2bb413e45b2d58e90eb8cf1540f01565bad58291013714bb42360b1ae2556ee8691e4393cc84a53c133e24e1d25044ccf326d1cc28e10e4c03c1edfb21a341231ab2ec48f0dcde2dfb8966cabe946182b33c00d746923391e6ad3732a2c15b6a512bd9ecf1304ac7967bd064b6607b1a155f995a4ff094dcc01002aaf4104ac8851e00af53d241e49331a000f2fac99901d54c00893aa4c97ec052e1e6d58f3dd578eacc962cfa3d5cc00f3156d9869244c006812b4c1a0002384b3035858f3dd4053c2eaf40012c8795fb01751986552d3cc243055be26d0c98ec552d34c094053c2e1a2d300094052e0412215a0d4c69b4513003c32aa5a54c555c6c00f7521479508f3ea386ef1cb55b1a5419a7569405b13614c8f13034c69121a694055638f6e4719000954a7f19b553d556ba3cea90e02468c1e559bac0028136569739a034e4b21703014ac645c5474023ae4cb86388383dec86e5309b4151fb2e6c9da1630b9443fcb2f7cc02cab398dcee59604c022be2c4d592beead1cef5533b946edf5ce9f478ef5be64664590a4d13ece54041b44c2f903713e6ee6c096
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0xc056288606930980a651269148656202d26630980a24d2290cac53204d261301449c4d2491486662b14c91b4984c051269148632180b4cc56299246c515a4c2512690c7c3016998b056299246c3220ed26128934863016998b056299247c36190e8
  let c3 : ℕ := 0x463d7b081852accaf5f102db2149b4e86f191350955c970688db67b08b98469164f490f8c26f39d04f6ca1dfe721597e2ae86499a5baed54f5550002ac72739a24858c288eedce495fe5f85592720b339e8560fd323d5ae187b8e638bcd6cbad858c3024baf438d5500021a6e15654b4c8f49b61632b11bf879566a086d9ed94d81f1b0f89d5ac956537e1550d217f9c87c4024aa592e9167b2c723fe45069166655b2509bd77b2caed9aba5ef4c8f6377002a2c16febb4581ed8df9b072f3176ff9baa236622b2d71dfa625afb4c309372dc52241c87e905d985b553de855540083dcbddb40ab69965b44af47924b0d3681430905b058906b20088d133904f16be995a1306800f5d75306920cb4902fa5b219918ddfa0a7e86c05fece9a960932e8dce6418ebe27dbaa5497477d3a77d3f52160c0ee193391c943900df609a9982d1657448f21155f848c25310e564225c54747137b5a1f1c9b4c6233d5ed794581df91cefb4baccbef1cc6ba1762eb96424c91083561e48026f5a2df855143747b284f71005bedc069d134c56aec21bfb6f48546745f162356eceb365bbfb81b1459b6ddfb9611d8509ba432851cd30df985bab72b9246888cc91a0b5d4c3747b2a99042c11545c74c8796c79054357a6940510ff00054791bbe6573d01bb1fbce4158a5cec036d7030ac75721e5bb5305435b53002e7757752d0944891c0c2b0856a8cb946ec2812ad2a2cce6bd4f49079d746a652b3be2cb5b602c2a35b1e6b7300999d540a6124a9a51a6a4e49ee34f6f1560a1e4b3a1ce77d1a2b3725b25b5d4c2a725f6c4b3c9aea96ca5ef506413d56f68e99c95d35e3064d0f0b80999baf3ad18ece115579411a2307386a5d5559
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x622b44ce06c7a0d7ead61559110120ad7b77a8a13243f1e5e244850c89376ddfba25735923c8fdc0115589ba38dd20105c54749b72218093b5b96df046ec586826f68f15e643ec6ea960d786bebff2d375dfbb8556ece4bec2ad8392dc214caa6592baeb316f14a560b81b1448ad8850d0d78677c6157ca2cd16f428c091cfaccbec95c7363cf6f490ff1d63cf4c8fec67b7e438f43bf36af583f9138a7c51e1f5323de19ee75cf5680bff2d9f07302f145d46db77eef0b2c72b347cd2230733d6aa08e6f2167bd107e1326c7d6f47aa1ee3b34dd7155f9b806e2100f5925e19c9aed55cb76ac983867eaaf059030a17e33bd237a867eee8c395aa69731252db9afcced1f4bd865c5f5107ca50351bb573a6469a8e51e106c45c54749b428e6f217150ed5b6ace9cff2f123de75ce29e16e54fd6c16c4cf02e16e54fd6d2cee71e3edf12dc1bf2ce3edc15a848ec1a79a642509b99b18426f0cf2d7a9448f2376117ce6adfef6da65ea53101bf013c110540db5f3db4a2bfca50353945d2243510fe6a1e34cffb6ce4a8037d1232bb4b3e08e48d16d443bf94e4c080250e5254d924cfe599852c3c3b3b6df5306888cca44c78c38da8f2038955270cdc16bb043c14a8e6e1170f98e44f79c17195830977dc3363bace2a645d254252a02fc6a049fbf884ae3c42d255b51671b5e371bd954992ba16926afc7092fe5c186c8531c21ab28b1692fe41139300c197fde43cdd0b7ccbe20d7eb8c1fa40fe1f4ef55c641bf41096da24859f8a2cc868e0dbd5b099041139377e81a53108bbd70d5d586f525fb01286181cead1d70ef9cc26de1c81a560cf3f9161e7201cc46d7a7130fa546c8ac68a8b1f93000b1853c4c1a2233249b4682f668b86155790d55644df4ed835dfcd85322b49bf676
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_7 := by decide +kernel
  have h4 : P frontier_7 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_8 : List SearchState :=
  decodeFrontier base 7 0x180ac51270807435180ac51270a16a32180b856289d0a64e186d46630170ac51269d0c853270e46630172b85aab144992d3a5d0c85fa99389a49d98c05cae16aa231180b4e9743217ea64e269329433180b95c2d544602d3a5d0c85fa99389a4c98909

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_8 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_7) : P frontier_8 := by
  let s1 : List SearchState := decodeFrontier base 6 0xc056289384035180ac51270816130160ac5135138513b9d0d6602b144d458270f8623a1acd2602b144ee6a2c1387c3161ee8602b14492431fddcd4692c15e9c4d1f108
  let c1 : ℕ := 0x26929b1470288d7c700cd2ef3db16907f28d087ad177f66c917668e15153d00c907ad74c0894fc8da0c94fc8f2dd0bd644b6c379880f26e29a841f1326b1618343ebeaf7685915645270da180a4414e8eee70db60479951d17141df907144b42363334216931c4ed0b7b57d13403e45c903338331c551c54a6fac7061c57f5b0340b5c2f52f910db4a838a545c5239cfd64aefac80e393c68cf2e45fd5099c1f3ea761fd4093b2b2d8575a5ab2e0d65ea98b162913685bc5e7662c5c450dc8565b83e68e4679cf81310ec950d59526fd51ab0f5ca41b931844e01ec556f35f4e297d2698cb51208c9143ee7e266c41e6f73cd5e9a136bf86b2f1ec70edaf358b691cd4a4df9627091d42d698e6c844edb17ab83163c3e2540c739b25b8372dc5992f31ea94fd916311ec3d5ee0cd4410c2839061ba96e6e46ca4d718472d17510c99977a315e16b31d78eb90549e64843dc64d75ae131b672dc59965b38107e3a3e0413f3148cab3a02834f3fd4415c7453bba1b5e0cfac21246579ea7d96645835193f35f4d7d26664dcf2559472e409aa544995f5d5630c906348134c0e5e84ed95514df101eb0db6e6bf3d8536d11863655d6e1884344d6d00abf9f01dcacacc96dbae1001a3cac32921630666e17239b040a588ebdecc82d6d949f83895c9b8f02c62ad3e11b6a63aca304ed1155f98d49b2b3763e1872b44667ef896d2119b959184db155fa0dfe23f722efad3153d5536d30df8a1b8324123f7644016e15579caf611f877c5542d8868303e683c13376215b91b20ddbeaf4acd5b1950a604203183e00625454fc2472f611239454f0be99011bec9beb3c732fb103a13c83574e94fbeb3b0601f6964751ac80246f62949181b9a77
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_7 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 10 0xc05628938403a1a8c0562893850b5180b056289d09c289acd4602b144e858270a36a30158a24d3a1acb04e148d46930158a274359609c4d14ac05fab144e86b349609c4d10cc0511b0c0e86b3497eb04e268876aa890e6c74359a4bf5827134602214487363a1acd5692fd609c4d18069
  let c2 : ℕ := 0x174f18efef06c72b4e4d2d610e98e033b06d251f781fcb35421c6369343df935987111cd67cc9d66371b442fe06007155a4b71ebcee0442fb9f70e3eb4d5b348dbebaa050eee99c72b4e4d66454b5a834c55501619a83275d64e8eac96545c74ea98785b313bc37922165da16520f26bf2c85350f759651062b0dd45319850d4d61c79110c920419c494bcd44198b6e41779bf5004e1343363ae9ffd68edde2d28efefd4c3b90d2111c4b5b029535f149d3446d68ab6c9be41079950f5188e448e70748dc43e448e74d4dac32b5aaa5ba9015b3704d56ccc2e7d94bcd70871e436c4ba3385239d65889464091d4e4224f0871e44494c8470cd52e35a4bce15e43d3733bbbc8624c70f21c341ad694031c2e338072f385471864523121088116e63e419757103d70e6f2c08e8e5b2f81ed0e4c458d081213f60bc6b8e586fe17b5239b71343204ced4cc0524d798da7e172f55e14d43d421672f54780cfe95949946964018fcf343363781c3492396d64e95b07bc95311678fa460d3d13170c9565908a2416e0a9b29b6e30e4c6a1f4e63e8c944822b3ee4f92c3595424261996b35067ede2fdd563176d1341507d16c74150776d61d7b64b07bc2549743406bae21bbb5064b6d7b6e758651101c25459f25a95995c5010f65cdb1091092dad149945b71c4bdba9620e5ce303dc45cdb1b389ee8ea9491592db538c458789f945255ad14c2c8479123596a56648512482345cedb11c1d53c5cd0b73158743a8e2781d755cd3e26659937ad483c9ac2972644d1a215fe516c7941f585889e6825b1d6a55d9a32bd94d36139645beee2842c1116da2464576dabc6939167cfd52440829a5641a39b293aa6f40dc36be9216b31c0c97a41f7249b2e
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 4 0x180ac51270807435180ac51270a16a30160ac513a13851359a8c05628934e858270c3
  let c3 : ℕ := 0x65cc380df31079af3c2cda55518960090c3916b9c0cb9f758b454f5eb80357098b61033cd3f47dccc1f08dd791598c80c5d4a6007318da4c212535ebc83354c6c80e703215cb519a4c211968ba9442ff733f529937e3c298d341c65809c4269503390be0f8beeb60342e7d894863d89bcb2be0fbe673f70efa01341fe1a4c33ade1b665a4e883acd199024426f0ad3a47a501becb4a67109b08c4d2c2311202196a870d59e38067155a04d07637e129f0424650ccf804337f46e3f3e38bcbaf42fc3e16906b983dc30ebc03a2431f342520cc13eb4db447615c3ad335490c65283f03230770b24305b2d60deb56cc9d1f3425c2e03158c67d1f3e9509195c2c40fc0dc8d0df9d02330eb834c942d65f598c8933beb4e9f9cc389658c898367024c01363b03492322409a939b93dba7fbcd0aff0c7202c3a2c63ad917d12d9f5cb554e825603c2640ccc1acc1e96a14a471cab92c32bb73134d50d09645e832bb73134d50d915bed41ded1cd6d2fac59fc3a8432fae018ba5591fcd58d196ab2dca01b113237ada407ae7056fbcfb1c8f543085f8c1ac65aacac131236529ac36db9ad0bdc131ca4b75552930bbe66b480b0b4d5b1560dc29145cf35ae5c88d7fcae2af9247e911d839f3895c8b5203c5b2ebcf672ed1b45b629fcd8b18d8db4b196a8f87039894bdc1562f61c16fb62c7ae51ce30b4651132bc13125d3d6d0311756ed055862848deb5259cb6db7f3b5479553eb6b185a4f3d9cb4a470319cca5b42f4491369406a0aa244ac8902e6105582cec0d072c23112253b44dbd8511224019cb3434dbb0d87e8d8c2cc7ac90ce8d07afa8d251c55465b4b22b77db5cb70cf203fa2431c305991546306d5ca7dccc1b5729116814e5291c1162512ec72313356173e814c639808dba42ff733f472e99fc0e81424fd8323d7
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2320398b54e63f3efb41e77ad98184d50b9a01995ebdc79a0dfa07bdc4b0c0ced8c2d6cc8962583eb68d5a7e490da934093eb4ea023070c534973eb7697d73334f9870d082d990e569f932b584e1e0366774d76f9801123adddf46600cdce31b0e47ad22c76a30063d8fcf50b5a62787d75090c018c4739a00b8c45107ad78225a801b7631d48035a4834279539c81927602a591479065d5a260d005c8192760024d1930a9900b7af9b7cf18f65313806abd6c4317330548d4a4af7d8bb3415bdf3754381cd8da4c6cdaee5af0ad79a0bd42279765313e670af04eb4eb92c372ecb063bc6c35ad4222abf0c63636a023c8bae704d4ada520040c90f58d8c8b31815094e6a793df7d40df3e6ad389465cea25e465ce896b92c3b60bb445e12c3ae5c8998733437c168b71cc3c15c8b542a40f11b10ff673eb631aa0630a1276502f2039a8efe4df58c7910f6008dd6363342a33340bc80e64947cd35b4631e7610d515e7910a1460210ca1545eacd90865d84d8d28e316e30f2fd492490dc2cdcc86e1117323d75e4286572e45e2e934d0c0eb2d60dd6d04dccdbca1826ceacd54632713636aca0204861c4094010b04551719527584df94c5092833a164d3ad4d07cefebf4606d5533380247253a164ea7342dd6f9071444a470d536554912c3e83b473536e41c6a1febb85077c731c5132dca42aa3a055603e335173c026ea4fa25a4802343d34eb51ec4981b435892c39055634d11291cb81f35a3e96e07cd68d1d6abe644ab9c73cefebcb7290b99d362ba9197ade674d80194c9a20496401186c1a4c3281686563681361ccd39c62735c2673e41c5503d7b676ab8067336444916549d368364ae6a91c93d03235fcd46138b67323d71732d42812a1aad6
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_8 := by decide +kernel
  have h4 : P frontier_8 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_9 : List SearchState :=
  decodeFrontier base 8 0x198c056289385030158a6512719850b7980ac5127198a628980b85628938de66298a39139980ac51271bccc5c298c47332180ac51271145a1f489bccc5c298609335190c056289385a1f4aa44de662e14c8a18081096430158a22d0fa913a9548a1ade6a33182b853265148818080d0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_9 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_8) : P frontier_9 := by
  let s1 : List SearchState := decodeFrontier base 5 0xc05628938403c9d0d4602b1449c305d0de6a33180ac513c9387135198c05c2b144f26f270c38a33180ac514d1e4de5c270a5
  let c1 : ℕ := 0xeb7ba9365fbb2c66aa8357cb443c176dce02335310ff5a105250eb8e8d49d3364775895f02c6e36db34a1c2bf683495175e54154de05b3f6e30e779b2d89693105b8c88cad0edb7db08511350b70a29e931d06ded0e4857537253a107c8a5d34324ee5ec9acdbc8a147518eaa2d0d4e209c97bb4d27510c0118426c3118eaab00b2835ba046a9649d7a3013f6534ea6dedf55b0e2291209a0a9a674b8e573a67d3d40af91813a96259f4f5ecaa3143101f4d32a604c0bbb7adc911666c055d236eee576b90a4b0eb99f758c0f91b0d355d2c33a625aa3ec1a338b203a49f4c0ca946da524f81b0154a9683eb65246ad75235bdbc92bcbe9651d632b12456a80ae90553a625b04e2a7f2b2e949b6aa411bc81b1b6258e57ea67d6669ac0ce98aa646446ed441bdd38d3a6b250b5a2880e9056e7d6ea6d3638a952429aa54a157d917f619ebc6fb72895c9088d2c4d2ab613a599e842d35f12c4d2aa8b59ecdf1345274d8e8340ad215f16cb11858b5262572234b118aab6c2d84a9fc9c445369f4a109b735c1e8fa0f1a6eed3608d03932e6a991808fa225a9bf6703c69bb1a8119302d330e7d313726bb103c68c2a765cd15bdf656dd0bd5b6fb4154e7600055cb43461c79044c3d6dbeb71db075bfdb36e4ba338638d2ef4db6f2a0cc25886248d83309589ca3a80c2427555171d25900618d2c0899230f43cdca3dd66f90a2bfb2c71da4ea0025368f699ce79865ec39242cc8933be0b091439868c6a1c535f4e6107c9483ff8c70d25360f759681ec70c66d1dbf75c1b00ba427d26ae4933483421480e65b4bd7438b5d471194dac0a54254197e9e74e038a8b5274d2011b5b0398eece623922b734343224f2e8da2470e01f5
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_8 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x30158a24e100f27435180b856289bc9c389e4e86130158a26f2e13861c31f0f2602b144de612e13862451e4c056288c9347c37984b84e18d147937dacc05628915347c37984b84e218c884451e4c05628a68f86fb7984b95c2753886320f4ac
  let c2 : ℕ := 0x9e17b0bb47650c4cf31e663a90bd7ee3997643835a2eceb55d544355f69105b876683998b6bd627f15e5a4d1dde45d57b6e62d02144390553798db8d6af214173979693043440c7e6b9722c310721ac59cd890c4e60d42ca120d6e84d04607d0c0ac092062cc65693ad326ef86304114fc374d0442902bb671799d16d15481deb813f43b03634d8d99b03f935d722dc8b8fec919137ea32c7b015f8498cdb61294b14204225700536e74c7b6144524ce2fdce68557738c764cdfbdc881b06223d7d9372f73dddf8c494c7304e4d4e54b36294812c508b53a6dd89690b1c75084dac02ba4b7156d1eccb1ad5d2c813a625b0156eb7ae2572a4283367242d3625724ed841199c774d134b14937231730e57966b7e3593e7b323c8b4932e2fee3936903cdfbdf8d5d9acbb023c5b0e4d8b142063d877aea9d0fec81813f4372894fef7d363784390d461373883cd7e4c18d60e10cd8a860c52c611266a8d8a52c508108bf358a99ef43db70dfc7d0c1ae94f7cf9abcfa35366ecd1eb11cfdd3e8816e2cd81bae67d76433ad446fb0c97b82c338eb5391d6fb8e83b13b057d0e255b66bc2b4f04e3edce22ced33578ff536b904f0894bd9a442ff735d53a75063b8833815bee92815934f3ce5464d535aadece81664e136b35b700ad156eb56f67b809535092c5e8fb88d7d5d5d09286a806f5a2cd78bdb4fbbd34a12061ac06f3b48ccec4af3d536d16d1042990f99da59ccd4d796aabb239d2eb5f435b4bd74813204352e42934a87b6283804e46e1b10da4fe9965f559678c5fa77ae48ea8e8c5fa5796f471a4c75ac9649d8618923deb88104f4c39311f47a0920cc946025a107cae1c3a0db5895023f029470958971bf66cb8b76db35aec5d584778778d4ddb799767c1d344d9c4a500022e435
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 5 0x180ac5127080793a1a8c8602e158a26f2993881bc9d0d46630170ac51269bcc853271247435180b856289348a3137998c853271257435180b856289348a6f33190a64e18906
  let c3 : ℕ := 0x8c14b7e2040178455114d0ec340c52c0ede270cf4cc51e48346820e689901cde8c38cddbc7d3ab07b489663013a9b093a6b348d8e631007c1cca26456cb349233a00604e0d8c4e02deb083b5b4d361b101f3a8131e5e4e01c35a96387ff132631004d0eaafb0c3204c18fd0d42d79734017b42999683b2a006d765d7d12063eef66aac407e04cf599718b6d96ce27228f1848d0fe8cfda963179484464134711e3a8a2449d909fe45caa2e6b5245da2a98f4cd0a6c391e3aa4ae56a8ae28115d2554d0faa99134e2cefedb8d494da4235f10588e3933b3af68942990f9974bbeb52a43686a9bf60aad698e9311e0246529a36ad4b91d56a5920555ad5cd2f5784ad3eed1528619d2fd990d6bb02aaa3951d9409e8eb68319d2fb9e17c23d6954df659809c655bb94df644da07f650ee1bae184112b5d97e956a72f40ce8f58898363b4ab564680f103bf670cc2922584c343c780efda18f1c6f65d2dd9f325b37d9ced955d12643d2167b1a1d2fd9e8cb0fd845a2a0d282649f47d3a7b4298c34204093ab1c8a0d6a3efa2e1eddea18b68fdce17162443fd4d5ae83e30236c38bb4cb26b36107256c420cb962379c4d803ad004d0ea6d796db97b3832c7c8da3836d1dbecd0eb894314ca128b435002a8a67d0e9c4b9900842d49bef99095899c34300eb66888dc29ba0da684500a2537ad2e68002e0da6ae044c9039a264d2b8e67a070da6b2b5b25a6cc125556cbea70558e1eda0c69f5c838b9b0f1d8a4898c409a55a57718758c40a30493ab0b9c9502ce8fecb10d66908cda691d3839423406ef4d71a253819384e800aaecd1412df4a9c9e10e620d18ea6cb835ba660832e77215dd4d6f799d344cdb8f79fc7a331
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x1b6c552b2a350b830c6163a235651a1ea546cda961ae289e0e959020e0234cb2940ed59a932a84b1d4883da6eaed4d5a00f07aae85c45ae0c2fee370403f3dedc6c000d0a39135933fb9d4e32cc3008c5c531ab537f4f218467194364feda1453535c0d413431d67a71eac8620dc2bcd5037f4f02e38c00fa88cfc1a0736301d70534ba88c20daedd63cdaecd4dcd1206705e6d40456a3c8bd4fd8f63cf02c6acc096fc148943771255c6784baebd00424fa8099d00315379b163c6af4aae2ed681d2d3302e00424c08998e34e35437dbaf7aa7a55dd5717e64d50f091d6fe2400f515a29616e3d484fb2bb043d4bab3993f79d72ddf8de74fba75e9174513e9f02e799bbebb05af7099e02036acfa9c43d451769d23b6237db133ae2431d458d0cf00d40f8a9d463fd3cbbe46fa2dd41b51ba1708468c45ae6b538d9bbfdef75ae3e338f7b702fe53737338dbe6740d3239ea77a8d4e50ed55a06bd6fa2147554b68418dbc8e1e15d6e451d446f5d0e3a74fec58e50d546b009e3a6c43518d0d6c79973a0041b702a67bef33da7c8a4c7914f00b6830641bbf580f88f2f98edeff4d06dc5784814028c0e3a05f4c4c38cb9388312c457dbb345d46b9e0863dc4b505a06b283745ad597371858f13211aecdcccd346b2807cc5046b6b734d6a7a1d05bd646603be39413306c4c5bbd56a7b5960dca20d28c96e9d4e2efefa66046a2264c432db8bb3f639735d9653c4408f1a084b7d3d656cdbcbd10f320502cb936f297b60b8ceb481128b4355c54742f31c35f394f2e460b1ce836d6204c5756a4c41a427dd62888f81310e0f4f9594cedb1e4b90dd5e19c512a9190bc9a1364c48101489b8d07693e68a38c996401687c8daa53f63903b3a317bcea5663ac34838c401813c94c59147d093a9b46
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_9 := by decide +kernel
  have h4 : P frontier_9 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_10 : List SearchState :=
  decodeFrontier base 9 0x198c056289385030158a6512719850ba1bcc05628938cc53184de602b1449c443a198a630df4e66f30980ac51271d0cc532210487399bcc2602b1449c363e9d0cc642991093439ccde6a30980ac51159f4e8663214c883624f0e73379a8c2602fd44fa7433190a6441b0ac84439f0e66f35184c0513e9d0cc642fd4c883615909

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_10 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_9) : P frontier_10 := by
  let s1 : List SearchState := decodeFrontier base 7 0x6630158a24e140c056299449c66142de602b1449c66298a2602e160ac51271bccc53186c05c2b144646f33160a629186c05c2b14aa236379a4cc5829932642d1d0c05c2b14aa236379a4cc61ac14c9932168c9
  let c1 : ℕ := 0x5d2837463d8197111720f25afb25379b2ab906c5568168ebd96b1a86ed521719a058c111217861d8f85955cea64f48517b1ebd645f632521c136bb4adb1225b76183e17b38b420b129350bf8809af68e439cc2c91c31b21c191719574b1cc901e7053cf19376199566349ba75d8511bdbc19ca00e12b3130665228cd4e413cf89e9153612aede0f2244d7a18e97a0d5a53688f1150a64bbbb325374b12783c8265bac52453ae05da114da0584e455547b4a92de50ea55e124bb61309551915d2c18ed35a3833b2b008d32f7120a0c606710f94f3c17dbd53670d05a59d758bb3971c163ec0538353e0771003818bc401706eecd24f1862d713811b3acc311b3b3456183ea5c618b76b8cb13c040538c6a29d69dac55419c43e5404536ce1658705383137070312063ec6163075828b41696f8e786ccd86d606c9ece2650b586dc6163ce8c30314024858c259564e28d0e365c6e6c62fa980e8b08db6dd59e546a5d45a5ab584d94153419294953a59ef08ca53a428cfc1476b31400a80dc93905736967ec0d76328342593087a91af416940d846342ac1d36fc420867a517269dcb375741697f4f791ab609fb8c06b9b16de624f80f8918d3960c4be35008610d983590958db181f1a214300c9038755c9cc07444c4ba9e338fd51d63dbf41284311c9d9f56169421034a4cfa3cc5003cc1130744970cdbf2710c364a52763146d20f5a7b38e12ea4cf91d54d3e7419f4a5a2b2227220f9fbba172967d03b366def092897726710ccb351b0e39ba931d5f6e12909d69c89d3a0f378e9fbb53e9ca58f56950ca25dc93fbbf60d7dca71876a18345a713051bfa142e02687fccd4ee329b57da81d93a1b3c6680bac19a130366d58f390
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_9 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0xcc602b1449c28180ac5328938cc285bcc05628938cc53144c05c2c158a24e37998a630d80b856288f86c320d1bccc582991082b0170ac511f0c83e1a0a840de662c14c88360c147602fd70ac4d8f840de6632160a64ea20d869180a8eb
  let c2 : ℕ := 0x8588fbce7ceb0e129d7057a1ac1283f571178861d7b107d165852e9d520d30d79c2bc216232f340c442834752457975e09b0c8f65404d01d5836dd5a51cea5f2c5522ca1184bc3d7b314d97ebb0cdf5e31ba4c72c4bcca109bc3bde0f36b868e3709bc3bc567cca0fda8488e86c3081abb88602c743db1dd5b519b47ffc46a47d28071e6c507231233b07127751f54afe52066b47592db5b3494d3dd44e35ed39585654231eb4c2650c50c3bcc8ce9e75c7d0f3d45b1a731d0fbb3b8ba894bc8a08e31168ae71de9382cdd53dc64e6cf9a2479be7e9cce6e16d3116909f1f638ef19d5bacf4c5a2bf85351116e2e16c5d304400b87552d1cff8e6aca01c9ae986902f754bb1e1d4c0cd182c5064052ec7885d4565954935179b9b360189565d1614300033db5db7db4c41b2ac753a5ac81d6f12d769bfc72698f6c6a5d88458c1b252f52d8c5c30f40e7d013e00c7c385cf8f30367559308638d9d0343a945c02bacaee4d1d4f4e59fe1abb6a119bc3d169643d43494c0d466f4c7f03010d8c5f3160160aaeb977a50f712bd8c5dc5308747d1e7b4b340cd9b34aec52d5ebe7ccb21862bcba3d5ebe62ff15184c6e7cc04f690c5a3a003725403d436b1463706c50435633848b0365b85b44874c05d6b51965321aa02ce06236eb035a2d385427fcd18e5db35b54f436c531da0c8dcdfe597234cfd969205e8e157db0cd88cda8059200c3283367d9cdfe6f3fea6c585a030cdb10b90b69b4e0628f1859cd6830ee733853748052f1891428944cf8c0f1890c8d4c68b0aae4101b1554f718a29f5eed0e131ca53d8eb5485a650c85959b6948681624a6e064165f6a0c60f6896c47ff6c6d5504150d6d4c3bc94e4002e2910858e327941d19153b3a624508f44a814bb585c4c71fc76dc9a9e2b2a3676ed936d385
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x198c056289385030158a6512719850b7980ac5127198a628980b8582b1449c4437998a638d80b8582b1449c451b1bccc5322104602e16ab056289268a18481bcd26629932883609d29
  let c3 : ℕ := 0x2bb27430c6cdfa49115fd4cbbe3707f66413905850a75a04219e35a0ab13848f9a2fceb76b36ba7519bb4a01eeacd6cbe61b24220d310e1d4009de8428c5d7456ff54c02b35aee79b385b5b325982c7dd6f3de171ad33db8b8e6bbc04fd844f7e9d430df8084919fcc8784bd7e62d0f7f1998b9b8c3413b13f2ebb84615a6670e1c2bd66d6a1507b2e3f3823306383e77fbb13df5d94bb76bf2941169d37421a0678c6cdfb7d8f4b10845a768108678d6829788d994c16ae3d114217e02982354355003710f36b5aceb1b3ff3ca47db13cb615d68407bab3f2bb39d56cbe620ccbcf18a0fc8a17e86705a2e58d7bf5e07bec6ce3282e2e99b43278171e32e632f283785e5f6d33d76b16565c69c8bb15b83e7cf6d026cdaddd912362e235033db438994c1fb692c383159557574c660c354b2f3b8c448dbc43de26d714d19bdad40145f059b24acc1f8091942470e50e1a14c37e8a3b4383f4a13f45ec26cdaddd915bda7c8f2d0d8c42a2670e13818ff3c10c20dfd6620c6aea4c90a8492ce847dd05ace30c7d214e220cb132cc9315614cb2ca34e3e8e6398e60281ec557e76b12d76f4e7b5d2abe14e1d74c8c19149e2abd7485df5fb5d402bb7983cc60a17b8c3a5ef213f3d3c538767a20cf0e930099892e515636c9299581f166b70db98155fb1a6544af28b7343003ae4c31c3ea24b9878424e717e4c6a2db17078659b27859649e1ba46464088530a2480c47ebb3d327424e517b10dd27531ddc1b1b1f746fd5ae6f58f578b0aedc4de05db17b2530167588089156d8cb19e780f65d146811568837c24c46c0ec889c38259f546da1e039506d436c995a5651557bc12c22455b632c7019e0f581e039146830fca2d66991e91b28b595850831e594653cdac79138ef693a7870af
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x3d079155f84a75da479de5b5d4b676414e422ff9905b53e370300cc64c3a9692df81c65995ea4b70eb80df408db55a4557ed64aa0008c5945a6fdeca25c8d3c42d30c214a25025d60df6027830e0cdf844c56f1890ef9f9aecb6f0a021ac92402dc230980ad6c4e93067e1ad197591a4c80725b02d7030c6146637549386731a284c1eba17e7bf9342b08b185f9a2f5a7a4e07d4e452035567422f4ec2d6c2470e249ee4ae8c35b184d4896aebd456cbdc4ca01e7a55003063db50989f378f14e80ec883cd901360312cf30b89347303b9c31f47a6af1ac2ffc52c02cd174c5a8b4c50d16595e0f419e92ba30223a1bd44c5b13c3ab6ce9bf9741da419213f66321876c3d3c23364e6c1888e30787d483467e96d353b9e3a0421e16d2b6c30e66dd8c68e45293674c08ce68bce2c7d1e11468e9dd6399b437fb13848fc5bb356176b47bf676ed9366161ea743710f5a36b1ab0c3fb3504bbdfbc4b5db860fcb4fae451f78d1a30eb854a0dd023a35853f701473203116458c663984640945e508f5e6c54c92e6080d1cce196dcacac78cfdc051312715ea95cd2e370666ed030eb6c54f16e391f94e752668ec45c2430ed24ed80f16e753238c4645054e55bd5c136b9171252152f5f97307b0638de73e662ce8e754e00328b747bf74398dfb13b6b114a51fa938e673e123ffcf0998df74376bcb6f5c93675e0783ade91a3d625b3817b1b3adb0230c338a4275a6c46b8bbc4505a380a315c1fec0ffab117b20ebec2999f84a75cc90ea1e96771ce3a93722c3ae546cba6586ba6bc4b944e1fa5cc6cd85903dc50848c016e20dfa65703df6e81fa55a1ab9e96409623d80f09569c4dace8d80d40e62a1c894c4f0b7f6fd2f31b3db350389b36b588f9d620f3ac7d29389ba7758b859fae85e7172115682a4dfe209e4bbb13b9c75a98
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_10 := by decide +kernel
  have h4 : P frontier_10 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_11 : List SearchState :=
  decodeFrontier base 8 0xcc602b1449c28180ac5328938cc285d0de6a30158a24e3314c713e1d0de6930158a24e229a8cc53246fa7c3b9d0de602b1449c45351a4cc53288fa7c3a1bcc0562893899451b0c0ee6a34998a62d30d057dbe9f0f17439dcade602b1449c451b24eee6fb51a4cc53264b4f4c15f8fb7d3e1cee56f30158a24e228d92786bc5dcdf6a34998a64c969cb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_11 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_10) : P frontier_11 := by
  let s1 : List SearchState := decodeFrontier base 8 0x6630158a24e140c056299449c66142e86f35180ac5127198a6389f0e86f30158a24e35198a638dd0de602e158a24e3e1a8cc531c8e86f34980ac513e1a8cc5c298c5873a1bcc0513e1a8d2662e14c5337d45589d48a1d0c7c351a4cc5c2984b
  let c1 : ℕ := 0x8d32364ba18ce116ad9adf78f62de4e81383a38e4c9bd9cefa5d32320846839e703360cbb987840a66b205ab4e78f3ce0fa8a51da1726642ba8c8d92ba47482cd9511d3586512e4f36b586ba108d19bb8be3cf943684db44dd8e08cf15ab985ad14c2d604123060be03490693102e6ce135d047998124b0c5725b3d59149d2a3e61d661434bf46c434aa284d80988a31d74058b27b92dfb7c35021b783cc26491c90b6430b5b312807f9422dc9d4bd47a5c02d1430fa4d131f94c598f6330bf53b0b724e1317e514733e5be4f4c51194f478837c927b315ae3a9cf4c5198cd3c44c22c4924f96f93d350148a3db19422d3d3149049bc6a2cd2e627b31c2bc211466a8402027aa1d5c8d0087ab327b5a4892402d9406c28a43714e5cf1019c02d1430826d3f3b3ec94798a40060b71856e28d0f918fe5384c570c9628902d2db06c6922a02ba82d688b2a76458dd576458d953a19400e9297d4cc229419fb0648486cd6ca8a57ab8a9e00075810809d92a213f116b945236416ad3948e7a09e360630c2d63a7668058dc002015067ec189d543d45a4cff35b20cf86c23b87c10e3003a2a3c608c2d36c470525b314ee6f105130339719580f98350a28085030127019af7590238a34c51275912b383c6a5c924d6778c28940cea95fa123cfdcf5aedcdce427ab98e8719951e71b003c2c1138460be2412769314557e0c3427abd644a0249f10749ef899224cc144c009c9900b4c538b36a57e98df5aef157ed6600a80969987eab3ca5f98d330b7e986b48d3012c2d6e353d194db41124b0c5806d62978c96ed674a08024c1ed102d7030d6545194956d7392c317417e2a000c307b725b1614f4a2de1d124c5
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_10 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 13 0x6630158a24e140c056299449c66142e86f35180ac5127198a6389f0e86f30158a24e229a8cc53207207c3a1bcc05628938d46629914823e1dce86f35980ac5127240d4662991492c89f0e86f35980ac5127240ee6a3314c8a499f0de602e160ac5127245207735198a64520ef16f30170ac5148a40ee6a33160a645190de642e158a291481e2ee6a33160a645152de5c2b0f922903c5dcd46632160a645114de5c2b13522903c5dcd46632160a6451f08b5648a40f177351a6cc642c14c9a451f02d
  let c2 : ℕ := 0x27939180976eb28ee611532d3cc241d3e4558e9b151b4240c9a0741218a3a0c6189eb20421512614edd504b44fa3899a215578c4c19cec60647a4808e13a51406d034d7beed4bbd459c797ab524555e8e6604ebce17598434f78fccecf1832caacc9b76fdd6408f8d3913b6df10f5a198157d17b59c6b6f41e7d4eb97e37481325f08f16f017e24ba2f7bab3ba07cf7fcc46c5563775698614e3014e479fea9047d58608c7d8655cd4a7c7d2eb38ea323b339d6edae579f9cab9bab38c053892dad442e200cb942568edc3f9b6cf5f5168efa4dc241374e1fbea3885907f975bb67e199f0f37403898575407e4c6f382abaf6b94e3e53707f381753949b22880b5e75b9440c60e204e527f0bcf792abd63199f0f3738289857508b1432b145a1981e650e6358557e5c4e384ed1d0c7bf51532371120565c11ebd4b140e26d640f8dd13985ad140c0207be132c6c6c8da437e84000b4284665c8d9283ab3b9b0e68711c334c32c428327dae56ae10ddfae8ae56ad1aca51e104adf111456528a79cba972947de384f63235213c72ef19cc3bc86d9c53c4511480b5eba137094ece9bd5411ab7894bf7a9d56b3505c312eec0d5d556c9dfd7ee305159c6907f97c689785c8aaf781927409003dc89857508b1d64834c3d3e31432b25bbf5a8e4139bc8b62d3af4aaca53a612e714802a2214b8dd2039bb640256d8532083f31308795d422e6128b63fb584f8df10f4ddb6c4c240bc3ae90710ddb621639acc6ae61bf55cc1d5fb50611230778ff5fb9e07628b1604256718aed04e7d564843d8a2c54a7d212b43a1bbe6cf52fee61486cec99077a95a51a47890c972876336b5d4325c21ae3a30a98416e054049ede9ba2ef530d392a46517c43d1454436f7137bb0b97b
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x33180ac51270a0602b14ca24e330a174379a8c05628938cc531c4f87437980ac5127114d46629903914823f0c60289392a8235198a6451cd229043618c051272551f8235198a6451cf489148218c051272551f86c11a8cc53228e89148170b051272912a8fc3608d466299143032a45207d2c145489547e1b046a33170a6450c0ab
  let c3 : ℕ := 0x3131d3d7be9b6c45011e1280f9b355bac643ccccaeb3941e1db330f582c0fd4255f7b98691762eb386964886c0a553c3403db563b2945019945aee0ca6e393c1940293f3c37eb13af72422d759854255f7b80b5013af923db3e3516714edb7c5faf39c97ebce6cb331b5b16827b08b6c64809eae4ad4c9e6146372649a1f166ba1931e6d2e2e659a422c72c6d99434f180d186d7e1450255b7a6419d1f3755b9b35734850167556de6d62c7c7e93ffa53803661f8280fc67846d997fce123ec13c5ec72c36e91c4ffa33ea8e3035e9ed3023e332b6835db70e249ee659a682fd02280f71bf8986c0e65b035e78648094255f7b500369117b6b436cf8d0132bba44e249edc1986d163684d6d19b3d08a4420479193593496ad8a72ac6afa9101063a964d78b149599ea154b1786b341301698ead35b0a46c451d1931535731ab565f925e23f3c447914975992101487cefe998975051e5ace3dbd5804e7cfb8d585935b0ebc6f551b965592bbc05fa61e07830dd9adc94d66efdc5b9ec05e311bf6190632e18a631ab013853ab6118ab0b1578f4e427d41e25d1e4898a631abacbcf3bd671853ab61104a63ab478e52ea59c614c6ae3179190c44edb187b579e50330f954f7bfd8e5550b0bf44fb79b7a50192ba02b2216f4e79d5b46a3f56d3be50463fd3b5bcc21565f4a3b0db484697cf0e899b390249861dd098813303a83e0db243de7860fd0b6436d21245e46b493c65e46be240020dbbab3b113a3b48740c96c763036d37552efbd85b52b9f3f162bfa608178387321b40ba028d3f9504c9086e112bb9e75738121d0c8a9efa67a2804e0892e61b4d4ee6124906236eb9e76b167b62ec0600acbe55003bbc509f6a014b15461d944f91295e062c081e21539866cec54874332c52467aca28907af1
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x11efe7a6cec84c5d76d40fad38d4a9d47fde9c5b46b954a4d38d7538b163743817501b32155738859d4846cfa3b88540c8da986476d38e619e88716e781b0986643319dde3381690e2c223be2675f1084a4c7d50de3168746dc23e46b3f3743e238e3cf3db4e480901858c6d680f64058d018a4eba1ec8d4c64291d454ad52fa83acbf35948022450903ea8062667901565639024163681b6fdc465d18342475b59b35552eecd4ac8ce12635948022a32abcca09b352b4842ae36e1ec9102895c958b8f8990a2d5d8c0db4e417861a02abe14933baa8ecaaf1ae9a26548848f1e786b341318afeeb287dbaee01e08751704fdf2328bea1779d9c4752e8441852c78e2c26fbd15470e614ec9db7701a9579190a624de7ec6fa9e0c2ef50e571e483e8204b17e49df57bd9eae1d4d8591c39813173def503e27e3854911ad42426002d1908083a0cfe213e958c5b33a9b0933b65483a016786b3413015e2e17c583aafd8c8441958ee19e1660b16d8c323fd578274b12b440fa2018a164994202040c4498434e4901945f10f5fae6992e2558fd180f0e918478ff3f3f41b651407113e7fe25e6d21f6bc44caecccc992b954588019a591b26bc4480a06ad758859d204e7256a5b1c4320a8063491b060c0174191b483f36c413c2640f501b52e183cd230f31c2521f0d1b3ff2194432434e40d9d5d661d41608b886c9ad1465116725b02ac5a1d1b708535b12c743fa59fb675b5985b034cecf856867a77abf4bf47daecf7c3a46fd1f6bb3c0d985c0bde3ff76c5d7a5100976d01945e6faa800d9a665c44f63deaca03d1b3c523eeec0d7a768c811ebe96c1784f98157414751009216c9fb980ab2c5f0c72e6cd1efd38e79d0e405d67454de9193c446d985e53b9975efa6deadd5
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_11 := by decide +kernel
  have h4 : P frontier_11 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_12 : List SearchState :=
  decodeFrontier base 8 0x198c056289385030160ac532893892662e0e2602c158a64e24d98b856a48c4602c158a64e22998b856a4d2462b0160ac5327598b856a4d248a299a4c05629998b856a7526924510ed6602b14c866933170ad4ea4d248a2a1acc05334998b856a7526924521869

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_12 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_11) : P frontier_12 := by
  let s1 : List SearchState := decodeFrontier base 8 0xcc602b1449c28180ac5328938cc285d0de6a30158a24e3314c71439f4f874399bcd2602e158a24e229a8cc5334732873e9d0de6930170ac5127114e66a3314cc243a08fa77379a4c05c28915327e399a8cc5324947873e9a4a2451f264fc77399a8cc53295245a231970e7d349448a993f1dce66a3314ca5491f0ea5a230c0ae
  let c1 : ℕ := 0xc825b4616b524a102f9d6df1b24aedbf11091b4e6516332650cad9a83193e6d394c8303681e365789dd64b5376daf153be00e4c7211864e534ef88b77cb8fc64bd94c54e30f52e8f7c79b59d48cd652c47dfd49db7638810c8f0db1eb686c85ebad6585782eb61e1d5e120b67840c456539b98b1511b0d1c89d19398484832d72118280b0a41fe446f8381de5e03c32ed3fb298a71a730ce86dd8814964b515fac5975986e9b1c101c60d364b76214a3e8cae656870603e272e31d5c85addae7c1477253748359907f915578b8e413c557e7111d281cb1e4583d6d5c12f3835f6b5794928f16ddc5385cf7c32550d0f4c8e6146fc826c2adbf2c8cac8dde36d42ae551535c35636ccc5ad16c20c206fac1f14801946de05872ebebde0fcdf0c79324a08228d6efdfd43946f2072c7916fefe54929b064d6de0911e4585cc796043660a6ebb127cc04e60291030a32241fa725b1e2d931f638745b23091b217984de1205264bf9b7492d7b214bbc4ebe512815392907ea488d725b30ae80850e6e406dc836503cad94916903defc820f2fe7cb805b3858c6d343e1631b47952b3569ad329ef6f783d590248280a20601694f20ee00c32b6c7c31ab1cbccb2ab066862af6c80290d0f4aadc99213afba400e204efe576c8af80eeeeba4194c4413ae41991708ceace019a747990538ddfa048ea7a0518d02ecd46b503331d2f88630d5ed6541518eeacad6cfb10caaf1902d6587306cc9e766d3a8327899e766d3a827bcc7a6e976c6d6040b414e0d653231938430676183ed4516b9b01a0a96d409ede1ae50984cac5a71b63aebe4e2cc9173a6b4887b9667b59163be3702f20cf543ae866791adf8dad4ec28ba4d28a73b8b0abcdbd13
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_11 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0x198c056289385030160ac5328938cc30580ac53289388a662c0c2602994aa24e26998b04da28c4
  let c2 : ℕ := 0x12aca902ba17f51e24544e9852ff591b413dd788f4941abc4d34e2cded381e36bf56aae59d671842c111171cd79cd15775413b54fac9143c6d1aaace1fd400052fb1a00659a05a1261ce98aaed0f89157c6d780eecbf36914a15803dea6aafe09ee594c6a544b2e681557913c6cc35920aed04ce9c068298f712bb1ab8cd372d713b9338c73114def56d50d40f2daeeae3566ca4e210dba7439192b996fbe7bca3c73b9346421f3a16831804c45780e96631025a0ee6452e29c168450e48c732e6ae674d0e185a62c7b9319580f92cec96e37bacbca319621976c9daa86a0eda72d3e601f300c83a6ea4519ab4651b00311e5ac9dd03f54450002baa10b04fee83c0425d64a902ba16a1014933a50cf86d18cdbcc676709450168e1b0a602f68fbbd433f64c0ddae899977d9b364bbd44967590266300e0765342771433737592cc77d96ea038341425605a0014431ee70031910a425697d9eeee602e3d70074f1094f9a614411694d1133e4492cd22e6ad84ea2ac60685ed54ed26c18d1b4d025590549949972548b5b7abb8319320cf651b4cb8c197917487c32a312b8a375b707092c55994204c03df0d4d38673300f954a53d9ec955eb65193237b571e069420063025a54ec1a5004f0ee99e0204ede163fbb3f3bdba6b022065bdea0fbb1c34fb14bb14818a2bb77e530ec4f143d8ccfccc6e6026d200830285d2850906d3996614ec19fa6026e512081380976c9082294edb4de120929952351986559075b4094acbafefe5496d399779bdb35b9490407eae496f594e53b173246ba60309096eb892fbd983272118099ac455d545149f95722c58ab076710f40454e66d4079a122ca52b0a241fa44fe641b4581b165bdb60ee5fab9198f
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x33180ac51270a0602c158a6512719860b0158a651271348a662c0e26930158a651271268a662c1349941180ac532893a9c451b1a4cc58269325a41a6ac056288d83090431a4cc65ac13a9a4ca1d00642d09cce
  let c3 : ℕ := 0x24e21e3681d07819b3fdab1a323b72bb5114a60491237d64e6cfdd0d75dac0607617b312147fe961cfdac53c1677e0a0d7560476f8de46f147f144fe978d1db886074068fa523bc24e32dff2f7f181fe04fad8181430eb6cc6f8d1a37432b581adb0c3607b5c48f325f3a3b9d76a7439d7777fb5604313a3c2b6a131788536ca9e04b6bebb7da0e4d06ba8480c0dd9113340aeed6e380c42edfd644ba92fc82d72c2ee64bfd5b0f63b31172cdab6164e8140332aedfb05f5d4d5591f495c52fbfe34d55d6756430c4c975386a5e5545f1ee4c0c315d64d2a7b5f65b0eb6dc4ca3dca37c63bd25e95a9325fb252598b0a3716811daf0bbb6b04340bf6673dd66ef884ead7d9c3c42bb4c99d4ecc3ae155cb4f3bcb495fd01519bca37fd900fa5496d0bdfc2831adb2fbf644dd42336a1f3c9344671012a3303766677c937c87446f2f691123b04c030a843358a0e0ce9e8ca5e0510c6809538594e7838b911cf6f3796eb0156929b647294250ef798733c568df0f856a4463d4a3f7ee453df0e3a1c02d19974a37f8514470fbf7580d19bd10ddb02ced71becd413554f187599dd492143939b81f4eccf4c00ca37deddd99dc48f3d7c2ee80e9b97da7549663a7ac7c3bf6e04ecc04f18aedd29ba7244fb5013da4325cc6c285360a9ed4c0dd91126ea549306636cb7a3f6e3bb37d92236e865cb68b0bbefbd630a42ec86fc887c75f14e29945780dfbd7d0a4f2fc10bbdc3cb3663780bb82165a993dde13ceada0b8c192a50a387c31e04c43ba9e54e28004fd90a22b06320a1581ed6d9ca3935429348f58b598a46d7618d87fbe06c0e25b033cb8f4e92e0cb8a7ecdd2c3dd5308b146e75d72d084bb0a9c02d7f13b4de66faca919685f13beb4d33a59950496e4d1ba94a04044c042dcd4c3aab9c10b14bebd379910b046a008b35a1957842c11f134d38b37c460cd8840d04d630aad8
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x10ba5342a622fa1ed5158ed6a868bf1790aa4b60685ed4114fb8a84d8b1eb3037620e3566d754948ed392a7b5d0bf134d38b34035031db20281940298f05fc42673612aeed729a7f81538e7109208418348088b593a07b081099cfc18342a63102a84107cccd68bbb1f344bea5e00aaace2f1573512d7936d1342f8d675c4e10836013b548d6c81e8ab5149376d43e1457014289054986364f9d8ddfad87206d446c359c946052cd0d918452ce6f627cc9d0cb6c846028816b614c260526c79b9b644cd35b93e64bdfc7918c4cd35b16faea12890549344d9e64a902bb0d64a9c5461d3622cc0dd88f5d75184d9e249535593e37eb8184366913e76fe05b46456a1d6c08e4abd3762a8d0cc7de34e2ce134c68c7daa32b4c8e068c60fa38e2c68c7d4823ba84a0dda63ae71cdca1162df3daf40b935a117c6d8b7c455a20309318623e4d3e67d8455ed657b7111515afb5a7f3464846492d5c676a84331a36f496d50ee75ef56f416d22bd7dbbd5eddc68c96ce3dbb33d1ee3531e060019647dc83861496dbd3e2e3fbdbafbd5b1a384521cd455db18faa8e82f54825b38f6ec14a87f882a54c3116802ed2ae5af62a8ddb1b19f66f73cd34e9ac17c7b8d0c38e5932f7fa066ae673ffaf56d82eaad34ce2d10dc4e62e2cd1342c61c569876d38c61c55c58e1e5f494bdffe2c00cecc1ade5d684c3bd36aaf3dd34e800610a36f4616e4d38a48b1f4eb151870ed1549b1ad2d35e2387c26c7df570ef1548a7555c69c764d3aa39c48f6ec14fca8431abc9b6c65815267ccfd61b6ef68611419a00c4a25c1d52ef663c668045cb3165a82920374e6e21ea4e3dae1bf6514ef0ed1ea602e7d44bb49aeb61a802beeac538d69d2c8d89634c44c06cd0df4aa1ab63a9
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_12 := by decide +kernel
  have h4 : P frontier_12 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_13 : List SearchState :=
  decodeFrontier base 10 0x34998c056289386035198c05628938d230598c0582b14ca24e269a8d240998c2602c158a24e269a8d253206cc602e158a24e26910606a34984a63624ac05628934883011da8d2612e14c6c39980ac51269108630351a4c25c298d84739e290e60289348830351a4c25c2990c6c239d10b7d28934608a435d0d46930970a6431b08e55c2d449a304521afa7cba1a8d2612e14c863611c8d

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_13 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_12) : P frontier_13 := by
  let s1 : List SearchState := decodeFrontier base 5 0x6630158a24e140c0582b14ca24e248e8cc5c2690379399bcb056299449c4934998b84d1d1258f379a8b0562893892993c9a4cc5c268e883c79bcb056289248a993c9dcd469331709a3a168ea
  let c1 : ℕ := 0x1450ccf7e4e9a21f30e300530e843723a7a9d84a9371fc8bd6384b34836a851c0bc9736297d82a40ac25fab844037c8746b5b3faf39e577ecda0e68ea160414f61c139054914661a33642ef46c3b650bb483ce9ede163c5c3b8528d94b7f4a13660deef149d0e284d983485fc339dc8ddbcaedcc4f22fe909e56635e52ccd9ee313fa66f6c762927652c29924d9a930a4d146c14fb8f9488340819696d8c78c8938c0a3569c69cd903bc14e171303760667f1acad98b9e634ce1a74fafeee6e62cb7fc667d23f968459e6d9a2451fe1ae1cc14d28e10cacfa10663dc4c96f01722dff443bb6117134e61cd459f016968922a1fab6322729a35c69cd903bfcc8a26713a313e157938063ca414c290343979620c165a8badccdd2039b60c14656eb8a32f5f98b767b50a40aed10cbd436e9f6e17872b8abc0b606e7c450c1e50468b137d0a3e11fcbd7f05a0428c32ca4e62c74e99a95d581bcbd03a81d32a7b5b2201dbe35329c56fd8ad98b23b4e3fa7946536bbe3ffb7cb6035d4ad0d386476c74ccd49481c54267032d28b8c12598b1db0a3a052554357b234738b2334ab200ebd603720a91d3b6bc047c0e36f7ed80f74e907c7ae663dc5b9a70cb90b1d3344cd06b05ba0428ec96052909b6b3888b81526d62fe7d3f642fe8f05844c6d52cb77c08c381fe8e706d0080567006d924a9604ba0a9da8567a9fa334432f40ad0cc7b17a190b1eb897a94a9a6113c473e85ea41ae88c8cc617c613f4d3465ae4dd63a46d60429c8c66d9491487606919a59cf31148760422e696730ab9d4d5d64ab8e2088bd365ac7cccde0552f90ee4d111811d43563e3496b2243da1501221a0074cd008ca91d3e8685454d0c0ed822acc3698e4abd43fd628e2ad0203b50ab14913fbb047a1be1eb9c16334245091ebc01d379174a2e337a1ed5251d348731ecbb25812e1f3
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_12 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0xd26630158a24e180d46630158a24e348c16630160ac51271a8d230998c056289389a43351a4b038df4cc60289389a6a349608631198a55127534997d351a4b053218c68a43998a55127534fa6a34960a64ca18e787295449d4d54228fa6a34960a64ca18e86c2d164ad
  let c2 : ℕ := 0xe2503361ca40740341b62540e6ebe901d06ee32ad89714c1184f379f70b59ef37b4bb62506d40d1ee9eef913efb05f323e40eb8625c54645dcb443282ac5a5d9e3a0428cd585476cd54631b4f6c432b0939d852338541291cf2512dd883b974b0b43da8bf436ca8a9668c6b75e0333cecd99dc895fe6ec6d159d3681c09b0e22b2048e420629e05c712230d435ec7d7e375387709253b473330b04baf1f11674c4351e58648871b23fd3ec5f8d0dcec95ccc5bfdcab505870adcb65ceca44de6b838dabac12cc17cb41b624fcef937b1cb05fbe5894776ec5d104e7c9c4738fbc063fd723880ab1697580328813f9647fc9e20810ec6bacdae0208029c5ec5a91c6a11442e7b033d3342670a02328d10f42e70a8d10c31d830511da742e60d4cd22de070d0922c04e47346d69e033b4d5325fe8a8eddb4761694d4a8de0598408303763543b8580746da8fe9e1117c2a3f62a3ca535ce316520c1021cd6f9d637d30cdfb74614447ced14d46d6a164a8d21392e104ad8f80856cc0cdd4c28d21d0dab847bef771b847bef4e92ef4e1b9016bb46a19ae884d2dd8cd421b468885c0c147b0339a7c2e90ad01da3038845aed1f0ba2a326421923f604fbf6982ed133b817a9341ed1da7819c116dd78f44d4f4fdba8452257e1745781744af05b454b8885d0caebbbb4e3405c118e1b34304b7bf099cf1176246e38bc28e7571422ca893ab0c358fd38072a7c5766f37d1d36a378564d3a9bc5e567fe7172caa00a95e51af00c58d72d598359989eed16dc05cddb6ed67179374d96a8bb0e09b5e4800d5e673e86d30163c660685ed65cf715e5b0e2ecc4d415e68d2a62065ab095902481f333652eeac3814fba7d72b749d843075611e71454383361053aa446069aa3a132f74c38a94a384
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 10 0x6933180ac51270c06a33180ac51271a460b3180b05628938d469184cc602e158a24e2690cd4692c103662b1449a45219a8d25c2c0c46f33158a65126910863b351a4b858229256f33158a24d2210c7636351a4b858299149337998ac5126910863b1849f056a34970b053228d80e525bccc562893488431d89e3e95415a8d25c2c14c8a3f9b0c20e531bccc562890c7627caa0ad4692e160a6451fcd8611f038ed
  let c3 : ℕ := 0x8362ac5b2b8ea7be7bd852f37bf41932c5e3c2dee19d8bb1518f31dd16b80ef41937817ae8cbe21b51338ec91af78ca17de4e3edf50c10ce916b2b62aebd03864ff12b679fdc2265194c87782e2f36bae46b6839542ac5a5d60f46c5e75cf4d18fb16b48dba9445374fc308ae100cdec20ec9e8da16f0f44e134318e46b8cded14fee3c1ed0ed88f6f6e181b580e64ebad38e5d48582badf6d1ed21183e2651dfa4655390b4066cd806ad90ce0cad8a1ab643ac7bdd092b2652ae21003d80abc2080cb26a1b682b8dcec84c64f01babcd6f9d1bd97c5d14385a8101eafd74565405e3b8f6fbeda475020c48d2b1145ae5521305bd8a3303690f9d4abea8273b8c484d95e34614ab8876ac9017a02d96c24ab18745ba8a4325adcec452e4e6aa88118da33d808893acbf041b606c43cd02ebecda01aea247606ff8e0d654176125e2082531c31c7c8ca2b2cdee6ef892508893864aecd83afc9d837b08100a3eef5143c22e224ff92537ba204b27a33be52ab9e66b7e779a6bccbe46333bb66b90e7d2b08282532047ad2b871e4633ae56c258d543293ae794aec13fa11c232d5f2c47140c43893936f24a1c84070298cfccc2af114052152ba33eaae14bfeee512e8ceba05046830f580f4e01ae3076b60f912d61f4bd47e34fb42652c52fb99e3e76304f9605fc2288266891d4408d810f2641c9a0b43718c44e0cd48cd2fd4dfcf02d0c3d221ce4c54711008e976141dffac8071e4c1318af36b64b1eb444b1c6194a7fbc9a8338642202d23471cf4d8220cd9ce55cab4a68271c990fa6abca4422c2c452ddac4484c2dc244bd80b5408d0f48a8a59e0422b91f21e183d616350d04366bd2b3f3a7b8c350b032b67010eea5d9af4ac76c0a1d6b74ce8cc23117743d60116f9
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x4b1413b12d7293d4aef53f44f363590fa5b238dd7acb0800bfc3e3cab16e0398934378b4bcde3eb090b70c10222dcd5341ec4ca4fe0a230ce14a9f4ede15f14dc152be7b2bb9c84699fc1752042c0e720cfd96cba3ceee3b9d8d08289bbf230dbacbb1464fd10d38780188d435e0d064d26fd0d25829b4d4ef1ed89e0184fcebe0bc7b8d3c49f47b5337dd3ffa81418122d2f334193813563be73353d258bf1f818919fe2d44d22088b735185325fd4e65e16705da4b95b2fc770173967589e610cdb1f8ed22e01429c1c9e611c0fbd055f2429113b148050a82c02e802cee1d02b5e1c0d510e5f535f49e7696231356b0857578235ab9157635e4c215ad28c12f7928794f8d0acef008a8121c01df54bce2d2c44ec20e0d35165e0aae0158479c43915ca7a2e0410205e80173b213fa48d1c6063bc90f412d8292395ba4b7e605d15793a47cc3814dc05ce0cf9803be13431d34d7d0057f7d3003ae1c0cc10813b88f0075810831c01d7a183a7d1f53e84074b4c92e2260ae30d6101dcecc94804a24e545c74d80810f25f6fd138f5cca6dc50f2f28ae6a3b76edf0115e2d15b147366e375de75cadefb91498c61a407f041beccb5396841a5dd1566c05be2837638e4fbe6f5185e0723075a0bd5a8ecd563d04c8c20c62bfd904c46d1039ddcc16661d4b92041917f694d0f2faee068418a0713547b56182e8f814f0f25323bdbd33894201bf0b522b933a728c2360aed21a0d1b78ca32e2faea40fd1b78e7b6830efe8ad372dea52a903dcecfad0e3c40d7affd4b509c166918b290b2b48cd8b1c52d2d18e4746e050cb45490f455ebbe5090cb24628fb40adff52d502eba01b462ca88c8cf2d0e383f4193453f37b4979144341831b4b7fdcce2d0900e3e264b922ec55a53ede8de42e01497d6d4cc26f1d11b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_13 := by decide +kernel
  have h4 : P frontier_13 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_14 : List SearchState :=
  decodeFrontier base 7 0x34998c056289386035198c0582b1449c691c2d46630158a551271328a30349606c50da8cc602b14aa24ea7114d258264d89235198c056295449c3a349609d4c9b1056a33180ac52a89389a692c13a993a1b106660d1bcd2582753499441d0d846150504c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_14 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_13) : P frontier_14 := by
  let s1 : List SearchState := decodeFrontier base 12 0x34998c056289386035198c05628938d230598c0582b14ca24e269a8d240998c2602e160ac5127134d469299237433184c0582b1449a43351a4b853248fa773a198c2602c1449a6a34970a64324b20823e9d0df6630980b05149ddcd4692e14c863e2910f823edd0df6630980b05149e40ee6a34970a6431f14987c11d0df6630980b0511fe4f207dbb9a8d25c2990c7c52a1f0474395becc6130160a293c81f6ee6a34970a6431fcf8a5c3e08e86fb5598c260b0160a293c81f6ee72b51a4b85324d0c7f3e2db0f823a1bed5663094527903eddce56a34982b85324d0c7f3e1810f
  let c1 : ℕ := 0x4b00bd9bd8bba075d38672d3db2b5a0c99b8fdb3f31004b3ede33f3cfbfdb080e3f329bfe2d623850db9bb9023b326c9e848b34310314b2f338a7ec7d2cc73ea1d438b293a33ae13bd476b8144eeb950eeadf5356e46ee69fe5d09c5f94fb63385b4d979cb087530dbfe86611fcd8b66277936331daf7244ef899acfa3cf7beb9d8f65313486e69d091d3b80e38bb9879531832bb0ab794323cb1aac236f039f5cec2029c5e3cfb2b781b310086134ac214cdde4c599ae519758148c36d7166bca36fe8b7c0eb8c6dc4440c9484751234c66ddd93b2830819b29b0dbb80e3616955d8d9afebfa5197580a4e40eb8a10df46c4206cdf21d118d7e343df5a6913652b562e8f0a7b67814206cf3a2bdae5552bce876c56c548e4aecac02c3880203aff32a2dc462140420c14b442103b53256c691816bb9c4bd222dcabb9c6d44c44b5324510a15fe439fa6f36d5cda6c410af8934b954a5c6a44caf417035048d0610321278dd7fd4b93ca5c8b82388b9e0b50d464236685a6cc14b5dda262c290b2b750d8cf92d1084368db81439e088bae334068157acccf250605be0085b8e10f8202918b56b370350418daf55f9b48bcb4a4da10a38e4f6854c9f50a4e9d6280562d69e63b158b1c2cd8cca0cb8bedafe4d29181fe0b438f183701830b70ae69d8af74fc16c40cc14c8f3f78d194f574f578f93575f836bbe58f3ce2d22da162b69b3540daf1ffd722e0d4205b31b46722ff5ae82322efe048bfd782d1b3ad52ca57831bcb770c32cee29623c61ea287b31136abaecffc08363184b44114cd0ddc0d410611334b36da78d7308498fbd48e7c2823420c4e6aa58104ed05f85291c4c650fe1085fb00b2f34043d04b304722a5ac5f0b48b213f1c01306e73aa7a06013d15e32db02fc790b0a3055a106805f57d30eb6328055a1066376cc00c2ac1d60487d1ecf36ebad4d
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_13 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0x34998c056289386035198c0582b1449c691c2d46630158a24e229a4b0389a8cc602b1449c3a349608a38dbcd46630158a24e3c9a4b0451d0e5
  let c2 : ℕ := 0x285545c74ee62cc8127491f54bce2a05c7314b5aad51546428b350a5b7e8362df4ab1348122591d85a22488b13ae9046a2ea2ac62b63610436179089a52a2d4b4eeed2d8ad1ec84c12c995e441391a77b73545c74f40f6518b47120651a4371c390307b8b650d21651c75936282018715361c367a7ba3d8b8848d6735ab0a384186c554b36fee3cff4ef336286830c98852f471fba3d8bda0f6c6cf2ce16838565b93f53618566c0a58a364a2ab53cec811008ead9b4c5d4e22a3fd34d4661e65dd4d435378ded5e2d16975816cfe91e08484f75321b7b57fe26574c311b82f52f3975809d08ff7591091479c58554b655c15ab781e16421ccde1956a31cc241ee40c8ad329c3a72eb9891158886ff83120718650a56c32f814d713d5b06fa87bccbae287739e390b806e81c201b84c2271c0f186dc47fd5640923f043d064ce0d05c4412ebb9c74c12d2dc452d04b933ec51ec7cdf62d210830641e4cad6833e2651912113dd8e955c20612130cb24740ad263923903eff6e812d21c47fd04b4052d93314a2f8415947415b311419a1288a24532bddcc201821c0d6cefae1ae310be703b86710c48fc08ff68a6d8b4354152104b4b44311ff5597030611cf8ee7567a377730a28080db50419a1feca2d4c92c62891243f62438e432cb55b38a14b45749067a0cd02b62bbdb4b213485e19c8aded2c84d66cc17a3eba20088e5e45d66cf9216843ac0e9aca20fbec0e9aca016d8cc20282166f54ea8b506685e8329ec19a1ea1d6f816393cf841ebb120b7942219b3b2669d6c420c64ec90897b40b636bee1020325e056372ac3cd02ebecd8a1b10831936f360a8c0a2dc3474e0d0552bbb3281637b081604337b0db29bfe8b4a8f89259bb90b84adc6b245989ec5994fafafb9876339bb1b0fcf329b08
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x6933180ac51270c06a33180b05628938d2385a8cc602b1449c45181a4b0409a8cc56295449c45349606038da8cc5628938924534960a5301c8f86a33158a24e229a4b052a48c072b31449c451b1f0d258295246029998a24e228c8f8692c14a9236180a7
  let c3 : ℕ := 0x25af99a0604d4cfd36b96bf05b70235ec0c120afe2d7b9a57d9196739d268f52ac3af6046ebbe05eec6c6596b02bd37fa8168250f7b9744248ac271d361d3f92235a16c2027115d146530670bdb000041dbea7fb003d84256a71156a6763ecc100b06a4abd80eb0800b002ba17a2efac61c54250f48b92d2c1d2ba72e051965aefac4d6fba0ba0ce000496feb23932a40ae85ff52d7060d3d3ec613d4cd0ad66fbdbe6e9004c49b61310ecd48909087a35334c4c11e27b8a452f80b5da7f8c90c80253503c3f75fad9d3fc6d923c7cfa9d97dd04a0a0bc46d5d0471a7b47be4b43d16830a759eea512fc6e8282d78e71151942133512f86ca8d2af6034e7ba944bf1333b7b4381283fa82f63bdd94f0f417f5fad2ac333e055042b57414b64a79fd944f0dada00a55553a9501ac00dc14b5dd5cbb4bbb08ea9e033e4725f1911c70ddcf6028cf63c1ad41c59d59b0990d98d7386c38123cec1ba6c1d85c946f9a54c9777fdba786ee4ef9d17e12d933c0800eb96d89c4b682eb55a1c330b781e508829c75a3330c303344ea3a1e876101d2d42bfe377621e1694254d2ec751e42b035e169e51c33bb1d5d4f91711987760300ae95c016951e966700062a2d2ee54d90c38c3950d576b847f61342568ead390712c8f31e5aa1b0c4251508d82273d00a004a3cf9d39cb321a2cf7646c10f89ea2c6d685e3c6a0321a3cf134d3e352cd7aff0eb9b968003104763e5a3a226188b03717dced08d22ee15393c16bddf1baab682aba0bb4bb567aaafc6fa93d9e2292bfccf4796cd21e45c1c45282f88ed2ed5f76a2b130ef50ea337b93bb8590ea1e5f05ac00004923feb26a462f481b042b0863ecc108d8e64ad103817edaee73a6cac8810a902b
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xb0ce378f54a9d43221f616095d511e37b5da4d55f5fd5d741f0593ed4c1ee6012eb0e041348cd154e2ea8539fb6c189362a41a850d37339d3ca47b3d5c684198d307815ac3d8a624db1d4d7bce28e82ccb20130b7334d4f2d3d30efb0b636439e432ad0f7d296b6945ef90430f4711eba600091369fa4296195aac712c6b5b0fb4a9d0d73b818bfb635dcd93b1b6abecb9d3ad7d8c94558168418d84904bb6bffb66f2b4a47180d00ec03f7548b30736d623e40da93fd74f2d8d50d04b1c47819507530b427339d3aa18b36b730b1c7339d3f6454c9961c790d95272f3d2bb8fd70b336beed410c1b2a87c95c7454cd3a0feb7f3423b27b5633507744c54618d47114e4dd4e18dbe5698b7f7535336ba16f9854718650aa8fb5135f01edad98d1191672d819d38e4a471cce72ec6e5ae2cea8e74cecc52de2d6aaac6ec0ecee81fc23574607b08936c61e4ed5d121814463530638482bf842f9d83b56f9a42f8f77661c4a4f2efab8e35a56831848d1d89ca160081b08f5c96a9fb2a8f60bd54625723fb2e74b817eccfd88b72626cad088a85834a020a4d8950b06ae1940af6cfb1d2720c1b32c3cbfed50b1232f581e068592c48d5090fd0d848c1320ea818e2fc2b2ca6ce18aa036d73816ab72e9fb4da0553498ec966ba0791581e4b38bd4963275cdc8a9e081483fcdb1ee70c71b2bb20f4717e581a42f9c37131c7b5b2364750a11a8685607b5297ed624a9c03a8d6c0b3e4f823de7b6b629e2d1588b9107acb14b29b808a4351a58d981ec06fcf27992a68502bf8b1162148d12dfcf2b91725ac90fc04f15ae322747165871aa3ed44db57beef82d9dca0360e1ec5ccc4fcc2f151eb80663ad330b603313f125556a51991431818e4a470e4d6a9c48fe4dd1798b1c52d30de2f4d18715aab0
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_14 := by decide +kernel
  have h4 : P frontier_14 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_15 : List SearchState :=
  decodeFrontier base 7 0x34998c056289388a381f8d26630158a24e228e16933184b056289f8a545186d26630958a6513f160a545188d2662e158a27e2c14ca54514af26933158a27e2e160a652a28a6692b144fc792e160a652a2867

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_15 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_14) : P frontier_15 := by
  let s1 : List SearchState := decodeFrontier base 10 0x6933180ac51270c06a33180b05628938d2385a8cc602b14aa24e2651460692c0d8a1b5198c056ab14aa24ea4d14d258299326c515e4d4663015aac52a893a8a692c14c99499b1466a3016aad56295449d4da29e4d25829932933628ed4602b558a551275368a323c9a4b558299329336290f86a3015aac52a893af2692d560a64ca4cd86442580ad52a893a86823e1e4d25aac14c99499b0c865b015aa55127608f8793496ab053265268636190ac
  let c1 : ℕ := 0x428d44bb119c752906a7703f3616b994a52afc9dc184bd7fb68462ff10e094d940cf2dc2e5908655a3a6a5803b3be471294606c77b9a150d963c086f52307e0b28337ffee31d4f2e901cc6e4ddcad7b382fb9085c2c8fdcf2c490bf088a902ba1729e05099148abcccd72cc1f7635da67200c6c6508788fe2f94a45ffcd5f7431645d0fe32dbd3446358f4e1923c06c284a003ae58cec61b36080031424eac3810c56a7115ee425644bbedc432c733f033b0e3558ac2b57f31cbb4c2d68f2deceb1bd35a648f01b74b873264e0511d12ec325a93818e790b33a8d6c364c28c1852d18a4c7afadad21c2f81f348b1d0a3d097fa549b606e61ccaf924e42e45cf6faa5855325fb4edaf2cfd898e81184f18ef8fcf293593494bdfeed3079df26a51f429aa15e36b5e97c923b2330eb4a4728ac61b0bb522c1a98ead684611f4617e3121c2f81b0605892f4c18d602b5b08d4e9a8c6d090a3cebf8307e2fd2dc4f72b50a371476bf290a3ceb7a5aa81684188cf2cfc9b4715cd4d5626f218f186e0d5844875d321c7d2caf8248b603403aeb4e350cfcd7c0f31f88ec2c21c030675aedf06bdcad4c97d93de93fd25466f01b6ab2a34948ee59a9fa4ecb5aac44d81f083301b04bd0306e1ece3b0111f2410cd5e22f4f09e1fa148decc44c94c98fc0d9433ca0fc9a059cde95b485475aac44e59a8e13d8f4966c3e4519b2532f4f1614744edddd01b6abe24ce5c9904ba5450ecf81b0fab73304becb30561466fcf47b810e57ecb74b7a6b1113966aee5795da07c934377b3604854e5d313635e42636fbb1b833aaf24bd0847ac066f6cdc2ef844ce8127006dece0cf008806d36f3d646831a7031e0724ce8a9b0593f0355d0daafb94db0c7812293515c04eb212914607da14c318bee6c38b9030cd52f7b548bb5a118b607ed04f270ac7d1e
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_14 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x6933180ac51270c06a33180b8582b1449c69202de6a33180b05628938d25c204d46630160ac5328938de692e1036a33180b056289386c6f34970a6411a8cc602c158a24e265bcd25c298d882be1ccd46430160ac51275bcd25cae14c993f9b1287c3a1ccd4582b1449d3e379a4c85cae14c993f9b129732c158a24e9f2b2fc74379a4c85cae14c99401fcd8621d028d0
  let c2 : ℕ := 0x8d5512962a451d6ae5a49e343ae92a007846025add6979c1b41d4a4271244eea13166d8b5ebed8d7eaff5274d8a12960d1d671765b6e4ec4562095eb58c356863d3735a5ab475aac44c4eea1b21233b68781fe3c4b5aa03544eea1766451d0db3401e278a80ae958305458cd5fe3c4b115a1a777d424aa6d7c255e8bae999390c226a0401b54685b0805b3425a8ec1e2dde1685454bb4acbd3fb8158942a160154d623c30eb5e15d4d7030c080cd1efede8804fece810eae81d54cb205e1779715a8c6f4cf6295f6671325c313a80345d1d6e78f42b59c228d6c1558d5112a3a1785d6335511ea4b3fc7ccf2fa2d08d19ca14c8d154a6f99c80460632808ac582eb5e167195381e3a5402a56e9b88f6c1d0ebede172a909c38ce967bc3898c46cea73ed2f7eaed59ca63ab670e6ae3198d181a453c3b293a9c7fbf05a1623aceb9d39c39038f752d8db0d0920bca638e885424647d7db847ffd781574fbd4d8613ce8c6c16f3372e9fb4d810cbd9c1d6c07d26318446dc2f6cc0010e80ac974ddac256846118bfb4bdc763dd93e48fd720b8531d50dfe75bb64d3642834b9dcfb75098ceb1d186c3eacd801093a46ee509456cbb94272920b3ad458681b0b37b0eb83cb36061a2c4e7967532700655a2e773ed504363ceb52539534bb745e2f6f4d5d584fd2c4eb4ad570ce5ddd1a1e027530c3e45ce145d464c91d421546c0eaddc74b1740e002634a4711a86e70b6bc212307b1bfb3742c2eb2a1412d611ce2600711a1e2637333f71d7490ba475bd291c463a80174a0ce82106049cca7811ecf554ca0c2106048e96864f7a371c3fcb1dbf9e306b1e4bb85b043062b564c28ca0d54d51fb4fecbac1103d0f7c18711a4ddcad4b6bc35dea52a55d5ece34f39e3b4
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x6933180ac51270c06a33180b8582b1449c69202f274379a8cc602c158a24e34970a13a1bcd46630160ac51270e86c1a3c9a4b81f308de6a33180b056289386c1e0d1e4d25c1d07cb2c11bcd4602c1449c360d1e4d25c1d07c3c499a8c05828938601a411e4d25c1d07c3c39da8b051271268a1a411e4d25c294e8601f0f0e9
  let c3 : ℕ := 0x84379f728e57908a4690bc5cca5575ca395e420ad63cff255e5c91b2bfe267f360c463c63fd8e688b532648cb862edd7afb6352a7a083040062c2078f22e0100305894276465b2b730c2a50eeb2eb4ca116ce59fa9c061edea7de63ca387b5cbdc425d4ba68f82797a45b0b33938e579f5e898bbe12dff84e05cb365ca05e0053a2aee75aa7fb622ee02cd16ec90919b7384433f5e40d49432e495e4a4d759c3ea412cc1b213b104e42abb9c3bfd173ecbd2781e45ebb9c394d6257ad990a1efe1e00cbe062490d28d390816c992820285f293763330740c5ca7d884d2d035093154d8e7dade5f8ff4b5dc03438c1b2a83831d33935aa71030343be1f0d420b422e12a223435b805669fb771e8350e0cb056e2516c9e46b66766c830880ad15c042dfd44c1af1f034e82ccf2dd945722e08ef80d2eb0e573a0e3a05c3764615c3544a53a028a8c195d93afc8d4e4ca87500204cffe00e434b6dd9ba402e032ec8c656220ba739a88bba2f053504bba5d910084341bea0056f2506e010a88bba2924a00d0b35a7833ad32dc32d22d8ad5e7d09ba3b8424e46576431158a360631420822ecd1d9000c80aa46b732dba08d4c4ce9d91d38d56a9ce59d61c05ca2720179d8088c6807cd16ce4fa950b64f7453f6bae3cc473a96b5eec51fe2d68226ef838c6539322b2624e5e67074d2aeb8d5b61094a3ea84673b0821310a96018ad8d848e43ad5b617917372610a0e2a02b8c8820b50a96b8579107a016e15e4410a35587afb4badccf8497a3152dba456e2ec60a808c5ce1d3d0e5bf039312b2107a8d4a132f96daefedf8635282963d627ed057f0e808c562462ceb856bb9e3a022866ba5e8a1e5087677132e2efeaca168b7fb5ab37b924eedfee322d13bf5b7fb
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x300108ab294c74e18f0d674f967bb45b7017b73a4bec694ec9c3543e50a7c4d34e2ce22e00000ae852cb2eb12baf401a812a2784ac441f99a0a0b7c50b031d7c34fac52dcec60e4da80a5ab04d1bbb2a22f5d16d813204e8dac002352343d535b350c9a22956db08d44d3939653b741f7d50e3f84a91078393742f56d91782c2078861edd48b663e48ed71c6ab9038c30ee23d164b315b819588a9805b362586ce822e0885cd522174a438f9030fe939fb7f6cb02536114d584626a421f4c108606004d0c481f37885400ba53130b88fa4c54c6a2421d326101d2d54d0405964a862c840323d0cfdf8cc570b9bbf4b3bb7a794a1500d5a5c98b35e8eefaa52cc5325e1fa551720bf1f56cb33b2c218761b263e73ba7d50048b4c634ee69cc2fa6c885fe8c9da652d0830ea00c15c0c324b0847d0654d730a342cd4c179790d89d38bcd64d10fab5eb967154f50ad9dcd43028c7839433cc524b233a203481e11eba55d7c91e73306fac930a98af24f75d0651dd43de950a40f507d1d4c11eec5eafa52d792e28d18cc463d10f63d8cc3d3052d541451d9d52d541e776e8c94cb7eeb54a3cf04b1c306e99fa50f479505123b4b640e98f503d774b5ba592bd5350c1be0f6c978ff8651c3147b9cea12d5c54060c1e824c2aba610cb07be942b08315b12dff76ee282129dd4c5e249ed01dbb8a3150ade19332367eea2f10e60b0c5c20c874c9fc2a52d34080e4c7a6cf17018c2fa6cb1082043e87d1e5c541034263d73545a315e108fa432a9a920d1a92cc01d81a17b5d808217f7d700c7cc08fc9fe02b5aa71d310393ff415d85e461e8610c3729461e946c3922088407aee748b20b75ebede6414c8adcd060eedf52c5cad22d8afd088492d10213f247e163cf87b02b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_15 := by decide +kernel
  have h4 : P frontier_15 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_16 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_16 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_15) : P frontier_16 := by
  let s1 : List SearchState := decodeFrontier base 4 0x34998c056289388a381f8d2602b14aa236481bc8a1e1c8fc692c158a2903794a8a1e14afc6a34958a29037960a5450f0a6
  let c1 : ℕ := 0x10cd658ada30acfe2134b4a8f3adcd79a4b133f3b205d0715535f3ba79173e99870b6f4f00b1c551c5460564efb0cbd53b9844fd4e8a5133f3b93b2e43a29b1133fa5188abdd565714f5548a1b8e95b0d77396c357af84a80ae919b7cb16c84f9700d77b21b25d5075eba910993004222cb303bc7a108f685ae91c554d7cf62c17009033025d3b977695943746c6400944a2409b2565ee7024cdc5ea2a3f67604d326b000c42c09fb7d9d8a4b7630302656eb923bf12d655a1aba79081301c5b55875efa94efe979642236ae95db8e0222b7366ef5e761e8c5ba46cc157a075d512b7f4bea3e8b876329d77a6f1c23022047748ec6ec32e50d6d4eb8da558bcb73a4b3131b77d0d5c0c3b02dbd1ebd3e26b1b4351431535b45d51e5e9e562b5395b545c402a6d10d531eeb1e7d5ea62c50ac34c0603500274f92a5d57d500a90a923488e5b604c81d64617cf0d0edd4e4ca8f93a0e3094f9a160d2e73b0d4c1213ac0007940194e4fcec81e0579f277e0ec8c194019600a986eebe04158051311c338448d8b1ec50a98c344ebc798a3c3b238b63dbd8174cc0611908a8a918393f44d6d96db0d4e0c858a1888b5670d0d4603918c2d1f4054a9e835c3618e85002a70d383b65d5153c343b50e1ae345f058050c1080019960c040222545c741173d50b934d38b36e4f902590842c11545c743e76680258070f0d59471c3450a9182060065184096024253596fe69b5310ffc34795540180c0f96a756d4ed500a14d0c89496e03901893e96f918fea551e5ceec5c230e9f599954aedacc339da08536a309318a0ba1b8930e1ab8c4430217d3913433e9a4b2c3196fd4db53df380ba8bf486302c37d126b3e3933433634865d2cb3e18466a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_15 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 3 0x1a4cc602b14ca24e228613e6f30d266c495acd26630160ac5127114309f37986a6499b146662b1448a184f9bcd361b0570b05326d266c310f8ad
  let c2 : ℕ := 0x312cdd476d025da439f3241d8c91b4c385f23b0e41a1c4fec757816c84e875db770494c40cdf91500bcec1d0711ae45c43518280ab1e18e2239bc8de94c6594a8da1d80995b1a77d8f26c3cef5092e3f3d69e3cb2d3761189008165586de25310a18fcf843756868c8b14adc2c70e6186f52e16e00f4ce0d2a8d75ef14e391cbcc885ce0e8c9da7f186e08cbcd00c02920896d02f24a8fd9d8a4b137f5632f9c5e763c9983deb3635b8668beb0e350b3623e7c81526b043ba07a0b1639c8d6d570914f19b0d4c25238359ab909f05419514bb85b62ac9e46ccbadd9425c2ce9614637cb3019b5ac48fb3410f5100b42c037b85b9e6455a8d4ea5302ec519b9bbcb5f15d18cc008258d618dc9e8acecce9196a9d8c37612353a76466d617d415703425f2e7161a056bfd3ab300b1b39c586754230f2c47a9454714d61b9bb35e0e90a30092ee54f4ccaecf4f80d7cd199c2bb3d38d410f510600b94c4db5acecd4f39c4ef23a3832c632d6151676043453e530545614f3063af246c0acfc2204f046ec42fce2036c51fc81393315426020ea0b97aa8333884734c485325e1e546efbfa3747862bf54d0e881422ebc6c1d0813e5d120e8e4de9f5ba53130b88fa6a3aa421d324e91a95a8545940cc81348e30e46f95ba4b88f6442cb0e4f60f9204e8e4d43a968e9180922ba5bd1ee00cfb9594c2b0a37fa979d8f55e9e0ab70c5ba6c9da7aea2cb183cc3e20bea4931d3485707448c088106eda53eb73a4b34813204e4e6170d1e0ea89a83454595698b1c639ce6131222f4732e57cd71192155172897d52286d18f9205d1e18acd1e0e881422e95b3e125e8c5ba4b4c157a3e074c010895171d2931d40bcce8814202542e4d34f99136e9
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let c3 : ℕ := 0x2a3f2579a4baab2f52afc976ee409f64a8dd809b0c04ed8aca08ee76bb1b3e1656d426391ddf3b13b19b3a049406c4542e4e94ec2809e126b
  have e3 : runPacked dictionary 7 8 9 46 c3 s2 = frontier_16 := by decide +kernel
  have h3 : P frontier_16 := preserve_packed_eq P keep e3 h2
  exact h3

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
  have p11 : P frontier_11 := group_11 P keep p10
  have p12 : P frontier_12 := group_12 P keep p11
  have p13 : P frontier_13 := group_13 P keep p12
  have p14 : P frontier_14 := group_14 P keep p13
  have p15 : P frontier_15 := group_15 P keep p14
  have p16 : P frontier_16 := group_16 P keep p15
  exact p16
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (25662 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true)
    (color0 : w 192 = false)
    (color1 : w 162 = false) : False :=
  board_of_seeded_replay no3 hit19 first last 25662 base support (by decide +kernel)
    decisions (by
      intro t ht
      simp only [decisions, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide, color0⟩
      · exact ⟨by decide, color1⟩) replay

end Board25662

end Green14W319R3H3

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H3_R1.H4 := by
  intro w hw color192 color162
  rcases hw with ⟨first, last, support, no3, hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192 color162
