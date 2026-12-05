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
  0xe1f31acc61bc49aa2d1944b358df03d653ff4a9631a7ac979bbc503cd79e31487de6472f822c7e59b1878c35896e296f7a3c7bd85836f391adbb2380cd138a1bfee1731d6e9731c7840800e3a778,
  0x99770df7e7320389efc61a89c2af7706565ca37e1b19c37d573f6782ea26349bb7be913775d8948f870924264bf19470aaba8b925ae0cc9e8ea4be0bf15388c842e166fd3125c6c786a75567d064,
  0x3420dd389474d383710145e9cf4341234755c41a3c6e5b7c3bcb26eeee2bbd4b598c6238bb936250d8dfb8b974399146f77745d80e5f192bd4a054dcb6ea190f640d6d2b55e89ece336e7b81bba8,
  0x18b0b9b7d70764832170e4bbe2af24c9a110f17515a19cf041dea3d2d916588e43cc8e4a93334c67096b03ab60a8edb3056a89fe10e885c42789e790ae5b78b5f46d31dbc6603201657012100aec,
  0x99223b10a86282df4daa4030a68484180eac7421ed0c7380ee026f92d993e46740d5f0437290667a8add8409c769b038605d823d667327783748f99919109b3c3ddfa9c70dc0243c4d483214838e,
  0x1db0747866e3225171c3847bfdc46520a69d1be781b35d648a093b88d2c5ec1a5df3bd35e88c5058ca7391b47bb32616a08d0245e3c6f51bb8b783b2912863db92c48470217c6db12387778f5c08,
  0x39b17187bc3aee16c1a9e62cc564520d88fa2fa0f3dd06bb8f354e81cc0dee263105c87dea0f3d57920fb8a3bcddc421c8e92234e24f0ae15cf937c81640b042f0dd337519b0c9c57522f0f1c738,
  0x7913919b80cbb658325547c9b33b00e8a130f635b7a9454689e14e69d749fe4411cd06e38b372f85c27cd31e4f924388a8443c3faf057626789c544b2128f1e73a24892407718988e24709740900,
  0x1e40c4842c203df95cca394f6e23e119c4d22390d73c3d8eca063c29d30af04ed2308c306062dce2eeec6e631e783f3cd11ec67c2348e9034308970732bd23477b2d113d496a1dae4b6f5ebb5068,
  0x106874c36e1b44caa0d0af834f126075030fc8ade0dceac113288e4b889916a53523a1b90606fe1e541c9ee6e0c703329d6809fb3a19cfcb8a4e526e126872030adefd28e8f90ca5ce26a519c4a9,
  0x26511808ba3ee184f2338cbbcf901c2720d8f2a78f3799b6089737699989a63d01196eee8faf6071036d94348e942f1c98cbc5861da0e5c6042c610f8793835ba7b0048823e2b1148518005a8244,
  0x3ca9d78c2a4562220f705a423c0e506466e2f577a43c9de0acf35a4ac814429084452210f427973c59c40dd4660308979498048e22b8b9051e2311186e977192098e3c33195cc814ec20c8e585a1,
  0x23d91a86f635599c47bdeb4f2b66b33298b699646321e8c024b72398f003a41ace416e021b8f0270fb7f13be99f3d41c24ba25b52678f9871026d127dcde38b07d7bbbc2d8c8c4c5c62891338848,
  0x5b3abb94aaa0e5041cbce486d8369972094047e23d0fc04be1c1e495d5244d1f97c4bd15e3edef666b26d3d084c32514948e82ff17c08a441c1e80e3f19eea74bca41c706144c915a82638e244e6,
  0x79d3c25c76ceb6259f3cf5674a32b16d8b685b22cc934894637d1b6070a672f7f7873c29c58c944fa26f13648aa39c9938c285e127812d088a2bc123079437dc53afc4c763a8f817b6bdad8a2c49,
  0x82f33a5764a5d52128e13749a748e2234f5876832198b4a104f82561108312188c5052026e922a8fd3915b9ace05b6278915687b41c1e88af45022770d5c57c272119dcc292f4778ef46ee3750de,
  0xa4b51ee8eb2286f4abc15d29123851bb0c745f72f6976ca363841ba8ca437f4aba42cc85e02da76522e0d6e0b3f59ba99d1668a73c19dc0eb85031bf8d144fa1e60cdf2838dfbb9dcfc7723871bc,
  0x31b9874bd8576277936c9324431360942e734bfa464809bf4df96f4377d912b23470234510685b3d89e60e2863b2df9638a5051326492588763d41b40d6468633b18f8b004d6226110066772b738,
  0x5842bc53989aa4c922a51506d6309982cbd630b0d2067030dc77dcdee0ae775db90b426e0eaf7678231e18b0c475a8a90532e7a9]

private def base : ℕ := 0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
private def decisions : List (ℕ × Bool) := [(192, false), (162, true)]
private def frontier_0 : List SearchState := seedInitial base decisions

private def frontier_1 : List SearchState :=
  decodeFrontier base 7 0xc86028841602b0e8c8510c4c03a18190ac510c6e66a1d190ac511806473348e8d4642b14460195cca63a351a4c856288c033439f4f2731d9d0d46932158a651180a8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_1 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_0) : P frontier_1 := by
  let s1 : List SearchState := decodeFrontier base 9 0x190c051082c03a321442130050c8511d0434d1d990a23a0a0444d15990a23b1d05022a688e4364288ec742b0a0664d10c7ac8511d8e856238a0675c2991043863e198c8511dcec74399588e3d140388e5c220870c7c33190a6511dcec74399588e3d140386f
  let c1 : ℕ := 0x42e19d1a33a75539e4e66c5dd40cc570dcf3e1bb455410ea0c7cf567491e4e9cc835f5d8bbe804963f8b2abc47f0aff36cf043e42c7d76c217c36cf5db085f29ce0c7f86cb6f11fc124d39401b4dbcfdb37f735a762f06e38ddb5fee0e6cda9cdb3e598e37a730cbc47f2db5dbecbeeb99b67750f4c2c3f6f3ed8caacf91fb0c75200dd50af7793727492a7937c0157504084335af5de400306123e10bf5d00724f57c89b8e375e301440b000890abfe2cc810a57575d78be1b934c97930aff6f6555eb39410c8a5d2848f842fd76e12b304583d43538569597dee4870f9a4c70878bb0ec4aacbd8c490c094fb2e32f42aec19d7fb086257514f90b1f2a927d4634ccbd852f4ca7067d464cbec21aa780709306208c740f05674b0a832da0cfef05bd59d8422c1664e5ccbd6743a480900531bd8b9d45b83e59d92d33b85d32a2db0cb0b0f36cf2ab6763102473e4e5ace0c0ed458c60d3e0bbdbadf5a94793cc64f71e220e720cf2fb4831e06aa2046bb8683675451c1806b42ef683803b82a964aacf91222438ed4c9acfeef51d314b803b800c16592ab3e4490d1cbc674e890d1ad88ed4ef53fbdeb6eb8e37793623b53e24e92f7ba5b68387490de9ec4d4cb8c6d1aa37e2ca6f3965bf6c30121bfca4199da9492ef8aae19d8c31edb3751571aa2637c736eb7d698f1ec80390dfe39abb852fa135a732f9f52f307b2cafa1bc5520f703c04eb321dd637f2abfe3e5b85695d54aad94cd9f4b7807b8aa2026fe71ccb0b9116e7dd69c559d307d43af018b0ab7eec1c83c7b0e97b05bcd365326b534c5631df2e90f88f58ff8e3ef88cc97ebdac3ac80ab77690efaa9f5ea4a0586acbd2c6fb8217f3fb07bcf5f8a60d7c5af5dbcf29bbc443025314e384b3533fbbd741b5342af114aad3cf899db533fbbd53ce30f52cc31eec1c82c4c7a93fb0b75555793f92c386f0094e921834315b6d336e107
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_0 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0xc86028841601d190a2109802864288e821a68ec5a2b32144883a0a0854d218ec561f32144883a168782829d34762b13c7cc8512210c742d0f050541587cc8512210c742d13c9a3c140384b
  let c2 : ℕ := 0xa9630cd0c914509b233367513dff5c77d6e40b0c75da3beb6594868c1864f990666e6b4d6695a4b242f7d14bd1b2ab0c721badbd5a6a6f4d1935e66513307d4b34d1932410d41fb5130874d193365d90846d202404086a6f46c64c4045193166f65559569300e0246026d61d7540e10bc865c52eeaf5df599604210bc1108865c3038aaca045420c05b17468ef5584b261f735db3e7507efa93a0c3fbb76f54fb66b73c43766622efe2cbd34358249c6cadd5b7588c1391d5c23957c020b984b4fbe4183abd4fee8dda32e308df7add74600011d52e5633528b22e57969595551635b3a737e33a80b94e2b73754bb3c90e8da73b094d8b7a6c250c302f0d9b5611834399b40bd438079c6dcc90de2efd0b7150865090f08edd302c224342da26dcd94f10f4dbc3b42fb0b561269c46d8bb3e793a730484bd13bc3a6318ef04f55dd3d53eed02dbe5559d39b3b739d3c43343743424c412ed2f7f4d3580e1824b3648e98e37d265ad895fa108534d82fea58c5da9492e29ae60b78b793193e13585b6310c47ef50acde4d88ef2c11698a46d94bd659dd35093d0abf591eb005e65d31bc64ef97560b79308666cf167668f80bc8031d41fb3a04395327d6906b7324c03dc5f8406bdc59dd496b396e1045a706c636cdd4594b1eb5649ac54d8f3c915d6290ebe60b78b793371fb632abdb87882abd35329c90c64d62315b4099a30c5faedd16ef243675e9b635b32cff6d1f2bbf1fb8fb7a0b2147c03dc5f596dcc7ef50317566d6c399ba737937cb77599a359b754419d7e3d768d7553910e330dbb69cedd58bf67490f978077a3736a7371f9969ccaeffe2db0cb3fcb1fcaefc013969cd16e931c851f00cf9dc5f5a762fe4c90dd53a257bae66d02f519d7a6d8d6ce38690a82f4946371f372720cfe472638dfe2f6ebddae0b6dd56f658c00113b5165b736627755f3599a31a32c
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x190c051082c03a3214421300ec3c1432144883a05885601d8e661218a190a2441d07a3c0b18ec03b1849a431432144883a1cc7a3c0b190d63b18486286f32144883a1cc9a3d1e058aa
  let c3 : ℕ := 0x340f2212e6d42b02c30e4d30065ad8f3f5acb031755a155438007a8926b63cfb750afacb9557d8d9dc6f51fb62392f0e02f0e46b3cb0c47ef52fd422c3763b4956899b4d2e5cda115b006f50c7d985163fb426f6550c244a2cbad225e2e569a6f7b0c47ef539ada127b3c5d52a4b24aab983059552227b5e15b042a1ae600c03f154142da3756cbad225e2e69969c23596d9da50acb19cb2d72d157c4934c6f593dd4316676eca924e81152bdfa0744a6d6920aa6dacf930b45524ed8caad0add1aa4319835e612d1bc2e8d2e3fa34834c870bdf32708d327ce1c020f7213f49345b80311b205a1f6dc6d6ff942bc234576c5d157476ddf717c09db87ff37b65002ce96db84571151484fc63bcbb3da2f71947a7a93269ed6cfd2d6ddda9602daac31dcc296f6ddc63014aea8cbad24d6cd15cebb5f16cc2ebcc10bd5177d8d96f7a9a54c0b6e80b57c2e9c2ebc019b36ab5b39863062f92d365f3a92ebc0a750ae36e6db5be62a4472b3c4bb3d797e3163f61132ecf5e38650bad6cdc2e90dc72dfad01484b0bae514ad784266f5102f11942e35b30b1f8e376f79a98f9110ed36e36c36f40142e15a2521435c0fd144dc2f7136442714932645463bdcad1124c3b62c90b8ebafd5774c2a5ea4bad45224935b392942e302630d2d3acd63bf483ce11be87e1e40411b3840084fd34d321e581812a538311ba0a7762c4d5b588e3159396b4c6ff8686e42f4963cf96b2bdf7807c3b0436cfe863110d8b20f73493be224227b166eabfad6843655baaf28808e61b1ad03cbb24421d5324b22e84216f7adda368a69a76ddd991fbd45a3049c7d092d16e5acbd5a402f9e69b5a1049c5d124c6821a2400b9d032e5d50867195564dbda6856710c5d36ddd39651c5db7a545c45bdca63cc92c7a89233c066d0e4fbdc53ed1058b95a65acda5d319de29de01cbd233
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x158c310f5cdc61cbb25267d523834694452158eb0d91a09605b524c1653bf6e5ce42388d117c97960c72b155a6828881a2f6eb6d1190afac353272767d5b4aba0f835630f7709a54e18690846dd33250ede5ca0c68835adb1cb5ebdd3f430631231cb434417c936eec29ac1cb93749320c4d8c5dd27284d89b93676d1c3c18953d5e96534b0f60d1cbac6b6e2a4dbb4298c1c10846e0f548cddc63096e8c6a7dcc60df65493cb2829a791ed425524f209d114c7ec31d48f3a231ea4b3dff32b07bb672560bb8f641cf8cca2b92d266a4e4533c62521e8c5b83cb1b3cd4a1e56263ce88c7883f89acb6d2d5acfcf4b6dd1e88ac7006f732bf9f2e988283cf06826288c7b6cd1ad8f3dd1ce45dec34b6233d46b07b18a76d917719135ad2e30b07bdb87c42058ba54910571b0f76382efe4b8d36b5a8b879e2d3914ba0986b44081b0d2ff9b86b660bb2318d96d189afa4c52dad2ebb4bec1a02e3d9324c6203ad3284d2e6b708e92c9ce72f2ae33ac7ae220df6c092e625adec32db21370c64b2e31026e79e10bc8ad8cbc4dcac01c2cb0ebca1378b7056da17bf04903b09b5545adad9ac3ad72ea918b6332209b26bbb555be48b711a1fb1746ed4ac393ee3826d8ad1517cf0abad3dfb062fb220abb53485a0e1df5602e0501440b8d093c32c5f3d44d0a959650d8e370ab32398534e2ad4532338073d3aca5b8e37746c266d02f502ebe9dd330b30065ac64ce51eb372745b0cba57ced2eddddc4655b545aa7d68cf03711eb99b46bd440ba77deeab9b717756d2251799a93a733cb973bc7eb8e222187923c431dc88b1557d70308ecd1b74cd50790d09b26bd330470afbe564f4cee998ebad55531bc89bd4b45831a2c07edd06ec001155a20e4fb2e30cb3807da32e3a4c7d030170ef4cc187ed9964ec37155431a209b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_1 := by decide +kernel
  have h4 : P frontier_1 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_2 : List SearchState :=
  decodeFrontier base 7 0x190c051082c0561d190a2189807436188c0c856288a360218e8623032158a236149146a30138743132158a2431b0c56a2e138743145190ac51218d8533513874311407d14642e158a2431b0c7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_2 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_1) : P frontier_2 := by
  let s1 : List SearchState := decodeFrontier base 9 0x32180a210580ac3a3214431300e860642b14431c51ccd43a32158a230108e66b351a4748a32158a23014ae66ab51a4748a35990ac51180a673348e8628a359aac856288c043b99a492441d8e9146b35590ac51188c064399a4923b451acd5642b144883118089
  let c1 : ℕ := 0x4e3a8773d60bb8ca1c60bb651147e77ab8cad4a2e2cb43878d1f9d013e4843bd272831cf4317c105c1255204cc313339db6c0d579622717986a3c0c4c1f07cca5a51f9da10c68507343b4e334bca50970c52ac78de94c9c1cd12da6e06f56dbe7c78d21eb014db176609cc311a521943263c431481e3c687b40626cc13a519add4456c698608d4554c7ec69f6bb4d2e4d9db255f154c4d1a729f0d2cf51c4dba01a5206cd0ef2831a20d440411336d61ac9ca6b739ca1e883cebbb4bec41ca5d68edde8cfece81b2298cfb69475650075338d221d3956060e5875919f530d0b313582ee0bec41cadb871c2089bdd30687746f52acc4dd2728c98921d764b46441d247289425f50b2f232b233d306e04d7c8e5e57b67a0d268b5165e27a314a96131e362575323d344cdc1b5484f47bf509731601c256f3d11482c352575177af4a90478c7c8250dab21a1cf47ef53faf49ca5a688beccad84da12a5b009c97c15097c8d4e2c60e846888cc6c92a3cf70737025430a8e96e4a9c6b24b0e97660dd41c52269552d6b46908cabe0c62688312a2cca5b53c634c411fb106fb5110f196a6a6e32969626f841d48a1ca2b244cd896b431755bb8d36a4a9cac9588df51654735d45df9b5cbd44734d36b56110c3350416b46520b2666f2902f522870090e3cf7073e47b5c652d073183791ed7317f4a90730688fe6828614d2f10f3dcf6c68a0690c4a8b2c13e5d57ac3059881ad4523cc60d28cc5fdae280f7732a303868f6c48d4ae5de5988c4bd4b1eded0ec82a41cd4b3d62f23b644dca9e618208042d150d49eae1f04dca1c34be28343da0960ebfeb015fd99b40b0c5d996a00a3ba30eb105c15a57962da6e32944d00f84f48f90d329e61a05856365b07381b
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_1 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x32180a210580ac3a3214431300e8623032158a220d809c3a18190ac511888453218ec6c1e37990ac51270c44629d4c861837990ac51270d862230d10c5c219bcc8612b1449c361888c301a9710c6f32184ac51270d862230c02b
  let c2 : ℕ := 0x370313760969b3563a38db5b0c58deb7f9b815b5b5e5596a8b98cbc31b017679795dd2d3aeb017431a7bb0942d315b20106093760831254eae5831513843c89e5388dd6bb6444eedb00c48162bbe8f2ce0ee3f90c738cc5693bb7a2c0d2de55944038c897c3e648ad143f1ee127de9a5b5db20ef29b1139ab6177ecee5c2137b7f846d197fb9f7bb62ecdedf9910ac2610609517699c55d42fa2c8d5eac14cdedf21dec218d60c7c44de9a5b5dbec4a6e35c1b19499e177bec4b19d72e0aa8cde7d6dde393828bb3437a6c1ddb371163a4ef9d4e8aed9a130e39c369306a2b37b7c80a565242db2ab8fe79a8ad6d82471b38a34e61e2c86b50c81f31624a630f0c81d2968554f3d223b6b3a4e2cb6208833e2d46c924b2cb34bca5a608ddfe659fce204d8c554c41796e0a083f91fbcb4a8b3288acf3df4adfce20d2f40d111e3fe2a5a13c7f8a9a01e36a34b66b73063a5981b120cf29d44f3dc4122b6f474dbd16430cf3df2bea2da0c64d2c35b2484c9c5f507ec320cc35166d91fb06b8ca1fb1e3646722c732133e41ea33ca3a4aaf532564b423e4b829bc43fb625919cdc7ee336c73dad9d45844399688b2c4dd4134b2d1f9cf3dc3534b28c7b164a2d9d45cb22b3a5a72b717c4c322b1ab203ad4bb65eae35289659978a20a229a94c4fef9241599f14b2cbd48d377b3d63178589a336b75052c7830fed3160b2db78728a2b8a91e8d3d4a1b06135eae056db189b261b52b8c6ed90eb6a4d2ca160608b1c415cc5a9ba632a5329e018a83368664dd3e91e31375095b864677a89b1ebb8283cf043aec9d46c13360b683b806200130d58ce56e013c280ccac65b564b4c6f956e79c093336c0b31cdeb2cb3af0d4b88e9fbf628211cf504d1e8838e9f063a004c1cab8281886bb6c18e9ff028ca3a
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x643014420b0158746428862601d0c460642b14441b01389244200e860642b14ca23111ce66027124883a180a0c85629944803111ce7613017eb84e24910609d32158a651200c45023a12c05c27124880a4e990bf56299448640188c250238a8cd
  let c3 : ℕ := 0x36cf98d6ce2ed8cbf6d9c31f6b75b168781456ec06a3963bf4147ed78c3071dbf9834c81c6905b2ec4d8c21a169a01a769fabb718c1b0353307e870d2f0082d8095d5c671d4502f2a09be1a374f8cd42b063ac6ae8edc54f494d4a91030a91cbc7683498468d4abbd03c6b41684c38e70e0ae8ee286c6d8c630f4958bfb880622f9315b4731d52822c7f2bdfab36233d3be60b2db7841934c3891658b340bd464b0c78b8d70efface01f78d0cf3e1575f8d671e3641450f2c6155d9c44398d88e2ed6d8d4388091dece958a2003f56c0f2794839e534ce6fc2fe19417502c7a02f15181b30c343430a0e6ca6fd371afb3863209ca06bdc634d02f5292f98246b26bb2274dec74fad3a006e79d155cb5a6d9e437a6d4ed8d10a2a976ca6e34d02f5176de9c83450f217fa5b3008512a83d9f75ddf5b0d9b237b4d47464c4061696d3515329f4ddebc82abdf74d46dc5f0860972d16d6df4365dd1860acd3a8a00b0f60d08ec56d4833962918080c433b15b42168df572ec9dd13bb02367de5b0e3cc8371a920002c5ee7b50c68cb2f8fade64a8c3ddc8cb35bb11b8fe196b40b0c3b64b2f216ece901cc3760a2ed6cfdb50b3791368d6ed8efe98e96990b424c6fb6b1fb7b320ef442ab88984206ac68ceb5211a031fe83549f6731ecd11311233bdc77d176d8d1261ed42af88b6bd496b6e3e85a6804118b0e66e6ac21448375380bc21e55693d481b9b4e9dae2c2824340baa0c7796ed88f796ece01cd0c8d8d493220a29f86f2c5d38b085692eaa5b46c3c5d2432cec430a6d6ef795d303fe6389454d6d39404c44c42d23dbfe6c1ac44c2e5c2d9d20e312435bb3966ad5fbc33b129baee25392c9ab22a7d333956eca389fa357af57ef4437b318c1b4d5e1584eb09e5e5942d31060977bec4b19d72f96fd29061
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x88b9f7983c0612d2dec6ddf0353e643065b602aa576f3b1128886951078e8111e732c390b69592f9ae6178a75044935d037b77dda34228a64e024302301b602c05a5a360cbdfc38c6c3f9143623313cf7f6439ed96a00a5480cc2ae21a331492c3a7a3113042181c996554b73ac1a9203e8153a3b0739f51898d4ea4d85e563163173936bb0a3513c6b8e430c99b0f32198f7e3b035db7a62d6a682d15db579f8862992e61dbffc23579faa531bf54d631f90e80c2a4cf5c0548fd99f5495e18b6029cb2c882377d6a6a9a4700db236296de8cebcb1b795df6a9a0d04688d9f46ac28cc6e0d2371acd184534ec46e6339d364b8bb24b8041ce56c92d92d8cc298a22af375ff3b42403203c1b723bace5b7111a7770131baeb6622554b4b19dfce20ceeb5ae1a72dc6b9c5bd4424bc95e88abc92e2edc212dc8ddefd94e024f92a5631d2ddbc729b2fb0e44c05c1696d36818e658ce98deed5d529550dda52d693b011b7cb82c6b20df9c7916e7d9f858ce594b56cef9c6d8a2c966149b08f13952342368f40e0a719a701b09160de7c7ace907b62377239834fbfa3a4f2dcd4bfafd2dba7e6ae60deccd0db804f22c2218e7a002d88dd313a480fa1c8e21784f1103ec0cd4f95deb0c771938b4e90b97e63e5621785bb08e1a0bda7d37b473586f8c4652f3dc193dc588de1ce7937bdf5631d72c5d1fb396791ebb0be6c0c9320c7724f23cc618e1cd20d10ecd3436e3a4e18b309384364bc55e2e057638e4326074f8ad02d3175b8b4e9986e0a6db0d9b1582be60b565b4b6de1b0176b2ee3a0b6c54d1d824d4cc15cb1687f8b64bf17e83002db4dd6d72fb15b502c093e8f827a502cc97756db34e95aef843ad3174c8d197a490fa0f8ad76c30a6ec23cd6d595e18b6fd7b6718e4fa3ec9dd825b4e9385631cc69f143031843b678beeed0b07
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_2 := by decide +kernel
  have h4 : P frontier_2 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_3 : List SearchState :=
  decodeFrontier base 11 0x643014420b01587436321444130170ac3a321446c20e28d4561d190b8511b0848a2b110763a35190b8511b0a58a2b0ec74180a1a8c85c289106c31a290c561d8e8306a32170a2441b05063d1a75143b1d061588635190b851220d8283268d14531d8e830ac4ea18d4642e14488360a0caa345100763a0c2b13a8635190b853289106c14197144d8c2b13a90c31f8e96a32170a651221006c1405870

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_3 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_2) : P frontier_3 := by
  let s1 : List SearchState := decodeFrontier base 9 0x190c051082c0561d190a2189807436188c0c856288a36630980b8431d0c460642b1446c411a8c2602e10c743118198c856288d882b0970863b9d0c4606a33190ac511b0e6612e10c7431180b4506a33190ac511dcd883b0970a6431d0c05023039a8cc642b14477361683094b097074301408cd46933190ac53288ee6c2d060cb
  let c1 : ℕ := 0x25510a73022eb2719aa7105d3a41ec091b0da632ea630e234ed9f4ab018371a93add430f5a9dc4edb3718bb4cccf1b67c02c04436e8caa7119e44cdc148ec808f1b68286763eb69ed2d02827c1cc0553d262a096d963cec4729b6ce40ba2296d82cec4739836822965b82bcb375c8c782cf196a3c5a1596f5bb9836f52d474c021448a6a8e102461388169ce71106b1ab6931862363cf02e36a92ed085ec5da05749ac421892c5d0ed8b46b2f3e34952c678c3ce46ce688c801eeaa18780a1b39100135744cdbd8f3aac4538d0ed9e5b18446c0b3b39b244cd80c612c67175a4c0a8fde9cde8dcc8d16c7ad0a0bbe589daa4a6da938e52018c47c02cec45b54eaa73b1118495c0a21c34ba636f6717bb7abc4439def8d3a409e2d08d13d97ab3e2860b98684ad08fa298c4aea4d5d1a9a48ce7df482c42a6149ad95659ad2d66bed6bbd310d2d38a2c92d1a46e8c4641574f2d2d9c769c0198f7e35db7a62de832078a467758511bc4103c7a446dbdc45c8e29e9b07671030c176de9e82370118a09066138bed4f7bdd951370743532c1ac8bb9ef983765c2c9ddd6bf23be61d77b0e3696b172d34f01c8cf5b6021a4b444dc092eaac44c8d445137640966bef3765457230e4e709844c440805825a46177b3a40a5ac8a9f11fd950b1f36bf9ab2858bcd334342c473ab59c5fcca32d78a7b7310bda37534228a6f4be4b62b10bcd3312f2827531423f0b5bb7650b707d1d0e185bb586fd25ecd0a12f1af952338bb5bb0e5eaa708d38300a62717f35056ee5ad62f9880c8b1dbabc70fed4f1eca0c0ef1d8dafcdffc817bb105722b63bf10b4ef1b5acf2ab6602014c4bc92eed2fb54b28b5706c3a22bb69c4446d76cdfffc2f113d328cb6613c8bb883e84bc0740dedc0768ca299a4c21c319
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_2 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x643014420b0158746428862601d0d8623016990ac51186c2602e134863b1b0c4602832158a24016878a33093492431d8d8623014190b856289005a1e24f1461218c4602832170ac51249005a1e190c243188c0508a32170ac5124900752d0f0aa
  let c2 : ℕ := 0x111a2896984b983d6b6a274e5028d36237ea76907b2751cfd2d1961bc66d09a96757cc2e8d34536aea47938d2daaffcc1ee20d3ece9ff3426331eb96b4fb4230ff321d7323883e4b423014d0e30de29d06da2e5ad3ec2cd3ba9b97788064b792f01423e4b0cb9ef22bc0b47609d161afb96b3a506bd1ce12fe6ef2c6d69337ff0e3c80aff0b173fbbc093b841b07b62377ebb882ef41bc6b906d4cfeeedb842341af022ab8ad6818ac3bbd7bbdc1f48404f06c66c1cfd0c81e08aefcdd7c8abdfcdb0e0bfe42e70c835cf5c641b06d8cef2c30bc1be2c6ad1cd9b210a2106f707cdd7c5cfd06d0906bd1cea8f01f4b007703c2cda13b12697f34ca80906bd1cc8a9cb6f1ad06bd1cc8a9ef2f34e71380770af1b4fe634d3575e8ddf6de4cd0d39e16e9f379f4fb4737937db8c321bf625741bc1b88c050a12caa14bc24e218500762ca6c91aba906b21bf69344e628719c1bbeb80215b82426f69b66b2c5d77b7abaeb70246baa43409eacdd7ef96331b620fa90ebca7238c370afe4b9a5fcd3633616eabf68c1ecdafd8cbc2ebdd9013596b909f6e9cc0529b4fbe544177bc23262478700fd028b3f5400c613c4b444c6140bceb848c4eca8262cc089d4146a09d221790730c5425e10f061d41fb0c4f1425f213f8bb37b717cfec309388e83c43e63888db086edba0a376534c30f18ce8edce01dd93d62392cde7f1acf27101493c2c36fb5cd7ea74ca1bd20ec3f63f0b8963b5d0934d2d6f700301cdea10d2da13afefb0f51b56e9fb07012db3807683fad1b6330db42b47b0ca8bedc028d34c91b1651c18d41fb0c4c4bda5a0f252d302fb1e8d3c46a91ba1dece902444b58830d294b666c3a093a9d073cce6f42e8202c43c18524c30f196a3e6792a955bd024e92831b37b52955bd576beddeaddcf784211e1bfb028a739773c417666d1b3910576f454c92f95aa68b11ced04a16246aa6d6ed7634642affeb
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x643014420b01587436321444130170ac3a321446c20e28ac3a32170a2360c8ac3b1d0b514642e1446c21558a6441d8e914642e1446c2d14cde6b34958a63b1d228c85c289108636168e86f3594c763a451a4c85c289108636168a9
  let c3 : ℕ := 0x8454427e040c2f2ab593b66795931b77893c8caac30bed95bb0bff756935c80c2edcda9e935dd93d612e20eb88e500482d8ca22166de29ce935484435d511ecc01a1883c484e0bffbcdf8a94f369558e935e206d744475ae00017ce2141122482ff835f7e1ab88046d19843a2af5d295c2e1df65810a368c861c4dd35916a70b84f16a864812211faa9706993801a124bb244cdbefade8572ebef7d282c6d33e44ee21d6bc8667eba39679e2c66c984bc898336359b213d7719b262d78a7b453544386954e92cb90007e053695916e7ad1665a824029521c3f5057ac3108b2655c3c87661d353fc640e93e46aee1525411ab6e4493a11b83146f22c8933509216c366d2630f4d96b5b33a74cf9cf194c733111d9e3a9b59b4842885e18677d3e718f31c8c8db9772cb903a754db0d9b1959464f7aa6edcc2c5cbdd36becd0ce907bd351cf92d31c46464bd2f22ff12f754f68d214888885e1985d0904061c9745f1a10ebb25157476edfb252a8ac4aa4b2e81329f5864db4e31c47a37daa5e196b13464f39652470b775cf10dbedabe97246d7fcedc8fbcc44dfb58c8592943cf5cf28f02e12ee10f398cf993f206d22ae12ed8dfb493333212766dd30be54d4ea90eb70490a9a89eedd213fa5f386ef2db0e2addb732a48b440cdf4a299e1086dd22b95b1675ce2b62c9005924642af5cbcf4f8aadd30b0c0eb48b02a6632f0c2f5930eb135f841f3039522a7a9b460f384bb60065efb5ffb48be57bcc297c7e134d2c71a169582d38b3823ec64146e54dffeda9dca11b2eb936fec300ada71d4431e88cca823db38143398315968bd5ca50502b6b362ccdd0c650dd0c72a9d16874ec230d31c30c666f53becfef9ae0cd4b68d11a13c4dd0227469890537512bda9dedc0bdbabd21ab193e394011e62
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x23ba228225b39bab2201087b98370ce6b173b3033c5a8c0cccc5ee58096a793dc3ddc6d3153465e9de73b5b73b11e54851d16c7ace51ea044d62470c6508c25a8355a45c6c8b221dd30574b23aaadaacc03a3114cb812c917b574b1c16a77009187a5158d790cc15dfb3774f573b51799c8f93d37093946d9e545887e8c21394791165bea96ec2cc82d350decddd832f32604d65bd6ece5d69e709ba566d24e2106b196d0b1457b3985351817bad4ba29bcb2c38e610e79b42f519a5b7a661105b4de7f26c7ad6ef5539709de9e465b277566d20f2110c63138872c68dabe8b11028e3a7e30cbd83579716a4bd69659a9115012ca2ba35d10673e20f772b2e58c2ae30ec090dd1464bd2e3c47a468dd55444d54c0d413e213b4795d6de4b7ccd6ccbd213f5865aacd319c44de142041132f5ddc4194636cdf60ee10848a3dbde94c8717bf0cba4c76230b37774cc8935db7792b353b3d805f1b90a3806c97096d75abe92130a35f36e60124924e0481b7c553d7731bd3e45d8e39203864ca5828dd9241a4952136fb5537665ae84311ceacb32695be48964f5a2a21c45c0acddcdbeee966ed359ddacb633493884e52b3bab456d2e3454837f5cc0b01e90143adc11c6e045762afdfc641f81925333631b9e7b606b32e890f0744e9e648ace9fbc24313393061bc2ea964b5dbd67233a7cad92d76fa2a93a7ee8ec6a94b4e9fc5ed5c390353ef35c33d6fd7d36e194904072d4953583af40cb3c11f9c9c5e018a7e888076bc339a3402f6ae79fa218c59b04eb6fff89350e04df7b1aa58efc1368edd5943108a2993bb15dbd6863a494fcac6dda002c5db2cbeb539b0204d780704171fbcb3807dc0fa3a7177fcf6e1e73debcb4d3257cac19253d60ebd032a505cee5901ad52159
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_3 := by decide +kernel
  have h4 : P frontier_3 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_4 : List SearchState :=
  decodeFrontier base 6 0x32180a210580ac3a1b190a220984c05c2b110763a321446c38d98c2602e158863b1d190a2441b1046130170ac52a24ec753a1b4d2cc6428910773610d676130170ac52a24e86d34b3190a2441dcea6c2d10d29

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_4 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_3) : P frontier_4 := by
  let s1 : List SearchState := decodeFrontier base 5 0x190c051082c0561d0d8c851104c05c2b0e8c8511b0837e2b14c883a4d198c85c288d80429df8fa742b114749a4863cde6632170a651218da6c15010ce
  let c1 : ℕ := 0x2248a3a70f74f9ce2aedae5847795af2edd89800c2c200ded4a5b33f126900a75bf1967076428e824002617c1a3c268240017ae0131b2bcbbb6a6384435d645c69c108cf7991405e14a7d944c43b67996cf3179385152cb2a5457786c05645f0cbd233435117cd752a5463dbd12bcaad75441a35f3040e6d312004e7e2239659370067f190253254bcd313a4e95a64be2596787caff10cb723866933cb4859bc81ebb872ee1ad001454b2e8ed0d966d3f233a404c41b9404b064ec92cb04d6b65d5b25d9723193702f490e999cec31de78f59d546b70c85bbe2475b4c3814ce52387d376a2bc8de1deb8488c6fd156bb877899793a01d550d31bcf682ceadd9b25c2d8c31de2a250a33ab213d662b5dfa489f0eaeabd1231b0f8dba0b2036fbd73d83768e2247649511ccf522c88f01d208dd7b570e2a214b55dbac8f2bfc4b0e390a31eb80511906f4a6f22fd9e3887a6c9ece4c44e92c9e2e39874c964b87790e61a7bc03b4c24010c1a4b4310a14d92fa1d174089029b20968a08745aafc8ee16a31343ac32f958669324bce0a3d82e3963329092b3510d2dd338bb86f234543afa1e20e0133a494e1d873323153b08abf720199e495c8e3428ee1dea024b618f2bfc64311415f32a543e5f36e430115d265257ad98a41039718343ddc0ebaa756cef9d7cd113354954af420b072cc6e01445d568552fedd56bd0ee479cc89cee0131bbc4c0c4af553037d3265257a0d73b506b19f5b92c0339f54821a573b88b220c04b6b333fb4bd985f4cc6dd0384971df48afc1b0da59671a723b8096545a96a98c49ff8c87c573330bbb84894b5e005ec68d4b5c75bc10f8fe78cd463331d3dab59b8ace38b412c82edc5b2f0735b6f899ce01625f3284f9c69e392c359bb86c9873
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_3 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0xc86028841602b0e86c64288826130170ac3b1d190a236186d66630980b8582b138746428910763624ad66a30980b8582b0e8566632144883b1b1266b35184c05c2c0e8cc64289107636158e7
  let c2 : ℕ := 0x92fa588e60da980d1854d94e02c92c02666c5d63cf0a32f68904854bd5544091ba328d6a213fa6c9b73822f6d6c617e73b04b9e3743bb66d74f6241630e2f271fb0c7525aeed45957b2e710cc7177fbb75858f590e765996766d514bd96855a92a1639b54595440290a39c4e98ce6d1b6a4dc2bef9476ed1630e4e246c593d66a60399bd4174837d017ad7354329628b8ff0d183c50b7a8571ad28d1126304660144639005b892a946c456ccc060f0319c50915f64930edbc7665c11c7e2f27713fc50ad9946b63cf9b52d0446b17588dcedaa894b55001aa30b0a934b4918596ac606c72f4ac0289855eace2f4ae6d52185fb4ad85b045688e3ce807812c1cda83d5266d0492b9e6b0f2c3d5255185ea9284544297e185492d549552d4c3c03513c8e83c7b176e91ed2a4f894a3545688e3cec1a991dfb4071d16542c8e1e796a8d3bcb49284109552da9352242644bb6515ce6d580d455b30c34936fb575793cb52b32634d319dd1007e96a7864980db53cee3213ffa649f9654b470106d407d1a93372358405d16870eb7e4732a5f979f40a795d6d2bd74695e5e01cc617e5e0013b75b3965951b8108e1c4ccc2ce50ef7bdb87aa5a96033c174b8c2ad1982bd272212efd645492387deb420df00f4d748e1c5dc0301589bfe9525cd28ac630c91e176927e594ed780734a608849ef952ed791668555966b9b7e14674d474ed0026fa1ab23c0a7a8bd4a377555d6041a74ae155073d9fe173be0ba4ac4ed26615b85dff39b5481289224c87f0b464863e793947af5889dd1956dce2277520cb8e30fe1fa6fd575552e3466e6bc831ed134e49f9dd22394c9f84636f3da92eb27d18ce29f43979504b21ab195e01e30cc8de8dc851d16ce5603f7b842e3b476cdecdc44e34bcf488d22e2afad
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0xc86028841602b0e86c64288826130170ac441d8e8c8511b0e36130170ac431d8e8c851220d87235998c2602e158763a3214488431b1057d1da3d1882395bccc642bd4ca244218ea733615850
  let c3 : ℕ := 0x2c3513184b0890e34e4f215a2792d558240400f39544549555bb5942dc0c2af1ef22a4ce8bd4fbd67eb6f9f5f330bf4ccf13bdf0c61303445dafdf44abc19bbf81474bed7ccc0db9852fb23382404b14982d567d374beee182524f2695eae49b55561a4b0bee30c1ce094ae0aed4eb189378525d8f355b5b5744aeb5f4b5b4fb743575e1703e6ba354481786173b44577d058d490732c9f691b8298c37b234f889fb3531ba3f72a79cf3573bf822734a976ea9b5a986401d9a344198e8300058d3ccbdb6545c453ecb0f5b986155db77a2579f4c61930e935050a193d79858d52d08df90a1930e02fda95b543806ca935df9cd045b6e74ed4d8efeed5553ee5acb57ce0c0058e19764dedd6ed6cf88d0ccad9743465e9cea3631d6163633188bb44738dfa0941379f8679cf56fd351867c381ea7eb4d3c426477db90d5e7dd97a6d8d6cd5d7d5e7c58e19bb7c8f5cf1efe2d089dc948add9d9596dcd6ed5e7c58d558653ef62cbdafb9b5bd831f555993efa100e62c35559801b73db7782f65f98cc13aa6da34e99a8d36cfa9b8eb5320df41af473a36c2fdd4b2cff172fde579fc1b466d3123efd1b458e8dbc82b177f18195d9d368d963b5320c7cf35bbdebf5b73d91c88e9f443a35e01e58ed1db2f34347712498efd66f1ed3170afbe4eb58006dbcbb5556c08396528e015c37753530d60c38075bb0c770a32f470fe210abdd4c80ea4e63fe6cf955bbbca0c23b66daea4e2ee8d96316878362152e72d492a6012036dbdb87def23bf7ccfa223dcfccdddb37126155458ca92c33cb5152db658cc21b24a310aa71149993ed5cd526db705b838913a4149385542f581155854bd614f0319c45d2cb2580cf089e0ceac84e28b1a955163404b1e152c255e744bd24382b82122418425404bee70d88cbd75689163cbb7456cc88bd7555510ea
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x466d157ef44efc49fa5660f70c301155873423c49fe02f74398bf5d11e04746355544288f529bd6e4340bb057b87555a22c54184f0ccffad06bea8c5d45b11347346b6ab0153555ab92d02c6142dc0d5e7d5ef13be10df8c8a0d7e29853435e3a5f3c88ee6163a29b6ed64bbf6c164c02d9556884155163b651af21a858efdc447502c3a6130087117e90dd5102d66e6d0e46b01666da92ace6c96872930bd44f9b6ba277150b2cf6460eb6302468d9aa930bb677ef20b2790e08df5b4f71a25c0d88c2c7821b0e6d2ab0c0243881bb7d0caa6f2ea8b8f101833987b3c89e700ed259b841e1e2a266d29411550446140599bda2489112c6f49884fe9c8a266dbb4116e7544ef48d19a0376a4ff6531a38e9f8e37b63664c4cd8f6f80542d30d516c31a36e1cb27ba246116542cb09868d94de1c82cdfbf6b4c30e1a36c36604555d0caac68d1d2cdfb89468d94de14d78a491afd6fb8e9f2abfb59949ac41ce896fbde7e39b6fd44357444c99e13c824a48061b7490fdafe9213338f85aff6bce62d8a31b8022e8bb4a15f346153e832046e12852750e7d38461b97bd9a26d9f866d26aa458d71186a9554428902c658c446413c376eaf2c76f4b962f5414062992f1adc8f08e1950b9b5118977ef2270cbd616157238ad6852f50b9b61abed4d3158b98bf6e3786ba3d1c7f38f0fa1abd9fbef214bd85b769cebeeeed12bd9e9e80b21950b9b78f3d59736b1bbbae373469f8b020da9a6546b31ac0ec02d329ebed9add36795c4bf7c152574b1e1a086542e6d2cc8575657cf0057c3a934c79566f4bf6c03c837ebecf7fda99e32c9690272a015e1ae3b0424f58b3230bff2c866409da5b00f19656d7ce409ca805545ceef026ebedbe7dcdf4c4564aa58f299b6d85565cdac6eeeb8dcd0737e2c28895d4c20da9a6546b1210a671a93
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_4 := by decide +kernel
  have h4 : P frontier_4 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_5 : List SearchState :=
  decodeFrontier base 8 0x190c260288616430110c2510c4d26430184a2440c6c860265a4c2512206464300d85a1e0a9a4c251265106331998c8601b0b43c6930944994418c5463b21806c2d0c1a4cc612893288318a8a864168ac466933184a24ca20c650180a88a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_5 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_4) : P frontier_5 := by
  let s1 : List SearchState := decodeFrontier base 7 0x190c051082c056270e86c64288a2602b0e86c3014190a24e186ac3b1d0d8501d321449c30188ac3a1b0783a6428938763014ae85c268e8626428938863b1807853b59709a314e9d0c8512710c76300f089
  let c1 : ℕ := 0x9c5cafb2fd0b6e3147458de01eed0e0a75351b27e960bbeb815bbe6a468a9bee4322564c93e14b727e9b25bcc8a4d43490404a10dd72413fa208e1e55fa6e22ac91338b582cb6c6d242a042a736ca52a6e22d843e727e9b250dd0360b2db0a5d92410685a670c9526b25740c0142b4266a9491493e8411990a789651c4733807633703d61137db883ef588dd12536a194b952409dc8e12dd5e6b4732cb374bed9d27b7130e99bd40c4dde6b0006b6b63165bcbb635d1e84dd14b9215b42b000834b10627e6fb0d919dd162364b113793f3b044c67173f0cc7005e431e850aee5dc1ae6cded9db5a4331c355e4c164b7441ac0359d9025d53c6152c675b8010b325560bc11b563bf5e4ccf519d42b724103cd69b82db92004454195615675bb59d9c1b1c0c5c4c9ecb0dd15b2cb42b797edac5e4d88cb2dd1aa543743100e84413a92d012cb0c50ad15744017937579691ce2105989c1231d4706d589bf903cc8e1f52e0b6fe992627193c582efae15022084d63bf006a5e4ed4006a42b34b2042b0c44d664aba163cf255e55a78965787f2c340c9acbd3f5e5da44166458c41045659ad5011e8dc6df4a2608618674cdc0c62ff99c46d0434b685e0033659313fc8dfb9650b9f5d6edd173493543952d173786f194dd53c77ecb1315250b635ad626f258d2d504841855b9d6f992d362350bde4c8755520d42c2acdedc01b094b3441173a64ec06c0c47ef5242716932f2755680849ed9cc3a80b627b7e2f27aa586e55901a776a97239a759b1e1667cafa4ea4d62e0281f0ff13a643a1906288aca2e52fb127c358c7cc58c7e86edd6b24b087eac82a3b80637a8a2036ac8bc9df914e69664650e67491992f278c713d41fb0c4c92431eb68bc89b686cc8d16ec96d6a9f8f92d02c78c242d1d46b0b3
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_4 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 4 0x190c051082c056270e86c64288a26130158763a188c0506428938802d0f106602b0c050643095aa24e22100692d0f08a
  let c2 : ℕ := 0xea4110acd2cfd173b840b6467a2bfa671bb6e19da2b1639b58ce20b0b3fd0ed92de4d9a98b8e8d197f5130f32f628a59c5e14e2436b6331632f6710067560e92c6ac831eedb80a3c6b9c5d963bfb8e64ebb458c3829d424ba2bec3beb815bf64a93e1b421fa4028ad69181c909c5c4c31136fae056d9942ba2be2825c4c412fbdd59df4b4fb595f194dd0dbda4e91b0f58df2f5e65dc01ef7b1169bd4598900676e2ed9c6433ad999c76c5f50293a5c4e34decda920df94b3af4217fb6bdeb8d3fa48d5049003d2dae636ffcc2e81c0ea8e60fef99faf73104f9793163883986a402714b62ef0edbd61bf648b12ed5543b52891b41000d2d656a4314c4fee90df3acb168d488b5234fe4dbd187d922c4b773ac9155bb438094e243465c0c62d592a5467769006b4caf56cbec6981b75b768630a4419d66458dd6c883861e6b58b4732fb0610572d99632f1350ac7b25675b4ee11af517341ac7858d39652e6b413f918b1b458c38019d21bff937eb883ceb887db595f8645a1d8efcb6f6ddee1fac1ecb6db4ca6cfed318898595f5cbd334d40ec650a49199555fad853aafb2c45ef4c5b4e20cde6572d24c414f321877545a1d0147e72a5550eb859474c1052e8d555f6c90eb1135486a38bda6bed1cdf6e19ceb6ac44c578fee49a056c8031e4556eabcaac32f20dfbcf9da6d937b7de9c37950ade50c6637b20b3309199713e34e931fc5e5905a7caff9803a664612c15b0a4aae62dacc2d534ad1cc091053b138bd19bf8eed664411b51dfa7e8c2de4fe6dc092fea28b6d9dfa648416d330be2b6b008a4ebd058d9910762cf9b6340b1050ad9d455d1764415a4a92af4664410a628954c6f8c582e71be106e0aad0ad9d105990a6c966764dc7ed8c415a76e1d083d0e3fe9b2402c381cb13ae8091631b671006750e3f92d5d7932db
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x6430980a218590c044309443134990c0612891031b21809969309448819190c01e34984a24ca2065903e190c039c1202d2612e14499440f0a97c300e73a9041202d2612e14499440f06b
  let c3 : ℕ := 0x6737f401b15acc3be761975311961778c4df88546d3744e6ccd1a5393313be478b903b58588cc4c709acd18506bbc3e42e459190540365ab53761de3f662db049fedbcdb522ee31392280f343b6c90538b3f3535f9e812f1d073feb313ac687a735a822cc4dfd0a5c1b50db7a07308b5a98b7e126a2014b3f67998b2157003d2793137e5892ee31e002f65106b7fb3136ebc3b2f5d8e6cdbac03dece99a48d9d974b6ebccbe4173a232eb586ffdb4835a642cafab39b3b4651ea55078c582b5c0b4a59e5dcd2a00c72e86518c000565b4844e34b04576c22afd2ea03268bf1067cae41c4c94e39e669ed62ff1c7595153bb38f3ab3e847ee30c54e399bbb02401378b0b978a26b803c0396fc6c02105900c708f0178ff18a676e81cf4d9db80c75bd839029b3a7f19c6810ac54db0f00d190637ff6e35a64031d41fb42b675b6e050c47ed0aee19d9029bc417308da6e243f1981341ae3ce88ce9469a6f9c431edbf752826189bd432313790cc9387caff11359942bd4013c4db17fc10564a95171285799d0f7995199dcb848b02b4b4146b44c20c1666310cbedd5d19d42b64bb64c1085a431a05cc4056d99d4675e2f68108ed69d2bbb31b7f6f982cb6d9942bd48db3941169cf4087ad20d30c1288309dce5b40a01d1b48040c579fc42b9b393631461084beb88dbac62a9ec119dd4428632a3e28410b8e16bfe91c3c551a9ee2841696650ad593cf7993b33657aacf3dd51043cf7d2b1a606e104169662734b120045ed59cf44d48b0489b814304dd21042b89b814304dd20466429c01ce02d5609f191341ac86fda4f63a9e628719c1bbeb8713973cebea644d08f9aca6eed163542e006a284615ed416318be6286befd1a978403f9001b458c389891391cd68c6d00
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x23554a25f564179a6230ab176a8f0ed4af62c2ac010c9752bfc34a343927d42d77356ebb1734a92c4b3633dce520d5a14167d42d0e4a3777d54245efa9febeef5328ff3b415ee1317b83fa18b80735365cbb851c1fc76c24fadcd422e50c49263fa7d4d9437b85015e4f70bb7f7c9635f13e8f47bf5c5faf3854a29dcefaec20d6c7c5dac735dcd1499ab476e11636690bbe0bf53599fba60af48c8d3f7d4db3a980ba2424c892bbf047840e50cc5af3707f47af3c3914f44b405cdba428bbc1724847ae949b08b103af3707f5ab49bac943e94f4dfdc6803a1b6449ba5b0b3586f113344260aee926420c3d1777345f87c4fa3f0ce8905b41b83e73c723158d9a465e0bd43b563262c5104d685a62fe81048c5264b31d2928c51f16e115a06092ef96045b7b3c3b6083e7d64a3438f3a95458f31e6d471e18d7d021614a3fc3745a5a3561f452bdb67ec430c84fc02cb904585ddb36bafd985528a0e6a25c036531761540499b17c5b822d79140a76f1de1724791b047ab313eb4f2e74dd15327894b8fe74d89bd0151f334a37454ac3d3b780e91c7dc8edf1c64028ff66144059a15c6f53188cf7334afb103ba7d8ef952b3cbd433b6b9667c28c11a361cc39334d50234ebeee952b3cbba0cc7d69b308f7bfc37464ce254d07f532caf2f4331f4950511d8b3d579541038552381180072d92a1bdbba5b375fec5e9fa3dbb46520d9010d8d19cc3086a3eab46402dd6f6d9cb19efccfa3d29b1d14d0dce9284b82ca3fd321d0bbc0d5c464b2bc86fcc0d94db198cfd4b4d3896e9fdb3465dc5f5b7384d96321bfcc3f3b5c437fdc0f483f9b22af39589bd93e8d16f52f3cc4ecb77f79319ef9d4bf53285f599fd3780d8dfc8d68ba97e0404c4cd71808d702419534ef9133fa36445ba1b4830cb00509c1b1820df2f4c2c128d4cb3a667e313be5194766a4b1160fd1e414299ce714c9cc0d20bae014133d3
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_5 := by decide +kernel
  have h4 : P frontier_5 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_6 : List SearchState :=
  decodeFrontier base 7 0x190c260288616430110c2510c51487379a4c86027184a2441c71487411a4c84e37984a24418914873b9acd264411bcc251220e863451acd2324c608ee6f30982a2441d0898a359a531823b9bcc260a8910863a1906b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_6 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_5) : P frontier_6 := by
  let s1 : List SearchState := decodeFrontier base 8 0x32184c0510c2c86022184a2189a4c860309448818d90c16026512d261289105232132893ab4984c151220856426512596930982a2441d4866426524896930982a2441d4b243b21328739b4984c15ca8924883a96489
  let c1 : ℕ := 0x36194b2c38e46ecb984c10b0e392eea41b192832d76ce4b70f0801a20b3b46b2633f14dc2d60be7ce610993347520de8d62fc13e1c0bf9b194c9403643063a8b2caf347768edf15832f86bc5370b582f93347520db0d95626f04f845effe6c65dbcf40332506e61096dcf6543ce00daeef9663ab995c2e9ac3cded323d6d58e714cc49e62e1ad08d19be498dcee5c76c10b0d17bcdb5d4ce8ef915a3586bb3ab0f3455f998eae655698c0b747013ab0348286c32f26fe9654cb08013d484f00fb8dfecbacb8d5e7c84d330d6b502c26280cc4fd95c870b6dcf48bcfd3c3786cc4d985d95c829350974fb7599f4850970340182fff63483d6f381655b87d9170b4d6bcf42e91fc9803fd399463b876d4d5a3fa70da6b7b7b9f94dc96f1c2d06c64c9ed6cbdb83d1b3d9f60f06e663eb22d1c616d178bd8730e39b0d8519cc3c536b5b18e786734574f69589262eb0b15327d2f92c12b4cb0d0efe25613ac8fb9e5b5554b0fd2d68c02818e873733a397bb06931e96df02c723fa5329f7a3a04e2f90470810dcc723eb1d91552b6c5f16eaf3002244a663f81461f9a2fa4c7c24e2f9ab32eb2e348398fcc0462bc1168cb47d8adb554f877b02e96dc1189be79f7b92196b4dbabe5cfd2d5576b09e75cc84d89bdcac2db3b24c23d3babc3d639c53312798b423466f90cb613042c39032e372b2f7e938ea7e9c254cc32e00cb8c023a1ec03c2cd8ed63ab08013d6d1cb405547abe48d49941b9f3683c4ec4b4e08d588bb98dff80f78eb556224554ae96cd23137b74a637fc49a32e0bc6048356834c49777d5057b84c5ee0f80ce0c34cdaef18441508beee2aeb7793ba48a3fc2ecd5f052a355b519a5b375f393c08839e422e5d2e5c1e0600434d514ad2a899a173927454ae8d383364a213fa3784df1e4a2378526f61224ac440c68cb34e6fd57731e08b4aa255248e6ce4c2ae687a88faef714a03b24
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_5 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x32184c0510c2c86022184a2189a4c860309448818d90c1602e53a9944b4984a244164e574b2182c05ca65128778b4984a24ea20b283ba590c35ca6d332278b95a4c25127510872c994c85ca6d332278b95a4c3612893a88439648b
  let c2 : ℕ := 0x1354f418415f74ee97af23409eec022cfcd55ae774e7cf424cd35cb46ed5efd511792c106d55dd3d86a558b466620cbe42ec818d850451d876a1983e4cec455648cd0100313596c8e4da2de9dcbf7595b2b474129afdd7b5858c1034a000491b7e2e569a2e1932770c656297ba41003a8c4c38d95a355b2d45f4185295a9e7a654e2c1cc22ccad3d7a2e1db0734530a48239dc33934c5cc67258f3182e7a5c1cb4c1c966fb5ceb699f1e0390bd00736559e9e06f71e9796a5c960f3720a5b8493252bb9af883393063403af2faeaf57452e4cf4ec2ec6ee0cbe4ce7cc113d1d3d840302cf0f8df16e8830e07e9beabb9af58bacb47ada2f2044e68be3bbe10f4ed00d90c18c415f9cebcbe0cbe69bc11daf95130cd72387437f80336af36d76bbbe48e1d89bd62fd68c9216beea46db2c88c4eea5d854d33232eb313226cb0f52eceae255a3533993f2ddf577fc2674d68c015812832f8d5fed327ebae48ced78ef546568cd198fcc49fdbcf0b3c2403c804113513323c4df1d3803c2832f1bbb5448e81103ec0cb0e3a1e16bc335c5f3fe6f4edaed41b0b2c3d84c9d735a3197ffeb3d38fb1057505a9dcddae934f02fa5b04f323e449ed416bbb0b2c3be4fda2702ffafcd10575a32298bd73de5a312555dae8c97b304933f3b5131bb0b3042139d3843049d3d3be94c95ab9ebff33d332cb4652e3dc3d2651379f9ab3962d0cb45b4fb173199f533c0b476c262dd78671c8c6909c1258663c6286e1ae39dc386b3931def8857054fad94480013d534cf4ffccc8dd0da8bfff48f72c2dd77a934c83d62ad7cd28c415f612c3b9af303ffd38e4c97cf9d92b5b2f61722c3d9045c4a31c8b53d347a0335ebae88da9e9c41d3d7769589262c0b0e390073b4772011f0df2cef93134236bb886f919770c2dd75d0d1dc2463f3137e35b2f614616cbe397e3bc37e304198f5b2f048b71071d9d0f70f98ff4d26e398b489dc78f2e52cf5
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x6430980a218590c0443094431439a4c860309448820df0d469331910e61289105236da8d266321390e7c3094488315a8d266321386c30439f0db612891073379a8d2663213860873e1b6c251220d873b51a4cc642721cf86f36d84a2441b0a8
  let c3 : ℕ := 0x29960853137e00fc9d419498262f4cda94a4136b3f4eb7836ec9525812766f85ec6e54986c56d823d173ec4ac098bc473834d0956de319b4a3e2420d33a8833448342635ce0d3d9322af6d4fd181134e7b2b52267972e219535126b96c120f52b32c20efad2b9d9a4e6ff50c284ad363d8833933caab4af666b00653f5302773889aad30c0215a4176a802b1dcfd61d3247acb861f06d16dce9ac47a6508a919ae55413c5791f59a7f58d434f58325f32e29b1620fd8019aee8d296f64ec0ec508b4c87375f0d34a8f6b2eb3cf3d9c76d321e29321970332e3862e89ccb223c0d35600729a4ade356646c3c1f66b4613c12710f4e753018b35f136b4a35499fd5f167308bbeb048f528c5483f879d18434c49c07c54cc2d9a555025208ff0eabe4c5bf54a4e3e259ae3dac0098062e6b449fc78e7499de32244938dc91f890db08b06bebbc2e8f6e941b001066b5167e418b4eb143ba5ca68012b912e906e9125799d5c61b2308ececd7dfe18d28343ac4d2bb954b2c309d689c7c6559ac1615e47b56fb62591f5b695ad53324530c0513b4c3e2703f5d4efad91244e4896b6c92eaa41b8f5bae3ce88db56036a6b703104030fd16ac54cf12be35ce245ecd099d5c6162fac9040e90e1bc725f49d5452d2f15ca46c5dac772959bb5f6fac91b0471fe9541b0db27479ecd610861483aad64740f55ffa90f8ce1c3492130c8db15abf831aace092f2114535230783fe266512b482ad3358d6dce9a58fd6756149849bb1aa50664be5a2ebaea5a05911e603175894a92bb35031e4ac240dd76f94433846557bdc368b3255eeeb46f30f61be55db0b34d0ba474f418c40e9adedf763a1ed56154adab15dbbd0326e818e52c40f223a1ed5dd3e463174d07
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xaa40263ee72536c9058f4c4dfd0eeaa6fee74f16a257f3a0fe1abf944bf886dbbb909fe8e473127eab7907f7b8c7e6cc4cde7ce55a5a432dbcfcaecc55a62be946cff8b31d1cd9948d3f96859659448affabed602cd31bc5be6c1ac0010c4cc4be486ac650e274a104c8ac58788336e8ce74db93de41ce5cdb11b1c6f52d8664ba9114d0ecfb0c4e6d06b0c314fd5b9939d3544d62e7afef4b48ac78816b49d021b6e127f01000c4cc4be00fe4fb81adfcff9acfe5103c0481ab325f1db2b7daee99fb1fccd53132d41982e95a4cec3ab8c86e48c8ae727899bad519406d0a7948d1634b95b446c34ce6ff5c456d5812569cdaa402e3d18b3c313ea63462cad5acf103ff56efd459c9a79b89d282a416c10c4d68a0df19c6e91749d02b568491165d1db16ec6c5692dda76460c4c595026dbd954b9202d5bd4b508c78fd6f52d33bce4b5bd773727663b5c46f0070491259406f2d0c688eef2cc79841b3f6b9b5237f886d63b10bf854fe53f6d90eba74de5397b1efaae205e1a5a4a4b8d5824991223668bcdec3dd6b3f79d1870230c500160d37c7b9292832e66b1498b83e7e7529054b8c49ec96a62b1a2eca33f47acee5ffbe5ece0661f2fe11b6f910574e6e9f473099cafeefecf23e59c34e5e10b32412125805bb06969e95f1e756986fba62d285cd4d14da19b67bce0d3bc09bad5acc49602b662e3d5f4384a62d4deaa61687b64588a3d1421bd040ce7dee1a75bba5488deefe68267c5b9b09dd2066cec2a785d2beb4135e006c56bb10de17fac90b485daa3c3134e7b059f8c4ccedf8d083f90a450036f5485965cb439a2952740edf52e4bac5cfd54148ecb9e7b4b711fd5ddced9b72bb01b401fa4b12892f6c1d4ec8c4df801014a893c19bb2
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_6 := by decide +kernel
  have h4 : P frontier_6 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_7 : List SearchState :=
  decodeFrontier base 7 0x190c2602886164301708861288826ab21808834b0970a228daac861b0110c25c288d252541f8d56430172a54e229113e61b0970a2499a547a83e590b952a767d177e30d84b85124cd264d41f2c85ca967d177e30d84b8562893a93361a4ac

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_7 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_6) : P frontier_7 := by
  let s1 : List SearchState := decodeFrontier base 7 0x6430980a218590c05c22184a2209aac86022184b851106c86022510d5612e14442321808831159aac25c2891252b2180882b11878d5612e144893118cbf95b99aac25c28912873e188c04d1e0a82e
  let c1 : ℕ := 0x8c9b38364178c56d92588dc89de46ce0d905e315b6e91e127d94da8d905e5d034010b3765954d5a7a7b19754da2b1237ff60028a42261a8df3597bb061cae2e86974092e8a7b0514dc34bd981b73d9143a3ed51fc1442142bc3ec03cbfff20c48eb9373f9b20314521e8120610c4e23c3627f0e303570fb4fb57c390d2bec1cba3a78e44625043f8480d7d12a648539f34bdff48f14e2576ed4c0e2520314b3a9a65eff0dd1203e43a917c80359de1f303441627f915989e39611dc40ef089504d6901447b1eec10c97ec1f446beb490308004a92dbcd4d2d4697848d459d114c04f163ed4ef88c116e51676537bb6083b3aae4121b7d6ac2c7db0c2d7f6ceb2f09609b754135a445193004001aec516752beb1aec906451466d64f59a4517d74b91465418412bcdd3bf5965cbcc84e3b08e1351c0d5e452fa9aef61b15795430e0b3b452d7b595e452d985c111d4d663ed6eb6dcfd133aaf6fa8d65911438ec45ff0b47510e3ed351d965e2d986bd920172d5a461bc4d9ee1a5e34ad9ad74c22fb91e356b31400b9c53c72f6aef446d00145ed04ba38aee59bf7b8a0c15140c94a87f511b03b6b3103c0f44d9aa301836463187d13c2e306b31274acc2abda890014e44ba8145a4ae3c12578a8c52d6118be41454aa7d6a194147c4300043f6f153267a519643093f554aa39b2d30f65518ba359ae6903b94b3440d28f2939daab6b38f3a33aa17b3f36b34c1cdc1241543646e3dbe3d88b0335e34758e6e59249eacc001b1a18b142e4dec86e9289143c0c0b6a862c510066e69056a961146cb3136b30fbd95acc61aa177b90508b2b569058a4fd74330a5631acc86dc54d5bd71a7ad4e2fe5b83f81e09b14ee1e18750c49cd6c90501b0bb5457b72a862e89db37c4d9aadc5182d
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_6 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x32184c0510c2c8602e110c251104d56430110c25c2888364301248944201aac25c288c46a321809244a21aac25c2890062b9590c1602d5248944435aad4612e1448041d90c1602e56a9244a221ae56ab5184b85120108
  let c2 : ℕ := 0xc0ff229548c24c921c852d9758d41446b258f6be92e2ace074e46eb5a3bfae4541a13a85167d9511ac54642d98108eb6708cc19b6583c442318c632c26e2026b43bf06df3fc40010192840c24c7cd5dac83b50418107cfbd0e0137632c3cc3be46b4831201ae99c374ec29b1f331400b9103ec0c1bfd80446f59e3510c6efbd1ae0864196b3d5efcdec047b9583fea6c0ec13cc8e1d067802d0641d20a8b904bb0b384dcb00fb303552c2eecd500da1bb17cdaeffb03996d001c2ff74bf8e28d0efd0e3feae10f72c192740219582f275d0bd4bb7e5965cd1002f47048fd2f20d84e39983903ea484ea2da2fc5fb397bb045908ca6f72f0822c76d6949413f41dd54c3a101a5122e0c49b84310b4e4541c046bfd721c1240150589235ecc1d46b9172a39dcb14452ddd466ab1a1e4629b9ab696d100fecf903b16deb68b1c114dbb1c365a5748314cd08c00c45d61e3d64ad68a9d731c7e404e39dcb3def1531ab92b6ab1aeca54a6da576641d73f3748c48c08c52e127e96dc1274f44c7b91040c92b013767e56d2eb92b69612d0653249b34578cb8cc9877f200e0c3c32e02e26d26cdffdc0fd0b672ebea541625d0d5ee19533743e53c13047f0f50b3ff3424f4d47b9ef1abea4c95e34d3b0bf3774c0ec5aa564323763d36bbd86c544640b54a64064d51da2160756ec3aedd936198059000efe96244ccb2dc02892f51660dee35c160a3a4dad08986a320c4d3516cecd88f84edd3750effe9ff4a4e127cbd24c41c8c531b1b166b42261a8cc2c4d2f5b50c2fb6bdbc7e1306ec36d5e11c343ce9a064e181a4e3536bf36b03b706a3e09c316624585140027f024c1a397bb53314504df5948231c36b03b706a3b6b0c3706d5e11c0ab258009fc44330b706a37fbe377a5d3860025602cc55976353b3a87bf7
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 5 0x190c2602886164301708861288826ab218088612e14441b2180934923d12883b965aac25fae570a24311c3a94b21809247a20ee5973b55a4c25fae570a249a18ea470e834ee
  let c3 : ℕ := 0x7436831b58a5cf5437fb03e74d5d662cc0bb010ee94e579ccdc15a2940941ab7c5eb5c02d295ccefae01294ad544e1fd6e47af3c386df85bf0b4a5bca5b7e00b4325c5c7f805aa1fc3c1b2640938de40d2b62f5830c58d804fa82cd40e39796409c519e47aa855362f3fc478c89c8849f2bb961dbbcb8bed4016bc8d5225d269e74d55a86df06413a8cafc8d1c659b8989028caec76c288904ea326aa075a0e18551d0f2bb1c48d965ad683bb6f933b3742410da47855a94e0f5ae02c0a6cedb19d933e5a8c4d0eb0db16024a6c910004fb1f00bc888df28d134eec30f590459430bcda14bd329e10df10d10062b337ef1e3b8b137b530b7c7732b3dc582b3af4722d5c885cd6054cc76cbfff72e8ac4829806bb2409f593a0a2e772ef1cd5167a5b71b458998a5cdb218ab3579d5a2a7b28197b806baa016e5d41326ea446016e76d75cd226bb213b97a43804dac1089ed4e2ca96cb3036a386263f968ec5517b7c4c1c0e12dc60ca3b3ae5245526767bbea37c1575904904b8550e5ac8690c50c6bb92563925641c88a5f0726176126bde9bb007b9838e4b0fb533b5b5cdb2721763b404ae62d0e35c37e7c3a8043ec48539dd3763b0bf9440c68b9d2ee6c5acbc90485ee410d4152214686c3ec2df055765e0e807487b90ed5e6a24119ba8043e4255a3d9257590274a602325629e0b54387189cd497c154483abd70510ec0d4dadfa316d809f8452e7692e6c82132f32d22a0e5d6790b90c31c365ae40e3916692848e06d01ec12d73b322b894a01feab912c50e70d3930793e1310e34a5349254c09312e823d5f95e902d522e40b5607080a9822c76ed820ad89570c48e02af28e01e353d8ab60488da932b8c1e4280780480d3124105e0e74e4541a13c851670431b0f
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x66447522c10886780b5063b3074204d363166ad0348ac86f6e1d71f2488d81fcd7886dfcd904dc058b55d030f3d7ab049837bb6569ac782830cddb2adba43166ccf496804d25e507bca2538286604d8d62d91e9ab37619165f9b2088642abadc55adb253166ccc3886dace16c59b331c68c2b4320cbeb1db85b35785155c985b2b6709316db859b33a6b088aba1306552bade84f210a243265690e84d7214cf6c438507ba3f7afeffab58bf833f5cbb346bec8536a3017f920ff8cd38dd995f63065ead499816d705588522c82080422dae411984a0c521b1a12b798359efcd3e966cfff84d64f7b93f4b4e30454a9dfcd6b3d9548734e6cfd90eccdde7b13405744827505d5334374451a02ec062d728e1d9da4d969acc86d6b3f46f04ff899a3f886dbb91bc31c9ca9755023b34bf88000d72cb2c3ac1b85167c296c2c1eda8f69cc06e1472ccc59201d3bb3036c4c1165754cfd161547ab809965da8c801b851c8b565137c94885b63411509fee33707f8ab204c1f3521481c7b2aaed80b852031b4e53a167fec3ac13db6e2197305c8f7aff30add3856fdf97b16579484c172684dba7dc8d0e3c812448e0595946ba8320c08c2d965e28ffbe880ce57bb60e14d2d8c2c597b6b91c203cf5ed60e1716d1daa5c8e30f2bfa0c3e30e514030b01322471aa769627f0278a73f51cf120c7d0e3d083dacc71f0098b76e1e61e547227b20d48a544da4fe1ab2d25a19b11486c680bb0452e568eedb89dc65f7f92160c9d1aea7f4e1e17feffa28e935c9adf6c04c4dba6a6f21905acd0908e17b3f97db3304006237b07f8600d380e0042208fb066f8515b5a486a62108c0327b60160004221a386e97f3ea6c4d4a6f52de92caf6835a595fa9b1b522e6c3e68bcd4c3040a6f8ad657dd0f44f72ed12e30cb78079d3
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_7 := by decide +kernel
  have h4 : P frontier_7 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_8 : List SearchState :=
  decodeFrontier base 7 0xc8613014430b2180b844309444135590c3602951069612e14471b2180b552a751288369a5cac3612e15ea24ca4ec8602d54a9d47a25106972b0d84b857a89326d4a1a6c8602953a9344a20d2e561b0970af512651e6d4a628c8602c14a9344a20d2f872b4d86c25c2bd4499479b52b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_8 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_7) : P frontier_8 := by
  let s1 : List SearchState := decodeFrontier base 9 0xc8613014430b2180b844309444135590c052a20d2c25c288c36ab4d90c3601a584b852a88c478b55a6c8601a586c25c2954462b55a6c860229126978b0d84b852a88e66ab4d9089369a5e2c3612e14aa24518ed569b21726978b0d84b852a89146d2a1a6c84e541e2c3612e570a551228da6c180746d
  let c1 : ℕ := 0x136c82d9f49bad6978cb9bad78d524b856c32194e17c3956d42432d16d83fd9f343bf849f855f583f6e1f8fb6ebc8365978b4013d3016bd4d4663f44e4cc89dc32e86d20cf5437fb03543503ad426c4cc88c3855c896224e950c90dcdf236ca3fc693a9437b41bc8e9e8ded0722d5c88654c81034c8cc12040def6d074d103ec0e6c3c48e36ec13f221d32331cfdbb9bba47bcee557572bebd461f85af848f896b556d24e5d2d7a58a4dca17c0d067e034cd6e0e046d22d851fb2bea6518e87ab3c26b07adf8d9a9d763d93dcb8fec03c11d4bfa345bc26ba3e6ee51d4b3d3b03fafbfa7bd4bd13196ba3fe8cc63d985d6aebdb331646eed10dfe0eeb57b47af22c1aae433d48b96083bb853f8fc55ad8211507b82195e8dd7842d030ed81ccb9148fae334ea8ef48597b770722d3220fa345b397a0ee4e16bcc63e6efa0c75bcc865b33165ede833734ab9a2f5c35abb56b2ea36c0d89540c74eecd4810eced70fdd467fc9bb4bad82060ffeacd70a4fead3dca3c9bf74663f86df0de6efa0e3adf0dc0906bd89fe3a1c1ef6ee3bbd70fdd0663a1f127df0dc11004f54c8f16cf94b0241af627f8e8707bdbbd13e31f76b33167dd479f373476f3738db44bac1bb32217cb80bd144b556206597067f1b33165edb06b73d5c4f55d4e4adec00721d811483f5c30e396c8ac126ccc597b7591a4cdae397bac1c8b42cc32d753c743d19fcdccf0c0d0cb3956aebdb33165ed06227b150baf1d54144e823f00d38ce5688107b78b5e04405ae66160522c0800c45d9766c94c192d7c800c3ec80ee54002e843efa0e4de639033234114db48c80f8ce6021096cae50a2076ee8e90f853b3385cc13ae6b4d46dc2fbb5900ae8f1d1f2d6e4e6cfe81c130441a6cfc86cd8d6081d8c21ab346f41886ff9187ee8eecf16e9aeecf56fa2c1bd8d767ddb42adbcb551db2d8c13b9320734e6cfd905f3c8b1eb4dc2d46f639ef08ecc055acfcd39b3f1c3f
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_7 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x190c2602886164301708861288826ab2180a5441a584b851186e76db55a8d36430d80d2612e14aa2415f6f173b55a8d36430db6d2612e14aa2419f6e76ab51a6c861ad4ecf16db4984b852a89277db9daad461afcecf16db4984b85aa9544743edced56a30cec3e78b6da4c25fae16aa5510c0ea
  let c2 : ℕ := 0x8161561950bcde5aabd41d363840976c214bb64153072bd353f76caecb1da47355a605e55ad7578db066d71bc5815e374a6b4b2c76911ebf2363bf47197662c6de3fd1cfcf36b2cb1da465978c66ceefc5a46ca6bf69ee90c6c3c4ac89a43ac5bffe73c24b9e5322763bb12bdabff6bd1c8b650e75cfb76b12b4c455eb315a06489863ae82e44866ceb8118d5941f945748d4fddb2bbf5f0dd9cdd2e52d1b3aa752eb416c6d73214f56ac6c66c83eccd5e772cd2150c82c6df96940c552e448bd7e3595f86b25b627fab3a1b68362973d7635d7a37c874bc17c80221335b22dea76ace0766c209ad22ceee80e90fa3c868550888a47e3c0cdfbbf0f8fc4cda0376b5443206e3feecf6e2321d752ed2ac2291f8f056b5675505876511505604d2b2d61d94450268a6c2b2b657ddc876bcfb6f337bed4fa3cded28fc1cb20cc14caf4eed0e3cbcce8f20cc63c36f5cca55c484595c97b047625dd95a512a4024c306bd54675b4e05ba9adedf7425297d0ee4f16f60e8fbccd8ff6c32deed17bd72123e10bdeee76d143c81ba4841b52dd945b855f39540f26c013a3e53c9bca3450f1a0285b0db0136035652ef0e5de770171b8d2ed20c32c05484c859ef3e5374bcc8fb5d4f3a3849f86c261af8f3cc63ee4f0832c743f28f3d5c9bb8ab45efcf5853ae1521b3312b4a8a3bd8b67b37a74b654ca84d1c7ce8ec095227f1065143e5a4acf0dc04dd2fcd9db0645556b7bbd861521f056a861b5fbc64db92b2e5410506873605d06ae055a4f6a120629b8f3f85924e13da133a3471f656cac814f670d518801b44bba8b065ca13a6a43305c96952ed95a8bc8b10e3cf6e04553e5ad6c21d7b420e5965ac94e5e83f8562e1af853ac835abe1720f811944ad0953046aa2c7af6efe8da0d09dab5a8a63ee1d034e08981
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0xc8613014430b2180b844309444135590c3602951069612e14471b5590c052a75128834b0d84b851208f16ab2180b952a25106961b0970a24ea4af16430158a544a20da6961b0972b8512752678b7d90c052a651288369a586c25cae158a24ea8ef16fb2180a549225106d34b0d84b95c2b1449d4ca0149
  let c3 : ℕ := 0x5c94b7436abf3728e52d26f94e2da2b49eb93349b533727675ab3be7c054edaad34ef049f056803ae8fa3a79d349b9eb2caf933ff33260cbd90f80f3cfe0c63f16f94d4cdc9d9eba3e8e9ef2d16ae6ed34c65324ca435c48bd09e5b21d765eb1d34c2b36406a22b3c0b02d0876ea6ed6ae7accabd47419c1abfd1e8d6a15cb0a8c56d9440d020a14b6006027c895341e6a5d60580b30274919b8e9dfc3454e0f84c1d21870ae13408c6a9b8fbd70926b4d46dc2e42c7bbd2070809a8c191d075890a63cf6417026a2c180d0042cd88c29905c62bdbae7ad5001327f6d4ec11bac2c1cf4c94c19ff5e2d502988d905e516a346b0cb05bb5329378bb02db4bb19762cbafa2f02e515400456e4a516e30cb45b20c758b5e35b4b8c30bf32cb2be00e31831f218734468dde7b7b6b90c2f4d3fc1947165468030cb58bd291540e18c546dc2e4ad16d2ef8de1b06849fdec642af2e8ffd4c6f0a2e069f3606c47582f2830bc4d45b1c4d36e3575f14b76351b70bd879790c2fdf04d0abed20545ef86ffe4c533d34e37c2060b3214b50ab6a358cf5d8d46dc2c10c965bcbadfa8dad3cf6d1a1b0cb205b87ecad2edb0ea2f081904c03e1b5bbde4667affd9e4013251178fab04de9e4f4d1d461b394f2c1729797935e358bf259600f599a60136b2ddd606cd581c92c4015351b8ffbba0350416ca91582d40981c75d31d5a6c53b5fbf57ccfb4e8200e63214f52ac24ec4c381eebddfc5bbf8fb47af855f1db33636e157d1ebd7b94c8ba23a1d2ae157ce8d1ebe8ec76cdcd70e6109ed397b12b02388558c16042080298e5490e7f04ab260478ffffd9c1db25b373e3cfc276e9b4e5eeefd85bf3362def3471f1b5f25b1dbf4337345eff773ceba3ec0ceec74d10e1d0cb81790ebc3ec03fe8c0504709850bbc75329141568b50248b74a6336fd4cf338fb542d409855608b9505c75055a2d4098174a656
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x2d4b9e4967055ae76e10e76f8afa50c4668ae7801970f58b465ad351bd1b5e540cbacaf91d32230481b133458b066468ba2be08ab66074db4a81db30b5f36358197615ef70e1d03484c74dbed3db03bb35e522123da0c48c84d2874d3d0b3b0b3140d103743541d304510ed001c259ef596fdbb7a9abcd3903e8334f564dab3013fa3683693eb75d3074933f8e7cd26c5162484f1914b443a246b1653d18af0e07ea7494f401f34f50b3c268b5c3544cc71947a9773a246358b9abcd30f3023773144958b562e516abdcb30a7b466d686c7a4ace5cf42ffc7009887830fa994ba23d404fded05ea7d502386d164596f59efd77f8e28d0e3cd0454693404d16da0ebaea50c3937ead190abfcda8b4cb340b3c268b7e38a33446343a0748cc59d7652df93d6d136def270d730f36932eb1342e7d90c2884c83dddcb6dcf5c103c856bbf8addb5d4a4d07577f1ab803153209d32e3fe1ba43ba304a3a7c8b0135aef5b2fdb30b9f36341bfe1ba8bf841519a295ba5b0d0c6aebaea5a8b815093f86c2be000d1854dabc828599414b7e6e5f8b36d1d4b418f994f1bb9d76f1f0934c2e7cd8eb2dd998df6c360b93640c835c2d1c2c7cb1bfc8c837d26c831daae40ca4c8e1d70dbf0f52c2bfd32f6dbf6f1cf4cd8e02ee0d216bbf3cd8a5f8afa0ff0e3545754c00d81776cda5b013dbffb42f3e8003a438e41118737f60d7ee39f035abe3639a3a748b7665edaad0548b710faf781b356bbd6cbfc2f2589b832f8e590e9ee10e76f3d7678afa5b4b6e379df3b153b44129aded8e454c95843a7b013b96d041218b4653258bfaa7b4eb3be7e73a438ab5cf43166e4c8870fe7cf252206fdbbcb031d35eb76626f9e06a4648129901a895ef859bb5c00e53b00faf0fbc34d0768315b3be7bc0445b0cbf351b26c68e4f16dd8d17140d16da0c6efdd9ebfdbbc306386b1eb5c50345b34b45ab6ab4d3bcc264a6b7b7dd34115a4c59
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_8 := by decide +kernel
  have h4 : P frontier_8 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_9 : List SearchState :=
  decodeFrontier base 4 0x32184c0510c2e864301708861288a26430170b0443a184a228e28fc643017088a83a184b0511b0c6

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_9 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_8) : P frontier_9 := by
  let s1 : List SearchState := decodeFrontier base 7 0xc8613014430b2180b8443094441379b6d56430d80a5441a584b851246de6ab2186c052a210e3c6db0970a2491bcd56430d80a54421cc0db612e1443c495aac861a952488439d87cdb612e144601e24cd56430d10873b0f874db612e14492300f107
  let c1 : ℕ := 0x286cb1bc875d323e31464c9fe37f1218fc65a9c02ce88e79624517938a349b843065a88249892d688f01e1a28c6f516641707769e07944de35624ad2ed19cd7111cda2cd14abc132f300571164002766c88dd0cd863d0c3743ed85a5f71aae045ebfaf2d2063403643e01a4b5b45fdbeccb324c8e1dd2c0135621073f16553346b395a0e3100678edbf66360195a57b0930644a8b48aed81c201505eb50400524512455fdf33c15434a9d1ad2bec5678020a0dc8ba64e3a7dc0203a42f7ae10e1d51368b70b09359ef991f4bb4c8fd8373c20148bfd9847590c18ca304f25a23ca9141a61f99eb7b531028eded14abbd7dd875c2cb9a926eb263c851ca0241a9adedf7662452e933ac32b576fffccd42451c34573a10e14db8d028f3ed80b39086272a455434ab4cce5a8e16c202ffe0dbcc2c1b751c7e4182242d03f35532b4af291642d8a42e52d79892ebca6374ac597b4cad307afe111bce24401268a9d820d32d5ace2cdb8f3b1d6b5d9ce58be04310365e02d433f1e89ec200b81acc18200bc83ed67be5ec19993d9b6ab32a2403879ef492d54070d33fd763b0b4ab0931e50064b80a42bc51b60c10e35a8cd213a232ae6b165741bb9d522d8125390acb1c66a0870b57e70409050fb493074b95a462962ac74c0dd84d4e74df8d00c20c10a3cbd13b4acb2f7f3204bd5614208975856e003db3afb78b08d5307532d60d002c26f9ed05421146ecd866eb52063d903e9386c86413878d233066b519b15b3242d9bdd3d857ad46c12fd0856145e5d235257b949252e6bf19acb60425630bcceb5f006565845a6ca6f030ab1db06460264bb30cb9db36596f06732d40f32ef0c1d0668a8e9d52c2eb920763e5303a43c857051624a3c37ba3a2ea37bba7b843b99fe2be96f0da53bb
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_8 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0x32184c0510c2c8602e110c251104de6db5590c3602951069612e14491b79aad26430d4a88270f21cdb612e14492bf1bcd26430d4a6c1e439b6c25c2889c833e1a4c336180a03c9f439f8db612e14464270d0ea
  let c2 : ℕ := 0x23dec0846fcdd5154abd9b0957efb2bd92bc0b4bd84e9398f52b3a05605851738f7b0211a45fc1274282cb4544d0ebc04658a7659643063062e50916723bbc72d41f9d21b3de9e6604d601c58455c9cdb2b32076144da2c4da3b71eb832f786757bab3dbb542e4c006c808dbace4db36f3d1dc0b5500c55533bf6614cc51163812b4a14ba2345529196a916fb25501246cf10ba6b4b0082883acb2cd8efd1566160850614b4ccabe2cbf2640c3134aac4d14b37531e1c01cb4528f0550d264306340391541154c8f06654198ab245064c8fccb7867127011ad14aba4491da346663d84c48c52ecacf0d895181e84663ecaccbcdf08e4cf7585c2403ce36a04b7941a45029894b62b2ba2067e4f50f742d31eb3872d8145541793466af0000ce13f317b12f8b4b55d1c262a92cb45471080eb375f292d936c0ce98465a8d154cb4658a7612c6d7d6731ab2082d494d8102e8a2bb956fff28fc318c20f75506bbb0c35f3684bfec08e2146e85876101c34a58b2eb6a4af2ce40a274a471da5f719b063643325a2c4ef91467aaf58ed17d6e5c6052b35c56b32387500da2c4c5cd19cd6af11aa33393ce0b0f4bbc6aac97382c3d2edd15af4ee10f91712732b302372af531ded84a17f3cd9bc2ccb8d8a3843549449500402f68704ad0f4c22d7decd9b9457d646ab6e393b1601a01db14361446f256456b1b5fad351bd1b1964ad2efb270e28f8dff428ea2e5bb00112baa5f7d8257b54ebab3cc440fc39137b12a419bd53df300673083415cd2bb5078ba2b127f7aa12d1e0783a091da6b5f93939752ed1cf09d9b6151b66d685869b261a8c202ad190db8c5c00ec5af5627fda41d8a3d878d4ae45c74900fec0ec72f25be505f7b5465aa40b5461b3ccd24012c420
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 5 0xc8613014430b2180b84430944413e5bcdb6ab2186c052a21a4c25c289248fc51bcdb643012687a3c15f8f96930970a24c98c9c85c51bcdb643012687a3c7e0afc7dbe5f0d2612e1449931938ee
  let c3 : ℕ := 0x78b9bf83f8b24668865ff53c77f4daeef94db3c3a0356bc136bb313f486e6c6e3eecf56f2cdaef01be7259887481238704c133231ebacab6e944ea2d5ef090a5c5f1b8f616f280cc4fcc944cb0dc2d84d89bdf8e0a4fecedf9c525b20762147e15fc96dd8c97ccb0ab97246cc94cacc81d851368bcfba03885aeeadba9a2f3231eb8777a79981b3b2832f0b3bc47650f1d1c3f4dba0308bdab7b58138b0538eb935608dd313f7809521b2d83aa0325306568e2c1325f8db59ef69b9ab6540b08e029ae4f6ef96bbaebfafbf04ea7439cd3ddd3583f093bb3c2884e32cd8ef0176be4e2491b8fc24e12801d985e3ff7e5aab6eaf059cfbf3496ebefd0efecd187c76c6908b96296214455908b20943e3ffc13485a29d3d780e70a905b5a6f369570199a4892f37ab0661b69489e0301312b276b4e38cb066938ab724d8d6081d851368b4039dbcf56c7e397bb0464f256cbf49bad1b2c38e6b184db87d950f38766586bdc335362725103f4924204d8c24f63497b67c0595323d70ad1426acd18454a3cd5918d3430496f123c2b8afa0e78bd20408f26e76cc15a25b7646202b30a3362db4416d6938c584b093d59ce7169e8293e3ba4acf684b93dc65596d1a3811b8fb034cd863528e1d5eb093763115c2deb04dd8eb15af610eee5af46e3d1d4841b3ecc4fe80da6c76ec116550fca64ec112ae701a1b65584da2c4590bd2e047a4cc5830d341c7336e786cd28e42f4af220fecd38e9ac36ddcc5af336c6cd3961b56410b8e14a36c321bbb550b8d07b4e4916b5f945519393c051bad32076146406a3980814478583366ce3b23d38515285f492ff1509154019ec8f43102c5d9bdf3006cec2a541a849c4393d87b302895095602f3625e183811cd192445709ec3932e54007024ae28fb2c50c4002528c70e45504574a739205fc3f2ce
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xb2d2353c8ba478755ed950f3c35341d177f631501736e786cc4506392b4033261d42549073024a3b61a509860811bb60251b867e92195359eb4587a642934db7c861c54d3e325b3a76b0e215f849183070cfd0211530e339b86a17451d0061cfc216208aec4c22cf034c0845286730761fce2195953c35ea13f1f94c34fb7fe28672b6d57f3883e325b3a76b4db7e7a424c1ba67ec7ccf0db761a6390e1dfc0138458985c4e41d6d0a5cd498615b82b66780f1fb8d0749562618f0781ed8a2008a3a9021b3877f079ea108049cdb981b3463f57b87528dea201ccf29b61f93d5a1eb8508b9022b035a929c4e40b512a814534ad8b308b6a023207d8fcc8138b87b5e3c30484257ba46755434c3ae338b42da1f36ae9320551e174adeac26ff502a6f87f338e1552c98f0dc817aa3bbe5aab8d79f0f3152c12c8138b08bdc84201275eef12b4e3ed097551db7f3d7b882b6a94e3d7b1db8746ccc97dea11a022d997030834a713543e03cea6db7470429bf4d8c4d473764bd1566032d16e1dff3cfbbe42d9fa6cf2f491c3fab6a2ff13cb760b318f73cdb1ab48a8b998f707f656f98fbc21c7fbe5c33ef38ce1d9a5f4c8f4bb016bc3ffcf04eb1213d34ab643463f45dfa44c8c24e1d1ab40364368b06348a8b57b54b06408f40667ebdd1b8769afdd7b44edc038ccc63ee51e3fb435b2f293e961bbd4cdd2276f3d5b1f5a9f768e772facca4d699331bec946592ba5b7d65d9644a12bae46fbc8e770f014f65eddacf5044ca663cb0e39e07c5434bbc05c1fe5ed7b60c8d38cb9e3312dcbc2acb456822d46d989d6cbc22c76d6b09d831725306f11d6fe835435a273bc67ba5af70aeaf8cdd8e2afecccabc3ccbbee5b4300356b836f763b0348b437f8856c7c76d26e8a40ccaf1f55e92eeea697dd8e2afeccc0fccab3a548522d381de378325fde3
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_9 := by decide +kernel
  have h4 : P frontier_9 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_10 : List SearchState :=
  decodeFrontier base 6 0x6430980a2185f0e86430170b04430944713a190c05c2c110807c3094471c61d0c8602e160887c3094480391d0c8602e160a64e24911187c30958a24024cfc74379acc8602e160a64e22230f87330958a24920168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_10 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_9) : P frontier_10 := by
  let s1 : List SearchState := decodeFrontier base 8 0x190c260288617432180b85822184a230a90e8643017088612c14461be1d0c8602e11148612c144623a190c05c2b111487c30960a231628e86632180b84e22290f8612c158a241a18df6027291187c33184b056288c844b0291187c37db6cc612c158a2431dcc8632c8e830
  let c1 : ℕ := 0x9f39414491ce30bc3ca43f317b9ed040cfe17941b4e4ad0fb627cb7c5bbf5cff4c3abb4e44d5cadbc66b31440a8f7230a3f52c67d53954bcdf3c13495483f5dbc70c861687f0b7c257c1c0ec0c40003686374dce19ba4ed4fcfc942684e641ad4babdfa9054ae90aedb2362066c38daf11ce38b3f3edb4888182edc04379451942d386f86916078ba637b4d7cbf846d4e58ac91356c1244b0cdc198080c3282b579636630d6a4818ea418459cc6f10a453145ecf488d81ce51479131ef8a0c5288bf1cbe9c46cd22ce1b9d3c2733e3fea42b616beb6fa90d37737261ba934a7b1c846e57330739980d30c28f81e35f6e51742512d7f85e1ab3573fc25f8489ec9704f1d466867dfb961082d80861254f22cde8d592b58d0cbc646d5d2b795aa3f845d9439b147e111ba7683e5463386692a340e755ce72c12d8d08b50825a9f578cf6afad18cada3b463d5624f3222d516a88bd5518c5dc05e74127454aca33a35d55eac8cc61c0515611e7ab0a784d25118581e4a31a422c12c6ae9d7a280036820a23579d0731db08b993385e4f6beb5de36a223fa38b54b1eaecc0a9cb287f37ab285f0730e54b01b0ebc345d1abfe38bdca75a2edf341cec8d18bb72c4c8104b635ab3d4633daf9cb63430e808ccd8e4de545d6a3984cb1e5cb22b54bf34187006f33cd0a453c24741cc8cc78bb308dc4543707f00bf41eb67df953ce328636a50c3b5bf73cf406f7336cb91af0c9515e08a23ce4e2e4dd2b54b1c0c289366012ce2c22e4d980d6e5841020345ab3d177097962a07b67d87c0736aa2cc6e52051afcd96c98e06d58e4d981c435dc102b58d3dff924e2e545362d0262b439bbf0499f5bcd2ac255e45ef736ae78ed095c97ad87cb8fb66409d9ea78edaf5511a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_9 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0xc8613014430ba190c05c2c110c251185487c3a190c05c22184b0511c7487432180b84d221f0c258288e4a43a1a4c8602e15888323e184b05126925a43a190c05c270e8647c30960ac5126906
  let c2 : ℕ := 0x7a3254accc8f71b14d9f07d945a8480da093f434fb9b15e537ffaa4e46d62b0e322434f91ed562a8bbded356c1240024cf0cd14ca45c1c65dd3b257157d6519af380541b842fce0211bb6141bb9a7d5f13923304d1a458300c45efdd3deee451b14957d6aa1828dedf789ec0d0078ad8ac91356c4091780fd627c1b024fd0d829994e356462f49911d86c38a4c00f0c24ce2cd3157d45051ccc6c14517d5b110d012cfd0d36c24d9ef7eec11c8f5fb8e0933e3046663ee6c0248e750ed08614d02f3f436009ebccd551418e4c7a32223b06bf6b48334e8d9ede8df8f0eb803d0daf248da21ecd07ccaff5ecbccf0d5140e945d909ef8ffe1d57b50448e397ec89fb5eed0ef6d41b063ad73fed0e64ef0e35ec116832479b509372014a8f721056c494ad15fd4159e095a88a119aa53c49f2442812efad12f1822edd3e8fa866b1c67a38526a3a79b6fa901402bc0ca514405161ec56a9ed433c9a1429476fb2d6144c71e0a1db15b0036729e813622e05449716fb796c424fb90a06aa3c18b63400c3f51b7830578372b1b5b0f0cc4bebce13a526433033f8f454ec897ef8cfb6d39e17b2aed897948e336254abbb5611a371992e433b90d0a4e408308986fab2245008921ac3eea818881afb024cd80118b62548e53b5fb223c37aac5400df83139ee54006c68dc74beeb1619e0cc00cc5efbbc0fb9ac1a9ed0500ec13ec53aecc69d4004edcf7bebce10990268d0cc957c1c7052e48ee3acb4855987e3c3bdb68345305d7cae770004096c0d38ee429c4f05433b14697edc4ecbb1deb986b61801c4df94ad15fd5daee79c6e3d18fd0b01363be6c5cb754d985d183668dc6643939ec77691fea3cfb15ddcb6c86a93d5340fb04341b0e34e4890436a7caf6b5
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 5 0x32184c0510c2e86430170b0443094461521f0e8643017088612c14471d2230e86b32180b85626910767c30960a6512cb486b30170ac4d220ed187c30960a65119107
  let c3 : ℕ := 0x6666944c7b6174dae097950911b022e6931773a1841601eda4d096b304302620759addccfdf6ec10aa3007f51541d361e2f33414455113b6ce6937fb414b82cc30c19ae41427d332b5a6201750105076051abaeb71eafb7b9446f3180e1a797262bb004302c4ecd9bda3ab0ce45536b2e028a78d385aa89785d195cad103f28c1810cc105853ecc37d9854e438c892b486c26d8aeb5069a43ed6f3cfcee9316e2cdefb54fb3f642c5a32df6d001ab59a714ec2d8af8dc347131440813042da4247cf0d3642dc37d0806ed1d5457af38936b3c66b380b4fd1b4f301d4fb90666ba440ecbf7a098e90d27b41e1578989049f00fb6350ce4199007130c398157058770d865fc741916f53003b4460cd22145d256192cdf9614cc2d4b3177b2c196c405f6ca91c746a23d500342b2416753c0430fba64c3893524146a605d36b2cc707bba4624152c44dac333930ee97268043cb4490e1237c21be850cd990014c15994b352b1a7f5175f370359a30c8b3ea370b2934e4fcec4d06c199acadec0c668257d3c57b934710345d40a60fbaaba549ade0fc99ed046aa9114f05da626b255f045684e7da2cde0f41a5468f0c290a4c6a5d7c8d54ac095ef32de91c3c4ce2065911311bc08c9d6f17aaac18c1a927a4dd0469fcda2add0f4579e14693c7f4984941bf4c1430851152cdfbb128881a0c4c7e7c4b384580fb4b3175ddf56cd0e1c4c479e5b9e7c87d1e0ba9766a453b3200aec66b18bee41aa8f1cbb9c143801433b230224e7b10ac50e2882b860c68d04c8a7f56248a19f5a33fd5c92caf3c3730182f3364e7b1fa45fd48011ee27bf4fd5e5ee6c5fa22973542e4d5b371993011b2561bc18b319b5f43dfd4610c20b602
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x4e5d3b1eac26c285d4e5bdda1ca67b480e4162b36b6a7fb07b827698a3cc3040061e07b4238827419ab10603a89b8e70c70cb31c3139416cdecda470f6ab833b1d8730ebb69e9416cd7fb40cee8827693a7c3c55dd98beb56fab6787883846c34c9ac45417b30040411e8241eee5de98ed6d06e09ec00434f6903b36424d4d8d6b3565f7b270c52e4167be164132b4e6b907b5ee26c98b9a48049595e542d2dfee3ecb31e4d98fc43b665791a42261523ad425f1aaeda3b101426546d9a3e849acb5e15395d328b4b3032e3cef6c4e22fa4f1ec24e2038d4aff57c3ae18ba4bc7b7bf72e3f7abb3b3dff7c3045213cbeb303f8a44a33538b847d6cc0c06f711d7e57838deac70da808b31ee3f5f4363c18ba6e08b306797952e60377313b09341b0629681f622bef530de8dddcc4ef03b121f0580c4efd86edf9dc506fc1ecf6363c726c400612e3ce09a0a1db3c05775184d11e4cf8fd412d8d08b624a52e62714f2aad2c34cba350d3b4b05542350d3e24986d246c4cb12476c22cd90aaa7242def4e1f460ae29f44064b69074881562bd80b40ec7988d9f6a75f98cbdc4d90b7db6910097408822cd9f60ae440668d99921c3646305476d18f7350d43e11aa98816d4cf7af0c2d2d3068d45bf2a96144c76246cea76d9b8e3506e272942d3413405131e489cd38dfe03015f80c9edc08b3def0cb74714c229aea1c01bbe18beb5011e362ce49d9d2ecc0a54c023174b876ddce8bb90549022fb93f3f0a8149a8e9e4636dbea720b6a8c24decc44d06cd01844e7b410545139146c4c7cf18582d3031570d92127367a790506fe5033001139e3b6faf30c7cf1b717b0102324ec6900123ec8d383bf2b07b081545dc2666405d15401012cf68912158d00
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_10 := by decide +kernel
  have h4 : P frontier_10 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_11 : List SearchState :=
  decodeFrontier base 10 0x32184c05c288817332184c05c288829043190c26039970a228e3d0c7d32184c09039970a2312750c7d32184c090479ccb85118b0c7d32184c05ccea411e732e14463431f4f864309813a90479ccb95c288c77d32184c043cea411e7c39972b8511510580be990c2601d275208f3e1ccdb5cae144873aa0afa61300e93a9047a02f87336d72b85121cab

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_11 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_10) : P frontier_11 := by
  let s1 : List SearchState := decodeFrontier base 3 0x6430980a2185f0e86430170b04430944713c990b0442021d017d3e198c251271348631180ac
  let c1 : ℕ := 0x1391614453f514bbd6a82aa05890d9131c019ec9ad52a92cd131c3598b4336eeeb20b4332fc785791ed769184087830cb19e34cb31da17d21b4b5a83290a17d78c6f96c86cadd9628e34d5d88bbc690788da63317c56b41ef33c9d83ae430c1093532f12b7d83f1661685e5c426c8d30713c59a6f32ff203b0426b1ae4a73fdd5caf4c6eabf3295ce426f3c50e532fccf569509b02cc11b41b425b2d6c4ade41316908cc0988780848c39d30cc48fb0c510e3ffc6546bd12486f652b641da0209b44c7ad40850e61587808618d15b540f45d41509a47fa412fc7ec1098b2fc7565fb12b7b6027fba20f50575bb0623b111431a01bb10a3ce695fee255c3745f695da408d079dd00327634c09096936954188c05b31060490ec676befbf134e63a68e62c8ec4ebcf8cf69efacc592312b71d395650d51a42751655716f8fc4c30f2edbdaebb13f8f8c8ec61a4741f6b526a6551a1147beab8b9ad1e482e18c615b7153af3563712ebcf12efcf0ad4cbc9ad39021d334304e9a54c30e01bed33a37c8f74b8a302526a65527739e8fc56b5092746341f15a056ef21ed51f83373f3758ce9a54c33e3fe3ce13aff15f23e25293713af3a323be31f87b4e5d0495e98b2fc71e0254dab3bb42b9a38c84dc9ed04688ee9262d0ccbf1dfcffb690c3e430e4934655596f8d459fc526370ce33ece0446de8d9efb1459db32d125a0a03f411a923b5b71f752f762f15a502b5bd6365bf904c510b241409499ad8a338fff194bf8c5f15a312d41ebb9f4723d4bfb8cfb38168ab7438c7d8ac6d72b207eaede35e12e1ae33ece144149b12cd14dc91d593bbd63f4648d51ec66b484fbab48aefe5fbae277f866c2ec390cdfd2690bda39bda4f909b0c3180031155eceec5dafb762b143043f4ec4e578ebd3f5177a93042514603bd5b3409fcd05
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_10 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x32184c05c288817332184c05c288828632184c0732e14441ce990c28639970a21924520643097eb94dcea571e8639970a239e4520643097e9b44cea571e8639972b8511d122903ed90c25fa6cc53a95c7a18e65cae1448942644fb78b2184bf4dcea571e863e1ccb95c289268943988ed
  let c2 : ℕ := 0xcadd2e56de0e7916cc97d2ac98c682ecedaf7882ae4339833f943014ca49375cd95b3ab783159a183c02c8881d6365bf90c3439321241791321ccf2cc12e3f04540d0597402cf2fed8a28ff314cbbcc0e50da8df6c7cc110172d280f12b71a263f954c9ea196f913ced3150974bc4bc6af4a11d3d77e2d80941d1414f2c3d36d03b532ca01d744ee80f2ec839a160b6d74046713859a8295c9d74f2f6d6b4056c7e5dafed9910ead11cd98cf31512c02c8881a3589bda5895e0ed33efb20e468f80ce258c73406cf79d98dd00b78fb54efcdb03f2633de7f96e7bebfbeacf6cde8dccc3f181174c4bc63f3566d28dd95b735e220ccae2532efa4430a10e45398f2cfa258c123e0331a734ed44be3ff32923a148bbd2631aeb312b79e8c3b712ebdba23b003e5a7ce35e8a165b735ea955ca10d6cb49b86a78ed24bb859930fd86295f955b7e6b480dd0f740393a3cb955b0c5abeeeadd10f56a8d003e1284369c7c56b735bb1aa3859086804f7bd7efb4c8ac9707c59b3060ee4500b2d482b9ce30e76d373f03126f4cf8743eb1fb4c0ca1db618cc3c98d1971a73030e480ddd633034a6e29374843debb4e59181307ed869053452a14bdd1947bf1d2f330f1e539665f353b3e284bba5c64e8eb1337642b9db7ed860e5ad00b20bd3374f83d12551747156b752db255f0a558902d5e5375414d7e0e618dd5832b5a3a3cb36e63e173a880596d4196eb8c158863cb1015b14536a20100e24a2b16a45039bf371a7c2556ca1663ebfbac54d847cbf8b8bb4f32f561284d9cd8043ba54e8e5add4dd2db90736a0c00514da8805d13ab97f6786b41db4c0ea218dd0e4a0d4d4a29376536edab9c7417b00794393bb50ae90c630428c93ae7871a700ae716a139fd2687bdc5e5a4c49f2ade6e49
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x190c2602e14440b9990c2602e1444143190c26039970a220e752290321850c732e144524fa75207e32185469ac8a18e65c288c79f4ea40de6a29a8d3591431f8e6662e1443432a7d3a6f5428d3591431f8e6662e158a6510d06d
  let c3 : ℕ := 0xf4504039303fb474e18d763d81daba35b1f76da6374a0ea1f07d86e060b4c22135778a7599f30884cf8356b200d671b9d3358137c074aede879c7568f80196c406acb4800f868911576da65a6c9e14536a2b5e1409adaa02bdb4b819f6f3d7f9060c39cf5f58373fa7c8ff961cf6afc0d21600f4436afe8dcc3d6a2e70449022ee479488fea18b9603ddab14b2e8e923205510d4dd283536a1f23a1b83a8eb183ba13329f10596fe48e3bebe0c81c2200d671b9d006d892d4ccd17bc60ccfbe3960dd9c4eb0f5689d2937ebb4eb5caf31cf1731f4394e42efaee85e45fe0bcd7aec7cfd4ed6879330f487fa6b7eda69568391f43907439245d91c99531d9074795a840bb3e287127eba3fc0c737d21fccc3c92f190e400aec2ec4006f951e19a956d89376713ac3d8c84719c5275e0cd5d3acf91c6b7cee79c8122339f7ac713f7724c8cd5f91bd420174e82cf55d213afd1142f84478f94da81e6aba6b8f83996e44eba3835148f4ebd7548689d65bc74c4feaae8584485aee71a7ae2e25307b90fbbcfbfb479b2d39f15cf7bc39c69e9b6d0065b108ce4afe41fcd682ccafc501e11fb4dd7c4ef6dae1aa86a383e9b734d88bbd806b8a65eb9e41f27468b808ca56cb6c4ebaa2bb73453bbbeca528413a8dcd2bb0e29971f47cfa8d19cee58ee81ab88b6dbd3a81d2feb33bb3e1527f46a1cd0f3ba7bbe957efacf59304c21aee0ebdba4764e9b85bfa847afafef94616fc52b21ac2eccb93bf91bf93ddc57f5adce517bfd0d33399438ec94393cbef6c4eb9bb3b8471b0b45ef443a0b46d231ac437e30782ced86b3d4a13e31596cc110b2d28a5cedeb1e38e78ed53278e374b9cd6e943dc68ce0b7a780e608c1e6909c9a144e6efb47930402e0a43cd695e382e04e58de4c64bfcec79e46f0ab4e94374c86552437442ae8d64f7fe307ba3f73e
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xe96551f5d11f7c4eeabd03aac02cdbc97db8a3ee64657314aa3f8c732b80cacb53cbac0bb1bb123287b5446ac6f94d31ea39e3ba5ecc9d027c34476b3ab71f76448d7e5f4df0d112920280a66efcb359b5d5105186cb38472cea6f0ae78f19fa66d64259a612f4a4f8d14c7646453d4d1c04df4ed16077b82524a483951c0051e12912bbc60ecdcc115de3b12c7b96bcd5d12c7b94a25e65e46fe3618515d722d495d046573255e3b373ba07654a53efcf91bf0894c04df4c4fdfd1294fcc3acd456c48350c970c599f663b3161647b88f904b6cb8934534a73224c58a2a0007892ea1aea84c5a8ebcf892636618b8678e48f916a8008a4e87ce55a34e6c33354002769b641d36397532d18eccc2d72c55fc31f3e84640a77951c48da30a01dc69eb8d5535e2b183b12b56b9e3e14399a54d715d02a4935b143781af46c8f24c50de1c33eeac4acce5dc91ea002bd500c32883bbc4e8e70d757d30ae2450f92836005290be333970e128cea267f7c5521ab838467025ac43d286729b0aef84efd13742574b23c4b6046a78a2dfb4fc50948174f43923df32063ac4f851ad286b642d78025748e47521e41f8028f729cf70cfaf31d2f1cdf73b863e96aafe2e0d1ebfb4e18cdcebfbc250bb9d7913f8eefcdf94d04b5a7e8e3e0d6cb488116b095eb6d975e52ebe5aa26c9e294b8aedcdc2425464e4e734b2dc63ef853b6a90af53412fed0943574e41f8423b9e5afb54d04b096a1059e3e00eae3bbf33f38471a0074bfed78342b23926429c7d35b6cb783f038ca5ef845d84edf12e46c5ae84e816f9f0e649c63845dbe5ee2807326f31402786b408acd5740e280f1a314253030e79d2233034cf030e425704dd74c5b4f5717cf69df23cdd3bba6ace3ff269a58d3f76d16df4d8553a54b290520d43d05e586142e1357ae3737060
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_11 := by decide +kernel
  have h4 : P frontier_11 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_12 : List SearchState :=
  decodeFrontier base 8 0x6430980b851102e66430980b851105349046218c861301ccb8511c7349043208fc7732181187333170a241669208641202fc60461dce6662e144734d2410c823f1807431c6202ee7339598b8512113e9a48a410c82300c71880bb9cce5662e144744267d3490300c7329146202ee7339598b8511d0ab

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_12 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_11) : P frontier_12 := by
  let s1 : List SearchState := decodeFrontier base 9 0x32184c05c288817332184c05c288829043190c26039970a228e3d0c7d3b990c260481ccb8511c91e863e984c04da491274903b9ccb95c289268f431f4c260249127431481dce65cae1449b49e451e863e996c2602491274903b9ccb95c289366252218fc7d33196c049224e92290461dce65cae1449b312550c7e3e996c049224e92290461dce6662e570a24d9890b
  let c1 : ℕ := 0x230dec91ba414dd1c5db6bc3d918265e2ba5d36070ce24436c4cc7d022454ddb5822bc888dbb88051603b1aaae243491a07c89350445742800a2a138cd5cdeebefec0fd7294ca17fc8c1ac64e94ca17fa6dfcf89277099b33410384e3ffbac618368e13370587b8c5b68d8d0dccd5c9924756e6ac527fa8e81e0f2de1644401459235105c0711a8124410d86b83c9d0f88500e0f200244d841436baae22cc09d1a3e0540051a94d133d34d5da600e7404008cb16da70eeea4e2a324458215d52914294d57e4292b6839b1b06100db13370609a61bb1b27788f893e0540230dee0ecd59446491ba414dd38815001e16244d9c5a272b33a5b7e23da0aa80aac0330050054a3df28ea143e02bedc931317787480df320488d0fcfa5d40a71dc7fcf91cfa5deb1d42c8cccccbfc4fdc0ac5aca192350224e3704a5b72048963907fa5e4ef0d53ad74f31db556c910233077ce3881e140a196fc50c68395cff329f5bbf83b5257d6789d637d38c284f8b9f44b6ca026d81a6649531f5950f335360916b0911012808e725f0d985f24de04fdc783c1584408ec6f7ce3815e41faf54162c4ee0c7fc92e1e73724de3b6c2852a1bad143ee9cc0af2438158471abd00f276851d13a1114c667c7ce1af42c0cc681526366a75acc5e20eef188b2462bd8f95605d9fe8ba1e9f2897d0b2063991390e7bda2e41f7d3120d73161b293f86b44b04bb23bc415b2373bc2b88bcc586ec8e1ad12f913e24c527d6b3105724c12de1d14012f24c1514870a00a828537a93b0cca8fbd8e65b0a604a5e0a5906ecc6a256f24de1d1402859f260186bcf3c930a65531cca8e204403d978a8805d13b9bd1001a48bb762bc91d0f740e7c932efac622cb9a6894cbbc4b5ea0747cf79e49a812b700318f1d0fea44b62970333e3de78a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_11 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 11 0xc86130170a2205ccc86130170a220a69208632184c0732e14461c8230c8613013934732e1446248202de6430139348c39998b85118d3e99481bcc860272691880b9998b8511cf3e90379a4c86027269328c405cccc5c288e89f481cade6430139349946202e66933170a23a67d207737990c04e4d2651880b99cad2662e144754fa40c1602712534994621f0177399cad2662e144664fa4134994621f0177399cad2662e14492479384f
  let c2 : ℕ := 0x6cc3ce8ae9143576beec0aeb1c921842a314284152446d809e13e75c6f7ac714e7a5390e7914f66efa6b057e5033e23131753b5fbe089499e0a224539055f4ed5484a8c2806fa50a0537cf648da8280fe63263156115249a9aca692435c9bb53bba48d05ba5305554ed2de02a0ad2f68dbd9c65a4a7c50638af243ceded107d314391a163f589db5e5053e2106293e41d368c3ebfb9aff66ad302b18385af3e455db5d81ecded0dbd3000e4c8436add1f42d644a4c210a31c6e42a69053f2576e08c95156bda628ffe142dccbc5919f611e16e1f947915469e9aea046cdf5ccd06d0a03c0ac2aa08d9f78c7e3391bc984a38f93a4411a9c6f3163e53ce6928ddd1b30d4ed8e3e668280006e69a354a006cd1001750a4343900109cc6ea6c4530aa830061b2e458a11b6b8520335a83149714303388b906ba025d7c9040cee13a0a26798a2d5ae2a30e003e0a38b805d3a83a634376a14434004233d97330af276a24d8186ec6c357c3165addadb4ddad6b814c3914223aea83bc3357cd438e46cdd535ccc14ea0f31a88b6888d18cad56ded37442b838a8dd092f1965681e014f752149100af6baa0ccd5faaeecd6e56d2ab8e2ee535b95b4aae38b7876b1b223604a56bd9364a56bd9707b56e7316e50146a537d9140e5e003a9b9a8335402cf8a3a4de201f66b838e2c0029b9f671939295acc5bbd97170cc918931c5e310f24cd0dd297144eccfbcce3efd863144f244a25fd1282755d64276653e42f534a574ccd72be219838406393bd4d7812cf50f2628ccccd5f91be2d285f0e575053de434919a572215d3144f3357b25bedb5af0fb00f77735724770354d0dd4de37c8a0fd5353a6232c2898cdec911a1c702a324c8450ff260860044144ea6b0f333579a60b1b61bda0214
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x32184c05c288817332184c05c288829a48218c861301ccb851187208f4621cc8613013934732e14482482310e823f1f0c86130139348f39970a2516a12087411f0c861302691e7e39970a241a2f0e7c3c9acc861302a1348f3f1ccb85628908
  let c3 : ℕ := 0x2b17057580393ec2b28352f78472cc4f9ca19de149096ad20549e4611ab4819e348478fef10e4fa0ef0adc50d4a19ca01eccd13d1e95e1c1490958025804803b951dd375a0b50f814d29ceab2f546a70e41d63304a3ff41e03656c14bc98963899e01041288f95d52f75c5f96560fc9c212cf280f284431498f10e54e8126728527c32882eca8e3008f8392356f3fed326fa859165539c648d3f5c0396a99602d51014608a320785873604394e435967680aec03ebc3d30cbbf6bbda0b640ce64563bbcfaadc532e3f9bb7c9710328ae44fe648b448ae97c90e74bc7c932ef284ccc6839045f3ba3285cee0ed4a3810ccdeb1c547c0cd5d3e47084a1b00fba3577f2e9f4cfa2cf8044c4b3cc51426616bcccc70da5234501174108c0a08548fa5e0eed922fe1d15dac69b0ac49511d0f1d2f65bf330f5c6fac4cbbc791defe454cdd91207c532ef31cf9d601e4668eae1178524116e5214ed6ae85330f663f161172c20536056b708043a0d9c2063afec74f0930860fa20a3697e9087d56f549213ccc3c30d127bdab568f3eaadd00502bb2f56da58d81ded81740e4c814ebcd483984741f021583bdb2769abdac47d52f2485895989cf92d31549a520521ffe94c80e0ab59102b2474c26750e12b7f24390ab9b20474bfc9314409d3074598e4f09b74919d66531bdf799c110b9d2ba3f15aa01d03944280a8c3e009ab24458fd6272908911f30670d2405c7c705828003d6b314009136107212c6844cd3e24c28158e3e53c86445ac7cc25d3694ebdf641560183db60b283091434d84842e4d5ad11910a3266efab694f4098c500845e175120ae0b803b6439c549c9ddb724c527fd17c605109914354c0f41e1c10f37e6e8a3195335f3c3723894964680708d3e54302b7852415785f30f35cc0b90b78
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x3b5c5efb0a2767cb3e276a22c289d9d35056a14c295495c2815924116cbe31f01b36234f81558381333cf646c278dd0a01b1484694c6d0aa9b1436f9f783d0450bf42f46f4da9b0f388bb058308742eb0a8eeb0afb6d60cf8153b7907cd5644a51487a53b233e278b5117535591295f95836342b18f4fa57219b1b436c1de044aadece5bed892ee05aba8f4490a4cf82814dc0fd2f32e04b14e16ad26b4549e764546dae0163f589a2be0914a09980da4e60053e20e54d05386e660583e0a3f414e9848d6dd2c39053a4b9cb4ce3494d812d79a8bd18ada0e4f8285cc14e9848818d645e0a5e7672c288ac7853694d0e3ad4d6df0dc392652692e72cf89d4d1e7a0e7893932e04b8acf3192f344bae85044e339d72e27e4ddba47206392a46c38c14cd6df0dc3926a4b9cbe75a91181e62840afb956fb88ab59a04202930a60698a02850390c3efc053cc3d84fccfa018dd1b2c38a2236076874f6d446aef68adef32faadab9b8d244c8fa815a3ef58314c430aad2752108c091ba2a30e12407471f7148a4c7cb0492450ddafbef8913e7ba046027b4a009ce84ea1b02802e91d90cac16ea1e8fcc3914d05365d2f58152f753f371f780546add00e74634f89de9e2a1836dac9cb20e70949ed28504edf414d01bd2b4b463a827385b6c4db0533e120e4125dda273ba6a110551e163e5b8c92e5ddaffb24b9826463b3468e2818a76b0005230a8faa69de8eefda64439a9ba5ef14b8bed44ae7d6f302989e901a095e05009486a7a633902095e0b80a94c8dc63cb6304983731cc82727edbe953022478097110a4c48d644393542a65fb4e8d1c7f3011cb45209ddf84c7ed54b3543a70dcd91cc873094747dc8c39234caf1f97ed025d650fe5bc411
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_12 := by decide +kernel
  have h4 : P frontier_12 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_13 : List SearchState :=
  decodeFrontier base 10 0xc86130170a2205ccc86130124b851144e66a33190c2602e1449230de4e66a32180cc5c2892452399a8c860275e4cc5c2892452b99a8c861b01e4cc5c2893a92299ccd46430172f26630d70a24ea48a77336dacd464301e4cc61ae570a24ea48c873359a8c8601408cf26db3186b95c2893a923a5ccd66a32180507936d98c35cae1449d49118ca

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_13 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_12) : P frontier_13 := by
  let s1 : List SearchState := decodeFrontier base 8 0x6430980b851102e66430980b851105489a482310c6430980e65c28903914823d188632184c0a439970a241265208c431f89ca447a08e6662e14463cae41187e27291328f411cccc5c288a890461f8f24e522652b8f411cccc5c288a9903f2913295c7a1f047939998c15c2893a922310c50
  let c1 : ℕ := 0xd6ef616ffa6d958e0d7907ca8f4a382aa09cc6a78ed0e5d2c9cc8850be11273b23e44fc62554d6a692e82812a36ca464573795da0be22b042f77b0871975300553603ca818a4ca0a27809724d8d0aee354407197554c4cfb8d5700e4b8a5e77028b2d273a13ef6439e453c2839bc521b7b4c4251daf0a82bc6a20a16ffa6d284df36d9310e31278c7cca92e72c80390a277c9301def1dbf7c57b9ef22e4581330fbf3a53f83bc5d2e012939695316452828d954e591608cb860f02bc249d200a3bc5749960e60c00bda3d439994a8c8bb9811f4dd0e4057d3127454691c5c33fa236ad443e144950e33750d16b867b4919048dd06baf4f32650e16b7b731f0c9840c50002bf945af39b7455f95d828a4df0c50e439e453eb27b415fbf1bab62ab9f240cc94e410bba8cc293fa23449647818cc94c8d90e7f448d1445540ac2a35d4f850bdbe7f80c0cf4188540d739a25e02443cfe880e8939675752f70abc88b033c430f313b7d365dae8b6410bb2a31b328445836342b1921e9778ce2e020ab5fb45219c5db68ce0002ccad1863325dd750d00b4f309b714d814c50bc8dd0b1561898fe5aa7b61ce525958313f141f30745855cc36927913c982102144a0cfd09b1556116362930abca6273467f16bab63bbe9ad9116b2ed0b405412c79c0bb4196f93ddb2e81cdba5efe3b236ad443eaa60918cc9bc14d9d5e04ebda53848f06a334c16b0148d4376b418033bdf50d374a8d6f3f409a65101231401657de0dbe7c50bc50e22fb6dda78ed7044ea33e27783ba59178388bea3953300bbace74155830ae6831f0244efb583f27d1fc4e78a22fb6c6cc3cd9d5cc3d8d60fd144db619817cc926eee8dd9842ec48a8ee9c9304be7560d8d0ac64f31e113afbf4606980c3a765d287836cb461b3a2634d092c1d161e
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_12 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x190c2602e14440b9990c26024970a2289ccd46430980b851248a3873e9ccc861301a8b851248c47d399a4c861439a8b851248a5a33e9ccc861439a8d25c28924533e9d0e66430a8d0e6a34970a24914f207d3e191468a439d0d4692e1449230114f86451a4114873a1a8d25c2bd4492319804d
  let c2 : ℕ := 0x1218edfd11542453ef2120a793de131820fe29278ed663e3bc9312b6f39f5420dbf30332a3f6fcde03314c2ed512a346e8163f72a0da4c6d28f779eb1c8fabb3dba1520fec6916bc460c44763d8b7bd338c3cb344419ca71d8e109336914291b9c3cb6c132116dec5ace0f6d2ae85f1bbe5ed9c6ad90d18fd2ad21feb2385b63b289cb54bb3d08ca85b0eedec0d4fb5378b2dfc3d5a2add02e9014a3cf6f9ff89c9f54ec0ce7d9bb2a966959f598e1315325717e197edeebcfe53db4d58ecb0a890e6ad8819ca59837b94198de20d9f7e0e1275b4418b030f6ff4e9529b3b42ec3d23b9ca4380a383514f1b4b1dfd3865f1e7d4c459c85ba1602f154d51833d8ec17f2ce68bfc5b14e265d2704f1d9ccb3a450bb6d20f55fc51e72d06f63036aed3511730d20f6e854abfe42338f63289cb5788eaec794c45a65cb7f100f568045177f41a55e0d98e7dbe3b554b4ab99150946cead5ace2f94016d11d56f6d58ec8cf8ccd90a725b704532867abbd55c171e95c8caadd056b38bed54a9436016c692a71511ae6e6e4dbc6b1ea3fc7b93ae8f56cf0dee6d1efd4ed592a543259166c28d9319db3b47cd2c1a50eef6fc50d44128bce15fe93fea6ef6d712432bf72c2d805b1a54196fcb0aab90467355774e339c2ded50c1bfece38bc94dbc530b151295025564352050dd7feccecf0d78f1d467a0c644a46cdb3dbfd354d0ac2068003d54a0c53b9293b6af5517bab7b912bd55b6d437551bd8b0432add04268914109991b4e0ec3374266ea20835c47dfcc5d067d7285fb236e4a73e94ec261216f3c88db9ae3a487b66323b6f39cb6a42a393aced000a9e01b74440df0de3898c4f9ca3df41e00cef18449cc0cc4c5c2a92e72c83913de00cef1ab694f43e0efcfbd1f3a08e0c3502802bdf65d4cb148e3
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 11 0x32184c05c288817332184c0492e14451399a8c86130170a2491470e823e9ccc861301a8b851248e4873e9dce66430981046a2e144923961cfa73308e862823b9a8b851248c67d39986c13a411dcd45c289246229df4e661ae4e9047735182b851248c4543e9ccdb619d208ee6a30572b851248c454bf1f4e6619d0c1047736da8cc60ae570a249188cb7d399867486411dcdb6a33182b95c28924623013c8e
  let c3 : ℕ := 0x34420ff34a91620834c749d4cab2e81d053db9c283537bab0c8985b3ef2e03dbc8bdf304bd33733dbd0f75f4df90d5c7dc68c19316e6ed439c20d30681143c9fd9d4381935e29ea64ed0f74820c893e3fb3ba0719390e8458f8d82d307305689cdf43ad8889d67b942a1a678d629f048f5667ec106ba53593695181a282963ce44d7ac5ac24cf6e85af3a09351e7f8efaac537d5d5d3479f50e46fbd39d4537f14e6cc18e3ac527d18d9cd12ccaa94079487b8a52b35abffb50469b3c45fec5978ffed610638367346396deba856106acbac69de4f7fc1ab46357674e935c60f5ac847f4d9cba8d12e5b4fd440a242a42a672a3d8c3ed65290b48e1504b019ca3d109ce7bb147d48422c2a31cfe4638deb1dbf7c19ca1bbd2135e547a549d36b345c1a908370e06a5fde7b5f421ce0c1f63d5d79106c1575e464854c2503419a9083ea4d50275643063e83836aed39c8eb4cb54d194b066131cb733b9a7053cebcc318efd60a490c981761cc346686cb2be6cd26faad33cd656e69d51893962d4233d4bafd56e402ee15072db6c190001344b41c5cc70e50badd1ceb94bb8b103a3b7cdb4619519fc24b44667c663d1564ba4230f36e1fb2b166deeecf3cf44d91d870db8d6d34361cbdd459695924ad150bbfd34646c40d28932d961731c3037c6cbcc4ccca903d33fd5462046eedb9294f4a86680926546730c2bfc19c663ddedec5ad6ad26f14fdd8cb5eb663bebd7fdcb5d80d0b0fa4ffff45cfa2fb51c336b7221272432004053d3a053b89b48423c07cdabbb9b9235a3ea7d4ef1a5b46473472c4cf19621248cd0d585885aa534c0440d863094c8cbd8bdb9c29c748b43a15e1fd1cb6e470e50d162701339141b6836dc3c889b816509c707e49019196116da094898eb4ebd2384d9c8f89e32d8d3dffa0b8
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x31152a93330bac29592ab99f86bab5439ee2d063c32cbae0594f24e413f1f4ebc3cd252a5ab499c893027526780d560193076a14f3a941d18360e324d51d0d63086f652b606d591a451625c04cd103c5ad6efc0d33418e2f1f7714f2b1532693febc3d92d19827fd8167158cfcee6c150035634ae0462d051797c8a0c6eeb6d28f6ea2cd125b8ebb44cb8988bae503ac4ce5a09940f3107f38930d11cf250d54decaed4dee69b1b3b8b0d518e122855b390e07333db86529fed5e7ef5daabbe24638016714d9669bacb5638c5aeb4f601a194a7a04d85a3c14136158fc965ac46485a092a12f33838f33950d226a1344e0e3cdf9aa1662370cbafb3806465869d003b843470def112d3383344e53a63cc60cef7d905633f369b3cba758932fb69153447370d9c9d0da6d82c3cf9ae0d14c625e6813889b817fd3452ae183e8538d2725937acd095e3a15d918c9413190c18e26e05d84f0c0d42632ccbacd96ccd3edef3aee69fcd74b4411343a01e6eadef4e8165b103dc389badb80bb448743ac18105461206d591a4a0c72cb3b9dd36b90e7bda00ba13641f500d11a28fbb3db1654cdffd504cb7b89b43b1e6deed0cf0ef4d3504610355e791b931a8f7c940a0a8b09151fe1a529673ec5aca91e459e05a971f71f7b5285f31b28509ced5b6e64cf6bde0a104d50e72fcf41ced8dbc420f9baaca10932ccc48f282df2bc01b1200bf2e6eab50287f551740eca16264a0f82f562144d1f24a280a243e285aac301a3d3d48986451c152bca104101c2f4e44d84ef4e44fddc276b1e7b87d50e776b09316beeee499e046944004303f2fffa6bf752b2d50e7ba6d1d992a1eef204014ca30a0cf6eaec20e053734c9d6defb9277bee80ca0e714dcb7ecfe18d8eef5865271e5
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_13 := by decide +kernel
  have h4 : P frontier_13 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_14 : List SearchState :=
  decodeFrontier base 7 0x6430980b851102e66430980925c288a2823f1ccd46933190c26035970a249249047c399a8d26632184c07e35970a24924b0e82399a8d26632184c07e3e1acb8512492682399a8d2663218464873f1f0d65c2892483c11ccdb6a3321cfc7c35986b853289369349190ac

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_14 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_13) : P frontier_14 := by
  let s1 : List SearchState := decodeFrontier base 9 0x32184c05c288817332184c0492e14451399a8cc6430980b851248c379399a8c86033170a249148e66b35190c04ebc998b851248c591411f0e66a321809d7935998b8512490691411f4e66a321809d7c3c9accc5c2892483c8a41047335190c04ebe9f0f26b33170a2492112282399729d9045df4f8793b9accc5c289369243184ae
  let c1 : ℕ := 0x297bc4ac1ab8e23bbcdcec13397123033905f532bae28a7d0b46306742d177e14efcc7804d74dc82ecc9fd261226451fac835d4fb8d06478fd30e9b07494cecd2dcc5216441ecd5c92937ba440013d80231e4a5f97177532b1654beb51df3d64cd04ae1e3050d82533b304d47cafab8501c1896ee2d9cdc94029eef22cf8303af9b355248413fed92e9949d7e3bd0a5327123e6288f7c949210eb283ee6603873572007084820d0004fa83b616bbb14139ae97be5aad0463bfa4ff96723f0463d613f7595b2bc216b86df50e76133c306332605a03acbacfb4dbe26e32a998e3baaf0f68301aacaa599642748f80c0cd09393047633584d5189792b3023ff47281f76caef1814e4ed1ccc96c930a1275efba03456409d19b45d7f50e796675f3515023785b1fbe135712be0496ccd60427e3cd04d458381d9775be94a03f341d1e69b354135160eae061151965323f396d2669950fd330a546229c2b0e320f491da5f7898f765063403903a3c9b855f36d76bbaecf844c8c2c7e76db5fe112caf32b9a7786790b033a3c9b855f87726d92157c32e0a819d3194cb703ed16136bbd86e142b2f51c0816507bfda4ff25b844f4c96e1150e0b865f18284d5d56f169bd55f4c96ccd37bd0356f1cc551384cad21174e11ab496d592a5478ab7cd33536f896bbd86c5f1b9027ba86df060b6f5074e0d61fc77a057bbfc454ce8ed186df28975d8f31cf373ab6e6bdf4f10ca75627290273a38a7cd94b9b5d7f3a312be06ceccd25b94a56409e3eecedeee1b7e29c2b0e26995103cab2bc99166c0502b9007486fdd2a763c30406cd3a4fff766d7feaf26f28fd8ec17fdda5ba9734ea96199df58651349db0bb99404cacffd62048b536f89253355816d8c41da84da99243457752b3ff589792a5873a518142980a4ff091033a05267c8bccd560
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_13 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0xc86130170a2205ccc86130124b851144e66a33190c2602e1449230de4ee7335190c0662e1449231208f879399a8ee662e1449229608f273350e864283e1dccc5c2892473411e462280827d177c3b998b95c2c14492320f8ac
  let c2 : ℕ := 0x9e634fce0174dfd3870e63445144068f41ac5144988d3140043898050f8e23d069e4bcc7be0e5133623e4b4f8981739b8f898e41065ff78cee76cc9a57c804c60213fb0ab7db14fc2432dbc7401072a50b4c1ba29d0d36b3068f454fb9062650e7f94ba5389e8325c500c1667ea5b1765e24fd181446e8163f5894c1454cce6c017524e85c5011effddaca1cc6c0068f6020dbef5b14189b9ac5aaac18233e0747ae5dfd1d6b8a4c2c0eea14f3a946100e14c43561a74c8c500aa5a3d341021161b4781906a953cc0ec1dbd458918961a7789383e4c2f02816ce0072f5ee165858ad8c40e46d0d1c163a4f8f95a30e0484e94d849894c609a283bd42d4414499284fa0051fc00600eedb28b045879893cfbb68e53e7fdf731c0400363eb49589812a68a0c03894db10302b629eb5ab9bbedb246a13d5803b5104160b68cec5d6bab3b72cc5af61b171946823ba065ab9eb8f7776be04c0c8659a707a5047a9c81a3d45441fc386bf7489d64ad40ff7754cdf3d64ada65b188dce702b31c8bb2bf74ad944e709cce38d439d7dd94ad5239ce85f71a6ef9504448b3f2a07dd40d6414f09ccfa9212432513d1b04a487302bd8c2ee4182d16074e0d610663bbcbb3e7cdaac34e5178374bba0608e3594e2784d56432ecf448b306465fda2ca19e71e302ed1df37e710c9889b892ad8e8b0648cd5954c8b0403bf25d41d0670989c96bbd67bcd8de9db3b3546c1351ac373eb39cb4b50e78e3c2dd5439d9359564f8487138c8ee715aeb5e8b5655118c20e0efa8dccc1142cec54d1281d47a96107419d8c26272733d453150d1ef2b515c6653633753373751c48610b4f552b650e375501e37bf260fa04d64f8ad0f44ebc5ee7d34aeb60
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x190c2602e14440b9990c26024970a2289ccd46933190c2602e1449238e08f87335198c861301a4b851249047c3a5ccd46632184c08234970a24920af87335198c861300e90474b4970a24920cf87335198c86130208e9692e144923a038e8
  let c3 : ℕ := 0xd44d811ea25b78070652acfac1d1e575144f950fdb8559ad413eac1907419fabe135a304404a03b7061b4db853074352e7237609c2a0d9128728ace18038e1214d8f8daa0a2e705076a55869d043e5d7feef5063eb06479075890d1cae335771f70ec14b9d2076f52f30656de433e4e0d00cc91ebc450d02471b0e10bffbd7e2d46f9019aeedef9af15ff6050bdf3fb346d134383347f214ccb052e6511b3903a5334b700040d8e1b981b12331b0e06383945ac18a46325a3f2607206719fe4b97c8353e1a6f4c38d5131123a83bc6e646fe8ccc48f1d31b0e0834af29930a5457744cd812bc9c8e12d5d04a11b962728e1b940003e81b63b1730a5d5288cd51590026404b25208e7d161b7f078d25faae2c4a971b2b486f65743ef40d8f6cafdd322030f3809938f51051245c55f480c9906675780ae381660307163d189a400fa64e12417d4c17de60363d403e02b8f4517d44318d1ce7a7b106a564118123504c500447d6eabdbd827b194144580ce2813f1e0e41524b758586d8230c7d5bd82650c06021b34e33013ea7dae38665fa045d60926494ce1213fb6c9d9f5a46c2eccd12332b4613a526126f305b0496780ced307a4a1e141c7deb9fd2a525144a1246022a5904783fa269054a78ed17b0335ab5041989371f7ae7f5753e04fa386104800339880d90c6c4149581d3a838fde6286a4ad2ce03e99338905d39aa41a49a11c6c294a415e079499948232e061338aa85d8c0d1e32ecd681c2415300e1334a4a46d440f437f24187e40ed286d2e9c1e310c082337ed4aa5ef133d0de0862aa1ee490154a5012571b2c4dd10728505b79dec1de079568e2962396813e28240406604e4cb264a4c2113380
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xc3990802f6b1d9d4e1031849d0d8f59d2705a94103069800acfac30e0c13516083349530cad90b52158003f94b40a349312d801a287f7692de7bbd419b0d84af0d78d25e40c642d48560927635bea0e524c0ee28b54a4631331e32e4c1c12525405c6d68b1d250b4ba179120e0d51b3463e5200d833b83546cffd622172a81d45f938424f05bc4af7a356c8d36cca9d3d4457a161e8d51128c6ccd56c685af2d46739d35424f8acc91eb874c8e093806a471d1ab5e31a63edc0d4bbf141935b4833d47154034651b56b816d3919330f61b4bf35aec0104e4ac2d6488232e20c34d8846cc2f5cc71c191210ed36d59161e7abc823dff56561df37bb7290392bd878ba071dc951d624cb194b5484dba337abc82a04e55abcd469b9532d8a09311ec710ec49705d035cbb045eb84bfd36e1f0ab07c8856e55954606ccbb8336436e1f297dd6491381761b13b4707091ed6154f2d45800ce16e918eb84781167dd6429441253e07a215022d70639595f9b38530adf742c12767bd393411225332f05a84c95e3a3b734beb44e0c1165509d5fd5aef32584d78c79046cd44d8c925656cad84cca7e914658361855fc94e8f81b44db0a32ff5440306362545b30033c349b0a24b4589502ad2f079cbb54d851b8333c3b13bb35cff3c37ad38b4180ad21489f14b5ab1def1e4f85b05bd2387917e3dde42bcc9354a89b94e49d3d460cc85607359549b9ebe4c56812e3f7fb36b701e5e33838d70ec79dac61eb8ad085413706c704790e64ad561565532ee0cd816ad26cb0d019a58b3d5aef6162d806725326056145ae3ddeb8d5954064d5c10148521bf8e4c90460d47918150b5216f5acb565512ed81b24ab06ce725984cc98141352d82cb6e0534613bd518c9fc9db0010833
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_14 := by decide +kernel
  have h4 : P frontier_14 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_15 : List SearchState :=
  decodeFrontier base 9 0xc86130170a2205ccd46430980925c288c287411ccd26430980926a2e14481cd208fc7334990c249439a8b851208fc7d3c9ccd26430925348735170a24163cfc7d399a4c86124a690e7935170a2419f8fa7334990c249202691e873c9a8b85120efc7d399cad26430925348f439e4d45c28900843f1f4e66932184929a47a1cf272b5170af51200ea

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_15 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_14) : P frontier_15 := by
  let s1 : List SearchState := decodeFrontier base 8 0x6430980b851102e66a32184c0492e14461399a4c86130124d45c288c37332184c049219a8d25c288c4904521ce66430980926a34970a24320b20873e590c26024a28d4692e1448639a1cee6430980928a3e5a8d25c2890c63b0982c04da268b218a3e5e4ee6fb51a4bf5c28934863b074b0
  let c1 : ℕ := 0xa08f7725badb7b679c94463be38e81a6e50eb0e16eb0f12c4b1fc5cb3ab5a6eb2215c3e5c368f8cfce72aee38d19ead0c7948616db6c20056959157638c79c13427c54230db58b733c48f19638ead193ac385b7669bba47c13f16ad26e93d26b10896e3ffba72b55a3ad805a6db9ed469832f1e6e512b5cd0b63b73348a16f3c6ddae2df29c24d2029ccda6df4ea301c2429a6c98e5d1c58eeb158cd5e59b0de1c071cc5406ac21710efb8793be7d8fbb43b2bb0db63b193a4d7943ac853baa14f55fa4ee2d8ee5d1c52112da1b6dc9fd5d33e333b0a9c0836735636db517a9b97742386701562a31cbeb5cdbbb9e3a1521712687b1c65ded511eb472db94afd38645ad5eedd06980163ab8d3ae3ae56c26eeef8f3c2916bfc4eae49a15202b019cf0b5571262014973437c63a1521b996884f8919cb56b0d98da5423d6244895c9c6e6c13df15f58e1495c39c4f6582243c092d2271a5423d618ba26f8334376e5fd6637d52a0d3fb1e519c8e8548689a9c6db453c253acf8e42b5bbb6e4258348923ba0daf02237332278a1719e0294f8ccce72d588573198fb727bb9690eb6caec117acf6e3acc971bdda5889229178219e56e2f5a19193e3cf074b67da4f19193ab319562acd0d19336c2ba181e5e198c64c8b695805729c9a4a9056b663a535c47928a7846e6d2ee49e3cfa4d7a16b6e3ac2ad8a19d49c0420f8e72d56826e4f7c624846e2c4ad5af54b919bd2143034e10b1d04ef51135ba6c1a5f40d0421418c5f16c10c283242fe06521b4c5b0665ee47da65911185034e1d944074d12e485bdb316c13ee31f274454412430cb2d681250274ad0fb32b36b44915dd00340fa2638355c6c0ae1d8233b27601836b983ece10b1d7b451da4d454da8fae0051baaf0d57d322b60b98fd36b2d419f5
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_14 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x190c2602e14440b99a8c86130124b851184e66932184c04935170a230dccc86130124863b159a8d25c289047332184c049218c4566a34970a23b20ae66f32184c049218acd4692e144763120ce661218b43c6f351a4b8511f0ec63310c0aa
  let c2 : ℕ := 0x824e6e535d1644edf2d8084efad1d37ac43641d3eb44eed32938f93618086e00a63feaaeda9ec60fa1105969b887088104db87c1cb4e284fac923488930593bb7f4e1bbb6e6e130d1015795414a853472e06da542355b4c7e349bd231ab344cc3d26ee972be4011c27b4db91cbbbb4c55b95b7564029c6724c11a420d1bbb906e4a596b84c90dc1a691725f30dc569130481513430d589e8b3892460d3d13579e37565d1c4693db847fbf37c9755b653869a62600dd165308a152aeca5b4918363d6eb40984094d89fc8b318350191810856136305c964253d64eec4edbecace51ed4896e55823552690f0dc20b95f8fb5d74a5dc479f78adb489e3f0b9411d8d76e190128f6f69b59b26390af510c40e174416c26cf2e46d114a142835c6452648841fb668f9586bacd868f713a5879f03bbcc5f3ad9e35cc86c2c9ece05ac60f9cfcd5c3a134f5cd1e5d9bcc27ad1a3a8e834536bd3220a3beb791504d0eedf156f61fc49efbcc74dd920f83f7317c57be45c10d7b4ce51cdf815eee39fc5f8f09bdb5c35049a8efadf0a4c5b58498d14dcd7596e640acc959236e4e0591d36627d857acf0ec13e1dfc6618b48035af5d912d71d550db845ceb15641581b82f66a0dca4eb8551814bdb4700e8f3ef2c18cbdb455ac3e1e19d6020e52e3945ab9ebd67c9652f605acb55bb87e1e19d607005a692f88131c54324de07cffe2e5dd21fe16ed9050bbab3c2656e3a1166301b6f312b083d54a53eb0c6ad90d18fe9169bb8bf1bcd3e051bb879293d4bc5465fd093d6108d1b3ceae5918c0fc6ac2258eac60cf5fbb7b67183643469c463f4aba4665aca1420723d1c7e21b8bae3149f56385bac3eea81c8f5c2bb506b26238db93e369bac30d5f4c213d264844b563c6352416cf6e14cf8c23c08206d591a712fc71
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 8 0x190c2602e14440b99a8c86130124b851185047334990c260249a8b8511c7147334990c26024a08d45c288e474b55a4c8613014a922d4fa29046a30d70a249a50e96fb55a4c8613014a929f45208d461ae144932d252e96ab4990c2602fd4a92abcfa29046fb5186b85124d0c5a4b1aad252d5e7d1487411bed461afd70b55127526863096871
  let c3 : ℕ := 0x1efdc18ead7addaadd0bc186285bfe8e32a5138cb103065c2c1004433c3f8fbfd6f4b2a216ff9c8430553316ba0713af80e7b3e9c74082c2a4b570aeda116887a4e38ff9c956f9141388459d059b04aae81f8859c5b2a2018986214d8eb33b1c4b858723ded9c33b91031c5c887b99e480c08014ab2d2868ea5e315619a14f606ccd1a4c1204f5a181b1a7c0e1ff420d177688d056d7293c6054c337e86956c8531c913b8e4c304830d1dbf03390af016d815ca3f96a235815313951e208c766a7869f04c457112f3f01a5fd7961ae51c3814e060c4d5d5af1dce470ee932451c300350304697f482da51394e9814e4e8cc46ed14c3a47ac458773b1178b94a3340c237f4d809343183a1472f215c10316729d7540d4d686aef20e5a3aea394f81166eb39472e5954f29686f22d761cb6eb72464ca59655368729ba1862927ad563da565ceb5c514afb73c40a0d55311b6d7298e4bb3c18e05863c83e53b46c3995fb6597b83d83aab817e079318f3812b7e03e06d2b1b83c3651416f9c95ab9eb304815b0b88235d96b27c0defe1e586226b460c0d38f88ece470ee8800933593c8e95365a184ed71111665104498d10f29c8593e1e58602462da02eb6c60e712850a0d3deb558d597196dc51272b48c60e05016054aadb9c14283763c5384278c68f16f21ca63cc23c27dc468ce51d1ec56de2e8627f3a721155a165b5c627f3a4dec557146009aeb736a632430c3ac0931b555313544cd1a439db13544cd1045eba4ff96434a5673cd512de65f40c9d8d8f1ca470ec945721b0b6443502d8084dce364c345bed0db25b9b803470c82d80b6cd6dce3611bdb3b6c0a60240915945d72513515fc4c34498c4ec72fe9793e729f140dc86098c08c4ee35
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x10d2120544351e3f1e0f421f7e0eeae11489c83460f414ac538845d52a02ca5a17867697430552902a524e9287b55b1737ac7081834f4a94b3d83b5137d6b4ee55210003c146ae197da5bab08c2846e890489914d712766ba2fb55f58127669d555bdc2c80788d1efd4ecb11126bdbd8c64aa11903283b421f56f3ef6ccbbcc73c6ceb178022ae95f4d71c4b13afed4a29d12c3513af7c686c9293f25777d3ab3886430865f955d47d916615c4c891c0201de377972fc8201d0137837bdb20561087e5888b4d7730c134700af0cd8c8d1f558d2954e693b01ca705ce095c6698148baa00348275a0abe94c6951b3d19be8d38043c2675685417543a1cc0de4410d7d1055b134210d22370f27033b96646013970f8c4ebe01580531b7c397b8662af10f212063df2864c128a84164571489851efc2acd4e8d245719d6e828da5604323d16bdab7535a0b173604217d3201551241274c64c183d0589ca28d0699369cd20830f7397ac7623e8e9e4cf8d058ede07158333b084555a953258ec63b8a0c52cd2c5033b0802622a0d4a8c6a04d50ca73fb51c76ac4ac692c2a962952a11663065531c5c9f4dbcd54fb8a0c712a1454b00b1c33b30b65d0405ba018e60e604339ecb0ceca2f1d08e50d08138e144e0971d9763d228e124a330681907da4672de1c57d72bc521e09307912ca001b4d4cacd10545d30cd8150288e8f48918c88c0aa15918c6841b51e1a2836ae2cf21a3bb0253ae3ad9cda9c650f8123a458128be32c31bf28eb4eb1a3bbcd428d60d8822a0a8cc6ca0d848c9fdc4b913b935eb48fe1c3f9239c2ab935ebc042a1932e07c022b8ed54cfebe31c3fb0644e8158b65736d20e8e44ed09ed7af40a985b9c3e6432e07fae4c2b21ab3bd3
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_15 := by decide +kernel
  have h4 : P frontier_15 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_16 : List SearchState :=
  decodeFrontier base 9 0x32184c05c2888179399a8c86130124b8511c4e66b351a4cc643098092792e14491b99acd46632184c049201e4d25c2892473379acd46632184c053249e4d25c28900a2c79ccde6b35190c260249e4d25c2994480499ccde6b35196c861301251e7934970a6512012773359a8c8613017e9b4947a1b0c7934996b8532890e804adccd66430980bf9047a1b0c7934996b8532893a9b43a00ce

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_16 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_15) : P frontier_16 := by
  let s1 : List SearchState := decodeFrontier base 8 0xc86130170a2205ccd46430980925c288c287411f4e66932184c04935170a248e3d0e82399a4c86130124fa6a2e144924d21d047e379a4c861301251e8a3e9a8b85128d34873f1dcd26447a28fa6f35170a231e690e7e349871e8a3e9dcde6a2e144544d21cfc6947a28fa77379a8c35c28889
  let c1 : ℕ := 0x13572a6a41afe2a2c6fb13ba0bce405d062a06504f9c98e35426597a560218ec527f4108022639e03301b1a085c2777d115dbf9a091cae0ed94981836c17d228542289c115a29914c8186b957108a4623629ee3ec48ccd3d352c2af15288cd56d9159b924a51c5499c05ba8df3203ac65911fb54cdc743ec2ef6f614cdccd3e82ec4fc59c3dafaf550c355c5f1e68528bc7cdc63085a1ee52f7c63f142b91befce499cc2b047088298a73c92d71d0b86ac48ac7d283eea85c51e7ef6c511eb1e3b1f7a1ce71de3b9c286724a16f1ab509219948ac8108785c5880a3035d5b72742b19086ac72745449bc569408abace56c592a55b080a3d2a46944929d52c43b9a90ca66196e44111f5480d5f4e07d615a9956fccf8e02453e224914e758333ba42a368558d31c9628e388fea4243e35d31edf3db8e388583a42a30d65d1c729a49627560d598dd0913765dce95424c6268623f845160ca1718d7121cb44b1c2334c1885fd1a2285480bb13af294f88adb5c3dba00a88bac0420f8ed5a42401b294f808eb4eb7f793dee2d5adf360f10436d554e8cca07dbfb044f31ee133c5ecc58217c39711aa2b3385a50253536715cbf820a80b38c4ade2ac40f15052b911f64248d4d48b13828da5c25e0cb149f0199ac14f180a345ae82c917d4b585014c6fad553684f1809c5c5f5c0e160e70aee0c7c8d04327650c25809c70328cb5606a058318708012bad263b435715891a08cb6455180836453f68160d70220272aee852354cde207d484aec9d80e54768c02472424094cde2091fc553b8b7336e522d810227bda0e3043f5400c38fc5c4b353585f4c841092749152f7207583020a864f78d8fc9c95d987211357d204302005fc55bb031cf53376f4f0fd0c10f910e32a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_15 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 9 0x190c2602e14440b99a8c86130124b8511850e823e9ccd26430980926a2e14491c521d047e399a4cc643098092863e9a8b8512cb0e823f1dce6693218092863e9a8cc5c2892687411f8e669301245a863e9dcd4662e14483c3a08fc73349809b49431f4ee6a33170a22d2113287411f8e669301250c7d3b9a8cc5c289365a4261d047e349809299431f4ee6a33170a24d968ca
  let c2 : ℕ := 0x2a3ba18728c9f53acf8e11a16429d4a1ece09d484f540c555271445fe285c524f4743d6a7c96c0d845459d21d87d1150a200af6c5a218eef5c0a622ac6385badb9c56344bc07292c103dbb04cee703bfb16d71c33e855c524f512d2312ca29c216a570d413e874f7c5047c4c45cf5fa9b994f5c85af6fdfa9bbdb8857112dcb0ac3171493d33bdf716e85bab487611661a64d4452cbe31c8ff1697bccef405045563245c16885cb2d01b08df49d5c1c5adf02cfe148f286752161577da16429d4880e09d484f4555271445a628143e30a304d4e58327223fb491834f68570cfba9e485239460d3d5ebd766cfdda730ac310950d4b16f88dc9213d3815549c59e11661a6114b3c4ccef7dd0035705a2172d05c162c9972d01b025a0692a2c064b4ce6d7112bd564500317338e865359416da29aade8f2444f6bd52d49af53d38df6ddba0e081a4a8b1719412bd569848e91a662870d33550eb37c1e05ed3d2e2a5c488ca0dc545df30a550a51394190213bb3bf23f65139419203362d5c5f025c4870cfae6207d2e2a5c488ca0fe880d6c7de3550e8c9865dd0b6222b2a4a627086ac3dbdf74d55b38b04389d4830b9e759b653034e285482c2837940816ca83559bd352104cc18a384b5048080c594f4384cc36c8af16d7221723266ef50740a0eeaf42cb8a8a0f7dd3556f552197bcbae20b043b0aeea614d4627198c5ef55563adbac3425ebb64a3864084d49d0c33bdf5d556388481f44ebe1ed11203898649889165acec7d420a55b85b3e3d0b50428fa1f12eeae1ec2135ba68c3374085034eb846b6d58e49242cfee23fbb5435252672ca19169570fc5f947d42bf31154ab04bc4e80e70511fecca55c5f1f50ed91f43286fdf0cac685085c08886a6d91487644b
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 9 0x32184c05c2888179399a8c86130124b8511c4e66b35198c86130124f25c289037335198c86130160927935970a2411ccde6a34998c861249e4d65c2c14482b99bccc643097e9279359a4b858288e682399bccc6430924f26b3497eb858288e77333190c25ca4a08f26b3497eb858288c87333190923e411e4d6692fd72b858288a9
  let c3 : ℕ := 0xc3729953a04e8c2d50a4505727d50a02087244568b47e4cba9da1080c851f4d6d0b611b30a46cf037c9f331545acb98419b5aa67043bc816d80a97321e2614f26fc8a98005a0b0eb5cb60f22abadb72b51542aa0b20cf488d814a6933029592a92795085c4dbe242929f092414e70c2275726238ca608caf29ce441ea86363d13e003441e0eafc641def8d077bd163ae35009142cecc14a76528953087e4383ddd4418231b7c4364dbe0eb401c024c5592a54253745312a5490c4e0827c37b58ed5b35955ed894193a87b31b2af13895514a69100d13a54e40a4424104291051e04cbea9270672f8d55c2a0a074991644d602b06570e10834012609f494cfd076912908310673ab036d37bd94a11451099e242249053075e5104585137b4364d1c40fc4a69079e582dc16441459280a889221c47041be0f7a9c16c4a5b95648cca95065ff999b35c0a4a78962724e347ba5676d177f6546cc1c6f12b535a4b0529449b35d654c19ea3a0753cc587941f90e03450ce9611c7f066953a0ea4076919b64c78d056d293a60ccd3f2f729820ea21e35189ac2116154d0b4d8f3dbdbcb2a233e340d064199838801d083f8b4b0a4a6493bb224d0e6ca85b99193bd4a829291b4e1546ab759133bb2abd5524856c093e4953b3fcb4a4eb75aa680af7e42cecdb99547140b6b2cb30b3e4b2cecc215d69969b924e174c50cdfbff2f2128083a657517b43699387a9b4c0912a43941924ceee5282c71cc67229544aad72cc2f0070da303521bd94adb2414685efc0e7b50ef8cc2992a30a64b043c4d04f355217b813d045efc0e7806fe0f951c96e79b24ecc5efc158cef7dd0a557221503135770cfd43553d05895dc07993c729
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x132c4ee8c143bb96d978c52ccacb5d45680d943c76c6cc158769955110aa3a7c315cd421114700adf8b95a20725663816b47b02b641664cc24c0d83367f76b5aee44c0d38ca55998b5037884ad80922d81cbbe4102d411812530649ec0d3866107a2e32536059fdc2158118164184756249d9d29882125534183867580aef904c28f0dd9a5f2faa3a78ab0a02be0810865092ae48c24eb20cf603cc1236c70ff94e22d088f3d1aba670a321fac20a02ae561a500810327e4d528b99f06e83e2b853e832b6a2b02f27fb0a3418302b6c1260080a42fe1aa97a9342e6100ac60c86c1da64452e4c96a0cd1058a06b51953441833bba4540e16430630aceb74451608108433bc1458202bf3a8dbf2f492eb0c00306d4420d17c371c314bb946bd5853f8b94cad41d2cdb602665a4227b114d8c90802632f24b66d45604527b2d56ac2fd04033ab48b0a3ede41619a4860c0adad027e6f41074edd7e8403568e122d81025669b7e203cbb6c391454f1914bd44197d5666d4562d9588a61f8b5669299440211142018d06168dae940cac6941d0eec8852d20e8ca2236074d6cbccd51b5cafef347bfb04859862d488491331b287327336fc90c7b620a12168ea76201a8821761e89ed3dd292303721647e5a483835cd87a21593a9c5b4343b4f4892248ce32145df0864f1b7a5a7152ae91cc522b0da6de968f0d223bd5115c97cc84cba8e0f615a81481821591e969c5e0735f43d866440fb251b5cef5996bd0d46ecb4932bab5512c7902a04e07894fa6db5b3b02204f901a6de96a9138154f8e055087e10122d5ea48d7afbce810c358b08c37ea916bbd86e119ebeb81c2913344616c14857c
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_16 := by decide +kernel
  have h4 : P frontier_16 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_17 : List SearchState :=
  decodeFrontier base 7 0x32184c05c2888179399a8cb6430980b0493e170a243248f27335190c2602c136927c32d70a24324af273359a8d26430980927c32d70a24da192679399a8d36932184927c35996b85126d0c83bc9ccdf6a34990927c359a6cc65ae1449b431d2e66a34990927c37dacd36632d70a24da18aa

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_17 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_16) : P frontier_17 := by
  let s1 : List SearchState := decodeFrontier base 8 0xc86130170a2205e4e66a32184c0492e14471399acd46933190c260249e4b851246e66b35198c8612490c803b3c9a4b8582894573359a8cc65b2184bf492250c807934970b0511d98673359a8cc65b21849244a190074793497eb858288ecc3b99acd46632d90c247a291286403c9a4bf5c2c144763a310cc643091e8943c31f0f2692fd70b05126514773b1d0cd
  let c1 : ℕ := 0x199f2b35033e7486ed0d294e1ff33231eb6735ae0326bb44931c7a090e5d3e5b4d0d8b4d9d9f0d24d64255c96fb7ad6e07a1946ed91b510608e1a15209d9d38cf95b4d3fd9d590ef0d754e3b2582f886d5934da6581408b8e497a5797b7fd937f11ec792178009f0fa0ba1f960a57e418dfbc30bcc2d154930ebd27c5aff7053e5b4cd9d8521d67bd2391794e3b434c994051cfcb1e58a5cd5c8538c81a0953020800b56430f9d357a6c4502c35c11cb1b5a2e7258eb2737a3835569d902b3a649853076493ee9538c210d9db48a169986cfbc026e14d0d226e1905608c84191802b26453126c9350da4d778a158ed05815102a52e5ac5a91f01a4210d1c10c1485893296f95ae2e24ca5be56487d37338e50d2cf799a05598cb0a02b408ac4cd54354b1a4cd46525799536dccf012931170d42464f63c929565bc1c687e48820ef82d03b60b349c295451c733434a14f34db7a165947133b98e9b0a1b3fc0830a469565581369515712285765646099b3aab507609598b36063948463f47bf466fb45662cd22da00888cfb9d6e55906d473db9638c88c8a38e54cfa40c62bda0cbb3d637e40c36c8865386215c29358dff0015c172fc69ba557354696e7b557b7fb56f260515c10df0705c841ccd22850a4e3cf522c0a81d470888d4023c980428548785c783c2756bbfd3564fd020a8ebf0b564970499d091595e7293ee476743294cd870bca4a1b4ae51ed21546e4852e7c574b54bcc2241dc96b52d460c0aca29fc99cb76223bc743daf833733a83ad51ee8121589b61f924c6569002b47b43bca6e58e62946de9f5661a461ce0ee5946d3556081171521793294e3b4b0e3bbb6e6f09071d8691d6fa464ce183d1ec599330379360c10459fdf2effd14c7e41d332b
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_16 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 6 0xc86130170a2205e4e66a32184c05824970a240a08f27335190c2492e160a238de4e66b35190c24941170b0511c9208a3c9d0e66a321849c4941202d65c2c144a33c9ccd46933190c24e24a410480b5970b0510c128
  let c2 : ℕ := 0xf89bb1c601250c97d6308f49d99408a9284c242be995632b339778494c0628102264caf9578ae8248322d25cc336f8da967340268c28e67bee3be0a150497805940a1a4519c02d9a5f06673b9be2f8a05f9994a990af32ba444acce5de140981999c0bd4d1cf0c850acc12b5d4ce5cf84970f7be24c68d43353deff2619495c58e2a5c33eead11f2d3d12b3397785026e0611fd3ebe8f4713b6388b754964903347b1544899b05931cc993c8758307108d6cf8a12a45ac454f681a8b7ac17ea91bab48347b672168016ed576083a0a5d53d0641d217050262099a00128f0188104589ec887121638c16e83a4ddac790835b49433b96442a06d99210230d020cf247265d272759250b49ec716c7e4290eea704f0c2142616bd46d70d1ec4edce970dd2c316ad78c54e2cd056e33627471cc6b33836c1bb32b33165ed48b20355b9131cdf3c351b06203b03f1d6f1d0f70b486931c0bc6c18c743c81c247bec5f055ec43056d6bc919b29619d3f2d4cbd8cc21945e9490ce8b5a19b0f31d1f318f853b963ede9513b752572938e62a42c0818c12ea75e944890caf07d5296644f995aef1cdf5c3d8c242ee5227e6ec7b7d9fdcf0e6104347b543965099ce19e5543295f98219bb4342a1418d6bbc737d70d67bd6bbe68be6159baf512da3f2ca4cfd0a4279121b6e7a008b9633085b2690e32f572e12e4996890cab3850e550b96b217e1019b36308e43403c76254033af8a674827961878098a35c95c9be82b95905913bd3b92b9445986642e69ee932ce16d5c98241702d82041f954586badc69de32e56858552f3c1471ea0810367a6fbfe3104acddcd624df55dd82b35725b295a593e44431e51ed690d3e214413e7c642556192d9e859953295f929441823856d3e445953724d3f8ee1
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0x32184c05c2888179399a8c86130160925c28902823e1e4e66a32184925c2c14481c11e4e66932184927c2e160a239208f979399acc8612fd3689873e1d2d25c2c14aa252208e66b3217e899d43a16f874b4970b053295449b44200ce
  let c3 : ℕ := 0x2b5896e190756e8fae5d3a904c7c8ee1895ed6e4195420e49a78524e6b9071a175678f4284c48db93c5c576103925d556f07ead6685cd31b84e229002021253e4065a15492730900987b214419a1234c434d87005a856489714a2d60bc186d4d14ebb66ef1236e4f16a75691712249318210d2261b56489541e3e53cc719bbcfac68f70f801b976b37baa16b586692e7c10da6364e36a5c90e7f05366928b57e00363e68b5691074f801f8b9b9b66b04cd3a6085538bc5d4f801953a45728f22f20ccd8b73ec5acfad5998553494e464347553166ef756f198c97c7846558236eafa2438ee7d3837b12b34aeb6a75595e65ed6687bc6b83e3b6c35030f333496c2059d56abc7c9a4f4dda9a32a9963e4ca4f855385c3257291545acf9c56c0e84121a30662497890006d64aa00614349452615c885258e34783703b8d5100034df6d3ec189ac23f005249a88540f896858865ff44ef5081b458f94f3936310eb1b4091ca8281c41b89a749000d8392c106453e3f531e47b4f1103eb4940189e454687a109bcce022561bc306a05c722404452695954535011c53d22c768504de9015ab9eb006256b8b48a16909d905c0af0c098857092a1c818b521504d94de90192e4f749606ea049654a56579407b8505cf82451058b09be16b06404f8011058512142940ad521580eeacd45c25251cca5f9c69a66406dd0d356ca551108517392088830a173624b528458854002565017aec40ea0c48d51b95650126b780a06510015858925eea8684f10c3dd440d255848924c67200368456a5ef5fb3b3f03f36f3fa940856715f2c50d4efe1519e3b7802d494719c2a4a02202253e2844b1b48850235b1a
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0xbc42ae4381d066192233eb0558dcc89e012b2d619bc0098864381d828af83c0df9298162e50a44000dd60e02237e14826452662ed817e505816000389bd4cee5c11101da96bad7566103b4538c56c210d9d3764730800da12ea6545d745a7b74cda667d56fa5aae2a501ad33a335e973cd4a3c652cbac1a69592890395ad03a3c6791e313b2ecf9831e3700b40ac0ec1e966af5be14556ee4154a609acebad94e590802564ab630a56aed292284184cb1949172215600bd3bc833018fb72279021e2e1e33c6e80ec058c72494b16b3e2636c893f3e67e5002668468c0dbfb0885af2e71540d72219a03b0d33151101582190f0dc53804356ccfac70f178330e24c5f0a66496860009015accc556946b31ce24f1ba0e4b13dca3e73383a5cae30222726f20ebd74b3801479e1468eece9964728c899254edacd71d5043bc802b76982927e5b14e13d80bd3b460814a8a03cfb87374b3c449ba2616bb1489763f34218734d570e0a20970c9b974b754f1bac68c3eb33484f6526366ef8050669043b84552e4987d35b52f4455a4263f97650f322601d508fb559c56b30fb142fe64956861855f949a693c5a10c9ae4e65954c5a914410c5ce6ab0f592c68c9e66ae17c35289481316f66b9071d568484e78d4a256e4f1717e54d5da987d7e884fadf2317d2443ef6597619758945ac7d0433a5f798c1080d0431f5f8e908c1aaca0d6d4a613218c6567e1a88562e69a415235b1f55a49f0fbb895485516b38bc3eb59b7555a78fc14a41e659176b563c450ce068c0972154e9825220768c3078342ff4e868c50e490c38083af0976592660a99337f1cc3a6a655bca4f040a46cd9d665260ec2438d3d385c49b
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_17 := by decide +kernel
  have h4 : P frontier_17 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_18 : List SearchState :=
  decodeFrontier base 7 0x32184c05c2694450b2184c05c2c158a24d184d26430980b8561d160a24d1c6d66430980b8561d1a4b051268e46430980bf561d1acd2582893462be1ccc861301d0d6692fd60a24d14f3e7c321853a863c9d0e66b3497eb0512688b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_18 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_17) : P frontier_18 := by
  let s1 : List SearchState := decodeFrontier base 7 0x190c2602e134a228590c2602e158a24d144c8613017074562893451be1a8c8612e158a24d1d0a46a33190c25c3e158a24d1d0a56430970801f3e198b056289347429d90b8323e198c35fac158a651268e8621f0086d
  let c1 : ℕ := 0x1a1f06c5f68a43250accd1bac59f50b4d071244002482f6903b30b80be131c517e1ce8c7e1c01439439bfaba43aa2a3018086290248230490bf916f6400f31de72aca2c86f652b769f133bba426ddb20b126e3612456d100a253140854f02945d5823895c2a0e79cf2189722c40df8fcd8fbc21e785a4e889595053224c3a12b219514389661266048974bc84995674bc85829101b18ef64c213d34584da329b2102ad558fbc1b90e3c840ab53e4c572e510a3b0a6e12767c042052a1cee925958207963b4e327672e6f028da518c64f49abcdc1fd36e854dba032256cc325d26e3edef2d596e23053a038ebe1b4a197f7439339eb49b984ef9f052e526c79e06f112d5971ca13493a46c14852e479604eb48cd23efcd5f353b47630380acfadb981b2ca2b3f51068c1f510214f850e30398173213a90ccbe380694ad5f60269993ccc0600ea95c27193d9f50b3d5f330feda5a366c21b4321944401a30b60010714b1f8858675800fa64e06d3d26b6b75194ac2718652e4c6e64d3d368420c3431f6cb508215317cb08fe38cf2b681b2c606c664655ae5a1439c36da455f568d81603ac1373053b6eea652153b8c474325f09e258ce49ce32a0e541fab2270953613022b7d1a0808602553bbc17f0c5a64b1415db11b2d1f78370c334308437c0fce02491c409723601460cc3583ef013012738dc2002af2b38c1b6f1d4ee9576420324d675718801030c082636e240899a679910026a0023f0f80050e132353b12bf853da228f44358c4b1cc55608269d4392cd5b3be73b97953f2b60285329374336ef5983122010bf94ecc122010bf8018130eab45dfa56317d803167591b0bb47709f2ebbfcc97ceb983ee3dd05177e9578326
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_17 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0xc861301709a51142c86130170ac51268a26430980b8582710074302b14ca24d11d257e34998c86130170803a18160ac532893447519f8d46430980b840181d0d2582b14ca24d11d08
  let c2 : ℕ := 0x6c64d413faae587ab2eb39f49cf4526fe5ba124ef792b45ee193048c53c1866ae18c119bcd3c3a2752c6e0fe17a904b1c4afcc5255a186f8aecf50cf47b241e323573b9862c4113f338bf97e07523b86de6934163506d7ae18e94e50b4c952807a6b800456006e69765ee31f40de41528b6e8ced36fb23b4c2cfd4619fba2b6d610f1d1c156663046866cc07d9fb837311a0c686eddbcab31277a1c3ca531adb2eb3312736b7fb6b6fed61d17a1082d80b794a72aca2cb8f1055252c42815801e773f5b8639e2604b63618e78ed7157882e696c43dd479ad5cc3ee7ee517a43baa1d611c1d7b38347a6d6aa7ed5ccc8b17a5dd464daf76c6136b6b4bef251d460f38c286376da15cc791f4289cd48e4d213574bb73f99fb4d5c15e0a4e97d4a30fb1f776e7ec82e293f49918618c36d80c951476d20b573a3b75db2d394e24ad38181431c779f52879953344715c124408c122fb7acabddb42fe702cb82b3292cf7fc9cd792b5792a266db87bd150bf9073c3370693f91a71cf3121b7f5b9b0bb71b060821b1494f145a72c4caf15ca776c66ce0c49cb8e32ae339af51db49cd793c1c47528b43b6c49cc71034757a40fe67eccd13bd01c4e1b10e4a77928b8c7043537519b219ba0bc94752fb65b6b42b38cc8c49f76d82cb8dd0f48ef2ae336d1f479fe4b808c84e18d3208b9adf5be204412f454a60294e7b0ce318d6c529de7451f67ed5d2eac49cc71b22ec94830879840a61ed29de745986b618e78ed9a5b1822efe74574715c15efccab312779b4a77928bc4629087758c6a1868f809270012d8d2c6a103b3b525716696c5252c7dbf928b74704ea59a64751a30fb3a42181f776e7ec18751ea941acc19945a86a53006a9764c79b36903ba9629f630e131cc03a
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 7 0x6430980b84d288a16430980b8582b1449a30990c2602e15874582893461b51a4cc6430970ac582893474391ccd46932184b85633160a24d1d0e56a34990c25c2b0a03e7333160a24d1d1066a34990c25c2b0a0e6662c1449a3a0f8e7
  let c3 : ℕ := 0x90acc1e0b7d964fd24bd18a459f50b463bc3384e8d1c40e84d00043017a30e0ea103b1e515c0f29f04d9f672b8bb2f42d674335f0eea54cb1e06ba95451c6c404e388f1ee4ce30d94fa9566f3d062db11e514806215fe5016c4f9ea70ecbd0ab4fb8c3b359d493c77a0dc7ec1e2db124368b32500cdc7dd19342292150018b9a6e1945dd2eba5b747f90f6e1405b1596cd004335d321d78cfee50c91c593c0aeb78674fb6c490c2c3d64dd1b53d3b6832eb36cf22776d30070eeaefe9d6d414075afd391780198dc7f153264de4a7354f6334285e2d10224d006d035f7b0c974c872277b8564ef5c0f734cb92675998c711fdb963a5b2c5d5777b1deb93791d5fc43374490d94f45503fb666c56592483582f90372bf850ccb4ff6dbad321d78f6ece4f71bd5bac58c91cfcc07d42d16dbbbd6512272b433662f3387f6c6132c099ea36d2ebacd00145a94e0ca12a4d13cda0cb1593a35f54cbaeb92f64a12c7b1be16dbbc564d1cdebfcb4b0245be1d93f93f73e9638255016be28b4a7790d5b10b5f516a35d6cd14ca33c7354168718003d2c16b9315155967b23b4b3024f953d372308202cd24d257150028400c00a1f56cd80b34b41c124084d9486cad06b5142d703ee7fb856112ce4eca2f45fa06a941ad45a841aea5be7fb1a18b347fb1605b6530e3fe71cd0b89a1658373116ce884acde90c8c738d215204330250b1db805b653348550ce4b79b2ee1a4f3526a16f308a64e6cb4c0906bee1a513bcd18eced1883559f2e50b4c5efb8ecd30d168468cb29563b303c469ee843b4637230d8c1afeab2e48f93b3003684ec336e3670596cada41c76dddb5532b690f376c9082d5cfacf96f7928beb32b5490c1a0a67eff96d5c9861d418c66cc3b99f73119b3032241f43845f57c13c
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x1cd9cb635957a4036430634abc76eadc33caedcd7ae41fd2214aee44dc33cccf3ade9b32d04ba4b90e79e914f0ab5406d79b10540aa1a335b3b84139239b944139f3c5602c60d0b41ef801130eea1e569d6d5f94cb1bb5d78036ca2c61be4675b4139f36d45100538dd7589bceb46501c4cbfc92b40334227a30db483227762b6a4a6382cf2d58649ede323b2bb787f5a12c403756b5b5ca5188bad0a7367a04de1fd2c49aa5d9356f623436dc890b1f677966564f717592e8b029e77b837550027a597b0212b28b4a77993bdc0d4658ce0625609e259f3147153a025d451025d4706eee6bd7506e56409e7ce7918ef89b025d46ec71ab6ae39e65d10ef193302150599f514679c5598cad751bb2019500855d4956d59051c4528e52096488346448ce04100575fc206c1e22af6b4f1bfb6d432da0f02d00e1b9ae1e698a37d4cc97e6646081753255ee799837b7c8e875ae8db46410925812760e841f31f4b935b3aa66590fb308f4e90862656c67ed9d664aaa998c13975c3bd93e862930664cb47b21d7f650a941ad457e6996ebd8598d08a593a32ce942d38c6a1ec6c59668d3a2c2a3a0d648a80259f9306bf73160b6a998d4c1ad451c2a023d83a0343eec50e301840684f18bba94e0dcaf64c2d1b4d97d42d1603b940ce131c40242c92f663532a8a92ce4ec35c030f6e86fef64e296ca941ad45a861ae29ae45ef7ebad3c4ef8e763ac596f854002a3b2d663a82b1d591804338a462dd1a37b8fd23b70f9284f8950a5a9f0c823256f5fd560f53e659e40a5a9f301826302430c24398fd4f51f300104764965bdc2e49220ab192f707f983683586f8e596f76663a4b350805d3636aad0cff5cfb9e4c365475f8ee085d9008ecbcef50c8c4e6e59809a406d1d
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_18 := by decide +kernel
  have h4 : P frontier_18 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_19 : List SearchState :=
  decodeFrontier base 11 0x6430980b84d1f14460b3184c05c269447c28a30e861301709a66288f861ba1ccc2602e1351866288f8623a184c05c2c134748c39998a23e1cad66130170ac4d1d230e6662c1447c39a8d346b30980b84d1d230e6662c158a23e20f346b30980b84d1d0c5468c39998b056288f8844d1acc2602e134741a51a30e6662c158a23e189099a3a5acc2602e13474a3461cccc582b1447c310d10a9a35984c05c268e9468c3a5cccc582b1447c310d0eb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_19 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_18) : P frontier_19 := by
  let s1 : List SearchState := decodeFrontier base 7 0xc861301709a51142c86130170b056289346134990c2602e15874582893471b5990c2602e158893a34960a24d208f97936daccc6430970ac3a439a4b05126912a3431e4e6663097074ac4621cfc6db4960a24d2246875c3198c25c5627d18873f1ccdb692c1449a448d08d
  let c1 : ℕ := 0x18d5e187f95c586e4521551d52c6397993dfd0cb15fb4c7e50b8b7719edb1857e966350b95b64f7c27cb220a7f9ea9d7b881c9442e5cd218527b2286ff2965ccc862e78e3ddcb945dca4c2ab91e6d0f159ebc46f97358b6c6935c7944bc73b431e470c0a91f57ccce8d2ae38f0ee4e32c4afdd328db913f76b15efc40364306334593867ad84e4e0586c94e4f613d3021c3a47d5f331bbb458bab4c9bd47fef4c737e5cfa53a38e3c18b18520d86eb9cb5dae0c74bce8ee4f6042c88859e5911ff6ff90db7a3476f296d0e3ede9b144b484ca5ce8d2d408797f60b5fc2261631c9462cf3d0b518b9218586eb94d6750d7aed4c9de8c2a915372c83daefa9737a6c74510b2e4fb7c9b50bb43c7b50971d6e6cc9045854db2c6d0d38eb9c95e87943b1656bbd46d36e5cccceb167efe02f653cb5da4ce26d6a7c297804c29914857a33e91485109a1268fe6d54052912b0f5012c5d59e3b5257166914ee48351764c0ec89945a4d5a492c498f126b02225a10258900544c59ed0192000e3234750a26b67baa8edc5ec69ade64ed9ec62eab82925d34652a90180dccc9036f408a79dfb4b393bc072be0974550de44ae912cfaec3ddab23bdc12260d6300522af22c7483803216487922c722afb04b1936d4d433c0248faccd2933def5efa64dc85a9f863284cd8b779603700db4b343393779d086dc920d631902df67a2c5b17e335cd6c4f12d52231a9599610ef49ba673a75b215e9011ba879b83f8aab8db334acc36da102ca714cc140344963ee3b479051e02f7ffa4c1e02f92fa6600b95425cbdfdd6d59433e491bb24c2735b50a284f0dd19973863476f90272fff00c25a9f464154a7daca4eb946fc5e8c19475096c83d23bf6bae348197fcf30db864f4da168c95e8cd756945cb544685512c7296d79947ff1d33636de8354bb413c8b7a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_18 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 8 0x190c2602e134a228590c2602e160ac51268c26b34990c2602e15874582893481b99a4c861301589c3a35960a24d208e66932182c0561d1acb057a89389a39990c0479d1acc1582bd449c4d10ec8602fd5a746b30560af51271348f2a190746b3057eb057a89389a4ca3c4a
  let c2 : ℕ := 0x144dd86d2b3ea38dbe02f8b6b3b96c35bb1b1a737d92840259593de2642178378d5f97a46ee30c032c6cd6c68dae96cdd7e352640bbd41340be3defd6aeba87ebd988379977d71296d3aaae50e6c75d87580242bcf8ffe259d6ee3c3bd93a5b798fd6356c3de981f36469302725935b06e316a3de1f39817cfec75a4b10a6d6375582700d6f3bfd7bdde586f763401f313b8600d63286350971d6f8949d0096631347d03afbd107805851004cb1bbd04a2382919009e01bc2fc8c6c5f8d6c7d42683d415144fccdec28a4ca18eef5c2d95847bee29475117514326847bd0963829f91d47d6c5e0e5e59ef1cdb193b486156f9f97343b96b43ae36243bc5bf430ac7352408cd4df0dde9215ec20a49ec89e987566f5eed0d3d43b67ef67bd1512c99b128b3c347b856c2d3edfbd47b41b413ef6c4c1811a4960a6b91d53cce0e99fbcb5a35e8f499967b102259bb138435761dae71cec83d50b7a4db7e9cb0a5327b9bcb59eeb8d797a7a3bc2c357b4e30ab43c3ae5a2d57650b9736261844d7964be02b31c6fb5936d610f4ed64e1ab99edb1e0de64ede8e5cd61994333864910d6bbf8af21de5b128b4b3b43643433128560acbdfc79ac31c721273565b6c292432fe5dccd90db9e37e92a4d743b7a401e47598ff7a92b2261b5255036f25487a43bc96e19eb8f7753276fb5cffac30bb5e686c50a3dea0ae18ff6f252048744d71cd48f3161b17b5e48a78edb2ca5dcd31f8e4de2c501c89b31a4ef796c5fddc876633a4ed0cc8ed324ef727ae4ccb8cb50253bcd50ec18d18799235fb18b3c876b906376fc18669749d7961d7110b16bd5b5be28bc664ed2cf7edbed9ee4ef7379be7809691bcc49ccc257818b6fbbede55167b86d0de7730ce31912a4ad45dd2ee5cca4c2ecfae7ae4cc111e725d24b16c665c73488eb757c0e11
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 6 0xc861301709a51142c86130170b0562893461439e4d66a34990c2602e15874662c1449a102cb3e7935990c25c2b138893a98e1cdb6630560a24d1b460205aa7cf26b32184b856271127c3ac39b6cc60ac1449a3698c60205ae7cf26b309589c449d61cdb6630560a24d1f0da63180810c
  let c3 : ℕ := 0x7e4f4da0d92e10bcc8d19b449d2800a65598b7958f090b0611f3f8807c375e01bf5ba40aaa2a823a4a66c4a684f1a331f3e842a998d6a4f38f18cec5083e8533647c062d8ad35c00049364cd02aa8c06050cf8009ad392c920171a6a08f12928b93b4b3fa8e8674b294f2e23b92712fc4d66f88d90f89647d38ef45459eca98aa83de258d304c0f530d91b071cbe85ee38aa1ab24ef7380f032f929de61b4238a862e7b412a02a626d02b58a9130dc84b0cc359fbd94ad21b2bb02befe615de4a2fd6c28aef45ee2c144e0c2732afe46829ea1abe3417c4ff90602b8de66bb8b050a808358c834537917bd0dc1a4f6c9cef8ff9c734268d14b35ec9ccfa1ef8ff9c73421a0a49829287dee1453735ac615d14a2d2ce4eedbacff902856f831bce0dd0c4bc73426826de70cff97a30cf6b5744ebf1cc687d0a4355e6e6c4b11ab1b7e72499967d8d9f85e9009649992186995f478ca92c79b4ee31c54e84a594c903b064b2c4a97a42ac211200e44b302d94351bb408c6868d4f53259de67dd95b8c030690ce08c205ccb5e0265609e3261d6c21f902a3436e61d6c21639ed7d28b0fb35b1f7796ed1ee253a4943edb5861d7617ef5890a2388baa323dec3c1442e591f7a164be6730faca92f79597b0db72fa54ee18a2f650d70a3190a9a3b4b3f47db75bd97c2b0c903b9d1b967312cd29a41f722c48c0379e04cde655af56e591abc3477159d6d05422178099582710b1c5e0b150d17312cfd3b912f0408c024983ef652c5b17e97310b35b214a23dea42183d599676f9117997a657d783edbf63b0463d14cb8a525894283ec8900751f5928d5f599724f135b20493bde7b0fb9933349ed50d1ed3d265ce8592c36d75
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x114cbe2e4f70543cfd1d531b408f90b8667ce1820a1e8a682c4c15a538939433c45312518e18d496441504b89336b3c4536afb56b3d30cf3c19673ec151d48d39b94ef5c9023dc40e231403bd0a3c7c31640b3358289cf3ce287cc08fbd30595fd60548d32ba74d8a2802ecbac3000b9b539c90180da9b5de3805d3ba66d13b4fb7807ed3b5c58467806f8b73a50e70784d45d6be841a9d6cb1af7f679b9b317bfa365dce74d8cb0b4a57b30ab023a05b8ea1e4503c433018e2f6ef42d1e50a848cd610b40ef01b1c1365e9a40cf41094be9c152b45318caed48d40be9dfdc63543d2fa7e7453006bdceaeded96fb6c98e06d79563054ad25b4eb786735837361ec3dc6326fa0b1057ba3ab4b3400cca8c0bb18de0ed0bb9f548c99c6c5ef559ed430543ac0826ef861355d03df96e0de02ef8eebcef1cc520a366d5055457b31f30a097d208d974453544b2c0826efa46c613543dc63ce76695ebe1ed479dcf574d79626e69b2b43d9e3b57b315e4ab9d5232e4f6f162d002a0dc5e0eda29f4a8b8f1e1fd4532609ba0ad6f8d50f6117825b4eb5d34fb7553603b4b622a87b7f71835124298c7e40082c8a9060d80753576d5730a4be9c75946c5e875d5543d65b7c780bc51f16dbdb556f58fd008fb66bb45098fd175e908ed713a4e4dd9a79d222807b931835bcf1c65d0014265e5237c63b78752214a0b6f3126e24167d42df040098fd175ff2ea194d9945183340002b0c823166eb192f4f3387a17d5badb2ecdf6095b2ce2d66ee122120092765e06b22aeb944f908842f183a816e02f024cef7dd54ada45c4e088753736c3b64d2a09b72cd167d42da80f701f16e364e1af71b1730964d9055252c2c400f18bd6c280093b8b3a8514ac02357a605cf3e2bdef85e0de3102
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_19 := by decide +kernel
  have h4 : P frontier_19 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_20 : List SearchState :=
  decodeFrontier base 11 0x6430980b84d218f8a238590c2602e1589a3e2890c7133190c2602e1347c562890c71c621cc861301709a3e33158a243209208c3e990c25c4d21cf8662b1448631e411f8c32184b89a439f4f8662b1448632275208c32184b89a47e1cfa7c33158a2431932064309706d9d4d23f0e7d3e198ac51218aa9032184c15c4ea691f873e9f0cc562890c6d2ae40c8612e1013a9a47e1cfa7c33182ac51218da5648190c25c4ea691f873e9f0cc60ab14486401b48d

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_20 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_19) : P frontier_20 := by
  let s1 : List SearchState := decodeFrontier base 7 0xc861301709a3e288c16630980b84d288f85148230e861301709a66288f871c61d0c2602e1348890331447c39230e87330980b85826a40cc51220f882c61d2e661301709a9033160a2441f0e68c39984b84d24a410474b3160a2441f0c8
  let c1 : ℕ := 0x1a38dc2d9439ba8748d6a7d6c7c86fd80f95a427ba189aa22c411707d9615c1473ba26b1a942aa08cc5289c28933437a036442d290a78165a9ae7366dba4a521380ac72dc000e1af76cbe752973615097a800fcc8825354500ac88256cbf63674105e4e7f60cc6bddc6d175d11a9b6210b00dc5c9f6364213141c956d0442d880130e0140d11a64e40dd5b12567f76205bc862b3647800384ed40cd900203197fb00fa667f756a517a42705bcc8e473647851895be14080ccafe13aa4e391cf2103ba5ba04468cf13f38063574de0a9e8b7039b74dc3760ed2fc9723b401b6c31965cd003c9b76289ce7806cd90b5619a4587dd5b1253ab5fb149fc43096e69c5203b95448a3b00c42f632cdc0d161d5a7567f7857fba4770310310ba517293fb0314475c36665094980ee6bd13ce8b142a7030210b0e40563204491e0de35500b763950cd3b9b38d6a13d4f16036dc180c18325d60fea5d8348d4f00078f0d35bbef48c8d3ab8d4f07b75508238e37be94b341b1065e9789259aa22c416e7aa1f656ae1d70d847ed364ead113056a74a940478d8850cdc8be643bc113bdc5c93c7d8d90b4b9b02d9a054d9247cb6757148f3333b62878c015b419b409b50672b1e133a262e670d027033ab8eb456673586cec15a23b67bc98a01b24e9501c83204d09228e2445015673b8416fd2cefed445c0fba6d021e0231434fb714d8ee334a2721e30938133ab305614ea263642d9a055b29925715c17335a3236815339adb4f39d354255a35148980006bdc53a9e6ee94a14304b2e00f64f061002edc9a1405604d18e78c0e2898d493ca4b2e4c8a72b5406c12fd6d96c29becd12ef5bde380dc6a21339b94be72408e09c9940234fb7f04592e0236cfb53152408fc12e72f5b
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_19 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 3 0x6430980b84d1f14460b3184c05c269447c28a411861301709a4452198b0511f0e5
  let c2 : ℕ := 0x3e8f4474084c02cecf55cb198c8ec112a5a8f167df4445eca95632c6429f40b0a9335258a564c3258ecc3da04d257e3143db6138136e18727178a78ed28ac641e4cfb84e0bf8bab847197a0d6e3064c3a8450b278ed2c788d52872f60fbac1ca6852c0b1956e3ce3b3a8598d60de2a360c6963b3daf9cbd83a8726f35e18362a329659c0dd4e8900c64c350b4961514a663416e04f41f630364edf684516a1acb20ffa5b06942d30c77783720cfc030baf465cacc8d8e58d61916dce34464de9ec4dac2cfd8ed36590c06313d8ed3b370009e3b4d9f62a459524c3721c5bb88b41d72fb52a52523b12b2a5b6d4baed6efc591d4d0ed456e6bc8d7a37684b34829d0eea4e7c74593bde4a2e4104ca50b7eac002e6008d323f7ac02faaf71f6a2a841af70f7189b3095318a05c96402942d38d418781af7180bb68f33630183def49699ae082846fcb4e23ce5bae627f9a06ecb9096296b1cc486ca2c497238771623702364e548919161ca2c4ec0abedd8938de58c08f71a2f69630230240195c29dbef2bc65161dc3314a643b2d161d287929022d070646b3b0c320e64e2168f30cd8a94e13e420d8a2f6e1d41b4f2ae0cc6bddc6d175f2913bf6008a1e3621a4cd2a7ed2130e4a4537c0d1e362f636609d0b19b442f71815e19cd1009b55ab8a9407995667b4c511a64a9b5c7fc4eec13ac68d59c8d0c2330510150b7c8f308047bd0eaee6bca79d1d30782644401e8c4aca9af4eacaec026d13be6760dc83860f11d4bdfc4af3319782a5091a6bb35a83abcc31ba64466bbaa07ce6dd130ec3760e0174fe2aad58f5365c893a925093dc440ee69d93b8d0051d68f3e3a3d222bb63b783c5c0e89364a980734a9503336126de665eef8dcd2a70838c801e8ef140468cf17826
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 4 0x190c2602e1347c51182d66630980b84d288f86139998c2602e1609a74359a4ac51200f873b5598c25cae1350c74399acd261ad558a2401f0cb
  let c3 : ℕ := 0x152d73ffbd5bbf3a302bf83fafb72d2fb1d4e2fed54b07300b707f38b7c8fce304bdc7a04bce3c6325e354c49f76c6c5c84c7d25b28b5093bd146a22013accdeb76528bd140822a5fc6cec00d4816f54ff10031c38cb4c372429f7656627ed54105beb9b75322b9564109a379b2f550800da13bab0ce99b1906454c9e98f916a7e813a37367cf3ccd4d913a37361958b9f761584fbeddacedc76c9056b55b75d2a27a4eb1a325bc69d6e0ef1c759576b7a9431e4d6d25e6464bc8949903f6b2d295b75388d810b36701c3442c723c70fd433fc90a8875310b3652042c81d6e1011b4688640ec42f60fcc96e03e9d4dcd0b681b6d1d6c3c678ed977dacb4a3d640c429b58ac08d9353027a0820648468e2994b10f60158c6a21baeadc910c22bd943ec223d1e4f337994f3864a1d4f0ae6e7af8d4922bc2bf2680a38f3faa20687d367dbc1336c8d433ced9ef4401d479ae7a376b563476b02184a3c75a6ee6e16df15fe984ef4d47fc45f5408ed913613f4ca5b51e785fedb3a5cb775a6361ba3b7e646cddada0ccd84feb0bf1d9ea10a18dd9410cd6e206ab0352883bfb4723cd6e22c87d0a096c8aedcdbab4804b2807a4b5a9fb55a3257a463f13b7ac34ab76b6571d48e3b9e0ab2bab70cf51ff3a3e937c33c0aab4f4fbeed568cb404c79845e0a5c10e0232efa5b570f76815f76514874c276b204ca06ceaaf63ed2e0237271b8aa5a56a11e368342d144c3a0604f7edfaf1a1240f6bccd50b364a949604db6f09813d0a553373a943e92e41306a237017b0fb9e384c8a9e717bdd83440d72650b4c1a359533808724c5f6b2e46023f068bf281382455808e9d4778aa1368367b6024ead9064028d669989f9502a77c11d598c22adfc4763930dc0d161e6ac58d4f008c39c28ba806efb79
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x20ac1961efe0c9971d1598d9f7fe1f1a4c335fb23357b28e6187e00a915cd710a6c8de14cdfe010fc6c2ed0963b2bbe6094e3e10971a7ed5a98dbc342ed8527560cb18202824f2995f77920b2c80020a4f00b6952f4026a42a98e1cf812a20c0063673aabc55a981471227e2db7920b02450f3834b59cc10f7bf6dbd7a635e215394535a258409d4a1a92a5d31d51ecaa24d14de0a126482c98fd175c82d5cdb841b1fdc6f84dfffa3e54635d3f948de8263f3ebe4f7e740882d5cc42fd6ecec2d30d8e8a742102f8cd478c4111494152c408212443ee0232ec5f3604f41d4366a733363735c5605aabd0be875338e0418d433c06c98fadf6cb47c2af7814f6810ed82df0de7b39441a89f2fb9263880f0f5b1c6808d153143085f2e7cedcea4cdffdaae50e6f788d34580b3a232044495afa1433cc111c075316599d6ad5241504b2d3067dbde1c5433cc315346ab325aae397cb1bb0c67df0534630633d58d53394de8a67df06301b1c6c2294cec22b0da3cf0aba765971675125e704f012cb144ec48d8012e55c354dc0159f33870124480b949f3704137d54cc12cb1bc349bda7012e5470f4ecd573264aae7bc7cf7a2ab54137d5f6c58b4dc94cc82cfd7cb3eb7dbaa3e5640c6d41b234892c52571be8b15f2cfac4b7a597a74d5e261978b0059f50b41dc47e1ce5b6a1c84e140607082cd9b2698c1249376c6c5f96e154587414fa1d52dd4e5505b1ab68d14990a2396e15a4b6a416e56d487da5733652a99429cb67ec79a3b00b52642b5a4bbbb1c734b1d5598eb0da026eb8c42db6e15523f04b1523d15b9e04ac9ccb110b461e561d25851e0f3eb1e744f0d58b995f25d1ae510683ab7c571a53d50cf46cf1e74544b26847071acea5e71d83a368b03442e3edebd2fbfa263fd447571b1c7f3e30958d04b3ab
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_20 := by decide +kernel
  have h4 : P frontier_20 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_21 : List SearchState :=
  decodeFrontier base 6 0x33190c2602e134863e289016430980b84d218f86d0c331447748d90c2602e14c9a431f0dacc511dc309232184c05c2c13492431f0dacc53288ee18515f0c86130170b056218f86d6629944923b861467c32184b858218f86d90439a8cc5629944923b8610a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_21 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_20) : P frontier_21 := by
  let s1 : List SearchState := decodeFrontier base 5 0x32184c05c2690c7c511c2c86130170b056268f8a243204c86130170ac4d220f8b051219036a32184c05c2b1347c582891086411f8d66632180b856268f93a6a2c14488431b127
  let c1 : ℕ := 0x9c550dd4c6ac90a21a03b05e63f428f8a1442bb2a5d4d713ca73d11a53663266f3303297b91109b230b6a08909295d4cc0dd951837458cd15d1b939c12c3dff2ad96b8c7d5e88e5bd16209b1ad48c6bf81cd48b34545328b2b5fd9c67eca1026c4915f43ef65343a3a46db6c45f7c11d5b1b6609b65f7c11d4b10a548e20a2dbb1b456c7d5117311b3d433ef221099e9ee0d4136be8a4466e75366210866ee585310b401d44899b11b436da90a475424d010c3edb07d0eddbd9486cad1cdfd8033b602573149fc9372bf940cc3cd910bb2cdc538d971b2a2083644c42fe51d6965e48eb350ee54274128ff967a098fd6e98cd4e5299573ac0d58ec82ca9f2c527d852a3280f129f5c6f45745c4f39d2acab71b78444f1c6ca2dc5ac7eae22fc1061c498fb93847b263fe341d3c086b13eb9614c729c7d63bc4bffe22c98cfac3cdbd1c548f082cab42ef1844527e15fc82f0af3546320b3c453720d70ba33ed911c42d5ccf1483918fd157397482f00aa58f0fad8532cc4b48cce90282c43655cfe51d442da9956b3354099449fd265c4f3b5d167dd5412c09f16cbf055cd4562b0a39ab82a020a43767dfbc44a9171316a6cd9e4414ef188b4402443a68b2bd1d63822333e3a710c28c70d8d9b93312ff1b02bbb3bab7ef3b5418755dbb9a7280f053326c7d3d15e32a093a624c0ad9f4e64e366ad44326f0330d3965e02eebcf316e0a514d515e5b428c667ed6f3038d62fe1cc663ec56757873babb428da5bce44c6c893f4ced9180feb20bf0434c14c99da8028560c6cd09893186c72060262b20b2aaf3b5be3b2aa93f36d6cd4fc1263fbcb9a744bf456f3cf69c4198d4ee24e11f852f7525c32a2c74b31cf67be05d4e1cd21b9548b138d1095c35267b67ef48df28a73e8f388735831d42ed211b4fd267c120b7a699029463b2a
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_20 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 7 0x32184c05c2690c7c511c2c86130170b056268f8a243204e86430980b856269107c582890c91b5990c2602e1589a441f1d0b051219246932184c05c2b134883e3a1acb051219256430980bf5c269107c74359a4b0512190664309809d4e220f90474359a4bf5828924863b1b0eb
  let c2 : ℕ := 0x193ade354b3edc5c4d1d7e214e81962b6677561b3a06459c4d5ecfbc6c9110b2c4a1b41c686cdaf690665f8b51076840e0a76addd5b2859842d096c4e909190c4247cd122068b59851d35b2e67ec5088bded32c4e4898568950bca367b2c3eb2c453b9251f3184bd2c4a6db26287e1d35100378c33ac54a14055252c489140cc37c3e0512550b9b509f0b0bf5d4d8c5e25668e4753311b4aa07c3000018c52f308113d7a80050e96de5d06380aba247b1412004f1ca69bd34e84b038ce814e15a25bd34192fe1bc346df4233885110959fdd9a9966ee3a3578d9107426160b640fc2c18d29d365c8d87cd7ee41f40af850900e672b824996d37ac71b69996372b46659300cd624330343a36b1510a4e40f9899e6b6609209842ccd2ced9a6da410b62b442879b6802cc0ffe4c6198d010ec5303ff9337b2d380b663472b32a6ac402c478d2956b1d410df2c7556b67f776deba0766e84d3a899b1400403a32a2159c53da3bc84790ec15b1216a1b1856b0d98d8aeeed24f30d12840299c7e349a44fcdb1e050990382b563a42440751e4f8c96cf98afdb3041b1760e582e7d9a27c17228798fa092653d2c758d34dee3243fa10b2c501335fae6db760ac48d9456092435666827108065264400224526899582759356817159f3b44042758d3b5273f660154b782c4254449838e893eb92451419944aa51d59ed319248ed7ec25cc2c59edd825a631d76110bbc047b8c52a5da5632715de80bd36d060d9721969a30692c6a3b911d1615e64af4aefae8733192840b50a67185489a2469525e17ecb144498d9bc74544689208c74849ae84539a1567a77a164c0dd158bb9ef340ab04691b2c6b1e47d48649444526526
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let s3 : List SearchState := decodeFrontier base 3 0x6430980b84d218f8a2385a8c86130170b04e268e86c323314ca244218acb33e1a8c861301609a3a19198a6512210c6c2b08128
  let c3 : ℕ := 0x20f9d411d402d323dd11402ba6490e0ad804960f015145237c6dece060cad694fd6f314ba61cda50f35547531bb87faeb020f1ae849bb56cef9dd0c8d02b0972ef599851175e65e76157dbd605302b263f14848f842f035d0c750ab8fb3400ac66bb580384820dbcc20ea2e4c75545f16e4030352489bd66d37b8c9a0ae8d45d7800aba668ec75b760ac48d9167d42d71b83345d706e8b6c326b8cb4e440dd0f80bcbee511d5988934ac12a750020dbcf715acf97428e998cb69655dc475015517c5b8dbbad0cc0082c01f11428383e7609a9482300163f66860e0d0836ec60b5f5160e4ed6221c4d5a4186f514228ea46e264296c1af71b17b21e46d7460acb9f0705380fb47b1d5b1b1447d125907d952b464022b98d78915046d7460ac4b831574490ca3fe98c75d3b2eb52ba7322771bba651030915eb765eec1f4501d4c060d8f07509798cb11d4e049b231c4e68d9d433ac3a82e5b19fb42e865585305b003c6b417796e4b385671d6e87a2c19ca68251c60d500036bede6da4922a49a1400124b3593ba07de141e3142c411de30431d6931d1ed18ce05048019a3697213fb76e075f0b769ec4ae81fa136009a63268d1ec3ece0752e442fc0911d479244858842903d2247c27535bacea6c6f891494b104b2475b98d798d244fae5d12d641930c06a2f4d72bf8513999859caff3b2e40c58eb99850080b9472b66cb3b23801432c5250abb166ecfac49e142754e9804f0df07cbe863dbe88811d763a1ee4cd8b40042312cc390245c16c2e7ee6adb395aa372b904aa7ede1ecbd65131d64e6cead3667ef59999164042711a884eb807533a35b7e2170efb975371310b04386419713614751f7b9d66a4e44da93a35bd7b753ac6c95b7530835231a886e3f325b3a7e1e4851d759
  have e3 : runPacked dictionary 7 8 9 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := preserve_packed_eq P keep e3 h2
  let c4 : ℕ := 0x735236cb124f082d631fbac4a899d43354b1e340550f4549451d134944999a404258e2c525574a5855edaa322ac5e367f538f2a201405f00370616d7d8d8f13c12796eb855795424ef456e704436e1e66db579b3c6cb46cc495aa2f35055379b7862aa05548d89b25f14e6e28e6254513c7c20b58c71271b7c72ae8cd76ce6ea9389f73ba396ceeed8edac0846e4169551a74327da64e9955bd2b7e8aa9070c0b10e11e5db36b6c12201af7022e867ab2578d074bce898902bfbe8f48228b20074d9c4d4ad15fd629f86a9c48234a17358689aa5b492e299ac4387b12cc7267e1ce560eccb41c996d3a7790daffe2e29bd53ccb31d1af2da166367d9252c7924b456e4cb267d293fd8bdb999910b9e13c14544a9af4a27ada630ce6f40e9282bd15b960613a4d393257593c7c50448c8ed9d9a3dd480f39202e89ee3bc3324f16021444e460cd64f1f095d1468f40b1494f180fd26a4aa9e6267db9110d9793aa98232d0758279a3dd7f082616f60044e78eda86859bdad8a2e68c353c593aeb6f66a68e48e19a336b823674acfc6e1d5d4758a4863e8dbfb2b3433d66882ce68ea1c6492c49fc6c1c705d6fbade6da1125631c558e9e48958d609d48ce156df14efcbf6bd7b2f3795e6d48df14e71beeb7c72efa882cf1631fbac4a89e52f275230945379f14e55bdb4d583e75237c5b8bc9da849a2bfbeebda49ac30cf9001034c4aad551d460c002576226cbeebf67c4e96e024d801e6c82c617c0a701792852d922aa599582718524cecdf36938b2c48bdaa9b67f54e0c3e4f6ec4e92ab4f36d3364f37977593bd15b9c11040b1963051010026758510100016155d322263fe7571140a5bcc2545d72283e7354381e52e0aeed601226439609d4909489175cd5
  have e4 : runPacked dictionary 7 8 9 512 c4 s3 = frontier_21 := by decide +kernel
  have h4 : P frontier_21 := preserve_packed_eq P keep e4 h3
  exact h4

private def frontier_22 : List SearchState :=
  []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem group_22 (P : List SearchState → Prop)
    (keep : ∀ n code s, P s → P (run n code s))
    (root : P frontier_21) : P frontier_22 := by
  let s1 : List SearchState := decodeFrontier base 7 0xcc6430980b84d218f8a240590c2602e160a64d218f81866288ee0e51190c2602e14c9a431f0ec18662c144770728ad66430980b8532690c7c0c33160a23b9d81ca332180b856a690c7c6b33160a23b9d81c73b4990c04e2690c7c6b33160ad511dcec0e3a190c04e2690c7c6b34998b056a8900773b038ca
  let c1 : ℕ := 0x1f21041666092dbd7b603403338a5175ecdafb5ecb1f4388a4cb7eb6ce02f0e1c70565bc60ff2f6da437bf4d17c6e2fbbb5e6df1863db556d0cc03bade6c82d905d1ad55f630b05550332ff2cd2997d651bf4b290df3903555a67b90e7c5b87cd12bec1d134b76513434e36b14b0d6d8a6e37867344d58a79b5734c8a5f7a054d38d0e6155689d90114001e3405fae28b0484979451de5b930d12a401019f5112a4b1b8c5807e57eb27741303236e1ac8a5e2cb85905070fc1124c58a12ae599433de7c1126c219e5dc7a26a10bc99173b04e34a73ce5f5e666ac21902b4dfaff5944990ab39b34408aa2a6b0aa377bf2b15423b1ccba737d5e9b35d1a84d251b04e404b1ed7c38bb857aa8cd12d3948437eba7b94b1a626c7ac325cc9e63d34b0a6df8dd8d0c70d9c11040bc7b541464f49a4c9f49792a8fd08ccda899a31af77835fbce519dee28caad894734ed0ad588bbad45a7cab553023c5c1ad5ead1ba1dee28d1ad388cebadd631d8f3d1af6ddea96d020d3ce6c96d5e29cb41c800863109a9afef293e4325c1aea16e371b364f179b087d9789ae9d603d15f12c775084e6ed8b41db8ea9b6b26b3e4d848820f9f2adc6cdae9958c75f4485ef55df7fda835e02430bed6cc2e22e7d0ce5bcab3c18571273d46a0d0d6f5104888d01e1c01ca43711b0d36b6c96d42ae2990b2d072002182eaaaeb73c408d39ac1ec1d8a334ee40dbcb40afb7aeb7a2624c755ce5a91a28ddee516d549627457c4813978d1e6c30c26c1d23336a77b0ce6edaa94a441dd7f1c8d80d1b4efb0c86fea1bfbca460c2cdb7d153ffbaa4090bffb5b30bdebe82233c185e1c01c343125e52f2752309451f14edb556d0cc03bade6c82ccec25ba6a089b2ff2df16e4e366cb355c6c8d5a3a07da0f9f2efa948df16e557baee528
  have e1 : runPacked dictionary 7 8 9 512 c1 frontier_21 = s1 := by decide +kernel
  have h1 : P s1 := preserve_packed_eq P keep e1 root
  let s2 : List SearchState := decodeFrontier base 5 0xcc6430980b84d218f8a240590c2602fd70b0532690c7c0c33158a23b839656a32184c05c2c14c9a43200f8763a06198bf56288ee0e71990c25c2c14c8843200f8763a18830d4662fd58a2491dc1cd432184b8582990c803e1d8e8620c35198bf5628924883b83989
  let c2 : ℕ := 0x13954c317d2b5e6d5cfd17b5f1a5454f714e2a2b7c4e193f9994482e98b952c5ecc370ccdf18635ee26e165738a6a879e6c82c8cc26c1d156953b34e0ea74d83d09b1435c7d198cf852f6630acc0f4291132e2a8a6090d3b63a41ee0922af62358444c2140aaa2cd498fd17c690614e0bffa1b623f876958426ea8da992d106fb2a09495f15f62ac2fdec3599ff3be4b7a32237e38340d446ac8476951846b06b4430a647a8960211efd699a5460e936d635c646cc6d2dcc3bb8b6da60de8fcee8850f2ad0971f76132b43d0a5003880ad79b71bd7b9935732b57d8dbe834498ad79b5730d4c086fe12e36c60c8a948d52cc36d553aef3b71a730184a8e8310c80cce29e6fd9b2df1573f64412365e1c761af738341470364b07033f4d251016688cec209703649ac4a25131de514650b4c08b4e5034ec20d18609184e2e1e7ab09be8b343cd14d0489abedebadf713a835bb117f993c40b118895145eccccc44ea8c26eb577b5c4d1a8553c9a740997a9d125965c789514455c8c54e9a9e6067b2dc4f79be942d3b67eb8abe390609693181e344b6da9d12124839912bcf1341e26609d0e63c7e158c49b6092651acd321607cf2369ede64d910d05cd10d20918646a46b1f3367ebbc477d944790d13e442879a3810f993e4e6cd28a9ab13838a9ed5e5ed0aa85e9aa2668d10a2d018ade5f0a2c355e4a911f3c1255b180ccccf9a84324d4436c8660cccce1113d0a83e4623aa3599f4cf473ae2980d439f98ea8fd9443ce5b04b4438b23bdca83486b901578490c7eb4c7c32b983a3b77eb8a6cbe5014370b7ebe4ecb32b120c34495935f1617544825609da9907d1012dbe7c34648db9b7d39899824d125907406eca16d34e66331b123ecb83b00be
  have e2 : runPacked dictionary 7 8 9 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := preserve_packed_eq P keep e2 h1
  let c3 : ℕ := 0xc47ef517ccbeeed26375f3cf4c0c0fd2de8a2aeb77abaa233104b6c54f4044feef303de8996e8d7cd3054e8098de90df8186baeefa43777b3ecf6b5ae588b83d263e65f155320bdb609b6c80ab8253a8fdf38c829b103d95b1cb3b9771b2637a833b97e75e6c352a5e552db2df11c3f076df63620b213113442012cc498dd36ea0cee5c4d60f4e6aa3a83ae4295e1c701e25541f0d579b573f6367c11ef4b5b7c67dba321b52126e4e71b7c72aca25171b1ecf6fad9f44e0a5e19de9ec5babee8d7ccadd957d8a38244e628470cebcefd13857a9518ae4488038ca2a511ea64613c2655ccd5db4a878954b541e6d5cf01a67654b589
  have e3 : runPacked dictionary 7 8 9 190 c3 s2 = frontier_22 := by decide +kernel
  have h3 : P frontier_22 := preserve_packed_eq P keep e3 h2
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
  have p17 : P frontier_17 := group_17 P keep p16
  have p18 : P frontier_18 := group_18 P keep p17
  have p19 : P frontier_19 := group_19 P keep p18
  have p20 : P frontier_20 := group_20 P keep p19
  have p21 : P frontier_21 := group_21 P keep p20
  have p22 : P frontier_22 := group_22 P keep p21
  exact p22
theorem closed {w : ℕ → Bool}
    (first : w 0 = true) (last : w 348 = true)
    (support : ∀ x : ℕ, 0 < x → x < 348 → w x = true →
      (25662 : ℕ).testBit (x % 19) = true)
    (no3 : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true))
    (hit19 : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 →
      ∃ t : Fin 19, w (a + t.val * d) = true)
    (color0 : w 192 = false)
    (color1 : w 162 = true) : False :=
  board_of_seeded_replay no3 hit19 first last 25662 base support (by decide +kernel)
    decisions (by
      intro t ht
      simp only [decisions, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide, color0⟩
      · exact ⟨by decide, color1⟩) replay

end Board25662

end Green14W319R3H3

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H3_R1.H3 := by
  intro w hw color192 color162
  rcases hw with ⟨first, last, support, no3, hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192 color162
