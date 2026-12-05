import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Tactic

/-!
Column 20 covers five of the ten lifts modulo 9450. The two hypotheses
collect the remaining lifts of 577 and 1207 modulo 1890 respectively.
The binary certificates use the periodic column theorem from PR 5614
and the block division certificate from PR 35486.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem column20 (q : ℕ)
    (hr : q % 9450 ∈ ([2467, 3097, 4987, 6877, 8137] : List ℕ)) :
    OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose 20) = true := by
  let blocks : List (Bool × ℕ) :=
    [(false, 0), (true, 1031276404198014976),
     (false, 431565146817638399), (true, 484311774265693696),
     (false, 610116075740491775), (true, 781536717261618976),
     (false, 161429736530118959), (true, 1100660601244334256),
     (false, 12953636989943895), (true, 1150417645851379426),
     (false, 381922055502194), (true, 1152875223959095066),
     (false, 4465226757380), (true, 1152921162354335076),
     (false, 20692933629), (true, 1152921503632905076),
     (false, 34916945), (true, 1152921504605926426),
     (false, 16814), (true, 1152921504606846786),
     (false, 0)]

  have falling20 (x B : ℕ) (hx : 0 < x) (hB : B = 1152921504606846976) :
      blocks.foldr (fun s n => (n*x + (if s.1 then x-1 else 0))*B + s.2) 0 =
        (x*B).descFactorial 20 := by
    dsimp only [blocks, List.foldr]
    rw [hB]
    apply Int.ofNat_inj.mp
    norm_num [Nat.descFactorial]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    ring

  let folded : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => (Nat.digits 2 n).count 1 % 2)
      (fun j f n =>
        let w := 8 * 2^j
        f ((n >>> w) ^^^ (n &&& ((1 <<< w) - 1))))

  have folded_eq (i n : ℕ) : folded i n = (Nat.digits 2 n).count 1 % 2 := by
    induction i generalizing n with
    | zero => rfl
    | succ j ih =>
      let w := 8 * 2^j
      change folded j ((n >>> w) ^^^ (n &&& ((1 <<< w) - 1))) = _
      rw [ih, xor_weight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.and_two_pow_sub_one_eq_mod]
      have h := count_ones_append (n / 2^w) w (n % 2^w) (Nat.mod_lt _ (by positivity))
      rw [Nat.div_add_mod'] at h
      exact congrArg (· % 2) h.symm

  let state (d x : ℕ) : ℕ × ℕ :=
    (x % d, (Nat.digits 2 (x / d)).count 1 % 2)

  let appendBlock (d w c : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
    let u := (st.1 <<< w) + c
    (u % d, (st.2 + folded ((w / 8).log2 + 1) (u / d)) % 2)

  have appendBlock_state (d x w c : ℕ) (hd : 0 < d) (hc : c < 2^w) :
      appendBlock d w c (state d x) = state d (x * 2^w + c) := by
    have he : x*2^w+c = (x%d * 2^w+c) + (x/d * 2^w)*d := by
      calc
        x*2^w+c = (x%d+d*(x/d))*2^w+c := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have hv : (x%d * 2^w+c)/d < 2^w := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have h := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (Nat.mod_lt x hd))
      rw [Nat.succ_mul] at h
      nlinarith only [h,hc]
    simp only [appendBlock, state, Nat.shiftLeft_eq, folded_eq]
    rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
      Nat.add_comm ((x % d * 2^w+c) / d), count_ones_append _ _ _ hv]
    simp [Nat.add_mod]

  let readBlocks (d w t : ℕ) (ds : List (Bool × ℕ)) : ℕ × ℕ :=
    ds.foldr (fun s st => appendBlock d t s.2
      (appendBlock d w (if s.1 then (1 <<< w) - 1 else 0) st)) (0, 0)

  have readBlocks_state (d w t : ℕ) (ds : List (Bool × ℕ))
      (hd : 0 < d) (hc : ∀ s ∈ ds, s.2 < 2^t) :
      readBlocks d w t ds = state d (ds.foldr
        (fun s n => (n*2^w + (if s.1 then 2^w-1 else 0))*2^t + s.2) 0) := by
    induction ds with
    | nil => simp [readBlocks, state]
    | cons s ds ih =>
      have hs := hc s (by simp)
      have hf : (if s.1 then 2^w-1 else 0) < 2^w := by
        have hp : 0 < 2^w := by positivity
        split <;> omega
      change appendBlock d t s.2 (appendBlock d w _ (readBlocks d w t ds)) = _
      rw [ih (fun b hb => hc b (by simp [hb])), Nat.shiftLeft_eq, Nat.one_mul,
        appendBlock_state _ _ _ _ hd hf, appendBlock_state _ _ _ _ hd hs]
      rfl

  have small : ∀ s ∈ blocks, s.2 < 2^60 := by
    dsimp only [blocks]
    decide
  have assemble (w : ℕ) :
      blocks.foldr (fun s v => (v*2^w + (if s.1 then 2^w-1 else 0))*2^60 + s.2) 0 =
        (2^(w+60)).descFactorial 20 := by
    rw [pow_add]
    exact falling20 (2^w) (2^60) (by positivity) (by decide)
  apply (periodic_column (a := 3240*q+2801) (k := 20) (t := 60)
    (l := 15309000) (d := 9280784638125) (z := 18)
    (by omega) (by decide) (by decide +kernel) small assemble (by decide)).2
  have period : (3240*q+2801-60) % (15309000+15309000) = 3240*(q%9450)+2741 := by omega
  rw [period, ← assemble]
  have certified (r : ℕ) (h : r ∈ ([2467, 3097, 4987, 6877, 8137] : List ℕ)) :
      (readBlocks 9280784638125 (3240*r+2741) 60 blocks).2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [readBlocks, appendBlock, folded, blocks] <;> decide +kernel
  have cert := certified _ hr
  rw [readBlocks_state _ _ _ _ (by decide) small] at cert
  exact cert

def H1 : Prop :=
  ∀ q : ℕ, q % 9450 ∈ ([577, 4357, 6247] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),
      OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, q % 9450 ∈ ([1207, 8767] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),
      OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 q hq
  have partition : q % 9450 ∈ ([2467, 3097, 4987, 6877, 8137] : List ℕ) ∨
      q % 9450 ∈ ([577, 4357, 6247] : List ℕ) ∨ q % 9450 ∈ ([1207, 8767] : List ℕ) := by
    have hm : q % 9450 % 1890 = q % 1890 := Nat.mod_mod_of_dvd q (by decide)
    have hb := Nat.mod_lt q (by decide : 0 < 9450)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    omega
  rcases partition with hit | left | right
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 3240*q+2801 by omega)
    exact witness _ 20 (by decide) (by omega) (column20 q hit)
  · exact h1 q left
  · exact h2 q right

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
