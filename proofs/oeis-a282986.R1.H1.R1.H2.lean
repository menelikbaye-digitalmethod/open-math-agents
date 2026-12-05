import OMAReductions.R_oeis_a282986_R1_H1_R1
import Mathlib

/-!
Proof of the finite leaf `H2` of `reductions/oeis-a282986.R1.H1.R1.lean`: the axis statement of Rule 541
for 30 ≤ t < 104 and the explicit state of rows 0..5 and of the tip triangle at t = 104.

Method: `stp` is one step of the automaton on a 512 x 512 bit board stored in a single natural number
(bit i + 512 j, origin at (220,220)), computed with shifts and bitwise operations. `stp_bit` shows that
each bit follows the rule; `grid` shows by induction on t that the board agrees with `cell 541 t` on the
square |i|, |j| ≤ 220 - t (information moves one cell per step, so the edges never reach it for t ≤ 108).
The finite statements are then evaluated in the kernel.
-/

namespace OMA.A282986Basic
open OMA.S_oeis_a282986

theorem cell_zero (code : ℕ) (i j : ℤ) : cell code 0 i j = decide (i = 0 ∧ j = 0) := rfl

theorem cell_succ (code t : ℕ) (i j : ℤ) : cell code (t + 1) i j =
    code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat)) := rfl

lemma cell_neg_fst (code t : ℕ) (i j : ℤ) : cell code t (-i) j = cell code t i j := by
  induction t generalizing i j with
  | zero => simp [cell_zero]
  | succ t ih =>
    rw [cell_succ, cell_succ]
    have h1 : -i + 1 = -(i - 1) := by ring
    have h2 : -i - 1 = -(i + 1) := by ring
    rw [h1, h2, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

end OMA.A282986Basic

namespace OMA.A282986Eval
open OMA.S_oeis_a282986 OMA.A282986Basic

/-- One step of Rule 541 on a 512 x 512 bit board (bit `i + 512 * j`), bit-parallel. -/
def stp (G : ℕ) : ℕ :=
  let a := G >>> 1
  let b := G <<< 1
  let d := G >>> 512
  let e := G <<< 512
  let x1 := a ^^^ b
  let c1 := a &&& b
  let x2 := d ^^^ e
  let c2 := d &&& e
  let s0 := x1 ^^^ x2
  let s1 := (c1 ^^^ c2) ^^^ (x1 &&& x2)
  let s2 := c1 &&& c2
  ((2 ^ 262144 - 1) ^^^ (G ||| (s1 &&& s0) ||| s2)) ||| (G &&& (s2 ||| (s0 &&& ((2 ^ 262144 - 1) ^^^ s1))))

lemma stp_bit (G n : ℕ) (h1 : 512 ≤ n) (h2 : n < 262144) :
    (stp G).testBit n = Nat.testBit 541 ((G.testBit n).toNat + 2 * ((G.testBit (n + 1)).toNat +
      (G.testBit (n - 1)).toNat + (G.testBit (n + 512)).toNat + (G.testBit (n - 512)).toNat)) := by
  have hm : (2 ^ 262144 - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h2
  have hb : (G <<< 1).testBit n = G.testBit (n - 1) := by
    rw [Nat.testBit_shiftLeft]; simp [show 1 ≤ n by omega]
  have he : (G <<< 512).testBit n = G.testBit (n - 512) := by
    rw [Nat.testBit_shiftLeft]; simp [h1]
  have ha : (G >>> 1).testBit n = G.testBit (n + 1) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hd : (G >>> 512).testBit n = G.testBit (n + 512) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  simp only [stp, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hm, ha, hb, hd, he]
  cases G.testBit n <;> cases G.testBit (n + 1) <;> cases G.testBit (n - 1) <;>
    cases G.testBit (n + 512) <;> cases G.testBit (n - 512) <;> decide

lemma grid (G0 : ℕ)
    (h0 : ∀ i j : ℤ, |i| ≤ 220 → |j| ≤ 220 →
      G0.testBit ((i + 220 + 512 * (j + 220)).toNat) = decide (i = 0 ∧ j = 0))
    (t : ℕ) : ∀ i j : ℤ, |i| + t ≤ 220 → |j| + t ≤ 220 →
    (stp^[t] G0).testBit ((i + 220 + 512 * (j + 220)).toNat) = cell 541 t i j := by
  induction t with
  | zero =>
    intro i j hi hj
    rw [Function.iterate_zero, id, cell_zero]
    exact h0 i j (by omega) (by omega)
  | succ t ih =>
    intro i j hi hj
    have h1 := abs_le.mp (show |i| ≤ 219 by omega)
    have h2 := abs_le.mp (show |j| ≤ 219 by omega)
    have p1 := le_abs_self i
    have p2 := neg_abs_le i
    have p3 := le_abs_self j
    have p4 := neg_abs_le j
    have a1 : |i + 1| ≤ |i| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have a2 : |i - 1| ≤ |i| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have a3 : |j + 1| ≤ |j| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have a4 : |j - 1| ≤ |j| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have e1 : (i + 220 + 512 * (j + 220)).toNat + 1 = (i + 1 + 220 + 512 * (j + 220)).toNat := by omega
    have e2 : (i + 220 + 512 * (j + 220)).toNat - 1 = (i - 1 + 220 + 512 * (j + 220)).toNat := by omega
    have e3 : (i + 220 + 512 * (j + 220)).toNat + 512 = (i + 220 + 512 * (j + 1 + 220)).toNat := by omega
    have e4 : (i + 220 + 512 * (j + 220)).toNat - 512 = (i + 220 + 512 * (j - 1 + 220)).toNat := by omega
    rw [Function.iterate_succ_apply', stp_bit _ _ (by omega) (by omega), cell_succ, e1, e2, e3, e4,
      ih i j (by omega) (by omega), ih (i + 1) j (by omega) (by omega),
      ih (i - 1) j (by omega) (by omega), ih i (j + 1) (by omega) (by omega),
      ih i (j - 1) (by omega) (by omega)]

lemma seed_ok : ∀ i j : ℤ, |i| ≤ 220 → |j| ≤ 220 →
    (2 ^ 112860).testBit ((i + 220 + 512 * (j + 220)).toNat) = decide (i = 0 ∧ j = 0) := by
  intro i j hi hj
  have h1 := abs_le.mp hi
  have h2 := abs_le.mp hj
  rw [Nat.testBit_two_pow]
  congr 1
  apply propext
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- Natural-coordinate form used by the finite checks. -/
lemma grid_nat (t x y : ℕ) (hx : x + t ≤ 220) (hy : y + t ≤ 220) :
    cell 541 t (x : ℤ) (y : ℤ) = (stp^[t] (2 ^ 112860)).testBit (x + 220 + 512 * (y + 220)) := by
  have p1 := abs_of_nonneg (show (0 : ℤ) ≤ (x : ℤ) by positivity)
  have p2 := abs_of_nonneg (show (0 : ℤ) ≤ (y : ℤ) by positivity)
  rw [← grid _ seed_ok t (x : ℤ) (y : ℤ) (by omega) (by omega)]
  congr 1

lemma axis_bit (t j : ℕ) (h : j + t ≤ 220) :
    cell 541 t (j : ℤ) 0 = ((stp^[t] (2 ^ 112860)) >>> 112860).testBit j := by
  have := grid_nat t j 0 h (by omega)
  rw [Nat.testBit_shiftRight]
  simp only [Nat.cast_zero] at this
  rw [this]
  congr 1
  omega

set_option maxRecDepth 100000 in
lemma axis_chunk (o : ℕ) (ho : o = 30 ∨ o = 45 ∨ o = 60 ∨ o = 75 ∨ o = 90) : ∀ k : ℕ, k < 15 →
    ((stp^[o + k + 4] (2 ^ 112860)) >>> 112860) % 2 ^ 14 =
      ((stp^[o + k] (2 ^ 112860)) >>> 112860) % 2 ^ 14 ∧
    (((stp^[o + k + 4] (2 ^ 112860)) >>> 112860) >>> 14) % 2 ^ (o + k - 9) =
      (((stp^[o + k] (2 ^ 112860)) >>> 112860) >>> 10) % 2 ^ (o + k - 9) := by
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma axis_num (t : ℕ) (htl : t < 104) (ht : 30 ≤ t) :
    ((stp^[t + 4] (2 ^ 112860)) >>> 112860) % 2 ^ 14 = ((stp^[t] (2 ^ 112860)) >>> 112860) % 2 ^ 14 ∧
    (((stp^[t + 4] (2 ^ 112860)) >>> 112860) >>> 14) % 2 ^ (t - 9) =
      (((stp^[t] (2 ^ 112860)) >>> 112860) >>> 10) % 2 ^ (t - 9) := by
  have ho : ∃ o k : ℕ, (o = 30 ∨ o = 45 ∨ o = 60 ∨ o = 75 ∨ o = 90) ∧ k < 15 ∧ t = o + k := by
    by_cases h1 : t < 45
    · exact ⟨30, t - 30, by omega, by omega, by omega⟩
    · by_cases h2 : t < 60
      · exact ⟨45, t - 45, by omega, by omega, by omega⟩
      · by_cases h3 : t < 75
        · exact ⟨60, t - 60, by omega, by omega, by omega⟩
        · by_cases h4 : t < 90
          · exact ⟨75, t - 75, by omega, by omega, by omega⟩
          · exact ⟨90, t - 90, by omega, by omega, by omega⟩
  obtain ⟨o, k, ho, hk, rfl⟩ := ho
  exact axis_chunk o ho k hk

set_option maxRecDepth 100000 in
lemma core104 : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 6 →
    (stp^[104] (2 ^ 112860)).testBit (x + 220 + 512 * (y + 220)) =
      Nat.testBit 38670320681349892004762190609873926347521366966156266901396490554489933392218142495763787350370236596091086311282380 (x + 16 * y) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma bulk104 : ∀ x : ℕ, x < 84 → ∀ y : ℕ, y < 6 → 12 ≤ x →
    (stp^[104] (2 ^ 112860)).testBit (x + 220 + 512 * (y + 220)) =
      Nat.testBit 74295188225020415089080004725 (x % 4 + 4 * y) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma tip104 : ∀ y : ℕ, y < 14 → ∀ u : ℕ, u < 27 → ((y ≤ 5 → u ≤ 20) ∧ (6 ≤ y → u + y ≤ 26)) →
    (stp^[104] (2 ^ 112860)).testBit (104 - u + 220 + 512 * (y + 220)) =
      Nat.testBit 178396057115178988571422695724553743351033940539859320677422809407704288917455604985798131175593892268774949768517278614741524962296289169095180166615231271685914862345324778813140367985885688945799567000244046507964279515926257943611623433026761887529047423901318588611211137224710295035789382378867164180548233370047734424720469013133082594494476051403448216613073284710053478192524841714074790222281308459734892337693093356871783731461538900677073245048336718296218632262117380059203863694990240107672345358806128768205132454729727874153 (u + 32 * y) := by
  decide +kernel

theorem h2_proof : OMA.R_oeis_a282986_R1_H1_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htl
    obtain ⟨A1, A2⟩ := axis_num t htl ht
    refine ⟨fun j hj => ?_, fun j hj hjt => ?_⟩
    · rw [cell_neg_fst, cell_neg_fst, axis_bit (t + 4) j (by omega), axis_bit t j (by omega)]
      have := congrArg (fun n => Nat.testBit n j) A1
      simp only [Nat.testBit_mod_two_pow] at this
      rw [decide_eq_true hj, Bool.true_and, Bool.true_and] at this
      exact this
    · rw [cell_neg_fst, cell_neg_fst, axis_bit (t + 4) j (by omega), axis_bit t (j - 4) (by omega)]
      have := congrArg (fun n => Nat.testBit n (j - 14)) A2
      simp only [Nat.testBit_mod_two_pow] at this
      rw [decide_eq_true (show j - 14 < t - 9 by omega), Bool.true_and, Bool.true_and,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight (x := _ >>> 112860),
        show 14 + (j - 14) = j by omega, show 10 + (j - 14) = j - 4 by omega] at this
      exact this
  · intro x y hy hx
    rw [grid_nat 104 x y (by omega) (by omega)]
    exact core104 x (by omega) y (by omega)
  · intro x y hy hx hx'
    rw [grid_nat 104 x y (by omega) (by omega)]
    exact bulk104 x (by omega) y (by omega) hx
  · intro u y hy h5 h6
    have hu : u < 27 := by
      by_cases h : y ≤ 5
      · have := h5 h; omega
      · have := h6 (by omega); omega
    rw [grid_nat 104 (104 - u) y (by omega) (by omega)]
    exact tip104 y (by omega) u hu ⟨h5, h6⟩

end OMA.A282986Eval

theorem OMA.solution : OMA.R_oeis_a282986_R1_H1_R1.H2 := OMA.A282986Eval.h2_proof
