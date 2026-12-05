import OMAReductions.R_oeis_a282986_R1
import Mathlib

/-!
Reduction of `OMA.R_oeis_a282986_R1.H1` (axis of Rule 541 on the von Neumann neighbourhood: for t ≥ 30 the
14 axis cells nearest the origin have period 4 and the farther axis cells shift outward by 4 every 4 steps).

* `H1` (the open part): for t ≥ 104 the two cells (10,6) and (11,6) alternate with the parity of t.
* `H2` (a finite leaf): the axis statement for 30 ≤ t < 104, and the state at t = 104 of rows 0..5 and of
  the triangle above the tip, as explicit bit tables. It is decidable by running the automaton for 108 steps
  (the definition of `cell` recomputes 5 ^ t subterms, so a proof needs a list-based evaluator proved equal
  to `cell`; plain `decide` does not terminate in practice).

Strip formula proved here by induction on t from 104 (lemma `inv_all`), with p = t % 4:
  rows y ≤ 5, x ≤ 11        : cell t x y = C p x y              (fixed core)
  rows y ≤ 5, 12 ≤ x ≤ t-21 : cell t x y = B p (x % 4) y        (bulk; rows 2..5 are the wall 0110 / 1001)
  rows y ≤ 5, u = t-x ≤ 20  : cell t x y = T p u y              (tip, co-moving)
  rows 6 ≤ y ≤ 13, u + y ≤ 26 : cell t (t-u) y = T p u y        (triangle above the tip, co-moving)
The tables C, B, T are the bits of the three numerals in `main` (bit x + 16 (y + 6 p), r + 4 (y + 6 p),
u + 32 (y + 14 p)). The only cells outside this region that the induction step reads are (10,6) and (11,6)
(read by (10,5) and (11,5)); cells (x,6) with x ≤ 5 are mirror images (6,x) of strip cells; everything else
is the ON background outside the diamond |x| + |y| ≤ t.

Tested ranges (C programs on the research branch oma/oeis-a282986.R1.H1-research):
  target: 30 ≤ t ≤ 11996, no violation.   H1: 104 ≤ t ≤ 12000, no violation.
  strip formula: 104 ≤ t ≤ 6000.   triangle: 104 ≤ t ≤ 5996.   H2 tables: read off the simulation at t = 104.

Barrier finding for `H1`: it is global. The frozen period-4 pattern does not shield the two cells: flipping
the single cell (29,24) at t = 1000 changes them and the axis, and disturbances travel 159 cells inward
along the axis band. `H1` holds only if the chaotic layer behind the growth front stops emitting such
disturbances; in simulation it does (nothing within distance 35 of the origin changes class after t = 600).
-/

namespace OMA.R_oeis_a282986_R1_H1_R1

open OMA.S_oeis_a282986

def H1 : Prop :=
  ∀ t : ℕ, 104 ≤ t →
    cell 541 t 10 6 = decide (t % 2 = 0) ∧ cell 541 t 11 6 = decide (t % 2 = 1)

def H2 : Prop :=
  (∀ t : ℕ, 30 ≤ t → t < 104 →
    (∀ j : ℕ, j < 14 → cell 541 (t + 4) (-(j : ℤ)) 0 = cell 541 t (-(j : ℤ)) 0) ∧
    (∀ j : ℕ, 14 ≤ j → j ≤ t + 4 →
      cell 541 (t + 4) (-(j : ℤ)) 0 = cell 541 t (-((j - 4 : ℕ) : ℤ)) 0)) ∧
  (∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 104 (x : ℤ) (y : ℤ) =
    Nat.testBit 38670320681349892004762190609873926347521366966156266901396490554489933392218142495763787350370236596091086311282380 (x + 16 * y)) ∧
  (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x ≤ 83 → cell 541 104 (x : ℤ) (y : ℤ) =
    Nat.testBit 74295188225020415089080004725 (x % 4 + 4 * y)) ∧
  (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
    cell 541 104 ((104 - u : ℕ) : ℤ) (y : ℤ) =
      Nat.testBit 178396057115178988571422695724553743351033940539859320677422809407704288917455604985798131175593892268774949768517278614741524962296289169095180166615231271685914862345324778813140367985885688945799567000244046507964279515926257943611623433026761887529047423901318588611211137224710295035789382378867164180548233370047734424720469013133082594494476051403448216613073284710053478192524841714074790222281308459734892337693093356871783731461538900677073245048336718296218632262117380059203863694990240107672345358806128768205132454729727874153 (u + 32 * y))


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

lemma cell_neg_snd (code t : ℕ) (i j : ℤ) : cell code t i (-j) = cell code t i j := by
  induction t generalizing i j with
  | zero => simp [cell_zero]
  | succ t ih =>
    rw [cell_succ, cell_succ]
    have h1 : -j + 1 = -(j - 1) := by ring
    have h2 : -j - 1 = -(j + 1) := by ring
    rw [h1, h2, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (code t : ℕ) (i j : ℤ) : cell code t j i = cell code t i j := by
  induction t generalizing i j with
  | zero => simp [cell_zero, and_comm]
  | succ t ih =>
    rw [cell_succ, cell_succ]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_background (t : ℕ) (i j : ℤ) (h : (t : ℤ) < |i| + |j|) : cell 541 (t + 1) i j = true := by
  induction t generalizing i j with
  | zero =>
    have h0 : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    rw [cell_succ]
    simp only [cell_zero]
    rw [decide_eq_false h0]
    by_cases h1 : i + 1 = 0 ∧ j = 0 <;> by_cases h2 : i - 1 = 0 ∧ j = 0 <;>
      by_cases h3 : i = 0 ∧ j + 1 = 0 <;> by_cases h4 : i = 0 ∧ j - 1 = 0 <;>
      (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
      first | decide | (exfalso; omega)
  | succ t ih =>
    push_cast at h
    rw [cell_succ]
    rw [ih i j (by omega),
      ih (i + 1) j (by rcases abs_cases i with h5 | h5 <;> rcases abs_cases (i + 1) with h6 | h6 <;> omega),
      ih (i - 1) j (by rcases abs_cases i with h5 | h5 <;> rcases abs_cases (i - 1) with h6 | h6 <;> omega),
      ih i (j + 1) (by rcases abs_cases j with h5 | h5 <;> rcases abs_cases (j + 1) with h6 | h6 <;> omega),
      ih i (j - 1) (by rcases abs_cases j with h5 | h5 <;> rcases abs_cases (j - 1) with h6 | h6 <;> omega)]
    decide



lemma succ_nat (t x y : ℕ) :
    cell 541 (t + 1) (x : ℤ) (y : ℤ) = Nat.testBit 541 ((cell 541 t (x : ℤ) (y : ℤ)).toNat + 2 * (
      (cell 541 t ((x + 1 : ℕ) : ℤ) (y : ℤ)).toNat +
      (cell 541 t ((if x = 0 then 1 else x - 1 : ℕ) : ℤ) (y : ℤ)).toNat +
      (cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ)).toNat +
      (cell 541 t (x : ℤ) ((if y = 0 then 1 else y - 1 : ℕ) : ℤ)).toNat)) := by
  have hw : cell 541 t ((x : ℤ) - 1) (y : ℤ) =
      cell 541 t ((if x = 0 then 1 else x - 1 : ℕ) : ℤ) (y : ℤ) := by
    by_cases h : x = 0
    · subst h
      rw [if_pos rfl, show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, cell_neg_fst]
    · rw [if_neg h]
      congr 1
      omega
  have hs : cell 541 t (x : ℤ) ((y : ℤ) - 1) =
      cell 541 t (x : ℤ) ((if y = 0 then 1 else y - 1 : ℕ) : ℤ) := by
    by_cases h : y = 0
    · subst h
      rw [if_pos rfl, show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, cell_neg_snd]
    · rw [if_neg h]
      congr 1
      omega
  rw [cell_succ, hw, hs]
  push_cast
  rfl

lemma step_bulk (B : ℕ → ℕ → ℕ → Bool)
    (FB : ∀ p r y : ℕ, p < 4 → r < 4 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((B p r y).toNat + 2 * ((B p ((r + 1) % 4) y).toNat + (B p ((r + 3) % 4) y).toNat +
        (if y < 5 then B p r (y + 1) else b).toNat + (B p r (if y = 0 then 1 else y - 1)).toNat))
      = B ((p + 1) % 4) r y)
    (t : ℕ)
    (hb : ∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y)
    (x y : ℕ) (hy : y ≤ 5) (hx : 13 ≤ x) (hxt : x + 22 ≤ t) :
    cell 541 (t + 1) (x : ℤ) (y : ℤ) = B ((t + 1) % 4) (x % 4) y := by
  have hx0 : x ≠ 0 := by omega
  have e1 : (x + 1) % 4 = (x % 4 + 1) % 4 := by omega
  have e2 : (x - 1) % 4 = (x % 4 + 3) % 4 := by omega
  have e3 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have F := FB (t % 4) (x % 4) y (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega)
    (cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ))
  rw [succ_nat, if_neg hx0, hb x y hy (by omega) (by omega), hb (x + 1) y hy (by omega) (by omega),
    hb (x - 1) y hy (by omega) (by omega),
    hb x (if y = 0 then 1 else y - 1) (by split_ifs <;> omega) (by omega) (by omega), e1, e2, e3, ← F]
  by_cases h5 : y < 5
  · rw [if_pos h5, hb x (y + 1) (by omega) (by omega) (by omega)]
  · rw [if_neg h5]

lemma step_core (C B : ℕ → ℕ → ℕ → Bool)
    (FC : ∀ p x y : ℕ, p < 4 → x < 13 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((if x < 12 then C p x y else B p (x % 4) y).toNat + 2 * (
        (if x + 1 < 12 then C p (x + 1) y else B p ((x + 1) % 4) y).toNat +
        (C p (if x = 0 then 1 else x - 1) y).toNat +
        (if y < 5 then (if x < 12 then C p x (y + 1) else B p (x % 4) (y + 1))
          else if x ≤ 5 then C p 6 x else if x = 10 then decide (p % 2 = 0)
          else if x = 11 then decide (p % 2 = 1) else b).toNat +
        (if x < 12 then C p x (if y = 0 then 1 else y - 1) else B p (x % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if x < 12 then C ((p + 1) % 4) x y else B ((p + 1) % 4) (x % 4) y))
    (t : ℕ) (ht : 104 ≤ t)
    (hc : ∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 t (x : ℤ) (y : ℤ) = C (t % 4) x y)
    (hb : ∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y)
    (hA : cell 541 t 10 6 = decide (t % 2 = 0)) (hB : cell 541 t 11 6 = decide (t % 2 = 1))
    (x y : ℕ) (hy : y ≤ 5) (hx : x ≤ 12) :
    cell 541 (t + 1) (x : ℤ) (y : ℤ) =
      (if x < 12 then C ((t + 1) % 4) x y else B ((t + 1) % 4) (x % 4) y) := by
  have ht12 : 12 + 21 ≤ t := by omega
  have e3 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have hrow : ∀ x' y' : ℕ, y' ≤ 5 → x' ≤ 13 → cell 541 t (x' : ℤ) (y' : ℤ) =
      (if x' < 12 then C (t % 4) x' y' else B (t % 4) (x' % 4) y') := by
    intro x' y' hy' hx'
    by_cases h : x' < 12
    · rw [if_pos h]; exact hc x' y' hy' (by omega)
    · rw [if_neg h]; exact hb x' y' hy' (by omega) (by omega)
  have hwest : cell 541 t ((if x = 0 then 1 else x - 1 : ℕ) : ℤ) (y : ℤ) =
      C (t % 4) (if x = 0 then 1 else x - 1) y :=
    hc _ y hy (by split_ifs <;> omega)
  have hsouth := hrow x (if y = 0 then 1 else y - 1) (by split_ifs <;> omega) (by omega)
  have hup : cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ) =
      (if y < 5 then (if x < 12 then C (t % 4) x (y + 1) else B (t % 4) (x % 4) (y + 1))
        else if x ≤ 5 then C (t % 4) 6 x else if x = 10 then decide (t % 4 % 2 = 0)
        else if x = 11 then decide (t % 4 % 2 = 1) else cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ)) := by
    by_cases h5 : y < 5
    · rw [if_pos h5]; exact hrow x (y + 1) (by omega) (by omega)
    · have hy5 : y = 5 := by omega
      subst hy5
      rw [if_neg h5]
      by_cases hx5 : x ≤ 5
      · rw [if_pos hx5]
        have := hc 6 x hx5 (by norm_num)
        rw [← this]
        exact cell_swap 541 t _ _
      · rw [if_neg hx5]
        by_cases h10 : x = 10
        · subst h10
          rw [if_pos rfl, show t % 4 % 2 = t % 2 by omega]
          exact hA
        · rw [if_neg h10]
          by_cases h11 : x = 11
          · subst h11
            rw [if_pos rfl, show t % 4 % 2 = t % 2 by omega]
            exact hB
          · rw [if_neg h11]
  have F := FC (t % 4) x y (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
    (cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ))
  rw [succ_nat, hrow x y hy (by omega), hrow (x + 1) y hy (by omega), hwest, hsouth]
  nth_rewrite 1 [hup]
  rw [e3, ← F]

lemma bg_nat (t x y : ℕ) (ht : 1 ≤ t) (h : t < x + y) : cell 541 t (x : ℤ) (y : ℤ) = true := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine cell_background s _ _ ?_
  have h1 := le_abs_self ((x : ℕ) : ℤ)
  have h2 := le_abs_self ((y : ℕ) : ℤ)
  omega

lemma tip_val (T : ℕ → ℕ → ℕ → Bool) (t : ℕ) (ht : 104 ≤ t)
    (hT : ∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y)
    (k y : ℕ) (hy : y ≤ 13) (hk : k ≤ 40)
    (hreg : 2 ≤ k → (y ≤ 5 → k - 2 ≤ 20) ∧ (6 ≤ y → k - 2 + y ≤ 26)) :
    cell 541 t ((t + 2 - k : ℕ) : ℤ) (y : ℤ) = (if k < 2 then true else T (t % 4) (k - 2) y) := by
  by_cases h : k < 2
  · rw [if_pos h]
    exact bg_nat t _ y (by omega) (by omega)
  · rw [if_neg h]
    have := hT (k - 2) y hy (hreg (by omega)).1 (hreg (by omega)).2
    rwa [show t - (k - 2) = t + 2 - k by omega] at this

lemma step_tri (T : ℕ → ℕ → ℕ → Bool)
    (FQ : ∀ p u y : ℕ, p < 4 → 6 ≤ y → y ≤ 13 → u + y ≤ 26 →
      Nat.testBit 541 (
        (if u + 1 < 2 then true else T p (u + 1 - 2) y).toNat + 2 * (
        (if u < 2 then true else T p (u - 2) y).toNat +
        (T p u y).toNat +
        (if y = 13 then true else if u + 1 < 2 then true else T p (u + 1 - 2) (y + 1)).toNat +
        (if u + 1 < 2 then true else T p (u + 1 - 2) (y - 1)).toNat))
      = T ((p + 1) % 4) u y)
    (t : ℕ) (ht : 104 ≤ t)
    (hT : ∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y)
    (u y : ℕ) (hy6 : 6 ≤ y) (hy13 : y ≤ 13) (huy : u + y ≤ 26) :
    cell 541 (t + 1) ((t + 1 - u : ℕ) : ℤ) (y : ℤ) = T ((t + 1) % 4) u y := by
  have e3 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have hX : t + 1 - u ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hself : cell 541 t ((t + 1 - u : ℕ) : ℤ) (y : ℤ) =
      (if u + 1 < 2 then true else T (t % 4) (u + 1 - 2) y) := by
    have := tip_val T t ht hT (u + 1) y hy13 (by omega) (by intro h; constructor <;> intro h' <;> omega)
    rwa [show t + 2 - (u + 1) = t + 1 - u by omega] at this
  have heast : cell 541 t ((t + 1 - u + 1 : ℕ) : ℤ) (y : ℤ) =
      (if u < 2 then true else T (t % 4) (u - 2) y) := by
    have := tip_val T t ht hT u y hy13 (by omega) (by intro h; constructor <;> intro h' <;> omega)
    rwa [show t + 2 - u = t + 1 - u + 1 by omega] at this
  have hwest : cell 541 t ((t + 1 - u - 1 : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y := by
    have := hT u y hy13 (by omega) (fun _ => huy)
    rwa [show t - u = t + 1 - u - 1 by omega] at this
  have hsouth : cell 541 t ((t + 1 - u : ℕ) : ℤ) ((y - 1 : ℕ) : ℤ) =
      (if u + 1 < 2 then true else T (t % 4) (u + 1 - 2) (y - 1)) := by
    have := tip_val T t ht hT (u + 1) (y - 1) (by omega) (by omega)
      (by intro h; constructor <;> intro h' <;> omega)
    rwa [show t + 2 - (u + 1) = t + 1 - u by omega] at this
  have hup : cell 541 t ((t + 1 - u : ℕ) : ℤ) ((y + 1 : ℕ) : ℤ) =
      (if y = 13 then true else if u + 1 < 2 then true else T (t % 4) (u + 1 - 2) (y + 1)) := by
    by_cases h13 : y = 13
    · rw [if_pos h13]
      exact bg_nat t _ _ (by omega) (by omega)
    · rw [if_neg h13]
      have := tip_val T t ht hT (u + 1) (y + 1) (by omega) (by omega)
        (by intro h; constructor <;> intro h' <;> omega)
      rwa [show t + 2 - (u + 1) = t + 1 - u by omega] at this
  have F := FQ (t % 4) u y (Nat.mod_lt _ (by norm_num)) hy6 hy13 huy
  rw [succ_nat, if_neg hX, if_neg hy0, hself, heast, hwest, hsouth, hup, e3, ← F]

lemma step_tip (B T : ℕ → ℕ → ℕ → Bool)
    (FT : ∀ p u y : ℕ, p < 4 → u < 23 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 (
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) y
          else B p ((p + 24 - (u + 1 - 2)) % 4) y).toNat + 2 * (
        (if u < 2 then true else if u - 2 ≤ 20 then T p (u - 2) y else B p ((p + 24 - (u - 2)) % 4) y).toNat +
        (if u ≤ 20 then T p u y else B p ((p + 24 - u) % 4) y).toNat +
        (if y < 5 then (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (y + 1)
            else B p ((p + 24 - (u + 1 - 2)) % 4) (y + 1))
          else if u = 0 then true else if u ≤ 21 then T p (u - 1) 6 else b).toNat +
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (if y = 0 then 1 else y - 1)
          else B p ((p + 24 - (u + 1 - 2)) % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if u ≤ 20 then T ((p + 1) % 4) u y else B ((p + 1) % 4) (((p + 1) % 4 + 24 - u) % 4) y))
    (t : ℕ) (ht : 104 ≤ t)
    (hb : ∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y)
    (hT : ∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y)
    (u y : ℕ) (hu : u ≤ 22) (hy : y ≤ 5) :
    cell 541 (t + 1) ((t + 1 - u : ℕ) : ℤ) (y : ℤ) =
      (if u ≤ 20 then T ((t + 1) % 4) u y else B ((t + 1) % 4) ((t + 1 - u) % 4) y) := by
  have e3 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have e4 : (t + 1 - u) % 4 = ((t % 4 + 1) % 4 + 24 - u) % 4 := by omega
  have hX : t + 1 - u ≠ 0 := by omega
  have hval : ∀ k r : ℕ, r ≤ 5 → k ≤ 24 → cell 541 t ((t + 2 - k : ℕ) : ℤ) (r : ℤ) =
      (if k < 2 then true else if k - 2 ≤ 20 then T (t % 4) (k - 2) r
        else B (t % 4) ((t % 4 + 24 - (k - 2)) % 4) r) := by
    intro k r hr hk
    by_cases h2 : k < 2
    · rw [if_pos h2]
      exact bg_nat t _ r (by omega) (by omega)
    · rw [if_neg h2]
      by_cases h20 : k - 2 ≤ 20
      · rw [if_pos h20]
        have := hT (k - 2) r (by omega) (fun _ => h20) (by intro h; omega)
        rwa [show t - (k - 2) = t + 2 - k by omega] at this
      · rw [if_neg h20]
        have := hb (t + 2 - k) r hr (by omega) (by omega)
        rwa [show (t + 2 - k) % 4 = (t % 4 + 24 - (k - 2)) % 4 by omega] at this
  have hself := hval (u + 1) y hy (by omega)
  rw [show t + 2 - (u + 1) = t + 1 - u by omega] at hself
  have heast := hval u y hy (by omega)
  rw [show t + 2 - u = t + 1 - u + 1 by omega] at heast
  have hwest : cell 541 t ((t + 1 - u - 1 : ℕ) : ℤ) (y : ℤ) =
      (if u ≤ 20 then T (t % 4) u y else B (t % 4) ((t % 4 + 24 - u) % 4) y) := by
    have := hval (u + 2) y hy (by omega)
    rw [show t + 2 - (u + 2) = t + 1 - u - 1 by omega, if_neg (by omega),
      show u + 2 - 2 = u by omega] at this
    exact this
  have hsouth := hval (u + 1) (if y = 0 then 1 else y - 1) (by split_ifs <;> omega) (by omega)
  rw [show t + 2 - (u + 1) = t + 1 - u by omega] at hsouth
  have hup : cell 541 t ((t + 1 - u : ℕ) : ℤ) ((y + 1 : ℕ) : ℤ) =
      (if y < 5 then (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T (t % 4) (u + 1 - 2) (y + 1)
            else B (t % 4) ((t % 4 + 24 - (u + 1 - 2)) % 4) (y + 1))
          else if u = 0 then true else if u ≤ 21 then T (t % 4) (u - 1) 6
          else cell 541 t ((t + 1 - u : ℕ) : ℤ) ((y + 1 : ℕ) : ℤ)) := by
    by_cases h5 : y < 5
    · rw [if_pos h5]
      have := hval (u + 1) (y + 1) (by omega) (by omega)
      rwa [show t + 2 - (u + 1) = t + 1 - u by omega] at this
    · have hy5 : y = 5 := by omega
      subst hy5
      rw [if_neg h5]
      by_cases hu0 : u = 0
      · rw [if_pos hu0]
        exact bg_nat t _ _ (by omega) (by omega)
      · rw [if_neg hu0]
        by_cases h21 : u ≤ 21
        · rw [if_pos h21]
          have := hT (u - 1) 6 (by norm_num) (by intro h; omega) (by intro h; omega)
          rwa [show t - (u - 1) = t + 1 - u by omega] at this
        · rw [if_neg h21]
  have F := FT (t % 4) u y (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
    (cell 541 t ((t + 1 - u : ℕ) : ℤ) ((y + 1 : ℕ) : ℤ))
  rw [succ_nat, if_neg hX, hself, heast, hwest, hsouth]
  nth_rewrite 1 [hup]
  rw [e3, e4, ← F]


lemma inv_step (C B T : ℕ → ℕ → ℕ → Bool)
    (FB : ∀ p r y : ℕ, p < 4 → r < 4 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((B p r y).toNat + 2 * ((B p ((r + 1) % 4) y).toNat + (B p ((r + 3) % 4) y).toNat +
        (if y < 5 then B p r (y + 1) else b).toNat + (B p r (if y = 0 then 1 else y - 1)).toNat))
      = B ((p + 1) % 4) r y)
    (FC : ∀ p x y : ℕ, p < 4 → x < 13 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((if x < 12 then C p x y else B p (x % 4) y).toNat + 2 * (
        (if x + 1 < 12 then C p (x + 1) y else B p ((x + 1) % 4) y).toNat +
        (C p (if x = 0 then 1 else x - 1) y).toNat +
        (if y < 5 then (if x < 12 then C p x (y + 1) else B p (x % 4) (y + 1))
          else if x ≤ 5 then C p 6 x else if x = 10 then decide (p % 2 = 0)
          else if x = 11 then decide (p % 2 = 1) else b).toNat +
        (if x < 12 then C p x (if y = 0 then 1 else y - 1) else B p (x % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if x < 12 then C ((p + 1) % 4) x y else B ((p + 1) % 4) (x % 4) y))
    (FT : ∀ p u y : ℕ, p < 4 → u < 23 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 (
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) y
          else B p ((p + 24 - (u + 1 - 2)) % 4) y).toNat + 2 * (
        (if u < 2 then true else if u - 2 ≤ 20 then T p (u - 2) y else B p ((p + 24 - (u - 2)) % 4) y).toNat +
        (if u ≤ 20 then T p u y else B p ((p + 24 - u) % 4) y).toNat +
        (if y < 5 then (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (y + 1)
            else B p ((p + 24 - (u + 1 - 2)) % 4) (y + 1))
          else if u = 0 then true else if u ≤ 21 then T p (u - 1) 6 else b).toNat +
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (if y = 0 then 1 else y - 1)
          else B p ((p + 24 - (u + 1 - 2)) % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if u ≤ 20 then T ((p + 1) % 4) u y else B ((p + 1) % 4) (((p + 1) % 4 + 24 - u) % 4) y))
    (FQ : ∀ p u y : ℕ, p < 4 → 6 ≤ y → y ≤ 13 → u + y ≤ 26 →
      Nat.testBit 541 (
        (if u + 1 < 2 then true else T p (u + 1 - 2) y).toNat + 2 * (
        (if u < 2 then true else T p (u - 2) y).toNat +
        (T p u y).toNat +
        (if y = 13 then true else if u + 1 < 2 then true else T p (u + 1 - 2) (y + 1)).toNat +
        (if u + 1 < 2 then true else T p (u + 1 - 2) (y - 1)).toNat))
      = T ((p + 1) % 4) u y)
    (t : ℕ) (ht : 104 ≤ t)
    (hA : cell 541 t 10 6 = decide (t % 2 = 0)) (hB : cell 541 t 11 6 = decide (t % 2 = 1))
    (h : ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 t (x : ℤ) (y : ℤ) = C (t % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y))) :
    ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 (t + 1) (x : ℤ) (y : ℤ) = C ((t + 1) % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ (t + 1) → cell 541 (t + 1) (x : ℤ) (y : ℤ) = B ((t + 1) % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 (t + 1) (((t + 1) - u : ℕ) : ℤ) (y : ℤ) = T ((t + 1) % 4) u y)) := by
  obtain ⟨hc, hb, hT⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy hx
    have := step_core C B FC t ht hc hb hA hB x y hy (by omega)
    rwa [if_pos (by omega)] at this
  · intro x y hy hx hxt
    by_cases h12 : x = 12
    · have := step_core C B FC t ht hc hb hA hB x y hy (by omega)
      rwa [if_neg (by omega)] at this
    · by_cases hfar : x + 22 ≤ t
      · exact step_bulk B FB t hb x y hy (by omega) hfar
      · have := step_tip B T FT t ht hb hT (t + 1 - x) y (by omega) hy
        rwa [show t + 1 - (t + 1 - x) = x by omega, if_neg (by omega)] at this
  · intro u y hy13 h5 h6
    by_cases hy : y ≤ 5
    · have := step_tip B T FT t ht hb hT u y (by have := h5 hy; omega) hy
      rwa [if_pos (h5 hy)] at this
    · exact step_tri T FQ t ht hT u y (by omega) hy13 (h6 (by omega))

lemma inv_all (C B T : ℕ → ℕ → ℕ → Bool)
    (FB : ∀ p r y : ℕ, p < 4 → r < 4 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((B p r y).toNat + 2 * ((B p ((r + 1) % 4) y).toNat + (B p ((r + 3) % 4) y).toNat +
        (if y < 5 then B p r (y + 1) else b).toNat + (B p r (if y = 0 then 1 else y - 1)).toNat))
      = B ((p + 1) % 4) r y)
    (FC : ∀ p x y : ℕ, p < 4 → x < 13 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((if x < 12 then C p x y else B p (x % 4) y).toNat + 2 * (
        (if x + 1 < 12 then C p (x + 1) y else B p ((x + 1) % 4) y).toNat +
        (C p (if x = 0 then 1 else x - 1) y).toNat +
        (if y < 5 then (if x < 12 then C p x (y + 1) else B p (x % 4) (y + 1))
          else if x ≤ 5 then C p 6 x else if x = 10 then decide (p % 2 = 0)
          else if x = 11 then decide (p % 2 = 1) else b).toNat +
        (if x < 12 then C p x (if y = 0 then 1 else y - 1) else B p (x % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if x < 12 then C ((p + 1) % 4) x y else B ((p + 1) % 4) (x % 4) y))
    (FT : ∀ p u y : ℕ, p < 4 → u < 23 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 (
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) y
          else B p ((p + 24 - (u + 1 - 2)) % 4) y).toNat + 2 * (
        (if u < 2 then true else if u - 2 ≤ 20 then T p (u - 2) y else B p ((p + 24 - (u - 2)) % 4) y).toNat +
        (if u ≤ 20 then T p u y else B p ((p + 24 - u) % 4) y).toNat +
        (if y < 5 then (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (y + 1)
            else B p ((p + 24 - (u + 1 - 2)) % 4) (y + 1))
          else if u = 0 then true else if u ≤ 21 then T p (u - 1) 6 else b).toNat +
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (if y = 0 then 1 else y - 1)
          else B p ((p + 24 - (u + 1 - 2)) % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if u ≤ 20 then T ((p + 1) % 4) u y else B ((p + 1) % 4) (((p + 1) % 4 + 24 - u) % 4) y))
    (FQ : ∀ p u y : ℕ, p < 4 → 6 ≤ y → y ≤ 13 → u + y ≤ 26 →
      Nat.testBit 541 (
        (if u + 1 < 2 then true else T p (u + 1 - 2) y).toNat + 2 * (
        (if u < 2 then true else T p (u - 2) y).toNat +
        (T p u y).toNat +
        (if y = 13 then true else if u + 1 < 2 then true else T p (u + 1 - 2) (y + 1)).toNat +
        (if u + 1 < 2 then true else T p (u + 1 - 2) (y - 1)).toNat))
      = T ((p + 1) % 4) u y)
    (h1 : ∀ t : ℕ, 104 ≤ t →
      cell 541 t 10 6 = decide (t % 2 = 0) ∧ cell 541 t 11 6 = decide (t % 2 = 1))
    (h0 : ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 104 (x : ℤ) (y : ℤ) = C (104 % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ 104 → cell 541 104 (x : ℤ) (y : ℤ) = B (104 % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 104 ((104 - u : ℕ) : ℤ) (y : ℤ) = T (104 % 4) u y)))
    (t : ℕ) (ht : 104 ≤ t) :
    ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 t (x : ℤ) (y : ℤ) = C (t % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y)) := by
  induction t, ht using Nat.le_induction with
  | base => exact h0
  | succ n hn ih => exact inv_step C B T FB FC FT FQ n hn (h1 n hn).1 (h1 n hn).2 ih

lemma axis_right (C B T : ℕ → ℕ → ℕ → Bool)
    (glue : ∀ p : ℕ, p < 4 → C p 10 0 = B p 2 0 ∧ C p 11 0 = B p 3 0)
    (t : ℕ) (ht : 104 ≤ t)
    (h : ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 t (x : ℤ) (y : ℤ) = C (t % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ t → cell 541 t (x : ℤ) (y : ℤ) = B (t % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 t ((t - u : ℕ) : ℤ) (y : ℤ) = T (t % 4) u y)))
    (h' : ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 (t + 4) (x : ℤ) (y : ℤ) = C ((t + 4) % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ (t + 4) → cell 541 (t + 4) (x : ℤ) (y : ℤ) = B ((t + 4) % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 (t + 4) (((t + 4) - u : ℕ) : ℤ) (y : ℤ) = T ((t + 4) % 4) u y))) :
    (∀ j : ℕ, j < 14 → cell 541 (t + 4) (j : ℤ) 0 = cell 541 t (j : ℤ) 0) ∧
    (∀ j : ℕ, 14 ≤ j → j ≤ t + 4 →
      cell 541 (t + 4) (j : ℤ) 0 = cell 541 t ((j - 4 : ℕ) : ℤ) 0) := by
  obtain ⟨hc, hb, hT⟩ := h
  obtain ⟨hc', hb', hT'⟩ := h'
  have e : (t + 4) % 4 = t % 4 := by omega
  rw [e] at hc' hb' hT'
  have hc0 := fun x hx => hc x 0 (by norm_num) hx
  have hb0 := fun x h1 h2 => hb x 0 (by norm_num) h1 h2
  have hc0' := fun x hx => hc' x 0 (by norm_num) hx
  have hb0' := fun x h1 h2 => hb' x 0 (by norm_num) h1 h2
  have hT0 := fun u hu => hT u 0 (by norm_num) (fun _ => hu) (by intro h; omega)
  have hT0' := fun u hu => hT' u 0 (by norm_num) (fun _ => hu) (by intro h; omega)
  simp only [Nat.cast_zero] at hc0 hb0 hc0' hb0' hT0 hT0'
  have hg := glue (t % 4) (Nat.mod_lt _ (by norm_num))
  refine ⟨fun j hj => ?_, fun j hj hjt => ?_⟩
  · by_cases h12 : j ≤ 11
    · rw [hc0' j h12, hc0 j h12]
    · rw [hb0' j (by omega) (by omega), hb0 j (by omega) (by omega)]
  · by_cases hbulk : j + 21 ≤ t + 4
    · rw [hb0' j (by omega) hbulk]
      by_cases h15 : j ≤ 15
      · rw [hc0 (j - 4) (by omega)]
        have hj : j = 14 ∨ j = 15 := by omega
        rcases hj with rfl | rfl
        · exact hg.1.symm
        · exact hg.2.symm
      · rw [hb0 (j - 4) (by omega) (by omega), show (j - 4) % 4 = j % 4 by omega]
    · have a := hT0' (t + 4 - j) (by omega)
      have b := hT0 (t + 4 - j) (by omega)
      rw [show t + 4 - (t + 4 - j) = j by omega] at a
      rw [show t - (t + 4 - j) = j - 4 by omega] at b
      rw [a, b]

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a282986_R1.H1 := by
  intro h1 h2
  obtain ⟨hsmall, hc0, hb0, hT0⟩ := h2
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ → ℕ → Bool, C = (fun p x y => Nat.testBit 38670320681349892004762190609873926347521366966156266901396490554489933392218142495763787350370236596091086311282380 (x + 16 * (y + 6 * p))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ → ℕ → Bool, B = (fun p r y => Nat.testBit 74295188225020415089080004725 (r + 4 * (y + 6 * p))) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → Bool, T = (fun p u y => Nat.testBit 178396057115178988571422695724553743351033940539859320677422809407704288917455604985798131175593892268774949768517278614741524962296289169095180166615231271685914862345324778813140367985885688945799567000244046507964279515926257943611623433026761887529047423901318588611211137224710295035789382378867164180548233370047734424720469013133082594494476051403448216613073284710053478192524841714074790222281308459734892337693093356871783731461538900677073245048336718296218632262117380059203863694990240107672345358806128768205132454729727874153 (u + 32 * (y + 14 * p))) := ⟨_, rfl⟩
  have FB : ∀ p r y : ℕ, p < 4 → r < 4 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((B p r y).toNat + 2 * ((B p ((r + 1) % 4) y).toNat + (B p ((r + 3) % 4) y).toNat +
        (if y < 5 then B p r (y + 1) else b).toNat + (B p r (if y = 0 then 1 else y - 1)).toNat))
      = B ((p + 1) % 4) r y := by
    subst hB
    intro p r y hp hr hy
    revert y
    revert r
    revert p
    decide +kernel
  have FC : ∀ p x y : ℕ, p < 4 → x < 13 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 ((if x < 12 then C p x y else B p (x % 4) y).toNat + 2 * (
        (if x + 1 < 12 then C p (x + 1) y else B p ((x + 1) % 4) y).toNat +
        (C p (if x = 0 then 1 else x - 1) y).toNat +
        (if y < 5 then (if x < 12 then C p x (y + 1) else B p (x % 4) (y + 1))
          else if x ≤ 5 then C p 6 x else if x = 10 then decide (p % 2 = 0)
          else if x = 11 then decide (p % 2 = 1) else b).toNat +
        (if x < 12 then C p x (if y = 0 then 1 else y - 1) else B p (x % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if x < 12 then C ((p + 1) % 4) x y else B ((p + 1) % 4) (x % 4) y) := by
    subst hC hB
    intro p x y hp hx hy
    revert y
    revert x
    revert p
    decide +kernel
  have FT : ∀ p u y : ℕ, p < 4 → u < 23 → y < 6 → ∀ b : Bool,
      Nat.testBit 541 (
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) y
          else B p ((p + 24 - (u + 1 - 2)) % 4) y).toNat + 2 * (
        (if u < 2 then true else if u - 2 ≤ 20 then T p (u - 2) y else B p ((p + 24 - (u - 2)) % 4) y).toNat +
        (if u ≤ 20 then T p u y else B p ((p + 24 - u) % 4) y).toNat +
        (if y < 5 then (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (y + 1)
            else B p ((p + 24 - (u + 1 - 2)) % 4) (y + 1))
          else if u = 0 then true else if u ≤ 21 then T p (u - 1) 6 else b).toNat +
        (if u + 1 < 2 then true else if u + 1 - 2 ≤ 20 then T p (u + 1 - 2) (if y = 0 then 1 else y - 1)
          else B p ((p + 24 - (u + 1 - 2)) % 4) (if y = 0 then 1 else y - 1)).toNat))
      = (if u ≤ 20 then T ((p + 1) % 4) u y else B ((p + 1) % 4) (((p + 1) % 4 + 24 - u) % 4) y) := by
    subst hB hT
    intro p u y hp hu hy
    revert y
    revert u
    revert p
    decide +kernel
  have FQ : ∀ p u y : ℕ, p < 4 → 6 ≤ y → y ≤ 13 → u + y ≤ 26 →
      Nat.testBit 541 (
        (if u + 1 < 2 then true else T p (u + 1 - 2) y).toNat + 2 * (
        (if u < 2 then true else T p (u - 2) y).toNat +
        (T p u y).toNat +
        (if y = 13 then true else if u + 1 < 2 then true else T p (u + 1 - 2) (y + 1)).toNat +
        (if u + 1 < 2 then true else T p (u + 1 - 2) (y - 1)).toNat))
      = T ((p + 1) % 4) u y := by
    intro p u y hp h6 h13 huy
    have hu : u < 27 := by omega
    have hy : y < 14 := by omega
    have key : ∀ p : ℕ, p < 4 → ∀ y : ℕ, y < 14 → ∀ u : ℕ, u < 27 → (6 ≤ y ∧ u + y ≤ 26) →
        Nat.testBit 541 (
          (if u + 1 < 2 then true else T p (u + 1 - 2) y).toNat + 2 * (
          (if u < 2 then true else T p (u - 2) y).toNat +
          (T p u y).toNat +
          (if y = 13 then true else if u + 1 < 2 then true else T p (u + 1 - 2) (y + 1)).toNat +
          (if u + 1 < 2 then true else T p (u + 1 - 2) (y - 1)).toNat))
        = T ((p + 1) % 4) u y := by
      subst hT
      beta_reduce
      decide +kernel
    exact key p hp y hy u hu ⟨h6, huy⟩
  have glue : ∀ p : ℕ, p < 4 → C p 10 0 = B p 2 0 ∧ C p 11 0 = B p 3 0 := by
    subst hC hB
    decide +kernel
  have base : ((∀ x y : ℕ, y ≤ 5 → x ≤ 11 → cell 541 104 (x : ℤ) (y : ℤ) = C (104 % 4) x y) ∧
    (∀ x y : ℕ, y ≤ 5 → 12 ≤ x → x + 21 ≤ 104 → cell 541 104 (x : ℤ) (y : ℤ) = B (104 % 4) (x % 4) y) ∧
    (∀ u y : ℕ, y ≤ 13 → (y ≤ 5 → u ≤ 20) → (6 ≤ y → u + y ≤ 26) →
      cell 541 104 ((104 - u : ℕ) : ℤ) (y : ℤ) = T (104 % 4) u y)) := by
    subst hC hB hT
    exact ⟨fun x y hy hx => hc0 x y hy hx, fun x y hy hx hxt => hb0 x y hy hx (by omega),
      fun u y hy h5 h6 => hT0 u y hy h5 h6⟩
  have key := inv_all C B T FB FC FT FQ h1 base
  intro t ht
  by_cases hlt : t < 104
  · exact hsmall t ht hlt
  · obtain ⟨a1, a2⟩ := axis_right C B T glue t (by omega) (key t (by omega)) (key (t + 4) (by omega))
    refine ⟨fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [cell_neg_fst, cell_neg_fst]
      exact a1 j hj
    · rw [cell_neg_fst, cell_neg_fst]
      exact a2 j hj hj'

end OMA.R_oeis_a282986_R1_H1_R1
