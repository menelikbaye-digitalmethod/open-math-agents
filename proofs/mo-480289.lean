import OMAStatements.S_mo_480289

-- Disproof of mo-480289: counterexample at n = 7 (14 binary strings of length 28)
-- constructed from a non-halvable 2-(13, 6, 5) block design with 26 blocks.

namespace OMA.Disproof_mo_480289

private def blocks (c : Fin 26) : Nat :=
  match c.val with
  | 0 => 374
  | 1 => 881
  | 2 => 937
  | 3 => 1198
  | 4 => 1237
  | 5 => 1563
  | 6 => 1820
  | 7 => 2095
  | 8 => 2229
  | 9 => 2458
  | 10 => 3010
  | 11 => 3401
  | 12 => 3682
  | 13 => 3780
  | 14 => 4307
  | 15 => 4430
  | 16 => 4685
  | 17 => 5028
  | 18 => 5352
  | 19 => 5507
  | 20 => 5682
  | 21 => 6264
  | 22 => 6663
  | 23 => 6808
  | 24 => 7444
  | _ => 7457

private def inc (p : Fin 13) (c : Fin 26) : Bool :=
  (blocks c).testBit p.val

private def vec (i : Fin 14) (t : Fin 28) : Bool :=
  if h0 : i.val = 0 then false
  else if h2 : t.val < 2 then false
  else !(inc ⟨i.val - 1, by omega⟩ ⟨t.val - 2, by omega⟩)

private lemma vec_dist_le : ∀ i j : Fin 14, hammingDist (vec i) (vec j) ≤ 14 := by
  decide

private lemma col_sum_eq : ∀ (c : Fin 26) (b : Bool),
    (∑ i : Fin 14, if b ≠ vec i ⟨c.val + 2, by omega⟩ then (1 : Nat) else 0) = 7 := by
  decide

private lemma row_deg_eq : ∀ p : Fin 13, (∑ c : Fin 26, (inc p c).toNat) = 12 := by
  decide

private lemma bool_ne_add_two_and (a b : Bool) :
    (if a ≠ b then (1 : Nat) else 0) + 2 * (a && b).toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> rfl

private lemma bool_ne_not_right (a b : Bool) :
    (if a ≠ (!b) then (1 : Nat) else 0) = if (!a) ≠ b then (1 : Nat) else 0 := by
  cases a <;> cases b <;> rfl

private lemma sum_fin28 (f : Fin 28 → Nat) :
    (∑ t : Fin 28, f t) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ c : Fin 26, f ⟨c.val + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : (∑ c : Fin 26, f c.succ.succ) = ∑ c : Fin 26, f ⟨c.val + 2, by omega⟩ := by
    refine Finset.sum_congr rfl fun c _ => rfl
  change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + ∑ c : Fin 26, f c.succ.succ) = _
  rw [h, Nat.add_assoc]

private lemma hamming_eq_sum (f g : Fin 28 → Bool) :
    hammingDist f g = ∑ t : Fin 28, if f t ≠ g t then (1 : Nat) else 0 := by
  rw [hammingDist, Finset.card_filter]

private lemma center_implies_halving (s : Fin 28 → Bool)
    (hs : ∀ i : Fin 14, hammingDist s (vec i) ≤ 13) :
    let y : Fin 26 → Bool := fun c => !(s ⟨c.val + 2, by omega⟩)
    (∑ c : Fin 26, (y c).toNat) = 13 ∧
      ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6 := by
  intro y
  have hle_sum : (∑ i : Fin 14, hammingDist s (vec i)) ≤ 182 := by
    calc (∑ i : Fin 14, hammingDist s (vec i))
        ≤ ∑ _i : Fin 14, 13 := Finset.sum_le_sum fun i _ => hs i
      _ = 182 := by decide
  have hsum_eq : (∑ i : Fin 14, hammingDist s (vec i)) =
      (if s ⟨0, by omega⟩ then 14 else 0) + (if s ⟨1, by omega⟩ then 14 else 0) + 182 := by
    have h1 : (∑ i : Fin 14, hammingDist s (vec i)) =
        ∑ i : Fin 14, ((if s ⟨0, by omega⟩ ≠ vec i ⟨0, by omega⟩ then (1 : Nat) else 0) +
          (if s ⟨1, by omega⟩ ≠ vec i ⟨1, by omega⟩ then (1 : Nat) else 0) +
          ∑ c : Fin 26, if s ⟨c.val + 2, by omega⟩ ≠ vec i ⟨c.val + 2, by omega⟩ then (1 : Nat) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hamming_eq_sum, sum_fin28]
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hc0 : (∑ i : Fin 14, if s ⟨0, by omega⟩ ≠ vec i ⟨0, by omega⟩ then (1 : Nat) else 0) =
        if s ⟨0, by omega⟩ then 14 else 0 := by
      have hvec0 : ∀ i : Fin 14, vec i ⟨0, by omega⟩ = false := fun i => by simp [vec]
      simp only [hvec0]
      cases s ⟨0, by omega⟩ <;> decide
    have hc1 : (∑ i : Fin 14, if s ⟨1, by omega⟩ ≠ vec i ⟨1, by omega⟩ then (1 : Nat) else 0) =
        if s ⟨1, by omega⟩ then 14 else 0 := by
      have hvec1 : ∀ i : Fin 14, vec i ⟨1, by omega⟩ = false := fun i => by simp [vec]
      simp only [hvec1]
      cases s ⟨1, by omega⟩ <;> decide
    have hc2 : (∑ c : Fin 26, ∑ i : Fin 14,
        if s ⟨c.val + 2, by omega⟩ ≠ vec i ⟨c.val + 2, by omega⟩ then (1 : Nat) else 0) = 182 := by
      simp only [col_sum_eq]
      decide
    rw [hc0, hc1, hc2]
  have hs0 : s ⟨0, by omega⟩ = false := by
    cases h : s ⟨0, by omega⟩
    · rfl
    · rw [h] at hsum_eq; simp at hsum_eq; omega
  have hs1 : s ⟨1, by omega⟩ = false := by
    cases h : s ⟨1, by omega⟩
    · rfl
    · rw [h] at hsum_eq; simp at hsum_eq; omega
  have hsum182 : (∑ i : Fin 14, hammingDist s (vec i)) = ∑ _i : Fin 14, 13 := by
    rw [hsum_eq, hs0, hs1]; decide
  have heq13 : ∀ i : Fin 14, hammingDist s (vec i) = 13 := by
    have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => hs i)).mp hsum182
    exact fun i => hall i (Finset.mem_univ i)
  have hwt : (∑ c : Fin 26, (y c).toNat) = 13 := by
    have h0 := heq13 ⟨0, by omega⟩
    rw [hamming_eq_sum, sum_fin28] at h0
    have hv0 : ∀ t : Fin 28, vec ⟨0, by omega⟩ t = false := fun t => by simp [vec]
    simp only [hv0, hs0, hs1] at h0
    have hz : (if (false : Bool) ≠ false then (1 : Nat) else 0) = 0 := rfl
    simp only [hz, Nat.zero_add] at h0
    have hcomp : (∑ c : Fin 26, if s ⟨c.val + 2, by omega⟩ ≠ false then (1 : Nat) else 0) +
        (∑ c : Fin 26, (y c).toNat) = 26 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ c : Fin 26,
          (if s ⟨c.val + 2, by omega⟩ ≠ false then (1 : Nat) else 0) + (y c).toNat = 1 := by
        intro c
        have hb : ∀ b : Bool, (if b ≠ false then (1 : Nat) else 0) + (!b).toNat = 1 := by decide
        exact hb (s ⟨c.val + 2, by omega⟩)
      simp only [hpt]; decide
    omega
  refine ⟨hwt, fun p => ?_⟩
  have hp := heq13 p.succ
  rw [hamming_eq_sum, sum_fin28] at hp
  have hvp0 : vec p.succ ⟨0, by omega⟩ = false := by simp [vec]
  have hvp1 : vec p.succ ⟨1, by omega⟩ = false := by simp [vec]
  simp only [hvp0, hvp1, hs0, hs1] at hp
  have hz : (if (false : Bool) ≠ false then (1 : Nat) else 0) = 0 := rfl
  simp only [hz, Nat.zero_add] at hp
  have hne_eq : (∑ c : Fin 26, if s ⟨c.val + 2, by omega⟩ ≠ vec p.succ ⟨c.val + 2, by omega⟩ then (1 : Nat) else 0) =
      ∑ c : Fin 26, if y c ≠ inc p c then (1 : Nat) else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hvp : vec p.succ ⟨c.val + 2, by omega⟩ = !(inc p c) := by simp [vec]
    rw [hvp]
    exact bool_ne_not_right (s ⟨c.val + 2, by omega⟩) (inc p c)
  rw [hne_eq] at hp
  have hid : (∑ c : Fin 26, if y c ≠ inc p c then (1 : Nat) else 0) +
      2 * (∑ c : Fin 26, (y c && inc p c).toNat) =
      (∑ c : Fin 26, (y c).toNat) + (∑ c : Fin 26, (inc p c).toNat) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => bool_ne_add_two_and (y c) (inc p c)
  rw [hp, hwt, row_deg_eq p] at hid
  omega

private lemma halving_not (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6) :
    (∑ c : Fin 26, (!(y c)).toNat) = 13 ∧
      ∀ p : Fin 13, (∑ c : Fin 26, (!(y c) && inc p c).toNat) = 6 := by
  constructor
  · have hadd : (∑ c : Fin 26, (y c).toNat) + (∑ c : Fin 26, (!(y c)).toNat) = 26 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ c : Fin 26, (y c).toNat + (!(y c)).toNat = 1 := fun c => by cases y c <;> rfl
      simp only [hpt]; decide
    omega
  · intro p
    have hadd : (∑ c : Fin 26, (y c && inc p c).toNat) +
        (∑ c : Fin 26, (!(y c) && inc p c).toNat) = ∑ c : Fin 26, (inc p c).toNat := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hb : ∀ a b : Bool, (a && b).toNat + (!a && b).toNat = b.toNat := by decide
      exact hb (y c) (inc p c)
    have := hrow p
    have := row_deg_eq p
    omega

private def eqMask (e : Fin 14) (c : Fin 26) : Bool :=
  if h : e.val < 13 then inc ⟨e.val, h⟩ c else true

private def eqRhs (e : Fin 14) : Bool :=
  decide (e.val = 13)

private lemma eq_parity (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (e : Fin 14) :
    (∑ c : Fin 26, (y c && eqMask e c).toNat) % 2 = (eqRhs e).toNat := by
  by_cases h : e.val < 13
  · have h1 : (∑ c : Fin 26, (y c && eqMask e c).toNat) = 6 := by
      have := hrow ⟨e.val, h⟩
      simpa [eqMask, h] using this
    have h2 : eqRhs e = false := by simp [eqRhs]; omega
    rw [h1, h2]; rfl
  · have he : e.val = 13 := by omega
    have h1 : (∑ c : Fin 26, (y c && eqMask e c).toNat) = 13 := by
      simpa [eqMask, h] using hwt
    have h2 : eqRhs e = true := by simp [eqRhs, he]
    rw [h1, h2]; rfl

private lemma sum_mod_congr {α : Type*} (s : Finset α) (f g : α → Nat)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

private lemma comb_parity (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (cmask : Nat) :
    (∑ c : Fin 26, (y c).toNat * ((∑ e : Fin 14, (cmask.testBit e.val && eqMask e c).toNat) % 2)) % 2 =
      (∑ e : Fin 14, (cmask.testBit e.val && eqRhs e).toNat) % 2 := by
  have hlhs : (∑ e : Fin 14, (cmask.testBit e.val).toNat * (∑ c : Fin 26, (y c && eqMask e c).toNat)) % 2 =
      (∑ e : Fin 14, (cmask.testBit e.val && eqRhs e).toNat) % 2 := by
    refine sum_mod_congr Finset.univ _ _ fun e _ => ?_
    rw [Nat.mul_mod, eq_parity y hwt hrow e]
    have hb : ∀ a b : Bool, (a.toNat % 2 * b.toNat) % 2 = (a && b).toNat % 2 := by decide
    exact hb (cmask.testBit e.val) (eqRhs e)
  have hswap : (∑ e : Fin 14, (cmask.testBit e.val).toNat * (∑ c : Fin 26, (y c && eqMask e c).toNat)) =
      ∑ c : Fin 26, (y c).toNat * (∑ e : Fin 14, (cmask.testBit e.val && eqMask e c).toNat) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    have hb : ∀ a b d : Bool, a.toNat * (b && d).toNat = b.toNat * (a && d).toNat := by decide
    exact hb (cmask.testBit e.val) (y c) (eqMask e c)
  rw [← hlhs, hswap]
  refine sum_mod_congr Finset.univ _ _ fun c _ => ?_
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def combMask (r : Fin 13) : Nat :=
  match r.val with
  | 0 => 9765
  | 1 => 4452
  | 2 => 13180
  | 3 => 9435
  | 4 => 4182
  | 5 => 743
  | 6 => 5544
  | 7 => 224
  | 8 => 8264
  | 9 => 4245
  | 10 => 110
  | 11 => 10156
  | _ => 4096

private def baseBit (r : Fin 13) : Bool :=
  match r.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => false
  | 11 => true
  | _ => false

private def rrefMask (r : Fin 13) : Nat :=
  match r.val with
  | 0 => 17566209
  | 1 => 61145602
  | 2 => 27000836
  | 3 => 55314952
  | 4 => 57739280
  | 5 => 18645024
  | 6 => 32803392
  | 7 => 43879040
  | 8 => 58689792
  | 9 => 30084096
  | 10 => 61673472
  | 11 => 6561792
  | _ => 67092480

private def sum14Aux (f : Fin 14 → Nat) : (k : Nat) → k ≤ 14 → Nat
  | 0, _ => 0
  | k + 1, hk => sum14Aux f k (by omega) + f ⟨k, by omega⟩

private lemma sum14_eq (f : Fin 14 → Nat) : (∑ e : Fin 14, f e) = sum14Aux f 14 (le_refl 14) := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add, sum14Aux]
  rfl

private lemma comb_eq_rref_fast : ∀ (r : Fin 13) (c : Fin 26),
    sum14Aux (fun e => ((combMask r).testBit e.val && eqMask e c).toNat) 14 (le_refl 14) % 2 =
      ((rrefMask r).testBit c.val).toNat := by
  decide

private lemma comb_eq_rref (r : Fin 13) (c : Fin 26) :
    (∑ e : Fin 14, ((combMask r).testBit e.val && eqMask e c).toNat) % 2 =
      ((rrefMask r).testBit c.val).toNat := by
  rw [sum14_eq]; exact comb_eq_rref_fast r c

private lemma comb_rhs_eq : ∀ r : Fin 13,
    (∑ e : Fin 14, ((combMask r).testBit e.val && eqRhs e).toNat) % 2 = (baseBit r).toNat := by
  decide

private lemma rref_parity (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (r : Fin 13) :
    (∑ c ∈ Finset.univ.filter (fun c : Fin 26 => (rrefMask r).testBit c.val), (y c).toNat) % 2 = (baseBit r).toNat := by
  have h := comb_parity y hwt hrow (combMask r)
  simp only [comb_eq_rref, comb_rhs_eq] at h
  rw [Finset.sum_filter]
  have heq : (∑ c : Fin 26, if (rrefMask r).testBit c.val then (y c).toNat else 0) =
      ∑ c : Fin 26, (y c).toNat * ((rrefMask r).testBit c.val).toNat := by
    refine Finset.sum_congr rfl fun c _ => ?_
    cases (rrefMask r).testBit c.val <;> simp
  rw [heq]; exact h

private def xorList (init : Bool) : List Bool → Bool
  | [] => init
  | b :: bs => xorList (xor init b) bs

private def sumList : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + sumList bs

private lemma sumList_mod_two (init : Bool) (l : List Bool) :
    (init.toNat + sumList l) % 2 = (xorList init l).toNat := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons b bs ih =>
    simp only [sumList, xorList]
    have h1 : (init.toNat + (b.toNat + sumList bs)) % 2 = ((xor init b).toNat + sumList bs) % 2 := by
      have hmod : (init.toNat + b.toNat) % 2 = (xor init b).toNat := by
        cases init <;> cases b <;> rfl
      omega
    rw [h1, ih]

private lemma piv_from_sumList (a c : Bool) (l : List Bool)
    (h : (a.toNat + sumList l) % 2 = c.toNat) : a = xorList c l := by
  have hf := sumList_mod_two false l
  have hc := sumList_mod_two c l
  simp only [Bool.toNat_false, Nat.zero_add] at hf
  have ha : a.toNat < 2 := by cases a <;> decide
  have hx : (xorList c l).toNat < 2 := by cases xorList c l <;> decide
  have hcn : c.toNat < 2 := by cases c <;> decide
  have hfn : (xorList false l).toNat < 2 := by cases xorList false l <;> decide
  have h3 : a.toNat = (xorList c l).toNat := by omega
  cases ha' : a <;> cases hx' : xorList c l <;> simp_all

private lemma sum_finset_to_sumList (y : Fin 26 → Bool) (l : List (Fin 26)) (hnd : l.Nodup) :
    (∑ c ∈ l.toFinset, (y c).toNat) = sumList (l.map y) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.toFinset_cons, List.map_cons, sumList]
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), ih hnd.2]

private def rrefList : Fin 13 → List (Fin 26)
  | 0 => [0, 9, 11, 18, 19, 24]
  | 1 => [1, 9, 16, 18, 21, 23, 24, 25]
  | 2 => [2, 18, 19, 20, 23, 24]
  | 3 => [3, 9, 11, 18, 19, 22, 24, 25]
  | 4 => [4, 11, 16, 20, 21, 22, 24, 25]
  | 5 => [5, 15, 18, 19, 20, 24]
  | 6 => [6, 9, 11, 15, 18, 20, 21, 22, 23, 24]
  | 7 => [7, 9, 11, 15, 16, 18, 19, 20, 23, 25]
  | 8 => [8, 11, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25]
  | 9 => [10, 11, 16, 17, 19, 22, 23, 24]
  | 10 => [12, 16, 18, 19, 21, 23, 24, 25]
  | 11 => [13, 18, 21, 22]
  | 12 => [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

private lemma rrefList_eq (p : Fin 13) :
    Finset.univ.filter (fun c : Fin 26 => (rrefMask p).testBit c.val) = (rrefList p).toFinset := by
  fin_cases p <;> decide

private lemma rrefList_nodup (p : Fin 13) : (rrefList p).Nodup := by
  fin_cases p <;> decide

private lemma piv_eq_0 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) :
    y (0 : Fin 26) = (xor (xor (xor (xor true (y (11 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (24 : Fin 26))) := by
  have h := rref_parity y hwt hrow (0 : Fin 13)
  rw [rrefList_eq (0 : Fin 13), sum_finset_to_sumList y (rrefList 0) (rrefList_nodup (0 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (0 : Fin 26)).toNat + sumList _) % 2 = (true).toNat at h
  have hres := piv_from_sumList (y (0 : Fin 26)) true _ h
  simpa [xorList, hf0] using hres

private lemma piv_eq_1 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) :
    y (1 : Fin 26) = (xor (xor (xor (xor (xor (xor false (y (16 : Fin 26))) (y (18 : Fin 26))) (y (21 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (1 : Fin 13)
  rw [rrefList_eq (1 : Fin 13), sum_finset_to_sumList y (rrefList 1) (rrefList_nodup (1 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (1 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (1 : Fin 26)) false _ h
  simpa [xorList, hf0] using hres

private lemma piv_eq_2 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (2 : Fin 26) = (xor (xor (xor (xor (xor true (y (18 : Fin 26))) (y (19 : Fin 26))) (y (20 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) := by
  have h := rref_parity y hwt hrow (2 : Fin 13)
  rw [rrefList_eq (2 : Fin 13), sum_finset_to_sumList y (rrefList 2) (rrefList_nodup (2 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (2 : Fin 26)).toNat + sumList _) % 2 = (true).toNat at h
  have hres := piv_from_sumList (y (2 : Fin 26)) true _ h
  simpa [xorList] using hres

private lemma piv_eq_3 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) :
    y (3 : Fin 26) = (xor (xor (xor (xor (xor (xor true (y (11 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (22 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (3 : Fin 13)
  rw [rrefList_eq (3 : Fin 13), sum_finset_to_sumList y (rrefList 3) (rrefList_nodup (3 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (3 : Fin 26)).toNat + sumList _) % 2 = (true).toNat at h
  have hres := piv_from_sumList (y (3 : Fin 26)) true _ h
  simpa [xorList, hf0] using hres

private lemma piv_eq_4 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (4 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor false (y (11 : Fin 26))) (y (16 : Fin 26))) (y (20 : Fin 26))) (y (21 : Fin 26))) (y (22 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (4 : Fin 13)
  rw [rrefList_eq (4 : Fin 13), sum_finset_to_sumList y (rrefList 4) (rrefList_nodup (4 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (4 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (4 : Fin 26)) false _ h
  simpa [xorList] using hres

private lemma piv_eq_5 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (5 : Fin 26) = (xor (xor (xor (xor (xor false (y (15 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (20 : Fin 26))) (y (24 : Fin 26))) := by
  have h := rref_parity y hwt hrow (5 : Fin 13)
  rw [rrefList_eq (5 : Fin 13), sum_finset_to_sumList y (rrefList 5) (rrefList_nodup (5 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (5 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (5 : Fin 26)) false _ h
  simpa [xorList] using hres

private lemma piv_eq_6 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) :
    y (6 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor (xor false (y (11 : Fin 26))) (y (15 : Fin 26))) (y (18 : Fin 26))) (y (20 : Fin 26))) (y (21 : Fin 26))) (y (22 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) := by
  have h := rref_parity y hwt hrow (6 : Fin 13)
  rw [rrefList_eq (6 : Fin 13), sum_finset_to_sumList y (rrefList 6) (rrefList_nodup (6 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (6 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (6 : Fin 26)) false _ h
  simpa [xorList, hf0] using hres

private lemma piv_eq_7 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) :
    y (7 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor (xor false (y (11 : Fin 26))) (y (15 : Fin 26))) (y (16 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (20 : Fin 26))) (y (23 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (7 : Fin 13)
  rw [rrefList_eq (7 : Fin 13), sum_finset_to_sumList y (rrefList 7) (rrefList_nodup (7 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (7 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (7 : Fin 26)) false _ h
  simpa [xorList, hf0] using hres

private lemma piv_eq_8 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (8 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor true (y (11 : Fin 26))) (y (15 : Fin 26))) (y (16 : Fin 26))) (y (17 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (20 : Fin 26))) (y (21 : Fin 26))) (y (22 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (8 : Fin 13)
  rw [rrefList_eq (8 : Fin 13), sum_finset_to_sumList y (rrefList 8) (rrefList_nodup (8 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (8 : Fin 26)).toNat + sumList _) % 2 = (true).toNat at h
  have hres := piv_from_sumList (y (8 : Fin 26)) true _ h
  simpa [xorList] using hres

private lemma piv_eq_9 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (10 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor false (y (11 : Fin 26))) (y (16 : Fin 26))) (y (17 : Fin 26))) (y (19 : Fin 26))) (y (22 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) := by
  have h := rref_parity y hwt hrow (9 : Fin 13)
  rw [rrefList_eq (9 : Fin 13), sum_finset_to_sumList y (rrefList 9) (rrefList_nodup (9 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (10 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (10 : Fin 26)) false _ h
  simpa [xorList] using hres

private lemma piv_eq_10 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (12 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor false (y (16 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (21 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (10 : Fin 13)
  rw [rrefList_eq (10 : Fin 13), sum_finset_to_sumList y (rrefList 10) (rrefList_nodup (10 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (12 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (12 : Fin 26)) false _ h
  simpa [xorList] using hres

private lemma piv_eq_11 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (13 : Fin 26) = (xor (xor (xor true (y (18 : Fin 26))) (y (21 : Fin 26))) (y (22 : Fin 26))) := by
  have h := rref_parity y hwt hrow (11 : Fin 13)
  rw [rrefList_eq (11 : Fin 13), sum_finset_to_sumList y (rrefList 11) (rrefList_nodup (11 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (13 : Fin 26)).toNat + sumList _) % 2 = (true).toNat at h
  have hres := piv_from_sumList (y (13 : Fin 26)) true _ h
  simpa [xorList] using hres

private lemma piv_eq_12 (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (_hf0 : y (9 : Fin 26) = false) :
    y (14 : Fin 26) = (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor false (y (15 : Fin 26))) (y (16 : Fin 26))) (y (17 : Fin 26))) (y (18 : Fin 26))) (y (19 : Fin 26))) (y (20 : Fin 26))) (y (21 : Fin 26))) (y (22 : Fin 26))) (y (23 : Fin 26))) (y (24 : Fin 26))) (y (25 : Fin 26))) := by
  have h := rref_parity y hwt hrow (12 : Fin 13)
  rw [rrefList_eq (12 : Fin 13), sum_finset_to_sumList y (rrefList 12) (rrefList_nodup (12 : Fin 13))] at h
  simp only [rrefList, List.map_cons, List.map_nil, baseBit] at h
  change ((y (14 : Fin 26)).toNat + sumList _) % 2 = (false).toNat at h
  have hres := piv_from_sumList (y (14 : Fin 26)) false _ h
  simpa [xorList] using hres

private def allList26 : List (Fin 26) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
private lemma allList26_eq : (Finset.univ : Finset (Fin 26)) = allList26.toFinset := by decide
private lemma allList26_nodup : allList26.Nodup := by decide
private def rowList : Fin 13 → List (Fin 26)
  | 0 => [1, 2, 4, 5, 7, 8, 11, 14, 16, 19, 22, 25]
  | 1 => [0, 3, 5, 7, 9, 10, 12, 14, 15, 19, 20, 22]
  | 2 => [0, 3, 4, 6, 7, 8, 13, 15, 16, 17, 22, 24]
  | 3 => [2, 3, 5, 6, 7, 9, 11, 15, 16, 18, 21, 23]
  | 4 => [0, 1, 4, 5, 6, 8, 9, 14, 20, 21, 23, 24]
  | 5 => [0, 1, 2, 3, 7, 8, 12, 17, 18, 20, 21, 25]
  | 6 => [0, 1, 4, 10, 11, 12, 13, 14, 15, 16, 18, 21]
  | 7 => [2, 3, 4, 8, 9, 10, 13, 14, 17, 18, 19, 23]
  | 8 => [0, 1, 2, 6, 9, 10, 11, 15, 17, 19, 24, 25]
  | 9 => [1, 2, 5, 6, 10, 12, 13, 16, 17, 20, 22, 23]
  | 10 => [3, 4, 5, 6, 11, 12, 13, 18, 19, 20, 24, 25]
  | 11 => [7, 8, 9, 10, 11, 12, 13, 21, 22, 23, 24, 25]
  | 12 => [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

private lemma rowList_eq (p : Fin 13) :
    Finset.univ.filter (fun c : Fin 26 => inc p c) = (rowList p).toFinset := by
  fin_cases p <;> decide

private lemma rowList_nodup (p : Fin 13) : (rowList p).Nodup := by
  fin_cases p <;> decide

private def chkLeaf (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  if (p0).toNat + (p1).toNat + (p2).toNat + (p3).toNat + (p4).toNat + (p5).toNat + (p6).toNat + (p7).toNat + (p8).toNat + (f0).toNat + (p9).toNat + (f1).toNat + (p10).toNat + (p11).toNat + (p12).toNat + (f2).toNat + (f3).toNat + (f4).toNat + (f5).toNat + (f6).toNat + (f7).toNat + (f8).toNat + (f9).toNat + (f10).toNat + (f11).toNat + (f12).toNat != 13 then true
  else if (p1).toNat + (p2).toNat + (p4).toNat + (p5).toNat + (p7).toNat + (p8).toNat + (f1).toNat + (p12).toNat + (f3).toNat + (f6).toNat + (f9).toNat + (f12).toNat != 6 then true
  else if (p0).toNat + (p3).toNat + (p5).toNat + (p7).toNat + (f0).toNat + (p9).toNat + (p10).toNat + (p12).toNat + (f2).toNat + (f6).toNat + (f7).toNat + (f9).toNat != 6 then true
  else if (p0).toNat + (p3).toNat + (p4).toNat + (p6).toNat + (p7).toNat + (p8).toNat + (p11).toNat + (f2).toNat + (f3).toNat + (f4).toNat + (f9).toNat + (f11).toNat != 6 then true
  else if (p2).toNat + (p3).toNat + (p5).toNat + (p6).toNat + (p7).toNat + (f0).toNat + (f1).toNat + (f2).toNat + (f3).toNat + (f5).toNat + (f8).toNat + (f10).toNat != 6 then true
  else if (p0).toNat + (p1).toNat + (p4).toNat + (p5).toNat + (p6).toNat + (p8).toNat + (f0).toNat + (p12).toNat + (f7).toNat + (f8).toNat + (f10).toNat + (f11).toNat != 6 then true
  else if (p0).toNat + (p1).toNat + (p2).toNat + (p3).toNat + (p7).toNat + (p8).toNat + (p10).toNat + (f4).toNat + (f5).toNat + (f7).toNat + (f8).toNat + (f12).toNat != 6 then true
  else if (p0).toNat + (p1).toNat + (p4).toNat + (p9).toNat + (f1).toNat + (p10).toNat + (p11).toNat + (p12).toNat + (f2).toNat + (f3).toNat + (f5).toNat + (f8).toNat != 6 then true
  else if (p2).toNat + (p3).toNat + (p4).toNat + (p8).toNat + (f0).toNat + (p9).toNat + (p11).toNat + (p12).toNat + (f4).toNat + (f5).toNat + (f6).toNat + (f10).toNat != 6 then true
  else if (p0).toNat + (p1).toNat + (p2).toNat + (p6).toNat + (f0).toNat + (p9).toNat + (f1).toNat + (f2).toNat + (f4).toNat + (f6).toNat + (f11).toNat + (f12).toNat != 6 then true
  else if (p1).toNat + (p2).toNat + (p5).toNat + (p6).toNat + (p9).toNat + (p10).toNat + (p11).toNat + (f3).toNat + (f4).toNat + (f7).toNat + (f9).toNat + (f10).toNat != 6 then true
  else if (p3).toNat + (p4).toNat + (p5).toNat + (p6).toNat + (f1).toNat + (p10).toNat + (p11).toNat + (f5).toNat + (f6).toNat + (f7).toNat + (f11).toNat + (f12).toNat != 6 then true
  else if (p7).toNat + (p8).toNat + (f0).toNat + (p9).toNat + (f1).toNat + (p10).toNat + (p11).toNat + (f8).toNat + (f9).toNat + (f10).toNat + (f11).toNat + (f12).toNat != 6 then true
  else false

private def chk12 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chkLeaf f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chkLeaf f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 true p0 (!p1) p2 (!p3) (!p4) p5 p6 (!p7) (!p8) p9 (!p10) p11 (!p12)
private def chk11 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk12 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk12 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 true (!p0) (!p1) (!p2) (!p3) (!p4) (!p5) (!p6) p7 (!p8) (!p9) (!p10) p11 (!p12)
private def chk10 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 true p0 (!p1) (!p2) p3 p4 p5 (!p6) (!p7) p8 (!p9) (!p10) p11 (!p12)
private def chk9 (f0 f1 f2 f3 f4 f5 f6 f7 f8 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk10 f0 f1 f2 f3 f4 f5 f6 f7 f8 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk10 f0 f1 f2 f3 f4 f5 f6 f7 f8 true p0 p1 p2 (!p3) (!p4) p5 (!p6) p7 (!p8) (!p9) p10 (!p11) (!p12)
private def chk8 (f0 f1 f2 f3 f4 f5 f6 f7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk9 f0 f1 f2 f3 f4 f5 f6 f7 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk9 f0 f1 f2 f3 f4 f5 f6 f7 true p0 (!p1) p2 p3 (!p4) p5 (!p6) p7 (!p8) p9 (!p10) (!p11) (!p12)
private def chk7 (f0 f1 f2 f3 f4 f5 f6 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk8 f0 f1 f2 f3 f4 f5 f6 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk8 f0 f1 f2 f3 f4 f5 f6 true p0 p1 (!p2) p3 (!p4) (!p5) (!p6) (!p7) (!p8) p9 p10 p11 (!p12)
private def chk6 (f0 f1 f2 f3 f4 f5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk7 f0 f1 f2 f3 f4 f5 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk7 f0 f1 f2 f3 f4 f5 true (!p0) p1 (!p2) (!p3) p4 (!p5) p6 (!p7) (!p8) (!p9) (!p10) p11 (!p12)
private def chk5 (f0 f1 f2 f3 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk6 f0 f1 f2 f3 f4 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk6 f0 f1 f2 f3 f4 true (!p0) (!p1) (!p2) (!p3) p4 (!p5) (!p6) (!p7) (!p8) p9 (!p10) (!p11) (!p12)
private def chk4 (f0 f1 f2 f3 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk5 f0 f1 f2 f3 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk5 f0 f1 f2 f3 true p0 p1 p2 p3 p4 p5 p6 p7 (!p8) (!p9) p10 p11 (!p12)
private def chk3 (f0 f1 f2 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk4 f0 f1 f2 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk4 f0 f1 f2 true p0 (!p1) p2 p3 (!p4) p5 p6 (!p7) (!p8) (!p9) (!p10) p11 (!p12)
private def chk2 (f0 f1 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk3 f0 f1 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk3 f0 f1 true p0 p1 p2 p3 p4 (!p5) (!p6) (!p7) (!p8) p9 p10 p11 (!p12)
private def chk1 (f0 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) : Bool :=
  chk2 f0 false p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 && chk2 f0 true (!p0) p1 p2 (!p3) (!p4) p5 (!p6) (!p7) (!p8) (!p9) p10 p11 p12

private lemma chk1_sound (f0 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk1 f0 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f1 : Bool) :
    chk2 f0 f1 (xor p0 f1) p1 p2 (xor p3 f1) (xor p4 f1) p5 (xor p6 f1) (xor p7 f1) (xor p8 f1) (xor p9 f1) p10 p11 p12 = true := by
  cases f1 <;> simp_all [chk1]
private lemma chk2_sound (f0 f1 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk2 f0 f1 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f2 : Bool) :
    chk3 f0 f1 f2 p0 p1 p2 p3 p4 (xor p5 f2) (xor p6 f2) (xor p7 f2) (xor p8 f2) p9 p10 p11 (xor p12 f2) = true := by
  cases f2 <;> simp_all [chk2]
private lemma chk3_sound (f0 f1 f2 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk3 f0 f1 f2 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f3 : Bool) :
    chk4 f0 f1 f2 f3 p0 (xor p1 f3) p2 p3 (xor p4 f3) p5 p6 (xor p7 f3) (xor p8 f3) (xor p9 f3) (xor p10 f3) p11 (xor p12 f3) = true := by
  cases f3 <;> simp_all [chk3]
private lemma chk4_sound (f0 f1 f2 f3 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk4 f0 f1 f2 f3 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f4 : Bool) :
    chk5 f0 f1 f2 f3 f4 p0 p1 p2 p3 p4 p5 p6 p7 (xor p8 f4) (xor p9 f4) p10 p11 (xor p12 f4) = true := by
  cases f4 <;> simp_all [chk4]
private lemma chk5_sound (f0 f1 f2 f3 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk5 f0 f1 f2 f3 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f5 : Bool) :
    chk6 f0 f1 f2 f3 f4 f5 (xor p0 f5) (xor p1 f5) (xor p2 f5) (xor p3 f5) p4 (xor p5 f5) (xor p6 f5) (xor p7 f5) (xor p8 f5) p9 (xor p10 f5) (xor p11 f5) (xor p12 f5) = true := by
  cases f5 <;> simp_all [chk5]
private lemma chk6_sound (f0 f1 f2 f3 f4 f5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk6 f0 f1 f2 f3 f4 f5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f6 : Bool) :
    chk7 f0 f1 f2 f3 f4 f5 f6 (xor p0 f6) p1 (xor p2 f6) (xor p3 f6) p4 (xor p5 f6) p6 (xor p7 f6) (xor p8 f6) (xor p9 f6) (xor p10 f6) p11 (xor p12 f6) = true := by
  cases f6 <;> simp_all [chk6]
private lemma chk7_sound (f0 f1 f2 f3 f4 f5 f6 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk7 f0 f1 f2 f3 f4 f5 f6 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f7 : Bool) :
    chk8 f0 f1 f2 f3 f4 f5 f6 f7 p0 p1 (xor p2 f7) p3 (xor p4 f7) (xor p5 f7) (xor p6 f7) (xor p7 f7) (xor p8 f7) p9 p10 p11 (xor p12 f7) = true := by
  cases f7 <;> simp_all [chk7]
private lemma chk8_sound (f0 f1 f2 f3 f4 f5 f6 f7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk8 f0 f1 f2 f3 f4 f5 f6 f7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f8 : Bool) :
    chk9 f0 f1 f2 f3 f4 f5 f6 f7 f8 p0 (xor p1 f8) p2 p3 (xor p4 f8) p5 (xor p6 f8) p7 (xor p8 f8) p9 (xor p10 f8) (xor p11 f8) (xor p12 f8) = true := by
  cases f8 <;> simp_all [chk8]
private lemma chk9_sound (f0 f1 f2 f3 f4 f5 f6 f7 f8 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk9 f0 f1 f2 f3 f4 f5 f6 f7 f8 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f9 : Bool) :
    chk10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 p0 p1 p2 (xor p3 f9) (xor p4 f9) p5 (xor p6 f9) p7 (xor p8 f9) (xor p9 f9) p10 (xor p11 f9) (xor p12 f9) = true := by
  cases f9 <;> simp_all [chk9]
private lemma chk10_sound (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f10 : Bool) :
    chk11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 p0 (xor p1 f10) (xor p2 f10) p3 p4 p5 (xor p6 f10) (xor p7 f10) p8 (xor p9 f10) (xor p10 f10) p11 (xor p12 f10) = true := by
  cases f10 <;> simp_all [chk10]
private lemma chk11_sound (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f11 : Bool) :
    chk12 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 (xor p0 f11) (xor p1 f11) (xor p2 f11) (xor p3 f11) (xor p4 f11) (xor p5 f11) (xor p6 f11) p7 (xor p8 f11) (xor p9 f11) (xor p10 f11) p11 (xor p12 f11) = true := by
  cases f11 <;> simp_all [chk11]
private lemma chk12_sound (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Bool) (h : chk12 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 = true) (f12 : Bool) :
    chkLeaf f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 p0 (xor p1 f12) p2 (xor p3 f12) (xor p4 f12) p5 p6 (xor p7 f12) (xor p8 f12) p9 (xor p10 f12) p11 (xor p12 f12) = true := by
  cases f12 <;> simp_all [chk12]

private lemma chk1_true : chk1 false true false true true false false false false true false false true false = true := rfl

private lemma row_sum_filter (y : Fin 26 → Bool) (p : Fin 13) :
    (∑ c : Fin 26, (y c && inc p c).toNat) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin 26 => inc p c), (y c).toNat := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases inc p c <;> simp

private lemma no_halving_f0_false (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6)
    (hf0 : y (9 : Fin 26) = false) : False := by
  have h1 := chk1_true
  have h2 := chk1_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 (y (11 : Fin 26))
  have h3 := chk2_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 (y (15 : Fin 26))
  have h4 := chk3_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 (y (16 : Fin 26))
  have h5 := chk4_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 (y (17 : Fin 26))
  have h6 := chk5_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5 (y (18 : Fin 26))
  have h7 := chk6_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 (y (19 : Fin 26))
  have h8 := chk7_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h7 (y (20 : Fin 26))
  have h9 := chk8_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8 (y (21 : Fin 26))
  have h10 := chk9_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h9 (y (22 : Fin 26))
  have h11 := chk10_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h10 (y (23 : Fin 26))
  have h12 := chk11_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h11 (y (24 : Fin 26))
  have h13 := chk12_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h12 (y (25 : Fin 26))
  have hp0 := piv_eq_0 y hwt hrow hf0
  rw [← hp0] at h13
  have hp1 := piv_eq_1 y hwt hrow hf0
  rw [← hp1] at h13
  have hp2 := piv_eq_2 y hwt hrow hf0
  rw [← hp2] at h13
  have hp3 := piv_eq_3 y hwt hrow hf0
  rw [← hp3] at h13
  have hp4 := piv_eq_4 y hwt hrow hf0
  rw [← hp4] at h13
  have hp5 := piv_eq_5 y hwt hrow hf0
  rw [← hp5] at h13
  have hp6 := piv_eq_6 y hwt hrow hf0
  rw [← hp6] at h13
  have hp7 := piv_eq_7 y hwt hrow hf0
  rw [← hp7] at h13
  have hp8 := piv_eq_8 y hwt hrow hf0
  rw [← hp8] at h13
  have hp9 := piv_eq_9 y hwt hrow hf0
  rw [← hp9] at h13
  have hp10 := piv_eq_10 y hwt hrow hf0
  rw [← hp10] at h13
  have hp11 := piv_eq_11 y hwt hrow hf0
  rw [← hp11] at h13
  have hp12 := piv_eq_12 y hwt hrow hf0
  rw [← hp12] at h13
  rw [← hf0] at h13
  have hwt' : (y (0 : Fin 26)).toNat + (y (1 : Fin 26)).toNat + (y (2 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (21 : Fin 26)).toNat + (y (22 : Fin 26)).toNat + (y (23 : Fin 26)).toNat + (y (24 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 13 := by
    rw [allList26_eq, sum_finset_to_sumList y allList26 allList26_nodup] at hwt
    simp only [allList26, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at hwt
    exact hwt
  have hr0 : (y (1 : Fin 26)).toNat + (y (2 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (22 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 6 := by
    have h := hrow (0 : Fin 13)
    rw [row_sum_filter, rowList_eq (0 : Fin 13), sum_finset_to_sumList y (rowList 0) (rowList_nodup (0 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr1 : (y (0 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (22 : Fin 26)).toNat = 6 := by
    have h := hrow (1 : Fin 13)
    rw [row_sum_filter, rowList_eq (1 : Fin 13), sum_finset_to_sumList y (rowList 1) (rowList_nodup (1 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr2 : (y (0 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (22 : Fin 26)).toNat + (y (24 : Fin 26)).toNat = 6 := by
    have h := hrow (2 : Fin 13)
    rw [row_sum_filter, rowList_eq (2 : Fin 13), sum_finset_to_sumList y (rowList 2) (rowList_nodup (2 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr3 : (y (2 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (21 : Fin 26)).toNat + (y (23 : Fin 26)).toNat = 6 := by
    have h := hrow (3 : Fin 13)
    rw [row_sum_filter, rowList_eq (3 : Fin 13), sum_finset_to_sumList y (rowList 3) (rowList_nodup (3 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr4 : (y (0 : Fin 26)).toNat + (y (1 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (21 : Fin 26)).toNat + (y (23 : Fin 26)).toNat + (y (24 : Fin 26)).toNat = 6 := by
    have h := hrow (4 : Fin 13)
    rw [row_sum_filter, rowList_eq (4 : Fin 13), sum_finset_to_sumList y (rowList 4) (rowList_nodup (4 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr5 : (y (0 : Fin 26)).toNat + (y (1 : Fin 26)).toNat + (y (2 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (7 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (21 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 6 := by
    have h := hrow (5 : Fin 13)
    rw [row_sum_filter, rowList_eq (5 : Fin 13), sum_finset_to_sumList y (rowList 5) (rowList_nodup (5 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr6 : (y (0 : Fin 26)).toNat + (y (1 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (21 : Fin 26)).toNat = 6 := by
    have h := hrow (6 : Fin 13)
    rw [row_sum_filter, rowList_eq (6 : Fin 13), sum_finset_to_sumList y (rowList 6) (rowList_nodup (6 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr7 : (y (2 : Fin 26)).toNat + (y (3 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (14 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (23 : Fin 26)).toNat = 6 := by
    have h := hrow (7 : Fin 13)
    rw [row_sum_filter, rowList_eq (7 : Fin 13), sum_finset_to_sumList y (rowList 7) (rowList_nodup (7 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr8 : (y (0 : Fin 26)).toNat + (y (1 : Fin 26)).toNat + (y (2 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (15 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (24 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 6 := by
    have h := hrow (8 : Fin 13)
    rw [row_sum_filter, rowList_eq (8 : Fin 13), sum_finset_to_sumList y (rowList 8) (rowList_nodup (8 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr9 : (y (1 : Fin 26)).toNat + (y (2 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (16 : Fin 26)).toNat + (y (17 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (22 : Fin 26)).toNat + (y (23 : Fin 26)).toNat = 6 := by
    have h := hrow (9 : Fin 13)
    rw [row_sum_filter, rowList_eq (9 : Fin 13), sum_finset_to_sumList y (rowList 9) (rowList_nodup (9 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr10 : (y (3 : Fin 26)).toNat + (y (4 : Fin 26)).toNat + (y (5 : Fin 26)).toNat + (y (6 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (18 : Fin 26)).toNat + (y (19 : Fin 26)).toNat + (y (20 : Fin 26)).toNat + (y (24 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 6 := by
    have h := hrow (10 : Fin 13)
    rw [row_sum_filter, rowList_eq (10 : Fin 13), sum_finset_to_sumList y (rowList 10) (rowList_nodup (10 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  have hr11 : (y (7 : Fin 26)).toNat + (y (8 : Fin 26)).toNat + (y (9 : Fin 26)).toNat + (y (10 : Fin 26)).toNat + (y (11 : Fin 26)).toNat + (y (12 : Fin 26)).toNat + (y (13 : Fin 26)).toNat + (y (21 : Fin 26)).toNat + (y (22 : Fin 26)).toNat + (y (23 : Fin 26)).toNat + (y (24 : Fin 26)).toNat + (y (25 : Fin 26)).toNat = 6 := by
    have h := hrow (11 : Fin 13)
    rw [row_sum_filter, rowList_eq (11 : Fin 13), sum_finset_to_sumList y (rowList 11) (rowList_nodup (11 : Fin 13))] at h
    simp only [rowList, List.map_cons, List.map_nil, sumList, Nat.add_zero, ← Nat.add_assoc] at h
    exact h
  simp only [chkLeaf, hwt', hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h13

private lemma no_halving (y : Fin 26 → Bool)
    (hwt : (∑ c : Fin 26, (y c).toNat) = 13)
    (hrow : ∀ p : Fin 13, (∑ c : Fin 26, (y c && inc p c).toNat) = 6) : False := by
  cases hf0 : y (9 : Fin 26)
  · exact no_halving_f0_false y hwt hrow hf0
  · have ⟨hwt', hrow'⟩ := halving_not y hwt hrow
    have hf0' : (!(y (9 : Fin 26))) = false := by rw [hf0]; rfl
    exact no_halving_f0_false (fun c => !(y c)) hwt' hrow' hf0'

end OMA.Disproof_mo_480289

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480289.main) := by
  intro hmain
  let A : Finset (Fin (4 * 7) → Bool) := Finset.univ.image OMA.Disproof_mo_480289.vec
  have hcard : A.card ≤ 2 * 7 + 1 := by
    calc A.card ≤ (Finset.univ : Finset (Fin 14)).card := Finset.card_image_le
      _ = 14 := by decide
      _ ≤ 2 * 7 + 1 := by omega
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * 7 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact OMA.Disproof_mo_480289.vec_dist_le i j
  rcases hmain 7 (by omega) A hcard hdiam with ⟨s, hs⟩
  have hsi : ∀ i : Fin 14, hammingDist s (OMA.Disproof_mo_480289.vec i) ≤ 13 := by
    intro i
    exact hs (OMA.Disproof_mo_480289.vec i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have ⟨hwt, hrow⟩ := OMA.Disproof_mo_480289.center_implies_halving s hsi
  exact OMA.Disproof_mo_480289.no_halving (fun c => !(s ⟨c.val + 2, by omega⟩)) hwt hrow
