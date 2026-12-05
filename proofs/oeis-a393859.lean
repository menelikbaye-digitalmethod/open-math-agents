import OMAStatements.S_oeis_a393859
import Mathlib

namespace R393859
open OMA.S_oeis_a393859

theorem pow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : ℕ → R) :
    ∀ k n, f (powSeq g k n) = powSeq (fun i => f (g i)) k n := by
  intro k
  induction k with
  | zero => intro n; simp only [powSeq]; split_ifs <;> simp
  | succ k ih => intro n; simp only [powSeq, map_sum, map_mul, ih]

theorem cmp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u g : ℕ → R) (n : ℕ) :
    f (comp u g n) = comp (fun i => f (u i)) (fun i => f (g i)) n := by
  simp only [comp, map_sum, map_mul, pow_map]

theorem pow_congr {R : Type*} [CommRing R] (g g' : ℕ → R) (N : ℕ) (h : ∀ j ≤ N, g j = g' j) :
    ∀ k n, n ≤ N → powSeq g k n = powSeq g' k n := by
  intro k
  induction k with
  | zero => intro n _; simp only [powSeq]
  | succ k ih =>
    intro n hn
    simp only [powSeq]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h i (le_trans hi' hn), ih (n - i) (le_trans (Nat.sub_le n i) hn)]

theorem pow_low {R : Type*} [CommRing R] (g : ℕ → R) (hg : g 0 = 0) :
    ∀ k n, n < k → powSeq g k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn
    simp only [powSeq]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [hg, zero_mul]
    · rw [ih (n - i) (by omega), mul_zero]

def cm {R : Type*} [CommRing R] (m : R) (n : ℕ) : R := if n = 0 then 0 else m ^ (n - 1)

theorem cm_succ {R : Type*} [CommRing R] (m : R) (i : ℕ) :
    cm m (i + 1) = (if i = 0 then 1 else 0) + m * cm m i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [cm]
  · have hi : i ≠ 0 := Nat.pos_iff_ne_zero.mp h
    simp [cm, hi, mul_pow_sub_one hi]

theorem pow_rec {R : Type*} [CommRing R] (m : R) (c : ℕ → R) (h0 : c 0 = 0)
    (hs : ∀ i, c (i + 1) = (if i = 0 then 1 else 0) + m * c i) (k n : ℕ) :
    powSeq c (k + 1) (n + 1) = powSeq c k n + m * powSeq c (k + 1) n := by
  simp only [powSeq]
  rw [Finset.sum_range_succ']
  simp [h0, hs, Nat.add_sub_add_right, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

theorem cmp_one {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    comp (cm (1 : R)) c n = ∑ k ∈ Finset.range n, powSeq c (k + 1) n := by
  rw [comp, Finset.sum_range_succ']
  simp [cm]

theorem cmp_cm {R : Type*} [CommRing R] (m : R) :
    ∀ n, comp (cm (1 : R)) (cm m) n = cm (m + 1) n := by
  intro n
  induction n with
  | zero => simp [comp, cm]
  | succ n ih =>
    rw [cm_succ, ← ih, cmp_one, cmp_one]
    simp only [pow_rec m (cm m) rfl (cm_succ m), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k => powSeq (cm m) k n),
      Finset.sum_range_succ (fun k => powSeq (cm m) (k + 1) n),
      pow_low (cm m) rfl _ _ (Nat.lt_succ_self n), add_zero, powSeq.eq_1]
    ring

theorem pow_diag {R : Type*} [CommRing R] (g : ℕ → R) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∀ k, powSeq g k k = 1 := by
  intro k
  induction k with
  | zero => simp [powSeq]
  | succ k ih =>
    show ∑ i ∈ Finset.range (k + 1 + 1), g i * powSeq g k (k + 1 - i) = 1
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · simp [h1, ih]
    · intro b hb hb1
      have hb' := Finset.mem_range.mp hb
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · subst hb0; simp [h0]
      · rw [pow_low g h0 k (k + 1 - b) (by omega), mul_zero]

theorem uniq {R : Type*} [CommRing R] (A G B H : ℕ → R)
    (hE : ∀ n, comp A G n = comp B H n) (h0 : A 0 = B 0) (hH0 : H 0 = 0) (hH1 : H 1 = 1)
    (hG : ∀ m, (∀ j ≤ m, A j = B j) → ∀ j ≤ m + 1, G j = H j) : ∀ n, A n = B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · exact h0
    · have hag : ∀ j ≤ m, A j = B j := fun j hj => ih j (by omega)
      have hp (k : ℕ) := pow_congr G H (m + 1) (hG m hag) k (m + 1) le_rfl
      have he := hE (m + 1)
      simp only [comp] at he
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)] at he
      simp only [hp, pow_diag H hH0 hH1, mul_one] at he
      have hs : ∑ k ∈ Finset.range (m + 1), A k * powSeq H k (m + 1) =
          ∑ k ∈ Finset.range (m + 1), B k * powSeq H k (m + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hag k (Finset.mem_range.mp hk |> Nat.lt_succ_iff.mp)]
      rw [hs] at he
      exact add_left_cancel he

theorem cast_comp (N : ℕ) (a : ℕ → ℤ)
    (hc : ∀ n : ℕ, comp a (innerSeq a) n = if n = 1 then 1 else 0) (n : ℕ) :
    comp (fun i => ((a i : ℤ) : ZMod N)) (fun i => ((innerSeq a i : ℤ) : ZMod N)) n =
      if n = 1 then 1 else 0 := by
  have hh := congrArg (Int.castRingHom (ZMod N)) (hc n)
  rw [cmp_map] at hh
  simpa [apply_ite (Int.castRingHom (ZMod N)), eq_intCast] using hh

-- Modulo 8: 7 = -1, so the inner series is x / (1 + x) and A = x / (1 - x).

theorem tgt8 (n : ℕ) :
    comp (cm (1 : ZMod 8)) (cm (-1 : ZMod 8)) n = if n = 1 then 1 else 0 := by
  rw [cmp_cm, neg_add_cancel]
  rcases n with _ | _ | k <;> simp [cm]

theorem inner8 (a : ℕ → ℤ) (m : ℕ)
    (h : ∀ j ≤ m, ((a j : ℤ) : ZMod 8) = cm (1 : ZMod 8) j) :
    ∀ j ≤ m + 1, ((innerSeq a j : ℤ) : ZMod 8) = cm (-1 : ZMod 8) j := by
  intro j hj
  match j, hj with
  | 0, _ | 1, _ => simp [innerSeq, cm]
  | i + 2, hj =>
    have h7 : (7 : ZMod 8) = -1 := by decide
    have hi : ((a (i + 1) : ℤ) : ZMod 8) = 1 := by
      simpa [cm] using h (i + 1) (by omega)
    simp [innerSeq, cm, hi, h7, pow_succ, mul_comm]

theorem mod8 (a : ℕ → ℤ) (ha0 : a 0 = 0)
    (hc : ∀ n : ℕ, comp a (innerSeq a) n = if n = 1 then 1 else 0) :
    ∀ n, ((a n : ℤ) : ZMod 8) = cm (1 : ZMod 8) n :=
  uniq (fun i => ((a i : ℤ) : ZMod 8)) (fun i => ((innerSeq a i : ℤ) : ZMod 8)) (cm 1) (cm (-1))
    (fun n => by rw [cast_comp 8 a hc n, tgt8 n]) (by simp [ha0, cm])
    rfl (by simp [cm]) (inner8 a)

end R393859

theorem OMA.solution : type_of% @OMA.S_oeis_a393859.main := by
  intro a ha0 hc n hn
  apply (ZMod.intCast_eq_intCast_iff (a n) 1 8).mp
  simpa [R393859.cm, show n ≠ 0 by omega] using R393859.mod8 a ha0 hc n
