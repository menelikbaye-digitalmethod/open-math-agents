import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

/-!
# Binary-digit multiples just below a power of ten

The coefficient witnesses were found by Sol's finite carry-state search.
-/

namespace NearDecade

open Finset

private def row : ℕ → List ℕ × ℕ × ℕ
  | 2 => ([8, 9, 9, 9, 9], 9, 1)
  | 3 => ([9,12,12,12,12],12,4)
  | 4 => ([8,12,13,13,13],13,9)
  | 5 => ([6,10,9,9,9],9,14)
  | 6 => ([2,5,4,4,4],4,4)
  | 7 => ([7,7,1,14,10],11,39)
  | 8 => ([14,12,8,8,9],9,57)
  | 9 => ([1,2,2,2,2],2,1)
  | _ => ([],0,0)

private def mask (a i : ℕ) : ℕ :=
  if i < 5 then (row a).1[i]! else (row a).2.1

private def bit (a i j : ℕ) : ℕ := if (mask a i).testBit j then 1 else 0

private def coeff (a i : ℕ) : ℕ := ∑ j ∈ range 4, bit a i j * a^j

private def multiplier (a : ℕ) : ℕ := (row a).2.2

private theorem seed (a : ℕ) (ha : 2 ≤ a) (hb : a ≤ 9) :
    0 < multiplier a ∧ (∑ i ∈ range 5, coeff a i * 10^i) = multiplier a * (10^5-a) := by
  interval_cases a <;> decide +kernel

private theorem steady (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 9) (hi : 5 ≤ i) :
    coeff a i = 9 * multiplier a := by
  simp only [coeff, bit, mask, if_neg (not_lt.mpr hi)]
  interval_cases a <;> decide +kernel

private theorem sum_coefficient (a k : ℕ) (ha : 2 ≤ a) (hb : a ≤ 9) (hk : 5 ≤ k) :
    (∑ i ∈ range k, coeff a i * 10^i) = multiplier a * (10^k-a) := by
  induction k, hk using Nat.le_induction with
  | base => exact (seed a ha hb).2
  | succ k hk ih =>
    have hg : a ≤ 10^k := hb.trans (by
      have hp : 10^1 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    rw [sum_range_succ, ih, steady a k ha hb hk, pow_succ]
    have sub_eq : 10^k * 10 - a = (10^k-a) + 9 * 10^k := by omega
    rw [sub_eq]
    ring

private theorem of_range (b k : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits b ((List.range k).map f) = ∑ i ∈ range k, f i * b^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, sum_range_succ, ih]
    simp [Nat.mul_comm]

private theorem flatten_blocks (k : ℕ) (L : List (List ℕ))
    (hl : ∀ l ∈ L, l.length = k) :
    Nat.ofDigits 10 L.flatten = Nat.ofDigits (10^k) (L.map (Nat.ofDigits 10)) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have len : l.length = k := hl l (by simp)
    rw [List.flatten_cons, List.map_cons, Nat.ofDigits_append, Nat.ofDigits_cons, len,
      ih (fun t ht => hl t (by simp [ht]))]

private theorem of_binary (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    ∀ d ∈ Nat.digits 10 (Nat.ofDigits 10 l), d = 0 ∨ d = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro d hd
    have hx : x ≤ 1 := h x (by simp)
    have hxs : ∀ t ∈ xs, t ≤ 1 := fun t ht => h t (by simp [ht])
    rw [Nat.ofDigits_cons] at hd
    by_cases hzero : x + 10 * Nat.ofDigits 10 xs = 0
    · simp [hzero] at hd
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hzero)] at hd
      have hm : (x + 10 * Nat.ofDigits 10 xs) % 10 = x := by omega
      have hd' : (x + 10 * Nat.ofDigits 10 xs) / 10 = Nat.ofDigits 10 xs := by omega
      rw [hm,hd'] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · omega
      · exact ih hxs d ht

private theorem eval_mono {b c : ℕ} (h : b ≤ c) (l : List ℕ) :
    Nat.ofDigits b l ≤ Nat.ofDigits c l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [Nat.ofDigits_cons]
    exact Nat.add_le_add_left (Nat.mul_le_mul h ih) _

theorem witness (a k : ℕ) (ha : 2 ≤ a) (hb : a ≤ 9) (hk : 5 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ (10^k-a) ∣ m ∧ m < 10^(4*k) ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let block : ℕ → List ℕ := fun j => (List.range k).map (fun i => bit a i j)
  let raw := (List.range 4).map block
  let blocks := raw.map (Nat.ofDigits 10)
  let m := Nat.ofDigits 10 raw.flatten
  have hlen : ∀ l ∈ raw, l.length = k := by
    intro l hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp [block]
  have w : m = Nat.ofDigits (10^k) blocks := flatten_blocks k raw hlen
  have hw : Nat.ofDigits a blocks = multiplier a * (10^k-a) := by
    change Nat.ofDigits a (((List.range 4).map block).map (Nat.ofDigits 10)) = _
    rw [List.map_map, of_range, ← sum_coefficient a k ha hb hk]
    simp only [Function.comp_apply, block, of_range, coeff, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have large : a < 10^k := by
    have hp : 10^1 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpositive : 0 < m := by
    rw [w]
    have hpos : 0 < multiplier a * (10^k-a) :=
      Nat.mul_pos (seed a ha hb).1 (by omega)
    rw [← hw] at hpos
    exact hpos.trans_le (eval_mono large.le blocks)
  have hmod : 10^k ≡ a [MOD (10^k-a)] := by
    have eq : 10^k = a + (10^k-a) := by omega
    unfold Nat.ModEq
    conv_lhs => rw [eq]
    simp
  have eq_mod := Nat.ofDigits_modEq' _ _ _ hmod blocks
  rw [← w, hw] at eq_mod
  have hdvd : (10^k-a) ∣ m := by
    have hprod : (10^k-a) ∣ multiplier a * (10^k-a) := dvd_mul_left _ _
    have hzero := Nat.mod_eq_zero_of_dvd hprod
    exact Nat.dvd_of_mod_eq_zero (Eq.trans eq_mod hzero)
  have small : ∀ d ∈ raw.flatten, d ≤ 1 := by
    intro d hd
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
    simp only [bit]
    split <;> decide
  have len : raw.flatten.length = 4*k := by
    simp [raw, block, Function.comp_def]
    omega
  refine ⟨m,hpositive,hdvd,?_,of_binary _ small⟩
  rw [←len]
  exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd => by have := small d hd; omega)

theorem below_record (a k : ℕ) (ha : 2 ≤ a) (hb : a ≤ 9) (hk : 5 ≤ k) :
    ∃ m < (10^(9*k)-1)/9, 0 < m ∧ (10^k-a) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  obtain ⟨m, hp, hd, hlt, bits⟩ := witness a k ha hb hk
  have hg : (∑ i ∈ range (9*k), 10^i) = (10^(9*k)-1)/9 := by
    simpa using Nat.geomSum_eq (m := 10) (by decide) (9*k)
  have hmax : 10^(4*k) ≤ (10^(9*k)-1)/9 := by
    rw [← hg]
    exact single_le_sum (fun i _ => Nat.zero_le (10^i)) (mem_range.mpr (by omega))
  exact ⟨m,hlt.trans_le hmax,hp,hd,bits⟩

end NearDecade

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H1 := NearDecade.below_record
