import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1
import Mathlib

-- Reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R3 of aist-latin-square-imbalance-1-mod-3.R1.H2

/-!
# Optimal Latin squares for all 27 admissible orders `n ≡ 1 (mod 3)` with `n ≤ 79`

`OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H2` asks, for every `n ≡ 1 (mod 3)`, for a Latin
square of order `n` with imbalance `4n(n-1)/9`, the lower bound of Theorem 3 of Xia, Gomes,
Selman, Szeider (arXiv:2603.08322). Theorem 6 of the source attains it for `4 ≤ n ≤ 52`.
This file proves the statement uninterruptedly for all 27 admissible orders
`n = 1, 4, 7, …, 67, 70, 73, 76, 79` and splits the remaining orders `n ≥ 82` by parity into
two hypotheses:

* `H1`: all odd admissible orders `n ≡ 1 (mod 6)` with `n ≥ 85`.
* `H2`: all even admissible orders `n ≡ 4 (mod 6)` with `n ≥ 82` (the involution-pinned regime).

Method (as in the source). A *near-perfect permutation* is a bijection `σ` of `ℤ_n` for which
`D(t) = ∑_x |σ(x) - σ(x + t)|` lies in `{k, k + 2}`, `k = (n-1)(n+2)/3`, for every shift `t ≠ 0`.
The square `L r c = σ⁻¹(c) - r` is Latin, its row distances are `d(r₁, r₂) = D(r₂ - r₁)`, so
`3d - n(n+1) ∈ {-2, 4}` for every pair of rows; together with the total `∑ d = n²(n²-1)/6` this
gives `I(L) = 4n(n-1)/9` exactly (`cyclic`). By `D(t) = D(-t)` only shifts with `2t ≤ n` need to
be checked (`cyclic_half`).

For each order an explicit permutation is given; bijectivity and the window condition are checked
by kernel evaluation (`decide +kernel`). The nine orders `55, 58, 61, 64, 67, 70, 73, 76, 79` are
all beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source.

The lemmas `row_sum`, `double_sum`, `symm_split` are from the merged proof of the lower bound,
`proofs/aist-latin-square-imbalance-1-mod-3.R1.H1.lean`; `rowDist_symm` … `cyclic_half` are
from the cyclic reduction of this step by @jan23456789.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

/-- All odd admissible orders `n ≡ 1 (mod 6)` with `n ≥ 85` admit a Latin square with
imbalance `4n(n-1)/9`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 6 = 1 → 85 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

/-- All even admissible orders `n ≡ 4 (mod 6)` with `n ≥ 82` admit a Latin square with
imbalance `4n(n-1)/9`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 6 = 4 → 82 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

/-- The row distance is symmetric (for any array). -/
theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : L a v = L b u
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- A row of a Latin square is at distance `0` from itself. -/
theorem rowDist_self {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L) (a : Fin n) :
    rowDist L a a = 0 := by
  unfold rowDist
  apply sum_eq_zero; intro c₁ _; apply sum_eq_zero; intro c₂ _
  split_ifs with hc
  · have : c₁ = c₂ := (h.1 a).1 hc
    subst this; simp
  · rfl

/-- If every pair of rows has `3 d - n(n+1) ∈ {-2, 4}` and the distances have the right total,
the imbalance is exactly `4n(n-1)/9`. -/
theorem imbalance_eq_of_two_values {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L)
    (hT : 3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n))
    (hx : ∀ r₁ r₂ : Fin n, r₁ < r₂ →
      3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = -2 ∨ 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 4) :
    imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hxdef
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm L)
  simp only [rowDist_self h, sum_const_zero, add_zero] at hD
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hxdef, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by
    simp only [hP]; linarith
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) =
        0 := by
      nlinarith [e1, hM2, hT]
    linarith
  have heq : 3 * P (fun a b => |x a b|) = 8 * P (fun _ _ => 1) + P x := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    split_ifs with hab
    · rcases hx a b hab with h1 | h1
      · have h2 : x a b = -2 := h1
        rw [h2]; norm_num
      · have h2 : x a b = 4 := h1
        rw [h2]; norm_num
    · simp
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hxdef]
    push_cast
    rfl
  rw [himb]
  have hfin : (3 : ℤ) * P (fun a b => |x a b|) = 4 * (n * n - n) := by rw [heq, hx0]; linarith
  have hq : (3 : ℚ) * (P (fun a b => |x a b|) : ℚ) = 4 * (n * n - n) := by exact_mod_cast hfin
  linarith

/-- Row distances of the cyclic square `L r c = e⁻¹(c) - r`. -/
theorem rowDist_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => e.symm c - r) r₁ r₂ =
      ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n,
        (e.symm c₁ - r₁ = e.symm c₂ - r₂) ↔ (e (e.symm c₁ + (r₂ - r₁)) = c₂) := by
      intro c₂
      constructor
      · intro hh
        have h2 : e.symm c₂ = e.symm c₁ + (r₂ - r₁) := by
          have h3 : e.symm c₂ = (e.symm c₂ - r₂) + r₂ := by abel
          rw [h3, ← hh]; abel
        rw [← h2]; simp
      · intro hh
        rw [← hh, Equiv.symm_apply_apply]; abel
    simp_rw [hc]
    simp
  simp_rw [hin]
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro x _
  simp

/-- The distances of the cyclic square add up as for every Latin square. -/
theorem total_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) :
    3 * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
        ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
      = n * ((n : ℤ) ^ 3 - n) := by
  have h1 : ∀ r₁ : Fin n,
      ∑ r₂ : Fin n, ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
        = ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
    intro r₁
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp (((Equiv.subRight r₁).trans (Equiv.addLeft x)).trans e)
      (fun j => |((e x : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)
  simp_rw [h1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

/-- A near-perfect permutation gives a Latin square of minimum imbalance. -/
theorem cyclic {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ x, e x = σ x := ⟨Equiv.ofBijective σ hσ, fun _ => rfl⟩
  have hL : IsLatin (fun r c : Fin n => e.symm c - r) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · exact (Equiv.subRight r).bijective.comp e.symm.bijective
    · exact (Equiv.subLeft (e.symm c)).bijective
  refine ⟨fun r c => e.symm c - r, hL, ?_⟩
  apply imbalance_eq_of_two_values hL
  · simp_rw [rowDist_cyclic e]
    exact total_cyclic e
  · intro r₁ r₂ hlt
    rw [rowDist_cyclic e]
    have ht : ((r₂ - r₁ : Fin n) : ℕ) ≠ 0 := by
      intro h0
      have h1 : r₂ - r₁ = 0 := Fin.ext (by simpa using h0)
      exact (ne_of_gt hlt) (sub_eq_zero.mp h1)
    have hdvd : (3 : ℤ) ∣ ((n : ℤ) - 1) * (n + 2) := Dvd.dvd.mul_right (by omega) _
    have h3 : ((n : ℤ) - 1) * (n + 2) / 3 * 3 = ((n : ℤ) - 1) * (n + 2) := Int.ediv_mul_cancel hdvd
    have hk : ((n : ℤ) - 1) * (n + 2) = (n : ℤ) * (n + 1) - 2 := by ring
    simp_rw [he]
    rcases hD (r₂ - r₁) ht with h | h
    · left; rw [h]; linarith
    · right; rw [h]; linarith

/-- The shift sums for `t` and `-t` agree. -/
theorem shift_symm {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (t : Fin n) :
    ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| =
      ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)| := by
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun x => |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)|)]
  apply sum_congr rfl; intro x _
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  rw [abs_sub_comm]

/-- Variant of `cyclic`: by symmetry it suffices to check the shifts `t` with `2t ≤ n`. -/
theorem cyclic_half {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  apply cyclic hn σ hσ
  intro t ht
  by_cases h2 : 2 * (t : ℕ) ≤ n
  · exact hD t ht h2
  · have hlt : (t : ℕ) < n := t.isLt
    have hneg : ((-t : Fin n) : ℕ) = n - (t : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    have h3 := hD (-t) (by rw [hneg]; omega) (by rw [hneg]; omega)
    rw [shift_symm σ t]
    exact h3

/-- An optimal Latin square of order `1`, from a near-perfect permutation of `ℤ_1`.
(Trivial: the single `1 × 1` square.) -/
theorem latin1 : ∃ L : Fin 1 → Fin 1 → Fin 1,
    IsLatin L ∧ imbalance L = (4 * (1 : ℕ) * ((1 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 1) (by decide)
    ![0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `4`, from a near-perfect permutation of `ℤ_4`. -/
theorem latin4 : ∃ L : Fin 4 → Fin 4 → Fin 4,
    IsLatin L ∧ imbalance L = (4 * (4 : ℕ) * ((4 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 4) (by decide)
    ![1, 2, 3, 0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `7`, from a near-perfect permutation of `ℤ_7`. -/
theorem latin7 : ∃ L : Fin 7 → Fin 7 → Fin 7,
    IsLatin L ∧ imbalance L = (4 * (7 : ℕ) * ((7 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 7) (by decide)
    ![3, 1, 0, 5, 2, 4, 6]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `10`, from a near-perfect permutation of `ℤ_10`. -/
theorem latin10 : ∃ L : Fin 10 → Fin 10 → Fin 10,
    IsLatin L ∧ imbalance L = (4 * (10 : ℕ) * ((10 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 10) (by decide)
    ![4, 0, 7, 6, 9, 2, 5, 8, 3, 1]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `13`, from a near-perfect permutation of `ℤ_13`. -/
theorem latin13 : ∃ L : Fin 13 → Fin 13 → Fin 13,
    IsLatin L ∧ imbalance L = (4 * (13 : ℕ) * ((13 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 13) (by decide)
    ![10, 1, 5, 6, 0, 2, 11, 4, 9, 3, 7, 8, 12]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `16`, from a near-perfect permutation of `ℤ_16`. -/
theorem latin16 : ∃ L : Fin 16 → Fin 16 → Fin 16,
    IsLatin L ∧ imbalance L = (4 * (16 : ℕ) * ((16 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 16) (by decide)
    ![13, 11, 6, 1, 0, 8, 9, 10, 3, 7, 4, 15, 2, 12, 14, 5]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `19`, from a near-perfect permutation of `ℤ_19`. -/
theorem latin19 : ∃ L : Fin 19 → Fin 19 → Fin 19,
    IsLatin L ∧ imbalance L = (4 * (19 : ℕ) * ((19 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 19) (by decide)
    ![2, 13, 11, 17, 10, 9, 8, 16, 4, 12, 1, 6, 5, 7, 14, 3, 15, 18, 0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `22`, from a near-perfect permutation of `ℤ_22`. -/
theorem latin22 : ∃ L : Fin 22 → Fin 22 → Fin 22,
    IsLatin L ∧ imbalance L = (4 * (22 : ℕ) * ((22 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 22) (by decide)
    ![4, 8, 20, 12, 18, 16, 14, 9, 15, 2, 21, 0, 7, 13, 6, 10, 11, 5, 1, 19, 17, 3]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `25`, from a near-perfect permutation of `ℤ_25`. -/
theorem latin25 : ∃ L : Fin 25 → Fin 25 → Fin 25,
    IsLatin L ∧ imbalance L = (4 * (25 : ℕ) * ((25 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 25) (by decide)
    ![3, 8, 11, 0, 7, 4, 24, 13, 19, 21, 12, 5, 2, 20, 23, 6, 18, 9, 15, 22, 16, 1, 17, 10, 14]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `28`, from a near-perfect permutation of `ℤ_28`. -/
theorem latin28 : ∃ L : Fin 28 → Fin 28 → Fin 28,
    IsLatin L ∧ imbalance L = (4 * (28 : ℕ) * ((28 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 28) (by decide)
    ![22, 6, 13, 12, 14, 20, 21, 15, 23, 4, 8, 11, 25, 5, 9, 3, 0, 19, 17, 2, 10, 26, 7, 18, 16,
      24, 27, 1]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `31`, from a near-perfect permutation of `ℤ_31`. -/
theorem latin31 : ∃ L : Fin 31 → Fin 31 → Fin 31,
    IsLatin L ∧ imbalance L = (4 * (31 : ℕ) * ((31 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 31) (by decide)
    ![14, 17, 25, 1, 30, 20, 5, 27, 7, 6, 19, 28, 22, 2, 10, 11, 21, 8, 29, 12, 18, 4, 13, 9, 3,
      0, 15, 16, 23, 26, 24]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `34`, from a near-perfect permutation of `ℤ_34`. -/
theorem latin34 : ∃ L : Fin 34 → Fin 34 → Fin 34,
    IsLatin L ∧ imbalance L = (4 * (34 : ℕ) * ((34 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 34) (by decide)
    ![11, 10, 28, 20, 19, 17, 30, 18, 32, 29, 5, 25, 16, 7, 0, 27, 13, 8, 3, 1, 33, 12, 26, 15,
      14, 21, 4, 9, 22, 2, 31, 23, 24, 6]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `37`, from a near-perfect permutation of `ℤ_37`. -/
theorem latin37 : ∃ L : Fin 37 → Fin 37 → Fin 37,
    IsLatin L ∧ imbalance L = (4 * (37 : ℕ) * ((37 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 37) (by decide)
    ![7, 25, 12, 8, 27, 2, 20, 6, 28, 0, 10, 1, 14, 30, 31, 16, 3, 9, 33, 34, 21, 26, 36, 18, 5,
      15, 19, 11, 4, 29, 32, 17, 35, 22, 13, 23, 24]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `40`, from a near-perfect permutation of `ℤ_40`. -/
theorem latin40 : ∃ L : Fin 40 → Fin 40 → Fin 40,
    IsLatin L ∧ imbalance L = (4 * (40 : ℕ) * ((40 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 40) (by decide)
    ![18, 20, 0, 15, 27, 29, 31, 2, 33, 35, 19, 28, 32, 5, 25, 8, 13, 9, 26, 3, 11, 23, 24, 4, 16,
      17, 21, 38, 1, 34, 14, 12, 37, 10, 7, 6, 36, 30, 39, 22]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `43`, from a near-perfect permutation of `ℤ_43`. -/
theorem latin43 : ∃ L : Fin 43 → Fin 43 → Fin 43,
    IsLatin L ∧ imbalance L = (4 * (43 : ℕ) * ((43 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 43) (by decide)
    ![4, 2, 21, 41, 34, 22, 24, 15, 26, 10, 1, 17, 18, 29, 28, 12, 42, 9, 20, 30, 7, 25, 35, 6,
      16, 5, 38, 0, 11, 3, 37, 14, 8, 32, 36, 39, 23, 40, 13, 31, 33, 27, 19]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `46`, from a near-perfect permutation of `ℤ_46`. -/
theorem latin46 : ∃ L : Fin 46 → Fin 46 → Fin 46,
    IsLatin L ∧ imbalance L = (4 * (46 : ℕ) * ((46 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 46) (by decide)
    ![0, 23, 44, 22, 28, 19, 39, 20, 35, 37, 14, 6, 40, 41, 33, 17, 32, 3, 7, 13, 15, 16, 34, 21,
      29, 5, 10, 27, 4, 2, 43, 11, 12, 25, 24, 42, 45, 9, 31, 36, 26, 18, 8, 38, 1, 30]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `49`, from a near-perfect permutation of `ℤ_49`. -/
theorem latin49 : ∃ L : Fin 49 → Fin 49 → Fin 49,
    IsLatin L ∧ imbalance L = (4 * (49 : ℕ) * ((49 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 49) (by decide)
    ![20, 46, 43, 25, 2, 21, 42, 16, 9, 14, 47, 15, 38, 45, 17, 7, 8, 23, 37, 5, 48, 1, 13, 33,
      11, 24, 41, 30, 39, 29, 12, 10, 27, 6, 0, 18, 4, 32, 31, 40, 3, 36, 19, 22, 26, 34, 44, 35,
      28]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `52`, from a near-perfect permutation of `ℤ_52`. -/
theorem latin52 : ∃ L : Fin 52 → Fin 52 → Fin 52,
    IsLatin L ∧ imbalance L = (4 * (52 : ℕ) * ((52 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 52) (by decide)
    ![29, 38, 1, 0, 13, 11, 21, 25, 45, 14, 30, 4, 15, 28, 23, 24, 31, 12, 48, 50, 10, 34, 37, 49,
      41, 26, 17, 35, 19, 46, 8, 6, 9, 51, 18, 20, 44, 40, 5, 47, 32, 39, 33, 3, 27, 22, 36, 2,
      16, 42, 7, 43]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `55`, from a near-perfect permutation of `ℤ_55`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin55 : ∃ L : Fin 55 → Fin 55 → Fin 55,
    IsLatin L ∧ imbalance L = (4 * (55 : ℕ) * ((55 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 55) (by decide)
    ![0, 43, 44, 39, 21, 17, 9, 54, 4, 5, 8, 46, 49, 48, 29, 19, 2, 42, 25, 6, 53, 15, 13, 1, 3,
      26, 33, 18, 35, 47, 10, 28, 51, 50, 7, 45, 23, 40, 24, 38, 52, 14, 34, 16, 32, 30, 22, 20,
      27, 36, 12, 31, 37, 11, 41]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `58`, from a near-perfect permutation of `ℤ_58`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin58 : ∃ L : Fin 58 → Fin 58 → Fin 58,
    IsLatin L ∧ imbalance L = (4 * (58 : ℕ) * ((58 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 58) (by decide)
    ![35, 20, 27, 54, 46, 28, 17, 6, 43, 33, 12, 8, 10, 9, 4, 19, 18, 56, 49, 3, 26, 53, 11, 44,
      25, 38, 7, 32, 29, 42, 2, 24, 36, 39, 16, 40, 14, 22, 45, 50, 55, 23, 51, 1, 15, 34, 5, 48,
      37, 52, 47, 41, 0, 31, 21, 30, 57, 13]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `61`, from a near-perfect permutation of `ℤ_61`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin61 : ∃ L : Fin 61 → Fin 61 → Fin 61,
    IsLatin L ∧ imbalance L = (4 * (61 : ℕ) * ((61 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 61) (by decide)
    ![0, 22, 55, 58, 45, 43, 19, 41, 37, 4, 39, 34, 25, 23, 52, 26, 47, 20, 16, 59, 48, 35, 30,
      14, 42, 46, 57, 3, 9, 36, 40, 12, 51, 56, 27, 8, 33, 10, 21, 60, 50, 32, 28, 38, 15, 31, 1,
      24, 53, 2, 49, 18, 44, 17, 11, 13, 5, 6, 29, 7, 54]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `64`, from a near-perfect permutation of `ℤ_64`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin64 : ∃ L : Fin 64 → Fin 64 → Fin 64,
    IsLatin L ∧ imbalance L = (4 * (64 : ℕ) * ((64 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 64) (by decide)
    ![37, 40, 18, 43, 6, 56, 24, 30, 29, 17, 19, 4, 60, 34, 63, 41, 45, 57, 58, 11, 1, 32, 54, 3,
      48, 46, 22, 55, 31, 20, 5, 52, 49, 50, 0, 51, 36, 39, 27, 35, 33, 15, 8, 26, 14, 38, 2, 10,
      13, 44, 42, 21, 7, 62, 9, 47, 59, 12, 28, 16, 25, 61, 53, 23]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `67`, from a near-perfect permutation of `ℤ_67`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin67 : ∃ L : Fin 67 → Fin 67 → Fin 67,
    IsLatin L ∧ imbalance L = (4 * (67 : ℕ) * ((67 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 67) (by decide)
    ![0, 45, 62, 23, 1, 13, 19, 63, 34, 26, 31, 15, 7, 9, 3, 58, 47, 17, 41, 59, 24, 21, 33, 38,
      16, 4, 18, 29, 35, 43, 51, 36, 11, 60, 52, 32, 56, 44, 50, 55, 20, 64, 8, 66, 22, 10, 28,
      39, 53, 2, 65, 14, 54, 42, 5, 6, 46, 12, 61, 57, 27, 30, 48, 40, 37, 25, 49]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `70`, from a near-perfect permutation of `ℤ_70`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin70 : ∃ L : Fin 70 → Fin 70 → Fin 70,
    IsLatin L ∧ imbalance L = (4 * (70 : ℕ) * ((70 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 70) (by decide)
    ![13, 22, 29, 2, 23, 63, 47, 4, 36, 69, 61, 64, 30, 10, 60, 1, 0, 11, 39, 53, 55, 5, 46, 3,
      14, 38, 25, 12, 65, 32, 45, 9, 28, 18, 15, 66, 44, 41, 27, 58, 67, 37, 56, 57, 40, 26, 17,
      35, 21, 54, 16, 68, 33, 62, 51, 6, 52, 49, 24, 34, 42, 8, 59, 43, 48, 19, 20, 31, 7, 50]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `73`, from a near-perfect permutation of `ℤ_73`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin73 : ∃ L : Fin 73 → Fin 73 → Fin 73,
    IsLatin L ∧ imbalance L = (4 * (73 : ℕ) * ((73 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 73) (by decide)
    ![0, 6, 42, 18, 66, 30, 70, 31, 4, 38, 32, 13, 50, 55, 7, 14, 41, 19, 69, 71, 8, 62, 61, 49,
      17, 34, 43, 54, 29, 57, 63, 56, 64, 2, 60, 11, 48, 65, 51, 9, 28, 46, 22, 27, 24, 1, 16, 15,
      72, 53, 10, 25, 26, 58, 35, 40, 33, 67, 44, 59, 23, 12, 45, 21, 5, 39, 20, 36, 3, 47, 52,
      68, 37]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `76`, from a near-perfect permutation of `ℤ_76`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin76 : ∃ L : Fin 76 → Fin 76 → Fin 76,
    IsLatin L ∧ imbalance L = (4 * (76 : ℕ) * ((76 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 76) (by decide)
    ![29, 5, 56, 58, 23, 11, 19, 4, 14, 16, 50, 12, 69, 57, 13, 3, 18, 61, 46, 54, 65, 49, 8, 63,
      6, 72, 75, 44, 31, 0, 66, 39, 64, 25, 20, 38, 70, 17, 32, 60, 35, 48, 74, 59, 71, 37, 7, 21,
      55, 1, 9, 42, 22, 51, 28, 30, 73, 43, 27, 62, 40, 10, 36, 15, 52, 2, 34, 68, 67, 47, 41, 26,
      45, 24, 53, 33]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `79`, from a near-perfect permutation of `ℤ_79`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin79 : ∃ L : Fin 79 → Fin 79 → Fin 79,
    IsLatin L ∧ imbalance L = (4 * (79 : ℕ) * ((79 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 79) (by decide)
    ![0, 3, 68, 10, 50, 53, 9, 12, 22, 19, 26, 47, 70, 51, 8, 40, 46, 77, 32, 33, 66, 21, 57, 1,
      60, 56, 24, 18, 72, 42, 4, 67, 55, 75, 63, 41, 54, 34, 52, 71, 45, 38, 31, 37, 28, 23, 69,
      15, 74, 20, 29, 43, 48, 61, 13, 2, 59, 14, 6, 7, 35, 36, 49, 16, 30, 65, 76, 44, 17, 11, 5,
      62, 25, 64, 39, 78, 27, 73, 58]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- `H1` (odd orders `n ≥ 85`) and `H2` (even orders `n ≥ 82`) together imply the full step:
all 27 admissible orders `1, 4, …, 76, 79` are handled unconditionally by the witnesses above. -/
theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H2 := by
  intro h1 h2 n hn
  by_cases hbig : 82 ≤ n
  · rcases (by omega : n % 6 = 1 ∨ n % 6 = 4) with hodd | heven
    · exact h1 n hodd (by omega)
    · exact h2 n heven hbig
  rcases (by omega : n < 70 ∨ n = 70 ∨ n = 73 ∨ n = 76 ∨ n = 79) with hlt | rfl | rfl | rfl | rfl
  · interval_cases n <;> first
      | omega
      | exact latin1
      | exact latin4
      | exact latin7
      | exact latin10
      | exact latin13
      | exact latin16
      | exact latin19
      | exact latin22
      | exact latin25
      | exact latin28
      | exact latin31
      | exact latin34
      | exact latin37
      | exact latin40
      | exact latin43
      | exact latin46
      | exact latin49
      | exact latin52
      | exact latin55
      | exact latin58
      | exact latin61
      | exact latin64
      | exact latin67
  · exact latin70
  · exact latin73
  · exact latin76
  · exact latin79

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3
