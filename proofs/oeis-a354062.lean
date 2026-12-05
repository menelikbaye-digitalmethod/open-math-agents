import OMAStatements.S_oeis_a354062
import Mathlib

/-!
Disproof of the conjecture in OEIS A354062 (k = 5, n = 32): a(32) is not divisible by
F_5 = 2^32 + 1 = 641 * 6700417, because a(32) is not divisible by 641.

Write T(m) = Sum_{i >= 0} i^m / 3^i and D(m, j) for the j-th forward difference of i ↦ i^m
at 0, an integer that vanishes for j > m. Newton's formula i^m = Sum_j C(i, j) D(m, j) and
Sum_i C(i, j) / 3^i = 3 / 2^(j+1) give, for every N >= m,
  2^(N+1) T(m) = W(m, N) := Sum_{j <= N} D(m, j) * 3 * 2^(N-j),
an integer. With M = 2^32 we have a(32) = T(M).
* Mod 641: i^M = i^256 for every i (Fermat, since M = 256 + 640 * 6710886), and D(m, j) is an
  integer combination of the values i^m, so W(M, M) = W(256, M) mod 641.
* W(256, M) = 2^(M - 256) * W(256, 256), both sides being 2^(M+1) T(256).
* W(256, 256) = 129 mod 641, a kernel computation by iterated differences of the list
  of values i^256 mod 641 (`wsum`).
So if a(32) = (2^32 + 1) * c then 0 = 2^(M+1) * (2^32+1) * c = W(M, M) = 2^(M-256) * 129 mod 641,
which is false.
-/

namespace OMA.A354062Disproof

open Finset

/-- D(m, j): the j-th forward difference of i ↦ i^m at 0. -/
noncomputable def D (m j : ℕ) : ℤ := (fwdDiff 1)^[j] (fun i : ℕ => (i : ℤ) ^ m) 0

theorem D_eq_sum (m j : ℕ) :
    D m j = ∑ k ∈ range (j + 1), ((-1 : ℤ) ^ (j - k) * j.choose k) * (k : ℤ) ^ m := by
  unfold D
  rw [fwdDiff_iter_eq_sum_shift]
  simp

theorem D_eq_zero {m j : ℕ} (h : m < j) : D m j = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  rw [D_eq_sum]
  simpa using h1

theorem newton (m N i : ℕ) (hN : m ≤ N) :
    ((i : ℤ) ^ m) = ∑ j ∈ range (N + 1), (i.choose j : ℤ) * D m j := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun i : ℕ => (i : ℤ) ^ m) i 0
  simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  rw [h]
  have e1 : ∑ j ∈ range (i + 1), (i.choose j : ℤ) * D m j
      = ∑ j ∈ range (i + N + 1), (i.choose j : ℤ) * D m j := by
    apply sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have e2 : ∑ j ∈ range (N + 1), (i.choose j : ℤ) * D m j
      = ∑ j ∈ range (i + N + 1), (i.choose j : ℤ) * D m j := by
    apply sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [D_eq_zero (by omega)]; simp
  rw [e2, ← e1]
  rfl

theorem hasSum_choose (j : ℕ) :
    HasSum (fun i : ℕ => (i.choose j : ℝ) * (1 / 3 : ℝ) ^ i) (3 / 2 ^ (j + 1)) := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hr).mul_left ((1 / 3 : ℝ) ^ j)
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ i ∈ range j, (i.choose j : ℝ) * (1 / 3 : ℝ) ^ i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp
  rw [hz, sub_zero]
  have e1 : (3 : ℝ) / 2 ^ (j + 1) = (1 / 3) ^ j * (1 / (1 - 1 / 3) ^ (j + 1)) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, div_pow, div_pow, one_pow]
    field_simp
    ring
  have hf : (fun n : ℕ => (((n + j).choose j : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n + j))
      = fun n : ℕ => (1 / 3 : ℝ) ^ j * ((((n + j).choose j : ℕ) : ℝ) * (1 / 3) ^ n) := by
    funext n
    rw [pow_add]; ring
  show HasSum (fun n : ℕ => (((n + j).choose j : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n + j)) _
  rw [hf, e1]
  exact h

theorem key (m N : ℕ) (hN : m ≤ N) (i : ℕ) : ((i : ℝ) ^ m) * (1 / 3 : ℝ) ^ i
    = ∑ j ∈ range (N + 1), (D m j : ℝ) * ((i.choose j : ℝ) * (1 / 3 : ℝ) ^ i) := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (newton m N i hN)
  simp only [Int.cast_pow, Int.cast_natCast, Int.cast_sum, Int.cast_mul] at this
  rw [this, sum_mul]
  apply sum_congr rfl
  intro j _
  ring

/-- The series T(m) = Sum_i i^m / 3^i, expressed with N >= m forward differences. -/
theorem hasSum_T (m N : ℕ) (hN : m ≤ N) :
    HasSum (fun i : ℕ => ((i : ℝ) ^ m) * (1 / 3 : ℝ) ^ i)
      (∑ j ∈ range (N + 1), (D m j : ℝ) * (3 / 2 ^ (j + 1))) := by
  have h := hasSum_sum (s := range (N + 1)) (fun j _ => (hasSum_choose j).mul_left (D m j : ℝ))
  have hf : (fun i : ℕ => ((i : ℝ) ^ m) * (1 / 3 : ℝ) ^ i)
      = fun i : ℕ => ∑ j ∈ range (N + 1), (D m j : ℝ) * ((i.choose j : ℝ) * (1 / 3 : ℝ) ^ i) :=
    funext (key m N hN)
  rw [hf]
  exact h

/-- W(m, N) = Sum_{j <= N} D(m, j) * 3 * 2^(N - j). -/
noncomputable def W (m N : ℕ) : ℤ := ∑ j ∈ range (N + 1), D m j * 3 * 2 ^ (N - j)

theorem W_eq (m N : ℕ) :
    ((W m N : ℤ) : ℝ) = 2 ^ (N + 1) * ∑ j ∈ range (N + 1), (D m j : ℝ) * (3 / 2 ^ (j + 1)) := by
  unfold W
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have : (2 : ℝ) ^ (N + 1) = 2 ^ (N - j) * 2 ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

theorem a_eq (n N : ℕ) (hN : 2 ^ n ≤ N) :
    OMA.S_oeis_a354062.a n = ∑ j ∈ range (N + 1), (D (2 ^ n) j : ℝ) * (3 / 2 ^ (j + 1)) := by
  have h := hasSum_T (2 ^ n) N hN
  rw [← hasSum_nat_add_iff' 1] at h
  have hz : (0 : ℝ) ^ (2 ^ n) = 0 := zero_pow (by positivity)
  simp only [range_one, sum_singleton, CharP.cast_eq_zero] at h
  rw [hz, zero_mul, sub_zero] at h
  unfold OMA.S_oeis_a354062.a
  rw [← h.tsum_eq]
  congr 1
  funext k
  push_cast
  rw [one_div_pow]
  ring

/-- The cast of D(m, j) to ZMod 641 is the forward difference of i ↦ i^m mod 641. -/
theorem D_cast (m j : ℕ) :
    ((D m j : ℤ) : ZMod 641) = (fwdDiff 1)^[j] (fun i : ℕ => (i : ZMod 641) ^ m) 0 := by
  rw [D_eq_sum, fwdDiff_iter_eq_sum_shift]
  push_cast
  apply sum_congr rfl
  intro k _
  simp [zsmul_eq_mul]

instance : Fact (Nat.Prime 641) := ⟨by norm_num⟩

theorem fermat (i : ℕ) : (i : ZMod 641) ^ (2 ^ 32) = (i : ZMod 641) ^ 256 := by
  by_cases h : (i : ZMod 641) = 0
  · rw [h]; simp
  · have h1 := ZMod.pow_card_sub_one_eq_one h
    rw [show (2 : ℕ) ^ 32 = 256 + 640 * 6710886 by norm_num, pow_add, pow_mul]
    norm_num at h1
    rw [h1]; simp

/-- One step of differences of a list of values. -/
def dl {R : Type} [Sub R] (l : List R) : List R := List.zipWith (fun a b => b - a) l l.tail

/-- Weighted sum of the heads of the iterated difference lists. -/
def wsum {R : Type} [CommRing R] : ℕ → List R → R
  | 0, _ => 0
  | j + 1, l => l.headD 0 * 3 * 2 ^ j + wsum j (dl l)

theorem wsum_eq {R : Type} [CommRing R] (n : ℕ) (l : List R) :
    wsum n l = ∑ t ∈ range n, (dl^[t] l).headD 0 * 3 * 2 ^ (n - 1 - t) := by
  induction n generalizing l with
  | zero => simp [wsum]
  | succ n ih =>
    rw [wsum, ih, sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl
      intro t ht
      congr 2
      omega

theorem dl_map {R : Type} [CommRing R] (g : ℕ → R) (n : ℕ) :
    dl ((List.range (n + 1)).map g) = (List.range n).map (fwdDiff 1 g) := by
  apply List.ext_getElem
  · simp [dl]
  · intro i h1 h2
    simp [dl, fwdDiff, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getElem_tail]

theorem dl_iter {R : Type} [CommRing R] (j : ℕ) :
    ∀ (g : ℕ → R) (n : ℕ),
      dl^[j] ((List.range (n + j)).map g) = (List.range n).map ((fwdDiff 1)^[j] g) := by
  induction j with
  | zero => intro g n; simp
  | succ j ih =>
    intro g n
    rw [Function.iterate_succ_apply, show n + (j + 1) = (n + j) + 1 by omega, dl_map, ih,
      Function.iterate_succ_apply]

theorem W256 : ((W 256 256 : ℤ) : ZMod 641) = 129 := by
  have hc : wsum 257 ((List.range 257).map (fun i : ℕ => ((i : ZMod 641) ^ 256))) = 129 := by
    decide +kernel
  rw [← hc, wsum_eq]
  unfold W
  push_cast
  apply sum_congr rfl
  intro t ht
  have ht' : t < 257 := mem_range.mp ht
  rw [D_cast]
  have := dl_iter t (fun i : ℕ => ((i : ZMod 641) ^ 256)) (257 - t)
  rw [show 257 - t + t = 257 by omega] at this
  rw [this]
  obtain ⟨u, hu⟩ : ∃ u, 257 - t = u + 1 := ⟨256 - t, by omega⟩
  rw [hu, List.range_succ_eq_map]
  simp only [List.map_cons, List.headD_cons]

theorem W_big : ((W (2 ^ 32) (2 ^ 32) : ℤ) : ZMod 641) = ((W 256 (2 ^ 32) : ℤ) : ZMod 641) := by
  have hf : (fun i : ℕ => (i : ZMod 641) ^ (2 ^ 32)) = fun i : ℕ => (i : ZMod 641) ^ 256 :=
    funext fermat
  unfold W
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  apply sum_congr rfl
  intro j _
  rw [D_cast, D_cast, hf]

theorem W_shift : W 256 (2 ^ 32) = 2 ^ (2 ^ 32 - 256) * W 256 256 := by
  have h1 := (hasSum_T 256 (2 ^ 32) (by norm_num)).unique (hasSum_T 256 256 le_rfl)
  have e : ((W 256 (2 ^ 32) : ℤ) : ℝ) = ((2 ^ (2 ^ 32 - 256) * W 256 256 : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, W_eq, W_eq, h1, ← mul_assoc, ← pow_add,
      show 2 ^ 32 - 256 + (256 + 1) = 2 ^ 32 + 1 by norm_num]
  exact_mod_cast e

end OMA.A354062Disproof

open OMA.A354062Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354062.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 5 32 (by norm_num)
  rw [a_eq 32 (2 ^ 32) le_rfl] at hc
  have hW : W (2 ^ 32) (2 ^ 32) = 2 ^ (2 ^ 32 + 1) * ((2 ^ 2 ^ 5 + 1 : ℕ) * c) := by
    have e := W_eq (2 ^ 32) (2 ^ 32)
    rw [hc] at e
    apply Int.cast_injective (α := ℝ)
    rw [e, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  have h0 : ((W (2 ^ 32) (2 ^ 32) : ℤ) : ZMod 641) = 0 := by
    have : ((2 ^ 2 ^ 5 + 1 : ℕ) : ZMod 641) = 0 := by decide
    rw [hW, Int.cast_mul, Int.cast_mul, Int.cast_natCast, this, zero_mul, mul_zero]
  rw [W_big, W_shift, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, W256] at h0
  have h2 : (2 : ZMod 641) ^ (2 ^ 32 - 256) ≠ 0 := pow_ne_zero _ (by decide)
  have h3 : (129 : ZMod 641) ≠ 0 := by decide
  exact mul_ne_zero h2 h3 h0
