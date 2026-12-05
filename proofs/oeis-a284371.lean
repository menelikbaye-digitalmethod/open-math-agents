import OMAStatements.S_oeis_a284371
import Mathlib

/-!
Proof idea. Write `D v = #0(v) * r - |v|` with `r = (3 + √3)/2`; then `n √3 - a(n)` is
`(1 - √3) * D` of the prefix ending at the `n`-th one. Counting letters gives `D (σ v) = (1 - √3) * D v`. Every prefix of
`σ v` is `σ (prefix of v)` followed by a proper prefix of one image `σ y`, so by induction on
the iterate the discrepancy of a prefix lies in `[-(2+√3), (3+√3)/2]` when the next letter is
`0` and in `[-(1+√3), 2+√3]` when it is `1`. The upper end `2+√3` is never reached (it would
need `#0 = 2` in a prefix of length 1, or make `√3` rational), which gives the strict `-2`.
-/

namespace OMA.P284371

open OMA.S_oeis_a284371

def S (v : List ℕ) : List ℕ := v.flatMap sigma

lemma sigma_ne {y : ℕ} (h : y ≠ 0) : sigma y = [1, 0, 0, 1] := by
  cases y with
  | zero => exact absurd rfl h
  | succ y => rfl

lemma S_cons (y : ℕ) (v : List ℕ) : S (y :: v) = sigma y ++ S v := by
  simp [S, List.flatMap_cons]

lemma S_append (u v : List ℕ) : S (u ++ v) = S u ++ S v := by
  simp [S, List.flatMap_append]

lemma iter_succ (k : ℕ) : iter (k + 1) = S (iter k) := by
  simp only [iter, S]
  rw [Function.iterate_succ_apply']

lemma counts_S (v : List ℕ) :
    (S v).count 0 + 2 * v.count 0 = 2 * v.length ∧
    (S v).length + 3 * v.count 0 = 4 * v.length := by
  induction v with
  | nil => simp [S]
  | cons y v ih =>
    rw [S_cons]
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp [hy]
      omega

noncomputable def Dv (v : List ℕ) : ℝ := (v.count 0 : ℝ) * ((3 + Real.sqrt 3) / 2) - v.length

lemma Dv_append (u v : List ℕ) : Dv (u ++ v) = Dv u + Dv v := by
  simp only [Dv, List.count_append, List.length_append]; push_cast; ring

lemma Dv_S (v : List ℕ) : Dv (S v) = (1 - Real.sqrt 3) * Dv v := by
  obtain ⟨h1, h2⟩ := counts_S v
  have e1 : ((S v).count 0 : ℝ) = 2 * v.length - 2 * v.count 0 := by
    have : (((S v).count 0 + 2 * v.count 0 : ℕ) : ℝ) = ((2 * v.length : ℕ) : ℝ) := by rw [h1]
    push_cast at this; linarith
  have e2 : ((S v).length : ℝ) = 4 * v.length - 3 * v.count 0 := by
    have : (((S v).length + 3 * v.count 0 : ℕ) : ℝ) = ((4 * v.length : ℕ) : ℝ) := by rw [h2]
    push_cast at this; linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Dv]
  rw [e1, e2]
  linear_combination ((v.count 0 : ℝ) / 2) * h3

lemma decomp (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    ∃ m r, m < v.length ∧ r < (sigma (v.getD m 0)).length ∧
      (S v).take j = S (v.take m) ++ (sigma (v.getD m 0)).take r ∧
      (S v).getD j 0 = (sigma (v.getD m 0)).getD r 0 := by
  induction v generalizing j with
  | nil => simp [S] at hj
  | cons y v ih =>
    rw [S_cons] at hj ⊢
    by_cases hsmall : j < (sigma y).length
    · refine ⟨0, j, by simp, by simpa using hsmall, ?_, ?_⟩
      · rw [List.take_append_of_le_length hsmall.le]
        simp [S]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hsmall]
    · push Not at hsmall
      obtain ⟨j', rfl⟩ : ∃ j', j = (sigma y).length + j' := ⟨j - (sigma y).length, by omega⟩
      have hj' : j' < (S v).length := by rw [List.length_append] at hj; omega
      obtain ⟨m, r, h1, h2, h3, h4⟩ := ih j' hj'
      refine ⟨m + 1, r, by simp; omega, by simpa using h2, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (l := sigma y) (by omega),
          Nat.add_sub_cancel_left, h3]
        simp [S_cons, List.append_assoc]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, h4]
        simp

lemma iter_head (k : ℕ) : ∃ t, iter k = 1 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [iter_succ, ht, S_cons]
    exact ⟨[0, 0, 1] ++ S t, rfl⟩

lemma count_lt_length (k : ℕ) : (iter k).count 0 < (iter k).length := by
  obtain ⟨t, ht⟩ := iter_head k
  rw [ht]
  simp only [List.count_cons, List.length_cons]
  have := List.count_le_length (a := 0) (l := t)
  simp
  omega

lemma length_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ]
    have := (counts_S (iter k)).2
    have := count_lt_length k
    omega

lemma iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 0, 1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨S t, ?_⟩
    rw [show iter (k + 1 + 1) = S (iter (k + 1)) from iter_succ (k + 1)]
    conv_rhs => rw [← ht]
    rw [S_append, ← iter_succ k]

lemma iter_prefix_le {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (iter_prefix K)

lemma getD_of_prefix {u w : List ℕ} (h : u <+: w) {j : ℕ} (hj : j < u.length) :
    u.getD j 0 = w.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma A_eq {i K : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K) : A284369 i = (iter K).getD (i - 1) 0 := by
  unfold A284369
  exact getD_of_prefix (iter_prefix_le h2) (by have := length_iter i; omega)

/-! ### The invariant -/

def good (x : ℕ) (d : ℝ) : Prop :=
  if x = 0 then -(2 + Real.sqrt 3) ≤ d ∧ d ≤ (3 + Real.sqrt 3) / 2
  else -(1 + Real.sqrt 3) ≤ d ∧ d ≤ 2 + Real.sqrt 3

lemma disc (k : ℕ) : ∀ j < (iter k).length,
    good ((iter k).getD j 0) (Dv ((iter k).take j)) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm : (0:ℝ) ≤ Real.sqrt 3 - 1 := by linarith
  induction k with
  | zero =>
    intro j hj
    simp [iter] at hj
    subst hj
    simp [good, iter, Dv]
    constructor <;> linarith
  | succ k ih =>
    intro j hj
    rw [iter_succ] at hj ⊢
    obtain ⟨m, r, hmv, hr, htake, hget⟩ := decomp (iter k) j hj
    rw [htake, hget, Dv_append, Dv_S]
    have hIH := ih m hmv
    generalize (iter k).getD m 0 = y at hIH hr ⊢
    generalize Dv ((iter k).take m) = d at hIH ⊢
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.length_cons, List.length_nil] at hr
      obtain rfl : r = 0 := by omega
      simp only [good, if_true] at hIH
      obtain ⟨hL, hU⟩ := hIH
      simp only [good, sigma, List.take_zero, List.getD_cons_zero]
      simp only [show (1:ℕ) ≠ 0 by omega, if_false, Dv, List.count_nil, List.length_nil]
      push_cast
      constructor
      · nlinarith [mul_nonneg hm (sub_nonneg.mpr hU)]
      · nlinarith [mul_nonneg hm (sub_nonneg.mpr hL)]
    · rw [sigma_ne hy] at hr ⊢
      simp only [good, hy, if_false] at hIH
      obtain ⟨hL, hU⟩ := hIH
      simp only [List.length_cons, List.length_nil] at hr
      have hA := mul_nonneg hm (sub_nonneg.mpr hU)
      have hB := mul_nonneg hm (sub_nonneg.mpr hL)
      interval_cases r
      · simp [good, Dv]
        constructor <;> nlinarith
      · simp [good, Dv]
        constructor <;> nlinarith
      · simp [good, Dv]
        constructor <;> nlinarith
      · simp [good, Dv]
        constructor <;> nlinarith

/-! ### Letters and counting -/

lemma letters (k : ℕ) : ∀ x ∈ iter k, x = 0 ∨ x = 1 := by
  cases k with
  | zero => intro x hx; simp [iter] at hx; right; exact hx
  | succ k =>
    rw [iter_succ]
    intro x hx
    simp only [S, List.mem_flatMap] at hx
    obtain ⟨y, -, hy⟩ := hx
    by_cases h0 : y = 0
    · subst h0; simp [sigma] at hy; right; exact hy
    · rw [sigma_ne h0] at hy; simp at hy; omega

lemma count01 (l : List ℕ) (h : ∀ x ∈ l, x = 0 ∨ x = 1) : l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rcases hx with rfl | rfl <;> simp <;> omega

lemma count_eq (b K q : ℕ) (hq : q ≤ K) :
    Nat.count (fun i => 1 ≤ i ∧ A284369 i = b) (q + 1) = ((iter K).take q).count b := by
  induction q with
  | zero => simp [Nat.count_succ]
  | succ q ih =>
    rw [Nat.count_succ, ih (by omega)]
    have hlen := length_iter K
    have hA := A_eq (i := q + 1) (K := K) (by omega) hq
    simp only [Nat.add_sub_cancel] at hA
    rw [List.take_add_one, List.count_append]
    have hq' : q < (iter K).length := by omega
    rw [List.getElem?_eq_getElem hq']
    have hg : (iter K).getD q 0 = (iter K)[q] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']
    by_cases h0 : (iter K)[q] = b
    · have : A284369 (q + 1) = b := by rw [hA, hg, h0]
      simp [this, h0]
    · have : A284369 (q + 1) ≠ b := by rw [hA, hg]; exact h0
      simp [this, h0]

lemma ones_grow (k : ℕ) : 2 ^ k ≤ (iter k).count 1 := by
  have hc := count01 (iter k) (letters k)
  suffices h : 2 ^ k ≤ (iter k).length - (iter k).count 0 by omega
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ]
    obtain ⟨h1, h2⟩ := counts_S (iter k)
    have := List.count_le_length (a := 0) (l := iter k)
    have := ih (count01 (iter k) (letters k))
    rw [pow_succ]
    omega

lemma infinite_ones : (setOf (fun i => 1 ≤ i ∧ A284369 i = 1)).Infinite := by
  intro hfin
  obtain ⟨c, hc⟩ : ∃ c, ∀ N, Nat.count (fun i => 1 ≤ i ∧ A284369 i = 1) N ≤ c :=
    ⟨_, fun N => Nat.count_le_card hfin N⟩
  have hpre : iter c <+: iter ((iter c).length) :=
    iter_prefix_le (by have := length_iter c; omega)
  have heq := count_eq 1 ((iter c).length) ((iter c).length) (le_refl _)
  rw [← List.prefix_iff_eq_take.mp hpre] at heq
  have hz := ones_grow c
  have h2 : c < 2 ^ c := Nat.lt_two_pow_self
  have := hc ((iter c).length + 1)
  omega

end OMA.P284371

open OMA.S_oeis_a284371 OMA.P284371 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284371.main := by
  intro n hn
  have hinf := infinite_ones
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  set p := Nat.nth (fun i => 1 ≤ i ∧ OMA.S_oeis_a284371.A284369 i = 1) (n - 1) with hp
  obtain ⟨hp1, hp0⟩ := hPp
  have hrel := count_eq 1 p (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp1, hcnt] at hrel
  have hlen := length_iter p
  have hnext : (iter p).getD (p - 1) 0 = 1 := hp0
  have hd := disc p (p - 1) (by omega)
  rw [hnext] at hd
  simp only [good, show (1:ℕ) ≠ 0 by omega, if_false, Dv] at hd
  have h01 := count01 ((iter p).take (p - 1)) (fun x hx => letters p x (List.mem_of_mem_take hx))
  rw [List.length_take, min_eq_left (by omega)] at hd h01
  have hzle := List.count_le_length (a := 0) (l := (iter p).take (p - 1))
  rw [List.length_take, min_eq_left (by omega)] at hzle
  generalize ((iter p).take (p - 1)).count 0 = z at hd h01 hzle
  rw [← hrel] at h01
  set s := Real.sqrt 3 with hs
  have h3 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : s < 2 := by
    rw [hs, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨L, hL⟩ : ∃ L, L = p - 1 := ⟨_, rfl⟩
  rw [← hL] at hd h01 hzle
  have hpL : (p : ℝ) = L + 1 := by
    have : p = L + 1 := by omega
    rw [this]; push_cast; ring
  have hnz : (n : ℝ) = L + 1 - z := by
    have : n = L + 1 - z := by omega
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  set d := (z : ℝ) * ((3 + s) / 2) - (L : ℝ) with hdd
  have hne : d ≠ 2 + s := by
    intro h
    by_cases hz2 : z = 2
    · subst hz2
      have : (L : ℝ) = 1 := by rw [hdd] at h; push_cast at h; linarith
      have : L = 1 := by exact_mod_cast this
      omega
    · have hm : ((z : ℤ) - 2) ≠ 0 := by omega
      have hirr : Irrational s := by
        rw [hs]; simpa using Nat.prime_three.irrational_sqrt
      have key : s * (((z : ℤ) - 2 : ℤ) : ℝ) = ((4 + 2 * (L : ℤ) - 3 * (z : ℤ) : ℤ) : ℝ) := by
        push_cast; rw [hdd] at h; linarith
      exact (hirr.mul_intCast hm).ne_int _ key
  obtain ⟨hdL, hdU⟩ := hd
  have hdU' : d < 2 + s := lt_of_le_of_ne hdU hne
  have key : (n : ℝ) * s - p = (1 - s) * (d - 1) := by
    rw [hnz, hpL, hdd]
    linear_combination ((z : ℝ) / 2) * h3
  show -2 < (n : ℝ) * s - (p : ℝ) ∧ (n : ℝ) * s - (p : ℝ) < 3
  rw [key]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hdU')]
  · nlinarith [mul_nonneg (sub_pos.mpr hs1).le (show (0:ℝ) ≤ d + (1 + s) by linarith)]
