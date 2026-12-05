import OMAReductions.R_oeis_a085265_R1
import Mathlib

/-! A085265, finite range 14 ≤ n < 10^6: every such n is a positive squarefree number plus a
positive square. Proof by a kernel-evaluated bitset sieve (no native evaluation): `mask` is a
natural number whose bit s is set whenever s = 0 or s < 10^6 is not squarefree (an OR of the
repunits (2^(m c) - 1)/(2^m - 1), m = d^2, 2 ≤ d ≤ 999, whose bits are the multiples of m);
`badk k` marks the n for which n - k^2 is not a usable squarefree part; the AND over k = 1..14
has no bit set in [14, 10^6), which the kernel checks with GMP-accelerated arithmetic. The
soundness lemmas (bits of a geometric sum, bits of folded OR/AND) are proved in general. -/

namespace A085265H1

def rep (m c : ℕ) : ℕ := (2 ^ (m * c) - 1) / (2 ^ m - 1)

def N : ℕ := 10 ^ 6

def mask : ℕ :=
  (List.range 998).foldl
    (fun acc d => acc ||| rep ((d+2)*(d+2)) ((N + (d+2)*(d+2) - 1) / ((d+2)*(d+2)))) 0

def badk (k : ℕ) : ℕ := (mask <<< (k*k)) ||| (2 ^ (k*k) - 1)

def allBad : ℕ := (List.range 14).foldl (fun acc k => acc &&& badk (k+1)) (2 ^ N - 1)

set_option maxRecDepth 100000 in
theorem allBad_eq : allBad >>> 14 = 0 := by decide +kernel

theorem rep_eq_sum (m c : ℕ) (hm : 1 ≤ m) : rep m c = ∑ k ∈ Finset.range c, (2 ^ m) ^ k := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [Nat.geomSum_eq h2, rep, pow_mul]

theorem sum_lt (m c : ℕ) (hm : 1 ≤ m) : ∑ k ∈ Finset.range c, (2 ^ m) ^ k < (2 ^ m) ^ c := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.pos_of_ne_zero (pow_ne_zero c (by positivity : (2 ^ m) ≠ 0))]

theorem testBit_sum (m : ℕ) (hm : 1 ≤ m) (c j : ℕ) (hj : j < c) :
    (∑ k ∈ Finset.range c, (2 ^ m) ^ k).testBit (m * j) = true := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [Finset.sum_range_succ, add_comm, ← pow_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left h hm)]
      exact ih h
    · subst h
      rw [Nat.testBit_two_pow_add_eq]
      have := sum_lt m j hm
      rw [← pow_mul] at this
      rw [Nat.testBit_lt_two_pow this]
      rfl

theorem testBit_rep (m c s : ℕ) (hm : 1 ≤ m) (hd : m ∣ s) (hs : s < m * c) :
    (rep m c).testBit s = true := by
  obtain ⟨j, rfl⟩ := hd
  rw [rep_eq_sum m c hm]
  exact testBit_sum m hm c j (Nat.lt_of_mul_lt_mul_left hs)

theorem testBit_foldl_or {α : Type} (f : α → ℕ) (L : List α) (a s : ℕ) :
    (L.foldl (fun acc d => acc ||| f d) a).testBit s = (a.testBit s || L.any (fun d => (f d).testBit s)) := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [ih, Bool.or_assoc]

theorem testBit_foldl_and {α : Type} (f : α → ℕ) (L : List α) (a s : ℕ) :
    (L.foldl (fun acc d => acc &&& f d) a).testBit s = (a.testBit s && L.all (fun d => (f d).testBit s)) := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [ih, Bool.and_assoc]

theorem mask_spec (s : ℕ) (hs : s < N) (h : s = 0 ∨ ¬ Squarefree s) : mask.testBit s = true := by
  have key : ∃ d, 2 ≤ d ∧ d * d ∣ s := by
    rcases h with h | h
    · exact ⟨2, le_rfl, by subst h; exact dvd_zero _⟩
    · by_cases h0 : s = 0
      · exact ⟨2, le_rfl, by subst h0; exact dvd_zero _⟩
      · rw [Squarefree] at h
        push Not at h
        obtain ⟨x, hx, hu⟩ := h
        rw [Nat.isUnit_iff] at hu
        have : x ≠ 0 := by
          rintro rfl
          simp at hx
          exact h0 hx
        exact ⟨x, by omega, hx⟩
  obtain ⟨d, hd2, hdvd⟩ := key
  by_cases h0 : s = 0
  · subst h0
    rw [mask, testBit_foldl_or]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨0, by simp, ?_⟩
    apply testBit_rep _ _ _ (by norm_num) (dvd_zero _)
    norm_num [N]
  have hle : d * d ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
  have hd : d < 1000 := by
    by_contra hc
    push Not at hc
    have : 1000 * 1000 ≤ d * d := Nat.mul_le_mul hc hc
    have hN : N = 1000 * 1000 := by norm_num [N]
    omega
  rw [mask, testBit_foldl_or]
  simp only [Bool.or_eq_true, List.any_eq_true]
  right
  refine ⟨d - 2, by simp; omega, ?_⟩
  have e : d - 2 + 2 = d := by omega
  rw [e]
  have hpos : 1 ≤ d * d := by nlinarith
  apply testBit_rep _ _ _ hpos hdvd
  have h1 := Nat.div_add_mod (N + d * d - 1) (d * d)
  have h2 := Nat.mod_lt (N + d * d - 1) (show 0 < d * d by omega)
  omega

theorem cover_lemma (f : ℕ → ℕ) (L : List ℕ) (M n : ℕ) (hn : n < M)
    (h : (L.foldl (fun acc k => acc &&& f k) (2 ^ M - 1)).testBit n = false) :
    ∃ k ∈ L, (f k).testBit n = false := by
  rw [testBit_foldl_and, Nat.testBit_two_pow_sub_one] at h
  simp only [hn, decide_true, Bool.true_and] at h
  rw [List.all_eq_false] at h
  obtain ⟨k, hk, hk2⟩ := h
  exact ⟨k, hk, by simpa using hk2⟩

theorem bad_lemma (mk j n : ℕ) (h : ((mk <<< j) ||| (2 ^ j - 1)).testBit n = false) :
    j ≤ n ∧ mk.testBit (n - j) = false := by
  rw [Nat.testBit_lor, Bool.or_eq_false_iff, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one] at h
  obtain ⟨h1, h2⟩ := h
  have hge : j ≤ n := by simpa using h2
  simp only [ge_iff_le, hge, decide_true, Bool.true_and] at h1
  exact ⟨hge, h1⟩

theorem H1' : ∀ n : ℕ, 14 ≤ n → n < 10 ^ 6 →
    ∃ s k : ℕ, 1 ≤ s ∧ Squarefree s ∧ 1 ≤ k ∧ s + k ^ 2 = n := by
  intro n h14 hn
  have hnN : n < N := hn
  have h0 : allBad.testBit n = false := by
    have := congrArg (fun x => x.testBit (n - 14)) allBad_eq
    simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rwa [show 14 + (n - 14) = n by omega] at this
  obtain ⟨k, -, hk⟩ := cover_lemma (fun k => badk (k+1)) (List.range 14) N n hnN h0
  obtain ⟨hge, h1⟩ := bad_lemma mask ((k+1)*(k+1)) n hk
  have hsN : n - (k+1)*(k+1) < N := by omega
  refine ⟨n - (k+1)*(k+1), k+1, ?_, ?_, by omega, ?_⟩
  · by_contra hc
    have : n - (k+1)*(k+1) = 0 := by omega
    rw [mask_spec _ hsN (Or.inl this)] at h1
    exact absurd h1 (by simp)
  · by_contra hc
    rw [mask_spec _ hsN (Or.inr hc)] at h1
    exact absurd h1 (by simp)
  · rw [pow_two]; omega

end A085265H1

theorem OMA.solution : OMA.R_oeis_a085265_R1.H1 := by
  intro n h14 hn
  exact A085265H1.H1' n h14 hn
