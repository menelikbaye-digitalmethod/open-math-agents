import OMAStatements.S_oeis_a198632
import Mathlib

/-!
Proof of Jeffery's conjecture on A198632: w(2q,2k)/2 = A185095(q,k).
Let dd m = det(1 - t J_(m-1)) (dd 0 = 0, dd 1 = 1, dd (m+2) = dd (m+1) - t^2 dd m). The matrix
Af with entries t^|j-i| dd(min+1) dd(n-max) is the adjugate of 1 - t J_n: an entrywise check gives
Af = t J_n Af + dd(n+1) I. Comparing coefficients, the coefficient matrices of Af are
sum_s c_s J_n^(l-s) with c_s the coefficients of dd(n+1), so taking traces
sum_s c_s tr(J_n^(l-s)) = [t^l] e n, e n = sum_i dd(i+1) dd(n-i). Closed forms by recurrence:
[t^(2s)] dd(m+1) = (-1)^s C(m-s,s), [t^(2s)] e n = (n-2s)(-1)^s C(n-s,s), odd coefficients 0.
For n = 2q this is D_q * W = 2 N_q for W the series of w(2q,2k), hence W = 2 N_q / D_q.
-/

namespace OMA.P_oeis_a198632

open Polynomial

/-- dd m = det(1 - t J_(m-1)), with dd 0 = 0. -/
noncomputable def dd : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | (m + 2) => dd (m + 1) - X ^ 2 * dd m

lemma dd_zero : dd 0 = 0 := rfl
lemma dd_one : dd 1 = 1 := rfl
lemma dd_ss (m : ℕ) : dd (m + 2) = dd (m + 1) - X ^ 2 * dd m := rfl
lemma dd_two : dd 2 = 1 := by simp [dd_ss, dd_one, dd_zero]

lemma dd_prod (a b : ℕ) :
    dd (a + 2) * dd (b + 1) - X ^ 2 * dd (a + 1) * dd b = dd (a + b + 2) := by
  induction a generalizing b with
  | zero =>
    rw [dd_two, dd_one, show 0 + b + 2 = b + 2 by omega, dd_ss]; ring
  | succ a ih =>
    have := ih (b + 1)
    rw [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega,
      show a + 1 + b + 2 = a + (b + 1) + 2 by omega, ← this, show a + 3 = (a + 1) + 2 by omega,
      dd_ss (a + 1), dd_ss b]
    ring

lemma coeff_X2_mul_add (p : ℤ[X]) (j : ℕ) : (X ^ 2 * p).coeff (j + 2) = p.coeff j := by
  rw [coeff_X_pow_mul]

lemma coeff_X2_mul_zero (p : ℤ[X]) : (X ^ 2 * p).coeff 0 = 0 := by
  rw [coeff_X_pow_mul']; simp

lemma coeff_X2_mul_one (p : ℤ[X]) : (X ^ 2 * p).coeff 1 = 0 := by
  rw [coeff_X_pow_mul']; simp

lemma dcoef (m : ℕ) : ∀ s : ℕ, (dd (m + 1)).coeff (2 * s) = (-1) ^ s * (Nat.choose (m - s) s : ℤ) ∧
    (dd (m + 1)).coeff (2 * s + 1) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ =>
      intro s
      rw [dd_one]
      rcases s with _ | s
      · refine ⟨by simp, ?_⟩; rw [Polynomial.coeff_one]; simp
      · refine ⟨?_, ?_⟩ <;> rw [Polynomial.coeff_one] <;> simp
    | 1, _ =>
      intro s
      rw [dd_two]
      rcases s with _ | s
      · refine ⟨by simp, ?_⟩; rw [Polynomial.coeff_one]; simp
      · refine ⟨?_, ?_⟩ <;> rw [Polynomial.coeff_one]
        · simp only [show 2 * (s + 1) ≠ 0 by omega, if_false]
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · simp
    | m + 2, ih =>
      intro s
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, dd_ss]
      rcases s with _ | t
      · simp only [mul_zero, coeff_sub, coeff_X2_mul_zero, sub_zero, zero_add, coeff_X2_mul_one]
        refine ⟨?_, (h1 0).2⟩
        simpa using (h1 0).1
      · refine ⟨?_, ?_⟩
        swap
        · rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, coeff_sub, coeff_X2_mul_add,
            ← show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, (h1 (t + 1)).2, (h0 t).2]; simp
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, coeff_sub, coeff_X2_mul_add,
          ← show 2 * (t + 1) = 2 * t + 2 by ring, (h1 (t + 1)).1, (h0 t).1]
        rcases Nat.lt_or_ge m t with h | h
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - (t + 1) < t + 1),
            Nat.choose_eq_zero_of_lt (by omega : m - t < t),
            Nat.choose_eq_zero_of_lt (by omega : m + 2 - (t + 1) < t + 1)]
          simp
        · rw [show m + 1 - (t + 1) = m - t by omega, show m + 2 - (t + 1) = (m - t) + 1 by omega,
            Nat.choose_succ_succ']
          push_cast; ring

/-- e n = trace of the adjugate: sum of the diagonal entries dd(i+1) dd(n-i). -/
noncomputable def e (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, dd (i + 1) * dd (n - i)

lemma e_ss (n : ℕ) : e (n + 2) = e (n + 1) - X ^ 2 * e n + dd (n + 2) := by
  simp only [e]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := n),
    show n + 2 - n = 2 by omega, show n + 2 - (n + 1) = 1 by omega, show n + 1 - n = 1 by omega,
    dd_two, dd_one, Finset.mul_sum]
  have : ∀ i ∈ Finset.range n, dd (i + 1) * dd (n + 2 - i) =
      dd (i + 1) * dd (n + 1 - i) - X ^ 2 * (dd (i + 1) * dd (n - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show n + 2 - i = (n - i) + 2 by omega, show n + 1 - i = (n - i) + 1 by omega, dd_ss]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, show n + 1 + 1 = n + 2 by omega]
  ring

lemma ecoef (n : ℕ) : ∀ s : ℕ,
    (e n).coeff (2 * s) = ((n : ℤ) - 2 * s) * (-1) ^ s * (Nat.choose (n - s) s : ℤ) ∧
    (e n).coeff (2 * s + 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => intro s; rcases s with _ | s <;> simp [e]
    | 1, _ =>
      intro s
      have : e 1 = 1 := by simp [e, dd_one]
      rw [this]
      rcases s with _ | s
      · refine ⟨by simp, ?_⟩; rw [Polynomial.coeff_one]; simp
      · refine ⟨?_, ?_⟩ <;> rw [Polynomial.coeff_one]
        · simp only [show 2 * (s + 1) ≠ 0 by omega, if_false]
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · simp
    | n + 2, ih =>
      intro s
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hd := dcoef (n + 1)
      rw [e_ss]
      rcases s with _ | t
      · simp only [mul_zero, coeff_add, coeff_sub, coeff_X2_mul_zero, sub_zero, zero_add,
          coeff_X2_mul_one]
        refine ⟨?_, by rw [(h1 0).2, (hd 0).2]; simp⟩
        have a1 := (h1 0).1
        have a2 := (hd 0).1
        simp only [mul_zero] at a1 a2
        rw [a1, a2]; push_cast; simp; ring
      · refine ⟨?_, ?_⟩
        swap
        · rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, coeff_add, coeff_sub,
            coeff_X2_mul_add, ← show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, (h1 (t + 1)).2,
            (h0 t).2, (hd (t + 1)).2]; simp
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, coeff_add, coeff_sub, coeff_X2_mul_add,
          ← show 2 * (t + 1) = 2 * t + 2 by ring, (h1 (t + 1)).1, (h0 t).1, (hd (t + 1)).1]
        rcases Nat.lt_or_ge n t with h | h
        · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - (t + 1) < t + 1),
            Nat.choose_eq_zero_of_lt (by omega : n - t < t),
            Nat.choose_eq_zero_of_lt (by omega : n + 2 - (t + 1) < t + 1)]
          simp
        · rw [show n + 1 - (t + 1) = n - t by omega, show n + 2 - (t + 1) = (n - t) + 1 by omega,
            Nat.choose_succ_succ']
          push_cast; ring


/-- The path adjacency matrix in explicit form. -/
def Jm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Entries of the adjugate of 1 - X J_n, on natural indices. -/
noncomputable def Af (n i j : ℕ) : ℤ[X] :=
  if i ≤ j then X ^ (j - i) * dd (i + 1) * dd (n - j) else X ^ (i - j) * dd (j + 1) * dd (n - i)

lemma Af_le {n i j : ℕ} (h : i ≤ j) : Af n i j = X ^ (j - i) * dd (i + 1) * dd (n - j) := by
  simp [Af, h]

lemma Af_gt {n i j : ℕ} (h : j < i) : Af n i j = X ^ (i - j) * dd (j + 1) * dd (n - i) := by
  simp [Af, show ¬ i ≤ j by omega]

lemma row (n i j : ℕ) (hi : i < n) (hj : j < n) :
    Af n i j = X * ((if 1 ≤ i then Af n (i - 1) j else 0) + (if i + 1 < n then Af n (i + 1) j else 0))
      + (if i = j then dd (n + 1) else 0) := by
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨r, rfl⟩ : ∃ r, j = i + 1 + r := ⟨j - i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = i + 1 + r + 1 + b := ⟨n - (i + 1 + r) - 1, by omega⟩
    rw [if_neg (show ¬ i = i + 1 + r by omega), if_pos (show i + 1 < i + 1 + r + 1 + b by omega),
      Af_le (show i ≤ i + 1 + r by omega), Af_le (show i + 1 ≤ i + 1 + r by omega),
      show i + 1 + r - i = r + 1 by omega, show i + 1 + r - (i + 1) = r by omega, add_zero]
    rcases i with _ | i
    · rw [if_neg (by omega), show (0:ℕ) + 1 + 1 = 2 from rfl, dd_two, show (0:ℕ) + 1 = 1 from rfl,
        dd_one]; ring
    · rw [if_pos (by omega), Af_le (by omega), show i + 1 + 1 + r - (i + 1 - 1) = r + 2 by omega,
        show i + 1 - 1 + 1 = i + 1 by omega, show i + 1 + 1 + 1 = (i + 1) + 2 by omega, dd_ss (i + 1)]
      ring
  · subst h
    obtain ⟨b, rfl⟩ : ∃ b, n = i + 1 + b := ⟨n - i - 1, by omega⟩
    have hp := dd_prod i b
    rw [if_pos rfl, Af_le le_rfl, show i + 1 + b + 1 = i + b + 2 by omega, ← hp, Nat.sub_self,
      pow_zero, one_mul, show i + 1 + b - i = b + 1 by omega, dd_ss i]
    have hb : (if i + 1 < i + 1 + b then Af (i + 1 + b) (i + 1) i else 0) =
        X * dd (i + 1) * dd b := by
      rcases b with _ | b
      · rw [if_neg (by omega), dd_zero]; ring
      · rw [if_pos (by omega), Af_gt (by omega), show i + 1 - i = 1 by omega,
          show i + 1 + (b + 1) - (i + 1) = b + 1 by omega]; ring
    have ha : (if 1 ≤ i then Af (i + 1 + b) (i - 1) i else 0) = X * dd i * dd (b + 1) := by
      rcases i with _ | i
      · rw [if_neg (by omega), dd_zero]; ring
      · rw [if_pos (by omega), Af_le (by omega), show i + 1 - (i + 1 - 1) = 1 by omega,
          show i + 1 - 1 + 1 = i + 1 by omega, show i + 1 + 1 + b - (i + 1) = b + 1 by omega]; ring
    rw [ha, hb]; ring
  · obtain ⟨r, rfl⟩ : ∃ r, i = j + 1 + r := ⟨i - j - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = j + 1 + r + 1 + b := ⟨n - (j + 1 + r) - 1, by omega⟩
    rw [if_pos (show 1 ≤ j + 1 + r by omega), if_neg (show ¬ j + 1 + r = j by omega), add_zero,
      Af_gt (show j < j + 1 + r by omega),
      show j + 1 + r - j = r + 1 by omega, show j + 1 + r + 1 + b - (j + 1 + r) = b + 1 by omega]
    have ha : Af (j + 1 + r + 1 + b) (j + 1 + r - 1) j = X ^ r * dd (j + 1) * dd (b + 2) := by
      rcases r with _ | r
      · rw [Af_le (by omega), show j + 1 + 0 - 1 = j by omega, Nat.sub_self,
          show j + 1 + 0 + 1 + b - j = b + 2 by omega]
      · rw [Af_gt (by omega), show j + 1 + (r + 1) - 1 - j = r + 1 by omega,
          show j + 1 + (r + 1) + 1 + b - (j + 1 + (r + 1) - 1) = b + 2 by omega]
    have hb : (if j + 1 + r + 1 < j + 1 + r + 1 + b then Af (j + 1 + r + 1 + b) (j + 1 + r + 1) j
        else 0) = X ^ (r + 2) * dd (j + 1) * dd b := by
      rcases b with _ | b
      · rw [if_neg (by omega), dd_zero]; ring
      · rw [if_pos (by omega), Af_gt (by omega), show j + 1 + r + 1 - j = r + 2 by omega,
          show j + 1 + r + 1 + (b + 1) - (j + 1 + r + 1) = b + 1 by omega]
    rw [ha, hb, dd_ss b]; ring

lemma mulsum (n : ℕ) (i j : Fin n) :
    ∑ k : Fin n, C (Jm n i k) * Af n k j =
      (if 1 ≤ i.val then Af n (i.val - 1) j else 0) + (if i.val + 1 < n then Af n (i.val + 1) j else 0) := by
  show ∑ k : Fin n, C (if i.val + 1 = k.val ∨ k.val + 1 = i.val then (1 : ℤ) else 0) * Af n k j = _
  rw [Fin.sum_univ_eq_sum_range (fun k => C (if i.val + 1 = k ∨ k + 1 = i.val then (1 : ℤ) else 0)
    * Af n k j) n]
  have : ∀ k ∈ Finset.range n, C (if i.val + 1 = k ∨ k + 1 = i.val then (1 : ℤ) else 0) * Af n k j =
      (if (i.val - 1 = k ∧ 1 ≤ i.val) then Af n k j else 0) + (if i.val + 1 = k then Af n k j else 0) := by
    intro k _
    by_cases h1 : i.val + 1 = k
    · rw [if_pos (Or.inl h1), if_neg (by omega), if_pos h1]; simp
    · by_cases h2 : k + 1 = i.val
      · rw [if_pos (Or.inr h2), if_pos (by omega), if_neg h1]; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  congr 1
  by_cases hi : 1 ≤ i.val
  · simp only [hi, and_true, if_true]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  · simp [hi]

lemma Af_coeff_succ (n l : ℕ) (i j : Fin n) :
    (Af n i j).coeff (l + 1) = ∑ k : Fin n, Jm n i k * (Af n k j).coeff l +
      (if i = j then (dd (n + 1)).coeff (l + 1) else 0) := by
  rw [row n i j i.2 j.2, ← mulsum, coeff_add, coeff_X_mul, finsetSum_coeff]
  simp only [coeff_C_mul, Fin.val_inj]
  split_ifs <;> simp

lemma Af_coeff_zero (n : ℕ) (i j : Fin n) :
    (Af n i j).coeff 0 = if i = j then (dd (n + 1)).coeff 0 else 0 := by
  rw [row n i j i.2 j.2, coeff_add, coeff_X_mul_zero, zero_add]
  simp only [Fin.val_inj]
  split_ifs <;> simp

/-- Coefficient matrices of the adjugate. -/
noncomputable def Bc (n l : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => (Af n i j).coeff l

lemma Bc_eq (n l : ℕ) :
    ∑ s ∈ Finset.range (l + 1), (dd (n + 1)).coeff s • Jm n ^ (l - s) = Bc n l := by
  induction l with
  | zero =>
    ext i j
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, Matrix.smul_apply,
      Matrix.one_apply, Bc, Af_coeff_zero, smul_eq_mul]
    split_ifs <;> simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have : ∀ s ∈ Finset.range (l + 1), (dd (n + 1)).coeff s • Jm n ^ (l + 1 - s) =
        Jm n * ((dd (n + 1)).coeff s • Jm n ^ (l - s)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [show l + 1 - s = (l - s) + 1 by omega, pow_succ', Matrix.mul_smul]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Bc,
      Af_coeff_succ, smul_eq_mul]
    split_ifs <;> simp

lemma trace_Bc (n l : ℕ) : Matrix.trace (Bc n l) = (e n).coeff l := by
  simp only [Matrix.trace, Matrix.diag, Bc, e, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => (Af n i i).coeff l) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Af_le le_rfl, Nat.sub_self, pow_zero, one_mul]

lemma newton (n l : ℕ) :
    ∑ s ∈ Finset.range (l + 1), (dd (n + 1)).coeff s * Matrix.trace (Jm n ^ (l - s)) =
      (e n).coeff l := by
  rw [← trace_Bc, ← Bc_eq, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]

lemma J_eq (n : ℕ) : OMA.S_oeis_a198632.J n = Jm n := by
  ext i j
  unfold OMA.S_oeis_a198632.J Jm
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · rw [if_pos (SimpleGraph.pathGraph_adj.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (SimpleGraph.pathGraph_adj.mp h')), if_neg h]


lemma sum_even_odd (f : ℕ → ℤ) (k : ℕ) :
    ∑ s ∈ Finset.range (2 * k + 1), f s =
      ∑ a ∈ Finset.range (k + 1), f (2 * a) + ∑ a ∈ Finset.range k, f (2 * a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    simp only [Finset.sum_range_succ]
    ring

open OMA.S_oeis_a198632 in
lemma walk_rec (q k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), (-1) ^ a * (Nat.choose (2 * q - a) a : ℤ) * w (2 * q) (2 * (k - a)) =
      ((2 * q : ℕ) - 2 * k : ℤ) * (-1) ^ k * (Nat.choose (2 * q - k) k : ℤ) := by
  have h := newton (2 * q) (2 * k)
  rw [sum_even_odd (fun s => (dd (2 * q + 1)).coeff s * Matrix.trace (Jm (2 * q) ^ (2 * k - s))),
    (ecoef (2 * q) k).1] at h
  rw [← h]
  have hodd : ∑ a ∈ Finset.range k,
      (dd (2 * q + 1)).coeff (2 * a + 1) * Matrix.trace (Jm (2 * q) ^ (2 * k - (2 * a + 1))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(dcoef (2 * q) a).2, zero_mul]
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [(dcoef (2 * q) a).1, w, J_eq, show 2 * (k - a) = 2 * k - 2 * a by omega]

lemma coeff_D (q a : ℕ) :
    PowerSeries.coeff a (OMA.S_oeis_a198632.D q) = (-1) ^ a * (Nat.choose (2 * q - a) a : ℚ) := by
  rw [OMA.S_oeis_a198632.D, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma coeff_N (q a : ℕ) :
    PowerSeries.coeff a (OMA.S_oeis_a198632.N q) =
      ((q : ℚ) - a) * (-1) ^ a * (Nat.choose (2 * q - a) a : ℚ) := by
  rw [OMA.S_oeis_a198632.N, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rcases Nat.lt_or_ge q a with h' | h'
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [show a = q by omega]; simp

open OMA.S_oeis_a198632 in
theorem final : ∀ q k : ℕ, 1 ≤ q → ((w (2 * q) (2 * k) : ℤ) : ℚ) / 2 = A185095 q k := by
  intro q k _
  set W : PowerSeries ℚ := PowerSeries.mk fun k => ((w (2 * q) (2 * k) : ℤ) : ℚ) with hW
  have hmul : W * D q = PowerSeries.C (2 : ℚ) * N q := by
    ext m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_C_mul, coeff_N]
    have h := walk_rec q m
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] at h'
    rw [← Finset.sum_range_reflect] at h'
    have : ∀ a ∈ Finset.range (m + 1),
        PowerSeries.coeff a W * PowerSeries.coeff (m - a) (D q) =
          (-1) ^ (m + 1 - 1 - a) * ((Nat.choose (2 * q - (m + 1 - 1 - a)) (m + 1 - 1 - a) : ℕ) : ℚ) *
            ((w (2 * q) (2 * (m - (m + 1 - 1 - a))) : ℤ) : ℚ) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [hW, PowerSeries.coeff_mk, coeff_D, show m + 1 - 1 - a = m - a by omega,
        show m - (m - a) = a by omega]
      ring
    rw [Finset.sum_congr rfl this, h']
    push_cast
    ring
  have hc : PowerSeries.constantCoeff (D q) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_D]; simp
  have hW2 : W = PowerSeries.C (2 : ℚ) * N q * (D q)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hc).mpr hmul
  have := congrArg (PowerSeries.coeff k) hW2
  rw [hW, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul] at this
  rw [A185095, this]
  ring

end OMA.P_oeis_a198632

theorem OMA.solution : type_of% @OMA.S_oeis_a198632.main := OMA.P_oeis_a198632.final
