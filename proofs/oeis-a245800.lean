import OMAStatements.S_oeis_a245800
import Mathlib

/-!
# OEIS A245800: with threshold log(phi) the greedy harmonic-block sequence is the Fibonacci sequence

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Invariant: before term n, exactly F(n+1) - 1 reciprocals have been used, so the next block starts at
A = F(n+1); with B = F(n+2) the claim is that sum_{j=A}^{B-1} 1/j >= log(phi) > sum_{j=A}^{B-2} 1/j,
for n >= 2 (n = 1 is direct: 0 < log(phi) < 1). Tools: 1/j < log(j/(j-1)) and log((j+1)/j) < (1/j +
1/(j+1))/2; |B^2 - AB - A^2| = 1, hence |B - phi A| = 1/(B + (phi-1)A) < 1/(2A) <= 1/4 < 2 - phi.
Upper side: the shortened sum is at most log((B-2)/(A-1)), and B - 2 < phi (A - 1). Lower side: the
full sum exceeds log(B/A) + (B-A)/(2AB); if B/A < phi then log(phi) - log(B/A) = log(1 + (phi A -
B)/B) < (phi A - B)/B < 1/(2AB) <= (B-A)/(2AB).
-/

open OMA.S_oeis_a245800

namespace OMA.A245800Proof

lemma phi_bounds : (3 : ℝ) / 2 < Real.goldenRatio ∧ Real.goldenRatio < 7 / 4 := by
  have h := Real.goldenRatio_sq
  have hp := Real.one_lt_goldenRatio
  constructor <;> nlinarith

lemma log_phi_pos : 0 < Real.log Real.goldenRatio :=
  Real.log_pos Real.one_lt_goldenRatio

lemma log_phi_lt_one : Real.log Real.goldenRatio < 1 := by
  have h := Real.log_le_sub_one_of_pos Real.goldenRatio_pos
  have := Real.goldenRatio_lt_two
  linarith

lemma log_trapezoid {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ (y - 1 / y) / 2 := by
  let f : ℝ → ℝ := fun x => (x - 1 / x) / 2 - Real.log x
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
    have hx0 : x ≠ 0 := by linarith
    convert (((hasDerivAt_id x).sub
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0)).div_const 2).sub
      (Real.hasDerivAt_log hx0) using 1 <;>
      first | rfl | (simp only [id_eq]; field_simp; ring)
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      positivity
  have h := hm (show (1 : ℝ) ∈ Set.Ici 1 by simp) hy hy
  dsimp [f] at h
  norm_num at h
  simpa only [one_div] using h

lemma log_step_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
  rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx)] at h
  convert h using 1
  field_simp
  ring

lemma log_step_upper {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ (1 / x + 1 / (x + 1)) / 2 := by
  have hx1 : 0 < x + 1 := by linarith
  have h := log_trapezoid (y := (x + 1) / x) ((le_div_iff₀ hx).2 (by linarith))
  rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx)] at h
  convert h using 1
  field_simp
  ring

lemma block_zero (s : ℕ) : blockSum s 0 = 0 := by simp [blockSum]

lemma block_succ (s k : ℕ) :
    blockSum s (k + 1) = blockSum s k + 1 / ((s : ℝ) + k + 1) := by
  simp [blockSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]

lemma block_mono (s : ℕ) : Monotone (blockSum s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [block_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma block_upper (s k : ℕ) (hs : 0 < s) :
    blockSum s k ≤ Real.log ((s : ℝ) + k) - Real.log s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  induction k with
  | zero => simp [block_zero]
  | succ k ih =>
    have hx : (0 : ℝ) < s + k := by positivity
    have h := log_step_lower hx
    rw [block_succ]
    push_cast
    simp only [add_assoc] at h ih ⊢
    linarith

lemma block_lower (s k : ℕ) :
    Real.log ((s : ℝ) + 1 + k) - Real.log ((s : ℝ) + 1) +
      (1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 1 + k)) / 2 ≤ blockSum s k := by
  induction k with
  | zero => simp [block_zero]
  | succ k ih =>
    have hx : (0 : ℝ) < s + 1 + k := by positivity
    have h := log_step_upper hx
    rw [block_succ]
    push_cast
    have he : (s : ℝ) + k + 1 = s + 1 + k := by ring
    rw [he]
    simp only [add_assoc] at h ih ⊢
    linarith

lemma cassini (n : ℕ) :
    (((Nat.fib (n + 2) : ℝ) ^ 2 - (Nat.fib (n + 1) : ℝ) * Nat.fib (n + 2) -
      (Nat.fib (n + 1) : ℝ) ^ 2) ^ 2) = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hf : (Nat.fib (n + 1 + 2) : ℝ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    change ((Nat.fib (n + 1 + 2) : ℝ) ^ 2 -
      (Nat.fib (n + 2) : ℝ) * Nat.fib (n + 1 + 2) - (Nat.fib (n + 2) : ℝ) ^ 2) ^ 2 = 1
    rw [hf]
    nlinarith [sq_nonneg ((Nat.fib (n + 2) : ℝ) ^ 2 -
      (Nat.fib (n + 1) : ℝ) * Nat.fib (n + 2) - (Nat.fib (n + 1) : ℝ) ^ 2)]

lemma endpoint_error {A B : ℝ} (hA : 2 ≤ A) (hBA : 3 * A ≤ 2 * B)
    (hq : (B ^ 2 - A * B - A ^ 2) ^ 2 = 1) :
    |B - Real.goldenRatio * A| < 1 / (2 * A) := by
  have hA0 : 0 < A := by linarith
  have hp := phi_bounds.1
  have hd : 2 * A < B + (Real.goldenRatio - 1) * A := by nlinarith
  have hd0 : 0 < B + (Real.goldenRatio - 1) * A := by linarith
  have hf : (B - Real.goldenRatio * A) * (B + (Real.goldenRatio - 1) * A) =
      B ^ 2 - A * B - A ^ 2 := by
    linear_combination -A ^ 2 * Real.goldenRatio_sq
  have hqabs : |B ^ 2 - A * B - A ^ 2| = 1 := by
    nlinarith [sq_abs (B ^ 2 - A * B - A ^ 2), abs_nonneg (B ^ 2 - A * B - A ^ 2)]
  have heq : |B - Real.goldenRatio * A| * (B + (Real.goldenRatio - 1) * A) = 1 := by
    rw [← abs_of_pos hd0, ← abs_mul, hf, hqabs]
  have hepos : 0 < |B - Real.goldenRatio * A| := by
    have := abs_nonneg (B - Real.goldenRatio * A)
    by_contra hn
    have hz : |B - Real.goldenRatio * A| = 0 := by linarith
    rw [hz, zero_mul] at heq
    norm_num at heq
  apply (lt_div_iff₀ (by positivity : 0 < 2 * A)).2
  calc
    |B - Real.goldenRatio * A| * (2 * A) <
        |B - Real.goldenRatio * A| * (B + (Real.goldenRatio - 1) * A) :=
      mul_lt_mul_of_pos_left hd hepos
    _ = 1 := heq

lemma full_log_bound {A B : ℝ} (hA : 2 ≤ A) (hgap : 1 ≤ B - A)
    (he : |B - Real.goldenRatio * A| < 1 / (2 * A)) :
    Real.log Real.goldenRatio ≤ Real.log B - Real.log A + (1 / A - 1 / B) / 2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have herr : (Real.goldenRatio * A - B) * (2 * A) < 1 := by
    have hab := neg_le_abs (B - Real.goldenRatio * A)
    have he' := (lt_div_iff₀ (by positivity : 0 < 2 * A)).1 he
    nlinarith
  have hc : Real.goldenRatio * A / B - 1 ≤ (1 / A - 1 / B) / 2 := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < 2 * A * B)).mp
    field_simp
    dsimp only [Real.goldenRatio] at herr
    nlinarith
  have hl := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos Real.goldenRatio_pos hA0) hB0)
  rw [Real.log_div (ne_of_gt (mul_pos Real.goldenRatio_pos hA0)) (ne_of_gt hB0),
    Real.log_mul Real.goldenRatio_ne_zero (ne_of_gt hA0)] at hl
  linarith

lemma short_log_bound {A B : ℝ} (hA : 2 ≤ A) (hgap : 1 ≤ B - A)
    (he : |B - Real.goldenRatio * A| < 1 / (2 * A)) :
    Real.log (B - 2) - Real.log (A - 1) < Real.log Real.goldenRatio := by
  have hA0 : 0 < A - 1 := by linarith
  have hB0 : 0 < B - 2 := by linarith
  have hquarter : |B - Real.goldenRatio * A| < 1 / 4 := by
    apply he.trans_le
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * A) (by norm_num : (0 : ℝ) < 4)).2
    linarith
  have hratio : (B - 2) / (A - 1) < Real.goldenRatio := by
    apply (div_lt_iff₀ hA0).2
    have := le_abs_self (B - Real.goldenRatio * A)
    have := phi_bounds.2
    nlinarith
  have h := Real.log_lt_log (div_pos hB0 hA0) hratio
  rwa [Real.log_div (ne_of_gt hB0) (ne_of_gt hA0)] at h

lemma block_length_of_bounds {R : ℝ} {s k : ℕ} (hk : 0 < k)
    (hfull : R ≤ blockSum s k) (hshort : blockSum s (k - 1) < R) :
    blockLength R s = k := by
  unfold blockLength
  apply IsLeast.csInf_eq
  refine ⟨⟨hk, hfull⟩, ?_⟩
  intro j hj
  by_contra hn
  have hjk : j ≤ k - 1 := by omega
  have h := (block_mono s hjk).trans_lt hshort
  exact (not_lt_of_ge hj.2) h

lemma block_length_fib (n : ℕ) (hn : 1 ≤ n) :
    blockLength (Real.log Real.goldenRatio) (Nat.fib (n + 1) - 1) = Nat.fib n := by
  by_cases h1 : n = 1
  · subst n
    change blockLength (Real.log Real.goldenRatio) 0 = 1
    apply block_length_of_bounds (by norm_num)
    · simpa [blockSum] using log_phi_lt_one.le
    · simpa [block_zero] using log_phi_pos
  have hn2 : 2 ≤ n := by omega
  let A := Nat.fib (n + 1)
  let B := Nat.fib (n + 2)
  let K := Nat.fib n
  have hK : 0 < K := Nat.fib_pos.mpr (by omega)
  have hA : 2 ≤ A := by
    have h := Nat.fib_mono (show 3 ≤ n + 1 by omega)
    have hf : Nat.fib 3 = 2 := by decide
    simpa only [hf] using h
  have hB : B = K + A := Nat.fib_add_two
  have hratio : 3 * A ≤ 2 * B := by
    have hrec := Nat.fib_add_one (n := n) (by omega)
    have hmono := Nat.fib_mono (show n - 1 ≤ n by omega)
    change A = Nat.fib (n - 1) + K at hrec
    omega
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hgap : (1 : ℝ) ≤ (B : ℝ) - A := by
    have hr : (B : ℝ) = K + A := by exact_mod_cast hB
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hratior : (3 : ℝ) * A ≤ 2 * B := by exact_mod_cast hratio
  have he := endpoint_error hAr hratior (cassini n)
  have hcastA : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcastK : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hBr : (B : ℝ) = K + A := by exact_mod_cast hB
  apply block_length_of_bounds hK
  · have h := block_lower (A - 1) K
    rw [hcastA] at h
    have he1 : (A : ℝ) - 1 + 1 = A := by ring
    have he2 : (A : ℝ) - 1 + 1 + K = B := by linarith
    rw [he2, he1] at h
    exact (full_log_bound hAr hgap he).trans h
  · have h := block_upper (A - 1) (K - 1) (by omega)
    rw [hcastA, hcastK] at h
    have he1 : (A : ℝ) - 1 + ((K : ℝ) - 1) = B - 2 := by linarith
    rw [he1] at h
    exact h.trans_lt (short_log_bound hAr hgap he)

lemma elapsed_fib (n : ℕ) :
    elapsed (Real.log Real.goldenRatio) n = Nat.fib (n + 2) - 1 := by
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed, ih, block_length_fib (n + 1) (by omega)]
    have hpos : 0 < Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hf : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    change Nat.fib (n + 2) - 1 + Nat.fib (n + 1) = Nat.fib (n + 3) - 1
    omega

end OMA.A245800Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245800.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [greedy, OMA.A245800Proof.elapsed_fib]
  exact OMA.A245800Proof.block_length_fib (m + 1) (by omega)
