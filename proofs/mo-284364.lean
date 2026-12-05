import OMAStatements.S_mo_284364
import Mathlib

-- Problem mo-284364: the number x = sum_{j >= 0} (-1)^(j+2) (-1/2)^((j+2)(j+3)/2) is irrational.
-- Upstream: statements/mo-284364.lean (declaration OMA.S_mo_284364.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Write e j = (j+2)(j+3)/2, so the j-th term f j is + or - 2^(-e j), and e (j+1) = e j + (j+3).
-- The tail from index M is at most 2 * 2^(-e M) in absolute value (geometric comparison), and it is not 0, because
-- its first term has absolute value 2^(-e M) while the rest is at most 2 * 2^(-e (M+1)) <= 2^(-e M) / 4.
-- In particular x != 0. Suppose x = a / b with integers a, b, b != 0, and let N = |b|. The number
--   w = 2^(e N) a - b * (2^(e N) * (f 0 + ... + f N))
-- is an integer, and w = b * 2^(e N) * (tail from N+1). So w != 0 and
--   |w| <= |b| * 2^(e N) * 2 * 2^(-e (N+1)) = |b| / 2^(N+2) < 1,
-- which is impossible for a nonzero integer.

private def e (j : ℕ) : ℕ := (j + 2) * (j + 2 + 1) / 2

private noncomputable def f (j : ℕ) : ℝ := (-1 : ℝ) ^ (j + 2) * (-1 / 2 : ℝ) ^ e j

private theorem e_succ (j : ℕ) : e (j + 1) = e j + (j + 3) := by
  unfold e
  have h : (j + 1 + 2) * (j + 1 + 2 + 1) = (j + 2) * (j + 2 + 1) + 2 * (j + 3) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private theorem e_add (j i : ℕ) : e j + i ≤ e (j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := e_succ (j + i)
    have h2 : e (j + (i + 1)) = e (j + i + 1) := rfl
    rw [h2, h]
    omega

private theorem abs_f (j : ℕ) : |f j| = (1 / 2 : ℝ) ^ e j := by
  unfold f
  rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  congr 1
  rw [abs_of_neg (by norm_num)]
  norm_num

private theorem summable_f : Summable f := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (1 / 2 : ℝ) ^ j) summable_geometric_two
    (fun j => ?_)
  rw [Real.norm_eq_abs, abs_f]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have h := e_add 0 j
  rw [zero_add] at h
  omega

private theorem tail_bound (M : ℕ) : |∑' i, f (i + M)| ≤ 2 * (1 / 2 : ℝ) ^ e M := by
  have hg : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ e M * (1 / 2 : ℝ) ^ i) ((1 / 2 : ℝ) ^ e M * 2) :=
    hasSum_geometric_two.mul_left _
  have h := tsum_of_norm_bounded hg (f := fun i => f (i + M)) (fun i => by
    rw [Real.norm_eq_abs, abs_f, ← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have h1 := e_add M i
    rw [add_comm i M]
    exact h1)
  rw [Real.norm_eq_abs] at h
  linarith

private theorem tail_ne_zero (M : ℕ) : (∑' i, f (i + M)) ≠ 0 := by
  have hs : Summable (fun i => f (i + M)) := (summable_nat_add_iff M).mpr summable_f
  rw [hs.tsum_eq_zero_add]
  show f (0 + M) + ∑' b, f (b + 1 + M) ≠ 0
  intro h
  have e1 : ∀ b, f (b + 1 + M) = f (b + (M + 1)) := fun b => by rw [add_assoc, add_comm 1 M]
  simp only [e1, zero_add] at h
  have h1 : |f M| = |∑' b, f (b + (M + 1))| := by
    have h2 : f M = -∑' b, f (b + (M + 1)) := by linarith
    rw [h2, abs_neg]
  have h3 := tail_bound (M + 1)
  rw [← h1, abs_f, e_succ, pow_add] at h3
  have hP : 0 < (1 / 2 : ℝ) ^ e M := by positivity
  have h4 : (1 / 2 : ℝ) ^ (M + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left h4 hP.le]

private theorem int_f (j d : ℕ) : ∃ z : ℤ, (2 : ℝ) ^ (e j + d) * f j = z := by
  refine ⟨(-1) ^ (j + 2) * (-1) ^ e j * 2 ^ d, ?_⟩
  have h2 : (-1 / 2 : ℝ) ^ e j * 2 ^ e j = (-1) ^ e j := by
    rw [← mul_pow]
    norm_num
  unfold f
  push_cast
  rw [pow_add, ← h2]
  ring

private theorem int_sum (E : ℕ) : ∀ n : ℕ, (∀ j < n, e j ≤ E) →
    ∃ z : ℤ, (2 : ℝ) ^ E * ∑ j ∈ Finset.range n, f j = z := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, by simp⟩
  | succ n ih =>
    intro h
    obtain ⟨z1, hz1⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (h n (by omega))
    obtain ⟨z2, hz2⟩ := int_f n d
    refine ⟨z1 + z2, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hz1]
    push_cast
    rw [← hz2, hd]

theorem OMA.solution : type_of% @OMA.S_mo_284364.main := by
  show Irrational (∑' j, f j)
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hxb : (∑' j, f j) * b = a := by
    rw [hx]
    field_simp
  obtain ⟨z, hz⟩ := int_sum (e b.natAbs) (b.natAbs + 1) (fun j hj => by
    have h1 := e_add j (b.natAbs - j)
    rw [Nat.add_sub_cancel' (by omega : j ≤ b.natAbs)] at h1
    omega)
  have hsr : (∑' j, f j) = ∑ j ∈ Finset.range (b.natAbs + 1), f j + ∑' i, f (i + (b.natAbs + 1)) :=
    (summable_f.sum_add_tsum_nat_add (b.natAbs + 1)).symm
  have hr0 := tail_ne_zero (b.natAbs + 1)
  have hrb := tail_bound (b.natAbs + 1)
  have hy : (b : ℝ) * 2 ^ e b.natAbs * (∑' i, f (i + (b.natAbs + 1))) =
      ((2 ^ e b.natAbs * a - b * z : ℤ) : ℝ) := by
    push_cast
    linear_combination (2 : ℝ) ^ e b.natAbs * hxb - (b : ℝ) * hz - (b : ℝ) * 2 ^ e b.natAbs * hsr
  have hNb : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hN : ((b.natAbs : ℕ) : ℝ) < 2 ^ (b.natAbs + 2) := by
    have h1 : b.natAbs < 2 ^ (b.natAbs + 2) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h1
  have hlt : |((2 ^ e b.natAbs * a - b * z : ℤ) : ℝ)| < 1 := by
    rw [← hy, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e b.natAbs)]
    have h1 : |(b : ℝ)| * 2 ^ e b.natAbs * |∑' i, f (i + (b.natAbs + 1))| ≤
        |(b : ℝ)| * 2 ^ e b.natAbs * (2 * (1 / 2 : ℝ) ^ e (b.natAbs + 1)) :=
      mul_le_mul_of_nonneg_left hrb (by positivity)
    have h2 : (2 : ℝ) ^ e b.natAbs * (2 * (1 / 2 : ℝ) ^ e (b.natAbs + 1)) =
        2 * (1 / 2 : ℝ) ^ (b.natAbs + 3) := by
      rw [e_succ, pow_add]
      have h3 : (2 : ℝ) ^ e b.natAbs * (1 / 2 : ℝ) ^ e b.natAbs = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (2 * (1 / 2 : ℝ) ^ (b.natAbs + 3)) * h3
    have h4 : |(b : ℝ)| * (2 * (1 / 2 : ℝ) ^ (b.natAbs + 3)) < 1 := by
      rw [← hNb]
      have h5 : ((b.natAbs : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (b.natAbs + 3)) =
          (b.natAbs : ℝ) / 2 ^ (b.natAbs + 2) := by
        rw [one_div_pow, pow_succ (2 : ℝ) (b.natAbs + 2)]
        field_simp
      rw [h5, div_lt_one (by positivity)]
      exact hN
    calc |(b : ℝ)| * 2 ^ e b.natAbs * |∑' i, f (i + (b.natAbs + 1))|
        ≤ |(b : ℝ)| * 2 ^ e b.natAbs * (2 * (1 / 2 : ℝ) ^ e (b.natAbs + 1)) := h1
      _ = |(b : ℝ)| * (2 ^ e b.natAbs * (2 * (1 / 2 : ℝ) ^ e (b.natAbs + 1))) := by ring
      _ = |(b : ℝ)| * (2 * (1 / 2 : ℝ) ^ (b.natAbs + 3)) := by rw [h2]
      _ < 1 := h4
  have hw0 : (2 ^ e b.natAbs * a - b * z : ℤ) = 0 := by
    have h6 : |(2 ^ e b.natAbs * a - b * z : ℤ)| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp h6
  rw [hw0, Int.cast_zero] at hy
  rcases mul_eq_zero.mp hy with h7 | h7
  · rcases mul_eq_zero.mp h7 with h8 | h8
    · exact hbR h8
    · exact (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) h8
  · exact hr0 h7
