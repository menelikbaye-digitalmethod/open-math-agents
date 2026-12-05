import OMAStatements.S_oeis_a152191

-- Problem: A152191 (Mathar's conjectured closed form for the rounded trigonometric product).
-- Upstream: formal-conjectures statements/oeis-a152191.lean:0 (declaration OMA.S_oeis_a152191.main)
-- Credit: @eltociear (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof: 1 + 4cos²(kπ/n) = 2cos(2πk/n) + 3 and 1 - 4sin²(kπ/n) = 2cos(2πk/n) - 1. For any c,
-- evaluating X^n - 1 = ∏ (X - ζ^k) at the two roots α, β of x² + cx + 1 gives
-- (2 + c) ∏_{k=1}^{n-1} (2cos(2πk/n) + c) = (-1)^(n-1) (2 - (α^n + β^n)); the symmetry
-- k ↔ n - k folds this into the square of the half product. For c = 3, α^n + β^n =
-- 2 + 5(-1)^n F_n², so the (positive) first half product is F_n. For c = -1, α^n + β^n has
-- period 6, which fixes the square of the second half product, and its sign comes from the
-- number of factors with 6k > n. Their product is (-1)^(n+1) F_n A101675(n-1), an integer.

open Finset Complex OMA.S_oeis_a152191

namespace P152191

lemma key_prod (n : ℕ) (hn : 0 < n) (x : ℂ) :
    x ^ n - 1 = ∏ k ∈ range n, (x - Complex.exp (2 * Real.pi * Complex.I / n) ^ k) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  haveI : NeZero n := ⟨hn.ne'⟩
  have h := congrArg (Polynomial.eval x) (Polynomial.X_pow_sub_one_eq_prod hn hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at h
  rw [h]
  have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (range n).image (fun k => ζ ^ k) := by
    ext μ
    rw [Polynomial.mem_nthRootsFinset hn, mem_image]
    constructor
    · intro hμ
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
      exact ⟨i, mem_range.mpr hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [himg, prod_image]
  intro i hi j hj hij
  exact hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) hij

/-- `s c n = α^n + β^n` for the roots of `x^2 + c x + 1`. -/
noncomputable def s (c : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -c
  | n + 2 => -c * s c (n + 1) - s c n

lemma pow_sum_eq (c : ℝ) (α β : ℂ) (hab : α * β = 1) (hs : α + β = -c) :
    ∀ n, α ^ n + β ^ n = (s c n : ℂ)
  | 0 => by simp [s]; norm_num
  | 1 => by simp [s, hs]
  | n + 2 => by
    have h1 := pow_sum_eq c α β hab hs (n + 1)
    have h0 := pow_sum_eq c α β hab hs n
    simp only [s]; push_cast
    rw [← h1, ← h0]
    have : α ^ (n + 2) + β ^ (n + 2) =
        (α + β) * (α ^ (n + 1) + β ^ (n + 1)) - α * β * (α ^ n + β ^ n) := by ring
    rw [this, hab, hs]; ring

lemma full_identity (n : ℕ) (hn : 0 < n) (c : ℝ) :
    (2 + c) * ∏ k ∈ range (n - 1), (2 * Real.cos (2 * Real.pi * (k + 1) / n) + c) =
      (-1) ^ (n - 1) * (2 - s c n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) with hζdef
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ) ^ 2 - 4) two_pos
  set α : ℂ := (-c + δ) / 2
  set β : ℂ := (-c - δ) / 2
  have hab : α * β = 1 := by simp only [α, β]; linear_combination (-1 / 4 : ℂ) * hδ
  have hsum : α + β = -c := by simp only [α, β]; ring
  have hs := pow_sum_eq c α β hab hsum (m + 1)
  have kα := key_prod (m + 1) (by omega) α
  have kβ := key_prod (m + 1) (by omega) β
  have k0 := key_prod (m + 1) (by omega) 0
  rw [prod_range_succ'] at kα kβ k0
  rw [← hζdef] at kα kβ k0
  simp only [pow_zero] at kα kβ k0
  set Z := ∏ k ∈ range m, ζ ^ (k + 1) with hZ
  have hZv : Z = (-1) ^ m := by
    have : ∏ k ∈ range m, ((0 : ℂ) - ζ ^ (k + 1)) = (-1) ^ m * Z := by
      rw [hZ, show (-1 : ℂ) ^ m = ∏ k ∈ range m, (-1 : ℂ) by simp, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => by ring
    rw [this] at k0
    have h2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [ne_eq, Nat.add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      zero_sub] at k0
    linear_combination (-1 : ℂ) ^ m * k0 - Z * h2
  have hz : ∀ k ∈ range m, (α - ζ ^ (k + 1)) * (β - ζ ^ (k + 1)) =
      ζ ^ (k + 1) * (((2 * Real.cos (2 * Real.pi * (k + 1) / (m + 1 : ℕ)) + c : ℝ)) : ℂ) := by
    intro k _
    set θ : ℝ := 2 * Real.pi * (k + 1) / (m + 1 : ℕ)
    have hE : ζ ^ (k + 1) = Complex.exp (θ * Complex.I) := by
      rw [hζdef, ← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
    have hinv : Complex.exp (θ * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hE]
    push_cast
    rw [Complex.cos]
    linear_combination (-1 : ℂ) * hab + Complex.exp (θ * Complex.I) * hsum - hinv + (-1 / 2 : ℂ) * hδ
  have hprod : (α ^ (m + 1) - 1) * (β ^ (m + 1) - 1) =
      (2 + c) * (Z * ∏ k ∈ range m,
        (((2 * Real.cos (2 * Real.pi * (k + 1) / (m + 1 : ℕ)) + c : ℝ)) : ℂ)) := by
    rw [kα, kβ, hZ, ← prod_mul_distrib, ← prod_congr rfl hz]
    have : (α - 1) * (β - 1) = 2 + c := by linear_combination hab - hsum
    rw [← this, prod_mul_distrib]; ring
  have hL : (α ^ (m + 1) - 1) * (β ^ (m + 1) - 1) = 2 - (s c (m + 1) : ℂ) := by
    rw [← hs]
    have : α ^ (m + 1) * β ^ (m + 1) = 1 := by rw [← mul_pow, hab, one_pow]
    linear_combination this
  rw [hL, hZv] at hprod
  have h2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hC : ((2 + c) * ∏ k ∈ range m, (2 * Real.cos (2 * Real.pi * (k + 1) / (m + 1 : ℕ)) + c) : ℝ) =
      ((-1) ^ m * (2 - s c (m + 1)) : ℝ) := by
    have : (((2 + c) * ∏ k ∈ range m, (2 * Real.cos (2 * Real.pi * (k + 1) / (m + 1 : ℕ)) + c) : ℝ) : ℂ) =
        (((-1) ^ m * (2 - s c (m + 1)) : ℝ) : ℂ) := by
      have key : ((-1 : ℂ) ^ m) * ((-1) ^ m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      push_cast at hprod ⊢
      rw [hprod]
      linear_combination (-(2 + (c : ℂ)) * ∏ x ∈ range m,
        (2 * Complex.cos (2 * ↑Real.pi * (↑x + 1) / (↑m + 1)) + ↑c)) * key
    exact_mod_cast this
  exact hC

noncomputable def f (n : ℕ) (c : ℝ) (k : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) / n) + c

noncomputable def H (n : ℕ) (c : ℝ) : ℝ := ∏ k ∈ range ((n - 1) / 2), f n c k

lemma f_symm (n : ℕ) (c : ℝ) (j l : ℕ) (h : j + l + 2 = n) : f n c j = f n c l := by
  unfold f
  have hn : (n : ℝ) = j + l + 2 := by exact_mod_cast h.symm
  have hn0 : (n : ℝ) ≠ 0 := by rw [hn]; positivity
  rw [← Real.cos_two_pi_sub (2 * Real.pi * ((l : ℝ) + 1) / n)]
  congr 3
  field_simp
  rw [hn]; ring

lemma fold (n : ℕ) (hn : 0 < n) (c : ℝ) :
    ∏ k ∈ range (n - 1), f n c k = H n c ^ 2 * (if n % 2 = 0 then c - 2 else 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 : 2 * (m + 1) - 1 = m + (m + 1) := by omega
    have e2 : (2 * (m + 1) - 1) / 2 = m := by omega
    rw [H, e2, e1, prod_range_add, prod_range_succ']
    have hmid : f (2 * (m + 1)) c (m + 0) = c - 2 := by
      unfold f
      have : 2 * Real.pi * (((m + 0 : ℕ) : ℝ) + 1) / ((2 * (m + 1) : ℕ) : ℝ) = Real.pi := by
        push_cast; field_simp; ring
      rw [this, Real.cos_pi]; ring
    have hrefl : ∏ k ∈ range m, f (2 * (m + 1)) c (m + (k + 1)) = ∏ k ∈ range m, f (2 * (m + 1)) c k := by
      rw [← prod_range_reflect (fun k => f (2 * (m + 1)) c k) m]
      refine prod_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      exact f_symm _ _ _ _ (by omega)
    rw [hmid, hrefl, if_pos (by omega)]; ring
  · have e1 : 2 * m + 1 - 1 = m + m := by omega
    have e2 : (2 * m + 1 - 1) / 2 = m := by omega
    rw [H, e2, e1, prod_range_add]
    have hrefl : ∏ k ∈ range m, f (2 * m + 1) c (m + k) = ∏ k ∈ range m, f (2 * m + 1) c k := by
      rw [← prod_range_reflect (fun k => f (2 * m + 1) c k) m]
      refine prod_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      exact f_symm _ _ _ _ (by omega)
    rw [hrefl, if_neg (by omega)]; ring

lemma cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℝ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two]; push_cast
    rw [pow_succ]; linear_combination (-1 : ℝ) * ih

lemma s3 : ∀ n, s 3 n = 2 + 5 * (-1) ^ n * (Nat.fib n : ℝ) ^ 2 ∧
    s 3 (n + 1) = 2 + 5 * (-1) ^ (n + 1) * (Nat.fib (n + 1) : ℝ) ^ 2 := by
  intro n
  induction n with
  | zero => simp [s]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show -3 * s 3 (n + 1) - s 3 n = _
    rw [ih.1, ih.2, Nat.fib_add_two]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hc := cassini n
    push_cast
    simp only [pow_succ]
    linear_combination (10 * (-1 : ℝ) ^ n) * hc + 10 * hsq

lemma sm1_6 (n : ℕ) : s (-1) (n + 6) = s (-1) n := by
  have h3 : ∀ k, s (-1) (k + 3) = - s (-1) k := by
    intro k; show -(-1) * s (-1) (k + 2) - s (-1) (k + 1) = _
    show -(-1) * (-(-1) * s (-1) (k + 1) - s (-1) k) - s (-1) (k + 1) = _
    ring
  rw [show n + 6 = n + 3 + 3 by ring, h3, h3]; ring

lemma sm1_val (q r : ℕ) : s (-1) (6 * q + r) = s (-1) r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show 6 * (q + 1) + r = 6 * q + r + 6 by ring, sm1_6, ih]

lemma H3 (n : ℕ) (hn : 0 < n) : H n 3 = Nat.fib n := by
  have hf := full_identity n hn 3
  have hfold := fold n hn 3
  have hs := (s3 n).1
  unfold f at hfold
  rw [hfold, hs] at hf
  have h1 : H n 3 ^ 2 = (Nat.fib n : ℝ) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hf
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have : (if (m + 1) % 2 = 0 then (3 : ℝ) - 2 else 1) = 1 := by split_ifs <;> norm_num
    rw [this, pow_succ] at hf
    linear_combination (1 / 5 : ℝ) * hf + (Nat.fib (m + 1) : ℝ) ^ 2 * hsq
  have hpos : 0 < H n 3 := by
    unfold H
    refine prod_pos fun k _ => ?_
    unfold f; nlinarith [Real.neg_one_le_cos (2 * Real.pi * ((k : ℝ) + 1) / n)]
  exact (pow_left_inj₀ hpos.le (Nat.cast_nonneg _) two_ne_zero).mp h1

lemma f_pos (n k : ℕ) (h : 6 * (k + 1) < n) : 0 < f n (-1) k := by
  unfold f
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (6 : ℝ) * ((k : ℝ) + 1) < n := by exact_mod_cast h
  have hθ : 2 * Real.pi * ((k : ℝ) + 1) / n < Real.pi / 3 := by
    rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_pi_div_three] at this; linarith

lemma f_neg (n k : ℕ) (h1 : n < 6 * (k + 1)) (h2 : 2 * (k + 1) ≤ n) : f n (-1) k < 0 := by
  unfold f
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk1 : (n : ℝ) < 6 * ((k : ℝ) + 1) := by exact_mod_cast h1
  have hk2 : 2 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast h2
  have hθ1 : Real.pi / 3 < 2 * Real.pi * ((k : ℝ) + 1) / n := by
    rw [lt_div_iff₀ hn]; nlinarith [Real.pi_pos]
  have hθ2 : 2 * Real.pi * ((k : ℝ) + 1) / n ≤ Real.pi := by
    rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθ1
  rw [Real.cos_pi_div_three] at this; linarith

lemma H_sign (q r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 6) :
    ∃ A : ℝ, 0 < A ∧ H (6 * q + r) (-1) = (-1) ^ ((6 * q + r - 1) / 2 - q) * A := by
  set n := 6 * q + r
  set L := (n - 1) / 2 - q
  have hm : (n - 1) / 2 = q + L := by omega
  refine ⟨(∏ k ∈ range q, f n (-1) k) * ∏ k ∈ range L, (-f n (-1) (q + k)), ?_, ?_⟩
  · refine mul_pos (prod_pos fun k hk => f_pos n k ?_) (prod_pos fun k hk => ?_)
    · rw [mem_range] at hk; omega
    · rw [mem_range] at hk; have := f_neg n (q + k) (by omega) (by omega); linarith
  · unfold H
    rw [hm, prod_range_add]
    have : ∏ k ∈ range L, f n (-1) (q + k) = (-1) ^ L * ∏ k ∈ range L, (-f n (-1) (q + k)) := by
      rw [show ((-1 : ℝ) ^ L) = ∏ k ∈ range L, (-1 : ℝ) by simp, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => by ring
    rw [this]; ring

def vr (r : ℕ) : ℤ := if r = 0 then 0 else if r = 3 then -2 else if r = 4 then -1 else 1

lemma Hm1 (q r : ℕ) (hr : r < 6) (hn : 0 < 6 * q + r) : H (6 * q + r) (-1) = vr r := by
  have hf := full_identity (6 * q + r) hn (-1)
  have hfold := fold (6 * q + r) hn (-1)
  unfold f at hfold
  rw [hfold, sm1_val] at hf
  have ev : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k => by rw [pow_mul]; norm_num
  have od : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 := fun k => by rw [pow_succ, pow_mul]; norm_num
  interval_cases r
  · rw [if_pos (by omega)] at hf
    norm_num [s] at hf
    simp [vr, hf]
  · obtain ⟨A, hA, hH⟩ := H_sign q 1 (by omega) (by omega)
    rw [show (6 * q + 1 - 1) / 2 - q = 2 * q by omega, ev] at hH
    rw [if_neg (by omega), show 6 * q + 1 - 1 = 2 * (3 * q) by omega, ev] at hf
    norm_num [s] at hf hH
    rw [hH] at hf ⊢; simp only [vr]; norm_num
    rcases hf with h | h <;> linarith
  · obtain ⟨A, hA, hH⟩ := H_sign q 2 (by omega) (by omega)
    rw [show (6 * q + 2 - 1) / 2 - q = 2 * q by omega, ev] at hH
    rw [if_pos (by omega), show 6 * q + 2 - 1 = 2 * (3 * q) + 1 by omega, od] at hf
    norm_num [s] at hf hH
    rw [hH] at hf ⊢; simp only [vr]; norm_num
    rcases hf with h | h <;> linarith
  · obtain ⟨A, hA, hH⟩ := H_sign q 3 (by omega) (by omega)
    rw [show (6 * q + 3 - 1) / 2 - q = 2 * q + 1 by omega, od] at hH
    rw [if_neg (by omega), show 6 * q + 3 - 1 = 2 * (3 * q + 1) by omega, ev] at hf
    norm_num [s] at hf hH
    rw [hH] at hf ⊢; simp only [vr]; norm_num
    nlinarith
  · obtain ⟨A, hA, hH⟩ := H_sign q 4 (by omega) (by omega)
    rw [show (6 * q + 4 - 1) / 2 - q = 2 * q + 1 by omega, od] at hH
    rw [if_pos (by omega), show 6 * q + 4 - 1 = 2 * (3 * q + 1) + 1 by omega, od] at hf
    norm_num [s] at hf hH
    rw [hH] at hf ⊢; simp only [vr]; norm_num
    rcases hf with h | h <;> linarith
  · obtain ⟨A, hA, hH⟩ := H_sign q 5 (by omega) (by omega)
    rw [show (6 * q + 5 - 1) / 2 - q = 2 * (q + 1) by omega, ev] at hH
    rw [if_neg (by omega), show 6 * q + 5 - 1 = 2 * (3 * q + 2) by omega, ev] at hf
    norm_num [s] at hf hH
    rw [hH] at hf ⊢; simp only [vr]; norm_num
    rcases hf with h | h <;> linarith

lemma prod_Icc_one (g : ℕ → ℝ) (m : ℕ) : ∏ k ∈ Icc 1 m, g k = ∏ k ∈ range m, g (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_Icc_succ_top (by omega), prod_range_succ, ih]

lemma raw_eq (n : ℕ) : raw n = H n 3 * H n (-1) := by
  unfold raw H
  rw [prod_Icc_one, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  unfold f
  have hx : 2 * Real.pi * ((k : ℝ) + 1) / n = 2 * (((k + 1 : ℕ) : ℝ) * Real.pi / n) := by
    push_cast; ring
  rw [hx, Real.cos_two_mul, Real.sin_sq]; ring

end P152191

open P152191 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152191.main := by
  intro n hn
  rw [raw_eq, H3 n hn]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r := ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  rw [Hm1 q r hr hn, show ((Nat.fib (6 * q + r) : ℝ) * (vr r : ℝ)) = (((Nat.fib (6 * q + r) : ℤ) * vr r : ℤ) : ℝ) by push_cast; ring, round_intCast, show 6 * q + r + 1 = 2 * (3 * q) + (r + 1) by ring, pow_add, pow_mul]
  interval_cases r
  · rw [show coeff (6 * q + 0 - 1) = 0 by unfold coeff; rw [show (6 * q + 0 - 1) % 6 = 5 by omega]; rfl]
    simp [vr]
  all_goals rw [Nat.add_sub_assoc (by norm_num)]; simp [vr, coeff, Nat.add_mod]
