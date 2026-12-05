import OMAStatements.S_oeis_a395605
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

-- Laren-Hagen (Codex, GPT-6)
open OMA.S_oeis_a395605

open Filter Topology
private abbrev L (k : ℕ) : ℤ := lucas (3^k)
private lemma triple (n : ℕ) (hn : Odd n) :
    (lucas (3*n) : ℤ) = (lucas n : ℤ)^3 + 3 * (lucas n : ℤ) := by
  let a := (1 + Real.sqrt 5)/2
  let b := (1 - Real.sqrt 5)/2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have ha : a^2 = a+1 := by dsimp [a]; nlinarith
  have hb : b^2 = b+1 := by dsimp [b]; nlinarith
  have hab : a*b = -1 := by dsimp [a,b]; nlinarith
  have form (m : ℕ) : (lucas m : ℝ) = a^m + b^m := by
    induction m using Nat.twoStepInduction with
    | zero => norm_num [lucas]
    | one => dsimp [a,b]; norm_num [lucas] <;> ring
    | more m i j =>
      rw [lucas, Nat.cast_add, i, j, pow_add a m 2, pow_add b m 2, ha, hb, pow_succ, pow_succ]
      ring
  have mul : a^n * b^n = -1 := by rw [← mul_pow, hab, hn.neg_one_pow]
  have hh : (lucas (3*n) : ℝ) = (lucas n : ℝ)^3 + 3*(lucas n : ℝ) := by
    rw [form, form, Nat.mul_comm 3, pow_mul, pow_mul]
    linear_combination -3*(a^n+b^n)*mul
  exact_mod_cast hh

private lemma Lrec (k : ℕ) : L (k+1) = L k ^ 3 + 3 * L k := by
  simpa only [L, pow_succ, Nat.mul_comm (3^k) 3] using triple (3^k) ((by decide : Odd 3).pow)

/-- After the first term, the Lucas numbers at powers of three are 4 modulo 9. -/
private lemma Lmod (k : ℕ) : L k % 9 = if k = 0 then 1 else 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Lrec, if_neg (Nat.succ_ne_zero k)]
    split at ih
    · have h : L k ≡ 1 [ZMOD 9] := ih
      exact (h.pow 3 |>.add ((Int.ModEq.refl (3:ℤ)).mul h) : _)
    · have h : L k ≡ 4 [ZMOD 9] := ih
      exact (h.pow 3 |>.add ((Int.ModEq.refl (3:ℤ)).mul h) : _)

private def factor (k : ℕ) : ℤ := L (k+1)^2 + L (k+1)*L k + L k^2 + 3

private lemma factor_mod (k : ℕ) : factor k % 9 = 6 := by
  have hy : L (k+1) ≡ 4 [ZMOD 9] := by simpa [Int.ModEq] using Lmod (k+1)
  have hx := Lmod k
  split at hx
  · have hx' : L k ≡ 1 [ZMOD 9] := hx
    exact (((hy.pow 2).add (hy.mul hx')).add (hx'.pow 2)).add (Int.ModEq.refl (3:ℤ))
  · have hx' : L k ≡ 4 [ZMOD 9] := hx
    exact (((hy.pow 2).add (hy.mul hx')).add (hx'.pow 2)).add (Int.ModEq.refl (3:ℤ))

private lemma difference (k : ℕ) : L (k+2) - L (k+1) = (L (k+1) - L k)*factor k := by
  have h := Lrec (k+1)
  have j := Lrec k
  dsimp only [factor]
  linear_combination h - j

/-- Successive normalized differences differ by a multiplier congruent to 2 modulo 3. -/
private def quot : ℕ → ℤ
  | 0 => 1
  | k+1 => quot k * (factor k / 3)

private lemma quot_cert (k : ℕ) : L (k+1)-L k = (3:ℤ)^(k+1)*quot k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [difference, ih, quot, pow_succ (3:ℤ) (k+1)]
    have h := factor_mod k
    have he : factor k = 3*(factor k/3) := by omega
    conv_lhs => rw [he]
    ring

private lemma qnonzero (k : ℕ) : quot k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [quot, Int.mul_emod]
    have h := factor_mod k
    have he : factor k / 3 % 3 = 2 := by omega
    rw [he]
    omega

private lemma bpow (k : ℕ) : B (3^(k+1)) = L (k+1)-L k := by
  rw [B, Nat.sum_divisors_prime_pow Nat.prime_three, Finset.sum_range_succ', Finset.sum_range_succ']
  have zeros : (∑ j ∈ Finset.range k, ArithmeticFunction.moebius (3^(j+1+1)) *
      (lucas (3^(k+1) / 3^(j+1+1)) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    simp [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three]
  rw [zeros]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_three, L, pow_succ, sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a395605.main := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz, _⟩ := h 2 3 (by decide) Nat.nth_prime_one_eq_three.symm (by decide) (by decide)
  have term (k : ℕ) : (B (3^(k+1)) : ℚ_[3]) / (3:ℚ_[3])^(k+1) = (quot k : ℚ_[3]) := by
    rw [bpow, quot_cert, Int.cast_mul, Int.cast_pow]
    push_cast
    field_simp
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq 1 zero_lt_one
  have he := hN (N+1) (by omega) (N+2) (by omega)
  change dist ((B (3^(N+1)) : ℚ_[3]) / (3:ℚ_[3])^(N+1)) ((B (3^(N+1+1)) : ℚ_[3]) / (3:ℚ_[3])^(N+1+1)) < 1 at he
  rw [term N, term (N+1), dist_eq_norm, ← Int.cast_sub, Padic.norm_intCast_lt_one_iff] at he
  have hh := factor_mod N
  have hx : factor N / 3 % 3 = 2 := by omega
  have hm := Int.modEq_iff_dvd.mpr he
  have hn := qnonzero N
  change quot (N+1) % 3 = quot N % 3 at hm
  rw [quot, Int.mul_emod, hx] at hm
  omega
