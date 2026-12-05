import OMAReductions.R_Erdos396_erdos_396_R25

/-!
Erdős Problem 396, step `R25.H1`: the two factorial identities behind the cubic reformulation and
the divisibility equivalence they imply.

* `n.descFactorial m * (n - m)! = n !` splits `n !` into the top `m` falling factors and the
  factorial left over (`Nat.factorial_mul_descFactorial`, read backwards).
* `centralBinom n * n ! * n ! = (2 * n)!` is Gauss's identity for the central binomial coefficient,
  obtained from `Nat.choose_mul_factorial_mul_factorial`.

Write `d = n.descFactorial (k + 1)`, `f = (n - (k + 1))!` and `C = centralBinom n`.  For `k < n` the
two identities say `d * f = n !` and `C * n ! * n ! = (2 * n)!`.  Substituting them into
`(2 * n)! * f` gives `(2 * n)! * f = C * (d * f)^2 * f`, so `C = d * t` holds exactly when
`(2 * n)! * f = t * n !^3`: the cubic divisibility equivalence.  On `p`-adic valuations the same two
identities read `v p d + v p f = v p n !` and `v p C + 2 * v p n ! = v p ((2 * n)!)`; subtracting
them turns `v p d ≤ v p C` into `3 * v p n ! ≤ v p ((2 * n)!) + v p f`.
-/

namespace OMA.R_Erdos396_erdos_396_R25

open Nat

/-- `n !` split into its top `m` falling factors and the remaining factorial. -/
lemma descFactorial_mul_factorial (n m : ℕ) (h : m ≤ n) :
    n.descFactorial m * (n - m).factorial = n.factorial := by
  rw [mul_comm, Nat.factorial_mul_descFactorial h]

/-- Gauss's identity for the central binomial coefficient. -/
lemma centralBinom_mul_factorial_mul_factorial (n : ℕ) :
    n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  exact h

private theorem cubic_div_iff (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      n.factorial ^ 3 ∣ (2 * n).factorial * (n - (k + 1)).factorial) := by
  have hprod : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial :=
    descFactorial_mul_factorial n (k + 1) (by omega)
  have hE : (2 * n).factorial = n.centralBinom * n.factorial * n.factorial :=
    (centralBinom_mul_factorial_mul_factorial n).symm
  have hd : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr (by omega)
  have hf : 0 < (n - (k + 1)).factorial := Nat.factorial_pos _
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hE, ← hprod, ht]
    ring
  · rintro ⟨t, ht⟩
    set W := n.descFactorial (k + 1) * n.descFactorial (k + 1) *
      ((n - (k + 1)).factorial * (n - (k + 1)).factorial * (n - (k + 1)).factorial)
        with hWdef
    have hW : 0 < W := by
      unfold W
      positivity
    -- `(2 * n)! * f = C * W` and `n ! ^ 3 * t = (d * t) * W`, so `ht` says `C * W = (d * t) * W`
    have key1 : (2 * n).factorial * (n - (k + 1)).factorial = n.centralBinom * W := by
      rw [hE, ← hprod, hWdef]
      ring
    have key2 : n.factorial ^ 3 * t = n.descFactorial (k + 1) * t * W := by
      rw [← hprod, hWdef]
      ring
    refine ⟨t, Nat.eq_of_mul_eq_mul_right hW ?_⟩
    rw [← key1, ← key2, ht]

private theorem valuation_iff (k n : ℕ) (hkn : k < n) (p : ℕ) :
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      3 * (n.factorial).factorization p ≤
        ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p := by
  have hd : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hc : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hn : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hf : (n - (k + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hprod : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial :=
    descFactorial_mul_factorial n (k + 1) (by omega)
  -- `v p d + v p f = v p n !`
  have e1 : (n.descFactorial (k + 1)).factorization p + ((n - (k + 1)).factorial).factorization p
      = (n.factorial).factorization p := by
    rw [← hprod, Nat.factorization_mul hd hf]
    simp only [Finsupp.add_apply]
  -- `v p C + 2 * v p n ! = v p ((2 * n)!)`
  have e2 : (n.centralBinom).factorization p + (n.factorial).factorization p
      + (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
    rw [← centralBinom_mul_factorial_mul_factorial n,
      Nat.factorization_mul (mul_ne_zero hc hn) hn, Nat.factorization_mul hc hn]
    simp only [Finsupp.add_apply]
  omega

end OMA.R_Erdos396_erdos_396_R25

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 :=
  ⟨OMA.R_Erdos396_erdos_396_R25.descFactorial_mul_factorial,
    OMA.R_Erdos396_erdos_396_R25.centralBinom_mul_factorial_mul_factorial,
    fun k n hkn => ⟨OMA.R_Erdos396_erdos_396_R25.cubic_div_iff k n hkn,
      fun p => OMA.R_Erdos396_erdos_396_R25.valuation_iff k n hkn p⟩⟩
