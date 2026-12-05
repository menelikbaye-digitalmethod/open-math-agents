import OMAStatements.S_oeis_a141240
import Mathlib

/-!
OEIS A141240, assuming the Bunyakovsky conjecture as stated. For `Q ≥ 1` the polynomial
`f = Q ^ 2 X ^ 2 - Q X - 1` has degree 2 and positive leading coefficient, is primitive (constant
term `-1`), has no rational root (a root `x` would give `(2 Q x - 1) ^ 2 = 5`), hence is irreducible,
and `f(0) = -1` is divisible by no prime. The conjecture gives infinitely many `m` with `|f(m)|`
prime; for `m ≥ 2` this value is `g Q m`. By induction every `P n` is at least 1 (each next term is
a prime), so this applies to all of them.
-/

namespace OMA.A141240

open OMA.S_oeis_a141240 Polynomial

lemma no_rat_sq_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have hirr : Irrational (Real.sqrt 5) := by
    have := Nat.prime_five.irrational_sqrt
    simpa using this
  have h' : ((q : ℝ)) ^ 2 = 5 := by exact_mod_cast h
  exact hirr ⟨|q|, by rw [← h', Real.sqrt_sq_eq_abs, Rat.cast_abs]⟩

lemma exists_k (hB : Bunyakovsky) (Q : ℕ) (hQ : 1 ≤ Q) : ∃ k : ℕ, 1 ≤ k ∧ (g Q k).Prime := by
  set f : ℤ[X] := C ((Q : ℤ) ^ 2) * X ^ 2 + C (-(Q : ℤ)) * X + C (-1) with hf
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have ha : ((Q : ℤ) ^ 2) ≠ 0 := by positivity
  have hdeg : f.natDegree = 2 := natDegree_quadratic ha
  have hlead : f.leadingCoeff = (Q : ℤ) ^ 2 := leadingCoeff_quadratic ha
  have hev : ∀ m : ℤ, f.eval m = (Q : ℤ) ^ 2 * m ^ 2 - Q * m - 1 := by
    intro m
    simp [hf]
    ring
  have hprim : f.IsPrimitive := by
    intro r hr
    have h0 : r ∣ f.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r f).mp hr 0
    have hc : f.coeff 0 = -1 := by simp [hf]
    rw [hc] at h0
    exact isUnit_of_dvd_one ((dvd_neg).mp h0)
  have hirr : Irreducible f := by
    rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
      decide
    · intro x hx
      have hx' : ((Q : ℚ)) ^ 2 * x ^ 2 - Q * x - 1 = 0 := by
        have h := hx
        rw [Polynomial.IsRoot.def] at h
        simp [hf] at h
        linarith
      apply no_rat_sq_five (2 * (Q * x) - 1)
      linear_combination 4 * hx'
  have hloc : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ f.eval m := by
    intro p hp
    refine ⟨0, ?_⟩
    rw [hev]
    intro h
    have h1 : (p : ℤ) ∣ 1 := by
      have h2 : (p : ℤ) ∣ -1 := by simpa using h
      exact (dvd_neg).mp h2
    have h3 : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  have hinf := hB f (by rw [hdeg]; norm_num) (by rw [hlead]; positivity) hirr hloc
  obtain ⟨m, hm, hm1⟩ := hinf.exists_gt 1
  refine ⟨m, by omega, ?_⟩
  have h2 : 2 ≤ m * Q := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, m * Q = v + 2 := ⟨m * Q - 2, by omega⟩
  have hg : g Q m = v * v + 3 * v + 1 := by
    unfold g
    rw [hv]
    have e : (v + 2) * (v + 2 - 1) = v * v + 3 * v + 1 + 1 := by
      rw [show v + 2 - 1 = v + 1 by omega]
      ring
    omega
  have hv' : (m : ℤ) * Q = v + 2 := by exact_mod_cast hv
  have hval : f.eval (m : ℤ) = ((g Q m : ℕ) : ℤ) := by
    rw [hev, hg]
    push_cast
    linear_combination ((m : ℤ) * Q + v + 1) * hv'
  have hnat : (f.eval (m : ℤ)).natAbs = g Q m := by rw [hval, Int.natAbs_natCast]
  rw [← hnat]
  exact hm

end OMA.A141240

open OMA.S_oeis_a141240 OMA.A141240 in
theorem OMA.solution : type_of% @OMA.S_oeis_a141240.main := by
  intro hB
  have hpos : ∀ n, 1 ≤ P n := by
    intro n
    induction n with
    | zero =>
      show 1 ≤ 31
      norm_num
    | succ n ih =>
      have hne : {k : ℕ | 1 ≤ k ∧ (g (P n) k).Prime}.Nonempty := exists_k hB (P n) ih
      have hmem := Nat.sInf_mem hne
      have hp : (g (P n) (leastK (P n))).Prime := hmem.2
      show 1 ≤ g (P n) (leastK (P n))
      exact hp.one_lt.le
  intro n
  exact exists_k hB (P n) (hpos n)
