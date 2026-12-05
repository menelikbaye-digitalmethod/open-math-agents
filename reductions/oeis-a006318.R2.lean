import OMAStatements.S_oeis_a006318
import Mathlib.Tactic

-- Reduction oeis-a006318.R2 of A006318.
-- The finite range n = 3, 4 is PROVED here (witness primes 3 and 13); only the tail n > 4
-- remains as a hypothesis H2.

open Finset Polynomial OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R2

/-- The finite part: degrees 3 and 4, with explicit witness primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 4 → ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧ Irreducible (schroderPoly p n)

/-- The remaining tail: every degree above four has a witness prime below the bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧ Irreducible (schroderPoly p n)


lemma catalan4 : catalan 4 = 14 := by
  rw [catalan_succ]
  simp [Fin.sum_univ_four, catalan_zero, catalan_one, catalan_two, catalan_three]

private theorem poly4 : schroderPoly 13 4 = X^4 + C 2 * X^3 + C 6 * X^2 + C 22 * X + C 90 := by
  simp only [schroderPoly, Finset.sum_range_succ, schroder, catalan4, catalan_two, catalan_three, Nat.choose]
  norm_num

private theorem poly3 : schroderPoly 3 3 = X^3 + C 2 * X^2 + C 6 * X + C 22 := by
  simp only [schroderPoly, Finset.sum_range_succ, schroder, catalan_zero, catalan_one, catalan_two,
    catalan_three, Nat.choose]
  norm_num

private theorem hrootnum : ∀ r : ZMod 13, r^4 + 2*r^3 + 6*r^2 + 22*r + 90 ≠ 0 := by
  decide +kernel

private theorem hrootnum3 : ∀ r : ZMod 3, r^3 + 2*r^2 + 6*r + 22 ≠ 0 := by
  decide +kernel

private theorem hfac_coeff : ∀ a b c d : ZMod 13,
    a + c ≠ (2 : ZMod 13) ∨ a*c + b + d ≠ 6 ∨ a*d + b*c ≠ 22 ∨ b*d ≠ 90 := by
  decide +kernel

private theorem coeff_quad3 (a c : ZMod 13) : (C a * C c * X^2 : (ZMod 13)[X]).coeff 3 = 0 := by
  have h : C a * C c * X^2 = monomial 2 (a*c) := by
    rw [← map_mul, C_mul_X_pow_eq_monomial]
  rw [h]
  simp [coeff_monomial]

private theorem coeff_quad2 (a c : ZMod 13) : (C a * C c * X^2 : (ZMod 13)[X]).coeff 2 = a*c := by
  have h : C a * C c * X^2 = monomial 2 (a*c) := by
    rw [← map_mul, C_mul_X_pow_eq_monomial]
  rw [h]
  simp [coeff_monomial]

private theorem coeff_quad1 (a c : ZMod 13) : (C a * C c * X^2 : (ZMod 13)[X]).coeff 1 = 0 := by
  have h : C a * C c * X^2 = monomial 2 (a*c) := by
    rw [← map_mul, C_mul_X_pow_eq_monomial]
  rw [h]
  simp [coeff_monomial]

private theorem hfac : ∀ a b c d : ZMod 13,
    (X^2 + C a * X + C b) * (X^2 + C c * X + C d) ≠
      (X^4 + C 2 * X^3 + C 6 * X^2 + C 22 * X + C 90 : (ZMod 13)[X]) := by
  intro a b c d h
  have hcoeff : (X^2 + C a * X + C b) * (X^2 + C c * X + C d)
      = X^4 + (C a + C c) * X^3 + (C a * C c + C b + C d) * X^2
        + (C a * C d + C b * C c) * X + C b * C d := by
    ring
  rw [hcoeff] at h
  have eX3 : (X : (ZMod 13)[X]).coeff 3 = 0 := by rw [Polynomial.coeff_X]; norm_num
  have eX2 : (X : (ZMod 13)[X]).coeff 2 = 0 := by rw [Polynomial.coeff_X]; norm_num
  have h3 : a + c = 2 := by
    have hh := congrArg (fun q : (ZMod 13)[X] => q.coeff 3) h
    simp only [coeff_add, coeff_X_pow, add_mul, coeff_C_mul] at hh
    simpa [coeff_quad3, show (X^4 : (ZMod 13)[X]).coeff 3 = 0 from by simp,
      show (C 6 * X^2 : (ZMod 13)[X]).coeff 3 = 0 from by simp,
      show (C 22 * X : (ZMod 13)[X]).coeff 3 = 0 from by simp,
      show (C 90 : (ZMod 13)[X]).coeff 3 = 0 from by simp, eX3] using hh
  have h2 : a*c + b + d = 6 := by
    have hh := congrArg (fun q : (ZMod 13)[X] => q.coeff 2) h
    simp only [coeff_add, coeff_X_pow, add_mul, coeff_C_mul] at hh
    simpa [coeff_quad2, show (X^4 : (ZMod 13)[X]).coeff 2 = 0 from by simp,
      show (C 22 * X : (ZMod 13)[X]).coeff 2 = 0 from by simp,
      show (C 90 : (ZMod 13)[X]).coeff 2 = 0 from by simp,
      show (C a * X^3 : (ZMod 13)[X]).coeff 2 = 0 from by simp,
      show (C c * X^3 : (ZMod 13)[X]).coeff 2 = 0 from by simp, eX2] using hh
  have h1 : a*d + b*c = 22 := by
    have hh := congrArg (fun q : (ZMod 13)[X] => q.coeff 1) h
    simp only [coeff_add, coeff_X_pow, add_mul, coeff_C_mul] at hh
    simpa [coeff_quad1, show (X^4 : (ZMod 13)[X]).coeff 1 = 0 from by simp,
      show (C 6 * X^2 : (ZMod 13)[X]).coeff 1 = 0 from by simp,
      show (C 90 : (ZMod 13)[X]).coeff 1 = 0 from by simp,
      show (C a * X^3 : (ZMod 13)[X]).coeff 1 = 0 from by simp,
      show (C c * X^3 : (ZMod 13)[X]).coeff 1 = 0 from by simp,
      show (C 2 * X^3 : (ZMod 13)[X]).coeff 1 = 0 from by simp] using hh
  have h0 : b*d = 90 := by
    have hh := congrArg (fun q : (ZMod 13)[X] => q.coeff 0) h
    simp only [coeff_add, coeff_X_pow, add_mul, coeff_C_mul] at hh
    simpa [show (X^4 : (ZMod 13)[X]).coeff 0 = 0 from by simp,
      show (C 6 * X^2 : (ZMod 13)[X]).coeff 0 = 0 from by simp,
      show (C 22 * X : (ZMod 13)[X]).coeff 0 = 0 from by simp,
      show (C a * X^3 : (ZMod 13)[X]).coeff 0 = 0 from by simp,
      show (C c * X^3 : (ZMod 13)[X]).coeff 0 = 0 from by simp,
      show (C 2 * X^3 : (ZMod 13)[X]).coeff 0 = 0 from by simp] using hh
  rcases hfac_coeff a b c d with hh | hh | hh | hh
  · exact hh h3
  · exact hh h2
  · exact hh h1
  · exact hh h0

private theorem monic_quad {K : Type*} [Field K] {g : K[X]} (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simpa [hd] using hg.coeff_natDegree
  | k+3 =>
      have hzero : g.coeff (k+3) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
      rw [hzero]
      simp [coeff_X_pow]

private theorem schroder_degree (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  unfold schroderPoly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [schroder]
    · intro k hk hne
      have hkn : k < n + 1 := mem_range.mp hk
      have h : n ≠ n - k := by omega
      simp [h]
    · simp

private theorem schroder_monic (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).Monic := by
  unfold Monic leadingCoeff
  rw [schroder_degree p n]
  unfold schroderPoly
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [schroder]
  · intro k hk hne
    have hkn : k < n + 1 := mem_range.mp hk
    have h : n ≠ n - k := by omega
    simp [h]
  · simp

private theorem hroot4 : ∀ r : ZMod 13, (schroderPoly 13 4).eval r ≠ 0 := by
  intro r h
  rw [poly4] at h
  exact hrootnum r (by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] using h)

private theorem irreducible4 : Irreducible (schroderPoly 13 4) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hne1 : schroderPoly 13 4 ≠ 1 := by
    intro h
    have hh : (4 : ℕ) = 0 := by
      simpa [schroder_degree 13 4] using congrArg (fun q : (ZMod 13)[X] => q.natDegree) h
    omega
  rw [Polynomial.irreducible_of_monic (schroder_monic 13 4) hne1]
  intro f g hf hg hfg
  have hdegsum : f.natDegree + g.natDegree = 4 := by
    have := hf.natDegree_mul hg
    rw [hfg, schroder_degree 13 4] at this
    omega
  by_cases hf0 : f.natDegree = 0
  · left; exact (hf.natDegree_eq_zero).mp hf0
  by_cases hg0 : g.natDegree = 0
  · right; exact (hg.natDegree_eq_zero).mp hg0
  have hfpos : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
  have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
  have hfle : f.natDegree ≤ 3 := by omega
  have hfge : 1 ≤ f.natDegree := hfpos
  interval_cases hfdeg : f.natDegree
  · have hfe := hf.eq_X_add_C hfdeg
    have hfeval : f.eval (-(f.coeff 0)) = 0 := by rw [hfe]; simp
    have hz : (schroderPoly 13 4).eval (-(f.coeff 0)) = 0 := by
      rw [← hfg, Polynomial.eval_mul, hfeval, zero_mul]
    exact absurd hz (hroot4 _)
  · have hgdeg : g.natDegree = 2 := by omega
    have hff := monic_quad hf hfdeg
    have hgg := monic_quad hg hgdeg
    rw [hff, hgg, poly4] at hfg
    exact absurd hfg (hfac _ _ _ _)
  · have hgdeg : g.natDegree = 1 := by omega
    have hge := hg.eq_X_add_C hgdeg
    have hgeval : g.eval (-(g.coeff 0)) = 0 := by rw [hge]; simp
    have hz : (schroderPoly 13 4).eval (-(g.coeff 0)) = 0 := by
      rw [← hfg, Polynomial.eval_mul, hgeval, mul_zero]
    exact absurd hz (hroot4 _)

private theorem irreducible3 : Irreducible (schroderPoly 3 3) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [schroder_degree 3 3]
    norm_num
  · intro a h
    rw [poly3] at h
    exact hrootnum3 a (by
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.IsRoot] using h)


theorem H1_holds : H1 := by
  intro n hn hle
  interval_cases n
  · exact ⟨3, by norm_num, by norm_num, irreducible3⟩
  · exact ⟨13, by norm_num, by norm_num, irreducible4⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006318.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4
  · exact h1 n hn h
  · exact h2 n (by omega)

/-- After this reduction only the tail `H2` is open. -/
theorem main_of_tail (h2 : H2) : type_of% @OMA.S_oeis_a006318.main := main H1_holds h2

end OMA.R_oeis_a006318_R2
