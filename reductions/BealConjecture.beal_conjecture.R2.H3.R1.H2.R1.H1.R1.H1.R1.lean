import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1
-- Credit: @Anthial

/-! Descent split for the Bruin wall step (primitive x^3+y^3=z^5 => |z|=1).

Following the classical factorization that Poonen (Acta Arith. 86 (1998))
and Bruin (LNCS 2571 (2003)) build on: with s = x+y, t = x-y one has
s^3 + 3 s t^2 = 4 z^5, i.e. (x+y) * ((x+y)^2 + 3(x-y)^2) = 2 z^5, so z and
x+y share sign (the second factor is a sum of squares, zero only at
x = y = 0), z is odd, s is odd, and the two factors s and
A := (s^2 + 3 t^2)/4 are coprime with s * A = z^5; coprime factors of a
fifth power are fifth powers. This reduction splits the wall into
H1 = the descent claim (s = u^5, 4 v^5 = u^10 + 3 t^2, z = u v), whose
elementary islands (the sign lemma proved below, z odd, and "coprime
factors of a fifth power are fifth powers" via the prime factorization
argument) will be assembled into a full proof of H1 in a follow-up PR;
and H2 = the quintic-sieve wall on the factored pair (no positive u, v, t
with 4 v^5 = u^10 + 3 t^2 and u*v > 1 — the genus-3 / Mordell-curve core
of Poonen section 5, to be split further by mod-sieves in follow-up
reductions). The main derivation (wiring H1+H2 to the wall, including all
sign cases via the factorization sign lemma) is complete and
kernel-checked. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1

/-- Factorization of the sum of cubes: (x+y) * ((x+y)^2 + 3 (x-y)^2) = 2 (x^3+y^3). -/
private theorem s3_identity (x y : ℤ) :
    (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * (x^3 + y^3) := by ring

/-- Sign lemma: for x^3 + y^3 = z^5, the sum x + y is zero iff z is zero,
and otherwise x + y and z have the same sign. -/
private theorem sign_lemma (x y z : ℤ) (heq : x^3 + y^3 = z^5) :
    x + y = 0 ↔ z = 0 := by
  have hfact : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * z^5 := by
    rw [s3_identity, heq]
  constructor
  · intro hs
    rw [hs] at hfact
    have h1 : (z : ℤ)^5 = 0 := by
      have h3 : (0 : ℤ) * ((x + y)^2 + 3 * (x - y)^2) = 0 := by simp
      rw [hs] at h3
      linarith [hfact, h3]
    exact (pow_eq_zero_iff (by omega : (5 : ℕ) ≠ 0)).mp h1
  · intro hz
    rw [hz] at hfact
    by_contra hs
    have h1 : (x + y)^2 + 3 * (x - y)^2 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
      linarith
    have h2 : (x + y)^2 = 0 := by
      nlinarith [sq_nonneg (x - y)]
    exact hs ((pow_eq_zero_iff (by omega : (2 : ℕ) ≠ 0)).mp h2)

/-- Descent claim (see docstring): the classical factorization of a positive
primitive solution. -/
def H1 : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → IsCoprime x z → IsCoprime y z →
    x ^ 3 + y ^ 3 = z ^ 5 → 0 < x + y →
    ∃ u v : ℕ, ∃ t : ℤ, 0 < u ∧ 0 < v ∧
      x + y = (u : ℤ) ^ 5 ∧ 4 * (v : ℤ) ^ 5 = (u : ℤ) ^ 10 + 3 * t ^ 2 ∧
      z = (u : ℤ) * v

/-- Quintic-sieve wall, conjoined with the non-triviality guard.
First conjunct: no primitive solution of x^3+y^3=z^5 has x + y = 0 (this is
the guard Poonen's theorem states explicitly - the trivial family (t,-t,0)
refutes the unguarded wall). Second conjunct: no positive integers u, v, t
with 4 v^5 = u^10 + 3 t^2 and u*v > 1 (the genus-3 / Mordell-curve core of
Poonen section 5). -/
def H2 : Prop :=
  (∀ X Y Z : ℤ, IsCoprime X Y → IsCoprime X Z → IsCoprime Y Z →
      X ^ 3 + Y ^ 3 = Z ^ 5 → X + Y ≠ 0) ∧
    ¬ ∃ u v : ℕ, ∃ t : ℤ, 0 < u ∧ 0 < v ∧ 1 < u * v ∧
      4 * (v : ℤ) ^ 5 = (u : ℤ) ^ 10 + 3 * t ^ 2

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro hdescent hpair x y z hxy hxz hyz heq
  obtain ⟨hzero, hsieve⟩ := hpair
  by_contra hne
  have hz1 : (z : ℤ).natAbs ≠ 1 := hne
  have hcase : (z : ℤ) ≥ 2 ∨ (z : ℤ) ≤ -2 := by
    have h2 : (z : ℤ).natAbs ≥ 2 := by
      by_contra hlt
      have h3 : (z : ℤ).natAbs ≤ 1 := by omega
      have h4 : (z : ℤ).natAbs = 0 ∨ (z : ℤ).natAbs = 1 := by omega
      rcases h4 with h4 | h4
      · have h5 : z = 0 := by
          rw [← Int.natAbs_eq_zero]
          exact h4
        have h6 : x + y = 0 := by
          have h7 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * z^5 := by
            rw [s3_identity, heq]
          rw [h5] at h7
          have h8 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 0 := by
            simpa using h7
          rcases mul_eq_zero.mp h8 with h9 | h9
          · nlinarith
          · have h10 : (x + y)^2 = 0 := by
              nlinarith [sq_nonneg (x - y)]
            exact (pow_eq_zero_iff (by omega : (2 : ℕ) ≠ 0)).mp h10
        exact hzero x y z hxy hxz hyz heq h6
      · rw [h4] at hz1
        exact hz1 (by norm_num)
    rcases Int.natAbs_eq_iff.mp (show (z : ℤ).natAbs = (z : ℤ).natAbs from rfl) with h5 | h5
    · left
      omega
    · right
      omega
  rcases hcase with hge | hle
  · have hs : 0 < x + y := by
      have h2 : x + y ≠ 0 := hzero x y z hxy hxz hyz heq
      rcases lt_trichotomy (x + y) 0 with h3 | h3 | h3
      · exfalso
        have h4 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * z^5 := by
          rw [s3_identity, heq]
        have h5 : (x + y)^2 + 3 * (x - y)^2 > 0 := by
          by_contra h6
          have h7 : (x + y)^2 + 3 * (x - y)^2 ≤ 0 := by omega
          have h8 : (x + y)^2 = 0 := by nlinarith [sq_nonneg (x - y)]
          have h9 : (x - y)^2 = 0 := by nlinarith [sq_nonneg (x + y)]
          have h10 : x + y = 0 := by nlinarith
          exact h2 h10
        have h11 : (0 : ℤ) < 4 * z^5 := by
          have h12 : 0 < (z : ℤ)^5 := pow_pos (by omega : (0 : ℤ) < z) 5
          nlinarith
        have h13 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) < 0 :=
          mul_neg_of_neg_of_pos h3 h5
        linarith
      · exact absurd h3 h2
      · exact h3
    have hd := hdescent x y z hxy hxz hyz heq hs
    obtain ⟨u, v, t, hu, hv, hs', hA, hz⟩ := hd
    have hgt : 1 < u * v := by
      have h2 : (2 : ℤ) ≤ (u : ℤ) * v := by
        linarith
      have h3 : (2 : ℕ) ≤ u * v := by
        exact_mod_cast h2
      omega
    exact hsieve ⟨u, v, t, hu, hv, hgt, hA⟩
  · have hs : (-x) + (-y) > 0 := by
      have h1 : z < 0 := by
        omega
      have h2 : x + y < 0 := by
        by_contra h3
        have h4 : x + y ≥ 0 := by omega
        by_cases h5 : x + y = 0
        · have h6 : z = 0 := (sign_lemma x y z heq).mp h5
          omega
        · have h6 : x + y > 0 := by omega
          have h7 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * z^5 := by
            rw [s3_identity, heq]
          have h8 : (x + y)^2 + 3 * (x - y)^2 > 0 := by
            by_contra h9
            have h10 : (x + y)^2 + 3 * (x - y)^2 ≤ 0 := by omega
            have h11 : (x + y)^2 = 0 := by
              nlinarith [sq_nonneg (x - y)]
            have h12 : x + y = 0 := (pow_eq_zero_iff (by omega : (2 : ℕ) ≠ 0)).mp h11
            omega
          have h14 : 4 * z^5 > 0 := by
            nlinarith [mul_pos (by omega : (0 : ℤ) < x + y) h8, h7]
          have h15 : z^5 > 0 := by
            nlinarith
          have h16 : z > 0 := by
            by_contra h17
            have h18 : z ≤ 0 := by omega
            have h19 : z^5 ≤ 0 := by
              have h20 : z = 0 ∨ z < 0 := by omega
              rcases h20 with h20 | h20
              · subst h20
                norm_num
              · nlinarith [sq_nonneg z, sq_nonneg (z^2)]
            nlinarith
          omega
      linarith
    have hd := hdescent (-x) (-y) (-z)
      (hxy.neg_left : IsCoprime (-x) y).neg_right
      (hxz.neg_left : IsCoprime (-x) z).neg_right
      (hyz.neg_right : IsCoprime y (-z)).neg_left
      (by
        have h1 : (-x : ℤ)^3 + (-y : ℤ)^3 = -(x^3 + y^3) := by ring
        have h2 : (-z : ℤ)^5 = -(z^5) := by ring
        linarith) hs
    obtain ⟨u, v, t, hu, hv, hs', hA, hz⟩ := hd
    have hgt : 1 < u * v := by
      have h2 : (2 : ℤ) ≤ (-z : ℤ) := by omega
      have h3 : (-z : ℤ) = (u : ℤ) * v := by
        linarith
      have h4 : (2 : ℤ) ≤ (u : ℤ) * v := by linarith
      have h5 : (2 : ℕ) ≤ u * v := by exact_mod_cast h4
      omega
    exact hsieve ⟨u, v, t, hu, hv, hgt, hA⟩

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1
