import OMAStatements.S_oeis_a033235

-- Reduction oeis-a033235.R1 of A033235: Primes of the form x^2 + 55*y^2.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The recurrence b has characteristic polynomial F = X^4 + X^3 + X^2 - X + 1, and
-- b n is the fixed linear functional L (a0 + a1 X + a2 X^2 + a3 X^3) = 2 a0 + a1 - a3
-- applied to X^n mod F.  Complete splitting of F over ZMod p means X^p = X there, so
-- b p = 1 (mod p); this whole direction is proved below (lemma `split_imp_cong`), hence
-- the reduction has only two hypotheses:
--   H1: representation by x^2 + 55 y^2 implies complete splitting of F mod p
--       (the class-field-theory half: the splitting field is the ring class field of
--       discriminant -220),
--   H2: the congruence b p = 1 (mod p) implies representation by x^2 + 55 y^2.
-- All three statements were verified numerically for every prime p < 5*10^6.

namespace OMA.R_oeis_a033235_R1

open Polynomial

/-- `b n` is the value of the fixed linear functional `2 a0 + a1 - a3` on the
remainder of `X^n` modulo `X^4 + X^3 + X^2 - X + 1`. -/
private theorem key (n : ℕ) :
    ∃ a0 a1 a2 a3 : ℤ,
      (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial ℤ) ∣
        (X ^ n - (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3)) ∧
      OMA.S_oeis_a033235.b n = 2 * a0 + a1 - a3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · exact ⟨1, 0, 0, 0, by simp, by rfl⟩
      · exact ⟨0, 1, 0, 0, by simp, by rfl⟩
      · exact ⟨0, 0, 1, 0, by simp, by rfl⟩
      · exact ⟨0, 0, 0, 1, by simp, by rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨b0, b1, b2, b3, hbdiv, hbb⟩ := ih m (by omega)
      obtain ⟨c0, c1, c2, c3, hcdiv, hcb⟩ := ih (m + 1) (by omega)
      obtain ⟨d0, d1, d2, d3, hddiv, hdb⟩ := ih (m + 2) (by omega)
      obtain ⟨e0, e1, e2, e3, hediv, heb⟩ := ih (m + 3) (by omega)
      refine ⟨-e0 - d0 + c0 - b0, -e1 - d1 + c1 - b1, -e2 - d2 + c2 - b2,
        -e3 - d3 + c3 - b3, ?_, ?_⟩
      · have hEq : (X ^ (m + 4) - (C (-e0 - d0 + c0 - b0) + C (-e1 - d1 + c1 - b1) * X
              + C (-e2 - d2 + c2 - b2) * X ^ 2 + C (-e3 - d3 + c3 - b3) * X ^ 3) : Polynomial ℤ)
            = -(X ^ (m + 3) - (C e0 + C e1 * X + C e2 * X ^ 2 + C e3 * X ^ 3))
              - (X ^ (m + 2) - (C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3))
              + (X ^ (m + 1) - (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3))
              - (X ^ m - (C b0 + C b1 * X + C b2 * X ^ 2 + C b3 * X ^ 3))
              + X ^ m * (X ^ 4 + X ^ 3 + X ^ 2 - X + 1) := by
          simp only [map_add, map_sub, map_neg]
          ring
        rw [hEq]
        exact dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_neg.mpr hediv) hddiv) hcdiv) hbdiv)
          (dvd_mul_left _ _)
      · rw [show OMA.S_oeis_a033235.b (m + 4)
            = - OMA.S_oeis_a033235.b (m + 3) - OMA.S_oeis_a033235.b (m + 2)
              + OMA.S_oeis_a033235.b (m + 1) - OMA.S_oeis_a033235.b m from rfl]
        rw [heb, hdb, hcb, hbb]
        ring

/-- Complete splitting of `F` over `ZMod p` forces `b p ≡ 1 (mod p)`. -/
private theorem split_imp_cong (p : ℕ) (hp : Nat.Prime p)
    (hsplit : (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣ (X ^ p - X)) :
    (p : ℤ) ∣ (OMA.S_oeis_a033235.b p - 1) := by
  obtain ⟨a0, a1, a2, a3, hdiv, hb⟩ := key p
  have hfact : Fact p.Prime := ⟨hp⟩
  haveI := hfact
  have hmap : (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣
      (X ^ p - (C (a0 : ZMod p) + C (a1 : ZMod p) * X + C (a2 : ZMod p) * X ^ 2
        + C (a3 : ZMod p) * X ^ 3)) := by
    have h := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdiv
    simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one] using h
  have hdvd : (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣
      (C (a0 : ZMod p) + C (a1 : ZMod p) * X + C (a2 : ZMod p) * X ^ 2
        + C (a3 : ZMod p) * X ^ 3 - X) := by
    have h := dvd_sub hmap hsplit
    have h2 := (dvd_neg).2 h
    convert h2 using 1
    ring
  have hFdeg : (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)).degree = 4 := by
    compute_degree!
  have hDdeg : (C (a0 : ZMod p) + C (a1 : ZMod p) * X + C (a2 : ZMod p) * X ^ 2
      + C (a3 : ZMod p) * X ^ 3 - X : Polynomial (ZMod p)).degree < 4 := by
    compute_degree!
  have hD0 : (C (a0 : ZMod p) + C (a1 : ZMod p) * X + C (a2 : ZMod p) * X ^ 2
      + C (a3 : ZMod p) * X ^ 3 - X : Polynomial (ZMod p)) = 0 :=
    eq_zero_of_dvd_of_degree_lt hdvd (by rw [hFdeg]; exact hDdeg)
  have coeff0 : (a0 : ZMod p) = 0 := by
    have h := congrArg (fun R : Polynomial (ZMod p) => R.coeff 0) hD0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simp at h
    exact h
  have coeff1 : (a1 : ZMod p) = 1 := by
    have h := congrArg (fun R : Polynomial (ZMod p) => R.coeff 1) hD0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simp at h
    exact sub_eq_zero.mp h
  have coeff3 : (a3 : ZMod p) = 0 := by
    have h := congrArg (fun R : Polynomial (ZMod p) => R.coeff 3) hD0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simp at h
    exact h
  have h0 : (p : ℤ) ∣ a0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a0 p).1 coeff0
  have h1 : (p : ℤ) ∣ (a1 - 1) := by
    have hz : (((a1 - 1 : ℤ)) : ZMod p) = 0 := by
      push_cast
      rw [coeff1]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a1 - 1) p).1 hz
  have h3 : (p : ℤ) ∣ a3 := (ZMod.intCast_zmod_eq_zero_iff_dvd a3 p).1 coeff3
  have hcomb : (p : ℤ) ∣ (2 * a0 + (a1 - 1) - a3) := by
    have h2 : (p : ℤ) ∣ (2 * a0 + (a1 - 1) + (-a3)) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_right h0 2) h1) (dvd_neg.mpr h3)
    have he : 2 * a0 + (a1 - 1) + (-a3) = 2 * a0 + (a1 - 1) - a3 := by ring
    exact he ▸ h2
  rw [hb]
  have he2 : 2 * a0 + (a1 - 1) - a3 = 2 * a0 + a1 - a3 - 1 := by ring
  rw [he2] at hcomb
  exact hcomb

/-- Representation by `x^2 + 55 y^2` forces complete splitting of `F` over `ZMod p`
(the class-field-theory half: the splitting field of `F` is the ring class field of
discriminant -220). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 55 * y ^ 2) →
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial (ZMod p)) ∣
        (Polynomial.X ^ p - Polynomial.X)

/-- `b p ≡ 1 (mod p)` forces `p` to be represented by `x^2 + 55 y^2`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    (p : ℤ) ∣ (OMA.S_oeis_a033235.b p - 1) →
      (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 55 * y ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033235.main := by
  intro h1 h2 p hp
  constructor
  · intro hrep
    exact split_imp_cong p hp (h1 p hp hrep)
  · intro hdiv
    exact h2 p hp hdiv

end OMA.R_oeis_a033235_R1
