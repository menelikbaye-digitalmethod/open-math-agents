import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3: hypothesis H3 of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R2
-- Credit: @Anthial

/-! Factorization island of the classical descent for `x^3 + y^3 = z^5`.

For primitive `x, y` with `s = x + y > 0`, `z > 0`, `3 ∤ s`: with
`A = (s^2 + 3 t^2)/4` (t = x - y) one has `s * A = z^5` and
`gcd(s, A) = 1`: a common prime divisor is odd, divides `3 t^2`, divides
neither `3` (as `3 ∤ s`) nor `t` (as `gcd(s,t) ∣ 2 gcd(x,y) = 2`), a
contradiction; `2` divides `A` only together with `s` (parity of
`s^2 + 3 t^2`), which forces `2 ∣ x, y`. Coprime factors of the fifth
power `z^5` are fifth powers (`exists_eq_pow_of_mul_eq_pow`), giving
`s = u^5`, `A = v^5`, `z = u v`, and `4 v^5 = u^10 + 3 t^2` is
`4A = s^2 + 3t^2` rewritten. -/

namespace Probe


theorem hprod_aux (x y z : ℤ) (heq : x^3 + y^3 = z^5) :
    (x + y) * ((x + y)^2 + 3 * (x - y)^2) = 4 * z^5 := by
  have h1 : (x + y) * ((x + y)^2 + 3 * (x - y)^2) = (x + y)^3 + 3 * (x + y) * (x - y)^2 := by ring
  have h2 : (x + y)^3 + 3 * (x + y) * (x - y)^2 = 4 * (x^3 + y^3) := by ring
  rw [h1, h2, heq]

theorem descent (x y z : ℤ) (hxy : IsCoprime x y) (heq : x^3 + y^3 = z^5)
    (hs : 0 < x + y) (hz0 : 0 < z) (h3s : ¬ (3 : ℤ) ∣ x + y) :
    ∃ u v : ℕ, ∃ t : ℤ, 0 < u ∧ 0 < v ∧
      x + y = (u : ℤ)^5 ∧ 4 * (v : ℤ)^5 = (u : ℤ)^10 + 3 * t^2 ∧ z = (u : ℤ) * v := by
  set s : ℤ := x + y with hsdef
  set t : ℤ := x - y with htdef
  have hprod : s * (s^2 + 3 * t^2) = 4 * z^5 := by
    rw [hsdef, htdef]
    exact hprod_aux x y z heq
  have hs0 : (0 : ℤ) < s := hs
  have hdiv4 : (4 : ℤ) ∣ s^2 + 3 * t^2 := by
    have h1 : s^2 + 3 * t^2 = (s + t) * (s - t) + 4 * t^2 := by ring
    have h2 : s + t = 2 * x := by rw [hsdef, htdef]; ring
    have h3 : s - t = 2 * y := by rw [hsdef, htdef]; ring
    rw [h1, h2, h3]
    exact ⟨x * y + t^2, by ring⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℤ, s^2 + 3 * t^2 = 4 * A :=
    ⟨(s^2 + 3 * t^2) / 4, (Int.mul_ediv_cancel' hdiv4).symm⟩
  have hprodA : s * A = z^5 := by
    have h2 : s * (s^2 + 3 * t^2) = 4 * (s * A) := by
      rw [hAdef]; ring
    linarith
  have hA0 : (0 : ℤ) < A := by
    have h1 : 0 < s * A := by
      have h2 : (0 : ℤ) < z^5 := pow_pos hz0 5
      linarith
    nlinarith
  have hxy1 : (Int.gcd x y : ℤ) = 1 := by
    norm_cast
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact hxy
  have hgcdst : (Int.gcd s t : ℤ) ∣ 2 := by
    have h2x : (2 : ℤ) * x = s + t := by rw [hsdef, htdef]; ring
    have h2y : (2 : ℤ) * y = s - t := by rw [hsdef, htdef]; ring
    have h1 : (Int.gcd s t : ℤ) ∣ s + t := dvd_add (Int.gcd_dvd_left s t) (Int.gcd_dvd_right s t)
    have h2 : (Int.gcd s t : ℤ) ∣ s - t := dvd_sub (Int.gcd_dvd_left s t) (Int.gcd_dvd_right s t)
    have h1' : (Int.gcd s t : ℤ) ∣ 2 * x := by rw [h2x]; exact h1
    have h2' : (Int.gcd s t : ℤ) ∣ 2 * y := by rw [h2y]; exact h2
    have hg : (Int.gcd s t : ℤ) ∣ (Int.gcd (2 * x) (2 * y) : ℤ) := by
      have h1 : (Int.gcd s t : ℤ) ∣ ((2 * x).natAbs : ℤ) :=
        (Int.dvd_natAbs (b := 2 * x)).mpr h1'
      have h2 : (Int.gcd s t : ℤ) ∣ ((2 * y).natAbs : ℤ) :=
        (Int.dvd_natAbs (b := 2 * y)).mpr h2'
      have h1n : (Int.gcd s t : ℕ) ∣ (2 * x).natAbs := by exact_mod_cast h1
      have h2n : (Int.gcd s t : ℕ) ∣ (2 * y).natAbs := by exact_mod_cast h2
      have h : (Int.gcd s t : ℕ) ∣ Int.gcd (2 * x) (2 * y) := by
        simpa [Int.gcd] using Nat.dvd_gcd h1n h2n
      exact_mod_cast h
    have hg2 : (Int.gcd (2 * x) (2 * y) : ℤ) = 2 := by
      rw [Int.gcd_mul_left]
      rw [show ((2 : ℤ).natAbs) = 2 from rfl]
      norm_cast
      have h1 : Int.gcd x y = 1 := by exact_mod_cast hxy1
      rw [h1]
    rw [hg2] at hg
    exact hg
  have hsc : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by linarith)
  have hAc : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg (by linarith)
  have hzc : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by linarith)
  -- Coprimality of s and A.
  have hcop : Nat.Coprime s.natAbs A.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hpdvd⟩ :=
      Nat.exists_prime_and_dvd (by omega : s.natAbs.gcd A.natAbs ≠ 1)
    have hps : (p : ℤ) ∣ s := by
      have h1 : (p : ℕ) ∣ s.natAbs := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
      have h2 : (p : ℤ) ∣ (s.natAbs : ℤ) := by exact_mod_cast h1
      rw [← hsc]; exact h2
    have hpA : (p : ℤ) ∣ A := by
      have h1 : (p : ℕ) ∣ A.natAbs := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
      have h2 : (p : ℤ) ∣ (A.natAbs : ℤ) := by exact_mod_cast h1
      rw [← hAc]; exact h2
    have h3 : (p : ℤ) ∣ 3 * t^2 := by
      have h4 : (p : ℤ) ∣ s^2 + 3 * t^2 := by
        rw [hAdef]; exact dvd_mul_of_dvd_right hpA 4
      have h5 : (p : ℤ) ∣ s^2 := dvd_pow hps (by norm_num : (2 : ℕ) ≠ 0)
      have := dvd_sub h4 h5
      simpa using this
    by_cases h6 : (p : ℤ) ∣ 3
    · have hp3eq : p = 3 := by
        have h7 : p ∣ 3 := by exact_mod_cast h6
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h7 with h8 | h8
        · exact absurd h8 (Nat.Prime.ne_one hp)
        · exact h8
      have h9 : (3 : ℤ) ∣ s := by simpa [hp3eq] using hps
      exact h3s (hsdef ▸ h9)
    · have hpt : (p : ℤ) ∣ t := by
        have h8 : Nat.Coprime p 3 := by
          rw [Nat.coprime_comm, Nat.coprime_primes (by decide : Nat.Prime 3) hp]
          intro h9
          exact h6 (by
            have h10 : (p : ℤ) ∣ (3 : ℤ) := by
              rw [← h9]
              exact dvd_refl _
            exact h10)
        have h9 : (p : ℤ) ∣ t^2 := by
          have h11 : IsCoprime (p : ℤ) (3 : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            norm_cast
          exact h11.dvd_of_dvd_mul_left h3
        have h12 : Nat.Prime (p : ℤ).natAbs := by simpa using hp
        exact (Int.prime_iff_natAbs_prime.mpr h12).dvd_of_dvd_pow h9
      have h10 : (p : ℤ) ∣ (Int.gcd s t : ℤ) := by
        have h1 : (p : ℤ) ∣ (s.natAbs : ℤ) := (Int.dvd_natAbs (b := s)).mpr hps
        have h2 : (p : ℤ) ∣ (t.natAbs : ℤ) := (Int.dvd_natAbs (b := t)).mpr hpt
        have h1n : p ∣ s.natAbs := by exact_mod_cast h1
        have h2n : p ∣ t.natAbs := by exact_mod_cast h2
        have h : p ∣ Int.gcd s t := by
          simpa [Int.gcd] using Nat.dvd_gcd h1n h2n
        exact_mod_cast h
      have h11 : (p : ℤ) ∣ 2 := dvd_trans h10 hgcdst
      have h12 : p ∣ 2 := by exact_mod_cast h11
      have h13 : p = 2 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h12 with h13 | h13
        · exact absurd h13 (Nat.Prime.ne_one hp)
        · exact h13
      have h14 : (2 : ℤ) ∣ s := by simpa [h13] using hps
      have h15 : (2 : ℤ) ∣ t := by simpa [h13] using hpt
      obtain ⟨s', hs'⟩ : ∃ s' : ℤ, s = 2 * s' := ⟨s / 2, (Int.mul_ediv_cancel' h14).symm⟩
      obtain ⟨t', ht'⟩ : ∃ t' : ℤ, t = 2 * t' := ⟨t / 2, (Int.mul_ediv_cancel' h15).symm⟩
      have hA' : A = s' ^ 2 + 3 * t' ^ 2 := by
        have h1 : s ^ 2 + 3 * t ^ 2 = 4 * A := hAdef
        rw [hs', ht'] at h1
        linarith
      have hA2 : (2 : ℤ) ∣ A := by simpa [h13] using hpA
      have hpar' : s' % 2 = t' % 2 := by
        have key : (s' ^ 2 + 3 * t' ^ 2) % 2 = 0 := by
          rw [← hA']
          exact Int.emod_eq_zero_of_dvd hA2
        have h2 : s' % 2 = 0 ∨ s' % 2 = 1 := by omega
        have h3 : t' % 2 = 0 ∨ t' % 2 = 1 := by omega
        rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · rw [h2, h3]
          · have e1 : (s' ^ 2) % 2 = 0 := by
              rw [pow_two, Int.mul_emod, h2]
              norm_num
            have e3 : (3 * t' ^ 2) % 2 = 1 := by
              have h4 : t' ^ 2 % 2 = 1 := by
                rw [pow_two, Int.mul_emod, h3]
                norm_num
              rw [Int.mul_emod, h4]
              norm_num
            rw [Int.add_emod, e1, e3] at key
            norm_num at key
        · rcases h3 with h3 | h3
          · have e1 : (s' ^ 2) % 2 = 1 := by
              rw [pow_two, Int.mul_emod, h2]
              norm_num
            have e3 : (3 * t' ^ 2) % 2 = 0 := by
              have h4 : t' ^ 2 % 2 = 0 := by
                rw [pow_two, Int.mul_emod, h3]
                norm_num
              rw [Int.mul_emod, h4]
              norm_num
            rw [Int.add_emod, e1, e3] at key
            norm_num at key
          · rw [h2, h3]
      have hx2 : (2 : ℤ) ∣ x := by
        have h3 : x = s' + t' := by
          have h4 : s + t = 2 * x := by rw [hsdef, htdef]; ring
          rw [hs', ht'] at h4
          linarith
        rw [h3, Int.dvd_iff_emod_eq_zero, Int.add_emod, hpar']
        have h5 : t' % 2 = 0 ∨ t' % 2 = 1 := by omega
        rcases h5 with h5 | h5 <;> norm_num [h5]
      have hy2 : (2 : ℤ) ∣ y := by
        have h3 : y = s' - t' := by
          have h4 : s - t = 2 * y := by rw [hsdef, htdef]; ring
          rw [hs', ht'] at h4
          linarith
        rw [h3, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hpar']
        have h5 : s' % 2 = 0 ∨ s' % 2 = 1 := by omega
        rcases h5 with h5 | h5 <;> norm_num [h5]
      have hc : (2 : ℤ) ∣ Int.gcd x y := by
        exact_mod_cast (Int.dvd_gcd hx2 hy2)
      rw [hxy1] at hc
      exact absurd hc (by norm_num)
  -- Coprime factors of a fifth power are fifth powers.
  have hmul : s.natAbs * A.natAbs = z.natAbs^5 := by
    have h1 : (s.natAbs : ℤ) * (A.natAbs : ℤ) = (z.natAbs : ℤ)^5 := by
      rw [hsc, hAc, hzc]
      exact hprodA
    exact_mod_cast h1
  obtain ⟨uu, hu5⟩ : ∃ uu : ℕ, s.natAbs = uu^5 := by
    obtain ⟨w1, hw1⟩ :=
      exists_eq_pow_of_mul_eq_pow (α := ℕ) (c := z.natAbs) (k := 5)
        (by
          rw [Nat.isUnit_iff]
          exact hcop)
        (by simpa using hmul)
    exact ⟨w1, hw1⟩
  have hmul2 : A.natAbs * uu^5 = z.natAbs^5 := by
    rw [← hu5, mul_comm]
    exact hmul
  obtain ⟨vv, hv5⟩ : ∃ vv : ℕ, A.natAbs = vv^5 := by
    obtain ⟨w2, hw2⟩ :=
      exists_eq_pow_of_mul_eq_pow (α := ℕ) (c := z.natAbs) (k := 5)
        (by
          rw [Nat.isUnit_iff]
          have h2 : Nat.Coprime A.natAbs s.natAbs := Nat.coprime_comm.mpr hcop
          rw [hu5] at h2
          exact h2)
        (by simpa using hmul2)
    exact ⟨w2, hw2⟩
  have hu0 : 0 < uu := by
    by_contra h
    have h1 : uu = 0 := by omega
    rw [h1] at hu5
    have h2 : s.natAbs = 0 := by simpa using hu5
    have h3 : s = 0 := by
      rw [← Int.natAbs_eq_zero]
      exact_mod_cast h2
    linarith
  have hv0 : 0 < vv := by
    by_contra h
    have h1 : vv = 0 := by omega
    rw [h1] at hv5
    have h2 : A.natAbs = 0 := by simpa using hv5
    have h3 : A = 0 := by
      rw [← Int.natAbs_eq_zero]
      exact_mod_cast h2
    linarith
  have hzuv : z.natAbs = uu * vv := by
    have h1 : (uu * vv : ℕ)^5 = z.natAbs^5 := by
      calc (uu * vv : ℕ)^5 = uu^5 * vv^5 := by ring
        _ = s.natAbs * A.natAbs := by rw [← hu5, ← hv5]
        _ = z.natAbs^5 := hmul
    exact (Nat.pow_left_injective (by omega : (5 : ℕ) ≠ 0) h1).symm
  refine ⟨uu, vv, t, hu0, hv0, ?_, ?_, ?_⟩
  · have h1 : (s : ℤ) = (uu : ℤ)^5 := by
      rw [← hsc, hu5]
      norm_cast
    rw [hsdef]
    exact h1
  · have h1 : (s : ℤ) = (uu : ℤ)^5 := by
      rw [← hsc, hu5]
      norm_cast
    have h2 : (A : ℤ) = (vv : ℤ)^5 := by
      rw [← hAc, hv5]
      norm_cast
    have h3 : s^2 + 3 * t^2 = 4 * A := hAdef
    rw [h1, h2] at h3
    have h4 : ((uu : ℤ)^5)^2 = (uu : ℤ)^10 := by ring
    rw [h4] at h3
    exact h3.symm
  · have h1 : (z : ℤ) = (uu : ℤ) * vv := by
      rw [← hzc, hzuv]
      norm_cast
    exact h1

end Probe

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro x y z hxy heq hs hz0 h3s
  exact Probe.descent x y z hxy heq hs hz0 h3s
