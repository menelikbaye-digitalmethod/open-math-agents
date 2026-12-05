import OMAStatements.S_oeis_a336792
import Mathlib

-- Problem: OEIS A336792, every prime p ≡ 3 (mod 8) gives a solution of x^2 - p y^2 = -2.
-- Upstream: formal-conjectures statements/oeis-a336792.lean:0 (declaration OMA.S_oeis_a336792.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Classical descent on the least solution `u > 1` of `u² = p v² + 1` (Pell, Mathlib).
* `u` odd forces `v` even (mod 8); with `u = 2s+1`, `v = 2t`: `s(s+1) = p t²`, coprime factors.
  If `p ∣ s`: `s+1 = b²`, `s = p a²`, so `b² = p a² + 1` with `1 < b < u`, against minimality.
  If `p ∣ s+1`: `b² + 1 = p a²`, impossible mod 8.
* `u` even forces `v` odd; with `u = 2r+2`: `(2r+1)(2r+3) = p v²`, coprime factors.
  If `p ∣ 2r+1`: `b² = p a² + 2`, impossible mod 8. If `p ∣ 2r+3`: `b² - p a² = -2`. -/

namespace A336792Aux

open OMA.S_oeis_a336792

theorem k8a : ∀ x y : ZMod 8, x ^ 2 + 1 ≠ 3 * y ^ 2 := by decide
theorem k8b : ∀ x y : ZMod 8, x ^ 2 ≠ 3 * y ^ 2 + 2 := by decide
theorem k8c : ∀ s t : ZMod 8, (2 * s + 1) ^ 2 ≠ 3 * (2 * t) ^ 2 + 1 → True := by decide
theorem k8d : ∀ s t : ZMod 8, (2 * s) ^ 2 ≠ 3 * (2 * t) ^ 2 + 1 := by decide
theorem k8e : ∀ s t : ZMod 8, (2 * s + 1) ^ 2 ≠ 3 * (2 * t + 1) ^ 2 + 1 := by decide
theorem k8f : ∀ r : ZMod 8, r * r ≠ 3 := by decide

theorem sq_of_coprime_mul (m n w : ℕ) (hc : Nat.Coprime m n) (h : m * n = w ^ 2) :
    (∃ a, m = a ^ 2) ∧ (∃ b, n = b ^ 2) :=
  ⟨exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc) h,
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc.symm) (by rw [mul_comm]; exact h)⟩

theorem solve : ∀ p : ℕ, p.Prime → p % 8 = 3 →
    ∃ x y : ℤ, 0 < y ∧ x ^ 2 - (p : ℤ) * y ^ 2 = -2 := by
  intro p hp hp8
  classical
  have hp8' : (p : ZMod 8) = 3 := by
    rw [← ZMod.natCast_mod, hp8]
    rfl
  have hns : ¬ IsSquare (p : ℤ) := by
    rintro ⟨r, hr⟩
    have := congrArg (Int.cast : ℤ → ZMod 8) hr
    push_cast at this
    rw [hp8'] at this
    exact k8f _ this.symm
  obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (by exact_mod_cast hp.pos) hns
  have hQ : ∃ u : ℕ, 1 < u ∧ ∃ v : ℕ, u ^ 2 = p * v ^ 2 + 1 := by
    refine ⟨x.natAbs, ?_, y.natAbs, ?_⟩
    · have hv : 1 ≤ y.natAbs := Int.natAbs_pos.2 hy
      have huv : x.natAbs ^ 2 = p * y.natAbs ^ 2 + 1 := by
        have h1 := Int.natAbs_pow_two x
        have h2 := Int.natAbs_pow_two y
        have : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((p * y.natAbs ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs, sq_abs]
          linarith
        exact_mod_cast this
      have h1 : 2 ≤ p * y.natAbs ^ 2 :=
        le_trans hp.two_le (Nat.le_mul_of_pos_right p (by positivity))
      by_contra hc
      push Not at hc
      have : x.natAbs ^ 2 ≤ 1 := by
        calc x.natAbs ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hc 2
          _ = 1 := by norm_num
      omega
    · have h1 := Int.natAbs_pow_two x
      have h2 := Int.natAbs_pow_two y
      have : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((p * y.natAbs ^ 2 + 1 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        linarith
      exact_mod_cast this
  obtain ⟨hu1, v0, huv⟩ := Nat.find_spec hQ
  have hmin : ∀ u < Nat.find hQ, ¬ (1 < u ∧ ∃ v : ℕ, u ^ 2 = p * v ^ 2 + 1) :=
    fun u hu => Nat.find_min hQ hu
  have hcast : ∀ a b : ℕ, a = b → (a : ZMod 8) = (b : ZMod 8) := fun a b h => by rw [h]
  rcases Nat.even_or_odd' (Nat.find hQ) with ⟨s, hs | hs⟩ <;>
    rcases Nat.even_or_odd' v0 with ⟨t, ht | ht⟩
  · -- u even, v even: impossible mod 8
    rw [hs, ht] at huv
    have := hcast _ _ huv
    push_cast at this
    rw [hp8'] at this
    exact absurd this (k8d _ _)
  · -- u even, v odd: the main case
    rw [hs] at hu1 huv
    rw [ht] at huv
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have h1 : (2 * r + 1) * (2 * r + 3) = p * (2 * t + 1) ^ 2 := by nlinarith [huv]
    have hc : Nat.Coprime (2 * r + 1) (2 * r + 3) := by
      have e : 2 * r + 3 = 2 + (2 * r + 1) := by ring
      rw [Nat.Coprime, e, Nat.gcd_add_self_right]
      exact Nat.coprime_two_right.2 ⟨r, rfl⟩
    have hdvd : p ∣ (2 * r + 1) * (2 * r + 3) := ⟨(2 * t + 1) ^ 2, h1⟩
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- p ∣ 2r+1: impossible mod 8
      have h2 : m * (2 * r + 3) = (2 * t + 1) ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← mul_assoc, ← hm, h1]
      have hc2 : Nat.Coprime m (2 * r + 3) :=
        Nat.Coprime.coprime_dvd_left ⟨p, by rw [hm, mul_comm]⟩ hc
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_of_coprime_mul _ _ _ hc2 h2
      have h3 : b ^ 2 = p * a ^ 2 + 2 := by rw [← hb, ← ha, ← hm]
      have := hcast _ _ h3
      push_cast at this
      rw [hp8'] at this
      exact absurd this (k8b _ _)
    · -- p ∣ 2r+3: the solution
      have h2 : (2 * r + 1) * m = (2 * t + 1) ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [mul_left_comm, ← hm, h1]
      have hc2 : Nat.Coprime (2 * r + 1) m :=
        Nat.Coprime.coprime_dvd_right ⟨p, by rw [hm, mul_comm]⟩ hc
      obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := sq_of_coprime_mul _ _ _ hc2 h2
      have h3 : b ^ 2 + 2 = p * a ^ 2 := by rw [← hb, ← ha, ← hm]
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · rw [h] at h3; simp at h3
        · exact h
      refine ⟨(b : ℤ), (a : ℤ), by exact_mod_cast ha0, ?_⟩
      have : ((b ^ 2 + 2 : ℕ) : ℤ) = ((p * a ^ 2 : ℕ) : ℤ) := by rw [h3]
      push_cast at this
      linarith
  · -- u odd, v even
    rw [hs] at hu1 huv hmin
    rw [ht] at huv
    have hs1 : 1 ≤ s := by omega
    have h1 : s * (s + 1) = p * t ^ 2 := by nlinarith [huv]
    have hc : Nat.Coprime s (s + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right s)
    have hdvd : p ∣ s * (s + 1) := ⟨t ^ 2, h1⟩
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- p ∣ s: a smaller solution
      have h2 : m * (s + 1) = t ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← mul_assoc, ← hm, h1]
      have hc2 : Nat.Coprime m (s + 1) :=
        Nat.Coprime.coprime_dvd_left ⟨p, by rw [hm, mul_comm]⟩ hc
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_of_coprime_mul _ _ _ hc2 h2
      have h3 : b ^ 2 = p * a ^ 2 + 1 := by rw [← hb, ← ha, ← hm]
      have hb1 : 1 < b := by
        by_contra hc3
        push Not at hc3
        have : b ^ 2 ≤ 1 := by
          calc b ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hc3 2
            _ = 1 := by norm_num
        omega
      have hb2 : b < 2 * s + 1 := by
        have : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
        omega
      exact (hmin b hb2 ⟨hb1, a, h3⟩).elim
    · -- p ∣ s+1: impossible mod 8
      have h2 : s * m = t ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [mul_left_comm, ← hm, h1]
      have hc2 : Nat.Coprime s m :=
        Nat.Coprime.coprime_dvd_right ⟨p, by rw [hm, mul_comm]⟩ hc
      obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := sq_of_coprime_mul _ _ _ hc2 h2
      have h3 : b ^ 2 + 1 = p * a ^ 2 := by rw [← hb, ← ha, ← hm]
      have := hcast _ _ h3
      push_cast at this
      rw [hp8'] at this
      exact absurd this (k8a _ _)
  · -- u odd, v odd: impossible mod 8
    rw [hs, ht] at huv
    have := hcast _ _ huv
    push_cast at this
    rw [hp8'] at this
    exact absurd this (k8e _ _)

end A336792Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a336792.main := A336792Aux.solve
