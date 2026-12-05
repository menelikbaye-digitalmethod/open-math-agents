import OMAStatements.S_oeis_a339882
import Mathlib

/-! Proof outline. For `p = 2` take `x = 0, y = 1`. For a prime `p ≡ 3 (mod 8)` take the solution
of the Pell equation `x² = p y² + 1` with the least `y > 0` (it exists since `p` is not a square).

* `x` is even. Otherwise `y = 2w` and `u (u + 1) = p w²` for `x = 2u + 1`; the coprime factors give
  either `u + 1 = t², u = p s²`, a smaller Pell solution `(t, s)`, or `u = s², u + 1 = p t²`, which
  is impossible mod 4.
* So `x - 1` and `x + 1` are coprime with product `p y²`: either `x - 1 = s², x + 1 = p t²`, giving
  `s² - p t² = -2`, or `x - 1 = p s², x + 1 = t²`, giving `t² - p s² = 2`, impossible mod 8. -/

namespace OMA.P_a339882

lemma sqpair {a b c : ℕ} (h : Nat.Coprime a b) (hc : a * b = c ^ 2) :
    (∃ s, a = s ^ 2) ∧ (∃ t, b = t ^ 2) :=
  ⟨exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hc,
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm) (by rw [mul_comm]; exact hc)⟩

/-- Coprime factors of `p w²`: one is a square, the other `p` times a square. -/
lemma split {p u v w : ℕ} (hp : p.Prime) (h : Nat.Coprime u v) (hw : u * v = p * w ^ 2) :
    (∃ s t, u = p * s ^ 2 ∧ v = t ^ 2) ∨ (∃ s t, u = s ^ 2 ∧ v = p * t ^ 2) := by
  have hd : p ∣ u * v := ⟨w ^ 2, hw⟩
  rcases (Nat.Prime.dvd_mul hp).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · left
    have h2 : a * v = w ^ 2 := by
      have : p * (a * v) = p * w ^ 2 := by rw [← hw]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := sqpair (Nat.Coprime.coprime_mul_left h) h2
    exact ⟨s, t, by rw [hs], ht⟩
  · right
    have h2 : u * b = w ^ 2 := by
      have : p * (u * b) = p * w ^ 2 := by rw [← hw]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := sqpair (Nat.Coprime.coprime_mul_left_right h) h2
    exact ⟨s, t, hs, by rw [ht]⟩

lemma sq_mod8 (s : ℕ) : s ^ 2 % 8 = 0 ∨ s ^ 2 % 8 = 1 ∨ s ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt s (show 8 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases s % 8 <;> simp

lemma not_sq (p : ℕ) (hp : p.Prime) : ¬ IsSquare (p : ℤ) := fun h =>
  hp.prime.not_isSquare (Int.isSquare_natCast_iff.mp h)

theorem three (p : ℕ) (hp : p.Prime) (h3 : p % 8 = 3) :
    ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -2 := by
  classical
  obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (d := (p : ℤ)) (by exact_mod_cast hp.pos)
    (not_sq p hp)
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, x ^ 2 = p * y ^ 2 + 1 := by
    refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, x.natAbs, ?_⟩
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((p * y.natAbs ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      linarith
    exact_mod_cast h1
  have hspec := Nat.find_spec hex
  set y0 := Nat.find hex with hy0
  obtain ⟨hy0pos, x0, hx0⟩ := hspec
  have hp2 : p % 2 = 1 := by omega
  -- the minimal solution has `x0` even
  have heven : x0 % 2 = 0 := by
    by_contra hodd
    obtain ⟨u, rfl⟩ : ∃ u, x0 = 2 * u + 1 := ⟨x0 / 2, by omega⟩
    have e1 : 4 * (u ^ 2 + u) = p * y0 ^ 2 := by nlinarith [hx0]
    have hyev : y0 % 2 = 0 := by
      by_contra hyo
      have : y0 ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; rw [show y0 % 2 = 1 by omega]
      have : (p * y0 ^ 2) % 2 = 1 := by rw [Nat.mul_mod, hp2, this]
      generalize p * y0 ^ 2 = Q at e1 this
      generalize u ^ 2 = U at e1
      omega
    obtain ⟨w, hw⟩ : ∃ w, y0 = 2 * w := ⟨y0 / 2, by omega⟩
    have e2 : u * (u + 1) = p * w ^ 2 := by rw [hw] at e1; nlinarith [e1]
    have hcop : Nat.Coprime u (u + 1) := by rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
    rcases split hp hcop e2 with ⟨s, t, hs, ht⟩ | ⟨s, t, hs, ht⟩
    · -- a smaller Pell solution `(t, s)`
      have hwpos : 0 < w := by omega
      have hspos : 0 < s := by
        apply Nat.pos_of_ne_zero
        intro h
        subst s
        simp_all [hp.ne_zero]
      have htpos : 0 < t := by nlinarith
      have hst : s * t = w := by
        have : p * (s * t) ^ 2 = p * w ^ 2 := by rw [← e2, ht, hs]; ring
        have := Nat.eq_of_mul_eq_mul_left hp.pos this
        exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) this
      have hlt : s < y0 := by
        have : s ≤ w := by rw [← hst]; exact Nat.le_mul_of_pos_right s htpos
        omega
      have hPs : 0 < s ∧ ∃ x : ℕ, x ^ 2 = p * s ^ 2 + 1 := ⟨hspos, t, by rw [← ht, hs]⟩
      exact absurd (Nat.find_min' hex hPs) (by omega)
    · -- `s² + 1 = p t²` is impossible mod 8
      have e : (s ^ 2 + 1) % 8 = (p * t ^ 2) % 8 := by rw [← hs, ← ht]
      rw [Nat.add_mod, Nat.mul_mod, h3] at e
      have := sq_mod8 s; have := sq_mod8 t; omega
  -- `x0 - 1` and `x0 + 1` are coprime with product `p y0²`
  have hx1 : 1 ≤ x0 := by nlinarith [hx0]
  obtain ⟨m, rfl⟩ : ∃ m, x0 = m + 1 := ⟨x0 - 1, by omega⟩
  have hm : m * (m + 2) = p * y0 ^ 2 := by nlinarith [hx0]
  have hcop : Nat.Coprime m (m + 2) := by
    rw [Nat.coprime_self_add_right, Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by omega)
  rcases split hp hcop hm with ⟨s, t, hs, ht⟩ | ⟨s, t, hs, ht⟩
  · -- `t² = p s² + 2` is impossible mod 8
    exfalso
    have e : (t ^ 2) % 8 = (p * s ^ 2 + 2) % 8 := by rw [← ht, ← hs]
    rw [Nat.add_mod, Nat.mul_mod, h3] at e
    have := sq_mod8 s; have := sq_mod8 t; omega
  · refine ⟨s, t, ?_⟩
    have e : ((s ^ 2 + 2 : ℕ) : ℤ) = ((p * t ^ 2 : ℕ) : ℤ) := by rw [← hs, ← ht]
    push_cast at e
    linarith

theorem result : type_of% @OMA.S_oeis_a339882.main := by
  intro p hp h
  rcases h with h | h
  · have : p = 2 := by
      rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h2 | h2
      · omega
      · omega
    subst this
    exact ⟨0, 1, by norm_num⟩
  · exact three p hp h

end OMA.P_a339882

theorem OMA.solution : type_of% @OMA.S_oeis_a339882.main := OMA.P_a339882.result
