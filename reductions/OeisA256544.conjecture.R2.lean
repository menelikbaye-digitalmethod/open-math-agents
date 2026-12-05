import FormalConjectures.OEIS.«256544»

import Mathlib

/-!
A flexible congruence approach to rounded triangular numbers.

The greedy range argument follows the merged R1 reduction by @marcusbuffett.
The passage from odd squares to triangular numbers follows @MattGaiser's
merged R1.H1.R1 reduction.
-/

namespace OMA.R_OeisA256544_conjecture_R2

open Nat

/-- At least one choice of the third square residue is soluble at every prime power.
A candidate is obtained by taking 8r+1 to be the square of the odd part of m
modulo 8m. This makes 8r+3 coprime to the modulus, so local square lifting
at primes dividing 8m and the ordinary three-square local test elsewhere apply. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n : ℕ,
    ∃ r < m, Nat.Coprime (8 * r + 3) m ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c : ℤ,
        Int.ModEq (8 * m) (a ^ 2) 1 ∧
        Int.ModEq (8 * m) (b ^ 2) 1 ∧
        Int.ModEq (8 * m) (c ^ 2) (8 * r + 1) ∧
        Int.ModEq ((p : ℤ) ^ k) (a ^ 2 + b ^ 2 + c ^ 2) (8 * (m * n + r) + 3)

/-- Uniform global representation in the union of the admissible residue classes.
The global solution may choose its third square residue. This flexibility avoids
forcing a single residue class uniformly just beyond the greedy range. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n : ℕ,
    let g := fun b : ℕ => triangular (m * (b + 1)) / m
    g (g (g 0)) < n →
    (∃ r < m, Nat.Coprime (8 * r + 3) m ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c : ℤ,
        Int.ModEq (8 * m) (a ^ 2) 1 ∧
        Int.ModEq (8 * m) (b ^ 2) 1 ∧
        Int.ModEq (8 * m) (c ^ 2) (8 * r + 1) ∧
        Int.ModEq ((p : ℤ) ^ k) (a ^ 2 + b ^ 2 + c ^ 2) (8 * (m * n + r) + 3)) →
    ∃ r < m, Nat.Coprime (8 * r + 3) m ∧ ∃ a b c : ℤ,
      Int.ModEq (8 * m) (a ^ 2) 1 ∧
      Int.ModEq (8 * m) (b ^ 2) 1 ∧
      Int.ModEq (8 * m) (c ^ 2) (8 * r + 1) ∧
      a ^ 2 + b ^ 2 + c ^ 2 = 8 * (m * n + r) + 3

lemma twiceTri (x : ℕ) : 2 * triangular x = x*(x+1) := by
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self x).two_dvd

private lemma triStep (x : ℕ) : triangular (x+1) = triangular x + (x+1) := by
  nlinarith only [twiceTri x, twiceTri (x+1)]

private lemma peel (m b : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : n ≤ triangular (m*(b+1))/m) :
    ∃ x r : ℕ, r ≤ b ∧ n = triangular x / m + r := by
  have cover (k : ℕ) (hk : k ≤ m*(b+1)) (h : n ≤ triangular k/m) :
      ∃ x r : ℕ, r ≤ b ∧ n = triangular x / m + r := by
    induction k with
    | zero =>
      exact ⟨0, 0, Nat.zero_le _, by simpa using Nat.eq_zero_of_le_zero (by simpa using h)⟩
    | succ k ih =>
      by_cases prev : n ≤ triangular k / m
      · exact ih (by omega) prev
      by_cases eq : n = triangular (k+1)/m
      · exact ⟨k+1, 0, Nat.zero_le _, by simpa using eq⟩
      have step : triangular (k+1) / m ≤ triangular k / m + (b+1) := by
        rw [triStep]
        calc
          (triangular k + (k+1))/m ≤ (triangular k + m*(b+1))/m :=
            Nat.div_le_div_right (Nat.add_le_add_left hk _)
          _ = _ := by rw [Nat.add_mul_div_left _ _ hm]
      exact ⟨k, n - triangular k/m, by omega, by omega⟩
  exact cover _ le_rfl hn

private lemma eight_tri_add_one (x : ℕ) : 8 * triangular x + 1 = (2 * x + 1)^2 := by
  nlinarith only [twiceTri x]

private lemma odd_int_tri (a : ℤ) (ha : Odd a) :
    ∃ x : ℕ, 2*x+1 = a.natAbs ∧ a^2 = 8*(Nat.triangular x : ℤ)+1 := by
  have habs : Odd a.natAbs := ha.natAbs
  let x := a.natAbs / 2
  have hx : 2*x+1 = a.natAbs := by
    have h := Nat.odd_iff.mp habs
    dsimp [x]
    omega
  refine ⟨x, hx, ?_⟩
  have hs : ((a.natAbs : ℤ)^2) = a^2 := by simp [sq_abs]
  have hcast : (a.natAbs : ℤ) = 2*(x : ℤ)+1 := by exact_mod_cast hx.symm
  rw [hcast] at hs
  have ht : 8*(Nat.triangular x : ℤ)+1 = (2*(x : ℤ)+1)^2 := by
    exact_mod_cast eight_tri_add_one x
  exact hs.symm.trans ht.symm

private lemma decode_square {m r : ℕ} {a : ℤ} (hr : r < m)
    (h : Int.ModEq (8 * m) (a ^ 2) (8 * r + 1)) :
    ∃ x : ℕ, a ^ 2 = 8 * (triangular x : ℤ) + 1 ∧ triangular x % m = r := by
  have htwo := h.of_dvd (show (2 : ℤ) ∣ 8 * (m : ℤ) from ⟨4 * m, by ring⟩)
  have hodd : Odd a := by
    rw [Int.odd_iff]
    change a ^ 2 % 2 = (8 * (r : ℤ) + 1) % 2 at htwo
    have hn : 0 ≤ a % 2 := Int.emod_nonneg _ (by decide)
    have hl : a % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    by_contra! ha
    have hz : a % 2 = 0 := by omega
    rw [pow_two, Int.mul_emod, hz, zero_mul] at htwo
    omega
  obtain ⟨x, _, hs⟩ := odd_int_tri a hodd
  have hres : Int.ModEq m (triangular x : ℤ) r := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
    rw [hs] at hq
    exact Int.modEq_iff_dvd.mpr ⟨q, by nlinarith only [hq]⟩
  have hnat : Nat.ModEq m (triangular x) r := Int.natCast_modEq_iff.mp hres
  change triangular x % m = r % m at hnat
  exact ⟨x, hs, hnat.trans (Nat.mod_eq_of_lt hr)⟩

theorem main : H1 → H2 → type_of% @OeisA256544.conjecture := by
  intro localRep globalRep m hm n
  let g : ℕ → ℕ := fun b => triangular (m * (b + 1)) / m
  by_cases hsmall : n ≤ g (g (g 0))
  · obtain ⟨z, v, hv, hz⟩ := peel m (g (g 0)) hm hsmall
    obtain ⟨y, u, hu, hy⟩ := peel m (g 0) hm hv
    obtain ⟨x, w, hw, hx⟩ := peel m 0 hm hu
    exact ⟨x, y, z, by omega⟩
  have hlarge : g (g (g 0)) < n := Nat.lt_of_not_ge hsmall
  obtain ⟨r, hr, _, a, b, c, ha, hb, hc, hsum⟩ :=
    globalRep m hm n hlarge (localRep m hm n)
  obtain ⟨x, hxa, hxr⟩ := decode_square hm (by simpa using ha)
  obtain ⟨y, hyb, hyr⟩ := decode_square hm (by simpa using hb)
  obtain ⟨z, hzc, hzr⟩ := decode_square hr hc
  have htri : triangular x + triangular y + triangular z = m * n + r := by
    rw [hxa, hyb, hzc] at hsum
    exact_mod_cast (show (triangular x : ℤ) + triangular y + triangular z = m * n + r
      from by linarith only [hsum])
  have hx := Nat.mod_add_div (triangular x) m
  have hy := Nat.mod_add_div (triangular y) m
  have hz := Nat.mod_add_div (triangular z) m
  refine ⟨x, y, z, Nat.eq_of_mul_eq_mul_left hm ?_⟩
  rw [Nat.mul_add, Nat.mul_add]
  omega

end OMA.R_OeisA256544_conjecture_R2
