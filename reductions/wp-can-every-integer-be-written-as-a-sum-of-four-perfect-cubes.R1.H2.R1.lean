import OMAReductions.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1
import Mathlib

-- Reduction wp-can-every-integer-be-written-as-a-sum-of-four-perfect-cubes.R1.H2.R1
-- of step wp-can-every-integer-be-written-as-a-sum-of-four-perfect-cubes.R1.H2
-- Credit: @galkatz373

/-!
# Cubefree strong-induction descent, mod-3 parametrization, and mod-18 parity split for `wp-can-every-integer-be-written-as-a-sum-of-four-perfect-cubes.R1.H2`

We unconditionally reduce `∀ n : ℤ, n % 9 = 4 → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3` via:
1. **Cubefree strong-induction descent (`cubefree_step`):** if `(p : ℤ) ^ 3 ∣ n` for any prime `p`
   (necessarily `p ≠ 3` since `n % 9 = 4`), write `n = (p : ℤ) ^ 3 * m` with `m.natAbs < n.natAbs`.
   - When `p % 3 = 1`, `p ^ 3 ≡ 1 (mod 9)` forces `m % 9 = 4`, and scaling by `p` lifts any 4-cube
     representation of `m` to `n`.
   - When `p % 3 = 2`, `p ^ 3 ≡ 8 ≡ -1 (mod 9)` forces `(-m) % 9 = 4`, and scaling by `-p` lifts any
     4-cube representation of `-m` to `n`.
   By strong induction on `n.natAbs`, every `n ≡ 4 (mod 9)` reduces unconditionally to cubefree `n`
   (`∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ n`).
2. **Exact mod-3 parametrization (`of_mod3_param`):** substituting `a = 3*u + 1`, `b = 3*v + 1`,
   `c = 3*w + 1`, `d = 3*t + 1` satisfies `a^3 + b^3 + c^3 + d^3 = 9*k + 4` whenever
   `3*(u^3 + v^3 + w^3 + t^3) + 3*(u^2 + v^2 + w^2 + t^2) + (u + v + w + t) = k`.
3. **Two-way mod-18 parity split of cubefree `n ≡ 4 (mod 9)`:**
   - `H1`: even cubefree `n = 18 * q + 4` (`¬ 8 ∣ n`, `∀ p prime, ¬ p^3 ∣ n`), parameterized by `k = 2 * q`;
   - `H2`: odd cubefree `n = 18 * q + 13` (`∀ p prime, ¬ p^3 ∣ n`), parameterized by `k = 2 * q + 1`.
-/

namespace OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1

private theorem of_mod3_param {k u v w t : ℤ}
    (h : 3 * (u ^ 3 + v ^ 3 + w ^ 3 + t ^ 3) + 3 * (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2) +
      (u + v + w + t) = k) :
    ∃ a b c d : ℤ, 9 * k + 4 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨3 * u + 1, 3 * v + 1, 3 * w + 1, 3 * t + 1, by linear_combination -9 * h⟩

private theorem cube_mod9_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (p : ℤ) ^ 3 % 9 = 1 ∨ (p : ℤ) ^ 3 % 9 = 8 := by
  have hnd : ¬ 3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hnat : p ^ 3 % 9 = 1 ∨ p ^ 3 % 9 = 8 := by
    rw [Nat.pow_mod]
    have h9 : p % 9 < 9 := Nat.mod_lt p (by decide)
    set r := p % 9
    have hr3 : r % 3 ≠ 0 := by omega
    interval_cases r <;> omega
  rcases hnat with h1 | h8
  · left; exact_mod_cast h1
  · right; exact_mod_cast h8

private theorem natAbs_lt_of_prime_cube_mul {n m : ℤ} {p : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hnm : n = (p : ℤ) ^ 3 * m) : m.natAbs < n.natAbs := by
  have hna : n.natAbs = p ^ 3 * m.natAbs := by
    rw [hnm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hm0 : m.natAbs ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hna; exact hn (Int.natAbs_eq_zero.mp hna)
  have hm1 : 1 ≤ m.natAbs := by omega
  have hp8 : 8 ≤ p ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hp.two_le 3)
  nlinarith

/-- Even cubefree integers `n = 18 * q + 4` (`n % 9 = 4`, `Even n`, `∀ p prime, ¬ p ^ 3 ∣ n`)
via the exact mod-3 cubic parametrization (`k = 2 * q`). -/
def H1 : Prop :=
  ∀ q : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 4) →
    ∃ u v w t : ℤ,
      3 * (u ^ 3 + v ^ 3 + w ^ 3 + t ^ 3) + 3 * (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2) +
        (u + v + w + t) = 2 * q

/-- Odd cubefree integers `n = 18 * q + 13` (`n % 9 = 4`, `Odd n`, `∀ p prime, ¬ p ^ 3 ∣ n`)
via the exact mod-3 cubic parametrization (`k = 2 * q + 1`). -/
def H2 : Prop :=
  ∀ q : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 13) →
    ∃ u v w t : ℤ,
      3 * (u ^ 3 + v ^ 3 + w ^ 3 + t ^ 3) + 3 * (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2) +
        (u + v + w + t) = 2 * q + 1

theorem main : H1 → H2 →
    OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1.H2 := by
  intro heven hodd n
  have hstrong : ∀ N : ℕ, ∀ z : ℤ, z.natAbs = N → z % 9 = 4 →
      ∃ a b c d : ℤ, z = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro z hzN hz9
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz9; omega
      by_cases hcf : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ z
      · set q : ℤ := z / 18
        have hmod18 : z % 18 = 4 ∨ z % 18 = 13 := by omega
        rcases hmod18 with h4 | h13
        · have hz_eq : z = 18 * q + 4 := by omega
          have hcf' : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 4 := by rwa [← hz_eq]
          obtain ⟨u, v, w, t, hpar⟩ := heven q hcf'
          have hrep := of_mod3_param hpar
          rwa [show 9 * (2 * q) + 4 = z by omega] at hrep
        · have hz_eq : z = 18 * q + 13 := by omega
          have hcf' : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 13 := by rwa [← hz_eq]
          obtain ⟨u, v, w, t, hpar⟩ := hodd q hcf'
          have hrep := of_mod3_param hpar
          rwa [show 9 * (2 * q + 1) + 4 = z by omega] at hrep
      · push Not at hcf
        obtain ⟨p, hp, hdvd⟩ := hcf
        obtain ⟨m, hm⟩ := hdvd
        have hp3 : p ≠ 3 := by
          intro h3; rw [h3] at hm; omega
        have hlt : m.natAbs < N := by
          rw [← hzN]; exact natAbs_lt_of_prime_cube_mul hz0 hp hm
        rcases cube_mod9_of_prime hp hp3 with hp1 | hp8
        · have hm9 : m % 9 = 4 := by
            have h1 : z % 9 = ((p : ℤ) ^ 3 % 9 * (m % 9)) % 9 := by
              rw [hm, Int.mul_emod]
            rw [hz9, hp1] at h1
            omega
          obtain ⟨a, b, c, d, hrep⟩ := ih m.natAbs hlt m rfl hm9
          exact ⟨(p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c, (p : ℤ) * d, by
            rw [hm, hrep]; ring⟩
        · have hnm9 : (-m) % 9 = 4 := by
            have h1 : z % 9 = ((p : ℤ) ^ 3 % 9 * (m % 9)) % 9 := by
              rw [hm, Int.mul_emod]
            rw [hz9, hp8] at h1
            omega
          have hlt' : (-m).natAbs < N := by simpa [Int.natAbs_neg] using hlt
          obtain ⟨a, b, c, d, hrep⟩ := ih (-m).natAbs hlt' (-m) rfl hnm9
          exact ⟨-(p : ℤ) * a, -(p : ℤ) * b, -(p : ℤ) * c, -(p : ℤ) * d, by
            have hm' : m = -(a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) := by linarith
            rw [hm, hm']; ring⟩
  exact hstrong n.natAbs n rfl

end OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1
