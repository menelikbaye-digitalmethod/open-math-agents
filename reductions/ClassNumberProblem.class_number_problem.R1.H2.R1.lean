import OMAReductions.R_ClassNumberProblem_class_number_problem_R1

-- Reduction ClassNumberProblem.class_number_problem.R1.H2.R1
-- of step ClassNumberProblem.class_number_problem.R1.H2
-- Credit: @galkatz373

/-!
# Prime-discriminant `p ≡ 5 (mod 8)` specialization and Lagrange–Gauss reduced-form split for ClassNumberProblem.class_number_problem.R1.H2

We specialize the real quadratic class-number-one norm criterion of `R1.H2` to prime discriminants
`d = p` with `p ≡ 5 (mod 8)` (which conjecturally have class number 1 with positive density ~75.4%
by the Cohen–Lenstra heuristics) and prove unconditionally in `main`:
1. `Squarefree (p : ℤ)`, `(p : ℤ) > 1`, `D = p`, and `s = 1`.
2. **Inertness of `q = 2`:** for `p ≡ 5 (mod 8)`, `t ^ 2 - t + (1 - p) / 4` is always odd, so
   `q = 2` never splits and is discharged unconditionally.
3. **Quadratic-residue normalization:** for every odd prime `q`, `q ∣ t ^ 2 - t + (1 - p) / 4`
   implies `q ∣ (2 * t - 1) ^ 2 - p`.
4. **Automatic parity of norm solutions:** any integer solution to `x ^ 2 - p * y ^ 2 = ±4 * q`
   for odd `p` automatically satisfies `(x - y) % 2 = 0`.

We then split cleanly via Lagrange–Gauss reduced indefinite binary quadratic forms of discriminant
`p` (forms `a * x ^ 2 + b * x * y + c * y ^ 2` with `a > 0, b > 0, c < 0`, `b ^ 2 - 4 * a * c = p`,
`b ^ 2 < p`, `p < (b + 2 * a) ^ 2`, `(2 * a - b) ^ 2 < p`):
- `H1` (**Lagrange–Gauss reduction theorem**, unconditionally true): if every reduced indefinite
  form of discriminant `p` represents `±1` (belongs to the principal class), then every split odd
  prime `q` with `4 * q ^ 2 ≤ p` satisfies `x ^ 2 - p * y ^ 2 = ±4 * q`.
- `H2` (**Gauss's class-number-one conjecture for primes `p ≡ 5 (mod 8)`**): infinitely many primes
  `p ≡ 5 (mod 8)` have every reduced indefinite form of discriminant `p` representing `±1`.
-/

namespace OMA.R_ClassNumberProblem_class_number_problem_R1_H2_R1

private theorem squarefree_prime_int {p : ℕ} (hp : p.Prime) : Squarefree (p : ℤ) :=
  (Nat.prime_iff_prime_int.mp hp).squarefree

private theorem two_not_dvd_quad_of_mod_eight_eq_five {p : ℕ} (hp8 : p % 8 = 5) (t : ℤ) :
    ¬ (2 : ℤ) ∣ t ^ 2 - t + (1 - (p : ℤ)) / 4 := by
  have hp8z : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
  have hq_odd : ((1 - (p : ℤ)) / 4) % 2 = 1 := by omega
  have ht_even : (t ^ 2 - t) % 2 = 0 := by
    have hcases : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
    rcases hcases with h0 | h1
    · have : t = 2 * (t / 2) := by omega
      rw [this]; ring_nf; omega
    · have : t = 2 * (t / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  intro h2
  have hmod : (t ^ 2 - t + (1 - (p : ℤ)) / 4) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
  omega

private theorem sq_sub_dvd_of_quad_dvd {p q : ℕ} (hp8 : p % 8 = 5) {t : ℤ}
    (hdvd : (q : ℤ) ∣ t ^ 2 - t + (1 - (p : ℤ)) / 4) :
    (q : ℤ) ∣ (2 * t - 1) ^ 2 - (p : ℤ) := by
  have hp8z : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
  have h4 : 4 * ((1 - (p : ℤ)) / 4) = 1 - (p : ℤ) := by omega
  have hid : (2 * t - 1) ^ 2 - (p : ℤ) = 4 * (t ^ 2 - t + (1 - (p : ℤ)) / 4) := by
    linarith only [h4]
  rw [hid]
  exact dvd_mul_of_dvd_right hdvd 4

private theorem sub_even_of_norm_eq {p q : ℕ} (hp2 : p % 2 = 1) {x y : ℤ}
    (hnorm : x ^ 2 - (p : ℤ) * y ^ 2 = 4 * (q : ℤ) ∨ x ^ 2 - (p : ℤ) * y ^ 2 = -4 * (q : ℤ)) :
    (x - y) % 2 = 0 := by
  have hp2z : (p : ℤ) % 2 = 1 := by exact_mod_cast hp2
  have hx : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
  have hy : y % 2 = 0 ∨ y % 2 = 1 := Int.emod_two_eq_zero_or_one y
  have hmod : (x ^ 2 - (p : ℤ) * y ^ 2) % 2 = 0 := by
    rcases hnorm with h | h <;> omega
  have hsq : ∀ z : ℤ, (z ^ 2) % 2 = z % 2 := by
    intro z
    rcases Int.emod_two_eq_zero_or_one z with h0 | h1
    · have : z = 2 * (z / 2) := by omega
      rw [this]; ring_nf; omega
    · have : z = 2 * (z / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have hx2 := hsq x
  have hy2 := hsq y
  have hpy : ((p : ℤ) * y ^ 2) % 2 = y % 2 := by
    rw [Int.mul_emod, hp2z, hy2]; omega
  omega

/-- Lagrange–Gauss reduction theorem for prime discriminants `p ≡ 5 (mod 8)`: if every reduced
indefinite binary quadratic form `(a, b, c)` of discriminant `p` represents `±1`, then every odd
prime `q` with `4 * q ^ 2 ≤ p` and `∃ r, q ∣ r ^ 2 - p` satisfies `x ^ 2 - p * y ^ 2 = ±4 * q`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 5 →
    (∀ a b c : ℤ, 0 < a → 0 < b → c < 0 →
      b ^ 2 - 4 * a * c = (p : ℤ) →
      b ^ 2 < (p : ℤ) → (p : ℤ) < (b + 2 * a) ^ 2 → (2 * a - b) ^ 2 < (p : ℤ) →
      ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 = 1 ∨
        a * u ^ 2 + b * u * v + c * v ^ 2 = -1) →
    ∀ q : ℕ, q.Prime → 3 ≤ q → 4 * (q : ℤ) ^ 2 ≤ (p : ℤ) →
      (∃ r : ℤ, (q : ℤ) ∣ r ^ 2 - (p : ℤ)) →
      ∃ x y : ℤ, x ^ 2 - (p : ℤ) * y ^ 2 = 4 * (q : ℤ) ∨
        x ^ 2 - (p : ℤ) * y ^ 2 = -4 * (q : ℤ)

/-- Gauss's class-number-one conjecture for primes `p ≡ 5 (mod 8)`: infinitely many primes
`p ≡ 5 (mod 8)` have the property that every reduced indefinite binary quadratic form `(a, b, c)`
of discriminant `p` represents `±1`. -/
def H2 : Prop :=
  { p : ℕ | p.Prime ∧ p % 8 = 5 ∧
    ∀ a b c : ℤ, 0 < a → 0 < b → c < 0 →
      b ^ 2 - 4 * a * c = (p : ℤ) →
      b ^ 2 < (p : ℤ) → (p : ℤ) < (b + 2 * a) ^ 2 → (2 * a - b) ^ 2 < (p : ℤ) →
      ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 = 1 ∨
        a * u ^ 2 + b * u * v + c * v ^ 2 = -1 }.Infinite

theorem main : H1 → H2 → OMA.R_ClassNumberProblem_class_number_problem_R1.H2 := by
  intro hLagrange hInf
  have hImg : ((fun p : ℕ => (p : ℤ)) '' { p : ℕ | p.Prime ∧ p % 8 = 5 ∧
      ∀ a b c : ℤ, 0 < a → 0 < b → c < 0 →
        b ^ 2 - 4 * a * c = (p : ℤ) →
        b ^ 2 < (p : ℤ) → (p : ℤ) < (b + 2 * a) ^ 2 → (2 * a - b) ^ 2 < (p : ℤ) →
        ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 = 1 ∨
          a * u ^ 2 + b * u * v + c * v ^ 2 = -1 }).Infinite :=
    hInf.image (fun _ _ _ _ h => Int.ofNat.inj h)
  refine hImg.mono ?_
  rintro _ ⟨p, ⟨hp, hp8, hred⟩, rfl⟩
  have hp4z : (p : ℤ) % 4 = 1 := by omega
  have hp2z : (p : ℤ) % 2 = 1 := by omega
  refine ⟨squarefree_prime_int hp, by dsimp only; exact_mod_cast hp.one_lt, ?_⟩
  dsimp only
  rw [if_pos hp4z, hp2z]
  intro q hq h4q ⟨t, ht⟩
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    simp only [one_mul, one_pow] at ht
    exact two_not_dvd_quad_of_mod_eight_eq_five hp8 t ht
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hsplit : ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 - (p : ℤ) :=
    ⟨2 * t - 1, sq_sub_dvd_of_quad_dvd hp8 (by simpa only [one_mul, one_pow] using ht)⟩
  obtain ⟨x, y, hnorm⟩ := hLagrange p hp hp8 hred q hq hq3 h4q hsplit
  refine ⟨x, y, ?_, hnorm⟩
  simpa only [one_mul] using sub_even_of_norm_eq (by omega : p % 2 = 1) hnorm

end OMA.R_ClassNumberProblem_class_number_problem_R1_H2_R1
