import OMAReductions.R_Erdos366_erdos_366_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A sharpened arithmetic, local-obstruction, and abc-quality (> 6/5) reduction of
`Erdos366.erdos_366.R1.H1` (the Mordell curve formulation of Erdős Problem 366).

Writing `x = b * c * d` and `y = b ^ 3 * c * a` transforms the Mordell equation
`x ^ 3 = y ^ 2 + b ^ 3 * c ^ 2` into `c * d ^ 3 = b ^ 3 * a ^ 2 + 1`.
We prove that every witness of `Erdos366.erdos_366.R1.H1` automatically satisfies:
1. Full coprimality `Nat.Coprime (b * a) (c * d)`.
2. Quadratic reciprocity obstruction: `-b` is a square modulo every prime `p ∣ c * d`
   (witnessed explicitly by `(b ^ 2 * a) ^ 2 + b = b * (c * d ^ 3)`).
3. Exact 2-adic dichotomy: either `4 ∣ b ^ 3 * a ^ 2 ∧ (c * d ^ 3) % 4 = 1`,
   or `8 ∣ c * d ^ 3 ∧ b % 8 = 7`.
4. Exact 3-adic trichotomy: either `27 ∣ c * d ^ 3 ∧ (b ^ 3 * a ^ 2) % 27 = 26`,
   or `9 ∣ b ^ 3 * a ^ 2 ∧ (c % 9 = 1 ∨ c % 9 = 8)`,
   or `b % 3 = 1 ∧ (c * d) % 3 = 2`.
5. Explicit abc-quality > 6/5 radical bound:
   `radical (b ^ 3 * a ^ 2 * (c * d ^ 3)) ^ 6 * (b ^ 3 * c ^ 2) ≤ (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2`.

Thus `H2` is strictly equivalent to `Erdos366.erdos_366.R1.H1` (`sharpened_of_mordell`),
with zero loss of solutions.
-/

open UniqueFactorizationMonoid

namespace OMA.R_Erdos366_erdos_366_R1_H1_R2

/-- Algebraic bridge connecting the normalized equation `c * d ^ 3 = b ^ 3 * a ^ 2 + 1`
to both the Mordell curve `x ^ 3 = y ^ 2 + b ^ 3 * c ^ 2` and the exact abc-height
identity `(b * a * d) ^ 6 * (b ^ 3 * c ^ 2) = (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2`. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    c * d ^ 3 = b ^ 3 * a ^ 2 + 1 →
    (b * c * d) ^ 3 = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 ∧
    (b * a * d) ^ 6 * (b ^ 3 * c ^ 2) = (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2

/-- Sharpened Diophantine search for `c * d ^ 3 = b ^ 3 * a ^ 2 + 1` enforcing full
coprimality, quadratic reciprocity (`-b` a square mod every prime dividing `c * d`),
exact 2-adic and 3-adic obstructions, and the explicit abc-quality > 6/5 bound. -/
def H2 : Prop :=
  ∃ a b c d : ℕ,
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    Squarefree b ∧ (∀ p, c.factorization p < 3) ∧
    radical c ∣ d ∧
    c * d ^ 3 = b ^ 3 * a ^ 2 + 1 ∧
    Nat.Coprime (b * a) (c * d) ∧
    (∀ p : ℕ, p.Prime → p ∣ c * d → ∃ r : ℕ, p ∣ r ^ 2 + b) ∧
    ((4 ∣ b ^ 3 * a ^ 2 ∧ (c * d ^ 3) % 4 = 1) ∨
      (8 ∣ c * d ^ 3 ∧ b % 8 = 7)) ∧
    ((27 ∣ c * d ^ 3 ∧ (b ^ 3 * a ^ 2) % 27 = 26) ∨
      (9 ∣ b ^ 3 * a ^ 2 ∧ (c % 9 = 1 ∨ c % 9 = 8)) ∨
      (b % 3 = 1 ∧ (c * d) % 3 = 2)) ∧
    (radical (b ^ 3 * a ^ 2 * (c * d ^ 3))) ^ 6 * (b ^ 3 * c ^ 2) ≤
      (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2

section Details

private lemma coprime_of_eq {a b c d : ℕ} (hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1) :
    Nat.Coprime (b * a) (c * d) := by
  refine Nat.coprime_of_dvd' fun p hp hba hcd => ?_
  have h1 : p ∣ b ^ 3 * a ^ 2 := by
    have hmul : b ^ 3 * a ^ 2 = (b * a) * (b ^ 2 * a) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hba _
  have h2 : p ∣ c * d ^ 3 := by
    have hmul : c * d ^ 3 = (c * d) * d ^ 2 := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hcd _
  rw [hEq] at h2
  exact (Nat.dvd_add_right h1).mp h2

private lemma quad_recip_of_eq {a b c d : ℕ} (hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1) :
    ∀ p : ℕ, p.Prime → p ∣ c * d → ∃ r : ℕ, p ∣ r ^ 2 + b := by
  intro p _ hpcd
  refine ⟨b ^ 2 * a, ?_⟩
  have hmul : (b ^ 2 * a) ^ 2 + b = (c * d) * (b * d ^ 2) := by
    calc
      (b ^ 2 * a) ^ 2 + b = b * (b ^ 3 * a ^ 2 + 1) := by ring
      _ = b * (c * d ^ 3) := by rw [hEq]
      _ = (c * d) * (b * d ^ 2) := by ring
  rw [hmul]
  exact dvd_mul_of_dvd_left hpcd _

private lemma dvd_d_of_prime_dvd_cd {c d p : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hrad : radical c ∣ d) (hp : p.Prime) (hpcd : p ∣ c * d) : p ∣ d := by
  rcases hp.dvd_mul.mp hpcd with hpc | hpd
  · have hsub : c.primeFactors ⊆ d.primeFactors := (Nat.radical_dvd_iff hd).mp hrad
    have hmem : p ∈ d.primeFactors := hsub (Nat.mem_primeFactors.mpr ⟨hp, hpc, hc⟩)
    exact Nat.dvd_of_mem_primeFactors hmem
  · exact hpd

private lemma two_adic_of_eq {a b c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hrad : radical c ∣ d) (hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1) :
    (4 ∣ b ^ 3 * a ^ 2 ∧ (c * d ^ 3) % 4 = 1) ∨ (8 ∣ c * d ^ 3 ∧ b % 8 = 7) := by
  by_cases hba : 2 ∣ b * a
  · left
    have h4 : 4 ∣ b ^ 3 * a ^ 2 := by
      rcases Nat.prime_two.dvd_mul.mp hba with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 3 * a ^ 2, by ring⟩
      · exact ⟨b ^ 3 * k ^ 2, by ring⟩
    refine ⟨h4, ?_⟩
    obtain ⟨m, hm⟩ := h4
    omega
  · right
    have hb_odd : b % 2 = 1 := by
      have : ¬ 2 ∣ b := fun h => hba (dvd_mul_of_dvd_left h a)
      omega
    have ha_odd : a % 2 = 1 := by
      have : ¬ 2 ∣ a := fun h => hba (dvd_mul_of_dvd_right h b)
      omega
    have hcd_even : 2 ∣ c * d := by
      have h2eq : 2 ∣ c * d ^ 3 := by
        have hba_odd : (b ^ 3 * a ^ 2) % 2 = 1 := by
          simp [Nat.mul_mod, Nat.pow_mod, hb_odd, ha_odd]
        omega
      rcases Nat.prime_two.dvd_mul.mp h2eq with h2c | h2d3
      · exact dvd_mul_of_dvd_left h2c d
      · exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_of_dvd_pow h2d3) c
    have h2d : 2 ∣ d := dvd_d_of_prime_dvd_cd hc hd hrad Nat.prime_two hcd_even
    have h8 : 8 ∣ c * d ^ 3 := by
      obtain ⟨k, rfl⟩ := h2d
      exact ⟨c * k ^ 3, by ring⟩
    refine ⟨h8, ?_⟩
    have hmod8 : (b ^ 3 * a ^ 2 + 1) % 8 = 0 := by
      rw [← hEq]
      exact Nat.mod_eq_zero_of_dvd h8
    have ha2 : a ^ 2 % 8 = 1 := by
      have h1 : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
      rw [h1]
      have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
      have hodd : (a % 8) % 2 = 1 := by omega
      interval_cases (a % 8) <;> (norm_num at hodd <;> decide)
    have hb3 : (b ^ 3) % 8 = 7 := by
      have hmul : (b ^ 3 * a ^ 2) % 8 = ((b ^ 3 % 8) * (a ^ 2 % 8)) % 8 := Nat.mul_mod _ _ _
      rw [ha2, mul_one, Nat.mod_mod] at hmul
      omega
    have h1 : b ^ 3 % 8 = (b % 8) ^ 3 % 8 := by rw [Nat.pow_mod]
    rw [h1] at hb3
    have hlt : b % 8 < 8 := Nat.mod_lt b (by decide)
    interval_cases (b % 8) <;> (norm_num at hb3 <;> decide)

private lemma three_adic_of_eq {a b c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hrad : radical c ∣ d) (hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1) :
    (27 ∣ c * d ^ 3 ∧ (b ^ 3 * a ^ 2) % 27 = 26) ∨
      (9 ∣ b ^ 3 * a ^ 2 ∧ (c % 9 = 1 ∨ c % 9 = 8)) ∨
      (b % 3 = 1 ∧ (c * d) % 3 = 2) := by
  by_cases h3cd : 3 ∣ c * d
  · left
    have h3d : 3 ∣ d := dvd_d_of_prime_dvd_cd hc hd hrad Nat.prime_three h3cd
    have h27 : 27 ∣ c * d ^ 3 := by
      obtain ⟨k, rfl⟩ := h3d
      exact ⟨c * k ^ 3, by ring⟩
    refine ⟨h27, ?_⟩
    obtain ⟨m, hm⟩ := h27
    omega
  · by_cases h3ba : 3 ∣ b * a
    · right; left
      have h9 : 9 ∣ b ^ 3 * a ^ 2 := by
        rcases Nat.prime_three.dvd_mul.mp h3ba with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨3 * k ^ 3 * a ^ 2, by ring⟩
        · exact ⟨b ^ 3 * k ^ 2, by ring⟩
      refine ⟨h9, ?_⟩
      have hcd1 : (c * d ^ 3) % 9 = 1 := by
        obtain ⟨m, hm⟩ := h9
        omega
      have h3nd : ¬ 3 ∣ d := fun h => h3cd (dvd_mul_of_dvd_right h c)
      have hd3 : d ^ 3 % 9 = 1 ∨ d ^ 3 % 9 = 8 := by
        have h1 : d ^ 3 % 9 = (d % 9) ^ 3 % 9 := by rw [Nat.pow_mod]
        rw [h1]
        have hlt : d % 9 < 9 := Nat.mod_lt d (by decide)
        have hne : (d % 9) % 3 ≠ 0 := by omega
        interval_cases (d % 9) <;> (norm_num at hne <;> decide)
      have hmul : ((c % 9) * (d ^ 3 % 9)) % 9 = 1 := by
        rw [← Nat.mul_mod, hcd1]
      have hlt : c % 9 < 9 := Nat.mod_lt c (by decide)
      rcases hd3 with hd3 | hd3 <;> rw [hd3] at hmul <;>
        (interval_cases (c % 9) <;> (norm_num at hmul <;> decide))
    · right; right
      have hb3 : b % 3 ≠ 0 := fun h => h3ba (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) a)
      have ha3 : a % 3 ≠ 0 := fun h => h3ba (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) b)
      have hc3 : c % 3 ≠ 0 := fun h => h3cd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) d)
      have hd3 : d % 3 ≠ 0 := fun h => h3cd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) c)
      have ha2 : a ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod]
        have h : a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h with h | h <;> rw [h] <;> decide
      have hb_cube : b ^ 3 % 3 = b % 3 := by
        rw [Nat.pow_mod]
        have h : b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases h with h | h <;> rw [h] <;> decide
      have hd_cube : d ^ 3 % 3 = d % 3 := by
        rw [Nat.pow_mod]
        have h : d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases h with h | h <;> rw [h] <;> decide
      have hmod : (c * d ^ 3) % 3 = (b ^ 3 * a ^ 2 + 1) % 3 := by rw [hEq]
      have hl : (c * d ^ 3) % 3 = (c * d) % 3 := by
        rw [Nat.mul_mod, hd_cube, ← Nat.mul_mod]
      have hr : (b ^ 3 * a ^ 2 + 1) % 3 = (b % 3 + 1) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, hb_cube, ha2, mul_one, Nat.mod_mod]
      rw [hl, hr] at hmod
      have hcd_ne : (c * d) % 3 ≠ 0 := by
        rw [Nat.mul_mod]
        have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
        have hd' : d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd' <;> rw [hc', hd'] <;> decide
      omega

private lemma radical_abc_bound {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hrad : radical c ∣ d) :
    (radical (b ^ 3 * a ^ 2 * (c * d ^ 3))) ^ 6 * (b ^ 3 * c ^ 2) ≤
      (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2 := by
  have hbad : b * a * d ≠ 0 := mul_ne_zero (mul_ne_zero hb ha) hd
  have hdvd : radical (b ^ 3 * a ^ 2 * (c * d ^ 3)) ∣ b * a * d := by
    rw [Nat.radical_dvd_iff hbad]
    intro p hp
    obtain ⟨hprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hbad⟩
    rcases hprime.dvd_mul.mp hpdvd with hba | hcd
    · rcases hprime.dvd_mul.mp hba with hb3 | ha2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hprime.dvd_of_dvd_pow hb3) a) d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hprime.dvd_of_dvd_pow ha2) b) d
    · rcases hprime.dvd_mul.mp hcd with hpc | hd3
      · have hpd : p ∣ d := dvd_d_of_prime_dvd_cd hc hd hrad hprime (dvd_mul_of_dvd_left hpc d)
        exact dvd_mul_of_dvd_right hpd (b * a)
      · exact dvd_mul_of_dvd_right (hprime.dvd_of_dvd_pow hd3) (b * a)
  have hle : radical (b ^ 3 * a ^ 2 * (c * d ^ 3)) ≤ b * a * d :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hbad) hdvd
  calc
    (radical (b ^ 3 * a ^ 2 * (c * d ^ 3))) ^ 6 * (b ^ 3 * c ^ 2)
        ≤ (b * a * d) ^ 6 * (b ^ 3 * c ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 6)
    _ = (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2 := by ring

/-- Forward equivalence: every Mordell-curve witness in `Erdos366.erdos_366.R1.H1`
automatically satisfies all arithmetic, local, and abc-height constraints in `H2`. -/
theorem sharpened_of_mordell (h : OMA.R_Erdos366_erdos_366_R1.H1) : H2 := by
  rcases h with ⟨b, c, x, y, hb, hc, hx, hy, hB, hC, ⟨d, rfl⟩, ⟨a, rfl⟩, hrad, hEqM⟩
  have hd : d ≠ 0 := right_ne_zero_of_mul hx
  have ha : a ≠ 0 := right_ne_zero_of_mul hy
  rw [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (mul_ne_zero hb hc))] at hrad
  have hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero 3 hb) (pow_ne_zero 2 hc)))
    calc
      (b ^ 3 * c ^ 2) * (c * d ^ 3) = (b * c * d) ^ 3 := by ring
      _ = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 := hEqM
      _ = (b ^ 3 * c ^ 2) * (b ^ 3 * a ^ 2 + 1) := by ring
  exact ⟨a, b, c, d, ha, hb, hc, hd, hB, hC, hrad, hEq,
    coprime_of_eq hEq, quad_recip_of_eq hEq,
    two_adic_of_eq hc hd hrad hEq, three_adic_of_eq hc hd hrad hEq,
    radical_abc_bound ha hb hc hd hrad⟩

/-- The algebraic bridge `H1` holds unconditionally for all positive witnesses. -/
theorem mordell_abc_bridge : H1 := by
  intro a b c d _ _ _ _ hEq
  constructor
  · calc
      (b * c * d) ^ 3 = (b ^ 3 * c ^ 2) * (c * d ^ 3) := by ring
      _ = (b ^ 3 * c ^ 2) * (b ^ 3 * a ^ 2 + 1) := by rw [hEq]
      _ = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 := by ring
  · ring

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R1.H1 := by
  rintro h1 ⟨a, b, c, d, ha, hb, hc, hd, hB, hC, hrad, hEq, _, _, _, _, _⟩
  have hM := (h1 a b c d ha hb hc hd hEq).1
  refine ⟨b, c, b * c * d, b ^ 3 * c * a, hb, hc,
    mul_ne_zero (mul_ne_zero hb hc) hd,
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hb) hc) ha,
    hB, hC, Nat.dvd_mul_right .., Nat.dvd_mul_right .., ?_, hM⟩
  rwa [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (mul_ne_zero hb hc))]

end Details

end OMA.R_Erdos366_erdos_366_R1_H1_R2
