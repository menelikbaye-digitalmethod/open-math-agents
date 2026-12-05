import OMAStatements.S_oeis_a092938

-- Reduction oeis-a092938.R2 of A092938: a(n) = least prime p such that 2*prime(n) - p is prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a092938_R2

-- A residual coprime to the other residuals. This is the prime-center case
-- of the coprimality condition in https://arxiv.org/abs/0812.4610.
def H1 : Prop := ∀ q : ℕ, q.Prime → 1000000 < q →
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < q ∧
    ∀ a : ℕ, a.Prime → a < q → a ≠ p → Nat.Coprime (2 * q - p) (2 * q - a)

-- Two small primes in the residue class of 2q for any possible odd least
-- factor of a composite residual.
def H2 : Prop := ∀ q : ℕ, q.Prime → 1000000 < q → ∀ r : ℕ,
  r.Prime → 2 < r → r ^ 2 < 2 * q →
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < q ∧ b < q ∧ a ≠ b ∧
    a % r = (2 * q) % r ∧ b % r = (2 * q) % r

-- Finite verification within the range of Oliveira e Silva, Herzog and Pardi.
def H3 : Prop := ∀ q : ℕ, q.Prime → 3 < q → q ≤ 1000000 →
  ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a092938.main := by
  intro hCoprime hProgression hFinite q hq
  constructor
  · intro hNo
    by_contra hqSmall
    have hqGt : 3 < q := by omega
    by_cases hBound : q ≤ 1000000
    · obtain ⟨p, hp, hpq, hPrime⟩ := hFinite q hq hqGt hBound
      exact hNo p hp hpq hPrime
    · have hLarge : 1000000 < q := by omega
      obtain ⟨p, hp, hpTwo, hpq, hUnique⟩ := hCoprime q hq hLarge
      let r := (2 * q - p).minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrDiv : r ∣ 2 * q - p := Nat.minFac_dvd _
      have hrSquare : r ^ 2 < 2 * q :=
        (Nat.minFac_sq_le_self (by omega) (hNo p hp hpq)).trans_lt (by omega)
      have hrTwo : 2 < r := by
        have hrMin := hr.two_le
        have hpOdd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
        by_contra! hrLe
        have hrEq : r = 2 := by omega
        have hrEven : (2 * q - p) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hrEq ▸ hrDiv)
        omega
      obtain ⟨a, b, ha, hb, haq, hbq, hab, haMod, hbMod⟩ :=
        hProgression q hq hLarge r hr hrTwo hrSquare
      have impossible (a : ℕ) (ha : a.Prime) (haq : a < q) (hap : a ≠ p)
          (haMod : a % r = (2 * q) % r) : False := by
        have haDiv : r ∣ 2 * q - a := (Nat.modEq_iff_dvd' (by omega)).mp haMod
        have hDivGcd := Nat.dvd_gcd hrDiv haDiv
        have hGcd := hUnique a ha haq hap
        change Nat.gcd (2 * q - p) (2 * q - a) = 1 at hGcd
        rw [hGcd] at hDivGcd
        exact hr.ne_one (Nat.dvd_one.mp hDivGcd)
      by_cases hap : a = p
      · exact impossible b hb hbq (by intro hbp; exact hab (hap.trans hbp.symm)) hbMod
      · exact impossible a ha haq hap haMod
  · intro hqSmall p hp hpq
    have hpMin := hp.two_le
    have hqEq : q = 3 := by omega
    have hpEq : p = 2 := by omega
    rw [hqEq, hpEq]
    decide

end OMA.R_oeis_a092938_R2
