import FormalConjectures.OEIS.«238568»

-- Reduction OeisA238568.conjecture_4.R2 of OEIS A238568
-- Credit: @perturbedmuffin

/-!
Select a prime by its reverse index, then use a congruence for its successor
to put an admissible multiple of n at exactly that prime-counting value.
-/

namespace OMA.R_OeisA238568_conjecture_4_R2

/-- The screened finite range, certified in the first reduction. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 5000 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      Nat.Prime (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n))

/-- At a prime reverse index, the corresponding prime lies immediately
below an admissible multiple of n. The zeroth prime under Nat.nth is 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let total := Nat.primeCounting (n ^ 2)
    ∃ r : ℕ, r.Prime ∧ r < total ∧
      let p := Nat.nth Nat.Prime (total - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1

theorem main : H1 → H2 → type_of% @OeisA238568.conjecture_4 := by
  intro hfinite hrank n hn
  by_cases hsmall : n ≤ 5000
  · exact hfinite n hn hsmall
  let total := Nat.primeCounting (n ^ 2)
  obtain ⟨r, hr, hrlt, hpos, hupper, hdiv⟩ := hrank n (lt_of_not_ge hsmall)
  let j := total - r - 1
  let p := Nat.nth Nat.Prime j
  change r < total at hrlt
  change n ≤ p + 1 at hpos
  change p + 1 < n ^ 2 at hupper
  change n ∣ p + 1 at hdiv
  have hp : p.Prime := Nat.prime_nth_prime j
  have hpnext : ¬ (p + 1).Prime := by
    intro h
    have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hnextodd := h.mod_two_eq_one_iff_ne_two.mpr (by omega)
    omega
  have hcount : Nat.primeCounting (p + 1) = j + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have hbefore : Nat.primeCounting' p = j := Nat.primeCounting'_nth_eq j
    change Nat.count Nat.Prime p = j at hbefore
    change Nat.count Nat.Prime (p + 1 + 1) = j + 1
    rw [Nat.count_succ, Nat.count_succ, hbefore]
    simp [hp, hpnext]
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hk
  have hklt : k < n := by
    rw [hk, pow_two] at hupper
    exact Nat.lt_of_mul_lt_mul_left hupper
  refine ⟨k, hkpos, hklt, ?_⟩
  have hindex : total - (j + 1) = r := by dsimp [j]; omega
  rw [Nat.mul_comm k n, ← hk, hcount]
  exact hindex.symm ▸ hr

end OMA.R_OeisA238568_conjecture_4_R2
