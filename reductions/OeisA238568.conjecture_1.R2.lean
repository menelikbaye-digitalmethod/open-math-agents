import FormalConjectures.OEIS.«238568»

-- Credit: @perturbedmuffin

/-!
Sift the values n²−π(kn) by their least prime factors. Beyond the cube-root
threshold, a surviving composite has exactly two prime factors counted with
multiplicity. A bound on semiprime contamination then supplies a prime.
-/

namespace OMA.R_OeisA238568_conjecture_1_R2

private def value (n k : ℕ) : ℕ := n ^ 2 - Nat.primeCounting (k * n)

private def roughIndices (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun k =>
    1 < value n k ∧ value n k < (value n k).minFac ^ 3

private def semiprimeIndices (n : ℕ) : Finset ℕ :=
  (roughIndices n).filter fun k => (value n k / (value n k).minFac).Prime

private theorem cofactor_prime_of_rough_composite {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (hnp : ¬m.Prime) :
    (m / m.minFac).Prime := by
  let r := m.minFac
  let v := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : r * v = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hv : 1 < v := by
    by_contra hv
    have hvcases : v = 0 ∨ v = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hv)
    rcases hvcases with hvzero | hvone
    · rw [hvzero, mul_zero] at hprod
      omega
    · rw [hvone, mul_one] at hprod
      exact hnp (hprod ▸ hr)
  change v.Prime
  by_contra hnv
  have hvd : v.minFac ∣ m := (Nat.minFac_dvd v).trans
    (hprod ▸ dvd_mul_left v r)
  have hsmall : r ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le hvd
  have hsq : r ^ 2 ≤ v := (Nat.pow_le_pow_left hsmall 2).trans
    (Nat.minFac_sq_le_self (by omega) hnv)
  have hcube : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * v := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) hcube

/-- The initial range verified in the finite reduction. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → 0 < OeisA238568.a n

/-- The cube-root sieve leaves at least one sampled value. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → (roughIndices n).Nonempty

/-- Semiprimes occupy at most a fixed fraction strictly below one of the
sampled values surviving the cube-root sieve, counting indices. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 60 < n →
  (C + 1) * (semiprimeIndices n).card ≤ C * (roughIndices n).card

theorem main : H1 → H2 → H3 → type_of% @OeisA238568.conjecture_1 := by
  intro initial occupancy density n hn
  by_cases hsmall : n ≤ 60
  · exact initial n hn hsmall
  have hlarge : 60 < n := by omega
  obtain ⟨C, hC⟩ := density
  have hpos := Finset.card_pos.mpr (occupancy n hlarge)
  have hbound := hC n hlarge
  have hex : ∃ k ∈ roughIndices n, ¬ (value n k / (value n k).minFac).Prime := by
    by_contra! hall
    have heq : semiprimeIndices n = roughIndices n := Finset.filter_true_of_mem hall
    rw [heq, Nat.add_mul, Nat.one_mul] at hbound
    omega
  obtain ⟨k, hk, hcofactor⟩ := hex
  obtain ⟨hki, hval, hrough⟩ := Finset.mem_filter.mp hk
  have hprime : (value n k).Prime := by
    by_contra hnp
    exact hcofactor (cofactor_prime_of_rough_composite hval hrough hnp)
  unfold OeisA238568.a
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hki, hprime⟩⟩

end OMA.R_OeisA238568_conjecture_1_R2
