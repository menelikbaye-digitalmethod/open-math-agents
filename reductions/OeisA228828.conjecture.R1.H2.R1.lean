import OMAReductions.R_OeisA228828_conjecture_R1

-- Reduction OeisA228828.conjecture.R1.H2.R1 of step OeisA228828.conjecture.R1.H2
-- Credit: @Alewawa

/-! A sieve lower bound and a semiprime upper bound on dyadic intervals. -/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R1

private def value (n : ℕ) : ℕ := n ^ 2 + Nat.primeCounting n

private def survivors (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun n => X < (value n).minFac)

open scoped Classical in
private noncomputable def semiprimes (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun n =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ X < p ∧ X < q ∧ value n = p * q)

private def threshold (X : ℕ) : ℕ := X / (4 * Nat.log 2 X)

/-- A lower bound for the sieve at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧ threshold X < (survivors X).card

/-- An eventual upper bound for products of two primes above the sieve cutoff. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X → (semiprimes X).card ≤ threshold X

private theorem composite_survivor {X n : ℕ} (hX : 5 ≤ X)
    (hn : n ∈ survivors X) (hnp : ¬ (value n).Prime) :
    n ∈ semiprimes X := by
  classical
  obtain ⟨hnI, hpX⟩ := Finset.mem_filter.mp hn
  have hnBounds := Finset.mem_Ioc.mp hnI
  have hcount : Nat.primeCounting n ≤ n + 1 := Nat.count_le Nat.Prime
  have hvalue : 2 ≤ value n := by
    unfold value
    nlinarith [show 2 ≤ n by omega]
  have hvaluePos : 0 < value n := by omega
  let p := (value n).minFac
  let q := value n / p
  change X < p at hpX
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hqX : X < q := hpX.trans_le (Nat.minFac_le_div hvaluePos hnp)
  have heq : value n = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
  have hq : q.Prime := by
    by_contra hqnp
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrdvd : r ∣ value n := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hrX : X < r := hpX.trans_le (Nat.minFac_le_of_dvd hr.two_le hrdvd)
    have hrq : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqnp
    have hsquare : (X + 1) ^ 2 ≤ q :=
      (Nat.pow_le_pow_left (by omega : X + 1 ≤ r) 2).trans hrq
    have hcube : (X + 1) ^ 3 ≤ value n := by
      rw [heq, pow_succ, mul_comm]
      exact Nat.mul_le_mul (by omega) hsquare
    have hupper : value n ≤ (2 * X) ^ 2 + (2 * X + 1) := by
      unfold value
      exact Nat.add_le_add (Nat.pow_le_pow_left hnBounds.2 2)
        (hcount.trans (Nat.add_le_add_right hnBounds.2 1))
    have hstrict : (2 * X) ^ 2 + (2 * X + 1) < (X + 1) ^ 3 := by
      nlinarith [Nat.mul_le_mul_right ((X + 1) ^ 2) (show 4 ≤ X by omega)]
    exact (not_le_of_gt hstrict) (hcube.trans hupper)
  exact Finset.mem_filter.mpr ⟨hnI, p, q, hp, hq, hpX, hqX, heq⟩

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1.H2 := by
  intro h1 h2 M _
  obtain ⟨B, hB⟩ := h2
  obtain ⟨X, hX, hmany⟩ := h1 (max (max M B) 5)
  have hMX : M < X := by omega
  have hBX : B < X := by omega
  have h5X : 5 ≤ X := by omega
  have hfew := hB X hBX
  have hnotSub : ¬ survivors X ⊆ semiprimes X := by
    intro hsub
    exact (not_le_of_gt hmany) ((Finset.card_le_card hsub).trans hfew)
  obtain ⟨n, hn, hnsemiprime⟩ := Finset.not_subset.mp hnotSub
  classical
  have hprime : (value n).Prime := by
    by_contra hnp
    exact hnsemiprime (composite_survivor h5X hn hnp)
  have hXn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  refine ⟨Nat.count (fun j => (value j).Prime) n, ?_⟩
  change M < Nat.nth (fun j => (value j).Prime) (Nat.count (fun j => (value j).Prime) n)
  rw [Nat.nth_count (p := fun j => (value j).Prime) hprime]
  exact hMX.trans hXn

end OMA.R_OeisA228828_conjecture_R1_H2_R1
