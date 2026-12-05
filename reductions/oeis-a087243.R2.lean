import OMAStatements.S_oeis_a087243
import Mathlib

/-!
Sieve reduction for the Maillet prime difference problem. At the cube-root
cutoff, every composite left by the sieve has two prime factors. A lower
bound on all survivors and an upper bound on the two-factor survivors
with a smaller coefficient therefore force a prime pair.
-/

namespace OMA.R_oeis_a087243_R2

open Filter Finset

private theorem rough_composite {m T : ℕ} (hm : 2 ≤ m) (hT : m ≤ T)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → T < p ^ 3) (hnp : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, hu⟩ : p ∣ m := Nat.minFac_dvd m
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u
    · simp at hu
      omega
    · simp at hu
      exact hnp (hu ▸ hp)
  by_cases hpu : u.Prime
  · exact ⟨p, u, hp, hpu, hu.symm⟩
  exfalso
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hu2).mp hpu
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have huDvd : u ∣ m := ⟨p, by rw [hu, mul_comm]⟩
  have hp_le (v : ℕ) (hv : 2 ≤ v) (hvDvd : v ∣ u) : p ≤ v := by
    obtain ⟨q, hq, hqDvd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    have hqp : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqDvd.trans (hvDvd.trans huDvd))
    exact hqp.trans (Nat.le_of_dvd (by omega) hqDvd)
  have hpa : p ≤ a := hp_le a ha2 ⟨b, hab.symm⟩
  have hpb : p ≤ b := hp_le b hb2 ⟨a, by rw [mul_comm, hab]⟩
  have hp3 : p ^ 3 ≤ m := calc
    p ^ 3 = p * (p * p) := by ring
    _ ≤ p * (a * b) := Nat.mul_le_mul_left p (Nat.mul_le_mul hpa hpb)
    _ = m := by rw [hab, ← hu]
  exact (not_lt_of_ge (hp3.trans hT)) (hrough p hp (Nat.minFac_dvd m))

/-- Lower sieve bound for the prime inputs whose shifted values survive. -/
def H1 : Prop := by
  classical
  exact ∀ h : ℕ, 0 < h → Even h →
    let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)
    ∀ᶠ X : ℕ in atTop,
      let A := (range X).filter fun p =>
        p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ p + h → X + h < q ^ 3
      (3 / 2 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2) ≤ A.card

/-- Upper bound for the surviving products of two primes. -/
def H2 : Prop := by
  classical
  exact ∀ h : ℕ, 0 < h → Even h →
    let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)
    ∀ᶠ X : ℕ in atTop,
      let S := (range X).filter fun p => p.Prime ∧
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ X + h < q ^ 3 ∧ X + h < r ^ 3 ∧ q * r = p + h
      (S.card : ℝ) ≤ (5 / 4 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087243.main := by
  classical
  intro hLower hUpper h hh hEven
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((hLower h hh hEven).and (hUpper h hh hEven))
  let X := max R 2
  obtain ⟨hA, hS⟩ := hR X (le_max_left _ _)
  let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
    ((q : ℝ) - 1) / ((q : ℝ) - 2)
  let A := (range X).filter fun p =>
    p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ p + h → X + h < q ^ 3
  let S := (range X).filter fun p => p.Prime ∧
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ X + h < q ^ 3 ∧ X + h < r ^ 3 ∧ q * r = p + h
  change (3 / 2 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2) ≤ (A.card : ℝ) at hA
  change (S.card : ℝ) ≤ (5 / 4 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2) at hS
  have hw : 0 < w := by
    apply Finset.prod_pos
    intro q hq
    have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1
    exact div_pos (by linarith) (by linarith)
  have hX : (1 : ℝ) < (X : ℝ) := by
    exact_mod_cast ((show (1 : ℕ) < 2 by decide).trans_le (le_max_right R 2))
  have hscale : 0 < w * (X : ℝ) / (Real.log X) ^ 2 :=
    div_pos (mul_pos hw (zero_lt_one.trans hX)) (pow_pos (Real.log_pos hX) _)
  have hcard : (S.card : ℝ) < (A.card : ℝ) := by linarith
  have hsubset : ¬ A ⊆ S := by
    intro hsub
    exact (not_le_of_gt hcard) (by exact_mod_cast card_le_card hsub)
  obtain ⟨p, hpA, hpS⟩ := Finset.not_subset.mp hsubset
  obtain ⟨hpX, hp, hrough⟩ := mem_filter.mp hpA
  have hPrime : (p + h).Prime := by
    by_contra hComposite
    have hpX' : p < X := mem_range.mp hpX
    obtain ⟨q, r, hq, hr, hqr⟩ :=
      rough_composite (hp.two_le.trans (Nat.le_add_right _ _)) (by omega) hrough hComposite
    have hqDvd : q ∣ p + h := ⟨r, hqr.symm⟩
    have hrDvd : r ∣ p + h := ⟨q, by rw [mul_comm, hqr]⟩
    exact hpS (mem_filter.mpr ⟨hpX, hp, q, r, hq, hr,
      hrough q hq hqDvd, hrough r hr hrDvd, hqr⟩)
  have hp0 := hp.pos
  exact ⟨p + h, hPrime, by omega, by simpa using hp⟩

end OMA.R_oeis_a087243_R2
