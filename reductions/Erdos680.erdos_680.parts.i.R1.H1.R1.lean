import OMAReductions.R_Erdos680_erdos_680_parts_i_R1

-- Reduction Erdos680.erdos_680.parts.i.R1.H1.R1 of step Erdos680.erdos_680.parts.i.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1

open Filter

/-- Short composite shifts when the shift four is blocked by five and the next prime is too far. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 6 = 1 → 5 ∣ n + 4 →
    ∀ q : ℕ, n < q → q.Prime →
      (∀ r : ℕ, n < r → r < q → ¬ r.Prime) → q ≤ (q - n) ^ 2 + 1 →
      ∃ k : ℕ, 6 ≤ k ∧ k % 2 = 0 ∧ k % 6 ≠ 2 ∧ k ^ 4 < n ∧ n + k < q ∧
        (n + k).Coprime (Nat.factorial (k ^ 2 + 1))

/-- Short composite shifts when the shift four is blocked by a prime from seven through seventeen,
    five does not divide, and the next prime is too far. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 6 = 1 → ¬ 5 ∣ n + 4 →
    (7 ∣ n + 4 ∨ 11 ∣ n + 4 ∨ 13 ∣ n + 4 ∨ 17 ∣ n + 4) →
    ∀ q : ℕ, n < q → q.Prime →
      (∀ r : ℕ, n < r → r < q → ¬ r.Prime) → q ≤ (q - n) ^ 2 + 1 →
      ∃ k : ℕ, 6 ≤ k ∧ k % 2 = 0 ∧ k % 6 ≠ 2 ∧ k ^ 4 < n ∧ n + k < q ∧
        (n + k).Coprime (Nat.factorial (k ^ 2 + 1))

private theorem four_works_or_divisor {n : ℕ} (hn : n % 6 = 1) :
    17 < (n + 4).minFac ∨
      (5 ∣ n + 4 ∨ 7 ∣ n + 4 ∨ 11 ∣ n + 4 ∨ 13 ∣ n + 4 ∨ 17 ∣ n + 4) := by
  by_cases h : 17 < (n + 4).minFac
  · exact Or.inl h
  right
  have hp := Nat.minFac_prime (show n + 4 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (n + 4)
  have htwo := hp.two_le
  interval_cases (n + 4).minFac <;> omega

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1.H1 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos680_erdos_680_parts_i_R1.H1
  filter_upwards [h1, h2] with n hn1 hn2
  intro hn
  obtain hfour | hdiv := four_works_or_divisor hn
  · exact ⟨4, by decide, by simpa using hfour⟩
  have hex : ∃ q : ℕ, n < q ∧ q.Prime := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨q, by omega, hp⟩
  let q := Nat.find hex
  obtain ⟨hnq, hpq⟩ : n < q ∧ q.Prime := Nat.find_spec hex
  by_cases hgap : (q - n) ^ 2 + 1 < q
  · have heq : n + (q - n) = q := by omega
    refine ⟨q - n, by omega, ?_⟩
    rwa [heq, hpq.minFac_eq]
  have hbetween : ∀ r : ℕ, n < r → r < q → ¬ r.Prime := by
    intro r hnr hr hpr
    exact Nat.find_min hex hr ⟨hnr, hpr⟩
  have hfar : q ≤ (q - n) ^ 2 + 1 := Nat.le_of_not_gt hgap
  have hs : ∃ k : ℕ, 6 ≤ k ∧ k % 2 = 0 ∧ k % 6 ≠ 2 ∧ k ^ 4 < n ∧ n + k < q ∧
      (n + k).Coprime (Nat.factorial (k ^ 2 + 1)) := by
    by_cases h5 : 5 ∣ n + 4
    · exact hn1 hn h5 q hnq hpq hbetween hfar
    · exact hn2 hn h5 (hdiv.resolve_left h5) q hnq hpq hbetween hfar
  obtain ⟨k, hk, _, _, _, _, hc⟩ := hs
  exact ⟨k, by omega, (Nat.coprime_factorial_iff (by omega)).mp hc⟩

end OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1
