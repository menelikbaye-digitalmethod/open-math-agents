import OMAReductions.R_oeis_a266948_R1

-- Reduction oeis-a266948.R1.H2.R1 of step oeis-a266948.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a266948_R1_H2_R1

open Classical in
private noncomputable def candidates (n : ℕ) : Finset ℕ :=
  (Finset.range (6 * n)).filter fun q =>
    q.Prime ∧ (6 * n - (q + 2)).Prime ∧
      ∀ a b : ℕ, 1 < a → a < b → a * b ≠ q + 2

private def squareRoots (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → Nat.sqrt (6 * n) / 6 < (candidates n).card

def H2 : Prop :=
  ∀ x : ℕ, 77 ≤ x → (squareRoots x).card ≤ x / 6

private theorem prime_or_prime_square {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ a b : ℕ, 1 < a → a < b → a * b ≠ m) :
    m.Prime ∨ ∃ p : ℕ, p.Prime ∧ p * p = m := by
  by_cases hp : m.Prime
  · exact Or.inl hp
  · have hmin : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨b, hb⟩ := Nat.minFac_dvd m
    have hsq : m.minFac * m.minFac ≤ m := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) hp
    have hle : m.minFac ≤ b :=
      le_of_mul_le_mul_left (hsq.trans_eq hb) hmin.pos
    have heq : m.minFac = b := by
      by_contra hne
      exact h _ _ hmin.one_lt (lt_of_le_of_ne hle hne) hb.symm
    exact Or.inr ⟨m.minFac, hmin, by simpa only [← heq] using hb.symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a266948_R1.H2 := by
  intro hlower hupper n hn
  classical
  by_contra hnone
  have hsub : candidates n ⊆
      (squareRoots (Nat.sqrt (6 * n))).image (fun p => p * p - 2) := by
    intro q hq
    obtain ⟨_, hqp, hrp, hfac⟩ := Finset.mem_filter.mp hq
    have hsum : q + 2 + (6 * n - (q + 2)) = 6 * n := by
      have := hrp.two_le
      omega
    rcases prime_or_prime_square (by omega : 2 ≤ q + 2) hfac with hp | ⟨p, hp, heq⟩
    · exact (hnone ⟨q, 6 * n - (q + 2), hqp, hp, hrp, hsum⟩).elim
    · have hroot : p ≤ Nat.sqrt (6 * n) := Nat.le_sqrt.mpr (by omega)
      have hpq : p * p - 2 = q := by omega
      have hmem : p ∈ squareRoots (Nat.sqrt (6 * n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, by simpa only [hpq]⟩
      exact Finset.mem_image.mpr ⟨p, hmem, hpq⟩
  have hsqrt : 77 ≤ Nat.sqrt (6 * n) := Nat.le_sqrt.mpr (by omega)
  have hcard : (candidates n).card ≤ Nat.sqrt (6 * n) / 6 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hupper _ hsqrt))
  exact (not_lt_of_ge hcard) (hlower n hn)

end OMA.R_oeis_a266948_R1_H2_R1
