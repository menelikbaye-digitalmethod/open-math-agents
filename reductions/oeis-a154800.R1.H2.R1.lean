import OMAReductions.R_oeis_a154800_R1

-- Reduction oeis-a154800.R1.H2.R1 of step oeis-a154800.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a154800_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 335 ≤ k →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 335 ≤ k → ¬ (6 * k - 1).Prime →
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H3 : Prop :=
  ∀ k : ℕ, 334 ≤ k → ¬ (6 * k + 1).Prime →
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime

private theorem orderedPrimeMidpoint {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hsum : p + q = 2 * n) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime := by
  have hp₂ := hp.two_le
  refine ⟨n - p, by omega, by omega, ?_, ?_⟩
  · have heq : n - (n - p) = p := by omega
    simpa only [heq] using hp
  · have heq : n + (n - p) = q := by omega
    simpa only [heq] using hq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a154800_R1.H2 := by
  intro h1 h2 h3 n _ hn
  let k := n / 3
  have hdivision : n = 3 * k + n % 3 := by
    dsimp [k]
    omega
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hzero | hone | htwo
  · obtain ⟨a, b, hab, hp, hq⟩ := h1 k (by omega)
    have hne : 6 * a + 1 ≠ 6 * b + 5 := by omega
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact orderedPrimeMidpoint hp hq hpq (by omega)
    · exact orderedPrimeMidpoint hq hp hqp (by omega)
  · by_cases hprime : (6 * k - 1).Prime
    · exact orderedPrimeMidpoint (by decide : Nat.Prime 3) hprime (by omega) (by omega)
    · obtain ⟨a, b, hlt, hab, hp, hq⟩ := h2 k (by omega) hprime
      exact orderedPrimeMidpoint hp hq (by omega) (by omega)
  · by_cases hprime : (6 * k + 1).Prime
    · exact orderedPrimeMidpoint (by decide : Nat.Prime 3) hprime (by omega) (by omega)
    · obtain ⟨a, b, hlt, hab, hp, hq⟩ := h3 k (by omega) hprime
      exact orderedPrimeMidpoint hp hq (by omega) (by omega)

end OMA.R_oeis_a154800_R1_H2_R1
