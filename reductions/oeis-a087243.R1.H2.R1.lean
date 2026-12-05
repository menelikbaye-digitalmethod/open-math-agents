import OMAReductions.R_oeis_a087243_R1

-- Reduction oeis-a087243.R1.H2.R1 of step oeis-a087243.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a087243_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 167 ≤ k →
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧
      (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

def H2 : Prop :=
  ∀ k : ℕ, 167 ≤ k → ¬ (6 * k + 5).Prime →
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

def H3 : Prop :=
  ∀ k : ℕ, 167 ≤ k → ¬ (6 * k + 7).Prime →
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + k) + 5).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087243_R1.H2 := by
  intro h1 h2 h3 n _ hnEven hnLarge
  have fromSum (q : ℕ) (hq : q.Prime) (hp : (n + q).Prime) :
      ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n).Prime := by
    have hqPos := hq.pos
    refine ⟨n + q, hp, by omega, ?_⟩
    simpa using hq
  by_cases hthree : (n + 3).Prime
  · exact fromSum 3 Nat.prime_three hthree
  let k := n / 6
  obtain ⟨m, hm⟩ := hnEven
  have hk : 167 ≤ k := by
    dsimp [k]
    omega
  have hn : n = 6 * k + n % 6 := by
    dsimp [k]
    omega
  have hres : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
  rcases hres with hzero | htwo | hfour
  · obtain ⟨a, r, _, hq, hp⟩ := h1 k hk
    apply fromSum (6 * a + r) hq
    rwa [show n + (6 * a + r) = 6 * (a + k) + r by omega]
  · have hsmall : ¬ (6 * k + 5).Prime := by
      rwa [show 6 * k + 5 = n + 3 by omega]
    obtain ⟨a, hq, hp⟩ := h2 k hk hsmall
    apply fromSum (6 * a + 5) hq
    rwa [show n + (6 * a + 5) = 6 * (a + k + 1) + 1 by omega]
  · have hsmall : ¬ (6 * k + 7).Prime := by
      rwa [show 6 * k + 7 = n + 3 by omega]
    obtain ⟨a, hq, hp⟩ := h3 k hk hsmall
    apply fromSum (6 * a + 1) hq
    rwa [show n + (6 * a + 1) = 6 * (a + k) + 5 by omega]

end OMA.R_oeis_a087243_R1_H2_R1
