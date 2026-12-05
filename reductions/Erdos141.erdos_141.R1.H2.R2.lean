import OMAReductions.R_Erdos141_erdos_141_R1

-- Reduction Erdos141.erdos_141.R1.H2.R2 of step Erdos141.erdos_141.R1.H2
-- Credit: @Alewawa

/-! A reduction to simultaneous primality and a modular covering of the gaps. -/

namespace OMA.R_Erdos141_erdos_141_R1_H2_R2

/-- Simultaneous primality for primorial-step progressions in admissible residue classes. -/
def H1 : Prop :=
  ∀ k a M : ℕ, 11 ≤ k → 0 < M → primorial k ∣ M →
    (∀ i < k, (a + i * primorial k).Coprime M) →
    ∃ t : ℕ, M < a + M * t ∧ ∀ i < k, (a + M * t + i * primorial k).Prime

/-- A residue class with coprime terms and a fixed prime divisor for each gap offset. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ a M : ℕ, 0 < M ∧ primorial k ∣ M ∧
    (∀ i < k, (a + i * primorial k).Coprime M) ∧
    (∀ i, i + 1 < k → ∀ r, 0 < r → r < primorial k →
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + i * primorial k + r)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1.H2 := by
  intro hprimes hcover k hk
  obtain ⟨a, M, hM, hprimorial, hcoprime, hgaps⟩ := hcover k hk
  obtain ⟨t, ht, hp⟩ := hprimes k a M hk hM hprimorial hcoprime
  refine OMA.R_Erdos141_erdos_141_R1.cpap (primorial_pos k) hp ?_
  intro i hi m hlo hhi
  let r := m - (a + M * t + i * primorial k)
  have hr : 0 < r := by omega
  have hrlt : r < primorial k := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hhi
    omega
  obtain ⟨q, hq, hqM, hqoffset⟩ := hgaps i hi r hr hrlt
  have hm : m = (a + i * primorial k + r) + M * t := by omega
  have hqm : q ∣ m := by
    rw [hm]
    exact Nat.dvd_add hqoffset (dvd_mul_of_dvd_left hqM t)
  have hqle : q ≤ M := Nat.le_of_dvd hM hqM
  exact Nat.not_prime_of_dvd_of_lt hqm hq.two_le (by omega)

end OMA.R_Erdos141_erdos_141_R1_H2_R2
