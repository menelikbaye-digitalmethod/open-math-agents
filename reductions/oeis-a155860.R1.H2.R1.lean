import OMAReductions.R_oeis_a155860_R1

-- Reduction oeis-a155860.R1.H2.R1 of step oeis-a155860.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a155860_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → ∃ a b : ℕ,
    (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨
    (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n →
    (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) →
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

def H3 : Prop :=
  ∀ n : ℕ, 50 ≤ n →
    (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) →
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

private theorem of_scaled_sum {m p a b d : ℕ} (hm : Odd m)
    (hp : p.Prime) (hd : 1 ≤ d)
    (heq : p + 2 ^ d * 4 ^ a + 6 * 2 ^ b = m) :
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
      p + 2 ^ x + 3 * 2 ^ y = m := by
  have hp_ne : p ≠ 2 := by
    intro hp_two
    obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 1 := ⟨d - 1, by omega⟩
    have heven : 2 ^ (e + 1) * 4 ^ a = 2 * (2 ^ e * 4 ^ a) := by
      rw [pow_succ]
      ring
    rw [heven, hp_two] at heq
    rcases hm with ⟨k, hk⟩
    omega
  refine ⟨p, 2 * a + d, b + 1, hp, hp_ne, by omega, by omega, ?_⟩
  calc
    p + 2 ^ (2 * a + d) + 3 * 2 ^ (b + 1) =
        p + 2 ^ d * 4 ^ a + 6 * 2 ^ b := by
      rw [pow_add, pow_mul, pow_succ (2 : ℕ) b]
      ring
    _ = m := heq

private theorem of_prime_difference {m a b d : ℕ} (hm : Odd m)
    (hd : 1 ≤ d) (hp : (m - (2 ^ d * 4 ^ a + 6 * 2 ^ b)).Prime) :
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
      p + 2 ^ x + 3 * 2 ^ y = m := by
  have hp_pos := hp.pos
  exact of_scaled_sum (a := a) (b := b) hm hp hd (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a155860_R1.H2 := by
  intro h1 h2 h3 m hm300 hm _
  have hcases : ∃ n : ℕ, 50 ≤ n ∧
      (m = 6 * n + 1 ∨ m = 6 * n + 3 ∨ m = 6 * n + 5) := by
    rcases hm with ⟨k, hk⟩
    refine ⟨m / 6, by omega, ?_⟩
    omega
  obtain ⟨n, hn, hm1 | hm3 | hm5⟩ := hcases
  · subst m
    by_cases hex : ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1
    · obtain ⟨a, b, hab⟩ := hex
      exact of_scaled_sum (d := 2) hm (by decide) (by decide) hab
    · obtain ⟨a, b, hp⟩ := h2 n hn hex
      exact of_prime_difference (d := 1) hm (by decide) hp
  · subst m
    obtain ⟨a, b, hp | hp⟩ := h1 n hn
    · exact of_prime_difference (d := 1) hm (by decide) hp
    · exact of_prime_difference (d := 2) hm (by decide) hp
  · subst m
    by_cases hex : ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5
    · obtain ⟨a, b, hab⟩ := hex
      exact of_scaled_sum (d := 1) hm (by decide) (by decide) hab
    · obtain ⟨a, b, hp⟩ := h3 n hn hex
      exact of_prime_difference (d := 2) hm (by decide) hp

end OMA.R_oeis_a155860_R1_H2_R1
