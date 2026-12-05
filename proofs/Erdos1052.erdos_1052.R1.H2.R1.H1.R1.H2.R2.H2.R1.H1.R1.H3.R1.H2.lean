import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1

/-! The paths from the prime divisors of (1 + 5^{64}) to 11 and 113 force a factor of 9. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3.R1
-- Credit: @asieke
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧        n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512 ∧        n.factorization 5 % 256 = 64) →     (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →       Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,       (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧         Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →       ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →     padicValNat 2 n ≤ A

namespace OMA.Erdos1052H2

lemma prime_of_factors {n : ℕ} (a : ZMod n) (f : List ℕ)
    (hf : n - 1 = f.prod) (ha : a ^ (n - 1) = 1)
    (hc : ∀ p ∈ f, Nat.Prime p ∧ a ^ ((n - 1) / p) ≠ 1) : Nat.Prime n := by
  apply lucas_primality n a ha
  intro q hq hd
  rw [hf] at hd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨hprime, hpow⟩ := hc p hp
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp hqp]

lemma large_prime : Nat.Prime 3666499598977 := by
  have h₁ : Nat.Prime 8375593 := by
    apply prime_of_factors 10 [2, 2, 2, 3, 163, 2141] (by decide)
      (by simp only [Nat.reduceSub]; reduce_mod_char)
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl <;> constructor
    all_goals first | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) | norm_num
  have h₂ : Nat.Prime 502535581 := by
    apply prime_of_factors 2 [2, 2, 3, 5, 8375593] (by decide)
      (by simp only [Nat.reduceSub]; reduce_mod_char)
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl <;> constructor
    all_goals first | assumption |
      (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) | decide
  apply prime_of_factors 7 [2, 2, 2, 2, 2, 2, 2, 3, 19, 502535581] (by decide)
    (by simp only [Nat.reduceSub]; reduce_mod_char)
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl <;> constructor
  all_goals first | assumption |
    (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) | decide

end OMA.Erdos1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n _ z _ _ he htail
  obtain ⟨rfl, _, _, _, _, hmod⟩ := he
  let e := n.factorization 5
  change e % 256 = 64 at hmod
  have hodd : Odd (e / 64) := by
    refine ⟨2 * (e / 256), ?_⟩
    omega
  have heq : e = 64 * (e / 64) := by omega
  have hF := (htail 64 (e / 64) (by decide) hodd heq).2 1 (one_dvd _) {11, 113}
  exfalso
  refine hF ?_ 3 Nat.prime_three (by decide) (by decide) ?_
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨769, by norm_num, by decide, by decide, by decide, ?_⟩
      exact Relation.ReflTransGen.single ⟨by norm_num, by decide, by decide, by decide⟩
    · refine ⟨3666499598977,
        OMA.Erdos1052H2.large_prime,
        by decide, by decide, by decide, ?_⟩
      exact Relation.ReflTransGen.single ⟨by norm_num, by decide, by decide, by decide⟩
  · apply dvd_mul_of_dvd_right
    norm_num [Finset.prod_insert]

