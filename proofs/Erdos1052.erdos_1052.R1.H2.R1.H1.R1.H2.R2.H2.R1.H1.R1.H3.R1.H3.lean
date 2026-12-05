import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1

/-! For exponents congruent to 192 modulo 256, the successors of 11 and 113
contribute two factors of 3 to the product in the square-divisibility hypothesis. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3.R1
-- Credit: @asieke
-- H3 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧        n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512 ∧        n.factorization 5 % 256 = 192) →     (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →       Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,       (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧         Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →       ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →     padicValNat 2 n ≤ A

lemma OMA.prime_for_successor_113 : Nat.Prime 3666499598977 := by
  let cert : List (ℕ × ℕ × List (ℕ × ℕ)) :=
    [(8375593, 10, [(2, 3), (3, 1), (163, 1), (2141, 1)]),
     (502535581, 2, [(2, 2), (3, 1), (5, 1), (8375593, 1)]),
     (3666499598977, 7, [(2, 7), (3, 1), (19, 1), (502535581, 1)])]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1.pratt_chunk_all_prime
    cert [] (by simp) (by decide +kernel) _ (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1.H3 := by
  refine ⟨0, ?_⟩
  rintro n _ z _ _ ⟨rfl, _, _, _, _, h192⟩ h
  let k := n.factorization 5 / 256
  have he : n.factorization 5 = 64 * (4 * k + 3) := by dsimp [k]; omega
  have hodd : Odd (4 * k + 3) := ⟨2 * k + 1, by omega⟩
  have hs := (h 64 (4 * k + 3) (by decide) hodd he).2 1 (one_dvd _) {11, 113}
  exfalso
  refine hs ?_ 3 (by decide) (by decide) (by decide) (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨769, by norm_num, by decide, by decide, by decide, .single ?_⟩
    exact ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨3666499598977, OMA.prime_for_successor_113, by decide, by decide, by decide,
      .single ?_⟩
    exact ⟨by decide, by decide, by decide, by decide⟩

