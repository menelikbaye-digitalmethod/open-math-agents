import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H3

/-!
Split the z = 5 alternative with 64 ∣ e and e % 256 ≠ 128 into the three
residue classes e % 256 ∈ {0, 64, 192}; e % 256 = 128 is impossible under the parent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧
       n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512 ∧
       n.factorization 5 % 256 = 0) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧
       n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512 ∧
       n.factorization 5 % 256 = 64) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧
       n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512 ∧
       n.factorization 5 % 256 = 192) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

lemma mod256_trichotomy {e : ℕ} (h64 : e % 64 = 0) (h128 : e % 256 ≠ 128) :
    e % 256 = 0 ∨ e % 256 = 64 ∨ e % 256 = 192 := by
  rcases (show e % 256 = 0 ∨ e % 256 = 64 ∨ e % 256 = 128 ∨ e % 256 = 192 from by omega)
    with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h h128
  · exact Or.inr (Or.inr h)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hn z hz hS he htail => ?_⟩
  rcases he with ⟨rfl, he64, he41, he128, he512⟩
  rcases mod256_trichotomy he64 he128 with he0 | he64b | he192
  · exact (h1 n hn 5 Nat.prime_five hS ⟨rfl, he64, he41, he128, he512, he0⟩ htail).trans
      (le_max_left _ _)
  · exact (h2 n hn 5 Nat.prime_five hS ⟨rfl, he64, he41, he128, he512, he64b⟩ htail).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn 5 Nat.prime_five hS ⟨rfl, he64, he41, he128, he512, he192⟩ htail).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1