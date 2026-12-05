import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3

def H1 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ,
    ((a.Prime ∧ 269 ≤ a) ∨
      (a % 16 = 8 ∧ ((a/8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a/8 = r^2)) ∨
      (a = 2^(a.factorization 2) ∧ 20 ≤ a.factorization 2)) →
    14 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*19683*(∏ p ∈ P, p) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    P.card ≤ K

def H2 : Prop :=
  ∀ C D K : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ P : Finset ℕ, P.card ≤ K ∧ (∀ p ∈ P, 0 < p) ∧
      (2^a+1)*C*(∏ p ∈ P, (p+1)) = 2^(a+1)*D*(∏ p ∈ P, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H1 := by
  rintro ⟨K, bound⟩ finiteProducts
  apply (finiteProducts (2^15) 19683 K (by decide) (by decide)).subset
  intro a hw
  obtain ⟨shape, low, S, _, _, hp, eqn⟩ := hw
  obtain ⟨P, ha, good, full, stripped, _⟩ :=
    Core1594323Seed.of_test (by omega : 0 < a) hp eqn
  exact ⟨P, bound a P shape ha good full stripped, fun p h => (good p h).1.pos, full⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3
