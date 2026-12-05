import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ B M : ℕ, 0 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime ∧ M.primeFactors.card ≤ B - 1

def H2 : Prop :=
  ∀ B M q : ℕ, 0 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    q.Prime → B < q → Nat.Coprime q M ∧ M.factorization q = 0

def H3 : Prop :=
  ∀ B M : ℕ, 2 ≤ M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∃ p ∈ M.primeFactors, p ≤ B) ∧ (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime →
    M.primeFactors.card ≤ B - 1 →
    (∀ q : ℕ, q.Prime → B < q → Nat.Coprime q M ∧ M.factorization q = 0) →
    (∃ p ∈ M.primeFactors, p ≤ B) →
    (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 hcore k
  obtain ⟨B, hB2, hkB, hM⟩ := hcore k
  refine ⟨B, hB2, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨hsub, hcard⟩ := h1 B M (by omega) hsm
  obtain ⟨hex, hprod⟩ := h3 B M (by omega) hsm
  exact hM M hkM hsm hsub hcard (fun q hq hBq => h2 B M q (by omega) hsm hq hBq) hex hprod

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3
