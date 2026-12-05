import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! Reduce the unrestricted count to samples with few distinct site cancellation
times under equilibrium-preserving reweighting, and a one-site deletion estimate. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9

open Arxiv.«2607.27197»

/-- Bound samples with few independently cancellable site groups, and small arrays. -/
def H1 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
    (n ≤ 16 ∨ ¬ (∃ (v : Fin n → ℝ) (J : Finset (Fin n)),
        (∀ x ∈ T, x ∈ equilibria v a) ∧ n ≤ 2 * J.card ∧
        (∀ i ∈ J, v i ≠ 0) ∧ Set.InjOn (fun i => q i / v i) (J : Set (Fin n)))) → T.card ≤ C * n ^ d

/-- Many distinct cancellation times on a strength line permit deletion with bounded loss. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) → (∃ (v : Fin n → ℝ) (J : Finset (Fin n)),
        (∀ x ∈ T, x ∈ equilibria v a) ∧ n ≤ 2 * J.card ∧
        (∀ i ∈ J, v i ≠ 0) ∧ Set.InjOn (fun i => q i / v i) (J : Set (Fin n))) →
    ∃ (m : ℕ) (p : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3))),
      0 < m ∧ m < n ∧ Function.Injective b ∧ (∀ i, p i ≠ 0) ∧
      (∀ x ∈ S, x ∈ nondegenerateEquilibria p b) ∧ (n - 6) * T.card ≤ n * S.card

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro ⟨C, d, bound⟩ delete
  have allSamples (n : ℕ) : 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
      Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) → T.card ≤ C * n ^ d * max 1 (n.descFactorial 6) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn q a ha hq T hT
      by_cases easy : n ≤ 16 ∨ ¬ (∃ (v : Fin n → ℝ) (J : Finset (Fin n)),
        (∀ x ∈ T, x ∈ equilibria v a) ∧ n ≤ 2 * J.card ∧
        (∀ i ∈ J, v i ≠ 0) ∧ Set.InjOn (fun i => q i / v i) (J : Set (Fin n)))
      · exact (bound n hn q a ha hq T hT easy).trans
          (Nat.le_mul_of_pos_right _ (by have := le_max_left 1 (n.descFactorial 6); omega))
      obtain ⟨m,p,b,S,hm,hlt,hb,hp,hS,hcard⟩ :=
        delete n (by omega) q a ha hq T hT (Classical.byContradiction (fun h => easy (Or.inr h)))
      have hsmall := ih m hlt hm p b hb hp S hS
      have hn' : 16 < n := by omega
      have hone : 1 ≤ (n-1).descFactorial 6 :=
        (by decide : 1 ≤ (6 : ℕ).descFactorial 6).trans (Nat.descFactorial_le 6 (by omega))
      have hfac := max_le hone (Nat.descFactorial_le 6 (show m ≤ n-1 by omega))
      have hrec : (n-6) * n.descFactorial 6 = n * (n-1).descFactorial 6 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact Nat.succ_descFactorial k 6
      apply Nat.le_of_mul_le_mul_left (c := n-6) _ (by omega)
      calc
        (n-6) * T.card ≤ n * S.card := hcard
        _ ≤ n * (C * n ^ d * (n-1).descFactorial 6) := Nat.mul_le_mul_left _ (hsmall.trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le d)) hfac))
        _ = (C * n ^ d) * (n * (n-1).descFactorial 6) := by ring
        _ = (n-6) * (C * n ^ d * n.descFactorial 6) := by rw [← hrec]; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  refine ⟨C, d + 6, ?_⟩
  intro n hn q a ha hq hmorse
  let M := C * n ^ (d + 6)
  by_contra! hlarge
  have hs : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hs
  let hf := Set.finite_of_encard_eq_coe hcard
  have hsize : hf.toFinset.card = M + 1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hcard
  have hbound := allSamples n hn q a ha hq hf.toFinset (by
    intro x hx
    have he := hS (hf.mem_toFinset.mp hx)
    exact ⟨he, hmorse x he⟩)
  rw [hsize] at hbound
  apply Nat.not_succ_le_self M (hbound.trans ?_)
  calc
    _ ≤ (C * n ^ d) * n ^ 6 := Nat.mul_le_mul_left (C * n ^ d)
      (max_le (Nat.one_le_pow 6 n hn) (Nat.descFactorial_le_pow n 6))
    _ = M := by simp only [M, pow_add, Nat.mul_assoc]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9
