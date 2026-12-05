import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3

/-! Reduce integer Coulomb arrays to equal signed sums of Euclidean distances. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R3

open Arxiv.«2607.27197» Set
open scoped BigOperators Gradient

/-- Transfer a finite Morse sample to difference-of-distance sums with four
positive and four negative sites per original charge. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    Function.Injective a → (∀ i, q i ≠ 0) →
    ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ S, x ∈ nondegenerateEquilibria (fun i => (q i : ℝ))
        (fun i => WithLp.toLp 2 (fun j => (a i j : ℝ)))) →
    ∃ (b c : Fin (4*n) → EuclideanSpace ℝ (Fin 3)) (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective (Sum.elim b c) ∧ S.card ≤ T.card ∧
      let V := fun x => (∑ i, dist x (b i)) - ∑ i, dist x (c i)
      ∀ x ∈ T, x ∉ range (Sum.elim b c) ∧ ∇ V x = 0 ∧ HasNondegenerateHessianAt V x

/-- Uniformly count finite samples of pole-free Morse critical points of the
difference between two equally large unit-weight distance sums. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (m : ℕ), 0 < m →
    ∀ (b c : Fin m → EuclideanSpace ℝ (Fin 3)), Function.Injective (Sum.elim b c) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
      (let V := fun x => (∑ i, dist x (b i)) - ∑ i, dist x (c i)
       ∀ x ∈ T, x ∉ range (Sum.elim b c) ∧ ∇ V x = 0 ∧ HasNondegenerateHessianAt V x) →
      T.card ≤ C * m^d

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3.H2 := by
  classical
  rintro transfer ⟨C, d, count⟩
  refine ⟨C * 4^d, d, ?_⟩
  intro n hn q a ha hq
  let M := C * 4^d * n^d
  by_contra! hlarge
  have hM : ((M + 1 : ℕ) : ℕ∞) ≤
      (nondegenerateEquilibria (fun i => (q i : ℝ))
        (fun i => WithLp.toLp 2 (fun j => (a i j : ℝ)))).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hM
  let hfinite := Set.finite_of_encard_eq_coe hcard
  let A := hfinite.toFinset
  have hA : A.card = M + 1 := by
    exact_mod_cast hfinite.encard_eq_coe_toFinset_card.symm.trans hcard
  obtain ⟨b,c,T,hbc,hkeep,hT⟩ := transfer n hn q a ha hq A
    (fun _ hx => hS (hfinite.mem_toFinset.mp hx))
  have hbound := hkeep.trans (count (4*n) (by omega) b c hbc T hT)
  rw [hA, mul_pow, ← Nat.mul_assoc] at hbound
  exact Nat.not_succ_le_self M hbound

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R3
