import Mathlib

namespace OMA.S_mo_303109

theorem main :
    (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      ContinuousOn A U →
      (∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < ∑ i : Fin n, v i * ((A x).mulVec v) i) →
      ∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i))
    ∧
    (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      ContinuousOn A U →
      (∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i)) →
      ∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < ∑ i : Fin n, v i * ((A x).mulVec v) i)
    ∧
    (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
        (lam : (Fin n → ℝ) → ℝ),
      IsOpen U →
      ContinuousOn A U →
      ContinuousOn lam U →
      (∀ x ∈ U, 0 < lam x) →
      (∀ x ∈ U, ∀ v : Fin n → ℝ,
        lam x * (∑ i : Fin n, v i * v i) ≤
          ∑ i : Fin n, v i * ((A x).mulVec v) i) →
      ∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i))
    ∧
    (ContinuousOn (fun x : ℝ => Matrix.diagonal (fun _ : Fin 1 => x))
        (Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ v : Fin 1 → ℝ, v ≠ 0 →
        0 < ∑ i : Fin 1, v i *
          ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i) ∧
      ¬ ∃ c : ℝ,
        0 < c ∧
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ v : Fin 1 → ℝ,
            c * (∑ i : Fin 1, v i * v i) ≤
              ∑ i : Fin 1, v i *
                ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i)
  := by
  sorry

end OMA.S_mo_303109
