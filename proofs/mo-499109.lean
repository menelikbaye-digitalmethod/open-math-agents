import OMAStatements.S_mo_499109
import Mathlib
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_499109.main := by
  intro M _ _ _ N factor τ tr1 tr E hE n b basis leftBasis adjBasis adjLeft x hx
  have central (p q : Fin n → M) (R : ∀ y, ∑ i, p i * E (q i*y) = y) (L : ∀ y, ∑ i, E (y*p i)*q i = y) (z : M) (hz : ∀ a ∈ N, a*z=z*a) : ∃ c : ℂ, (∑ i, p i*z*q i) = algebraMap ℂ M c := by
    apply factor
    intro y
    calc
      _ = ∑ j, (y*p j)*z*q j := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, p i*z*(E (q i*(y*p j))*q j) := by
        apply Finset.sum_congr rfl
        intro j _
        conv_lhs => rw [← R (y*p j)]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc (p i) (E _) z, hz _ (hE _)]
        simp only [mul_assoc]
      _ = ∑ i, p i*z*(∑ j, E ((q i*y)*p j)*q j) := by rw [Finset.sum_comm]; simp [Finset.mul_sum, mul_assoc]
      _ = ∑ i, p i*z*(q i*y) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [L]
      _ = (∑ i, p i*z*q i)*y := by simp [Finset.sum_mul, mul_assoc]
  have scalar (c : ℂ) : τ (algebraMap ℂ M c) = c := by rw [Algebra.algebraMap_eq_smul_one, map_smul, tr1]; simp
  have calcTr (p q : Fin n → M) : τ (∑ i, p i*x*q i) = τ ((∑ i, q i*p i)*x) := by
    simp only [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [tr (p i*x), mul_assoc]
  have same : τ (∑ i, star (b i)*b i) = τ (∑ i, b i*star (b i)) := by simp only [map_sum]; exact Finset.sum_congr rfl (fun i _ => tr _ _)
  obtain ⟨c,hc⟩ := central b (fun i => star (b i)) basis leftBasis 1 (by simp)
  obtain ⟨d,hd⟩ := central (fun i => star (b i)) b adjBasis adjLeft 1 (by simp)
  simp only [mul_one] at hc hd
  obtain ⟨a,ha⟩ := central b (fun i => star (b i)) basis leftBasis x hx
  obtain ⟨f,hf⟩ := central (fun i => star (b i)) b adjBasis adjLeft x hx
  have h1 := calcTr b (fun i => star (b i))
  have h2 := calcTr (fun i => star (b i)) b
  rw [ha, scalar, hd, ← Algebra.smul_def, map_smul] at h1
  rw [hf, scalar, hc, ← Algebra.smul_def, map_smul] at h2
  rw [hd, hc, scalar, scalar] at same
  rw [ha,hf,hc,scalar,h1,h2,same]; exact ⟨rfl,rfl⟩
