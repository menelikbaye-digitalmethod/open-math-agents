import OMAStatements.S_mo_208736
import Mathlib
open MeasureTheory Set OMA.S_mo_208736
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_208736.main := by
  intro n k f a hk hkn ha ha1 hn hs _
  let R := region n k f
  let T := {x ∈ R | f n / 5 ≤ ∑ i, x i}
  let b : Fin n → ℝ := fun _ => 3/5*a
  have sub : (2/5 : ℝ) • R ⊆ (fun y => b + y) ⁻¹' T := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hx,hp⟩ := hx
    have idsum (p : Finset (Fin n)) : (∑ i ∈ p, (b + (2/5 : ℝ) • x) i) = p.card*(3/5*a) + (2/5)*∑ i ∈ p, x i := by
      simp [b, Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      change |3/5*a + 2/5*x i| ≤ 1
      have := abs_le.mp (hx i)
      apply abs_le.mpr
      constructor <;> linarith
    · intro p h
      rw [idsum]
      have H := hs p.card h (by simpa using p.card_le_univ)
      have := abs_le.mp (hp p h)
      have hpos : 0 ≤ (p.card : ℝ)*a := by positivity
      apply abs_le.mpr
      constructor <;> linarith
    · rw [idsum, Finset.card_univ, Fintype.card_fin, hn]
      have H := hp Finset.univ (by simpa using hkn)
      simp only [Finset.card_univ,Fintype.card_fin,hn] at H
      have := abs_le.mp H
      linarith
  have H := measure_mono (μ := volume) sub
  rw [measure_preimage_add, Measure.addHaar_smul] at H
  simpa [Module.finrank_pi, abs_of_nonneg (show 0 ≤ (2/5 : ℝ)^n by positivity), R,T] using H
