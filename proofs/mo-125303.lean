import OMAStatements.S_mo_125303
import Mathlib
open OMA.S_mo_125303
private noncomputable def χ (i : ℤ) : Multiplicative ℤ →* ℂ where
  toFun j := b i j.toAdd
  map_one' := by simp [b]
  map_mul' j k := by simp [b, mul_add, zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)]
private theorem chi_val (i : ℤ) (j : Multiplicative ℤ) : χ i j = b i j.toAdd := rfl
private theorem independent : LinearIndependent ℂ (fun i : ℤ => (χ i : Multiplicative ℤ → ℂ)) := by
  apply (linearIndependent_monoidHom (Multiplicative ℤ) ℂ).comp χ
  intro i j h
  have H := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change (2:ℂ)^(i*1) = 2^(j*1) at H
  simp only [mul_one] at H
  apply (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1)).mp
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using H
private theorem radical (p : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) (hp : ∀ i j, p (e i) (e j) = b i j) (x : A) (hx : ∀ y, p x y = 0) : x = 0 := by
  apply linearIndependent_iff.mp independent x
  ext j
  have eqn : p.flip (e j.toAdd) = Finsupp.linearCombination ℂ (fun i => b i j.toAdd) := by
    ext i
    simpa [e] using hp i j.toAdd
  have H := LinearMap.congr_fun eqn x
  change p x (e j.toAdd) = _ at H
  rw [hx] at H
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, chi_val] using H.symm
 theorem OMA.solution : type_of% @OMA.S_mo_125303.main := by
  classical
  have hb : ∀ i j, pair (e i) (e j) = b i j := by simp [pair, e]
  refine ⟨⟨hb, ?_, ?_, radical pair hb, radical pair.flip ?_⟩, ?_⟩
  · simp [b, add_mul, mul_add, zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)]
  · simp [b]
  · intro i j
    simpa [b, mul_comm] using hb j i
  · rintro ⟨z,hz⟩
    have bound (t : TensorProduct ℂ A A) : ∃ s : Finset ℤ, ∀ i j, j ∉ s → contract i t j = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨∅, by simp⟩
      | tmul x y =>
        refine ⟨x.support, ?_⟩
        intro i j hj
        change (pair (e (-i)) y • x : A) j = 0
        simp [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hj]
      | add x y hx hy =>
        obtain ⟨s,hs⟩ := hx
        obtain ⟨u,hu⟩ := hy
        refine ⟨s ∪ u, ?_⟩
        intro i j hj
        simp only [Finset.mem_union, not_or] at hj
        simp [hs i j hj.1, hu i j hj.2]
    obtain ⟨s,hs⟩ := bound z
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset s
    simpa [hz, e] using hs i i hi
