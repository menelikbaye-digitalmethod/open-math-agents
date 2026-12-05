import OMAStatements.S_mo_211735
open OMA.S_mo_211735
private noncomputable abbrev unitFreq (i : ℤ) : Trig := Finsupp.single i 1

private theorem diag_apply (f g : Trig) (k : ℤ) : diagonal f g k = f k * g k := by
  classical
  by_cases hk : k ∈ f.support
  · simp [diagonal, Finsupp.finsetSum_apply, Finsupp.single_apply, hk]
  · have hz : f k = 0 := by simpa using hk
    simp [diagonal, Finsupp.finsetSum_apply, Finsupp.single_apply, hk, hz]

theorem OMA.solution : type_of% @OMA.S_mo_211735.main := by
  classical
  intro V
  constructor
  · intro ⟨hd,hp⟩
    let S : Set ℤ := {i | unitFreq i ∈ V}
    refine ⟨S, ?_, ?_⟩
    · intro a ha b hb
      have hh := hp _ ha _ hb
      change unitFreq (a+b) ∈ V
      have e : product (unitFreq a) (unitFreq b) = unitFreq (a+b) := by
        ext k
        by_cases h : a+b = k
        · subst k; simp [unitFreq, product, Finsupp.finsetSum_apply]
        · simp [unitFreq, product, Finsupp.finsetSum_apply, Finsupp.single_apply, h]
      rw [← e]
      exact hh
    · intro f
      constructor
      · intro hf i hi
        have hdi := hd f hf (Finsupp.single i (f i)⁻¹)
        have eq : diagonal f (Finsupp.single i (f i)⁻¹) = unitFreq i := by
          ext j
          by_cases hj : i = j
          · subst j; simp [diag_apply, unitFreq, hi]
          · simp [diag_apply, unitFreq, Finsupp.single_apply, hj]
        change unitFreq i ∈ V
        rwa [eq] at hdi
      · intro hs
        have he : f = ∑ i ∈ f.support, f i • unitFreq i := by
          ext j
          by_cases h : j ∈ f.support
          · simp [Finsupp.finsetSum_apply, unitFreq, Finsupp.single_apply, mul_ite, h]
          · have hz : f j = 0 := by simpa using h
            simp [Finsupp.finsetSum_apply, unitFreq, Finsupp.single_apply, mul_ite,h,hz]
        rw [he]
        exact V.sum_mem fun i hi => V.smul_mem _ (hs i (Finsupp.mem_support_iff.mp hi))
  · rintro ⟨S,hs,hV⟩
    constructor
    · intro f hf g
      apply (hV _).2
      intro i hi
      apply (hV _).1 hf i
      intro hz
      exact hi (by simp [diag_apply,hz])
    · intro f hf g hg
      apply (hV _).2
      intro k hk
      by_contra hn
      apply hk
      unfold product
      simp only [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hij := hs i ((hV f).1 hf i (Finsupp.mem_support_iff.mp hi))
                     j ((hV g).1 hg j (Finsupp.mem_support_iff.mp hj))
      have neq : i+j ≠ k := fun he => hn (he ▸ hij)
      simp [Finsupp.single_apply, neq]
