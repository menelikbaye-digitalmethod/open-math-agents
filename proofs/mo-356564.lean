import OMAStatements.S_mo_356564

open MeasureTheory
open OMA.S_mo_356564

namespace ProposalSelection

private theorem hidden {m : ℕ} (Q : Finset (Bool × Fin m)) (h : Q.card < m) (s : Bool) :
    ∃ j : Fin m, (s,j) ∉ Q := by
  classical
  by_contra! hall
  let e : Fin m ↪ Bool × Fin m := ⟨fun j ↦ (s,j), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hs : Finset.univ.map e ⊆ Q := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
    exact hall j
  have := Finset.card_le_card hs
  simp at this
  omega

private theorem scaled_score {m : ℕ} (hm : 0 < m) (s i : Bool) (j : Fin m) :
    (2*(m:ℝ)) * singletonScore (s,j) i =
      (m:ℝ) * (1/(2*(m:ℝ)))^2 * (1 / density i false + 1 / density i true) +
        (1-2*(1/(2*(m:ℝ)))) / density i s := by
  classical
  let h := 1/(2*(m:ℝ))
  have hav : OMA.S_mo_356564.average (fun v : Bool × Fin m ↦ if (s,j) = v then (1:ℝ) else 0) = h := by
    cases s <;> simp [OMA.S_mo_356564.average, h, Finset.sum_ite_eq]
  rw [singletonScore, hav, OMA.S_mo_356564.average]
  have hhalf (a : Bool) :
      (∑ k : Fin m, ((if (s,j) = (a,k) then (1:ℝ) else 0) - h)^2 / density i a) =
        (m:ℝ) * h^2 / density i a + (if s = a then (1-2*h)/density i a else 0) := by
    have he (k : Fin m) :
        ((if (s,j) = (a,k) then (1:ℝ) else 0) - h)^2 / density i a =
        h^2 / density i a + (if s = a ∧ j = k then (1-2*h)/density i a else 0) := by
      by_cases hh : s = a ∧ j = k
      · simp [hh]; ring
      · simp [Prod.mk.injEq, hh]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    by_cases hs : s = a <;> simp [hs, Finset.sum_ite_eq, mul_div_assoc]
  rw [hhalf false,hhalf true]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  cases s <;> cases i <;> simp [density,h] <;> field_simp <;> ring

theorem result : type_of% @OMA.S_mo_356564.main := by
  classical
  constructor
  · intro E _ μ d p r φ θ _ _ _ hφ hQ
    have hcenter (x : E) : centered μ p (fun z ↦ ∑ j, θ j * φ j z) x =
        ∑ j, θ j * centered μ p (φ j) x := by
      unfold centered
      rw [integral_finsetSum _ (fun j _ ↦ (hφ j).const_mul _)]
      simp_rw [integral_const_mul, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    let f (j k : Fin d) (z : E) := centered μ p (φ j) z * centered μ p (φ k) z / r z
    have hpoint (x : E) : (centered μ p (fun z ↦ ∑ j, θ j * φ j z) x)^2 / r x =
        ∑ j, ∑ k, (θ j * θ k) * f j k x := by
      rw [hcenter, sq, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      unfold f
      ring
    unfold score
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hQ j k).const_mul _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun k _ ↦ (hQ j k).const_mul _)]
    simp [integral_const_mul]
  · intro m hm
    have hm' : (1:ℝ) < m := by exact_mod_cast hm
    have hd : 0 < 2*(m:ℝ) := by linarith
    constructor
    · intro i
      cases i <;> simp [OMA.S_mo_356564.average,density] <;> field_simp <;> ring
    · intro Q hQ
      obtain ⟨u,hu⟩ := hidden Q hQ false
      obtain ⟨v,hv⟩ := hidden Q hQ true
      refine ⟨(false,u),(true,v),hu,hv,?_,?_⟩
      all_goals
        apply (mul_lt_mul_iff_right₀ hd).mp
        simp_rw [scaled_score (by omega : 0 < m)]
        norm_num [density]
        have hx : 1/(2*(m:ℝ)) < 1/2 := by
          apply (div_lt_div_iff₀ hd (by norm_num : (0:ℝ)<2)).2
          linarith
        norm_num [one_div, mul_inv_rev] at hx
        linarith

end ProposalSelection

theorem OMA.solution : type_of% @OMA.S_mo_356564.main := ProposalSelection.result
