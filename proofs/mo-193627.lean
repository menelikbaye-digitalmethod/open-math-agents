import OMAStatements.S_mo_193627

noncomputable section

namespace OMA.Quint

open Set Polynomial IntermediateField OMA.S_mo_193627
open scoped IntermediateField

def param (k : ℕ) : ℤ := 2*(k+1)

def gInt (k : ℕ) : ℤ[X] := X^5 - C (param k)*X^4 - 2

def g (k : ℕ) : ℚ[X] := (gInt k).map (Int.castRingHom ℚ)

def fam (k : ℕ) : ℚ[X] := (X-2)^5 - C ((param k:ℚ)^5)*X^4

theorem shape (k : ℕ) : g k = X^5 - C (param k : ℚ)*X^4 - 2 := by simp [g,gInt]

theorem gm (k : ℕ) : (gInt k).Monic := by unfold gInt; monicity!

theorem gd (k : ℕ) : (gInt k).natDegree = 5 := by unfold gInt; compute_degree!

theorem fm (k : ℕ) : (fam k).Monic := by unfold fam; monicity!

theorem fd (k : ℕ) : (fam k).natDegree = 5 := by unfold fam; compute_degree!

theorem girr (k : ℕ) : Irreducible (g k) := by
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (gm k).isPrimitive).mp
  let I := Ideal.span ({2} : Set ℤ)
  have hprime : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (by norm_num)
  have hdeg : (gInt k).degree = 5 := by rw [degree_eq_natDegree (gm k).ne_zero,gd]; rfl
  apply Polynomial.irreducible_of_eisenstein_criterion hprime
  · rw [(gm k).leadingCoeff]
    norm_num [I,Ideal.mem_span_singleton]
  · intro n hn
    rw [hdeg] at hn
    have h : n < 5 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    change 2 ∣ (X^5 - C (param k)*X^4 - C 2 : ℤ[X]).coeff n
    simp only [coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
    split_ifs <;> simp [param] <;> omega
  · rw [hdeg]; decide
  · norm_num [I,Ideal.span_singleton_pow,Ideal.mem_span_singleton,gInt,coeff_sub,coeff_C_mul,coeff_X_pow]
  · exact (gm k).isPrimitive

theorem radical_eq {k : ℕ} {y : ℂ} (hy : y ∈ (g k).aroots ℂ) :
    y^5 - 2 = (param k:ℂ) * y^4 := by
  have h := (mem_aroots.mp hy).2
  simp [shape,show aeval y (2 : ℚ[X]) = (2:ℂ) from aeval_natCast _ 2] at h
  linear_combination h

theorem recover {k : ℕ} {y : ℂ} (hy : y ∈ (g k).aroots ℂ) :
    y = (param k:ℂ)*y^5/(y^5-2) := by
  have h := radical_eq hy
  have ha : (param k:ℂ) ≠ 0 := by exact_mod_cast (show param k ≠ 0 by unfold param; positivity)
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at h
  apply (eq_div_iff (h.trans_ne (mul_ne_zero ha (pow_ne_zero _ hy0)))).mpr
  rw [h]
  ring

theorem froot {k : ℕ} {y : ℂ} (hy : y ∈ (g k).aroots ℂ) : aeval (y^5) (fam k) = 0 := by
  simp [fam,show aeval (y^5) (2 : ℚ[X]) = (2:ℂ) from aeval_natCast _ 2,radical_eq hy]
  ring

theorem roots_card (k : ℕ) : ((g k).aroots ℂ).card = 5 := by
  rw [aroots_def,← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map,g,(gm k).natDegree_map,gd]

set_option maxHeartbeats 800000 in
theorem firr (k : ℕ) : Irreducible (fam k) := by
  classical
  obtain ⟨y,hy⟩ : ∃ y : ℂ, y ∈ (g k).aroots ℂ := Multiset.card_pos_iff_exists_mem.mp (by rw [roots_card]; decide)
  have hm : (g k).Monic := (gm k).map _
  have hey := (mem_aroots.mp hy).2
  have hi : IsIntegral ℚ y := ⟨g k,hm,hey⟩
  have hx := hi.pow 5
  have he : ℚ⟮y^5⟯ = ℚ⟮y⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ y) _)
    · apply adjoin_simple_le_iff.mpr
      let K := ℚ⟮y^5⟯
      have hy' : y^5 ∈ K := mem_adjoin_simple_self ℚ (y^5)
      have hc : (param k:ℂ) ∈ K := K.intCast_mem _
      have hb : (2:ℂ) ∈ K := K.natCast_mem 2
      have hq := K.div_mem (K.mul_mem hc hy') (K.sub_mem hy' hb)
      exact (congrArg (fun z : ℂ => z ∈ K) (recover hy)).mpr hq
  have hd : (minpoly ℚ (y^5)).natDegree = 5 := by
    rw [← IntermediateField.adjoin.finrank hx,he,IntermediateField.adjoin.finrank hi,
      ← minpoly.eq_of_irreducible_of_monic (girr k) hey hm,g,(gm k).natDegree_map,gd]
  have hh : fam k = minpoly ℚ (y^5) := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx)
    (fm k) (minpoly.dvd _ _ (froot hy)) (by rw [hd,fd])
  rw [hh]
  exact minpoly.irreducible hx

theorem witnesses (k : ℕ) : HasRadicals (fam k) := by
  let Y := (g k).aroots ℂ
  have hm : ((g k).map (algebraMap ℚ ℂ)).Monic := ((gm k).map _).map _
  have hsum : Y.sum = (param k:ℂ) := by
    have h := (IsAlgClosed.splits ((g k).map (algebraMap ℚ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic hm
    have hd : ((g k).map (algebraMap ℚ ℂ)).natDegree = 5 := by rw [natDegree_map,g,(gm k).natDegree_map,gd]
    rw [nextCoeff_of_natDegree_pos (by omega),hd] at h
    simp [shape,coeff_sub,coeff_C_mul,coeff_X_pow,aroots_def,Y] at h ⊢
    linear_combination -h
  refine ⟨Y,roots_card k,Multiset.Nodup.map_on ?_ (nodup_roots ((girr k).separable.map)),?_,?_⟩
  · intro y hy z hz e
    calc y = (param k:ℂ)*y^5/(y^5-2) := recover hy
         _ = (param k:ℂ)*z^5/(z^5-2) := by rw [e]
         _ = z := (recover hz).symm
  · exact fun y hy => froot hy
  · refine ⟨X - C ((param k:ℚ)^5), (monic_X_sub_C _).ne_zero,by rw [natDegree_X_sub_C]; decide,?_⟩
    simp [hsum]

theorem injective_fam : Function.Injective fam := by
  intro k j h
  have he := congrArg (Polynomial.eval (2:ℚ)) h
  simp [fam] at he
  have he' : (param k:ℚ)^5 = (param j:ℚ)^5 := by linarith
  have he'' := (show Odd 5 by decide).pow_injective he'
  exact_mod_cast (show k = j by unfold param at he''; norm_cast at he''; omega)

end OMA.Quint

end

open Set Polynomial OMA.S_mo_193627 OMA.Quint in
theorem OMA.solution : type_of% @OMA.S_mo_193627.main := by
  apply (Set.infinite_range_of_injective injective_fam).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨fm k,fd k,firr k,witnesses k⟩
