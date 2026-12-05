import OMAStatements.S_mo_223061
import Mathlib
open Matrix Polynomial Set Topology Filter
open OMA.S_mo_223061
private def sh {R : Type*} [Ring R] (t : R) : M R := !![1,t;0,1]
private def off {R : Type*} [Ring R] : M R := !![0,1;0,0]
private def pt {E : Type*} [Field E] (w x : E) : M E := !![w,0;0,w+x]
private theorem pt_zero {E : Type*} [Field E] (w : E) : pt w 0 = w • (1 : M E) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pt, Matrix.one_apply]
private theorem sh_unit {R : Type*} [CommRing R] (t : R) : IsUnit (sh t) := by
  rw [Matrix.isUnit_iff_isUnit_det]; simp [sh, Matrix.det_fin_two]
private theorem pt_mem {k E : Type*} [Field k] [NormedField E] (ι : k[X] →+* E) (w : E)
    (hc : w • (1 : M E) ∈ domain ι) (t : k[X]) (ht : ι t ≠ 0) : pt w (ι t)⁻¹ ∈ domain ι := by
  rw [← pt_zero] at hc
  obtain ⟨δ,hδ,h⟩ := hc
  refine ⟨δ / ‖ι t‖, div_pos hδ (norm_pos_iff.mpr ht), ?_⟩
  intro p q hpq
  let p' : Fin 2 → k[X] := ![t * p 0, t * p 1 + q 1]
  let q' : Fin 2 → k[X] := fun i => t * q i
  have ht' : t ≠ 0 := fun he => ht (he ▸ map_zero ι)
  have hn : p' ≠ 0 ∨ q' ≠ 0 := by
    by_contra! he
    have hq : q = 0 := by
      funext i
      have hh := congrFun he.2 i
      exact (mul_eq_zero.mp hh).resolve_left ht'
    apply hpq.elim _ (fun hh => hh hq)
    intro hh; apply hh; funext i; fin_cases i
    · exact (mul_eq_zero.mp (congrFun he.1 0)).resolve_left ht'
    · have hz := congrFun he.1 1
      simpa [p',hq,ht'] using hz
  obtain ⟨i,hi⟩ := h p' q' hn
  have he : comb ι (pt w 0) p' q' i = ι t * comb ι (pt w (ι t)⁻¹) p q i := by
    fin_cases i <;> simp [comb,pt,p',q',Fin.sum_univ_two] <;> field_simp <;> ring
  rw [he,norm_mul,mul_comm] at hi
  exact ⟨i,(div_le_iff₀ (norm_pos_iff.mpr ht)).mpr hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_223061.main := by
  intro k E _ _ _ _ ι w hinj hnorm hw hw2 hc U hU
  have hx : ι X ≠ 0 := by intro h; norm_num [h] at hnorm
  have hlim : Tendsto (fun n : ℕ => (ι (X^n))⁻¹) atTop (𝓝 0) := by
    simp only [map_pow, ← inv_pow]
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    simpa using (inv_lt_one_of_one_lt₀ hnorm)
  have hcont : Continuous (pt w) := by
    apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [pt] <;> fun_prop
  have hl := (hcont.tendsto 0).comp hlim
  rw [pt_zero] at hl
  have hm : ∀ n : ℕ, pt w (ι (X^n))⁻¹ ∈ domain ι := fun n => pt_mem ι w hc _ (by simp [hx])
  have hl' : Tendsto (fun n : ℕ => pt w (ι (X^n))⁻¹) atTop (𝓝[domain ι] (w • (1 : M E))) := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hm⟩
  obtain ⟨n,hn⟩ := (hl'.eventually hU).exists
  let t : k[X] := X^n
  have ht : ι t ≠ 0 := by simp [t,hx]
  refine ⟨_,⟨hn,hm n⟩,sh t,0, -off,sh t,?_,?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fromBlocks_zero₁₂]; simp [sh,Matrix.det_fin_two]
  · have he : (sh t).map ι = sh (ι t) := by ext i j; fin_cases i <;> fin_cases j <;> simp [sh]
    simpa [he] using sh_unit (ι t)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,sh,off,pt,← show X^n = t from rfl] <;> field_simp <;> ring
  · intro he
    have hh := congrFun (congrFun he 0) 1
    simp [Matrix.mul_apply,Fin.sum_univ_two,sh,off,Matrix.one_apply,mul_comm] at hh
