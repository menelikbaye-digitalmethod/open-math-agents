import FormalConjectures.Wikipedia.WallSunSun
-- Credit: @thatoneguy006 (latest merged proof, PR #53888); earlier @rodolfoquint (PR #23333).
import Mathlib.FieldTheory.KummerExtension

-- Use cyclic Kummer theory at degree two instead of a basis discriminant.
open IntermediateField in
theorem OMA.solution : type_of% @NumberField.exists_quadraticAlgebra_of_isQuadraticExtension := by
  intro K _ _ _
  have hfr : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hK : (primitiveRoots (Module.finrank ℚ K) ℚ).Nonempty := by
    rw [hfr]
    exact ⟨-1,(mem_primitiveRoots (by decide)).2 (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨α,⟨r,hr⟩,htop⟩ := exists_root_adjoin_eq_top_of_isCyclic ℚ K hK
  rw [hfr] at hr
  change (r:K)=α^2 at hr
  have hα : α ∉ (algebraMap ℚ K).range := fun h => by
    have e := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr h)
    rw [htop] at e
    have e' := congrArg (fun S : IntermediateField ℚ K => Module.finrank ℚ S) e
    simp [hfr] at e'
  set N : ℤ := r.num * r.den
  set δ : K := (r.den : K) * α
  have hden : (r.den : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hδsq : δ ^ 2 = (N : K) := by
    dsimp [δ]
    rw [mul_pow, ← hr, Rat.cast_def]
    push_cast [N]; field_simp
  have hδ : δ ∉ (algebraMap ℚ K).range := fun ⟨q, hq⟩ => hα ⟨q / r.den, by
    rw [map_div₀, hq, map_natCast]; dsimp [δ]; field_simp⟩
  have hN0 : N ≠ 0 := fun h0 => hδ ⟨0, by
    rw [map_zero]; exact ((pow_eq_zero_iff (n := 2) (by norm_num)).mp (by rw [hδsq, h0, Int.cast_zero])).symm⟩
  obtain ⟨m, s, hms, hsqf⟩ := Nat.sq_mul_squarefree N.natAbs
  have hs0 : s ≠ 0 := fun h => hN0 (Int.natAbs_eq_zero.mp (by simpa [h] using hms.symm))
  have hsK : (s : K) ≠ 0 := by exact_mod_cast hs0
  set d : ℤ := N.sign * m
  have hdsq : Squarefree d := by
    rw [← Int.squarefree_natAbs, show d = N.sign * m from rfl, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hN0, one_mul, Int.natAbs_natCast]
    exact hsqf
  set γ : K := δ / s
  have hγsq : γ * γ = (d : K) := by
    have hNd : N = (s : ℤ) ^ 2 * d := by
      dsimp only [d]
      conv_lhs => rw [← Int.sign_mul_natAbs N, ← hms]
      push_cast; ring
    rw [← pow_two]
    dsimp [γ]
    rw [div_pow,hδsq,hNd]
    push_cast; field_simp
  have hγ : γ ∉ (algebraMap ℚ K).range := fun ⟨q, hq⟩ => hδ ⟨q * s, by
    rw [map_mul, hq, map_natCast]; dsimp [γ]; field_simp⟩
  have hroot (q : ℚ) : q^2 ≠ (d:ℚ) + 0*q := by
    intro hq
    have h : γ*γ = (algebraMap ℚ K q)^2 := by
      rw [hγsq, ← map_pow, hq]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [pow_two] using h : γ^2 = (algebraMap ℚ K q)^2) with e | e
    · exact hγ ⟨q,e.symm⟩
    · exact hγ ⟨-q,by rw [map_neg, e]⟩
  letI : Fact (∀ q : ℚ, q^2 ≠ (d:ℚ)+0*q) := ⟨hroot⟩
  have hd1 : d ≠ 1 := fun h => hroot 1 (by simp [h])
  let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨γ, by rw [hγsq, zero_smul, add_zero, Algebra.smul_def, mul_one]; simp⟩
  exact ⟨d, hd1, hdsq, ⟨(AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [QuadraticAlgebra.finrank_eq_two, hfr])).mp f.injective⟩).symm.toRingEquiv⟩⟩
