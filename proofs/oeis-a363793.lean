import OMAStatements.S_oeis_a363793

/-!
# Twenty-six rational elliptic curves with good reduction outside {61263451}

Brumer and Silverman exhibited 13 elliptic curves of discriminant −61263451.
Their quadratic twists by −61263451 give another 13 classes. Here both sets of
integral equations are checked directly. The exact constant 24 in OEIS A363793
fails; von Känel and Matschke allow an additional absolute constant in §4.2.5.

Source: https://doi.org/10.1007/BF02567942 (p. 98).
Credit: @l0rinc
-/

namespace A363793Proof

open WeierstrassCurve
open IsDedekindDomain.HeightOneSpectrum

private theorem good_minimal_of_integral_unit
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (E : WeierstrassCurve K) [IsIntegral R E]
    (hval : valuation K (IsDiscreteValuationRing.maximalIdeal R) E.Δ = 1) :
    (E.minimal R).HasGoodReduction R := by
  let C := (E.exists_isMinimal R).choose
  have he : C⁻¹ • (E.minimal R) = E := by simp [C, minimal]
  have hi : IsIntegral R (C⁻¹ • E.minimal R) := by rw [he]; infer_instance
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)
  have hle : valuation_Δ_aux R (C⁻¹ • E.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • E.minimal R) :=
    le_of_not_gt fun h => (hm.not_prop_of_gt h) hi
  rw [he, one_smul] at hle
  have hle' : (valuation_Δ_aux R E).val ≤ (valuation_Δ_aux R (E.minimal R)).val := hle
  rw [valuation_Δ_aux_eq_of_isIntegral, hval] at hle'
  refine ⟨?_⟩
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  exact le_antisymm (valuation_Δ_aux R _).property hle'

theorem goodAway_of_discriminant (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p.Prime)
    (hd : ∃ k : ℕ, W.Δ = -(p:ℤ)^k) : OMA.S_oeis_a363793.goodAway p (W.baseChange ℚ) := by
  obtain ⟨k,hk⟩ := hd
  intro q hq hne
  let E := (W.baseChange ℚ).baseChange ℚ_[q]
  have he : E = (W.baseChange ℤ_[q]).baseChange ℚ_[q] := by
    unfold E baseChange
    rw [map_map, map_map]
    congr 1
  let : IsIntegral ℤ_[q] E := ⟨W.baseChange ℤ_[q], he⟩
  change (E.minimal ℤ_[q]).HasGoodReduction ℤ_[q]
  apply good_minimal_of_integral_unit
  rw [he, baseChange, map_Δ, valuation_eq_one_iff_notMem]
  change _ ∉ IsLocalRing.maximalIdeal ℤ_[q]
  apply IsLocalRing.notMem_maximalIdeal.mpr
  rw [baseChange, map_Δ, hk, map_neg, map_pow, map_natCast]
  exact ((PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes hq.out hp).mpr hne))).pow k).neg

open OMA.S_oeis_a363793

/-- The rational expression for j, together with the sign of c₆, is invariant under
rational changes of Weierstrass variables. This expression also makes sense at Δ=0. -/
theorem invariants_smul (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    ((C • E).c₄ ^ 3 / (C • E).Δ, decide (0 < (C • E).c₆)) =
      (E.c₄ ^ 3 / E.Δ, decide (0 < E.c₆)) := by
  have hu : (↑C.u⁻¹ : ℚ) ≠ 0 := Units.ne_zero _
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [variableChange_c₄, variableChange_Δ, mul_pow, ← pow_mul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hu)
  · dsimp only
    simp only [variableChange_c₆, mul_pos_iff_of_pos_left (Even.pow_pos (by decide : Even 6) hu)]

/-- Count a finite list of integral equations using their rational invariants to separate
isomorphism classes and the discriminants to certify good reduction away from p. -/
theorem count_models (p : ℕ) (A : List (WeierstrassCurve ℤ))
    (hell : ∀ W ∈ A, (W.baseChange ℚ).IsElliptic ∧ goodAway p (W.baseChange ℚ))
    (hsep : (A.map (fun W => (((W.baseChange ℚ).c₄ ^ 3 / (W.baseChange ℚ).Δ),
      decide (0 < (W.baseChange ℚ).c₆)))).Nodup) :
    (A.length : ℕ∞) ≤ (classesGoodAway p).encard := by
  let rel := MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ)
  let f : WeierstrassCurve ℤ → Quotient rel := fun W => Quotient.mk rel (W.baseChange ℚ)
  let inv : Quotient rel → ℚ × Bool := Quotient.lift (fun E : WeierstrassCurve ℚ =>
    (E.c₄^3/E.Δ, decide (0<E.c₆))) (by
      intro X Y h
      obtain ⟨C, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact invariants_smul C Y)
  classical
  have hn : (A.map f).Nodup := by
    apply List.Nodup.of_map inv
    simpa only [List.map_map, inv, f, Function.comp_def, Quotient.lift_mk] using hsep
  have hs : ((A.map f).toFinset : Set (Quotient rel)) ⊆ classesGoodAway p := by
    intro x hx
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨W.baseChange ℚ, hell W hW, rfl⟩
  simpa only [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hn,
    List.length_map] using Set.encard_mono hs

/-- The first model of each pair is from Brumer–Silverman, Manuscripta Math. 91
(1996), p. 98, DOI 10.1007/BF02567942. The second model is its −61263451 twist.
The computations below check the actual equations and distinguish all 26 classes. -/
theorem lower_bound :
    26 ≤ (classesGoodAway 61263451).encard := by
  let A : List (WeierstrassCurve ℤ) :=
    [⟨0, -1, 1, -5030, 139000⟩,
     ⟨0, 1, 1, -18879899525142696830, -31575429360858613033348312713⟩,
     ⟨1, 1, 0, 76, 311⟩,
     ⟨1, 0, 0, 283289195462494163, -64261670721056236107407556⟩,
     ⟨0, 0, 1, -527, -4672⟩,
     ⟨0, 0, 1, -1977941895782294327, 1074197075816748636450179159⟩,
     ⟨0, 1, 1, 50, 368⟩,
     ⟨0, -1, 1, 186409451278660250, -80858213520976549766504881⟩,
     ⟨1, 1, 1, 38, -350⟩,
     ⟨1, 0, 1, 142543804396391625, 84074903042840809759879817⟩,
     ⟨0, 1, 1, 11, -373⟩,
     ⟨0, -1, 1, 40034244569913611, 86534192199050377612512860⟩,
     ⟨1, -1, 1, -79, 482⟩,
     ⟨1, -1, 0, -295330745587038491, -106366319515422745623976732⟩,
     ⟨0, 1, 1, -2412, -46410⟩,
     ⟨0, -1, 1, -9053994623514525012, 10486323911676620763237127897⟩,
     ⟨0, 0, 1, -284, 1880⟩,
     ⟨0, 0, 1, -1065911761673949884, -432334575224368089834740593⟩,
     ⟨1, -1, 1, -1379374, 623894464⟩,
     ⟨1, -1, 0, -5177079708626117690786, -143375647098186349672438702703829⟩,
     ⟨0, 0, 1, -8744, 314712⟩,
     ⟨0, 0, 1, -32818071986186682344, -72363242612235147655946464625⟩,
     ⟨1, -1, 1, -86236, -9725614⟩,
     ⟨1, -1, 0, -323660681627778940448, 2241212471815216116516359486855⟩,
     ⟨1, 0, 0, -68056872, -216106329941⟩,
     ⟨1, 1, 0, -255431761794876788819284, 49689023487958954598806788784102191⟩]
  have hd : A.all (fun W => decide (W.Δ = -61263451 ∨ W.Δ = -(61263451:ℤ)^7)) = true := by
    decide +kernel
  have hsep : (A.map (fun W => (((W.baseChange ℚ).c₄^3 / (W.baseChange ℚ).Δ),
      decide (0 < (W.baseChange ℚ).c₆)))).Nodup := by decide +kernel
  have hp : Nat.Prime 61263451 := by norm_num
  apply count_models 61263451 A _ hsep
  intro W hW
  have h := of_decide_eq_true (List.all_eq_true.mp hd W hW)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, W.Δ = -(61263451:ℤ)^k := by
    rcases h with h | h
    · exact ⟨1, by simpa only [pow_one] using h⟩
    · exact ⟨7, h⟩
  refine ⟨?_, goodAway_of_discriminant W _ hp ⟨k, hk⟩⟩
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hk]
  simp

end A363793Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363793.main) := by
  intro h
  have hbad := A363793Proof.lower_bound.trans (h 61263451 (by norm_num))
  exact (by decide : ¬ (26 : ℕ∞) ≤ 24) hbad
