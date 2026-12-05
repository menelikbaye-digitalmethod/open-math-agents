import OMAStatements.S_mo_416711

open OMA.S_mo_416711
open IsDedekindDomain WithZero
open scoped WithZero Polynomial RestrictedProduct

namespace OMA.P_mo_416711

noncomputable section

/-- Every discrete quotient of a compact component group is finite. -/
private lemma pow_mem_open {C : Type} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    (hc : CompactSpace (C ⧸ Subgroup.connectedComponentOfOne C))
    (V : Subgroup C) (hV : IsOpen (V : Set C)) (x : C) :
    ∃ n : ℕ, 0 < n ∧ x ^ n ∈ V := by
  let N := Subgroup.connectedComponentOfOne C
  have hle : N ≤ V := (show IsClopen (V : Set C) from
    ⟨V.isClosed_of_isOpen hV, hV⟩).connectedComponent_subset V.one_mem
  let f := QuotientGroup.map N V (MonoidHom.id C) hle
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (QuotientGroup.continuous_mk (N := V))
  have hs : Function.Surjective f := QuotientGroup.map_surjective_of_surjective N V
    (MonoidHom.id C) (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk (s := V))) hle
  let : CompactSpace (C ⧸ V) := hs.compactSpace hf
  let : DiscreteTopology (C ⧸ V) := QuotientGroup.discreteTopology hV
  let : Finite (C ⧸ V) := finite_of_compact_of_discrete
  obtain ⟨n, hn, heq⟩ := (isOfFinOrder_of_finite (QuotientGroup.mk' V x)).exists_pow_eq_one
  exact ⟨n, hn, (QuotientGroup.eq_one_iff _).mp ((map_pow _ _ _).trans heq)⟩

private abbrev F := ZMod 2
private abbrev K := RatFunc F

private def infinity : Place K := by
  classical
  refine ⟨RatFunc.inftyValuation F, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  · exact ⟨RatFunc.X ^ log y, (RatFunc.inftyValuation.X_zpow F _).trans (exp_log hy)⟩

private lemma finite_ne_infinity (p : HeightOneSpectrum (Polynomial F)) :
    (⟨p.valuation K, p.valuation_surjective K⟩ : Place K) ≠ infinity := by
  classical
  intro h
  have he := congrArg (fun v : Place K => v.val RatFunc.X) h
  change p.valuation K RatFunc.X = RatFunc.inftyValuation F RatFunc.X at he
  have hle := p.valuation_le_one (K := K) Polynomial.X
  change p.valuation K (algebraMap (Polynomial F) K Polynomial.X) ≤ 1 at hle
  rw [RatFunc.algebraMap_X] at hle
  rw [he, RatFunc.inftyValuation.X, ← exp_zero (M := ℤ), exp_le_exp] at hle
  omega

private abbrev coordinate (x : Ideles K) (v : Place K) : v.val.Completionˣ := x.1 v

private def integralUnits : Subgroup (Ideles K) where
  carrier := {x | ∀ v, coordinate x v ∈ localUnits v}
  one_mem' _ := (localUnits _).one_mem
  mul_mem' ha hb v := (localUnits v).mul_mem (ha v) (hb v)
  inv_mem' ha v := (localUnits v).inv_mem (ha v)

private lemma integralUnits_open : IsOpen (integralUnits : Set (Ideles K)) :=
  RestrictedProduct.isOpen_forall_mem (Fact.out : ∀ v : Place K, IsOpen (localUnits v : Set v.val.Completionˣ))

private lemma localMap_valuation (v : Place K) (a : Kˣ) :
    Valued.v (localMap v a).val = v.val a.val := by
  exact Valued.valuedCompletion_apply (WithVal.toVal v.val a.val)

private lemma not_compact :
    ¬ CompactSpace ((Ideles K ⧸ principal K) ⧸
      Subgroup.connectedComponentOfOne (Ideles K ⧸ principal K)) := by
  classical
  intro hc
  let q := QuotientGroup.mk' (principal K)
  let V := integralUnits.map q
  have hV : IsOpen (V : Set (Ideles K ⧸ principal K)) :=
    QuotientGroup.isOpenMap_coe (N := principal K) _ integralUnits_open
  -- Use the idèle equal to 1/t at infinity and one at every other place.
  let t : Kˣ := Units.mk0 (RatFunc.X : K) RatFunc.X_ne_zero
  let z : Ideles K := RestrictedProduct.mulSingle localUnits infinity (localMap infinity t⁻¹)
  obtain ⟨n, hn, hz⟩ := pow_mem_open hc V hV (q z)
  rw [← map_pow] at hz
  obtain ⟨u, hu, heq⟩ := hz
  have hp : z ^ n / u ∈ principal K := QuotientGroup.eq_iff_div_mem.mp heq.symm
  obtain ⟨a, ha⟩ := hp
  have hval (v : Place K) : v.val a.val = Valued.v (coordinate z v).val ^ n := by
    have he : localMap v a = coordinate z v ^ n / coordinate u v := congrFun ha v
    have hmul : localMap v a * coordinate u v = coordinate z v ^ n := by
      rw [he, div_mul_cancel]
    have he' := congrArg (fun b : v.val.Completionˣ => Valued.v b.val) hmul
    have hu' : Valued.v (coordinate u v).val = (1 : ℤᵐ⁰) := hu v
    simpa only [Units.val_mul, map_mul, localMap_valuation, hu', mul_one, Units.val_pow_eq_pow_val,
      map_pow] using he'
  have ha_int (p : HeightOneSpectrum (Polynomial F)) : p.valuation K a.val ≤ 1 := by
    let v : Place K := ⟨p.valuation K, p.valuation_surjective K⟩
    have hone : coordinate z v = 1 := RestrictedProduct.mulSingle_eq_of_ne localUnits _ (finite_ne_infinity p)
    simpa only [hone, Units.val_one, map_one, one_pow] using (hval v).le
  -- The resulting principal element is integral at every finite place, hence a polynomial.
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K a.val ha_int
  have hb0 : b ≠ 0 := fun h => a.ne_zero (by simpa [h] using hb.symm)
  have hge : 1 ≤ infinity.val a.val := by
    change 1 ≤ RatFunc.inftyValuationDef F a.val
    rw [← hb, RatFunc.inftyValuation.polynomial F hb0, ← exp_zero (M := ℤ), exp_le_exp]
    exact_mod_cast Nat.zero_le b.natDegree
  -- A nonzero polynomial has valuation at least one at infinity, but (1/t)^n has less.
  have hinf : coordinate z infinity = localMap infinity t⁻¹ :=
    RestrictedProduct.mulSingle_eq_same ..
  have hlt : infinity.val (↑t⁻¹ : K) < 1 := by
    change RatFunc.inftyValuation F (↑t⁻¹ : K) < 1
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    change (RatFunc.inftyValuation F RatFunc.X)⁻¹ < 1
    rw [RatFunc.inftyValuation.X, ← exp_neg, ← exp_zero (M := ℤ), exp_lt_exp]
    decide
  rw [hval infinity, hinf, localMap_valuation] at hge
  exact (not_lt_of_ge hge) (pow_lt_one₀ zero_le hlt hn.ne')

end

end OMA.P_mo_416711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416711.main) := by
  intro h
  exact OMA.P_mo_416711.not_compact (h.2 (ZMod 2) (RatFunc (ZMod 2))).1
