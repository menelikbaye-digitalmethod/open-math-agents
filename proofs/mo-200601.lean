import OMAStatements.S_mo_200601

namespace QuasiFiniteFiber

open Polynomial Set

lemma comap_injective_at_maximals {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]
    {P Q : Ideal B} [P.IsMaximal] [Q.IsMaximal]
    (h : P.comap (integralClosure A B).val.toRingHom =
        Q.comap (integralClosure A B).val.toRingHom) : P = Q := by
  let _ : Algebra.QuasiFiniteAt A P :=
    Algebra.QuasiFinite.of_isLocalization (R := A) P.primeCompl
  obtain ⟨r, hr, hrint, hclear⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := A) P)
  have hr' : r ∉ Q := by
    intro hq
    let r' : integralClosure A B := ⟨r, hrint⟩
    have : r' ∈ Q.comap (integralClosure A B).val.toRingHom := hq
    rw [← h] at this
    exact hr this
  apply (inferInstance : P.IsMaximal).eq_of_le (inferInstance : Q.IsPrime).ne_top
  intro x hx
  obtain ⟨m, hm⟩ := hclear x
  let y : integralClosure A B := ⟨r ^ m * x, hm⟩
  have hy : y ∈ P.comap (integralClosure A B).val.toRingHom := P.mul_mem_left _ hx
  rw [h] at hy
  exact ((inferInstance : Q.IsPrime).mem_or_mem (show r ^ m * x ∈ Q from hy)).resolve_left
    (fun hy' => hr' ((inferInstance : Q.IsPrime).mem_of_pow_mem _ hy'))

set_option maxHeartbeats 800000 in
theorem solve : type_of% @OMA.S_mo_200601.main := by
  classical
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  let _ : Algebra.QuasiFinite A L :=
    Algebra.QuasiFinite.of_isLocalization (R := A) (nonZeroDivisors B)
  let _ : Algebra.QuasiFinite K L := Algebra.QuasiFinite.of_restrictScalars A K L
  let _ : FiniteDimensional K L := Module.Finite.of_quasiFinite
  let I := {q : Ideal B // q.IsMaximal ∧ q.comap (algebraMap A B) = p}
  let _ : p.IsMaximal := hp
  have hfinite : {q : Ideal B | q.IsMaximal ∧ q.comap (algebraMap A B) = p}.Finite :=
    (Algebra.QuasiFinite.finite_primesOver (S := B) p).subset
      (fun q hq => ⟨hq.1.isPrime, ⟨hq.2.symm⟩⟩)
  let _ : Finite I := hfinite.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let C := ↥(integralClosure A B)
  let incl : C →+* B := (integralClosure A B).val.toRingHom
  let Q (i : I) : Ideal C := i.1.comap incl
  have hQ (i : I) : (Q i).comap (algebraMap A C) = p := by
    rw [Ideal.comap_comap]
    exact i.2.2
  have Qi (i : I) : (Q i).IsPrime :=
    let _ : i.1.IsMaximal := i.2.1
    Ideal.IsPrime.comap incl
  have Qm (i : I) : (Q i).IsMaximal :=
    let _ := Qi i
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (hQ i ▸ hp)
  have Qinj : Function.Injective Q := by
    intro i j h
    let _ : i.1.IsMaximal := i.2.1
    let _ : j.1.IsMaximal := j.2.1
    exact Subtype.ext (comap_injective_at_maximals h)
  let t (i : I) : k := Infinite.natEmbedding k (Fintype.equivFin I i).val
  have ht : Function.Injective t :=
    (Infinite.natEmbedding k).injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)
  let a (i : I) : A := algebraMap k A (t i)
  obtain ⟨c, hc⟩ := Ideal.pi_quotient_surjective (I := Q)
    (fun i j hij =>
      let _ := Qm i
      let _ := Qm j
      Ideal.isCoprime_of_isMaximal (fun h => hij (Qinj h)))
    (fun i => Ideal.Quotient.mk (Q i) (algebraMap A C (a i)))
  have hcInt : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  let f := minpoly A c
  have hm : f.Monic := minpoly.monic hcInt
  let fbar := f.map (Ideal.Quotient.mk p)
  have hmonic : fbar.Monic := hm.map _
  have hroots (i : I) : Ideal.Quotient.mk p (a i) ∈ fbar.roots.toFinset := by
    let _ := Qm i
    let res := Ideal.Quotient.mk (Q i)
    have hc' : res c = res (algebraMap A C (a i)) := hc i
    have hzero : f.eval₂ (algebraMap A C) c = 0 := minpoly.aeval A c
    have hvanish : f.eval (a i) ∈ p := by
      rw [← hQ i]
      change algebraMap A C (f.eval (a i)) ∈ Q i
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change res (algebraMap A C (f.eval (a i))) = 0
      rw [← Polynomial.eval₂_hom, Polynomial.hom_eval₂, ← hc',
        ← Polynomial.hom_eval₂, hzero, map_zero]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def]
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hvanish
  have hinj : Function.Injective (fun i => Ideal.Quotient.mk p (a i)) :=
    (show Function.Injective ((Ideal.Quotient.mk p).comp (algebraMap k A)) from
      RingHom.injective _).comp ht
  have hcard : Fintype.card I ≤ fbar.natDegree := by
    let g (i : I) : fbar.roots.toFinset := ⟨Ideal.Quotient.mk p (a i), hroots i⟩
    have hsize : Fintype.card I ≤ fbar.roots.toFinset.card := by
      simpa only [Fintype.card_coe] using
        Fintype.card_le_of_injective g (fun _ _ h => hinj (congrArg Subtype.val h))
    exact hsize.trans (fbar.roots.toFinset_card_le.trans fbar.card_roots')
  have hcB : IsIntegral A (incl c) := c.2
  have hfB : minpoly A (incl c) = f :=
    minpoly.algebraMap_eq (show Function.Injective (algebraMap C B) from Subtype.val_injective) c
  have hdeg : f.natDegree ≤ Module.finrank K L := by
    have hfield := minpoly.isIntegrallyClosed_eq_field_fractions K L hcB
    rw [hfB] at hfield
    rw [← hm.natDegree_map (algebraMap A K), ← hfield]
    exact minpoly.natDegree_le _
  change ENat.card I ≤ _
  rw [ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast]
  exact (hcard.trans (hm.natDegree_map _).le).trans hdeg

end QuasiFiniteFiber

theorem OMA.solution : type_of% @OMA.S_mo_200601.main := by
  exact QuasiFiniteFiber.solve
