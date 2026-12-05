import OMAStatements.S_mo_242502

open MvPolynomial RingTheory.Sequence

namespace OMA.S_mo_242502

private theorem vars_eq_ker (σ k : Type*) [Field k] :
    idealOfVars σ k = RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) := by
  ext p
  have h := mem_pow_idealOfVars_iff' 1 p
  rw [pow_one] at h
  rw [h, RingHom.mem_ker, constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]

private theorem greatest_zero_iff {A : Type*} [CommRing A] [Nontrivial A]
    (J : Ideal A) (hJ : J ≠ ⊤) :
    IsGreatest {d : ℕ | ∃ xs : List A, xs.length = d ∧ (∀ x ∈ xs, x ∈ J) ∧
      RingTheory.Sequence.IsRegular A xs} 0 ↔ ∀ x ∈ J, ¬ IsSMulRegular A x := by
  constructor
  · intro h x hx hreg
    have hs : RingTheory.Sequence.IsRegular A [x] := by
      refine ⟨(isWeaklyRegular_singleton_iff A x).2 hreg, ?_⟩
      rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
      intro heq
      exact hJ (top_unique (heq.trans_le ((Ideal.span_singleton_le_iff_mem J).2 hx)))
    have : 1 ≤ 0 := h.2 ⟨[x], rfl, by simpa using hx, hs⟩
    omega
  · intro h
    refine ⟨⟨[], rfl, by simp, IsRegular.nil A A⟩, ?_⟩
    rintro d ⟨xs, rfl, hmem, hreg⟩
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      exact (h x (hmem x List.mem_cons_self) ((isRegular_cons_iff A x xs).1 hreg).1).elim

private theorem result : type_of% @OMA.S_mo_242502.main := by
  intro k _ n I hI R m Q
  by_cases ht : I = ⊤
  · have : Subsingleton Q := Ideal.Quotient.subsingleton_iff.mpr ht
    constructor
    · rintro ⟨⟨xs, _, _, hreg⟩, _⟩
      exact (hreg.top_ne_smul (Subsingleton.elim _ _)).elim
    · exact fun h => (not_isAssociatedPrime_of_subsingleton h).elim
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr ht
  have hm : m.IsMaximal := by
    dsimp only [m]
    rw [vars_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, constantCoeff_C _ a⟩
  have hle : I ≤ m := by
    intro p hp
    have hc := hI p hp 0
    rw [homogeneousComponent_zero] at hc
    change p ∈ idealOfVars (Fin n) k
    rw [vars_eq_ker, RingHom.mem_ker, constantCoeff_eq]
    by_contra hn
    exact ht (I.eq_top_of_isUnit_mem hc ((isUnit_iff_ne_zero.mpr hn).map C))
  have hmap : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact hle)
  have avoid := Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (M := m)
    (associatedPrimes.finite R Q) m m (fun _ h _ _ => h.isPrime) hm.ne_top hm.ne_top
  rw [biUnion_associatedPrimes_eq_compl_regular R Q] at avoid
  rw [greatest_zero_iff _ hmap.ne_top, ← avoid]
  constructor
  · intro h r hr hreg
    exact h _ (Ideal.mem_map_of_mem _ hr) ((isSMulRegular_algebraMap_iff Q).2 hreg)
  · intro h x hx hreg
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    exact h hr ((isSMulRegular_algebraMap_iff Q).1 hreg)

end OMA.S_mo_242502

theorem OMA.solution : type_of% @OMA.S_mo_242502.main := OMA.S_mo_242502.result
