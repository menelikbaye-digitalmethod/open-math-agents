import OMAStatements.S_mo_275945
import Mathlib

open MvPolynomial OMA.S_mo_275945

namespace OMA_mo_275945

theorem irr : Irreducible (X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℚ) := by
  have h : (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)) (X 0 ^ 2 + 1) = Polynomial.X ^ 2 + Polynomial.C 1 := by
    simp
  rw [← MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)), h]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_add_C]; simp
  · intro x hx
    simp at hx
    nlinarith [sq_nonneg x]

noncomputable def sEmb : Fin 2 ↪ (Fin 1 →₀ ℕ) :=
  ⟨![Finsupp.single 0 2, 0], by
    intro i j hij
    have h2 : (Finsupp.single (0 : Fin 1) 2 : Fin 1 →₀ ℕ) ≠ 0 := by simp
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

theorem heq {K : Type} [Field K] (c : Fin 2 → K) :
    equation sEmb c = C (c 0) * X 0 ^ 2 + C (c 1) := by
  have h0 : sEmb 0 = Finsupp.single 0 2 := rfl
  have h1 : sEmb 1 = 0 := rfl
  rw [equation, Fin.sum_univ_two, h0, h1]
  simp [monomial_eq]

theorem notirr {K : Type} [Field K] (τ : K) (hτ : τ + τ ≠ 0) (F : MvPolynomial (Fin 1) K)
    (hF : F = X 0 ^ 2 - C (τ ^ 2)) :
    ¬ IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin 1) K ⧸ Ideal.span {F})) := by
  subst hF
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  intro hP
  set I := Ideal.span {(X 0 ^ 2 - C (τ ^ 2) : MvPolynomial (Fin 1) K)} with hI
  have key : ∀ a : K, a ^ 2 = τ ^ 2 → ∀ q, Ideal.Quotient.mk I q ∈ nilradical _ →
      eval (fun _ => a) q = 0 := by
    intro a ha q hq
    let φ : MvPolynomial (Fin 1) K ⧸ I →+* K := Ideal.Quotient.lift I (eval fun _ => a) (by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      simp [ha])
    have := (mem_nilradical.mp hq).map φ
    simpa [φ] using this.eq_zero
  have e : (X 0 - C τ) * (X 0 + C τ) = (X 0 ^ 2 - C (τ ^ 2) : MvPolynomial (Fin 1) K) := by
    rw [map_pow]; ring
  have hprod : Ideal.Quotient.mk I (X 0 - C τ) * Ideal.Quotient.mk I (X 0 + C τ) ∈
      nilradical _ := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [e]; exact Ideal.mem_span_singleton_self _)]
    exact zero_mem _
  rcases hP.mem_or_mem hprod with h | h
  · have := key (-τ) (by ring) _ h
    apply hτ
    simp at this
    linear_combination -this
  · have := key τ rfl _ h
    apply hτ
    simpa using this

theorem fc (c : Fin 2 → ℚ) (i : Fin 2) :
    fiberCoeff (parameterPoint c) i = algebraMap ℚ _ (c i) := by
  unfold fiberCoeff
  have e1 : algebraMap ℚ (parameterPoint c).asIdeal.ResidueField (c i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (C (c i)) := by
    rw [← RingHom.comp_apply]
    congr 1
  rw [e1, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  try simp [parameterPoint]

theorem dom : IsDomain (hypersurfaceRing (equation sEmb (![1, 1] : Fin 2 → ℚ))) := by
  have e : equation sEmb (![1, 1] : Fin 2 → ℚ) = X 0 ^ 2 + 1 := by
    rw [heq]; simp
  show IsDomain (MvPolynomial (Fin 1) ℚ ⧸ Ideal.span {equation sEmb (![1, 1] : Fin 2 → ℚ)})
  rw [Ideal.Quotient.isDomain_iff_prime, e, Ideal.span_singleton_prime irr.ne_zero]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp irr

theorem exists_t (f : MvPolynomial (Fin 2) ℚ) (hf : eval ![1, 1] f ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ eval ![1, -t ^ 2] f ≠ 0 := by
  let g : Polynomial ℚ := eval₂ Polynomial.C (![Polynomial.C 1, Polynomial.X]) f
  have hg : ∀ b : ℚ, g.eval b = eval ![1, b] f := by
    intro b
    simp only [g, polynomial_eval_eval₂]
    show _ = eval₂ (RingHom.id ℚ) _ f
    congr 1
    · ext; simp
    · funext i; fin_cases i <;> simp
  have g0 : g ≠ 0 := by
    intro h0; apply hf; rw [← hg, h0]; simp
  by_contra hne
  push Not at hne
  apply g0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -((n : ℚ) + 1) ^ 2)
  · intro a b hab
    have h1 : ((a : ℚ) + 1) ^ 2 = ((b : ℚ) + 1) ^ 2 := by simp only at hab; linarith
    have h2 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
    exact_mod_cast add_right_cancel h2
  · intro n
    show g.eval _ = 0
    rw [hg]
    exact hne _ (by positivity)

end OMA_mo_275945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275945.main) := by
  intro h
  obtain ⟨U, hU, hc0, hfib⟩ := h ℚ 1 2 OMA_mo_275945.sEmb ![1, 1]
    (by intro i; fin_cases i <;> simp) OMA_mo_275945.dom
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hc0 hU
  have hf : eval ![1, 1] f ≠ 0 := by
    simpa [parameterPoint, PrimeSpectrum.mem_basicOpen] using hpf
  obtain ⟨t, ht, hft⟩ := OMA_mo_275945.exists_t f hf
  have hpU : parameterPoint (![1, -t ^ 2] : Fin 2 → ℚ) ∈ U := by
    apply hfU
    simpa [parameterPoint, PrimeSpectrum.mem_basicOpen] using hft
  have hirr := hfib _ hpU (by
    intro i
    rw [OMA_mo_275945.fc]
    fin_cases i <;> exact (map_ne_zero _).mpr (by simp [ht]))
  set K := (parameterPoint (![1, -t ^ 2] : Fin 2 → ℚ)).asIdeal.ResidueField
  refine OMA_mo_275945.notirr (algebraMap ℚ K t) ?_ _ ?_ hirr
  · rw [← map_add]
    exact (map_ne_zero _).mpr (by intro h2; apply ht; linarith)
  · rw [OMA_mo_275945.heq, OMA_mo_275945.fc, OMA_mo_275945.fc]
    simp [map_neg, map_pow, sub_eq_add_neg]

