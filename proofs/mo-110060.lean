import OMAStatements.S_mo_110060
import Mathlib

namespace OMA.P_mo_110060

open MvPolynomial

variable {k : Type*} [Field k] {r t : ℕ}

/-- Every monomial of large degree lies in the ideal. -/
lemma monomial_mem (I : Ideal (MvPolynomial (Fin r) k)) (N : ℕ)
    (hN : ∀ i, (X i : MvPolynomial (Fin r) k) ^ N ∈ I) (s : Fin r →₀ ℕ)
    (hs : r * N < s.degree) : monomial s (1 : k) ∈ I := by
  by_contra hcon
  have hlt : ∀ i, s i < N := by
    intro i
    by_contra hi
    push Not at hi
    apply hcon
    have : monomial s (1 : k) = X i ^ N * monomial (s - Finsupp.single i N) 1 := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le]
      exact Finsupp.single_le_iff.mpr hi
    rw [this]
    exact I.mul_mem_right _ (hN i)
  have : s.degree ≤ r * N := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, s i ≤ ∑ _i : Fin r, N := Finset.sum_le_sum fun i _ => (hlt i).le
      _ = r * N := by simp
  omega

lemma homog_mem_of_large (I : Ideal (MvPolynomial (Fin r) k)) (N : ℕ)
    (hN : ∀ i, (X i : MvPolynomial (Fin r) k) ^ N ∈ I) (n : ℕ) (hn : r * N < n)
    (f : MvPolynomial (Fin r) k) (hf : f.IsHomogeneous n) : f ∈ I := by
  rw [as_sum f]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hdeg : s.degree = n := by
    have := hf (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [← mul_one (coeff s f), ← C_mul_monomial]
  exact I.mul_mem_left _ (monomial_mem I N hN s (hdeg ▸ hn))


lemma homog_in_span (N : ℕ) (p : Fin t → MvPolynomial (Fin r) k)
    (hhom : ∀ i, ∃ n, (p i).IsHomogeneous n)
    (hconst : ∀ i, constantCoeff (p i) = 0)
    (hN : ∀ i, (X i : MvPolynomial (Fin r) k) ^ N ∈ Ideal.span (Set.range p)) :
    ∀ n (f : MvPolynomial (Fin r) k), f.IsHomogeneous n →
      f ∈ Submodule.span (Algebra.adjoin k (Set.range p))
        ((fun s => monomial s (1 : k)) '' {s : Fin r →₀ ℕ | s.degree < r * N + 1}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf
  by_cases hn : n < r * N + 1
  · rw [as_sum f]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hdeg : s.degree = n := by
      have := hf (mem_support_iff.mp hs)
      rw [Finsupp.degree_eq_weight_one]
      exact this
    have hmem : monomial s (1 : k) ∈ Submodule.span (Algebra.adjoin k (Set.range p))
        ((fun s => monomial s (1 : k)) '' {s : Fin r →₀ ℕ | s.degree < r * N + 1}) :=
      Submodule.subset_span ⟨s, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩
    have := Submodule.smul_mem _ (algebraMap k (Algebra.adjoin k (Set.range p)) (coeff s f)) hmem
    convert this using 1
    rw [Subalgebra.smul_def]
    simp [C_mul_monomial]
  · push Not at hn
    have hfI := homog_mem_of_large _ N hN n (by omega) f hf
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hfI
    rw [← homogeneousComponent_eq_self hf, ← hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨d, hd⟩ := hhom i
    by_cases hd0 : d = 0
    · subst hd0
      have : p i = 0 := by
        have h := (totalDegree_eq_zero_iff_eq_C).mp
          ((totalDegree_zero_iff_isHomogeneous _).mpr hd)
        have hc := hconst i
        rw [h, constantCoeff_C] at hc
        rw [h, hc, map_zero]
      simp [this]
    · rw [smul_eq_mul, ← sum_homogeneousComponent (g i), Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      have hm : (homogeneousComponent m (g i) * p i) ∈ homogeneousSubmodule (Fin r) k (m + d) :=
        (homogeneousComponent_isHomogeneous m (g i)).mul hd
      rw [homogeneousComponent_of_mem hm]
      split_ifs with h
      · have hlt : m < n := by omega
        have h1 := ih m hlt _ (homogeneousComponent_isHomogeneous m (g i))
        have h2 := Submodule.smul_mem _
          (⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range p)) h1
        rw [Subalgebra.smul_def] at h2
        simpa [mul_comm] using h2
      · exact Submodule.zero_mem _

end OMA.P_mo_110060

open MvPolynomial OMA.P_mo_110060 in
theorem OMA.solution : type_of% @OMA.S_mo_110060.main := by
  intro k _ r t p hhom hrad
  classical
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) k)) ≤
      RingHom.ker (constantCoeff (R := k) (σ := Fin r)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [constantCoeff_X]
  have hconst : ∀ i, constantCoeff (p i) = 0 := fun i =>
    RingHom.mem_ker.mp (hle (hrad ▸ Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)))
  have hX : ∀ i, ∃ n, (X i : MvPolynomial (Fin r) k) ^ n ∈ Ideal.span (Set.range p) :=
    fun i => (hrad ▸ Ideal.subset_span ⟨i, rfl⟩ : X i ∈ (Ideal.span (Set.range p)).radical)
  choose Ni hNi using hX
  have hN : ∀ i, (X i : MvPolynomial (Fin r) k) ^ (∑ j, Ni j) ∈ Ideal.span (Set.range p) :=
    fun i => Ideal.pow_mem_of_pow_mem _ (hNi i)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have htop : Submodule.span (Algebra.adjoin k (Set.range p))
      ((fun s => monomial s (1 : k)) '' {s : Fin r →₀ ℕ | s.degree < r * (∑ j, Ni j) + 1}) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [← sum_homogeneousComponent f]
    exact Submodule.sum_mem _ fun n _ =>
      homog_in_span _ p hhom hconst hN n _ (homogeneousComponent_isHomogeneous n f)
  have hfin : Module.Finite (Algebra.adjoin k (Set.range p)) (MvPolynomial (Fin r) k) :=
    ⟨⟨((Finsupp.finite_of_degree_lt (r * (∑ j, Ni j) + 1)).image _).toFinset, by
      rw [Set.Finite.coe_toFinset]; exact htop⟩⟩
  have h0 : Algebra.trdeg (Algebra.adjoin k (Set.range p)) (MvPolynomial (Fin r) k) = 0 :=
    trdeg_eq_zero
  have := trdeg_add_eq (A := MvPolynomial (Fin r) k) k (Algebra.adjoin k (Set.range p))
  rw [h0, add_zero, MvPolynomial.trdeg_of_isDomain] at this
  simpa using this
