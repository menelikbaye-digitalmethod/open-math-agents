import FormalConjectures.Other.SymbolLengthMilnorKTheory
import Mathlib

section
namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
  2 ^ (m - 1) - 1 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) 2 2

def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ p t : ℕ, p.Prime → 1 ≤ t → ¬ (p = 2 ∧ t = 1) →
  t * (p ^ (m - 1) - 1) ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) (p ^ t) 2

theorem main : H1 → H2 → type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two := by
  intro h1 h2 m hm p t hp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [zero_mul, pow_zero]
    rw [MilnorK.zero_mem_symbolLengthBounds_iff, eq_bot_iff]
    intro x _
    rw [AddSubgroup.mem_bot]
    have h1' : (1 : MilnorK (MvRatFunc (Fin m) ℂ) 1) = 0 := by
      exact_mod_cast MilnorK.natCast_eq_zero (F := MvRatFunc (Fin m) ℂ) 1
    calc x = x * 1 := (mul_one x).symm
      _ = 0 := by rw [h1', mul_zero]
  · by_cases h : p = 2 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := h
      simpa using h1 m hm
    · exact h2 m hm p t hp ht h

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1
end

section
namespace CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H1
section
namespace OMA.Artin2

open MvPolynomial

variable {k : Type*} [Field k]

 
noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

theorem kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

theorem ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  erw [hf]
  simp

theorem height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := this

theorem mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

 

theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq hqM ↦ ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)



theorem exists_common_zero' [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

 
noncomputable def mono (j l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 l

@[simp] lemma mono_zero (j l : ℕ) : mono j l 0 = j := by simp [mono]
@[simp] lemma mono_one (j l : ℕ) : mono j l 1 = l := by simp [mono]
lemma eq_mono (m : Fin 2 →₀ ℕ) : m = mono (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

lemma degreeOf_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (n : Fin 2) (p : MvPolynomial (Fin 2) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro m hm
  exact monomial_le_degreeOf n (support_map_subset f p hm)

 

theorem lang_poly (P : Fin 5 → MvPolynomial (Fin 2) ℂ) :
    ∃ W : Fin 5 → MvPolynomial (Fin 2) ℂ, W ≠ 0 ∧ ∑ i, P i * W i ^ 2 = 0 := by
  classical
  set r := ∑ i, (degreeOf 0 (P i) + degreeOf 1 (P i)) with hr
  set S := 5 * r + 5 with hS
  set E := 11 * r + 9 with hE
  have hPr : ∀ i n, degreeOf n (P i) ≤ r := by
    intro i n
    have h1 : degreeOf 0 (P i) + degreeOf 1 (P i) ≤ r :=
      Finset.single_le_sum (f := fun i ↦ degreeOf 0 (P i) + degreeOf 1 (P i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    fin_cases n <;> simp <;> omega
  let U := Fin 5 × Fin S × Fin S
  let V : Fin 5 → MvPolynomial (Fin 2) (MvPolynomial U ℂ) := fun i ↦
    ∑ jl : Fin S × Fin S, monomial (mono jl.1 jl.2) (X (i, jl.1, jl.2))
  let Q : MvPolynomial (Fin 2) (MvPolynomial U ℂ) := ∑ i, map C (P i) * V i ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin E × Fin E)).image fun jl ↦ coeff (mono jl.1 jl.2) Q
  have hV : ∀ i n, degreeOf n (V i) ≤ S - 1 := by
    intro i n
    rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨jl, -, hjl⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have := support_monomial_subset hjl
    rw [Finset.mem_singleton] at this
    subst this
    have h1 := jl.1.isLt
    have h2 := jl.2.isLt
    fin_cases n <;> simp <;> omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le' C n _).trans (hPr i n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV i n)
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, E ≤ m 0 ∨ E ≤ m 1 → coeff m Q = 0 := by
    intro m hm
    by_contra hc
    have hsupp : m ∈ Q.support := mem_support_iff.mpr hc
    have h0 := (monomial_le_degreeOf 0 hsupp).trans (hQ 0)
    have h1 := (monomial_le_degreeOf 1 hsupp).trans (hQ 1)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ i, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V i) = 0 := by
      intro i
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, U]
    nlinarith
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨jl, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : Fin 5 → MvPolynomial (Fin 2) ℂ := fun i ↦ map (eval t) (V i)
  have hmapQ : map (eval t) Q = ∑ i, P i * W i ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m 0 < E ∧ m 1 < E
    · apply ht
      refine Finset.mem_image.mpr ⟨(⟨m 0, hm.1⟩, ⟨m 1, hm.2⟩), Finset.mem_univ _, ?_⟩
      simp only
      rw [← eq_mono m]
    · rw [hcoeff m (by omega), map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨i, j, l⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWi : W i = 0 := congrFun hW i
  have key : coeff (mono j l) (W i) = t (i, j, l) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single (j, l)]
    · simp
    · rintro ⟨j', l'⟩ _ hne
      rw [if_neg]
      intro h
      apply hne
      have e0 := congrArg (fun m ↦ m 0) h
      have e1 := congrArg (fun m ↦ m 1) h
      simp only [mono_zero, mono_one] at e0 e1
      ext <;> simp [e0, e1]
    · simp
  rw [← key, hWi, coeff_zero]
  rfl



 
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

 
theorem lang_poly_gen {m : ℕ} {ι : Type*} [Fintype ι] (P : ι → MvPolynomial (Fin m) ℂ)
    (r S : ℕ) (hr : ∀ j n, degreeOf n (P j) ≤ r) (hS : 0 < S)
    (hcnt : (r + 2 * S - 1) ^ m < Fintype.card ι * S ^ m) :
    ∃ W : ι → MvPolynomial (Fin m) ℂ, W ≠ 0 ∧ ∑ j, P j * W j ^ 2 = 0 := by
  classical
  set E := r + 2 * S - 1 with hE
  let U := ι × (Fin m → Fin S)
  let V : ι → MvPolynomial (Fin m) (MvPolynomial U ℂ) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U ℂ) := ∑ j, map C (P j) * V j ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro d hd
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le'' C n _).trans (hr j n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV j n)
  have hcoeff : ∀ d : Fin m →₀ ℕ, (∃ n, E ≤ d n) → coeff d Q = 0 := by
    rintro d ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ j, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : ι → MvPolynomial (Fin m) ℂ := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ j, P j * W j ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    by_cases hd : ∀ n, d n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨d n, hd n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hd
      rw [hcoeff d hd, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

 
theorem exists_side (m r N : ℕ) (hN : 2 ^ m < N) :
    ∃ S, 0 < S ∧ (r + 2 * S - 1) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + 2) ^ m) Filter.atTop
      (nhds ((0 + 2) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const 2).pow m
  have hlt : ((0 : ℝ) + 2) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + 2 * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + 2) ^ m * (S : ℝ) ^ m = ((r + 2 * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  have h2 : (r + 2 * S) ^ m < N * S ^ m := by exact_mod_cast h1
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ _) m) h2

 
theorem isotropic_gen {m : ℕ} {ι : Type*} [Fintype ι] (hι : 2 ^ m < Fintype.card ι)
    (q : ι → MvRatFunc (Fin m) ℂ) :
    ∃ v : ι → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ ∑ j, q j * v j ^ 2 = 0 := by
  classical
  have hex : ∀ j, ∃ nd : MvPolynomial (Fin m) ℂ × MvPolynomial (Fin m) ℂ, nd.2 ≠ 0 ∧
      q j = algebraMap _ (MvRatFunc (Fin m) ℂ) nd.1 / algebraMap _ (MvRatFunc (Fin m) ℂ) nd.2 := by
    intro j
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℂ) (q j)
    exact ⟨(n, d), nonZeroDivisors.ne_zero hd, h.symm⟩
  choose nd hd hq using hex
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) :=
    IsFractionRing.injective _ _
  let P : ι → MvPolynomial (Fin m) ℂ := fun j ↦
    (nd j).1 * ∏ k ∈ Finset.univ.erase j, (nd k).2
  set r := ∑ j, ∑ n, degreeOf n (P j)
  have hr : ∀ j n, degreeOf n (P j) ≤ r := by
    intro j n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (P j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun j ↦ ∑ n, degreeOf n (P j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨S, hS, hcnt⟩ := exists_side m r (Fintype.card ι) hι
  obtain ⟨W, hW0, hW⟩ := lang_poly_gen P r S hr hS hcnt
  set Dn := ∏ k, (nd k).2
  have hDn : algebraMap _ (MvRatFunc (Fin m) ℂ) Dn ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k)
  have hP : ∀ j, algebraMap _ (MvRatFunc (Fin m) ℂ) (P j) =
      q j * algebraMap _ (MvRatFunc (Fin m) ℂ) Dn := by
    intro j
    have hdj : algebraMap _ (MvRatFunc (Fin m) ℂ) (nd j).2 ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hd j)
    simp only [P, Dn, map_mul, map_prod, hq j]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (nd k).2) (Finset.mem_univ j)]
    field_simp
  refine ⟨fun j ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff _ hinj).mp this
  · have := congrArg (algebraMap _ (MvRatFunc (Fin m) ℂ)) hW
    simp only [map_sum, map_mul, map_pow, map_zero, hP] at this
    have h2 : (∑ j, q j * algebraMap _ (MvRatFunc (Fin m) ℂ) (W j) ^ 2) *
        algebraMap _ (MvRatFunc (Fin m) ℂ) Dn = 0 := by
      rw [Finset.sum_mul, ← this]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact (mul_eq_zero.mp h2).resolve_right hDn

end OMA.Artin2


namespace OMA.Artin2K

open MilnorK

variable {F : Type*} [Field F]

theorem add_self_eq_zero (x : MilnorK F 2) : x + x = 0 := by
  have h2 : (2 : MilnorK F 2) = 0 := by exact_mod_cast natCast_eq_zero (F := F) 2
  rw [← two_mul, h2, zero_mul]

theorem neg_eq_self (x : MilnorK F 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero]

theorem of_sq (u : Fˣ) : of 2 (u ^ 2) = 0 := by
  rw [of_pow, two_smul, add_self_eq_zero]

theorem of_neg_one (hi : ∃ i : F, i * i = -1) : of 2 (-1 : Fˣ) = 0 := by
  obtain ⟨i, hi⟩ := hi
  have hi0 : i ≠ 0 := by
    rintro rfl; simp at hi
  have : (-1 : Fˣ) = (Units.mk0 i hi0) ^ 2 := by
    ext; simp [sq, hi]
  rw [this, of_sq]

theorem of_neg (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 (-a) = of 2 a := by
  rw [show -a = (-1) * a by simp, of_mul, of_neg_one hi, zero_add]

theorem of_mul_self (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 a * of 2 a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of 2 a * of 2 b = 0 := of_mul_of_eq_zero 2 a b (by simp [b])
  have hc : of 2 a⁻¹ * of 2 c = 0 := of_mul_of_eq_zero 2 a⁻¹ c (by simp [c])
  have hc' : of 2 a * of 2 c = 0 := by
    rw [of_inv, neg_eq_self] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have : of 2 a * of 2 (-a) = 0 := by
    rw [hneg, of_mul, of_inv, neg_eq_self, mul_add, hb, hc', add_zero]
  rwa [of_neg hi] at this

theorem of_comm (hi : ∃ i : F, i * i = -1) (a b : Fˣ) : of 2 a * of 2 b = of 2 b * of 2 a := by
  have h := of_mul_self hi (a * b)
  rw [of_mul, add_mul, mul_add, mul_add, of_mul_self hi a, of_mul_self hi b, zero_add,
    add_zero] at h
  rw [← neg_eq_self (of 2 b * of 2 a)]
  exact eq_neg_of_add_eq_zero_left h

 
theorem steinberg2 (hi : ∃ i : F, i * i = -1) (s t e : Fˣ) (h : (s : F) + t = e) :
    of 2 s * of 2 t = of 2 e * of 2 (s * t) := by
  have hst : of 2 (s * e⁻¹) * of 2 (t * e⁻¹) = 0 :=
    of_mul_of_eq_zero 2 _ _ (by
      have he : (e : F) ≠ 0 := e.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp; linear_combination h)
  simp only [of_mul, of_inv, neg_eq_self] at hst
  rw [add_mul, mul_add, mul_add, of_mul_self hi e, add_zero] at hst
  rw [of_mul, mul_add, of_comm hi e s]
  have h3 : of 2 s * of 2 t = -(of 2 s * of 2 e + of 2 e * of 2 t) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hst)
  rw [h3, neg_eq_self]

 
theorem slot2 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2) :
    of 2 a * of 2 b = of 2 e * of 2 (a * b) := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; subst hx; simp at h
    have he : e = b * (Units.mk0 y hy) ^ 2 := by ext; simp [h, hx]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, add_zero, of_comm hi]
  by_cases hy : y = 0
  · have he : e = a * (Units.mk0 x hx) ^ 2 := by ext; simp [h, hy]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, zero_add]
  set s := a * (Units.mk0 x hx) ^ 2
  set t := b * (Units.mk0 y hy) ^ 2
  have hst := steinberg2 hi s t e (by simp [s, t, h])
  have e1 : of 2 s = of 2 a := by simp only [s, of_mul, of_sq, add_zero]
  have e2 : of 2 t = of 2 b := by simp only [t, of_mul, of_sq, add_zero]
  have e3 : of 2 (s * t) = of 2 (a * b) := by
    simp only [s, t, of_mul, of_sq, add_zero]
  rw [e1, e2, e3] at hst
  exact hst

 
theorem norm_slot (hi : ∃ i : F, i * i = -1) (b u : Fˣ) (x z : F) (h : (u : F) = x ^ 2 + b * z ^ 2) :
    of 2 u * of 2 b = 0 := by
  have := slot2 hi b 1 u z x (by rw [h]; simp; ring)
  rw [of_one, mul_zero, mul_one] at this
  exact this.symm

 
theorem slot3 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y z : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2 + a * b * z ^ 2) :
    ∃ f : Fˣ, of 2 a * of 2 b = of 2 e * of 2 f := by
  by_cases hu : x ^ 2 + (b : F) * z ^ 2 = 0
  · exact ⟨a * b, slot2 hi a b e 0 y (by rw [h]; linear_combination (a : F) * hu)⟩
  set u := Units.mk0 _ hu
  have hub := norm_slot hi b u x z rfl
  refine ⟨a * u * b, ?_⟩
  have h2 := slot2 hi (a * u) b e 1 y (by rw [h]; simp [u]; ring)
  rw [of_mul 2 a u, add_mul, hub, add_zero] at h2
  exact h2

 
theorem slot3_zero (hi : ∃ i : F, i * i = -1) (a b : Fˣ) (x y z : F) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : (a : F) * x ^ 2 + b * y ^ 2 + a * b * z ^ 2 = 0) : of 2 a * of 2 b = 0 := by
  by_cases hu : x ^ 2 + (b : F) * z ^ 2 = 0
  · have hy : (b : F) * y ^ 2 = 0 := by linear_combination h - (a : F) * hu
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hy with hb | hy
      · exact absurd hb b.ne_zero
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
    have hz : z ≠ 0 := by
      rintro rfl
      have : x = 0 := by simpa using hu
      rcases hne with h1 | h1 | h1 <;> contradiction
    have hx : x ≠ 0 := by
      rintro rfl
      have : (b : F) * z ^ 2 = 0 := by simpa using hu
      rcases mul_eq_zero.mp this with hb | hz'
      · exact b.ne_zero hb
      · exact hz (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz')
    have hb : b = -(Units.mk0 x hx * (Units.mk0 z hz)⁻¹) ^ 2 := by
      ext
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hu
    rw [hb, of_neg hi, of_sq, mul_zero]
  · set u := Units.mk0 _ hu
    have hub := norm_slot hi b u x z rfl
    have hy : y ≠ 0 := by
      rintro rfl
      apply hu
      have : (a : F) * (x ^ 2 + b * z ^ 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left a.ne_zero
    
    have ha : a = -(b * (Units.mk0 y hy) ^ 2 * u⁻¹) := by
      ext
      have hu0 : (u : F) ≠ 0 := u.ne_zero
      simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
      simp only [u, Units.val_mk0]
      linear_combination h
    rw [ha, of_neg hi, of_mul, of_mul, of_sq, add_zero, of_inv, neg_eq_self, add_mul,
      of_mul_self hi, hub, add_zero]

 

theorem sum_two (hi : ∃ i : F, i * i = -1) (hu : ∀ q : Fin 5 → F, ∃ v : Fin 5 → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0)
    (a b c d : Fˣ) : ∃ e f : Fˣ, of 2 a * of 2 b + of 2 c * of 2 d = of 2 e * of 2 f := by
  obtain ⟨i, hi'⟩ := hi
  obtain ⟨v, hv0, hv⟩ := hu ![a, b, a * b, c, d]
  replace hv : (a : F) * v 0 ^ 2 + b * v 1 ^ 2 + a * b * v 2 ^ 2 + c * v 3 ^ 2 + d * v 4 ^ 2 = 0 := by
    simpa [Fin.sum_univ_five] using hv
  set E : F := a * v 0 ^ 2 + b * v 1 ^ 2 + a * b * v 2 ^ 2 with hE
  by_cases hE0 : E = 0
  · have hcd : (c : F) * v 3 ^ 2 + d * v 4 ^ 2 = 0 := by linear_combination hv - hE0
    by_cases hx : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0
    · refine ⟨c, d, ?_⟩
      rw [slot3_zero ⟨i, hi'⟩ a b _ _ _ hx hE0, zero_add]
    · push Not at hx
      have hy : v 3 ≠ 0 ∨ v 4 ≠ 0 := by
        by_contra hy; push Not at hy
        apply hv0; funext j; fin_cases j <;> simp [hx, hy]
      refine ⟨a, b, ?_⟩
      have := slot3_zero ⟨i, hi'⟩ c d (v 3) (v 4) 0 (by tauto) (by simpa using hcd)
      rw [this, add_zero]
  · set e := Units.mk0 E hE0
    obtain ⟨f, hf⟩ := slot3 ⟨i, hi'⟩ a b e (v 0) (v 1) (v 2) rfl
    have hcd := slot2 ⟨i, hi'⟩ c d e (i * v 3) (i * v 4) (by
      simp only [e, Units.val_mk0]
      linear_combination (-(c : F) * v 3 ^ 2 - d * v 4 ^ 2) * hi' + hv)
    refine ⟨e, f * (c * d), ?_⟩
    rw [hf, hcd, ← mul_add, ← of_mul]

end OMA.Artin2K

namespace OMA.PfK

theorem sqrt_neg_one (m : ℕ) : ∃ i : MvRatFunc (Fin m) ℂ, i * i = -1 :=
  ⟨algebraMap (MvPolynomial (Fin m) ℂ) _ (MvPolynomial.C Complex.I), by
    rw [← map_mul, ← MvPolynomial.C_mul, Complex.I_mul_I, MvPolynomial.C_neg,
      MvPolynomial.C_1, map_neg, map_one]⟩

end OMA.PfK

namespace OMA.SW

open MilnorK

variable {F : Type*} [Field F]

 
noncomputable def e : List Fˣ → MilnorK F 2
  | [] => 0
  | c :: L => of 2 c * of 2 L.prod + e L

@[simp] lemma e_nil : e ([] : List Fˣ) = 0 := rfl
@[simp] lemma e_cons (c : Fˣ) (L : List Fˣ) : e (c :: L) = of 2 c * of 2 L.prod + e L := rfl

lemma two_add (x : MilnorK F 2) : x + x = 0 := OMA.Artin2K.add_self_eq_zero x

lemma e_cons_congr (c : Fˣ) {L L' : List Fˣ} (he : e L = e L')
    (hp : of 2 L.prod = of 2 L'.prod) : e (c :: L) = e (c :: L') := by
  simp only [e_cons, hp, he]

lemma e_scale (c t : Fˣ) (L : List Fˣ) : e ((c * t ^ 2) :: L) = e (c :: L) := by
  simp only [e_cons, of_mul, OMA.Artin2K.of_sq, add_zero]


lemma e_swap (hi : ∃ i : F, i * i = -1) (a b : Fˣ) (L : List Fˣ) : e (a :: b :: L) = e (b :: a :: L) := by
  simp only [e_cons, List.prod_cons, of_mul, mul_add]
  rw [OMA.Artin2K.of_comm hi a b]; abel

lemma e_pair (hi : ∃ i : F, i * i = -1) (c : Fˣ) (L : List Fˣ) : e (c :: c :: L) = e L := by
  simp only [e_cons, List.prod_cons, of_mul, mul_add, OMA.Artin2K.of_mul_self hi, zero_add]
  rw [← add_assoc, two_add, zero_add]

 
lemma e_move (hi : ∃ i : F, i * i = -1) (c d c' : Fˣ) (x y : F) (h : (c' : F) = c * x ^ 2 + d * y ^ 2) (L : List Fˣ) :
    e (c :: d :: L) = e (c' :: (c * d * c') :: L) := by
  have hs := OMA.Artin2K.slot2 hi c d c' x y h
  rw [of_mul, mul_add] at hs
  simp only [e_cons, List.prod_cons, of_mul, mul_add, add_mul, OMA.Artin2K.of_mul_self hi]
  have h2 : of 2 c' * of 2 L.prod + of 2 c' * of 2 L.prod = 0 := two_add _
  calc of 2 c * of 2 d + of 2 c * of 2 L.prod + (of 2 d * of 2 L.prod + e L)
      = (of 2 c' * of 2 c + of 2 c' * of 2 d) + 0 + 0 + of 2 c * of 2 L.prod +
          of 2 d * of 2 L.prod + e L := by rw [← hs]; abel
    _ = of 2 c' * of 2 c + of 2 c' * of 2 d + 0 +
          (of 2 c' * of 2 L.prod + of 2 c' * of 2 L.prod) + of 2 c * of 2 L.prod +
          of 2 d * of 2 L.prod + e L := by rw [h2]
    _ = _ := by abel

lemma e_append (L₁ L₂ : List Fˣ) :
    e (L₁ ++ L₂) = e L₁ + e L₂ + of 2 L₁.prod * of 2 L₂.prod := by
  induction L₁ with
  | nil => simp
  | cons c L ih =>
    simp only [List.cons_append, e_cons, List.prod_append, List.prod_cons, of_mul, mul_add, ih,
      add_mul]
    abel

 
theorem rep (hi : ∃ i : F, i * i = -1) : ∀ (n : ℕ) (c : Fin n → Fˣ) (x : Fin n → F) (hs : ∑ i, (c i : F) * x i ^ 2 ≠ 0),
    ∃ R : List Fˣ, R.length + 1 = n ∧ e (Units.mk0 _ hs :: R) = e (List.ofFn c) ∧
      of 2 (Units.mk0 _ hs :: R).prod = of 2 (List.ofFn c).prod := by
  intro n
  induction n with
  | zero => intro c x hs; simp at hs
  | succ n ih =>
    intro c x hs
    rw [List.ofFn_succ]
    have hsum : ∑ i, (c i : F) * x i ^ 2 =
        c 0 * x 0 ^ 2 + ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 := Fin.sum_univ_succ _
    by_cases hx0 : x 0 = 0
    · have hs' : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 ≠ 0 := by
        rw [hsum, hx0] at hs; simpa using hs
      obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hs'
      have heq : Units.mk0 _ hs = Units.mk0 _ hs' := by ext; simp [hsum, hx0]
      refine ⟨c 0 :: R, by simp [hR], ?_, ?_⟩
      · rw [heq, e_swap hi]
        exact e_cons_congr (c 0) he (by simpa using hp)
      · rw [heq]
        simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp]; abel
    by_cases hr : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 = 0
    · have heq : Units.mk0 _ hs = c 0 * (Units.mk0 (x 0) hx0) ^ 2 := by
        ext; simp [hsum, hr]
      refine ⟨List.ofFn (fun i ↦ c i.succ), by simp, ?_, ?_⟩
      · rw [heq, e_scale]
      · rw [heq]; simp only [List.prod_cons, of_mul, OMA.Artin2K.of_sq, add_zero]
    · obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hr
      set s' := Units.mk0 _ hr
      have hmove := e_move hi (c 0) s' (Units.mk0 _ hs) (x 0) 1 (by simp [s', hsum]) R
      refine ⟨(c 0 * s' * Units.mk0 _ hs) :: R, by simp [hR], ?_, ?_⟩
      · rw [← hmove]
        exact e_cons_congr (c 0) he hp
      · simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp]
        have h2 := two_add (of 2 (Units.mk0 _ hs))
        calc of 2 (Units.mk0 _ hs) + (of 2 (c 0) + of 2 s' + of 2 (Units.mk0 _ hs) + of 2 R.prod)
            = (of 2 (Units.mk0 _ hs) + of 2 (Units.mk0 _ hs)) + of 2 (c 0) +
                (of 2 s' + of 2 R.prod) := by abel
          _ = _ := by rw [h2, zero_add]

 
theorem red (hi : ∃ i : F, i * i = -1) : ∀ (n : ℕ) (c : Fin n → Fˣ) (x : Fin n → F), x ≠ 0 →
    ∑ i, (c i : F) * x i ^ 2 = 0 →
    ∃ R : List Fˣ, R.length + 2 = n ∧ e R = e (List.ofFn c) ∧
      of 2 R.prod = of 2 (List.ofFn c).prod := by
  intro n
  induction n with
  | zero => intro c x hx _; exact absurd (funext fun i ↦ i.elim0) hx
  | succ n ih =>
    intro c x hx hsum0
    rw [List.ofFn_succ]
    have hsum : ∑ i, (c i : F) * x i ^ 2 =
        c 0 * x 0 ^ 2 + ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 := Fin.sum_univ_succ _
    by_cases hx0 : x 0 = 0
    · have hx' : (fun i : Fin n ↦ x i.succ) ≠ 0 := by
        intro h; apply hx; funext i
        refine Fin.cases hx0 (fun j ↦ ?_) i
        exact congrFun h j
      have hs' : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 = 0 := by
        rw [hsum, hx0] at hsum0; simpa using hsum0
      obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hx' hs'
      refine ⟨c 0 :: R, by simp; omega, ?_, ?_⟩
      · exact e_cons_congr (c 0) he hp
      · simp only [List.prod_cons, of_mul, hp]
    · have hr : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 ≠ 0 := by
        intro h0
        rw [hsum, h0, add_zero] at hsum0
        exact (mul_ne_zero (c 0).ne_zero (pow_ne_zero 2 hx0)) hsum0
      obtain ⟨R, hR, he, hp⟩ := rep hi n (fun i ↦ c i.succ) (fun i ↦ x i.succ) hr
      obtain ⟨i, hi'⟩ := hi
      have hi0 : i ≠ 0 := by rintro rfl; simp at hi'
      have hs'eq : Units.mk0 _ hr = c 0 * (Units.mk0 (i * x 0) (mul_ne_zero hi0 hx0)) ^ 2 := by
        ext
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
        linear_combination hsum0 - hsum - (c 0 : F) * x 0 ^ 2 * hi'
      refine ⟨R, by omega, ?_, ?_⟩
      · have h1 := e_cons_congr (c 0) he hp
        rw [hs'eq, e_swap ⟨i, hi'⟩, e_scale, e_pair ⟨i, hi'⟩] at h1
        exact h1
      · simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp, hs'eq, of_mul, OMA.Artin2K.of_sq, add_zero, ← add_assoc, two_add, zero_add]



 
theorem reduce_all (hi : ∃ i : F, i * i = -1) {m : ℕ} (hu : ∀ (ι : Type) [Fintype ι], 2 ^ m < Fintype.card ι →
      ∀ q : ι → F, ∃ v : ι → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0) :
    ∀ (N : ℕ) (L : List Fˣ), L.length = N → ∃ L' : List Fˣ, L'.length ≤ 2 ^ m ∧
      L'.length % 2 = L.length % 2 ∧ e L' = e L ∧ of 2 L'.prod = of 2 L.prod := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro L hL
    by_cases hN : L.length ≤ 2 ^ m
    · exact ⟨L, hN, rfl, rfl, rfl⟩
    obtain ⟨x, hx0, hx⟩ := hu (Fin L.length) (by simp; omega) (fun i ↦ (L.get i : F))
    obtain ⟨R, hR, he, hp⟩ := red hi L.length L.get x hx0 hx
    rw [List.ofFn_get] at he hp
    obtain ⟨L', h1, h2, h3, h4⟩ := ih R.length (by omega) R rfl
    exact ⟨L', h1, by rw [h2]; omega, h3.trans he, h4.trans hp⟩

 
lemma pair_identity (hi : ∃ i : F, i * i = -1) (a b P : Fˣ) :
    of 2 a * of 2 (b * P) + of 2 b * of 2 P = of 2 (a * P) * of 2 (b * P) := by
  simp only [of_mul, mul_add, add_mul, OMA.Artin2K.of_mul_self hi, add_zero]
  rw [OMA.Artin2K.of_comm hi P b]
  abel

 
theorem odd_count (hi : ∃ i : F, i * i = -1) : ∀ (k : ℕ) (L : List Fˣ), L.length = 2 * k + 1 →
    ∃ s : Fin k → Fin 2 → Fˣ, e L = ∑ t, symbol 2 (s t) := by
  intro k
  induction k with
  | zero =>
    intro L hL
    match L, hL with
    | [c], _ => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    intro L hL
    match L, hL with
    | a :: b :: L'', hL =>
      obtain ⟨s, hs⟩ := ih L'' (by simp at hL; omega)
      refine ⟨Fin.cons ![a * L''.prod, b * L''.prod] s, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [e_cons, List.prod_cons, Fin.cons_succ, ← hs]
      rw [← add_assoc, pair_identity hi a b L''.prod, symbol_pair]

theorem count' (hi : ∃ i : F, i * i = -1) (L : List Fˣ) (hp : of 2 L.prod = 0) :
    ∃ j, 2 * j + 1 ≤ max L.length 1 ∧ ∃ s : Fin j → Fin 2 → Fˣ, e L = ∑ t, symbol 2 (s t) := by
  rcases Nat.even_or_odd L.length with ⟨r, hr⟩ | ⟨k, hk⟩
  · cases L with
    | nil => exact ⟨0, by simp, Fin.elim0, by simp⟩
    | cons c L' =>
      have hc : of 2 c = of 2 L'.prod := by
        simp only [List.prod_cons, of_mul] at hp
        rw [← OMA.Artin2K.neg_eq_self (of 2 L'.prod)]
        exact eq_neg_of_add_eq_zero_left hp
      obtain ⟨k, hk⟩ : ∃ k, L'.length = 2 * k + 1 := ⟨r - 1, by simp at hr; omega⟩
      obtain ⟨s, hs⟩ := odd_count hi k L' hk
      refine ⟨k, by simp; omega, s, ?_⟩
      rw [e_cons, hc, OMA.Artin2K.of_mul_self hi, zero_add, hs]
  · obtain ⟨s, hs⟩ := odd_count hi k L hk
    exact ⟨k, by omega, s, hs⟩

 
theorem grade_eq_e (hi : ∃ i : F, i * i = -1) (x : MilnorK F 2) (hx : x ∈ grade F 2 2) :
    ∃ L : List Fˣ, e L = x ∧ of 2 L.prod = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    have hsym : symbol 2 s = of 2 (s 0) * of 2 (s 1) := by simp [symbol_succ]
    refine ⟨[s 0, s 1, s 0 * s 1], ?_, ?_⟩
    · rw [hsym]
      simp only [e_cons, e_nil, List.prod_cons, List.prod_nil, mul_one, of_one, mul_zero,
        add_zero, of_mul, mul_add, OMA.Artin2K.of_mul_self hi, zero_add]
      rw [OMA.Artin2K.of_comm hi (s 1) (s 0)]
      calc _ = (of 2 (s 0) * of 2 (s 1) + of 2 (s 0) * of 2 (s 1)) + of 2 (s 0) * of 2 (s 1) := by
            abel
        _ = _ := by rw [two_add, zero_add]
    · simp only [List.prod_cons, List.prod_nil, mul_one, of_mul]
      calc _ = (of 2 (s 0) + of 2 (s 0)) + (of 2 (s 1) + of 2 (s 1)) := by abel
        _ = 0 := by rw [two_add, two_add, add_zero]
  | zero => exact ⟨[], rfl, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨L₁, rfl, h₁⟩ := hy
    obtain ⟨L₂, rfl, h₂⟩ := hz
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · rw [e_append, h₁, zero_mul, add_zero]
    · rw [List.prod_append, of_mul, h₁, h₂, add_zero]
  | neg y _ hy =>
    obtain ⟨L, rfl, h⟩ := hy
    exact ⟨L, OMA.Artin2K.neg_eq_self _ |>.symm, h⟩

 

theorem matzri_two (hi : ∃ i : F, i * i = -1) {m : ℕ} (hm : 1 ≤ m)
    (hu : ∀ (ι : Type) [Fintype ι], 2 ^ m < Fintype.card ι →
      ∀ q : ι → F, ∃ v : ι → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0) :
    2 ^ (m - 1) - 1 ∈ symbolLengthBounds F 2 2 := by
  intro x hx
  obtain ⟨L, rfl, hp⟩ := grade_eq_e hi x hx
  obtain ⟨L', hlen, -, he, hp'⟩ := reduce_all hi hu L.length L rfl
  obtain ⟨j, hj, s, hs⟩ := count' hi L' (hp'.trans hp)
  refine ⟨j, ?_, s, he.symm.trans hs⟩
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  rcases Nat.lt_or_ge L'.length 1 with h | h
  · simp [Nat.lt_one_iff.mp h] at hj; omega
  · rw [max_eq_left h] at hj; omega

end OMA.SW

namespace OMA.SW

open MilnorK

 
theorem matzri_two_C (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (m - 1) - 1 ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) 2 2 :=
  matzri_two (OMA.PfK.sqrt_neg_one m) hm (fun ι _ hι q ↦ OMA.Artin2.isotropic_gen hι q)

end OMA.SW


theorem _root_.OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H1 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1.H1 :=
  fun m hm ↦ OMA.SW.matzri_two_C m hm
end
end CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H1
end

section
namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ, p.Prime → p ≠ 2 →
  p ^ (m - 1) - 1 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2

def H2 : Prop := ∀ m : ℕ, 1 ≤ m →
  2 ^ (m - 1) - 1 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) 2 2

section

variable {F : Type*} [Field F]

 

theorem exists_lift (ℓ : ℕ) {R : Type*} [Ring R] (f : Additive Fˣ →+ R)
    (hst : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (ℓ : R) = 0) :
    ∃ θ : MilnorK F ℓ →+* R, ∀ a : Fˣ, θ (MilnorK.of ℓ a) = f (Additive.ofMul a) := by
  refine ⟨RingQuot.lift ⟨(TensorAlgebra.lift ℤ f.toIntLinearMap).toRingHom, ?_⟩, ?_⟩
  · intro x y h
    cases h with
    | steinberg a b h => simpa using hst a b h
    | natCast => simpa using hℓ
  · intro a
    simp [MilnorK.of, RingQuot.lift_mkRingHom_apply]

 
theorem exists_red (L d : ℕ) (h : d ∣ L) :
    ∃ π : MilnorK F L →+* MilnorK F d, ∀ a : Fˣ, π (MilnorK.of L a) = MilnorK.of d a := by
  obtain ⟨θ, hθ⟩ := exists_lift (F := F) L (MilnorK.ofHom d)
    (fun a b hab => by simpa using MilnorK.of_mul_of_eq_zero d a b hab) (by
      obtain ⟨k, rfl⟩ := h
      push_cast
      rw [MilnorK.natCast_eq_zero, zero_mul])
  exact ⟨θ, fun a => by simpa using hθ a⟩

theorem map_symbol {L d : ℕ} (π : MilnorK F L →+* MilnorK F d)
    (hπ : ∀ a : Fˣ, π (MilnorK.of L a) = MilnorK.of d a) {n : ℕ} (s : Fin n → Fˣ) :
    π (MilnorK.symbol L s) = MilnorK.symbol d s := by
  simp [MilnorK.symbol, map_list_prod, List.map_ofFn, Function.comp_def, hπ]

theorem map_mem_grade {L d : ℕ} (π : MilnorK F L →+* MilnorK F d)
    (hπ : ∀ a : Fˣ, π (MilnorK.of L a) = MilnorK.of d a) {n : ℕ} {x : MilnorK F L}
    (hx : x ∈ MilnorK.grade F L n) : π x ∈ MilnorK.grade F d n := by
  have key : MilnorK.grade F L n ≤ (MilnorK.grade F d n).comap π.toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr (by
      rintro _ ⟨s, rfl⟩
      show π (MilnorK.symbol L s) ∈ MilnorK.grade F d n
      rw [map_symbol π hπ]
      exact MilnorK.symbol_mem_grade F d s)
  exact key hx

theorem of_mul_mem_grade (L : ℕ) (a : Fˣ) {n : ℕ} {x : MilnorK F L}
    (hx : x ∈ MilnorK.grade F L n) : MilnorK.of L a * x ∈ MilnorK.grade F L (n + 1) := by
  refine AddSubgroup.closure_induction
    (p := fun x _ => MilnorK.of L a * x ∈ MilnorK.grade F L (n + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    have := MilnorK.symbol_mem_grade F L (Fin.cons a s : Fin (n + 1) → Fˣ)
    simpa [MilnorK.symbol_succ] using this
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact add_mem hx hy
  · intro x _ hx
    convert neg_mem hx using 1
    exact mul_neg (MilnorK.of L a) x

theorem symbol_two (ℓ : ℕ) (s : Fin 2 → Fˣ) :
    MilnorK.symbol ℓ s = MilnorK.of ℓ (s 0) * MilnorK.of ℓ (s 1) := by
  simp [MilnorK.symbol_succ]

theorem symbol_cons_pow (ℓ k : ℕ) {n : ℕ} (a : Fˣ) (s : Fin n → Fˣ) :
    MilnorK.symbol ℓ (Fin.cons (a ^ k) s : Fin (n + 1) → Fˣ) =
      k • MilnorK.symbol ℓ (Fin.cons a s : Fin (n + 1) → Fˣ) := by
  simp [MilnorK.symbol_succ, MilnorK.of_pow, mul_assoc]

end

theorem nsmul_quot_eq_zero {B : Type*} [AddCommGroup B] (d : ℕ)
    (q : B ⧸ (nsmulAddMonoidHom (α := B) d).range) : d • q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩

 

theorem exists_shift {M A : Type*} [AddCommGroup M] [Ring A] (G H : AddSubgroup A) (d : ℕ)
    (c : M →+ A) (hc : ∀ a x, x ∈ G → c a * x ∈ H) :
    ∃ g : M →+ ((↥G ⧸ (nsmulAddMonoidHom (α := ↥G) d).range) →+
        (↥H ⧸ (nsmulAddMonoidHom (α := ↥H) d).range)),
      ∀ a (x : ↥G), g a (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨c a * x, hc a x x.2⟩ := by
  let h : M → (↥G →+ ↥H) := fun a =>
    { toFun := fun x => ⟨c a * x, hc a x x.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [mul_add] }
  have hD : ∀ a, (nsmulAddMonoidHom (α := ↥G) d).range ≤
      ((nsmulAddMonoidHom (α := ↥H) d).range).comap (h a) := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨h a y, by simp [map_nsmul]⟩
  refine ⟨AddMonoidHom.mk' (fun a => QuotientAddGroup.map _ _ (h a) (hD a)) ?_, fun a x => rfl⟩
  intro a b
  refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x => ?_)
  show ((h (a + b) x : ↥H) : ↥H ⧸ (nsmulAddMonoidHom (α := ↥H) d).range) =
    ((h a x : ↥H) : ↥H ⧸ (nsmulAddMonoidHom (α := ↥H) d).range) +
      ((h b x : ↥H) : ↥H ⧸ (nsmulAddMonoidHom (α := ↥H) d).range)
  have : h (a + b) x = h a x + h b x := by ext; simp [h, add_mul]
  rw [this, QuotientAddGroup.mk_add]

 
theorem exists_rep {M Q0 Q1 Q2 : Type*} [AddCommGroup M] [AddCommGroup Q0] [AddCommGroup Q1]
    [AddCommGroup Q2] (g0 : M →+ Q0 →+ Q1) (g1 : M →+ Q1 →+ Q2) :
    ∃ f : M →+ AddMonoid.End (Q0 × Q1 × Q2), ∀ a v, f a v = (0, g0 a v.1, g1 a v.2.1) := by
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun v => (0, g0 a v.1, g1 a v.2.1))
    (fun v w => by simp)) (fun a b => DFunLike.ext _ _ fun v => by
      show ((0 : Q0), g0 (a + b) v.1, g1 (a + b) v.2.1) =
        ((0 : Q0), g0 a v.1, g1 a v.2.1) + ((0 : Q0), g0 b v.1, g1 b v.2.1)
      simp), fun a v => rfl⟩

section

variable {F : Type*} [Field F]

 


theorem ker_generic {A : Type*} [Ring A] (G0 G1 G2 : AddSubgroup A) (d : ℕ)
    (c : Additive Fˣ →+ A) (hc1 : ∀ a x, x ∈ G0 → c a * x ∈ G1)
    (hc2 : ∀ a x, x ∈ G1 → c a * x ∈ G2)
    (hst : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → c (Additive.ofMul a) * c (Additive.ofMul b) = 0)
    (h1 : (1 : A) ∈ G0) (π : A →+* MilnorK F d)
    (hπ : ∀ a : Fˣ, π (c (Additive.ofMul a)) = MilnorK.of d a) {y : A}
    (hy : y ∈ AddSubgroup.closure
      (Set.range fun ab : Fˣ × Fˣ => c (Additive.ofMul ab.1) * c (Additive.ofMul ab.2)))
    (h0 : π y = 0) : ∃ w ∈ G2, y = d • w := by
  obtain ⟨g0, hg0⟩ := exists_shift G0 G1 d c hc1
  obtain ⟨g1, hg1⟩ := exists_shift G1 G2 d c hc2
  obtain ⟨f, hf⟩ := exists_rep
    (Q0 := ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range)
    (Q1 := ↥G1 ⧸ (nsmulAddMonoidHom (α := ↥G1) d).range)
    (Q2 := ↥G2 ⧸ (nsmulAddMonoidHom (α := ↥G2) d).range) g0 g1
  have hmul : ∀ u v : AddMonoid.End ((↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range) ×
      (↥G1 ⧸ (nsmulAddMonoidHom (α := ↥G1) d).range) ×
        (↥G2 ⧸ (nsmulAddMonoidHom (α := ↥G2) d).range)), ∀ w, (u * v) w = u (v w) :=
    fun _ _ _ => rfl
  obtain ⟨θ, hθ⟩ := exists_lift (F := F)
    (R := AddMonoid.End ((↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range) ×
      (↥G1 ⧸ (nsmulAddMonoidHom (α := ↥G1) d).range) ×
        (↥G2 ⧸ (nsmulAddMonoidHom (α := ↥G2) d).range))) d f (by
    intro a b hab
    refine DFunLike.ext _ _ fun v => ?_
    rw [hmul, hf, hf, AddMonoid.End.zero_apply, map_zero]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show g1 (Additive.ofMul a) (g0 (Additive.ofMul b) v.1) = 0
    induction v.1 using QuotientAddGroup.induction_on with
    | H x =>
      rw [hg0, hg1, QuotientAddGroup.eq_zero_iff]
      refine ⟨0, ?_⟩
      ext
      simp [← mul_assoc, hst a b hab]) (by
    refine DFunLike.ext _ _ fun v => ?_
    rw [AddMonoid.End.natCast_apply, AddMonoid.End.zero_apply]
    exact Prod.ext (nsmul_quot_eq_zero d _)
      (Prod.ext (nsmul_quot_eq_zero d _) (nsmul_quot_eq_zero d _)))
  have hcl : AddSubgroup.closure
      (Set.range fun ab : Fˣ × Fˣ => c (Additive.ofMul ab.1) * c (Additive.ofMul ab.2)) ≤ G2 := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨ab, rfl⟩
    simpa using hc2 _ _ (hc1 (Additive.ofMul ab.2) 1 h1)
  have key : ∀ (z : A) (hz : z ∈ AddSubgroup.closure
      (Set.range fun ab : Fˣ × Fˣ => c (Additive.ofMul ab.1) * c (Additive.ofMul ab.2))),
      θ (π z) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range), 0, 0) =
        (0, 0, ((⟨z, hcl hz⟩ : ↥G2) : ↥G2 ⧸ (nsmulAddMonoidHom (α := ↥G2) d).range)) := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hz
      rw [map_mul, map_mul, hπ, hπ, hθ, hθ, hmul, hf, hf]
      refine Prod.ext rfl (Prod.ext (map_zero _) ?_)
      show g1 (Additive.ofMul a) (g0 (Additive.ofMul b) _) = _
      rw [hg0, hg1]
      congr 1
      ext
      simp
    | zero =>
      rw [map_zero, map_zero, AddMonoid.End.zero_apply]
      rfl
    | add x y hx hy ihx ihy =>
      have e1 : θ (π (x + y)) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range),
          0, 0) =
          θ (π x) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range), 0, 0) +
            θ (π y) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range), 0, 0) := by
        rw [map_add, map_add]
        rfl
      rw [e1, ihx, ihy]
      exact Prod.ext (add_zero 0) (Prod.ext (add_zero 0) (QuotientAddGroup.mk_add _ _ _).symm)
    | neg x hx ih =>
      have e1 : θ (π (-x)) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range),
          0, 0) =
          -θ (π x) (((⟨1, h1⟩ : ↥G0) : ↥G0 ⧸ (nsmulAddMonoidHom (α := ↥G0) d).range), 0, 0) := by
        rw [map_neg, map_neg]
        rfl
      rw [e1, ih]
      exact Prod.ext neg_zero (Prod.ext neg_zero (QuotientAddGroup.mk_neg _ _).symm)
  have h2 := congrArg (fun v => v.2.2) (key y hy)
  rw [h0, map_zero, AddMonoid.End.zero_apply] at h2
  obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff _).mp h2.symm
  refine ⟨w, w.2, ?_⟩
  have := congrArg Subtype.val hw
  simpa using this.symm

 

theorem ker_lemma (L d : ℕ) (π : MilnorK F L →+* MilnorK F d)
    (hπ : ∀ a : Fˣ, π (MilnorK.of L a) = MilnorK.of d a)
    {y : MilnorK F L} (hy : y ∈ MilnorK.grade F L 2) (h0 : π y = 0) :
    ∃ w ∈ MilnorK.grade F L 2, y = d • w := by
  refine ker_generic (MilnorK.grade F L 0) (MilnorK.grade F L 1) (MilnorK.grade F L 2) d
    (MilnorK.ofHom L) (fun a x hx => of_mul_mem_grade L a.toMul hx)
    (fun a x hx => of_mul_mem_grade L a.toMul hx)
    (fun a b hab => by simpa using MilnorK.of_mul_of_eq_zero L a b hab)
    (MilnorK.one_mem_grade_zero F L) π (fun a => by simpa using hπ a) ?_ h0
  refine AddSubgroup.closure_mono ?_ hy
  rintro _ ⟨s, rfl⟩
  exact ⟨(s 0, s 1), by simp [symbol_two]⟩

 

theorem add_mem_symbolLengthBounds_mul {p d N M : ℕ}
    (hN : N ∈ MilnorK.symbolLengthBounds F p 2) (hM : M ∈ MilnorK.symbolLengthBounds F d 2) :
    N + M ∈ MilnorK.symbolLengthBounds F (p * d) 2 := by
  intro x hx
  obtain ⟨π₁, hπ₁⟩ := exists_red (F := F) (p * d) p (dvd_mul_right p d)
  obtain ⟨π₂, hπ₂⟩ := exists_red (F := F) (p * d) d (dvd_mul_left d p)
  have hsum : ∀ {k : ℕ} (s : Fin k → Fin 2 → Fˣ),
      ∑ i, MilnorK.symbol (p * d) (s i) ∈ MilnorK.grade F (p * d) 2 :=
    fun s => AddSubgroup.sum_mem _ fun i _ => MilnorK.symbol_mem_grade F _ (s i)
  obtain ⟨k, hk, s, hs⟩ := hN (π₁ x) (map_mem_grade π₁ hπ₁ hx)
  have hy0 : π₁ (x - ∑ i, MilnorK.symbol (p * d) (s i)) = 0 := by
    rw [map_sub, map_sum, hs]
    simp [map_symbol π₁ hπ₁]
  obtain ⟨z, hz, hyz⟩ := ker_lemma (p * d) p π₁ hπ₁ (sub_mem hx (hsum s)) hy0
  obtain ⟨k', hk', r, hr⟩ := hM (π₂ z) (map_mem_grade π₂ hπ₂ hz)
  have hu0 : π₂ (z - ∑ j, MilnorK.symbol (p * d) (r j)) = 0 := by
    rw [map_sub, map_sum, hr]
    simp [map_symbol π₂ hπ₂]
  obtain ⟨v, -, huv⟩ := ker_lemma (p * d) d π₂ hπ₂ (sub_mem hz (hsum r)) hu0
  have hpu : p • (z - ∑ j, MilnorK.symbol (p * d) (r j)) = 0 := by
    rw [huv, smul_smul, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul]
  let r' : Fin k' → Fin 2 → Fˣ := fun j => Fin.cons ((r j 0) ^ p) (Fin.tail (r j))
  have hpz : p • z = ∑ j, MilnorK.symbol (p * d) (r' j) := by
    rw [smul_sub, sub_eq_zero] at hpu
    rw [hpu, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [r']
    rw [symbol_cons_pow, Fin.cons_self_tail]
  refine ⟨k + k', add_le_add hk hk', Fin.append s r', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← hpz, ← hyz]
  abel

 
theorem mul_mem_symbolLengthBounds_pow {p N : ℕ} (hN : N ∈ MilnorK.symbolLengthBounds F p 2) :
    ∀ t : ℕ, 1 ≤ t → t * N ∈ MilnorK.symbolLengthBounds F (p ^ t) 2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simpa using hN
  | succ t _ ih =>
    have e : (t + 1) * N = N + t * N := by ring
    rw [e, pow_succ']
    exact add_mem_symbolLengthBounds_mul hN ih

end

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1.H2 := by
  intro h1 h2 m hm p t hp ht _
  by_cases hp2 : p = 2
  · subst hp2
    exact mul_mem_symbolLengthBounds_pow (h2 m hm) t ht
  · exact mul_mem_symbolLengthBounds_pow (h1 m hm p hp hp2) t ht

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1
end

section
namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m p : ℕ, p.Prime → ∀ (a : (MvRatFunc (Fin m) ℂ)ˣ)
    (k : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (a : MvRatFunc (Fin m) ℂ))),
    ∀ hk : Algebra.norm (MvRatFunc (Fin m) ℂ) k ≠ 0,
    MilnorK.of p a * MilnorK.of p (Units.mk0 _ hk) = 0

def H2 : Prop := ∀ m d N : ℕ, ∀ Φ : MvPolynomial (Fin N) (MvRatFunc (Fin m) ℂ),
    0 < d → Φ.IsHomogeneous d → d ^ m < N →
    ∃ v : Fin N → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0

namespace MatzriK

open MilnorK

variable {F : Type*} [Field F] (ℓ : ℕ)

theorem nsmul_ell (x : MilnorK F ℓ) : ℓ • x = 0 := by
  rw [nsmul_eq_mul, natCast_eq_zero, zero_mul]

theorem of_pow_ell (u : Fˣ) : of ℓ (u ^ ℓ) = 0 := by
  rw [of_pow, nsmul_ell]

theorem of_add_of_inv (a : Fˣ) : of ℓ a + of ℓ a⁻¹ = 0 := by
  rw [← of_mul, mul_inv_cancel, of_one]

theorem mul_of_inv (x : MilnorK F ℓ) (a : Fˣ) : x * of ℓ a + x * of ℓ a⁻¹ = 0 := by
  rw [← mul_add, of_add_of_inv, mul_zero]

theorem of_inv_mul (x : MilnorK F ℓ) (a : Fˣ) : of ℓ a * x + of ℓ a⁻¹ * x = 0 := by
  rw [← add_mul, of_add_of_inv, zero_mul]

theorem eq_of_add_eq_zero' {x y z : MilnorK F ℓ} (h1 : x + y = 0) (h2 : y + z = 0) : x = z := by
  calc x = x + (y + z) := by rw [h2, add_zero]
    _ = (x + y) + z := by rw [add_assoc]
    _ = z := by rw [h1, zero_add]

theorem eq_zero_of_add_eq_zero_left' {x y : MilnorK F ℓ} (h1 : x + y = 0) (h2 : x = 0) : y = 0 := by
  rw [h2, zero_add] at h1; exact h1

 
theorem of_mul_of_neg_self (a : Fˣ) : of ℓ a * of ℓ (-a) = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of ℓ a * of ℓ b = 0 := of_mul_of_eq_zero ℓ a b (by simp [b])
  have hc : of ℓ a⁻¹ * of ℓ c = 0 := of_mul_of_eq_zero ℓ a⁻¹ c (by simp [c])
  have hc' : of ℓ a * of ℓ c = 0 := by
    have := of_inv_mul ℓ (of ℓ c) a
    rw [hc, add_zero] at this; exact this
  have hc'' : of ℓ a * of ℓ c⁻¹ = 0 :=
    eq_zero_of_add_eq_zero_left' ℓ (mul_of_inv ℓ (of ℓ a) c) hc'
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  rw [hneg, of_mul, mul_add, hb, hc'', add_zero]

 
theorem of_anticomm (a b : Fˣ) : of ℓ a * of ℓ b + of ℓ b * of ℓ a = 0 := by
  have h := of_mul_of_neg_self ℓ (a * b)
  rw [of_mul, add_mul] at h
  have e1 : -(a * b) = (-a) * b := by simp
  have e2 : -(a * b) = a * (-b) := by simp
  have t1 : of ℓ a * of ℓ (-(a * b)) = of ℓ a * of ℓ b := by
    rw [e1, of_mul, mul_add, of_mul_of_neg_self, zero_add]
  have t2 : of ℓ b * of ℓ (-(a * b)) = of ℓ b * of ℓ a := by
    rw [e2, of_mul, mul_add, of_mul_of_neg_self, add_zero]
  rw [t1, t2] at h; exact h

 
theorem of_swap (a b : Fˣ) : of ℓ a * of ℓ b = of ℓ b * of ℓ a⁻¹ :=
  eq_of_add_eq_zero' ℓ (of_anticomm ℓ a b) (mul_of_inv ℓ (of ℓ b) a)

 
theorem of_add_slot (a b e : Fˣ) (h : (a : F) + b = e) :
    of ℓ a * of ℓ b = of ℓ e * of ℓ (-a⁻¹ * b) := by
  have hu : (1 : F) + ((a⁻¹ * b : Fˣ) : F) ≠ 0 := by
    have : (1 : F) + ((a⁻¹ * b : Fˣ) : F) = (a : F)⁻¹ * e := by
      rw [← h]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp
    rw [this]; exact mul_ne_zero (inv_ne_zero a.ne_zero) e.ne_zero
  set u := Units.mk0 _ hu
  have he : e = a * u := by
    ext; simp only [u, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, ← h]
    field_simp
  have hst : of ℓ u * of ℓ (-(a⁻¹ * b)) = 0 :=
    of_mul_of_eq_zero ℓ u _ (by simp [u])
  have e1 : -a⁻¹ * b = -(a⁻¹ * b) := by simp
  rw [he, e1, of_mul, add_mul, hst, add_zero]
  have e2 : -(a⁻¹ * b) = (-a)⁻¹ * b := by simp
  have h0 : of ℓ a * of ℓ (-a)⁻¹ = 0 :=
    eq_zero_of_add_eq_zero_left' ℓ (mul_of_inv ℓ (of ℓ a) (-a)) (of_mul_of_neg_self ℓ a)
  rw [e2, of_mul, mul_add, h0, zero_add]

 
theorem of_shift (a b c d : Fˣ) :
    of ℓ a * of ℓ b + of ℓ c * of ℓ d = of ℓ a * of ℓ (b * d⁻¹) + of ℓ (a * c) * of ℓ d := by
  have h0 : of ℓ a * of ℓ d + of ℓ a * of ℓ d⁻¹ = 0 := mul_of_inv ℓ (of ℓ a) d
  rw [of_mul, of_mul, mul_add, add_mul]
  calc of ℓ a * of ℓ b + of ℓ c * of ℓ d
      = of ℓ a * of ℓ b + of ℓ c * of ℓ d + (of ℓ a * of ℓ d + of ℓ a * of ℓ d⁻¹) := by
        rw [h0, add_zero]
    _ = of ℓ a * of ℓ b + of ℓ a * of ℓ d⁻¹ + (of ℓ a * of ℓ d + of ℓ c * of ℓ d) := by abel

 
theorem of_pow_mul_left (u a : Fˣ) (b : MilnorK F ℓ) : of ℓ (u ^ ℓ * a) * b = of ℓ a * b := by
  rw [of_mul, of_pow_ell, zero_add]

end MatzriK

namespace MatzriN

open Polynomial

variable {F : Type*} [Field F] (p : ℕ)

 

theorem exists_normPoly (hp : 0 < p) (a : F) : ∃ Φ : MvPolynomial (Fin p) F, Φ.IsHomogeneous p ∧
    ∀ c : Fin p → F, MvPolynomial.eval c Φ = Algebra.norm F
      (∑ l : Fin p, c l • (AdjoinRoot.root (X ^ p - C a)) ^ (l : ℕ)) := by
  set B := AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hp.ne') with hB
  have hdim : B.dim = p := by
    rw [hB, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  set M : Matrix (Fin B.dim) (Fin B.dim) (MvPolynomial (Fin p) F) := Matrix.of fun i j ↦
    ∑ l : Fin p, MvPolynomial.X l * MvPolynomial.C (Algebra.leftMulMatrix B.basis
      ((AdjoinRoot.root (X ^ p - C a)) ^ (l : ℕ)) i j) with hM
  refine ⟨M.det, ?_, ?_⟩
  · have key : M.det.IsHomogeneous B.dim := by
      rw [Matrix.det_apply']
      apply MvPolynomial.IsHomogeneous.sum
      intro σ _
      have h0 : MvPolynomial.IsHomogeneous
          ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin p) F)) 0 := by
        rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin p) F)]
        exact MvPolynomial.isHomogeneous_C _ _
      have h1 := MvPolynomial.IsHomogeneous.prod (s := Finset.univ)
        (φ := fun i : Fin B.dim ↦ M (σ i) i) (n := fun _ ↦ 1) (by
        intro i _
        simp only [hM, Matrix.of_apply]
        apply MvPolynomial.IsHomogeneous.sum
        intro l _
        simpa using (MvPolynomial.isHomogeneous_X F l).mul (MvPolynomial.isHomogeneous_C _ _))
      simpa using h0.mul h1
    convert key using 1
    exact hdim.symm
  · intro c
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det B.basis]
    congr 1
    ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]

theorem norm_zero' (hp : 0 < p) (a : F) : Algebra.norm F
    (∑ l : Fin p, (0 : Fin p → F) l • (AdjoinRoot.root (X ^ p - C a)) ^ (l : ℕ)) = 0 := by
  set B := AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hp.ne')
  have hdeg : (X ^ p - C a).degree ≠ 0 := by
    rw [degree_X_pow_sub_C hp]; exact_mod_cast hp.ne'
  haveI : Nontrivial (AdjoinRoot (X ^ p - C a)) := AdjoinRoot.nontrivial _ hdeg
  letI := Module.Free.of_basis B.basis
  letI := B.finite
  simp

 
theorem norm_eq_zero' (hp : p.Prime) (a : F) (ha : ∀ b : F, b ^ p ≠ a) (c : Fin p → F)
    (h : Algebra.norm F (∑ l : Fin p, c l • (AdjoinRoot.root (X ^ p - C a)) ^ (l : ℕ)) = 0) :
    c = 0 := by
  haveI : Fact (Irreducible (X ^ p - C a)) := ⟨X_pow_sub_C_irreducible_of_prime hp ha⟩
  have hp0 := hp.pos
  set B := AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hp0.ne') with hB
  letI := Module.Free.of_basis B.basis
  letI := B.finite
  have he := (Algebra.norm_eq_zero_iff).mp h
  have hli := B.basis.linearIndependent
  have hd : B.dim = p := by rw [hB, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  rw [Fintype.linearIndependent_iff] at hli
  funext l
  have := hli (fun i ↦ c (Fin.cast hd i)) (by
    rw [← he]
    refine Fintype.sum_equiv (finCongr hd) _ _ fun i ↦ ?_
    rw [PowerBasis.coe_basis]
    simp only [hB, AdjoinRoot.powerBasis'_gen]
    rfl)
  simpa using this (Fin.cast hd.symm l)

end MatzriN

namespace MatzriR

open MilnorK MatzriK

variable {F : Type*} [Field F] (p : ℕ)

theorem SumLE_zero : ∃ l : List (Fˣ × Fˣ), l.length ≤ 0 ∧
    (0 : MilnorK F p) = (l.map fun q ↦ of p q.1 * of p q.2).sum := ⟨[], le_rfl, rfl⟩

theorem SumLE_mono {k k' : ℕ} {x : MilnorK F p}
    (h : ∃ l : List (Fˣ × Fˣ), l.length ≤ k ∧ x = (l.map fun q ↦ of p q.1 * of p q.2).sum)
    (hk : k ≤ k') :
    ∃ l : List (Fˣ × Fˣ), l.length ≤ k' ∧ x = (l.map fun q ↦ of p q.1 * of p q.2).sum :=
  let ⟨l, hl, hx⟩ := h; ⟨l, hl.trans hk, hx⟩

theorem SumLE_add {k k' : ℕ} {x y : MilnorK F p}
    (hx : ∃ l : List (Fˣ × Fˣ), l.length ≤ k ∧ x = (l.map fun q ↦ of p q.1 * of p q.2).sum)
    (hy : ∃ l : List (Fˣ × Fˣ), l.length ≤ k' ∧ y = (l.map fun q ↦ of p q.1 * of p q.2).sum) :
    ∃ l : List (Fˣ × Fˣ), l.length ≤ k + k' ∧ x + y = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨l', hl', rfl⟩ := hy
  exact ⟨l ++ l', by rw [List.length_append]; omega, by simp⟩

theorem SumLE_add_sym {k : ℕ} {x : MilnorK F p}
    (hx : ∃ l : List (Fˣ × Fˣ), l.length ≤ k ∧ x = (l.map fun q ↦ of p q.1 * of p q.2).sum)
    (u v : Fˣ) : ∃ l : List (Fˣ × Fˣ), l.length ≤ k + 1 ∧
      x + of p u * of p v = (l.map fun q ↦ of p q.1 * of p q.2).sum :=
  SumLE_add p hx ⟨[(u, v)], le_rfl, by simp⟩

theorem S_SumLE (a b : ℕ → Fˣ) (t : ℕ) : ∃ l : List (Fˣ × Fˣ), l.length ≤ t ∧
    ∑ j ∈ Finset.range t, of p (a j) * of p (b j) = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  induction t with
  | zero => exact ⟨[], le_rfl, by simp⟩
  | succ t ih =>
    rw [Finset.sum_range_succ]
    exact SumLE_add_sym p ih _ _

theorem Ico_SumLE (a b : ℕ → Fˣ) (lo : ℕ) : ∀ hi, lo ≤ hi →
    ∃ l : List (Fˣ × Fˣ), l.length ≤ hi - lo ∧
      ∑ j ∈ Finset.Ico lo hi, of p (a j) * of p (b j) = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  intro hi hle
  induction hi, hle using Nat.le_induction with
  | base => exact ⟨[], by simp, by simp⟩
  | succ hi hle ih =>
    rw [Finset.sum_Ico_succ_top hle, show hi + 1 - lo = (hi - lo) + 1 by omega]
    exact SumLE_add_sym p ih _ _

theorem helper (hp : 0 < p) (f : F) (N : ℕ → F) (hN0 : N 0 = f ^ p) (t : ℕ)
    (x : MilnorK F p)
    (hx : ∃ l : List (Fˣ × Fˣ), l.length ≤ t - 1 ∧ x = (l.map fun q ↦ of p q.1 * of p q.2).sum)
    (h : N t ≠ 0) (z : Fˣ) : ∃ l : List (Fˣ × Fˣ), l.length ≤ t ∧
      x + of p (Units.mk0 _ h) * of p z = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  cases t with
  | zero =>
    have hf : f ≠ 0 := by
      intro hf; apply h; rw [hN0, hf, zero_pow hp.ne']
    have e : Units.mk0 (N 0) h = (Units.mk0 f hf) ^ p := by
      ext; simp [hN0]
    rw [e, of_pow_ell, zero_mul, add_zero]
    simpa using hx
  | succ s =>
    simpa using SumLE_add_sym p hx (Units.mk0 _ h) z

 
theorem slot (hp : 0 < p) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (a b : ℕ → Fˣ) (f : F) (c : ℕ → Fin p → F) (N : ℕ → F) (hN0 : N 0 = f ^ p)
    (hNs : ∀ t, N (t + 1) = N t * a t + nrm (a t) (c t) * b t) :
    ∀ t (h : N t ≠ 0), ∃ x, (∃ l : List (Fˣ × Fˣ), l.length ≤ t - 1 ∧
        x = (l.map fun q ↦ of p q.1 * of p q.2).sum) ∧
      ∃ e : Fˣ, ∑ j ∈ Finset.range t, of p (a j) * of p (b j) =
        x + of p (Units.mk0 _ h) * of p e := by
  intro t
  induction t with
  | zero =>
    intro h
    exact ⟨0, ⟨[], le_rfl, rfl⟩, 1, by simp⟩
  | succ t ih =>
    intro h
    have hval := hNs t
    have hS : ∑ j ∈ Finset.range (t + 1), of p (a j) * of p (b j) =
        ∑ j ∈ Finset.range t, of p (a j) * of p (b j) + of p (a t) * of p (b t) :=
      Finset.sum_range_succ _ _
    by_cases hn : nrm (a t) (c t) = 0
    · have hN' : N t ≠ 0 := by
        intro h0; apply h; rw [hval, h0, hn]; ring
      obtain ⟨x', hx', e', he'⟩ := ih hN'
      have hu : Units.mk0 _ h = Units.mk0 _ hN' * a t := by
        ext; simp [hval, hn]
      refine ⟨x' + of p (Units.mk0 _ hN') * of p (e' * (b t)⁻¹), ?_, b t, ?_⟩
      · rw [Nat.add_sub_cancel]; exact helper p hp f N hN0 t x' hx' hN' _
      · rw [hS, he', add_assoc, of_shift, hu, add_assoc]
    · have hrel' : of p (a t) * of p (b t) = of p (a t) * of p (Units.mk0 _ hn * b t) := by
        rw [of_mul, mul_add, hrel (a t) (c t) hn, zero_add]
      set b' := Units.mk0 _ hn * b t with hb'
      by_cases hN0' : N t = 0
      · have hu : Units.mk0 _ h = b' := by
          ext; simp [hval, hN0', b']
        refine ⟨∑ j ∈ Finset.range t, of p (a j) * of p (b j), ?_, (a t)⁻¹, ?_⟩
        · rw [Nat.add_sub_cancel]; exact S_SumLE p a b t
        · rw [hS, hrel', of_swap, hu]
      · obtain ⟨x', hx', e', he'⟩ := ih hN0'
        have hsum : ((Units.mk0 _ hN0' * a t : Fˣ) : F) + b' = Units.mk0 _ h := by
          simp [hval, b']
        refine ⟨x' + of p (Units.mk0 _ hN0') * of p (e' * b'⁻¹), ?_,
          -(Units.mk0 _ hN0' * a t)⁻¹ * b', ?_⟩
        · rw [Nat.add_sub_cancel]; exact helper p hp f N hN0 t x' hx' hN0' _
        · rw [hS, he', hrel', add_assoc, of_shift, of_add_slot p _ _ _ hsum, add_assoc]

 
theorem zero_reduce (hp : p.Prime) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (hzero : ∀ a : F, nrm a 0 = 0)
    (hnd : ∀ a : F, (∀ u : F, u ^ p ≠ a) → ∀ c, nrm a c = 0 → c = 0)
    (a b : ℕ → Fˣ) (t : ℕ) (hpow : ∀ j < t, ∀ u : F, u ^ p ≠ a j) (f : F) (c : ℕ → Fin p → F)
    (hnt : f ≠ 0 ∨ ∃ j < t, c j ≠ 0)
    (h0 : Nat.rec (motive := fun _ ↦ F) (f ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c s) * b s) t = 0) :
    ∃ l : List (Fˣ × Fˣ), l.length ≤ t - 1 ∧
      ∑ j ∈ Finset.range t, of p (a j) * of p (b j) = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  classical
  have hp0 := hp.pos
  let Q : ℕ → Prop := fun s ↦ ∃ (f' : F) (c' : ℕ → Fin p → F),
    (f' ≠ 0 ∨ ∃ j < s, c' j ≠ 0) ∧ Nat.rec (motive := fun _ ↦ F) (f' ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c' s) * b s) s = 0
  have hQ : ∃ s, Q s := ⟨t, f, c, hnt, h0⟩
  have hle : Nat.find hQ ≤ t := Nat.find_min' hQ ⟨f, c, hnt, h0⟩
  obtain ⟨f', c', hnt', h0'⟩ := Nat.find_spec hQ
  have ht'0 : Nat.find hQ ≠ 0 := by
    intro h; rw [h] at hnt' h0'
    rcases hnt' with hf | ⟨j, hj, _⟩
    · exact hf (pow_eq_zero_iff hp0.ne' |>.mp h0')
    · omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ht'0
  rw [hu] at hnt' h0'
  set N : ℕ → F := fun s ↦ Nat.rec (motive := fun _ ↦ F) (f' ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c' s) * b s) s with hNdef
  have hN0 : N 0 = f' ^ p := rfl
  have hNs : ∀ s, N (s + 1) = N s * a s + nrm (a s) (c' s) * b s := fun _ ↦ rfl
  have h0u : N (u + 1) = 0 := h0'
  have hpu : ∀ v : F, v ^ p ≠ a u := hpow u (by omega)
  have htriv : ∀ s, (∀ j < s, c' j = 0) → f' = 0 → N s = 0 := by
    intro s
    induction s with
    | zero => intro _ hf; rw [hN0, hf, zero_pow hp0.ne']
    | succ s ih =>
      intro hc hf
      rw [hNs, ih (fun j hj ↦ hc j (by omega)) hf, hc s (by omega), hzero]; ring
  have hpre : f' ≠ 0 ∨ ∃ j < u, c' j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hf0, hc0⟩ := hcon
    have hz := htriv u hc0 hf0
    rw [hNs, hz, zero_mul, zero_add] at h0u
    have hn : nrm (a u) (c' u) = 0 := (mul_eq_zero.mp h0u).resolve_right (b u).ne_zero
    have hcu := hnd (a u) hpu _ hn
    rcases hnt' with hf | ⟨j, hj, hcj⟩
    · exact hf hf0
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hcj (hc0 j hj')
      · exact hcj hcu
  have hNu : N u ≠ 0 := by
    intro hz
    exact Nat.find_min hQ (show u < Nat.find hQ by omega) ⟨f', c', hpre, hz⟩
  obtain ⟨x, hx, e, he⟩ := slot p hp0 nrm hrel a b f' c' N hN0 hNs u hNu
  have hn : nrm (a u) (c' u) ≠ 0 := by
    intro hn; rw [hNs, hn, zero_mul, add_zero] at h0u
    exact hNu ((mul_eq_zero.mp h0u).resolve_right (a u).ne_zero)
  have hrel' : of p (a u) * of p (b u) = of p (a u) * of p (Units.mk0 _ hn * b u) := by
    rw [of_mul, mul_add, hrel (a u) (c' u) hn, zero_add]
  have hneg : Units.mk0 _ hn * b u = -(Units.mk0 _ hNu * a u) := by
    ext
    have := h0u
    rw [hNs] at this
    simp only [Units.val_mul, Units.val_mk0, Units.val_neg]
    linear_combination this
  have hSu1 : ∑ j ∈ Finset.range (u + 1), of p (a j) * of p (b j) =
      x + of p (Units.mk0 _ hNu) * of p (e * (Units.mk0 _ hn * b u)⁻¹) := by
    rw [Finset.sum_range_succ, he, hrel', add_assoc, of_shift, hneg, of_mul_of_neg_self, add_zero]
  have hA := helper p hp0 f' N hN0 u x hx hNu (e * (Units.mk0 _ hn * b u)⁻¹)
  rw [← hSu1] at hA
  have hsplit : ∑ j ∈ Finset.range t, of p (a j) * of p (b j) =
      ∑ j ∈ Finset.range (u + 1), of p (a j) * of p (b j) +
      ∑ j ∈ Finset.Ico (u + 1) t, of p (a j) * of p (b j) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [hsplit]
  exact SumLE_mono p (SumLE_add p hA (Ico_SumLE p a b (u + 1) t (by omega))) (by omega)

end MatzriR

namespace MatzriR

open MilnorK MatzriK

variable {F : Type*} [Field F] (p : ℕ)

theorem closed_form (a b : ℕ → Fˣ) (nrm : F → (Fin p → F) → F) (f : F) (c : ℕ → Fin p → F) :
    ∀ s, Nat.rec (motive := fun _ ↦ F) (f ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c s) * b s) s =
      f ^ p * ∏ i ∈ Finset.range s, (a i : F) +
        ∑ j ∈ Finset.range s, nrm (a j) (c j) * b j * ∏ i ∈ Finset.Ico (j + 1) s, (a i : F) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    show (Nat.rec (motive := fun _ ↦ F) (f ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c s) * b s) s) * a s + nrm (a s) (c s) * b s = _
    rw [ih, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      add_mul, Finset.sum_mul]
    have : ∀ j ∈ Finset.range s, nrm (a j) (c j) * b j * (∏ i ∈ Finset.Ico (j + 1) s, (a i : F)) * a s =
        nrm (a j) (c j) * b j * ∏ i ∈ Finset.Ico (j + 1) (s + 1), (a i : F) := by
      intro j hj
      rw [Finset.prod_Ico_succ_top (by simp at hj; omega)]; ring
    rw [Finset.sum_congr rfl this]; ring

theorem count_reduce (hp : p.Prime) (m : ℕ) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (hzero : ∀ a : F, nrm a 0 = 0)
    (hnd : ∀ a : F, (∀ u : F, u ^ p ≠ a) → ∀ c, nrm a c = 0 → c = 0)
    (hpoly : ∀ a : F, ∃ Φ : MvPolynomial (Fin p) F, Φ.IsHomogeneous p ∧
      ∀ c, MvPolynomial.eval c Φ = nrm a c)
    (hT : ∀ (N : ℕ) (Φ : MvPolynomial (Fin N) F), Φ.IsHomogeneous p → p ^ m < N →
      ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0)
    (a b : ℕ → Fˣ) (t : ℕ) (ht : p ^ m < t * p + 1) (hpow : ∀ j < t, ∀ u : F, u ^ p ≠ a j) :
    ∃ l : List (Fˣ × Fˣ), l.length ≤ t - 1 ∧
      ∑ j ∈ Finset.range t, of p (a j) * of p (b j) = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  classical
  choose Ψ hΨh hΨe using hpoly
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : MvPolynomial (Option (Fin t × Fin p)) F, Φ =
      MvPolynomial.C (∏ i ∈ Finset.range t, (a i : F)) * MvPolynomial.X none ^ p +
      ∑ j : Fin t, MvPolynomial.C ((b j : F) * ∏ i ∈ Finset.Ico ((j : ℕ) + 1) t, (a i : F)) *
        MvPolynomial.rename (fun l ↦ some (j, l)) (Ψ (a j : F)) := ⟨_, rfl⟩
  have h1 : (MvPolynomial.C (∏ i ∈ Finset.range t, (a i : F)) * MvPolynomial.X none ^ p :
      MvPolynomial (Option (Fin t × Fin p)) F).IsHomogeneous p := by
    have := (MvPolynomial.isHomogeneous_C (Option (Fin t × Fin p)) (∏ i ∈ Finset.range t, (a i : F))).mul
      ((MvPolynomial.isHomogeneous_X F (none : Option (Fin t × Fin p))).pow p)
    rwa [zero_add, one_mul] at this
  have h2 : (∑ j : Fin t, MvPolynomial.C ((b j : F) * ∏ i ∈ Finset.Ico ((j : ℕ) + 1) t, (a i : F)) *
      MvPolynomial.rename (fun l ↦ (some (j, l) : Option (Fin t × Fin p))) (Ψ (a j : F))).IsHomogeneous p := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have := (MvPolynomial.isHomogeneous_C (Option (Fin t × Fin p))
      ((b j : F) * ∏ i ∈ Finset.Ico ((j : ℕ) + 1) t, (a i : F))).mul
      ((hΨh (a j : F)).rename_isHomogeneous (f := fun l ↦ (some (j, l) : Option (Fin t × Fin p))))
    rwa [zero_add] at this
  have hΦ : Φ.IsHomogeneous p := by rw [hΦdef]; exact h1.add h2
  set e := Fintype.equivFin (Option (Fin t × Fin p))
  have hcard : Fintype.card (Option (Fin t × Fin p)) = t * p + 1 := by simp
  obtain ⟨v, hv0, hv⟩ := hT _ (MvPolynomial.rename e Φ) hΦ.rename_isHomogeneous
    (by rw [hcard]; exact ht)
  rw [MvPolynomial.eval_rename] at hv
  set w : Option (Fin t × Fin p) → F := v ∘ e with hw
  set f := w none
  set c : ℕ → Fin p → F := fun j l ↦ if h : j < t then w (some (⟨j, h⟩, l)) else 0 with hc
  have hcj : ∀ j : Fin t, c j = fun l ↦ w (some (j, l)) := by
    intro j; funext l; simp [hc, j.isLt]
  have hval : Nat.rec (motive := fun _ ↦ F) (f ^ p)
      (fun s acc ↦ acc * a s + nrm (a s) (c s) * b s) t = 0 := by
    rw [closed_form, ← hv, hΦdef]
    simp only [map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, hΨe]
    rw [Finset.sum_range (fun j ↦ nrm (a j) (c j) * b j * ∏ i ∈ Finset.Ico (j + 1) t, (a i : F))]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcj j]
      simp only [Function.comp_def]
      ring
  have hnt : f ≠ 0 ∨ ∃ j < t, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hc0⟩ := hcon
    apply hv0
    funext i
    obtain ⟨i', rfl⟩ := e.surjective i
    show w i' = 0
    rcases i' with _ | ⟨j, l⟩
    · exact hf
    · have := congrFun (hc0 j j.isLt) l
      rw [hcj j] at this
      exact this
  exact zero_reduce p hp nrm hrel hzero hnd a b t hpow f c hnt hval

end MatzriR

namespace MatzriR

open MilnorK MatzriK

variable {F : Type*} [Field F] (p : ℕ)

theorem list_sum_range (l : List (Fˣ × Fˣ)) :
    (l.map fun q ↦ of p q.1 * of p q.2).sum = ∑ j ∈ Finset.range l.length,
      of p (l.getD j (1, 1)).1 * of p (l.getD j (1, 1)).2 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem reduce_one (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (hzero : ∀ a : F, nrm a 0 = 0)
    (hnd : ∀ a : F, (∀ u : F, u ^ p ≠ a) → ∀ c, nrm a c = 0 → c = 0)
    (hpoly : ∀ a : F, ∃ Φ : MvPolynomial (Fin p) F, Φ.IsHomogeneous p ∧
      ∀ c, MvPolynomial.eval c Φ = nrm a c)
    (hT : ∀ (N : ℕ) (Φ : MvPolynomial (Fin N) F), Φ.IsHomogeneous p → p ^ m < N →
      ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0)
    (l : List (Fˣ × Fˣ)) (hl : l.length = p ^ (m - 1)) :
    ∃ l' : List (Fˣ × Fˣ), l'.length ≤ p ^ (m - 1) - 1 ∧
      (l.map fun q ↦ of p q.1 * of p q.2).sum = (l'.map fun q ↦ of p q.1 * of p q.2).sum := by
  classical
  by_cases hpw : ∃ q ∈ l, ∃ u : F, u ^ p = q.1
  · obtain ⟨q, hq, u, hu⟩ := hpw
    have hu0 : u ≠ 0 := by
      intro h0; apply q.1.ne_zero; rw [← hu, h0, zero_pow hp.pos.ne']
    have hq0 : of p q.1 * of p q.2 = 0 := by
      have : q.1 = (Units.mk0 u hu0) ^ p := by ext; simp [hu]
      rw [this, of_pow_ell, zero_mul]
    refine ⟨l.erase q, by rw [List.length_erase_of_mem hq, hl], ?_⟩
    have hperm := ((List.perm_cons_erase hq).map fun q ↦ of p q.1 * of p q.2).sum_eq
    rw [hperm, List.map_cons, List.sum_cons, hq0, zero_add]
  · push Not at hpw
    have hpow : ∀ j < l.length, ∀ u : F, u ^ p ≠ (l.getD j (1, 1)).1 := by
      intro j hj u
      rw [List.getD_eq_getElem _ _ hj]
      exact hpw _ (List.getElem_mem hj) u
    have ht : p ^ m < l.length * p + 1 := by
      rw [hl, ← pow_succ, Nat.sub_add_cancel hm]; omega
    obtain ⟨l', hl', he⟩ := count_reduce p hp m nrm hrel hzero hnd hpoly hT
      (fun j ↦ (l.getD j (1, 1)).1) (fun j ↦ (l.getD j (1, 1)).2) l.length ht hpow
    refine ⟨l', by rw [← hl]; exact hl', ?_⟩
    rw [list_sum_range, he]

theorem main_bound (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (hzero : ∀ a : F, nrm a 0 = 0)
    (hnd : ∀ a : F, (∀ u : F, u ^ p ≠ a) → ∀ c, nrm a c = 0 → c = 0)
    (hpoly : ∀ a : F, ∃ Φ : MvPolynomial (Fin p) F, Φ.IsHomogeneous p ∧
      ∀ c, MvPolynomial.eval c Φ = nrm a c)
    (hT : ∀ (N : ℕ) (Φ : MvPolynomial (Fin N) F), Φ.IsHomogeneous p → p ^ m < N →
      ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0) :
    ∀ n (l : List (Fˣ × Fˣ)), l.length = n → ∃ l' : List (Fˣ × Fˣ),
      l'.length ≤ p ^ (m - 1) - 1 ∧
      (l.map fun q ↦ of p q.1 * of p q.2).sum = (l'.map fun q ↦ of p q.1 * of p q.2).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    have hK : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.pos
    by_cases hn : n ≤ p ^ (m - 1) - 1
    · exact ⟨l, by omega, rfl⟩
    · set K := p ^ (m - 1)
      have htake : (l.take K).length = K := by rw [List.length_take]; omega
      obtain ⟨l₁, hl₁, he₁⟩ := reduce_one p hp m hm nrm hrel hzero hnd hpoly hT (l.take K) htake
      have hlen : (l₁ ++ l.drop K).length < n := by
        rw [List.length_append, List.length_drop]; omega
      obtain ⟨l', hl', he'⟩ := ih _ hlen (l₁ ++ l.drop K) rfl
      refine ⟨l', hl', ?_⟩
      rw [← he', ← List.take_append_drop K l, List.map_append, List.sum_append, he₁,
        List.take_append_drop, List.map_append, List.sum_append]

theorem list_sum_neg (l : List (Fˣ × Fˣ)) :
    ((l.map fun q ↦ (q.1⁻¹, q.2)).map fun q ↦ of p q.1 * of p q.2).sum +
      (l.map fun q ↦ of p q.1 * of p q.2).sum = 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : of p q.1⁻¹ * of p q.2 + of p q.1 * of p q.2 = 0 := by
      rw [add_comm]; exact of_inv_mul p (of p q.2) q.1
    calc of p q.1⁻¹ * of p q.2 + ((l.map fun q ↦ (q.1⁻¹, q.2)).map fun q ↦ of p q.1 * of p q.2).sum +
          (of p q.1 * of p q.2 + (l.map fun q ↦ of p q.1 * of p q.2).sum)
        = (of p q.1⁻¹ * of p q.2 + of p q.1 * of p q.2) +
          (((l.map fun q ↦ (q.1⁻¹, q.2)).map fun q ↦ of p q.1 * of p q.2).sum +
            (l.map fun q ↦ of p q.1 * of p q.2).sum) := by abel
      _ = 0 := by rw [h1, ih, add_zero]

theorem grade_sum (x : MilnorK F p) (hx : x ∈ MilnorK.grade F p 2) :
    ∃ l : List (Fˣ × Fˣ), x = (l.map fun q ↦ of p q.1 * of p q.2).sum := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact ⟨[(s 0, s 1)], by simp [MilnorK.symbol, List.ofFn_succ]⟩
  | zero => exact ⟨[], by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨l, rfl⟩ := hy
    obtain ⟨l', rfl⟩ := hz
    exact ⟨l ++ l', by simp⟩
  | neg y _ hy =>
    obtain ⟨l, rfl⟩ := hy
    exact ⟨l.map fun q ↦ (q.1⁻¹, q.2), (eq_neg_of_add_eq_zero_left (list_sum_neg p l)).symm⟩

theorem list_sum_symbol (l : List (Fˣ × Fˣ)) :
    (l.map fun q ↦ of p q.1 * of p q.2).sum =
      ∑ i : Fin l.length, MilnorK.symbol p ![(l.get i).1, (l.get i).2] := by
  rw [← Fin.sum_univ_fun_getElem]
  simp [MilnorK.symbol_pair]

theorem bound_of (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) (nrm : F → (Fin p → F) → F)
    (hrel : ∀ (a : Fˣ) (c : Fin p → F) (h : nrm a c ≠ 0), of p a * of p (Units.mk0 _ h) = 0)
    (hzero : ∀ a : F, nrm a 0 = 0)
    (hnd : ∀ a : F, (∀ u : F, u ^ p ≠ a) → ∀ c, nrm a c = 0 → c = 0)
    (hpoly : ∀ a : F, ∃ Φ : MvPolynomial (Fin p) F, Φ.IsHomogeneous p ∧
      ∀ c, MvPolynomial.eval c Φ = nrm a c)
    (hT : ∀ (N : ℕ) (Φ : MvPolynomial (Fin N) F), Φ.IsHomogeneous p → p ^ m < N →
      ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0) :
    p ^ (m - 1) - 1 ∈ MilnorK.symbolLengthBounds F p 2 := by
  intro x hx
  obtain ⟨l, rfl⟩ := grade_sum p x hx
  obtain ⟨l', hl', he⟩ := main_bound p hp m hm nrm hrel hzero hnd hpoly hT _ l rfl
  exact ⟨l'.length, hl', fun i ↦ ![(l'.get i).1, (l'.get i).2], by rw [he, list_sum_symbol]⟩

end MatzriR

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1.H1 := by
  intro hN hTL m hm p hp _
  have hp0 := hp.pos
  exact MatzriR.bound_of p hp m hm
    (fun a c ↦ Algebra.norm (MvRatFunc (Fin m) ℂ)
      (∑ l : Fin p, c l • (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C a)) ^ (l : ℕ)))
    (fun a c h ↦ hN m p hp a _ h)
    (fun a ↦ MatzriN.norm_zero' p hp0 a)
    (fun a ha c h ↦ MatzriN.norm_eq_zero' p hp a ha c h)
    (fun a ↦ MatzriN.exists_normPoly p hp0 a)
    (fun N Φ hΦ hN' ↦ hTL m p N Φ hp0 hΦ hN')

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1
end

section
namespace CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H1
section
namespace OMA.P_MilnorK_Norm

open Polynomial

 

section K2Def

 
private inductive K2Gen (F : Type*) [Field F] (p : ℕ) : FreeAbelianGroup (Fˣ × Fˣ) → Prop
  | mul_left (a b c : Fˣ) :
      K2Gen F p (FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c))
  | mul_right (a b c : Fˣ) :
      K2Gen F p (FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c))
  | tors (a b : Fˣ) :
      K2Gen F p (p • FreeAbelianGroup.of (a, b))
  | steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
      K2Gen F p (FreeAbelianGroup.of (a, b))

 
private def K2Rel (F : Type*) [Field F] (p : ℕ) : AddSubgroup (FreeAbelianGroup (Fˣ × Fˣ)) :=
  AddSubgroup.closure {x | K2Gen F p x}

 
private abbrev K2 (F : Type*) [Field F] (p : ℕ) : Type _ :=
  FreeAbelianGroup (Fˣ × Fˣ) ⧸ K2Rel F p

 
private def sym (F : Type*) [Field F] (p : ℕ) (a b : Fˣ) : K2 F p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (a, b))

variable {F : Type*} [Field F] {p : ℕ}

private lemma sym_mul_left (a b c : Fˣ) :
    sym F p (a * b) c = sym F p a c + sym F p b c := by
  have hmem : FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_left a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p (a * b) c - sym F p a c - sym F p b c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_mul_right (a b c : Fˣ) :
    sym F p a (b * c) = sym F p a b + sym F p a c := by
  have hmem : FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_right a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p a (b * c) - sym F p a b - sym F p a c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_nsmul_p (a b : Fˣ) : p • sym F p a b = 0 := by
  have hmem : p • FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.tors a b)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private lemma sym_steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
    sym F p a b = 0 := by
  have hmem : FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.steinberg a b h)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private lemma K2_nsmul_p (x : K2 F p) : p • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of ab => exact sym_nsmul_p ab.1 ab.2
    | neg ab _ =>
      change p • (-sym F p ab.1 ab.2) = 0
      have h := nsmul_add (-sym F p ab.1 ab.2) (sym F p ab.1 ab.2) p
      rw [neg_add_cancel, nsmul_zero, sym_nsmul_p, add_zero] at h
      exact h.symm
    | add z₁ z₂ ih₁ ih₂ =>
      rw [QuotientAddGroup.mk_add, nsmul_add, ih₁, ih₂, add_zero]

private lemma sym_one_left (b : Fˣ) : sym F p 1 b = 0 := by
  have h := sym_mul_left (F := F) (p := p) 1 1 b
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_one_right (a : Fˣ) : sym F p a 1 = 0 := by
  have h := sym_mul_right (F := F) (p := p) a 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_inv_left (a b : Fˣ) : sym F p a⁻¹ b = -sym F p a b := by
  have h := sym_mul_left (F := F) (p := p) a a⁻¹ b
  rw [mul_inv_cancel, sym_one_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_inv_right (a b : Fˣ) : sym F p a b⁻¹ = -sym F p a b := by
  have h := sym_mul_right (F := F) (p := p) a b b⁻¹
  rw [mul_inv_cancel, sym_one_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_pow_left (a b : Fˣ) (n : ℕ) : sym F p (a ^ n) b = n • sym F p a b := by
  induction n with
  | zero => simp [sym_one_left]
  | succ n ih => rw [pow_succ, sym_mul_left, ih, succ_nsmul]

private lemma sym_pow_right (a b : Fˣ) (n : ℕ) : sym F p a (b ^ n) = n • sym F p a b := by
  induction n with
  | zero => simp [sym_one_right]
  | succ n ih => rw [pow_succ, sym_mul_right, ih, succ_nsmul]

private lemma sym_zpow_left (a b : Fˣ) (n : ℤ) : sym F p (a ^ n) b = n • sym F p a b := by
  cases n with
  | ofNat n => simpa using sym_pow_left a b n
  | negSucc n =>
    rw [zpow_negSucc, sym_inv_left, sym_pow_left, negSucc_zsmul]

private lemma sym_zpow_right (a b : Fˣ) (n : ℤ) : sym F p a (b ^ n) = n • sym F p a b := by
  cases n with
  | ofNat n => simpa using sym_pow_right a b n
  | negSucc n =>
    rw [zpow_negSucc, sym_inv_right, sym_pow_right, negSucc_zsmul]

private lemma sym_pow_p_left (a b : Fˣ) : sym F p (a ^ p) b = 0 := by
  rw [sym_pow_left, sym_nsmul_p]

private lemma sym_pow_p_right (a b : Fˣ) : sym F p a (b ^ p) = 0 := by
  rw [sym_pow_right, sym_nsmul_p]

private lemma sym_neg_self (a : Fˣ) : sym F p a (-a) = 0 := by
  by_cases ha : a = 1
  · subst ha; exact sym_one_left (-1)
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : sym F p a b = 0 := sym_steinberg a b (by simp [b])
  have hc : sym F p a⁻¹ c = 0 := sym_steinberg a⁻¹ c (by simp [c])
  have hc' : sym F p a c = 0 := by rw [sym_inv_left, neg_eq_zero] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    have ha1 : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp; ring
  rw [hneg, sym_mul_right, sym_inv_right, hb, hc', neg_zero, add_zero]

private lemma sym_anticomm (a b : Fˣ) : sym F p a b + sym F p b a = 0 := by
  have h := sym_neg_self (F := F) (p := p) (a * b)
  rw [sym_mul_left] at h
  have t1 : sym F p a (-(a * b)) = sym F p a b := by
    rw [show -(a * b) = (-a) * b by simp, sym_mul_right, sym_neg_self, zero_add]
  have t2 : sym F p b (-(a * b)) = sym F p b a := by
    rw [show -(a * b) = a * (-b) by simp, sym_mul_right, sym_neg_self, add_zero]
  rw [t1, t2] at h; exact h

private lemma sym_swap (a b : Fˣ) : sym F p a b = -sym F p b a :=
  eq_neg_of_add_eq_zero_left (sym_anticomm a b)

private lemma sym_neg_one_right (hneg : ∃ u : Fˣ, u ^ p = -1) (a : Fˣ) :
    sym F p a (-1) = 0 := by
  obtain ⟨u, hu⟩ := hneg
  rw [← hu, sym_pow_p_right]

private lemma sym_neg_one_left (hneg : ∃ u : Fˣ, u ^ p = -1) (a : Fˣ) :
    sym F p (-1) a = 0 := by
  obtain ⟨u, hu⟩ := hneg
  rw [← hu, sym_pow_p_left]

private lemma sym_self (hneg : ∃ u : Fˣ, u ^ p = -1) (a : Fˣ) :
    sym F p a a = 0 := by
  have h := sym_neg_self (F := F) (p := p) a
  rw [show -a = (-1) * a by simp, sym_mul_right, sym_neg_one_right hneg, zero_add] at h
  exact h

private lemma sym_neg_right (hneg : ∃ u : Fˣ, u ^ p = -1) (a b : Fˣ) :
    sym F p a (-b) = sym F p a b := by
  rw [show -b = (-1) * b by simp, sym_mul_right, sym_neg_one_right hneg, zero_add]

private lemma sym_neg_left (hneg : ∃ u : Fˣ, u ^ p = -1) (a b : Fˣ) :
    sym F p (-a) b = sym F p a b := by
  rw [show -a = (-1) * a by simp, sym_mul_left, sym_neg_one_left hneg, zero_add]

 
private noncomputable def K2.lift {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A)
    (hmul_l : ∀ a b c : Fˣ, φ (a * b) c = φ a c + φ b c)
    (hmul_r : ∀ a b c : Fˣ, φ a (b * c) = φ a b + φ a c)
    (htors : ∀ a b : Fˣ, p • φ a b = 0)
    (hstein : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ a b = 0) :
    K2 F p →+ A :=
  QuotientAddGroup.lift (K2Rel F p) (FreeAbelianGroup.lift fun ab => φ ab.1 ab.2) (by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun y _ => FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) y = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y hy
      cases hy with
      | mul_left a b c => simp [hmul_l]
      | mul_right a b c => simp [hmul_r]
      | tors a b => rw [map_nsmul, FreeAbelianGroup.lift_apply_of, htors]
      | steinberg a b h => simp [hstein a b h]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx])

@[simp]
private lemma K2.lift_sym {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A) (hmul_l hmul_r htors hstein) (a b : Fˣ) :
    K2.lift (F := F) (p := p) φ hmul_l hmul_r htors hstein (sym F p a b) = φ a b := by
  change FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) (FreeAbelianGroup.of (a, b)) = φ a b
  exact FreeAbelianGroup.lift_apply_of _ _

 
private noncomputable def toMilnorK (F : Type*) [Field F] (p : ℕ) : K2 F p →+ MilnorK F p :=
  K2.lift (fun a b => MilnorK.of p a * MilnorK.of p b)
    (fun a b c => by rw [MilnorK.of_mul, add_mul])
    (fun a b c => by rw [MilnorK.of_mul, mul_add])
    (fun a b => by rw [nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul])
    (fun a b h => MilnorK.of_mul_of_eq_zero p a b h)

@[simp]
private lemma toMilnorK_sym (a b : Fˣ) :
    toMilnorK F p (sym F p a b) = MilnorK.of p a * MilnorK.of p b :=
  K2.lift_sym _ _ _ _ _ a b

 
private noncomputable def K2.map {L : Type*} [Field L] (ι : F →+* L) : K2 F p →+ K2 L p :=
  K2.lift (fun a b => sym L p (Units.map ι.toMonoidHom a) (Units.map ι.toMonoidHom b))
    (fun a b c => by simp [sym_mul_left])
    (fun a b c => by simp [sym_mul_right])
    (fun a b => sym_nsmul_p _ _)
    (fun a b h => sym_steinberg _ _ (by
      change ι (a : F) + ι (b : F) = 1
      rw [← map_add, h, map_one]))

@[simp]
private lemma K2.map_sym {L : Type*} [Field L] (ι : F →+* L) (a b : Fˣ) :
    K2.map (p := p) ι (sym F p a b) = sym L p (Units.map ι.toMonoidHom a) (Units.map ι.toMonoidHom b) :=
  K2.lift_sym _ _ _ _ _ a b

end K2Def

 

section Specializations

variable {F : Type*} [Field F] {p : ℕ}

 
private noncomputable def acInf : (RatFunc F)ˣ →* Fˣ where
  toFun u :=
    Units.mk0 (RatFunc.num u.1).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero u.ne_zero)) *
    (Units.mk0 (RatFunc.denom u.1).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero u.1)))⁻¹
  map_one' := by simp
  map_mul' u v := by
    have hmul : (RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1) =
        (RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1 := by
      have h1 := RatFunc.num_div_denom (u * v).1
      have h2 := RatFunc.num_div_denom u.1
      have h3 := RatFunc.num_div_denom v.1
      have halg : (algebraMap F[X] (RatFunc F))
          ((RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1)) =
          (algebraMap F[X] (RatFunc F))
          ((RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1) := by
        simp only [map_mul]
        have hd_uv : (algebraMap F[X] (RatFunc F)) (RatFunc.denom (u * v).1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hd_u : (algebraMap F[X] (RatFunc F)) (RatFunc.denom u.1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hd_v : (algebraMap F[X] (RatFunc F)) (RatFunc.denom v.1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hEq : ((u * v : (RatFunc F)ˣ) : RatFunc F) = (u : RatFunc F) * (v : RatFunc F) := rfl
        rw [← h1, ← h2, ← h3] at hEq
        field_simp at hEq
        linear_combination hEq
      exact (IsFractionRing.injective F[X] (RatFunc F)) halg
    have hlc := congrArg Polynomial.leadingCoeff hmul
    simp only [Polynomial.leadingCoeff_mul, Units.val_mul] at hlc
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hdu : (RatFunc.denom (u : RatFunc F)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    have hdv : (RatFunc.denom (v : RatFunc F)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    have hduv : (RatFunc.denom ((u : RatFunc F) * (v : RatFunc F))).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    field_simp
    linear_combination hlc

private lemma acInf_div {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    (acInf (Units.mk0 _ h) : F) = f.leadingCoeff / g.leadingCoeff := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num u.1 * g = f * RatFunc.denom u.1 := by
    have h1 := RatFunc.num_div_denom u.1
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom u.1) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom u.1) := by
      simp only [map_mul]
      field_simp at h2
      linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  have hlc := congrArg Polynomial.leadingCoeff hEq
  simp only [Polynomial.leadingCoeff_mul] at hlc
  simp only [acInf, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hdu : (RatFunc.denom u.1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
  have hdg : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  field_simp
  linear_combination hlc

private lemma acInf_C (a : Fˣ) : acInf (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a) = a := by
  ext
  have h1 : ((Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1 := by
    simp [RatFunc.algebraMap_C]
  have hne : (algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1) ≠ 0 := by
    rw [← h1]; exact Units.ne_zero _
  have heq : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a = Units.mk0 _ hne := Units.ext h1
  rw [heq, acInf_div (Polynomial.C_ne_zero.mpr a.ne_zero) one_ne_zero hne]
  simp

 
private noncomputable def spInf : K2 (RatFunc F) p →+ K2 F p :=
  K2.lift (fun u v => sym F p (acInf u) (acInf v))
    (fun u v w => by simp [sym_mul_left])
    (fun u v w => by simp [sym_mul_right])
    (fun u v => sym_nsmul_p _ _)
    (fun u v huv => by
      set f := RatFunc.num (u : RatFunc F)
      set g := RatFunc.denom (u : RatFunc F)
      have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
      have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
      have hu_eq : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g :=
        (RatFunc.num_div_denom (u : RatFunc F)).symm
      have hv_eq : (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g := by
        have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        have hv1 : (v : RatFunc F) = 1 - (u : RatFunc F) := eq_sub_of_add_eq' huv
        rw [hv1, hu_eq, map_sub]; field_simp
      have hgf : g - f ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_div] at hv_eq; exact v.ne_zero hv_eq
      have hu_ne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 := hu_eq ▸ u.ne_zero
      have hv_ne : algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 := hv_eq ▸ v.ne_zero
      have hac_u : (acInf u : F) = f.leadingCoeff / g.leadingCoeff := by
        have : u = Units.mk0 _ hu_ne := Units.ext hu_eq
        rw [this]; exact acInf_div hf hg hu_ne
      have hac_v : (acInf v : F) = (g - f).leadingCoeff / g.leadingCoeff := by
        have : v = Units.mk0 _ hv_ne := Units.ext hv_eq
        rw [this]; exact acInf_div hgf hg hv_ne
      rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
      · have hlc : (g - f).leadingCoeff = g.leadingCoeff := by
          rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_lt_degree hlt
        have hv1 : acInf v = 1 := by
          ext; rw [hac_v, hlc, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]; rfl
        rw [hv1, sym_one_right]
      · by_cases hlc_eq : f.leadingCoeff = g.leadingCoeff
        · have hu1 : acInf u = 1 := by
            ext; rw [hac_u, hlc_eq, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]; rfl
          rw [hu1, sym_one_left]
        · have hlc : (g - f).leadingCoeff = g.leadingCoeff - f.leadingCoeff := by
            have hdeg : (g - f).natDegree = g.natDegree := by
              apply le_antisymm (Polynomial.natDegree_sub_le g f |>.trans (by omega))
              apply Polynomial.le_natDegree_of_ne_zero
              rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, ← heq, Polynomial.coeff_natDegree]
              exact sub_ne_zero.mpr (Ne.symm hlc_eq)
            rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub, Polynomial.coeff_natDegree,
              ← heq, Polynomial.coeff_natDegree]
          apply sym_steinberg
          rw [hac_u, hac_v, hlc]
          have hdg : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
          field_simp; ring
      · have hlc : (g - f).leadingCoeff = -f.leadingCoeff := by
          rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt, Polynomial.leadingCoeff_neg]
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_lt_degree hgt
        have hv_neg : acInf v = -acInf u := by
          ext; rw [hac_v, hlc, Units.val_neg, hac_u, neg_div]
        rw [hv_neg, sym_neg_self])

private lemma spInf_const (x : K2 F p) :
    spInf (K2.map (RatFunc.C : F →+* RatFunc F) x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of ab =>
      change spInf (K2.map RatFunc.C (sym F p ab.1 ab.2)) = sym F p ab.1 ab.2
      rw [K2.map_sym]
      change sym F p (acInf _) (acInf _) = sym F p ab.1 ab.2
      rw [acInf_C, acInf_C]
    | neg ab _ =>
      change spInf (K2.map RatFunc.C (-sym F p ab.1 ab.2)) = -sym F p ab.1 ab.2
      rw [map_neg, map_neg, K2.map_sym]
      change -sym F p (acInf _) (acInf _) = -sym F p ab.1 ab.2
      rw [acInf_C, acInf_C]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [QuotientAddGroup.mk_add, map_add, map_add, ih₁, ih₂]

 
private noncomputable def acZero : (RatFunc F)ˣ →* Fˣ where
  toFun u :=
    Units.mk0 (RatFunc.num u.1).trailingCoeff (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.num_ne_zero u.ne_zero)) *
    (Units.mk0 (RatFunc.denom u.1).trailingCoeff (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero u.1)))⁻¹
  map_one' := by simp
  map_mul' u v := by
    have hmul : (RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1) =
        (RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1 := by
      have h1 := RatFunc.num_div_denom (u * v).1
      have h2 := RatFunc.num_div_denom u.1
      have h3 := RatFunc.num_div_denom v.1
      have halg : (algebraMap F[X] (RatFunc F))
          ((RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1)) =
          (algebraMap F[X] (RatFunc F))
          ((RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1) := by
        simp only [map_mul]
        have hd_uv : (algebraMap F[X] (RatFunc F)) (RatFunc.denom (u * v).1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hd_u : (algebraMap F[X] (RatFunc F)) (RatFunc.denom u.1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hd_v : (algebraMap F[X] (RatFunc F)) (RatFunc.denom v.1) ≠ 0 :=
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        have hEq : ((u * v : (RatFunc F)ˣ) : RatFunc F) = (u : RatFunc F) * (v : RatFunc F) := rfl
        rw [← h1, ← h2, ← h3] at hEq
        field_simp at hEq
        linear_combination hEq
      exact (IsFractionRing.injective F[X] (RatFunc F)) halg
    have htc := congrArg Polynomial.trailingCoeff hmul
    simp only [Polynomial.trailingCoeff_mul, Units.val_mul] at htc
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hdu : (RatFunc.denom (u : RatFunc F)).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    have hdv : (RatFunc.denom (v : RatFunc F)).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    have hduv : (RatFunc.denom ((u : RatFunc F) * (v : RatFunc F))).trailingCoeff ≠ 0 :=
      Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    field_simp
    linear_combination htc

private lemma acZero_div {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    (acZero (Units.mk0 _ h) : F) = f.trailingCoeff / g.trailingCoeff := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num u.1 * g = f * RatFunc.denom u.1 := by
    have h1 := RatFunc.num_div_denom u.1
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom u.1) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom u.1) := by
      simp only [map_mul]
      field_simp at h2
      linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  have htc := congrArg Polynomial.trailingCoeff hEq
  simp only [Polynomial.trailingCoeff_mul] at htc
  simp only [acZero, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hdu : (RatFunc.denom u.1).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
  have hdg : g.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg
  field_simp
  linear_combination htc

private lemma acZero_C (a : Fˣ) : acZero (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a) = a := by
  ext
  have h1 : ((Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1 := by
    simp [RatFunc.algebraMap_C]
  have hne : (algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1) ≠ 0 := by
    rw [← h1]; exact Units.ne_zero _
  have heq : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a = Units.mk0 _ hne := Units.ext h1
  rw [heq, acZero_div (Polynomial.C_ne_zero.mpr a.ne_zero) one_ne_zero hne]
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C]

 
private noncomputable def spZero : K2 (RatFunc F) p →+ K2 F p :=
  K2.lift (fun u v => sym F p (acZero u) (acZero v))
    (fun u v w => by simp [sym_mul_left])
    (fun u v w => by simp [sym_mul_right])
    (fun u v => sym_nsmul_p _ _)
    (fun u v huv => by
      set f := RatFunc.num (u : RatFunc F)
      set g := RatFunc.denom (u : RatFunc F)
      have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
      have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
      have hu_eq : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g :=
        (RatFunc.num_div_denom (u : RatFunc F)).symm
      have hv_eq : (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g := by
        have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        have hv1 : (v : RatFunc F) = 1 - (u : RatFunc F) := eq_sub_of_add_eq' huv
        rw [hv1, hu_eq, map_sub]; field_simp
      have hgf : g - f ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_div] at hv_eq; exact v.ne_zero hv_eq
      have hu_ne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 := hu_eq ▸ u.ne_zero
      have hv_ne : algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 := hv_eq ▸ v.ne_zero
      have hac_u : (acZero u : F) = f.trailingCoeff / g.trailingCoeff := by
        have : u = Units.mk0 _ hu_ne := Units.ext hu_eq
        rw [this]; exact acZero_div hf hg hu_ne
      have hac_v : (acZero v : F) = (g - f).trailingCoeff / g.trailingCoeff := by
        have : v = Units.mk0 _ hv_ne := Units.ext hv_eq
        rw [this]; exact acZero_div hgf hg hv_ne
      rcases lt_trichotomy f.natTrailingDegree g.natTrailingDegree with hlt | heq | hgt
      · have htd : (g - f).natTrailingDegree = f.natTrailingDegree := by
          apply le_antisymm
          · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_sub, neg_ne_zero]
              exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hf)
          · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hlt),
                Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk, sub_self]
        have htc : (g - f).trailingCoeff = -f.trailingCoeff := by
          rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_sub]; rfl
        have hv_neg : acZero v = -acZero u := by
          ext; rw [hac_v, htc, Units.val_neg, hac_u, neg_div]
        rw [hv_neg, sym_neg_self]
      · by_cases htc_eq : f.trailingCoeff = g.trailingCoeff
        · have hu1 : acZero u = 1 := by
            ext; rw [hac_u, htc_eq, div_self (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)]; rfl
          rw [hu1, sym_one_left]
        · have htd : (g - f).natTrailingDegree = g.natTrailingDegree := by
            apply le_antisymm
            · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
                rw [Polynomial.coeff_sub]
                have hne : g.coeff g.natTrailingDegree ≠ f.coeff g.natTrailingDegree := by
                  intro h
                  apply htc_eq
                  rw [Polynomial.trailingCoeff, Polynomial.trailingCoeff, heq]
                  exact h.symm
                exact sub_ne_zero.mpr hne)
            · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
                rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk,
                  Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heq.symm ▸ hk), sub_self]
          have htc : (g - f).trailingCoeff = g.trailingCoeff - f.trailingCoeff := by
            rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub]
            simp only [Polynomial.trailingCoeff, heq]
          apply sym_steinberg
          rw [hac_u, hac_v, htc]
          have hdg : g.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg
          field_simp; ring
      · have htd : (g - f).natTrailingDegree = g.natTrailingDegree := by
          apply le_antisymm
          · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt, sub_zero]
              exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)
          · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk,
                Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hgt), sub_self]
        have htc : (g - f).trailingCoeff = g.trailingCoeff := by
          rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt, sub_zero]; rfl
        have hv1 : acZero v = 1 := by
          ext; rw [hac_v, htc, div_self (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)]; rfl
        rw [hv1, sym_one_right])

end Specializations

 

section TameSymbol

variable {F : Type*} [Field F] {p : ℕ}

 
private def ModP (G : Type*) [CommGroup G] (p : ℕ) : Type _ :=
  Additive G ⧸ (nsmulAddMonoidHom p : Additive G →+ Additive G).range

private instance instAddCommGroupModP (G : Type*) [CommGroup G] (p : ℕ) :
    AddCommGroup (ModP G p) :=
  QuotientAddGroup.Quotient.addCommGroup _

private def mkModP {G : Type*} [CommGroup G] (p : ℕ) (u : G) : ModP G p :=
  QuotientAddGroup.mk (Additive.ofMul u)

private lemma mkModP_mul {G : Type*} [CommGroup G] (u v : G) :
    mkModP p (u * v) = mkModP p u + mkModP p v := rfl

private lemma mkModP_one {G : Type*} [CommGroup G] : mkModP (G := G) p 1 = 0 := rfl

private lemma mkModP_inv {G : Type*} [CommGroup G] (u : G) :
    mkModP p u⁻¹ = -mkModP p u := rfl

private lemma mkModP_nsmul_p {G : Type*} [CommGroup G] (u : G) :
    p • mkModP p u = 0 := by
  change QuotientAddGroup.mk (p • Additive.ofMul u) = (0 : Additive G ⧸ _)
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul u, rfl⟩

private lemma mkModP_pow_p {G : Type*} [CommGroup G] (u : G) :
    mkModP p (u ^ p) = 0 := by
  have : mkModP p (u ^ p) = p • mkModP p u := by
    change QuotientAddGroup.mk (Additive.ofMul (u ^ p)) =
      (QuotientAddGroup.mk (p • Additive.ofMul u) : Additive G ⧸ _)
    simp [ofMul_pow]
  rw [this, mkModP_nsmul_p]

private lemma mkModP_eq_zero_iff {G : Type*} [CommGroup G] (u : G) :
    mkModP p u = 0 ↔ ∃ w : G, w ^ p = u := by
  change (QuotientAddGroup.mk (Additive.ofMul u) : Additive G ⧸ _) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Additive.toMul w, ?_⟩
    apply Additive.ofMul.injective
    simpa [ofMul_pow] using hw
  · rintro ⟨w, rfl⟩
    exact ⟨Additive.ofMul w, by simp [ofMul_pow]⟩

 
private noncomputable def polyValUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ n → ℕ × F[X]
  | 0, f, _, _ => (0, f)
  | n + 1, f, hf, hdeg =>
    open scoped Classical in
    if hdvd : P ∣ f then
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      let res := polyValUnit P hPm hPi n (f /ₘ P) hq_ne hq_deg
      (res.1 + 1, res.2)
    else
      (0, f)

private lemma polyValUnit_spec (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]) (hf : f ≠ 0) (hdeg : f.natDegree ≤ n),
      let r := polyValUnit P hPm hPi n f hf hdeg
      f = P ^ r.1 * r.2 ∧ ¬ P ∣ r.2 := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    simp only [polyValUnit]
    refine ⟨by simp, ?_⟩
    intro hdvd
    have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
    have := Polynomial.natDegree_le_of_dvd hdvd hf
    omega
  | succ n ih =>
    intro f hf hdeg
    unfold polyValUnit
    split_ifs with hdvd
    · have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      have ⟨h1, h2⟩ := ih (f /ₘ P) hq_ne hq_deg
      refine ⟨?_, h2⟩
      rw [pow_succ', mul_assoc, ← h1, hq_eq]
    · exact ⟨by simp, hdvd⟩

private noncomputable def ordP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : ℕ :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).1

private noncomputable def unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : F[X] :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).2

private lemma eq_pow_ordP_mul_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    f = P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).1

private lemma not_dvd_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    ¬ P ∣ unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).2

private lemma unitP_ne_zero (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    unitP P hPm hPi f hf ≠ 0 :=
  fun h0 => not_dvd_unitP P hPm hPi f hf (h0 ▸ dvd_zero P)

private lemma ordP_unitP_unique (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f u : F[X]} (hf : f ≠ 0) {v : ℕ} (heq : f = P ^ v * u) (hndvd : ¬ P ∣ u) :
    v = ordP P hPm hPi f hf ∧ u = unitP P hPm hPi f hf := by
  have hspec := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have hndvd' := not_dvd_unitP P hPm hPi f hf
  set v' := ordP P hPm hPi f hf
  set u' := unitP P hPm hPi f hf
  have hrel : P ^ v * u = P ^ v' * u' := heq.symm.trans hspec
  have hv : v = v' := by
    rcases lt_trichotomy v v' with hlt | heq_v | hgt
    · exfalso; apply hndvd
      have h1 : P ^ v * u = P ^ v * (P ^ (v' - v) * u') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hrel
      have h2 : u = P ^ (v' - v) * u' := mul_left_cancel₀ (pow_ne_zero v hPi.ne_zero) h1
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u'
    · exact heq_v
    · exfalso; apply hndvd'
      have h1 : P ^ v' * (P ^ (v - v') * u) = P ^ v' * u' := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hrel
      have h2 : u' = P ^ (v - v') * u := (mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) h1).symm
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u
  subst hv
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) hrel⟩

private lemma ordP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordP P hPm hPi (f * g) (mul_ne_zero hf hg) = ordP P hPm hPi f hf + ordP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).1.symm

private lemma unitP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    unitP P hPm hPi (f * g) (mul_ne_zero hf hg) = unitP P hPm hPi f hf * unitP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).2.symm

 
private noncomputable def valP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (RatFunc F)ˣ) : ℤ :=
  (ordP P hPm hPi (RatFunc.num u.1) (RatFunc.num_ne_zero u.ne_zero) : ℤ) -
  (ordP P hPm hPi (RatFunc.denom u.1) (RatFunc.denom_ne_zero u.1) : ℤ)

private lemma valP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    valP P hPm hPi (Units.mk0 _ h) = (ordP P hPm hPi f hf : ℤ) - (ordP P hPm hPi g hg : ℤ) := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num u.1 * g = f * RatFunc.denom u.1 := by
    have h1 := RatFunc.num_div_denom u.1
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom u.1) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom u.1) := by
      simp only [map_mul]; field_simp at h2; linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  open scoped Classical in
  have hord := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then ordP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num u.1 * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom u.1 ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero u.1)
  rw [dif_pos hne1, dif_pos hne2] at hord
  rw [ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      ordP_mul P hPm hPi hf (RatFunc.denom_ne_zero u.1)] at hord
  unfold valP
  omega

private lemma valP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u v : (RatFunc F)ˣ) :
    valP P hPm hPi (u * v) = valP P hPm hPi u + valP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom u.1, ← RatFunc.num_div_denom v.1, div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) ≠ 0 := hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, valP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)) hne,
      ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero),
      ordP_mul P hPm hPi (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)]
  unfold valP; push_cast; ring

 
private lemma isUnit_adjoinRoot_mk (P : F[X]) (hPi : Irreducible P) {u : F[X]} (hnd : ¬ P ∣ u) :
    IsUnit (AdjoinRoot.mk P u) := by
  have hcop : IsCoprime P u := (hPi.isCoprime_or_dvd u).resolve_right hnd
  obtain ⟨a, b, hab⟩ := hcop
  rw [isUnit_iff_exists_inv]
  refine ⟨AdjoinRoot.mk P b, ?_⟩
  have h := congrArg (AdjoinRoot.mk P) hab
  simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, zero_add] at h
  rw [mul_comm]; exact h

 
private noncomputable def resP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u : (RatFunc F)ˣ) : (AdjoinRoot P)ˣ :=
  (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit *
  ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit)⁻¹

private lemma resP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    resP P hPm hPi (Units.mk0 _ h) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit *
      ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit)⁻¹ := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num (u : RatFunc F) * g = f * RatFunc.denom (u : RatFunc F) := by
    have h1 := RatFunc.num_div_denom (u : RatFunc F)
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom (u : RatFunc F)) := by
      simp only [map_mul]; field_simp at h2; linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  open scoped Classical in
  have hunit := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then unitP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num (u : RatFunc F) * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom (u : RatFunc F) ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero (u : RatFunc F))
  rw [dif_pos hne1, dif_pos hne2] at hunit
  rw [unitP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      unitP_mul P hPm hPi hf (RatFunc.denom_ne_zero (u : RatFunc F))] at hunit
  have hmk := congrArg (AdjoinRoot.mk P) hunit
  simp only [map_mul] at hmk
  set un := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit
  set ud := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit
  set uf := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit
  set ug := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit
  have heq_u : un * ug = uf * ud := by
    ext; simpa [un, ud, uf, ug] using hmk
  show un * ud⁻¹ = uf * ug⁻¹
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm ug⁻¹ ud, ← mul_assoc, ← mul_inv_eq_iff_eq_mul,
    inv_inv, ← heq_u]

private lemma resP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u v : (RatFunc F)ˣ) :
    resP P hPm hPi (u * v) = resP P hPm hPi u * resP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom (u : RatFunc F), ← RatFunc.num_div_denom (v : RatFunc F), div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) ≠ 0 :=
    hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, resP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))) hne]
  have hnum : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero)))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero u.ne_zero))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero v.ne_zero))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  have hden : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (u : RatFunc F)))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (v : RatFunc F)))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  rw [hnum, hden]; unfold resP; rw [mul_inv, mul_mul_mul_comm]

 
private noncomputable def tameSymbol (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) :
    K2 (RatFunc F) p →+ ModP (AdjoinRoot P)ˣ p :=
  K2.lift (fun u v => valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
                      valP P hPm hPi v • mkModP p (resP P hPm hPi u))
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v => by
      rw [nsmul_sub, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul,
          mkModP_nsmul_p, zsmul_zero, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul,
          natCast_zsmul, mkModP_nsmul_p, zsmul_zero, sub_self])
    (fun u v huv => by
      set f := RatFunc.num (u : RatFunc F)
      set g := RatFunc.denom (u : RatFunc F)
      have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
      have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
      have hu_eq : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g :=
        (RatFunc.num_div_denom (u : RatFunc F)).symm
      have hv_eq : (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g := by
        have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        have hv1 : (v : RatFunc F) = 1 - (u : RatFunc F) := eq_sub_of_add_eq' huv
        rw [hv1, hu_eq, map_sub]; field_simp
      have hgf : g - f ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_div] at hv_eq; exact v.ne_zero hv_eq
      have hu_ne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 := hu_eq ▸ u.ne_zero
      have hv_ne : algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 := hv_eq ▸ v.ne_zero
      have hu_mk : u = Units.mk0 _ hu_ne := Units.ext hu_eq
      have hv_mk : v = Units.mk0 _ hv_ne := Units.ext hv_eq
      set ef := ordP P hPm hPi f hf
      set eg := ordP P hPm hPi g hg
      set uf := unitP P hPm hPi f hf
      set ug := unitP P hPm hPi g hg
      have hfeq : f = P ^ ef * uf := eq_pow_ordP_mul_unitP P hPm hPi f hf
      have hgeq : g = P ^ eg * ug := eq_pow_ordP_mul_unitP P hPm hPi g hg
      have hnd_f : ¬ P ∣ uf := not_dvd_unitP P hPm hPi f hf
      have hnd_g : ¬ P ∣ ug := not_dvd_unitP P hPm hPi g hg
      have hvu : valP P hPm hPi u = (ef : ℤ) - (eg : ℤ) := by rw [hu_mk]; exact valP_div P hPm hPi hf hg hu_ne
      have hru : resP P hPm hPi u =
          (isUnit_adjoinRoot_mk P hPi hnd_f).unit * ((isUnit_adjoinRoot_mk P hPi hnd_g).unit)⁻¹ := by
        rw [hu_mk]; exact resP_div P hPm hPi hf hg hu_ne
      rcases lt_trichotomy ef eg with hlt | heq | hgt
      · 
        have hsub_eq : g - f = P ^ ef * (P ^ (eg - ef) * ug - uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (P ^ (eg - ef) * ug - uf) := by
          intro h
          have h1 : P ∣ P ^ (eg - ef) * ug := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) ug
          exact hnd_f (by simpa using dvd_sub h1 h)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv : valP P hPm hPi v = (ef : ℤ) - (eg : ℤ) := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov]
        have hrv : resP P hPm hPi v = -resP P hPm hPi u := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, hru, ← neg_mul]
          congr 1
          ext
          simp only [IsUnit.unit_spec, Units.val_neg]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, zero_sub]
        have hneg_mod : mkModP p (-resP P hPm hPi u) = mkModP p (resP P hPm hPi u) := by
          obtain ⟨w, hw⟩ := hneg
          have hw' : (Units.map (AdjoinRoot.of P).toMonoidHom w) ^ p = (-1 : (AdjoinRoot P)ˣ) := by
            ext; change ((AdjoinRoot.of P) (w : F)) ^ p = -1
            rw [← map_pow]
            have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
            rw [this, map_neg, map_one]
          rw [show -resP P hPm hPi u = (-1) * resP P hPm hPi u by simp, mkModP_mul, ← hw', mkModP_pow_p, zero_add]
        rw [hvu, hvv, hrv, hneg_mod, sub_self]
      · 
        have hvu0 : valP P hPm hPi u = 0 := by rw [hvu, heq, sub_self]
        rw [hvu0, zero_zsmul, zero_sub]
        have hsub_eq : g - f = P ^ eg * (ug - uf) := by rw [mul_sub, ← hgeq, ← heq, ← hfeq]
        by_cases hdvd : P ∣ (ug - uf)
        · have hru1 : resP P hPm hPi u = 1 := by
            rw [hru, mul_inv_eq_one]
            ext
            simp only [IsUnit.unit_spec]
            have h0 : AdjoinRoot.mk P (ug - uf) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
            rw [map_sub, sub_eq_zero] at h0
            exact h0.symm
          rw [hru1, mkModP_one, zsmul_zero, neg_zero]
        · have ⟨hov, _⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hdvd
          have hvv0 : valP P hPm hPi v = 0 := by
            rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
          rw [hvv0, zero_zsmul, neg_zero]
      · 
        have hsub_eq : g - f = P ^ eg * (ug - P ^ (ef - eg) * uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (ug - P ^ (ef - eg) * uf) := by
          intro h
          have h1 : P ∣ P ^ (ef - eg) * uf := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) uf
          exact hnd_g (by simpa using dvd_add h h1)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv0 : valP P hPm hPi v = 0 := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
        have hrv1 : resP P hPm hPi v = 1 := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, mul_inv_eq_one]
          ext
          simp only [IsUnit.unit_spec]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, sub_zero]
        rw [hvv0, hrv1, mkModP_one, zsmul_zero, zero_zsmul, sub_self])

end TameSymbol

 

section DegreeDescent

variable {F : Type*} [Field F] {p : ℕ}

 
private noncomputable def polyUnit (f : F[X]) (hf : f ≠ 0) : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) f) (RatFunc.algebraMap_ne_zero hf)

private lemma polyUnit_val (f : F[X]) (hf : f ≠ 0) :
    (polyUnit f hf : RatFunc F) = algebraMap F[X] (RatFunc F) f := rfl

private lemma polyUnit_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyUnit (f * g) (mul_ne_zero hf hg) = polyUnit f hf * polyUnit g hg := by
  ext; simp [polyUnit, map_mul]

private lemma polyUnit_one : polyUnit (1 : F[X]) one_ne_zero = 1 := by
  ext; simp [polyUnit]

private lemma polyUnit_C (c : Fˣ) :
    polyUnit (Polynomial.C (c : F)) (Polynomial.C_ne_zero.mpr c.ne_zero) =
      Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c := by
  ext; simp [polyUnit, RatFunc.algebraMap_C]

private lemma ordP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ordP P hPm hPi 1 one_ne_zero = 0 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.1.symm

private lemma unitP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    unitP P hPm hPi 1 one_ne_zero = 1 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.2.symm

private lemma valP_polyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    valP P hPm hPi (polyUnit f hf) = (ordP P hPm hPi f hf : ℤ) := by
  have h1 : (polyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [polyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (polyUnit f hf).ne_zero
  have heq : polyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, valP_div P hPm hPi hf one_ne_zero hne, ordP_one P hPm hPi, Nat.cast_zero, sub_zero]

private lemma resP_polyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    resP P hPm hPi (polyUnit f hf) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit := by
  have h1 : (polyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [polyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (polyUnit f hf).ne_zero
  have heq : polyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, resP_div P hPm hPi hf one_ne_zero hne]
  have h1u : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi 1 one_ne_zero)).unit = 1 := by
    ext; simp [unitP_one]
  rw [h1u, inv_one, mul_one]

private lemma valP_polyUnit_self (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    valP P hPm hPi (polyUnit P hPi.ne_zero) = 1 := by
  rw [valP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hPi.ne_zero (v := 1) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  rw [← h.1]; rfl

private lemma resP_polyUnit_self (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    resP P hPm hPi (polyUnit P hPi.ne_zero) = 1 := by
  rw [resP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hPi.ne_zero (v := 1) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  ext; simp [← h.2]

private lemma valP_polyUnit_of_not_dvd (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f : F[X]} (hf : f ≠ 0) (hnd : ¬ P ∣ f) :
    valP P hPm hPi (polyUnit f hf) = 0 := by
  rw [valP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hf (v := 0) (u := f) (by simp) hnd
  rw [← h.1]; rfl

private lemma resP_polyUnit_of_not_dvd (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f : F[X]} (hf : f ≠ 0) (hnd : ¬ P ∣ f) :
    resP P hPm hPi (polyUnit f hf) = (isUnit_adjoinRoot_mk P hPi hnd).unit := by
  rw [resP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hf (v := 0) (u := f) (by simp) hnd
  ext; simp [← h.2]

private lemma valP_C (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (c : Fˣ) :
    valP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c) = 0 := by
  rw [← polyUnit_C]
  apply valP_polyUnit_of_not_dvd
  intro hd
  have h1 := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr c.ne_zero)
  have h2 := hPi.natDegree_pos
  simp at h1; omega

private lemma resP_C (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (c : Fˣ) :
    resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c) =
      Units.map (AdjoinRoot.of P).toMonoidHom c := by
  rw [← polyUnit_C]
  have hnd : ¬ P ∣ Polynomial.C (c : F) := by
    intro hd
    have h1 := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr c.ne_zero)
    have h2 := hPi.natDegree_pos
    simp at h1; omega
  rw [resP_polyUnit_of_not_dvd P hPm hPi _ hnd]
  ext; simp only [IsUnit.unit_spec, Units.coe_map, MonoidHom.coe_coe]; rfl

private lemma tameSymbol_sym (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (u v : (RatFunc F)ˣ) :
    tameSymbol (p := p) P hPm hPi hneg (sym (RatFunc F) p u v) =
      valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
      valP P hPm hPi v • mkModP p (resP P hPm hPi u) :=
  K2.lift_sym _ _ _ _ _ u v

 
private noncomputable def U_le (F : Type*) [Field F] (d : ℕ) : Subgroup (RatFunc F)ˣ :=
  Subgroup.closure
    ({ u | ∃ c : Fˣ, u = Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c } ∪
     { u | ∃ (Q : F[X]) (_ : Q.Monic) (hQi : Irreducible Q), Q.natDegree ≤ d ∧ u = polyUnit Q hQi.ne_zero })

private lemma U_le_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : U_le F d₁ ≤ U_le F d₂ := by
  apply Subgroup.closure_mono
  rintro u (⟨c, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩)
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨Q, hQm, hQi, hQd.trans h, rfl⟩

private lemma C_mem_U_le (d : ℕ) (c : Fˣ) :
    Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c ∈ U_le F d :=
  Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)

private lemma polyUnit_mem_U_le_of_irred {d : ℕ} {Q : F[X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hQd : Q.natDegree ≤ d) : polyUnit Q hQi.ne_zero ∈ U_le F d :=
  Subgroup.subset_closure (Or.inr ⟨Q, hQm, hQi, hQd, rfl⟩)

private lemma polyUnit_mem_U_le : ∀ (n : ℕ) (f : F[X]) (hf : f ≠ 0), f.natDegree ≤ n →
    polyUnit f hf ∈ U_le F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hdeg
    by_cases h0 : f.natDegree = 0
    · have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : f.coeff 0 ≠ 0 := fun h => hf (by rw [hfc, h, map_zero])
      have hpu : polyUnit f hf = Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom (Units.mk0 _ hc0) := by
        rw [← polyUnit_C]; ext; simp only [polyUnit, Units.val_mk0]; rw [← hfc]
      rw [hpu]; exact C_mem_U_le n _
    · set c := Units.mk0 f.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hf)
      set fm := Polynomial.C ((c⁻¹ : Fˣ) : F) * f
      have hfm_monic : fm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        simp only [c, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
      have hfm_ne : fm ≠ 0 := hfm_monic.ne_zero
      have hfm_deg : fm.natDegree = f.natDegree := by
        rw [Polynomial.natDegree_C_mul (Units.ne_zero c⁻¹)]
      have hf_eq : f = Polynomial.C (c : F) * fm := by
        simp only [fm, ← mul_assoc, ← map_mul, c, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf), map_one, one_mul]
      have hpu_eq : polyUnit f hf =
          Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c * polyUnit fm hfm_ne := by
        rw [← polyUnit_C]; ext; simp [polyUnit, hf_eq, map_mul]
      rw [hpu_eq]
      apply Subgroup.mul_mem _ (C_mem_U_le n c)
      by_cases hirr : Irreducible fm
      · exact polyUnit_mem_U_le_of_irred hfm_monic hirr (hfm_deg ▸ hdeg)
      · have hnotu : ¬ IsUnit fm := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff] at hirr
        push_neg at hirr
        obtain ⟨g, h, hgh, hng, hnh⟩ := hirr hnotu
        have hg_ne : g ≠ 0 := fun h0 => hfm_ne (by rw [hgh, h0, zero_mul])
        have hh_ne : h ≠ 0 := fun h0 => hfm_ne (by rw [hgh, h0, mul_zero])
        have hg_pos : 0 < g.natDegree := by
          by_contra hle; push_neg at hle
          have hgz : g.natDegree = 0 := Nat.eq_zero_of_le_zero hle
          have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgz
          have hc : g.coeff 0 ≠ 0 := fun hc0 => hg_ne (by rw [hgc, hc0, map_zero])
          exact hng (hgc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hh_pos : 0 < h.natDegree := by
          by_contra hle; push_neg at hle
          have hhz : h.natDegree = 0 := Nat.eq_zero_of_le_zero hle
          have hhc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhz
          have hc : h.coeff 0 ≠ 0 := fun hc0 => hh_ne (by rw [hhc, hc0, map_zero])
          exact hnh (hhc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hsum : fm.natDegree = g.natDegree + h.natDegree := by
          rw [hgh, Polynomial.natDegree_mul hg_ne hh_ne]
        have hfm_mul : polyUnit fm hfm_ne = polyUnit g hg_ne * polyUnit h hh_ne := by
          ext; simp [polyUnit, hgh, map_mul]
        rw [hfm_mul]
        exact Subgroup.mul_mem _
          (U_le_mono (by omega : g.natDegree ≤ n) (ih g.natDegree (by omega) g hg_ne le_rfl))
          (U_le_mono (by omega : h.natDegree ≤ n) (ih h.natDegree (by omega) h hh_ne le_rfl))

private lemma mem_U_le_exists (u : (RatFunc F)ˣ) : ∃ d, u ∈ U_le F d := by
  set f := RatFunc.num (u : RatFunc F)
  set g := RatFunc.denom (u : RatFunc F)
  have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
  have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
  refine ⟨max f.natDegree g.natDegree, ?_⟩
  have hu : u = polyUnit f hf * (polyUnit g hg)⁻¹ := by
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
    rw [← div_eq_mul_inv]
    exact (RatFunc.num_div_denom (u : RatFunc F)).symm
  rw [hu]
  exact Subgroup.mul_mem _
    (U_le_mono (le_max_left _ _) (polyUnit_mem_U_le f.natDegree f hf le_rfl))
    (Subgroup.inv_mem _ (U_le_mono (le_max_right _ _) (polyUnit_mem_U_le g.natDegree g hg le_rfl)))

private lemma valP_eq_zero_of_mem_U_le {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hd : d < P.natDegree) {u : (RatFunc F)ˣ} (hu : u ∈ U_le F d) :
    valP P hPm hPi u = 0 := by
  refine Subgroup.closure_induction (p := fun w _ => valP P hPm hPi w = 0) ?_ ?_ ?_ ?_ hu
  · rintro w (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
    · exact valP_C P hPm hPi c
    · apply valP_polyUnit_of_not_dvd
      intro hdvd
      have := Polynomial.natDegree_le_of_dvd hdvd hQi.ne_zero
      omega
  · have h1 : valP P hPm hPi (1 * 1) = valP P hPm hPi 1 + valP P hPm hPi 1 := valP_mul P hPm hPi 1 1
    rw [one_mul] at h1; omega
  · intro x y _ _ hx hy; rw [valP_mul, hx, hy, add_zero]
  · intro x _ hx
    have h1 : valP P hPm hPi (x * x⁻¹) = valP P hPm hPi x + valP P hPm hPi x⁻¹ := valP_mul P hPm hPi x x⁻¹
    have h0 : valP P hPm hPi 1 = 0 := by
      have h2 := valP_mul P hPm hPi 1 1; rw [one_mul] at h2; omega
    rw [mul_inv_cancel, h0, hx, zero_add] at h1; exact h1.symm

 
private noncomputable def G (F : Type*) [Field F] (p d : ℕ) : AddSubgroup (K2 (RatFunc F) p) :=
  AddSubgroup.closure { x | ∃ u ∈ U_le F d, ∃ v ∈ U_le F d, x = sym (RatFunc F) p u v }

private lemma G_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : G F p d₁ ≤ G F p d₂ := by
  apply AddSubgroup.closure_mono
  rintro x ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, U_le_mono h hu, v, U_le_mono h hv, rfl⟩

private lemma sym_mem_G {d : ℕ} {u v : (RatFunc F)ˣ} (hu : u ∈ U_le F d) (hv : v ∈ U_le F d) :
    sym (RatFunc F) p u v ∈ G F p d :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

private lemma U_le_zero_le_range :
    U_le F 0 ≤ (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom).range := by
  rw [U_le, Subgroup.closure_le]
  rintro u (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
  · exact ⟨c, rfl⟩
  · exfalso; have := hQi.natDegree_pos; omega

private lemma G_zero_le_range :
    G F p 0 ≤ (K2.map (p := p) (RatFunc.C : F →+* RatFunc F)).range := by
  rw [G, AddSubgroup.closure_le]
  rintro x ⟨u, hu, v, hv, rfl⟩
  obtain ⟨a, rfl⟩ := U_le_zero_le_range hu
  obtain ⟨b, rfl⟩ := U_le_zero_le_range hv
  exact ⟨sym F p a b, K2.map_sym _ a b⟩

private lemma mem_G_exists (x : K2 (RatFunc F) p) : ∃ d, x ∈ G F p d := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, AddSubgroup.zero_mem _⟩
    | of uv =>
      obtain ⟨d₁, h₁⟩ := mem_U_le_exists uv.1
      obtain ⟨d₂, h₂⟩ := mem_U_le_exists uv.2
      exact ⟨max d₁ d₂, sym_mem_G (U_le_mono (le_max_left _ _) h₁) (U_le_mono (le_max_right _ _) h₂)⟩
    | neg uv _ =>
      obtain ⟨d₁, h₁⟩ := mem_U_le_exists uv.1
      obtain ⟨d₂, h₂⟩ := mem_U_le_exists uv.2
      exact ⟨max d₁ d₂, AddSubgroup.neg_mem _ (sym_mem_G (U_le_mono (le_max_left _ _) h₁) (U_le_mono (le_max_right _ _) h₂))⟩
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨d₁, h₁⟩ := ih₁
      obtain ⟨d₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂, AddSubgroup.add_mem _ (G_mono (le_max_left _ _) h₁) (G_mono (le_max_right _ _) h₂)⟩

private lemma tameSymbol_eq_zero_of_mem_G {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hd : d < P.natDegree) {x : K2 (RatFunc F) p} (hx : x ∈ G F p d) :
    tameSymbol (p := p) P hPm hPi hneg x = 0 := by
  refine AddSubgroup.closure_induction (p := fun y _ => tameSymbol (p := p) P hPm hPi hneg y = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [tameSymbol_sym, valP_eq_zero_of_mem_U_le hPm hPi hd hu,
      valP_eq_zero_of_mem_U_le hPm hPi hd hv, zero_zsmul, zero_zsmul, sub_self]
  · exact map_zero _
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x _ hx; rw [map_neg, hx, neg_zero]

 

private lemma sym_same_degree (hneg : ∃ u : Fˣ, u ^ p = -1)
    {P Q : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hPQ : P ≠ Q) :
    sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero) =
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) (sub_ne_zero.mpr hPQ.symm)) -
      sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) (sub_ne_zero.mpr hPQ.symm)) := by
  have hQP : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  set u := polyUnit P hPi.ne_zero * (polyUnit Q hQi.ne_zero)⁻¹
  set v := polyUnit (Q - P) hQP * (polyUnit Q hQi.ne_zero)⁻¹
  have huv : (u : RatFunc F) + (v : RatFunc F) = 1 := by
    simp only [u, v, Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← add_div, ← map_add, add_sub_cancel]
    exact div_self (RatFunc.algebraMap_ne_zero hQi.ne_zero)
  have hst : sym (RatFunc F) p u v = 0 := sym_steinberg u v huv
  have hnegR : ∃ w : (RatFunc F)ˣ, w ^ p = -1 := by
    obtain ⟨w, hw⟩ := hneg
    refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom w, ?_⟩
    ext; change (RatFunc.C (w : F)) ^ p = -1
    rw [← map_pow]
    have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
    rw [this, map_neg, map_one]
  simp only [u, v, sym_mul_left, sym_mul_right, sym_inv_left, sym_inv_right] at hst
  rw [sym_self hnegR (polyUnit Q hQi.ne_zero), neg_zero, add_zero] at hst
  have hdiff : sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero) -
      (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) hQP) -
        sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) hQP)) =
      -(sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) hQP) +
        -sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) hQP) +
        -sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero)) := by abel
  exact eq_of_sub_eq_zero (by rw [hdiff, hst, neg_zero])

 
private lemma sym_rem_mul (hneg : ∃ u : Fˣ, u ^ p = -1)
    {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPd : P.natDegree = d)
    {h₁ h₂ : F[X]} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hd₁ : h₁.natDegree < d) (hd₂ : h₂.natDegree < d) :
    ∃ hh₃ : (h₁ * h₂) %ₘ P ≠ 0,
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₁ hh₁) +
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₂ hh₂) -
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit ((h₁ * h₂) %ₘ P) hh₃) ∈ G F p (d - 1) := by
  have hnd₁ : ¬ P ∣ h₁ := fun hd => by have := Polynomial.natDegree_le_of_dvd hd hh₁; omega
  have hnd₂ : ¬ P ∣ h₂ := fun hd => by have := Polynomial.natDegree_le_of_dvd hd hh₂; omega
  have hnd₁₂ : ¬ P ∣ (h₁ * h₂) := fun hd => (hPi.prime.dvd_mul.mp hd).elim hnd₁ hnd₂
  have hh₃ : (h₁ * h₂) %ₘ P ≠ 0 := fun h0 => hnd₁₂ ((Polynomial.modByMonic_eq_zero_iff_dvd hPm).mp h0)
  refine ⟨hh₃, ?_⟩
  set h₃ := (h₁ * h₂) %ₘ P
  set s := (h₁ * h₂) /ₘ P
  have hdiv : h₃ + P * s = h₁ * h₂ := Polynomial.modByMonic_add_div (h₁ * h₂) P
  by_cases hs : s = 0
  · have heq : h₁ * h₂ = h₃ := by rw [← hdiv, hs, mul_zero, add_zero]
    have hpu : polyUnit h₃ hh₃ = polyUnit h₁ hh₁ * polyUnit h₂ hh₂ := by
      rw [← polyUnit_mul hh₁ hh₂]; ext; simp [polyUnit, heq]
    rw [hpu, sym_mul_right, sub_self]
    exact AddSubgroup.zero_mem _
  · have hd₃ : h₃.natDegree < d := by
      have hlt := Polynomial.degree_modByMonic_lt (h₁ * h₂) hPm
      rw [Polynomial.degree_eq_natDegree hh₃, Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
      have hlt' : h₃.natDegree < P.natDegree := by exact_mod_cast hlt
      omega
    have hds : s.natDegree < d := by
      have hPs_eq : P * s = h₁ * h₂ - h₃ := eq_sub_of_add_eq' hdiv
      have hdeg1 : P.natDegree + s.natDegree = (h₁ * h₂ - h₃).natDegree := by
        rw [← hPs_eq, Polynomial.natDegree_mul hPi.ne_zero hs]
      have hdeg2 : (h₁ * h₂ - h₃).natDegree ≤ max (h₁ * h₂).natDegree h₃.natDegree :=
        Polynomial.natDegree_sub_le _ _
      have hdeg3 : (h₁ * h₂).natDegree = h₁.natDegree + h₂.natDegree := Polynomial.natDegree_mul hh₁ hh₂
      omega
    have hw_mem : polyUnit h₁ hh₁ * polyUnit h₂ hh₂ * (polyUnit h₃ hh₃)⁻¹ ∈ U_le F (d - 1) := by
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (Subgroup.inv_mem _ ?_)
      · exact polyUnit_mem_U_le (d - 1) h₁ hh₁ (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₂ hh₂ (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₃ hh₃ (by omega)
    have hsh_mem : polyUnit s hs * (polyUnit h₃ hh₃)⁻¹ ∈ U_le F (d - 1) := by
      refine Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)
      · exact polyUnit_mem_U_le (d - 1) s hs (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₃ hh₃ (by omega)
    set w := polyUnit h₁ hh₁ * polyUnit h₂ hh₂ * (polyUnit h₃ hh₃)⁻¹
    set t := -(polyUnit P hPi.ne_zero * (polyUnit s hs * (polyUnit h₃ hh₃)⁻¹))
    have hwt : (w : RatFunc F) + (t : RatFunc F) = 1 := by
      simp only [w, t, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
      have h3ne : algebraMap F[X] (RatFunc F) h₃ ≠ 0 := RatFunc.algebraMap_ne_zero hh₃
      have hdiv' : algebraMap F[X] (RatFunc F) h₁ * algebraMap F[X] (RatFunc F) h₂ -
          algebraMap F[X] (RatFunc F) P * algebraMap F[X] (RatFunc F) s =
          algebraMap F[X] (RatFunc F) h₃ := by
        rw [← map_mul, ← map_mul, ← map_sub, ← hdiv, add_sub_cancel_right]
      field_simp
      linear_combination hdiv'
    have hst : sym (RatFunc F) p w t = 0 := sym_steinberg w t hwt
    have hnegR : ∃ u : (RatFunc F)ˣ, u ^ p = -1 := by
      obtain ⟨u, hu⟩ := hneg
      refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom u, ?_⟩
      ext; change (RatFunc.C (u : F)) ^ p = -1
      rw [← map_pow]
      have : (u : F) ^ p = -1 := by simpa using congrArg Units.val hu
      rw [this, map_neg, map_one]
    simp only [t] at hst
    rw [sym_neg_right hnegR, sym_mul_right] at hst
    have hswap : sym (RatFunc F) p (polyUnit P hPi.ne_zero) w =
        sym (RatFunc F) p w (polyUnit s hs * (polyUnit h₃ hh₃)⁻¹) := by
      rw [sym_swap (polyUnit P hPi.ne_zero) w]
      exact (eq_neg_of_add_eq_zero_right hst).symm
    have hgoal : sym (RatFunc F) p (polyUnit P hPi.ne_zero) w =
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₁ hh₁) +
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₂ hh₂) -
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₃ hh₃) := by
      simp only [w, sym_mul_right, sym_inv_right, sub_eq_add_neg]
    rw [← hgoal, hswap]
    exact sym_mem_G hw_mem hsh_mem

 
private noncomputable def repP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u : (AdjoinRoot P)ˣ) : F[X] :=
  (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose %ₘ P

private lemma repP_mk (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    AdjoinRoot.mk P (repP P hPm hPi u) = (u : AdjoinRoot P) := by
  set f := (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose
  have hf : AdjoinRoot.mk P f = (u : AdjoinRoot P) := (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose_spec
  have hdiv := Polynomial.modByMonic_add_div f P
  have hmk := congrArg (AdjoinRoot.mk P) hdiv
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  exact hmk.trans hf

private lemma repP_ne_zero (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    repP P hPm hPi u ≠ 0 := by
  intro h0
  have hmk := repP_mk P hPm hPi u
  rw [h0, map_zero] at hmk
  have h1 : (0 : AdjoinRoot P) = 1 := by
    have := congrArg (· * ((u⁻¹ : (AdjoinRoot P)ˣ) : AdjoinRoot P)) hmk
    simpa using this
  have hP1 : P ∣ (1 : F[X]) := (AdjoinRoot.mk_eq_zero).mp (by rw [map_one, ← h1])
  exact hPi.not_isUnit (isUnit_of_dvd_one hP1)

private lemma repP_natDegree_lt (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    (repP P hPm hPi u).natDegree < P.natDegree := by
  have hlt := Polynomial.degree_modByMonic_lt ((AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose) hPm
  change (repP P hPm hPi u).degree < P.degree at hlt
  rw [Polynomial.degree_eq_natDegree (repP_ne_zero P hPm hPi u),
      Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
  exact_mod_cast hlt

private lemma repP_unique (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {u : (AdjoinRoot P)ˣ} {h : F[X]} (hmk : AdjoinRoot.mk P h = (u : AdjoinRoot P))
    (hdeg : h.natDegree < P.natDegree) :
    h = repP P hPm hPi u := by
  have hdvd : P ∣ (h - repP P hPm hPi u) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk, repP_mk, sub_self]
  by_contra hne
  have hsub_ne : h - repP P hPm hPi u ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le h (repP P hPm hPi u))
    (max_lt hdeg (repP_natDegree_lt P hPm hPi u))
  omega

 
private noncomputable def liftP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) :
    ModP (AdjoinRoot P)ˣ p →+ K2 (RatFunc F) p ⧸ G F p (P.natDegree - 1) :=
  let φ : Additive (AdjoinRoot P)ˣ →+ K2 (RatFunc F) p ⧸ G F p (P.natDegree - 1) :=
    { toFun := fun u => QuotientAddGroup.mk
        (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi (Additive.toMul u)) (repP_ne_zero P hPm hPi _)))
      map_zero' := by
        have hrep1 : repP P hPm hPi 1 = 1 :=
          (repP_unique P hPm hPi (by simp) (by simpa using hPi.natDegree_pos)).symm
        change QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi 1) _)) = 0
        have hpu : polyUnit (repP P hPm hPi 1) (repP_ne_zero P hPm hPi 1) = 1 := by
          ext; simp [polyUnit, hrep1]
        rw [hpu, sym_one_right]; rfl
      map_add' := fun u v => by
        set u' := Additive.toMul u
        set v' := Additive.toMul v
        obtain ⟨hh₃, hmem⟩ := sym_rem_mul (p := p) hneg hPm hPi rfl
          (repP_ne_zero P hPm hPi u') (repP_ne_zero P hPm hPi v')
          (repP_natDegree_lt P hPm hPi u') (repP_natDegree_lt P hPm hPi v')
        have hrem_eq : (repP P hPm hPi u' * repP P hPm hPi v') %ₘ P = repP P hPm hPi (u' * v') := by
          apply repP_unique P hPm hPi
          · have hdiv := Polynomial.modByMonic_add_div (repP P hPm hPi u' * repP P hPm hPi v') P
            have hmk := congrArg (AdjoinRoot.mk P) hdiv
            simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, repP_mk] at hmk
            exact hmk
          · have hlt := Polynomial.degree_modByMonic_lt (repP P hPm hPi u' * repP P hPm hPi v') hPm
            rw [Polynomial.degree_eq_natDegree hh₃, Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        have hpu_eq : polyUnit (repP P hPm hPi (u' * v')) (repP_ne_zero P hPm hPi (u' * v')) =
            polyUnit ((repP P hPm hPi u' * repP P hPm hPi v') %ₘ P) hh₃ := by
          ext; simp [polyUnit, hrem_eq]
        change QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero)
            (polyUnit (repP P hPm hPi (u' * v')) _)) =
          QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi u') _)) +
          QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi v') _))
        rw [hpu_eq, ← QuotientAddGroup.mk_add]
        symm
        exact QuotientAddGroup.eq.mpr (by rw [← sub_eq_neg_add]; exact (G F p (P.natDegree - 1)).neg_mem_iff.mp (by simpa using hmem)) }
  QuotientAddGroup.lift _ φ (by
    rintro x ⟨y, rfl⟩
    change φ (p • y) = 0
    rw [map_nsmul]
    change p • QuotientAddGroup.mk (sym (RatFunc F) p _ _) = 0
    rw [← QuotientAddGroup.mk_nsmul, sym_nsmul_p]; rfl)

private lemma liftP_mkModP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (u : (AdjoinRoot P)ˣ) :
    liftP (p := p) P hPm hPi hneg (mkModP p u) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero)
        (polyUnit (repP P hPm hPi u) (repP_ne_zero P hPm hPi u))) := rfl

private lemma liftP_tame_of_mem_U_le {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hPd : P.natDegree = d)
    {v : (RatFunc F)ˣ} (hv : v ∈ U_le F (d - 1)) :
    liftP (p := p) P hPm hPi hneg (mkModP p (resP P hPm hPi v)) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) v) := by
  refine Subgroup.closure_induction
    (p := fun w _ => liftP (p := p) P hPm hPi hneg (mkModP p (resP P hPm hPi w)) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) w))
    ?_ ?_ ?_ ?_ hv
  · rintro w (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
    · rw [liftP_mkModP]
      have hrep : Polynomial.C (c : F) = repP P hPm hPi (resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c)) := by
        apply repP_unique P hPm hPi
        · rw [resP_C]; rfl
        · have := hPi.natDegree_pos; simp; omega
      have hpu : polyUnit (repP P hPm hPi (resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c)))
          (repP_ne_zero P hPm hPi _) =
          Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c := by
        ext; simp only [polyUnit_val, Units.coe_map]; rw [← hrep, RatFunc.algebraMap_C]; rfl
      rw [hpu]
    · rw [liftP_mkModP]
      have hnd : ¬ P ∣ Q := fun hd => by
        have := Polynomial.natDegree_le_of_dvd hd hQi.ne_zero
        have := hPi.natDegree_pos
        omega
      have hrep : Q = repP P hPm hPi (resP P hPm hPi (polyUnit Q hQi.ne_zero)) := by
        apply repP_unique P hPm hPi
        · rw [resP_polyUnit_of_not_dvd P hPm hPi hQi.ne_zero hnd]; rfl
        · have := hPi.natDegree_pos; omega
      have hpu : polyUnit (repP P hPm hPi (resP P hPm hPi (polyUnit Q hQi.ne_zero)))
          (repP_ne_zero P hPm hPi _) = polyUnit Q hQi.ne_zero := by
        ext; simp only [polyUnit_val]; rw [← hrep]
      rw [hpu]
  · have hres1 : resP P hPm hPi 1 = 1 := by
      have h := resP_mul P hPm hPi 1 1; rw [one_mul] at h; exact left_eq_mul.mp h
    rw [hres1, mkModP_one, map_zero, sym_one_right]; rfl
  · intro x y _ _ hx hy
    rw [resP_mul, mkModP_mul, map_add, hx, hy, ← QuotientAddGroup.mk_add, sym_mul_right]
  · intro x _ hx
    have hres_inv : resP P hPm hPi x⁻¹ = (resP P hPm hPi x)⁻¹ := by
      have h := resP_mul P hPm hPi x x⁻¹
      have h1 : resP P hPm hPi 1 = 1 := by
        have h' := resP_mul P hPm hPi 1 1; rw [one_mul] at h'; exact left_eq_mul.mp h'
      rw [mul_inv_cancel, h1] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    rw [hres_inv, mkModP_inv, map_neg, hx, ← QuotientAddGroup.mk_neg, sym_inv_right]

 
private noncomputable def liftPOpt (d : ℕ) (hneg : ∃ u : Fˣ, u ^ p = -1) (P : F[X]) :
    K2 (RatFunc F) p →+ K2 (RatFunc F) p ⧸ G F p (d - 1) :=
  open scoped Classical in
  if h : P.Monic ∧ Irreducible P ∧ P.natDegree = d then
    (QuotientAddGroup.lift (G F p (P.natDegree - 1)) (QuotientAddGroup.mk' (G F p (d - 1)))
      (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (h.2.2 ▸ hx))).comp
      ((liftP (p := p) P h.1 h.2.1 hneg).comp (tameSymbol (p := p) P h.1 h.2.1 hneg))
  else 0

private lemma liftPOpt_of_cond {d : ℕ} (hneg : ∃ u : Fˣ, u ^ p = -1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hPd : P.natDegree = d) (x : K2 (RatFunc F) p) :
    liftPOpt (p := p) d hneg P x =
      QuotientAddGroup.lift (G F p (P.natDegree - 1))
        (QuotientAddGroup.mk' (G F p (d - 1))) (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (hPd ▸ hx))
        (liftP (p := p) P hPm hPi hneg (tameSymbol (p := p) P hPm hPi hneg x)) := by
  unfold liftPOpt
  rw [dif_pos ⟨hPm, hPi, hPd⟩]
  rfl

private lemma liftPOpt_eq_zero_of_tame_zero {d : ℕ} (hneg : ∃ u : Fˣ, u ^ p = -1) (P : F[X])
    (x : K2 (RatFunc F) p)
    (ht : ∀ (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d → tameSymbol (p := p) P hPm hPi hneg x = 0) :
    liftPOpt (p := p) d hneg P x = 0 := by
  unfold liftPOpt
  split_ifs with h
  · simp [ht h.1 h.2.1 h.2.2]
  · rfl

private lemma degree_descent_step (hneg : ∃ u : Fˣ, u ^ p = -1) {d : ℕ} (hd : 0 < d)
    {x : K2 (RatFunc F) p} (hx : x ∈ G F p d)
    (ht : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d →
      tameSymbol (p := p) P hPm hPi hneg x = 0) :
    x ∈ G F p (d - 1) := by
  let H : AddSubgroup (K2 (RatFunc F) p) :=
    { carrier := { y | ∃ S : Finset F[X],
        (∀ R, R ∉ S → liftPOpt (p := p) d hneg R y = 0) ∧
        QuotientAddGroup.mk y = ∑ R ∈ S, liftPOpt (p := p) d hneg R y }
      zero_mem' := ⟨∅, fun _ _ => map_zero _, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨S₁, h₁_out, h₁_sum⟩ ⟨S₂, h₂_out, h₂_sum⟩
        open scoped Classical in
        refine ⟨S₁ ∪ S₂, ?_, ?_⟩
        · intro R hR
          rw [Finset.mem_union, not_or] at hR
          rw [map_add, h₁_out R hR.1, h₂_out R hR.2]
          exact add_zero (0 : K2 (RatFunc F) p ⧸ G F p (d - 1))
        · rw [QuotientAddGroup.mk_add, h₁_sum, h₂_sum]
          have s1 : ∑ R ∈ S₁, liftPOpt (p := p) d hneg R y₁ = ∑ R ∈ S₁ ∪ S₂, liftPOpt (p := p) d hneg R y₁ :=
            Finset.sum_subset Finset.subset_union_left fun R _ hR => h₁_out R hR
          have s2 : ∑ R ∈ S₂, liftPOpt (p := p) d hneg R y₂ = ∑ R ∈ S₁ ∪ S₂, liftPOpt (p := p) d hneg R y₂ :=
            Finset.sum_subset Finset.subset_union_right fun R _ hR => h₂_out R hR
          rw [s1, s2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun R _ => (map_add _ _ _).symm
      neg_mem' := by
        rintro y ⟨S, h_out, h_sum⟩
        refine ⟨S, fun R hR => by rw [map_neg, h_out R hR, neg_zero], ?_⟩
        rw [QuotientAddGroup.mk_neg, h_sum]
        simp only [map_neg, Finset.sum_neg_distrib] }
  
  have hPv : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d →
      ∀ v ∈ U_le F (d - 1), sym (RatFunc F) p (polyUnit P hPi.ne_zero) v ∈ H := by
    intro P hPm hPi hPd v hv
    refine ⟨{P}, ?_, ?_⟩
    · intro R hR
      apply liftPOpt_eq_zero_of_tame_zero
      intro hRm hRi hRd
      rw [tameSymbol_sym, valP_eq_zero_of_mem_U_le hRm hRi (by omega) hv, zero_zsmul, sub_zero]
      have hRP : R ≠ P := fun heq => hR (Finset.mem_singleton.mpr heq)
      have hnd : ¬ R ∣ P := fun hdvd => by
        obtain ⟨c, hc⟩ := hdvd
        exact hRP (Polynomial.eq_of_monic_of_associated hRm hPm
          ⟨(hPi.isUnit_or_isUnit hc |>.resolve_left hRi.not_isUnit).unit, hc.symm⟩)
      rw [valP_polyUnit_of_not_dvd R hRm hRi hPi.ne_zero hnd, zero_zsmul]
    · rw [Finset.sum_singleton, liftPOpt_of_cond hneg hPm hPi hPd]
      rw [tameSymbol_sym, valP_polyUnit_self, valP_eq_zero_of_mem_U_le hPm hPi (by omega) hv,
        one_zsmul, zero_zsmul, sub_zero, liftP_tame_of_mem_U_le hPm hPi hneg hPd hv]
      subst hPd; rfl
  
  have hGH : G F p d ≤ H := by
    rw [G, AddSubgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    
    let Su : Subgroup (RatFunc F)ˣ :=
      { carrier := { u' | sym (RatFunc F) p u' v ∈ H }
        one_mem' := by change sym (RatFunc F) p 1 v ∈ H; rw [sym_one_left]; exact H.zero_mem
        mul_mem' := fun hx hy => by change sym (RatFunc F) p _ v ∈ H; rw [sym_mul_left]; exact H.add_mem hx hy
        inv_mem' := fun hx => by change sym (RatFunc F) p _ v ∈ H; rw [sym_inv_left]; exact H.neg_mem hx }
    suffices hSu : U_le F d ≤ Su from hSu hu
    rw [U_le, Subgroup.closure_le]
    rintro u' hu'
    
    let Sv : Subgroup (RatFunc F)ˣ :=
      { carrier := { v' | sym (RatFunc F) p u' v' ∈ H }
        one_mem' := by change sym (RatFunc F) p u' 1 ∈ H; rw [sym_one_right]; exact H.zero_mem
        mul_mem' := fun hx hy => by change sym (RatFunc F) p u' _ ∈ H; rw [sym_mul_right]; exact H.add_mem hx hy
        inv_mem' := fun hx => by change sym (RatFunc F) p u' _ ∈ H; rw [sym_inv_right]; exact H.neg_mem hx }
    suffices hSv : U_le F d ≤ Sv from hSv hv
    rw [U_le, Subgroup.closure_le]
    rintro v' hv'
    
    have hmem_prev : ∀ y ∈ G F p (d - 1), y ∈ H := fun y hy =>
      ⟨∅, fun R _ => liftPOpt_eq_zero_of_tame_zero hneg R y
          (fun hRm hRi hRd => tameSymbol_eq_zero_of_mem_G hRm hRi hneg (by omega) hy),
        by rw [Finset.sum_empty]; exact (QuotientAddGroup.eq_zero_iff y).mpr hy⟩
    rcases hu' with ⟨c₁, rfl⟩ | ⟨P, hPm, hPi, hPd, rfl⟩
    · 
      have hu_prev : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c₁ ∈ U_le F (d - 1) := C_mem_U_le _ _
      rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
      · exact hmem_prev _ (sym_mem_G hu_prev (C_mem_U_le _ _))
      · by_cases hQeq : Q.natDegree = d
        · change sym (RatFunc F) p _ _ ∈ H
          rw [sym_swap]
          exact H.neg_mem (hPv Q hQm hQi hQeq _ hu_prev)
        · exact hmem_prev _ (sym_mem_G hu_prev (polyUnit_mem_U_le_of_irred hQm hQi (by omega)))
    · 
      by_cases hPeq : P.natDegree = d
      · rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
        · exact hPv P hPm hPi hPeq _ (C_mem_U_le _ _)
        · by_cases hQeq : Q.natDegree = d
          · by_cases hPQ : P = Q
            · subst hPQ
              have hnegR : ∃ w : (RatFunc F)ˣ, w ^ p = -1 := by
                obtain ⟨w, hw⟩ := hneg
                refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom w, ?_⟩
                ext; change (RatFunc.C (w : F)) ^ p = -1
                rw [← map_pow]
                have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
                rw [this, map_neg, map_one]
              change sym (RatFunc F) p _ _ ∈ H
              rw [sym_self hnegR]; exact H.zero_mem
            · change sym (RatFunc F) p _ _ ∈ H
              rw [sym_same_degree hneg hPm hPi hQm hQi hPQ]
              have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
              have hQP_deg : (Q - P).natDegree ≤ d - 1 := by
                have hle : (Q - P).natDegree ≤ d := by
                  have := Polynomial.natDegree_sub_le Q P; omega
                have hne_d : (Q - P).natDegree ≠ d := by
                  intro hdeg_d
                  have hlc : (Q - P).coeff d = 0 := by
                    rw [Polynomial.coeff_sub, ← hQeq, hQm.coeff_natDegree, hQeq, ← hPeq, hPm.coeff_natDegree, sub_self]
                  have hlc' : (Q - P).leadingCoeff = 0 := by
                    rw [Polynomial.leadingCoeff, hdeg_d]; exact hlc
                  exact Polynomial.leadingCoeff_ne_zero.mpr hQP_ne hlc'
                omega
              have hQP_mem : polyUnit (Q - P) hQP_ne ∈ U_le F (d - 1) :=
                polyUnit_mem_U_le (d - 1) (Q - P) hQP_ne hQP_deg
              exact H.sub_mem (hPv P hPm hPi hPeq _ hQP_mem) (hPv Q hQm hQi hQeq _ hQP_mem)
          · exact hPv P hPm hPi hPeq _ (polyUnit_mem_U_le_of_irred hQm hQi (by omega))
      · have hu_prev : polyUnit P hPi.ne_zero ∈ U_le F (d - 1) :=
          polyUnit_mem_U_le_of_irred hPm hPi (by omega)
        rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
        · exact hmem_prev _ (sym_mem_G hu_prev (C_mem_U_le _ _))
        · by_cases hQeq : Q.natDegree = d
          · change sym (RatFunc F) p _ _ ∈ H
            rw [sym_swap]
            exact H.neg_mem (hPv Q hQm hQi hQeq _ hu_prev)
          · exact hmem_prev _ (sym_mem_G hu_prev (polyUnit_mem_U_le_of_irred hQm hQi (by omega)))
  obtain ⟨S, _, hsum⟩ := hGH hx
  have hzero : QuotientAddGroup.mk (s := G F p (d - 1)) x = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun R _ => liftPOpt_eq_zero_of_tame_zero hneg R x (ht R)
  exact (QuotientAddGroup.eq_zero_iff x).mp hzero

 

private lemma degree_descent (hneg : ∃ u : Fˣ, u ^ p = -1) {x : K2 (RatFunc F) p}
    (ht : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P),
      tameSymbol (p := p) P hPm hPi hneg x = 0) :
    x ∈ (K2.map (p := p) (RatFunc.C : F →+* RatFunc F)).range := by
  obtain ⟨d, hx⟩ := mem_G_exists x
  suffices h0 : ∀ n, x ∈ G F p n → x ∈ G F p 0 from G_zero_le_range (h0 d hx)
  intro n
  induction n with
  | zero => exact id
  | succ n ih =>
    intro hxn
    apply ih
    exact degree_descent_step hneg (Nat.succ_pos n) hxn (fun P hPm hPi _ => ht P hPm hPi)

end DegreeDescent

 

section NormRelation

 

private lemma irreducible_X_pow_sub_C {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    {ζ : F} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {a : F} (ha0 : a ≠ 0)
    (hnot : ¬ ∃ b : F, b ^ p = a) :
    Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
  set q : F[X] := Polynomial.X ^ p - Polynomial.C a
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
  have hqd : q.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  rw [irreducible_iff]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; have := hp.two_le; omega, ?_⟩
  intro g h hgh
  by_contra hneither
  push Not at hneither
  obtain ⟨hng, hnh⟩ := hneither
  have hg_ne : g ≠ 0 := fun h0 => hqm.ne_zero (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hqm.ne_zero (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra hle; push Not at hle
    have hgz : g.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgz
    have hc : g.coeff 0 ≠ 0 := fun hc0 => hg_ne (by rw [hgc, hc0, map_zero])
    exact hng (hgc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hh_pos : 0 < h.natDegree := by
    by_contra hle; push Not at hle
    have hhz : h.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hhc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhz
    have hc : h.coeff 0 ≠ 0 := fun hc0 => hh_ne (by rw [hhc, hc0, map_zero])
    exact hnh (hhc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hsum : p = g.natDegree + h.natDegree := by
    rw [← hqd, hgh, Polynomial.natDegree_mul hg_ne hh_ne]
  have hgd_lt : g.natDegree < p := by omega
  
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hι_inj : Function.Injective ι := ι.injective
  have hqK_deg : (q.map ι).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hι_inj, Polynomial.degree_eq_natDegree hqm.ne_zero, hqd]
    exact_mod_cast hp.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (q.map ι) hqK_deg
  have hαp : α ^ p = ι a := by
    have : Polynomial.IsRoot (Polynomial.X ^ p - Polynomial.C (ι a)) α := by
      simpa [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hα
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at this
    exact this
  have hα0 : α ≠ 0 := fun h0 => ha0 (hι_inj (by rw [← hαp, h0, zero_pow hp.ne_zero, map_zero]))
  have hζ_ne0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hζp, h0, zero_pow hp.ne_zero])
  have hιζ0 : ι ζ ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hζ_ne0
  have hιζp : (ι ζ) ^ p = 1 := by rw [← map_pow, hζp, map_one]
  
  have hζ_inj : Function.Injective (fun i : Fin p => (ι ζ) ^ (i : ℕ)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hlt : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hpow_one : ∀ k : ℕ, 0 < k → k < p → (ι ζ) ^ k = 1 → False := by
      intro k hk0 hkp hk1
      have hcop : Nat.Coprime k p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
      have hbez : (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p = 1 := by
        have := Nat.gcd_eq_gcd_ab k p
        rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
      have h1 : (ι ζ) ^ (1 : ℤ) = 1 := by
        rw [← hbez, zpow_add₀ hιζ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          hk1, hιζp, one_zpow, one_zpow, one_mul]
      rw [zpow_one] at h1
      exact hζ1 (hι_inj (by simpa using h1))
    rcases hlt with h1 | h2
    · apply hpow_one ((j : ℕ) - (i : ℕ)) (by omega) (by omega)
      have hmul : (ι ζ) ^ (i : ℕ) * (ι ζ) ^ ((j : ℕ) - (i : ℕ)) = (ι ζ) ^ (i : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h1.le, mul_one, hij]
      exact mul_left_cancel₀ (pow_ne_zero _ hιζ0) hmul
    · apply hpow_one ((i : ℕ) - (j : ℕ)) (by omega) (by omega)
      have hmul : (ι ζ) ^ (j : ℕ) * (ι ζ) ^ ((i : ℕ) - (j : ℕ)) = (ι ζ) ^ (j : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h2.le, mul_one, ← hij]
      exact mul_left_cancel₀ (pow_ne_zero _ hιζ0) hmul
  have hroot_form : ∀ r : K, r ^ p = ι a → ∃ k : ℕ, r = (ι ζ) ^ k * α := by
    intro r hrp
    open scoped Classical in
    set S : Finset K := Finset.univ.image (fun i : Fin p => (ι ζ) ^ (i : ℕ))
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_fin]
    have hpoly_ne : (Polynomial.X ^ p - 1 : K[X]) ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 hp.ne_zero).ne_zero
    have hsub : S.val ⊆ (Polynomial.X ^ p - 1 : K[X]).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul, hιζp, one_pow, sub_self]
    have hcard_le : (Polynomial.X ^ p - 1 : K[X]).roots.card ≤ p := by
      have h1 := Polynomial.card_roots' (Polynomial.X ^ p - 1 : K[X])
      have h2 : (Polynomial.X ^ p - 1 : K[X]).natDegree = p := by
        rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C]
      omega
    have hroots_eq : (Polynomial.X ^ p - 1 : K[X]).roots = S.val := by
      have hnd : S.val.Nodup := S.nodup
      have hle_ms : S.val ≤ (Polynomial.X ^ p - 1 : K[X]).roots :=
        (Multiset.le_iff_subset hnd).mpr hsub
      exact (Multiset.eq_of_le_of_card_le hle_ms (by simpa [hScard] using hcard_le)).symm
    have hmem : r / α ∈ (Polynomial.X ^ p - 1 : K[X]).roots := by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, div_pow, hrp, hαp,
        div_self ((map_ne_zero_iff ι hι_inj).mpr ha0), sub_self]
    rw [hroots_eq, Finset.mem_val, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨(i : ℕ), by rw [hi, div_mul_cancel₀ _ hα0]⟩
  
  have hgsplits : (g.map ι).Splits := IsAlgClosed.splits (g.map ι)
  have hgK_ne : g.map ι ≠ 0 := Polynomial.map_ne_zero hg_ne
  have hg_prod : g.map ι = Polynomial.C (g.map ι).leadingCoeff *
      ((g.map ι).roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hgsplits.natDegree_eq_card_roots.symm).symm
  have hrcard : (g.map ι).roots.card = g.natDegree := by
    rw [hgsplits.natDegree_eq_card_roots.symm, Polynomial.natDegree_map_eq_of_injective hι_inj]
  have hroot_mem : ∀ r ∈ (g.map ι).roots, ∃ k : ℕ, r = (ι ζ) ^ k * α := by
    intro r hr
    have hgr : (g.map ι).IsRoot r := (Polynomial.mem_roots hgK_ne).mp hr
    have hqr : (q.map ι).IsRoot r := by
      rw [hgh, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hgr, zero_mul]
    have hrp : r ^ p = ι a := by
      have : Polynomial.IsRoot (Polynomial.X ^ p - Polynomial.C (ι a)) r := by
        simpa [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hqr
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at this
      exact this
    exact hroot_form r hrp
  
  have hprod_form : ∃ s : ℕ, ((g.map ι).roots.map fun r => -r).prod =
      (-1 : K) ^ (g.map ι).roots.card * (ι ζ) ^ s * α ^ (g.map ι).roots.card := by
    suffices ∀ M : Multiset K, (∀ r ∈ M, ∃ k : ℕ, r = (ι ζ) ^ k * α) →
        ∃ s : ℕ, (M.map fun r => -r).prod = (-1 : K) ^ M.card * (ι ζ) ^ s * α ^ M.card from
      this (g.map ι).roots hroot_mem
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | cons r t ih =>
      intro hM
      obtain ⟨k, rfl⟩ := hM r (Multiset.mem_cons_self r t)
      obtain ⟨s, hs⟩ := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
      refine ⟨k + s, ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hs, pow_succ, pow_add]
      ring
  obtain ⟨s, hs⟩ := hprod_form
  have heval0 := congrArg (Polynomial.eval 0) hg_prod
  simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at heval0
  rw [hs, hrcard, Polynomial.leadingCoeff_map_of_injective hι_inj] at heval0
  have heval0_lhs : Polynomial.eval₂ ι 0 g = ι (g.coeff 0) := by
    rw [← Polynomial.eval_map]; simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [heval0_lhs] at heval0
  
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  set c : F := g.coeff 0 * (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)⁻¹
  have hαd : α ^ g.natDegree = ι c := by
    have hden_ne : ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s) ≠ 0 := by
      rw [map_ne_zero_iff ι hι_inj]
      exact mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ hζ_ne0)
    have heq' : ι (g.coeff 0) = ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s) * α ^ g.natDegree := by
      rw [heval0]; simp only [map_mul, map_pow, map_neg, map_one]; ring
    show α ^ g.natDegree = ι (g.coeff 0 * (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)⁻¹)
    rw [map_mul, map_inv₀, heq', mul_comm (ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)) (α ^ g.natDegree),
      mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  
  have hcop : Nat.Coprime g.natDegree p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hg_pos hgd_lt)).symm
  have hbez : (g.natDegree : ℤ) * Nat.gcdA g.natDegree p + (p : ℤ) * Nat.gcdB g.natDegree p = 1 := by
    have := Nat.gcd_eq_gcd_ab g.natDegree p
    rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
  set b : F := c ^ (Nat.gcdA g.natDegree p) * a ^ (Nat.gcdB g.natDegree p)
  have hα_eq : α = ι b := by
    have h1 : α = α ^ (1 : ℤ) := (zpow_one α).symm
    rw [h1, ← hbez, zpow_add₀ hα0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hαd, hαp]
    simp only [b, map_mul, map_zpow₀]
  exact hnot ⟨b, hι_inj (by rw [map_pow, ← hα_eq, hαp])⟩

 
private lemma neg_one_is_pow_p (m p : ℕ) (hp : p.Prime) :
    ∃ u : (MvRatFunc (Fin m) ℂ)ˣ, u ^ p = -1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hI : (algebraMap ℂ (MvRatFunc (Fin m) ℂ) Complex.I) ≠ 0 := by
      intro h0
      exact Complex.I_ne_zero ((algebraMap ℂ (MvRatFunc (Fin m) ℂ)).injective (by simpa using h0))
    refine ⟨Units.mk0 _ hI, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    refine ⟨-1, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact hodd.neg_one_pow

 
private lemma exists_prim_root (m p : ℕ) (hp : p.Prime) :
    ∃ ζ : MvRatFunc (Fin m) ℂ, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hzp : z ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hz1 : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hn_eq : (n : ℂ) * (p : ℂ) = 1 := by
      have h2 : (2 * Real.pi * Complex.I / p) = n * (2 * Real.pi * Complex.I) := hn
      field_simp at h2
      linear_combination -h2
    have hn_int : n * (p : ℤ) = 1 := by exact_mod_cast hn_eq
    have hp_dvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have := Int.le_of_dvd one_pos hp_dvd
    have := hp.two_le
    omega
  refine ⟨algebraMap ℂ (MvRatFunc (Fin m) ℂ) z, ?_, ?_⟩
  · rw [← map_pow, hzp, map_one]
  · intro h1; exact hz1 ((algebraMap ℂ (MvRatFunc (Fin m) ℂ)).injective (by simpa using h1))

 

private theorem kummer_norm_relation_field {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hroot : ∃ ζ : F, ζ ^ p = 1 ∧ ζ ≠ 1)
    (a : Fˣ) (k : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (a : F)))
    (hk : Algebra.norm F k ≠ 0) :
    MilnorK.of p a * MilnorK.of p (Units.mk0 _ hk) = 0 := by
  by_cases ha_pow : ∃ b : Fˣ, b ^ p = a
  · obtain ⟨b, rfl⟩ := ha_pow
    rw [MilnorK.of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul, zero_mul]
  have ha_not : ¬ ∃ b : F, b ^ p = (a : F) := by
    rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h0 => a.ne_zero (by rw [← hb, h0, zero_pow hp.ne_zero])
    exact ha_pow ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩
  obtain ⟨ζ, hζp, hζ1⟩ := hroot
  let q : F[X] := Polynomial.X ^ p - Polynomial.C (a : F)
  have hqi : Irreducible q := irreducible_X_pow_sub_C hp hζp hζ1 a.ne_zero ha_not
  haveI : Fact (Irreducible q) := ⟨hqi⟩
  let E := AdjoinRoot q
  have hfin_mod : Module.Finite F E := Module.Finite.of_basis (AdjoinRoot.powerBasis hqi.ne_zero).basis
  have hfinE : Module.finrank F E = p := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  
  by_cases hkF : ∃ c : F, algebraMap F E c = k
  · obtain ⟨c, hc⟩ := hkF
    have hc0 : c ≠ 0 := fun h0 => hk (by rw [← hc, h0, map_zero, Algebra.norm_zero])
    have hnorm : Algebra.norm F k = c ^ p := by
      rw [← hc, Algebra.norm_algebraMap, hfinE]
    have hu : Units.mk0 (Algebra.norm F k) hk = (Units.mk0 c hc0) ^ p := by
      ext; simpa using hnorm
    rw [hu, MilnorK.of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul, mul_zero]
  
  have hk_int : IsIntegral F k := Algebra.IsIntegral.isIntegral k
  set P : F[X] := minpoly F k
  have hPm : P.Monic := minpoly.monic hk_int
  have hPi : Irreducible P := minpoly.irreducible hk_int
  
  have hPdeg_gt1 : 1 < P.natDegree := by
    have hpos : 0 < P.natDegree := hPi.natDegree_pos
    by_contra hle; push Not at hle
    have hdeg1 : P.natDegree = 1 := by omega
    have hPeq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        change P.coeff 1 = 1
        rw [← hdeg1, hPm.coeff_natDegree]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_succ,
          zero_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have haev := minpoly.aeval F k
    rw [show minpoly F k = P from rfl, hPeq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hkF ⟨-P.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left haev).symm⟩
  
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let φ : AdjoinRoot P →ₐ[F] E :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId F E) k (by have h := minpoly.aeval F k; rwa [Polynomial.aeval_def] at h)
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hfinAP : Module.finrank F (AdjoinRoot P) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hPi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  haveI : FiniteDimensional F (AdjoinRoot P) := Module.Finite.of_basis (AdjoinRoot.powerBasis hPi.ne_zero).basis
  
  have hPdvd : P.natDegree ∣ p := by
    let K' : IntermediateField F E := φ.fieldRange
    have hdimK' : Module.finrank F K' = P.natDegree := by
      have e1 : AdjoinRoot P ≃ₐ[F] K' := AlgEquiv.ofInjectiveField φ
      rw [← e1.toLinearEquiv.finrank_eq, hfinAP]
    have hmul := Module.finrank_mul_finrank F K' E
    rw [hdimK', hfinE] at hmul
    exact ⟨Module.finrank K' E, hmul.symm⟩
  have hPdeg : P.natDegree = p := by
    rcases (Nat.dvd_prime hp).mp hPdvd with h1 | hp_eq
    · omega
    · exact hp_eq
  have hφ_bij : Function.Bijective φ := by
    have hlin : Function.Bijective φ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hfinAP, hfinE, hPdeg])).mp hφ_inj
        |> fun hsurj => ⟨hφ_inj, hsurj⟩
    exact hlin
  let e : AdjoinRoot P ≃ₐ[F] E := AlgEquiv.ofBijective φ hφ_bij
  
  have hnorm_eq : Algebra.norm F k = (-1) ^ p * P.coeff 0 := by
    let pb : PowerBasis F E := (AdjoinRoot.powerBasis hPi.ne_zero).map e
    have hgen : pb.gen = k := by
      change φ (AdjoinRoot.root P) = k
      simp [φ, AdjoinRoot.liftAlgHom]
    have hdim : pb.dim = p := by
      change P.natDegree = p; exact hPdeg
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hgen, hdim] at h
    exact h
  
  set aC : (RatFunc F)ˣ := Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a
  set ξ : K2 (RatFunc F) p := sym (RatFunc F) p (polyUnit P hPi.ne_zero) aC
  have htame_all : ∀ (Q : F[X]) (hQm : Q.Monic) (hQi : Irreducible Q),
      tameSymbol (p := p) Q hQm hQi hneg ξ = 0 := by
    intro Q hQm hQi
    rw [tameSymbol_sym, valP_C Q hQm hQi a, zero_zsmul, sub_zero]
    by_cases hQP : Q = P
    · subst hQP
      rw [valP_polyUnit_self, one_zsmul, resP_C, mkModP_eq_zero_iff]
      set θ : E := AdjoinRoot.root q
      have hθp : θ ^ p = algebraMap F E (a : F) := by
        have h0 : Polynomial.aeval θ q = 0 := AdjoinRoot.aeval_eq q |>.trans (by simp)
        simp only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
        exact h0
      set w0 : AdjoinRoot P := e.symm θ
      have hw0p : w0 ^ p = AdjoinRoot.of P (a : F) := by
        apply e.injective
        rw [map_pow, AlgEquiv.apply_symm_apply, hθp]
        exact (e.commutes (a : F)).symm
      have hw0_unit : IsUnit w0 := by
        rw [isUnit_iff_exists_inv]
        refine ⟨w0 ^ (p - 1) * ((Units.map (AdjoinRoot.of P).toMonoidHom a)⁻¹ : (AdjoinRoot P)ˣ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos, hw0p]
        exact Units.mul_inv (Units.map (AdjoinRoot.of P).toMonoidHom a)
      refine ⟨hw0_unit.unit, ?_⟩
      ext
      simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.coe_map]
      exact hw0p
    · have hnd : ¬ Q ∣ P := fun hd => by
        obtain ⟨c, hc⟩ := hd
        exact hQP (Polynomial.eq_of_monic_of_associated hQm hPm
          ⟨(hPi.isUnit_or_isUnit hc |>.resolve_left hQi.not_isUnit).unit, hc.symm⟩)
      rw [valP_polyUnit_of_not_dvd Q hQm hQi hPi.ne_zero hnd, zero_zsmul]
  
  obtain ⟨η, hη⟩ := degree_descent hneg htame_all
  
  have hη0 : η = 0 := by
    have h1 : spInf (p := p) (K2.map (p := p) (RatFunc.C : F →+* RatFunc F) η) = η := spInf_const η
    rw [hη] at h1
    rw [← h1]
    change spInf (p := p) (sym (RatFunc F) p (polyUnit P hPi.ne_zero) aC) = 0
    rw [spInf, K2.lift_sym]
    have hacP : acInf (polyUnit P hPi.ne_zero) = 1 := by
      have h1' : (polyUnit P hPi.ne_zero : RatFunc F) =
          algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 := by simp [polyUnit, div_one]
      have hne : algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
        h1' ▸ (polyUnit P hPi.ne_zero).ne_zero
      have heq : polyUnit P hPi.ne_zero = Units.mk0 _ hne := Units.ext h1'
      ext; rw [heq, acInf_div hPi.ne_zero one_ne_zero hne, hPm.leadingCoeff, Polynomial.leadingCoeff_one, div_one]; rfl
    rw [hacP, sym_one_left]
  have hξ0 : ξ = 0 := by rw [← hη, hη0, map_zero]
  
  have hP0_ne : P.coeff 0 ≠ 0 := fun h0 => hk (by rw [hnorm_eq, h0, mul_zero])
  have hsp0 : sym F p (Units.mk0 (P.coeff 0) hP0_ne) a = 0 := by
    have h0 := congrArg (spZero (F := F) (p := p)) hξ0
    rw [map_zero] at h0
    change sym F p (acZero (polyUnit P hPi.ne_zero)) (acZero aC) = 0 at h0
    have hacP : acZero (polyUnit P hPi.ne_zero) = Units.mk0 (P.coeff 0) hP0_ne := by
      have h1' : (polyUnit P hPi.ne_zero : RatFunc F) =
          algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 := by simp [polyUnit, div_one]
      have hne : algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
        h1' ▸ (polyUnit P hPi.ne_zero).ne_zero
      have heq : polyUnit P hPi.ne_zero = Units.mk0 _ hne := Units.ext h1'
      ext
      rw [heq, acZero_div hPi.ne_zero one_ne_zero hne, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0_ne),
        Polynomial.trailingCoeff, Polynomial.natTrailingDegree_one, Polynomial.coeff_one_zero, div_one]
      rfl
    have hacA : acZero aC = a := acZero_C a
    rwa [hacP, hacA] at h0
  
  have hsym_norm : sym F p a (Units.mk0 (Algebra.norm F k) hk) = 0 := by
    have hu_eq : Units.mk0 (Algebra.norm F k) hk = (-1 : Fˣ) ^ p * Units.mk0 (P.coeff 0) hP0_ne := by
      ext; simpa using hnorm_eq
    rw [hu_eq, sym_mul_right, sym_pow_p_right, zero_add, sym_swap, hsp0, neg_zero]
  have hfin := congrArg (toMilnorK F p) hsym_norm
  simpa using hfin

 
private theorem kummer_norm_relation (m p : ℕ) (hp : p.Prime)
    (a : (MvRatFunc (Fin m) ℂ)ˣ)
    (k : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (a : MvRatFunc (Fin m) ℂ)))
    (hk : Algebra.norm (MvRatFunc (Fin m) ℂ) k ≠ 0) :
    MilnorK.of p a * MilnorK.of p (Units.mk0 _ hk) = 0 :=
  kummer_norm_relation_field hp (neg_one_is_pow_p m p hp) (exists_prim_root m p hp) a k hk

end NormRelation

end OMA.P_MilnorK_Norm

theorem _root_.OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H1 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1.H1 :=
  fun m p hp a k hk => OMA.P_MilnorK_Norm.kummer_norm_relation m p hp a k hk
end
end CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H1
end

section
namespace CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H2
section
namespace OMA.P_TsenLang

open MvPolynomial

 

section CommonZero

variable {k : Type*} [Field k]

 
private noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j => if (j : ℕ) < i then 0 else X j

private lemma kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs <;> simp_all
  omega

private lemma ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  change kill N (i + 1) (kill N i f) = 0
  rw [hf, map_zero]

private lemma height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := hstep

private lemma mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

 

private theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq _ => ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)

private theorem exists_common_zero_fintype [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

end CommonZero

 

section BoxCount

 

private lemma exists_box_size {m d N r : ℕ} (hN : d ^ m < N) :
    ∃ t : ℕ, (d * t + r + 1) ^ m < N * (t + 1) ^ m := by
  have hlim : Filter.Tendsto (fun t : ℕ => ((d * t + r + 1 : ℝ) / (t + 1)) ^ m)
      Filter.atTop (nhds ((d : ℝ) ^ m)) := by
    have h1 : Filter.Tendsto (fun t : ℕ => (d * (t : ℝ) + (r + 1 : ℝ)) / ((t : ℝ) + 1))
        Filter.atTop (nhds (d : ℝ)) := by
      have hrewrite : (fun t : ℕ => (d * (t : ℝ) + (r + 1 : ℝ)) / ((t : ℝ) + 1)) =
          fun t : ℕ => (d : ℝ) + ((r + 1 : ℝ) - d) / ((t : ℝ) + 1) := by
        funext t
        have ht : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrewrite]
      have hdiv : Filter.Tendsto (fun t : ℕ => ((r + 1 : ℝ) - d) / ((t : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    simpa [add_assoc] using h1.pow m
  have hlt_real : (d : ℝ) ^ m < (N : ℝ) := by exact_mod_cast hN
  have hev : ∀ᶠ t : ℕ in Filter.atTop, ((d * t + r + 1 : ℝ) / (t + 1)) ^ m < (N : ℝ) :=
    hlim.eventually (gt_mem_nhds hlt_real)
  obtain ⟨t, ht⟩ := hev.exists
  refine ⟨t, ?_⟩
  have hpos : (0 : ℝ) < ((t : ℝ) + 1) ^ m := by positivity
  rw [div_pow, div_lt_iff₀ hpos] at ht
  exact_mod_cast ht

 
private noncomputable def toFinsupp {m B : ℕ} (a : Fin m → Fin (B + 1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j : ℕ))

@[simp]
private lemma toFinsupp_apply {m B : ℕ} (a : Fin m → Fin (B + 1)) (j : Fin m) :
    toFinsupp a j = (a j : ℕ) := rfl

private lemma degreeOf_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (j : σ) (p : MvPolynomial σ R) : degreeOf j (map f p) ≤ degreeOf j p := by
  rw [degreeOf_le_iff]
  intro e he
  exact monomial_le_degreeOf j (support_map_subset f p he)

private lemma degreeOf_pow_le {σ R : Type*} [CommSemiring R] (j : σ) (p : MvPolynomial σ R) (n : ℕ) :
    degreeOf j (p ^ n) ≤ n * degreeOf j p := by
  induction n with
  | zero => simp [degreeOf_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degreeOf_mul_le j (p ^ n) p).trans (Nat.add_le_add_right ih _)

private lemma degreeOf_prod_le {σ ι R : Type*} [CommSemiring R] (j : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    degreeOf j (∏ i ∈ s, f i) ≤ ∑ i ∈ s, degreeOf j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degreeOf_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degreeOf_mul_le j (f a) (∏ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma degreeOf_sum_le {σ ι R : Type*} [CommSemiring R] (j : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) {B : ℕ} (hB : ∀ i ∈ s, degreeOf j (f i) ≤ B) :
    degreeOf j (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degreeOf_add_le j _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s)) (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)))

 

private theorem tsen_lang_poly (m d N : ℕ) (Φ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℂ))
    (hd : 0 < d) (hΦ : Φ.IsHomogeneous d) (hN : d ^ m < N) :
    ∃ v : Fin N → MvPolynomial (Fin m) ℂ, v ≠ 0 ∧ eval v Φ = 0 := by
  classical
  
  set r : ℕ := ∑ e ∈ Φ.support, ∑ j : Fin m, degreeOf j (Φ.coeff e)
  have hr : ∀ e ∈ Φ.support, ∀ j : Fin m, degreeOf j (Φ.coeff e) ≤ r := by
    intro e he j
    calc degreeOf j (Φ.coeff e)
        ≤ ∑ j' : Fin m, degreeOf j' (Φ.coeff e) :=
          Finset.single_le_sum (f := fun j' => degreeOf j' (Φ.coeff e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ r := Finset.single_le_sum (f := fun e' => ∑ j' : Fin m, degreeOf j' (Φ.coeff e')) (fun _ _ => Nat.zero_le _) he
  
  obtain ⟨t, ht⟩ := exists_box_size (r := r) hN
  
  let σ := Fin N × (Fin m → Fin (t + 1))
  let R := MvPolynomial σ ℂ
  
  let V : Fin N → MvPolynomial (Fin m) R := fun i =>
    ∑ a : Fin m → Fin (t + 1), monomial (toFinsupp a) (X (i, a) : R)
  have hV_deg : ∀ i : Fin N, ∀ j : Fin m, degreeOf j (V i) ≤ t := by
    intro i j
    apply degreeOf_sum_le
    intro a _
    rw [degreeOf_le_iff]
    intro e he
    have heq : e = toFinsupp a := by
      have := support_monomial_subset he
      simpa using this
    rw [heq, toFinsupp_apply]
    exact Nat.lt_succ_iff.mp (a j).isLt
  
  let liftCoeff : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) R :=
    MvPolynomial.map (MvPolynomial.C : ℂ →+* R)
  let Q : MvPolynomial (Fin m) R := eval V (MvPolynomial.map liftCoeff Φ)
  
  have hQ_deg : ∀ j : Fin m, degreeOf j Q ≤ d * t + r := by
    intro j
    have hQ_eq : Q = ∑ e ∈ Φ.support,
        liftCoeff (Φ.coeff e) * ∏ i : Fin N, (V i) ^ (e i) := by
      have h1 : Q = eval₂ liftCoeff V Φ := eval_map liftCoeff V Φ
      rw [h1, eval₂_eq']
    rw [hQ_eq]
    apply degreeOf_sum_le
    intro e he
    have hdeg_e : ∑ i : Fin N, e i = d := by
      have := hΦ (mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    calc degreeOf j (liftCoeff (Φ.coeff e) * ∏ i : Fin N, (V i) ^ (e i))
        ≤ degreeOf j (liftCoeff (Φ.coeff e)) + degreeOf j (∏ i : Fin N, (V i) ^ (e i)) :=
          degreeOf_mul_le j _ _
      _ ≤ r + ∑ i : Fin N, degreeOf j ((V i) ^ (e i)) :=
          Nat.add_le_add ((degreeOf_map_le' _ j _).trans (hr e he j)) (degreeOf_prod_le j _ _)
      _ ≤ r + ∑ i : Fin N, e i * t :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
            (degreeOf_pow_le j (V i) (e i)).trans (Nat.mul_le_mul_left _ (hV_deg i j))) _
      _ = r + (∑ i : Fin N, e i) * t := by rw [Finset.sum_mul]
      _ = d * t + r := by rw [hdeg_e]; omega
  
  let evalV : (σ → ℂ) → Fin N → MvPolynomial (Fin m) ℂ := fun c i =>
    MvPolynomial.map (eval c) (V i)
  have hmap_Q : ∀ c : σ → ℂ, MvPolynomial.map (eval c) Q = eval (evalV c) Φ := by
    intro c
    have hcomp : (MvPolynomial.map (eval c)).comp liftCoeff = RingHom.id (MvPolynomial (Fin m) ℂ) := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp only [RingHom.comp_apply, RingHom.id_apply, liftCoeff, map_C]; exact congrArg C (eval_C x)
      · intro j; simp [liftCoeff]
    have hQ2 : Q = eval₂ liftCoeff V Φ := by simp [Q, eval_map]
    rw [hQ2, hom_eval₂, hcomp]
    rfl
  
  let eqs : Finset R := Finset.univ.image (fun b : Fin m → Fin (d * t + r + 1) => Q.coeff (toFinsupp b))
  have heqs_card : eqs.card < Fintype.card σ := by
    calc eqs.card ≤ (Finset.univ : Finset (Fin m → Fin (d * t + r + 1))).card := Finset.card_image_le
      _ = (d * t + r + 1) ^ m := by simp
      _ < N * (t + 1) ^ m := ht
      _ = Fintype.card σ := by simp [σ]
  have heqs_zero : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    have h0 : eval (0 : σ → ℂ) (Q.coeff (toFinsupp b)) =
        (MvPolynomial.map (eval (0 : σ → ℂ)) Q).coeff (toFinsupp b) := by
      rw [coeff_map]
    rw [← eval_zero, h0, hmap_Q]
    have hV0 : evalV 0 = 0 := by
      funext i
      simp [evalV, V]
    rw [hV0]
    have hΦ0 : eval (0 : Fin N → MvPolynomial (Fin m) ℂ) Φ = 0 := by
      rw [eval_zero]
      exact hΦ.coeff_eq_zero (by simp; omega)
    rw [hΦ0, coeff_zero]
  
  obtain ⟨c, hc0, hceq⟩ := exists_common_zero_fintype eqs heqs_card heqs_zero
  refine ⟨evalV c, ?_, ?_⟩
  · intro hv0
    apply hc0
    funext ⟨i, a⟩
    have hi : evalV c i = 0 := congrFun hv0 i
    have hcoeff := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff (toFinsupp a)) hi
    simp only [coeff_zero, evalV, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single a] at hcoeff
    · simpa using hcoeff
    · intro a' _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext j
      apply Fin.ext
      exact congrArg (fun f : Fin m →₀ ℕ => f j) heq
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · rw [← hmap_Q c]
    ext e
    rw [coeff_map, coeff_zero]
    by_cases hle : ∀ j : Fin m, e j ≤ d * t + r
    · let b : Fin m → Fin (d * t + r + 1) := fun j => ⟨e j, Nat.lt_succ_of_le (hle j)⟩
      have he_eq : e = toFinsupp b := by ext j; rfl
      rw [he_eq]
      exact hceq (Q.coeff (toFinsupp b)) (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    · push Not at hle
      obtain ⟨j, hj⟩ := hle
      have hnot : e ∉ Q.support := fun hmem =>
        not_le_of_gt hj ((monomial_le_degreeOf j hmem).trans (hQ_deg j))
      rw [notMem_support_iff.mp hnot, map_zero]

end BoxCount

 

private theorem tsen_lang (m d N : ℕ) (Φ : MvPolynomial (Fin N) (MvRatFunc (Fin m) ℂ))
    (hd : 0 < d) (hΦ : Φ.IsHomogeneous d) (hN : d ^ m < N) :
    ∃ v : Fin N → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ eval v Φ = 0 := by
  classical
  let A := MvPolynomial (Fin m) ℂ
  let K := MvRatFunc (Fin m) ℂ
  let ι : A →+* K := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  
  let sec := fun e : Fin N →₀ ℕ => IsLocalization.sec (nonZeroDivisors A) (Φ.coeff e)
  let num : (Fin N →₀ ℕ) → A := fun e => (sec e).1
  let den : (Fin N →₀ ℕ) → A := fun e => ((sec e).2 : A)
  have hden_ne : ∀ e, den e ≠ 0 := fun e => nonZeroDivisors.ne_zero (sec e).2.2
  have hsec_eq : ∀ e, ι (num e) = ι (den e) * Φ.coeff e := fun e => by
    have h := IsLocalization.sec_spec (nonZeroDivisors A) (Φ.coeff e)
    simpa [ι, num, den, sec, mul_comm] using h.symm
  
  let D : A := ∏ e ∈ Φ.support, den e
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hden_ne e
  
  let c : (Fin N →₀ ℕ) → A := fun e => num e * ∏ e' ∈ Φ.support.erase e, den e'
  let Φ' : MvPolynomial (Fin N) A := ∑ e ∈ Φ.support, monomial e (c e)
  have hΦ'_hom : Φ'.IsHomogeneous d := by
    intro e he
    have he_supp : e ∈ Φ.support := by
      by_contra hnot
      have h0 : Φ'.coeff e = 0 := by
        simp only [Φ', coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun e' he' => if_neg (fun (h : e' = e) => hnot (h ▸ he'))
      exact he h0
    exact hΦ (mem_support_iff.mp he_supp)
  have hΦ'_map : MvPolynomial.map ι Φ' = C (ι D) * Φ := by
    ext e
    rw [coeff_map, coeff_C_mul]
    by_cases he : e ∈ Φ.support
    · simp only [Φ', coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single e]
      · simp only [↓reduceIte, c, map_mul, map_prod]
        rw [hsec_eq e]
        have hD_split : ι D = ι (den e) * ∏ e' ∈ Φ.support.erase e, ι (den e') := by
          simp only [D, map_prod]
          exact (Finset.mul_prod_erase Φ.support (fun e' => ι (den e')) he).symm
        rw [hD_split]; ring
      · intro e' _ hne; exact if_neg hne
      · intro hnot; exact absurd he hnot
    · have h0 : Φ.coeff e = 0 := notMem_support_iff.mp he
      have h0' : Φ'.coeff e = 0 := by
        simp only [Φ', coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun e' he' => if_neg (fun (h : e' = e) => he (h ▸ he'))
      rw [h0, h0', map_zero, mul_zero]
  
  obtain ⟨v, hv0, hvΦ'⟩ := tsen_lang_poly m d N Φ' hd hΦ'_hom hN
  refine ⟨fun i => ι (v i), ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    exact hι_inj (by simpa using congrFun h i)
  · have heval : eval (fun i => ι (v i)) (MvPolynomial.map ι Φ') = 0 := by
      rw [eval_map]
      have h := MvPolynomial.hom_eval₂ Φ' (RingHom.id A) ι v
      simp only [RingHom.comp_id] at h
      rw [← h]
      change ι (eval v Φ') = 0
      rw [hvΦ', map_zero]
    rw [hΦ'_map, eval_mul, eval_C] at heval
    have hιD : ι D ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hD_ne
    exact (mul_eq_zero.mp heval).resolve_left hιD

end OMA.P_TsenLang

theorem _root_.OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H2 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1.H2 :=
  fun m d N Φ hd hΦ hN => OMA.P_TsenLang.tsen_lang m d N Φ hd hΦ hN
end
end CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H2
end

section
theorem OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1.H1 :=
  OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1.main OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H1 OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1_H2
end

section
namespace CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H2
section
namespace OMA.Artin2

open MvPolynomial

variable {k : Type*} [Field k]

 
noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

theorem kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

theorem ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  erw [hf]
  simp

theorem height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := this

theorem mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

 

theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq hqM ↦ ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)



theorem exists_common_zero' [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

 
noncomputable def mono (j l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 l

@[simp] lemma mono_zero (j l : ℕ) : mono j l 0 = j := by simp [mono]
@[simp] lemma mono_one (j l : ℕ) : mono j l 1 = l := by simp [mono]
lemma eq_mono (m : Fin 2 →₀ ℕ) : m = mono (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

lemma degreeOf_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (n : Fin 2) (p : MvPolynomial (Fin 2) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro m hm
  exact monomial_le_degreeOf n (support_map_subset f p hm)

 

theorem lang_poly (P : Fin 5 → MvPolynomial (Fin 2) ℂ) :
    ∃ W : Fin 5 → MvPolynomial (Fin 2) ℂ, W ≠ 0 ∧ ∑ i, P i * W i ^ 2 = 0 := by
  classical
  set r := ∑ i, (degreeOf 0 (P i) + degreeOf 1 (P i)) with hr
  set S := 5 * r + 5 with hS
  set E := 11 * r + 9 with hE
  have hPr : ∀ i n, degreeOf n (P i) ≤ r := by
    intro i n
    have h1 : degreeOf 0 (P i) + degreeOf 1 (P i) ≤ r :=
      Finset.single_le_sum (f := fun i ↦ degreeOf 0 (P i) + degreeOf 1 (P i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    fin_cases n <;> simp <;> omega
  let U := Fin 5 × Fin S × Fin S
  let V : Fin 5 → MvPolynomial (Fin 2) (MvPolynomial U ℂ) := fun i ↦
    ∑ jl : Fin S × Fin S, monomial (mono jl.1 jl.2) (X (i, jl.1, jl.2))
  let Q : MvPolynomial (Fin 2) (MvPolynomial U ℂ) := ∑ i, map C (P i) * V i ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin E × Fin E)).image fun jl ↦ coeff (mono jl.1 jl.2) Q
  have hV : ∀ i n, degreeOf n (V i) ≤ S - 1 := by
    intro i n
    rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨jl, -, hjl⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have := support_monomial_subset hjl
    rw [Finset.mem_singleton] at this
    subst this
    have h1 := jl.1.isLt
    have h2 := jl.2.isLt
    fin_cases n <;> simp <;> omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le' C n _).trans (hPr i n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV i n)
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, E ≤ m 0 ∨ E ≤ m 1 → coeff m Q = 0 := by
    intro m hm
    by_contra hc
    have hsupp : m ∈ Q.support := mem_support_iff.mpr hc
    have h0 := (monomial_le_degreeOf 0 hsupp).trans (hQ 0)
    have h1 := (monomial_le_degreeOf 1 hsupp).trans (hQ 1)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ i, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V i) = 0 := by
      intro i
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, U]
    nlinarith
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨jl, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : Fin 5 → MvPolynomial (Fin 2) ℂ := fun i ↦ map (eval t) (V i)
  have hmapQ : map (eval t) Q = ∑ i, P i * W i ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m 0 < E ∧ m 1 < E
    · apply ht
      refine Finset.mem_image.mpr ⟨(⟨m 0, hm.1⟩, ⟨m 1, hm.2⟩), Finset.mem_univ _, ?_⟩
      simp only
      rw [← eq_mono m]
    · rw [hcoeff m (by omega), map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨i, j, l⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWi : W i = 0 := congrFun hW i
  have key : coeff (mono j l) (W i) = t (i, j, l) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single (j, l)]
    · simp
    · rintro ⟨j', l'⟩ _ hne
      rw [if_neg]
      intro h
      apply hne
      have e0 := congrArg (fun m ↦ m 0) h
      have e1 := congrArg (fun m ↦ m 1) h
      simp only [mono_zero, mono_one] at e0 e1
      ext <;> simp [e0, e1]
    · simp
  rw [← key, hWi, coeff_zero]
  rfl



 
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

 
theorem lang_poly_gen {m : ℕ} {ι : Type*} [Fintype ι] (P : ι → MvPolynomial (Fin m) ℂ)
    (r S : ℕ) (hr : ∀ j n, degreeOf n (P j) ≤ r) (hS : 0 < S)
    (hcnt : (r + 2 * S - 1) ^ m < Fintype.card ι * S ^ m) :
    ∃ W : ι → MvPolynomial (Fin m) ℂ, W ≠ 0 ∧ ∑ j, P j * W j ^ 2 = 0 := by
  classical
  set E := r + 2 * S - 1 with hE
  let U := ι × (Fin m → Fin S)
  let V : ι → MvPolynomial (Fin m) (MvPolynomial U ℂ) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U ℂ) := ∑ j, map C (P j) * V j ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro d hd
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le'' C n _).trans (hr j n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV j n)
  have hcoeff : ∀ d : Fin m →₀ ℕ, (∃ n, E ≤ d n) → coeff d Q = 0 := by
    rintro d ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ j, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : ι → MvPolynomial (Fin m) ℂ := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ j, P j * W j ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    by_cases hd : ∀ n, d n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨d n, hd n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hd
      rw [hcoeff d hd, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

 
theorem exists_side (m r N : ℕ) (hN : 2 ^ m < N) :
    ∃ S, 0 < S ∧ (r + 2 * S - 1) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + 2) ^ m) Filter.atTop
      (nhds ((0 + 2) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const 2).pow m
  have hlt : ((0 : ℝ) + 2) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + 2 * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + 2) ^ m * (S : ℝ) ^ m = ((r + 2 * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  have h2 : (r + 2 * S) ^ m < N * S ^ m := by exact_mod_cast h1
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ _) m) h2

 
theorem isotropic_gen {m : ℕ} {ι : Type*} [Fintype ι] (hι : 2 ^ m < Fintype.card ι)
    (q : ι → MvRatFunc (Fin m) ℂ) :
    ∃ v : ι → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ ∑ j, q j * v j ^ 2 = 0 := by
  classical
  have hex : ∀ j, ∃ nd : MvPolynomial (Fin m) ℂ × MvPolynomial (Fin m) ℂ, nd.2 ≠ 0 ∧
      q j = algebraMap _ (MvRatFunc (Fin m) ℂ) nd.1 / algebraMap _ (MvRatFunc (Fin m) ℂ) nd.2 := by
    intro j
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℂ) (q j)
    exact ⟨(n, d), nonZeroDivisors.ne_zero hd, h.symm⟩
  choose nd hd hq using hex
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) :=
    IsFractionRing.injective _ _
  let P : ι → MvPolynomial (Fin m) ℂ := fun j ↦
    (nd j).1 * ∏ k ∈ Finset.univ.erase j, (nd k).2
  set r := ∑ j, ∑ n, degreeOf n (P j)
  have hr : ∀ j n, degreeOf n (P j) ≤ r := by
    intro j n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (P j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun j ↦ ∑ n, degreeOf n (P j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨S, hS, hcnt⟩ := exists_side m r (Fintype.card ι) hι
  obtain ⟨W, hW0, hW⟩ := lang_poly_gen P r S hr hS hcnt
  set Dn := ∏ k, (nd k).2
  have hDn : algebraMap _ (MvRatFunc (Fin m) ℂ) Dn ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k)
  have hP : ∀ j, algebraMap _ (MvRatFunc (Fin m) ℂ) (P j) =
      q j * algebraMap _ (MvRatFunc (Fin m) ℂ) Dn := by
    intro j
    have hdj : algebraMap _ (MvRatFunc (Fin m) ℂ) (nd j).2 ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hd j)
    simp only [P, Dn, map_mul, map_prod, hq j]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (nd k).2) (Finset.mem_univ j)]
    field_simp
  refine ⟨fun j ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff _ hinj).mp this
  · have := congrArg (algebraMap _ (MvRatFunc (Fin m) ℂ)) hW
    simp only [map_sum, map_mul, map_pow, map_zero, hP] at this
    have h2 : (∑ j, q j * algebraMap _ (MvRatFunc (Fin m) ℂ) (W j) ^ 2) *
        algebraMap _ (MvRatFunc (Fin m) ℂ) Dn = 0 := by
      rw [Finset.sum_mul, ← this]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact (mul_eq_zero.mp h2).resolve_right hDn

end OMA.Artin2


namespace OMA.Artin2K

open MilnorK

variable {F : Type*} [Field F]

theorem add_self_eq_zero (x : MilnorK F 2) : x + x = 0 := by
  have h2 : (2 : MilnorK F 2) = 0 := by exact_mod_cast natCast_eq_zero (F := F) 2
  rw [← two_mul, h2, zero_mul]

theorem neg_eq_self (x : MilnorK F 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero]

theorem of_sq (u : Fˣ) : of 2 (u ^ 2) = 0 := by
  rw [of_pow, two_smul, add_self_eq_zero]

theorem of_neg_one (hi : ∃ i : F, i * i = -1) : of 2 (-1 : Fˣ) = 0 := by
  obtain ⟨i, hi⟩ := hi
  have hi0 : i ≠ 0 := by
    rintro rfl; simp at hi
  have : (-1 : Fˣ) = (Units.mk0 i hi0) ^ 2 := by
    ext; simp [sq, hi]
  rw [this, of_sq]

theorem of_neg (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 (-a) = of 2 a := by
  rw [show -a = (-1) * a by simp, of_mul, of_neg_one hi, zero_add]

theorem of_mul_self (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 a * of 2 a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of 2 a * of 2 b = 0 := of_mul_of_eq_zero 2 a b (by simp [b])
  have hc : of 2 a⁻¹ * of 2 c = 0 := of_mul_of_eq_zero 2 a⁻¹ c (by simp [c])
  have hc' : of 2 a * of 2 c = 0 := by
    rw [of_inv, neg_eq_self] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have : of 2 a * of 2 (-a) = 0 := by
    rw [hneg, of_mul, of_inv, neg_eq_self, mul_add, hb, hc', add_zero]
  rwa [of_neg hi] at this

theorem of_comm (hi : ∃ i : F, i * i = -1) (a b : Fˣ) : of 2 a * of 2 b = of 2 b * of 2 a := by
  have h := of_mul_self hi (a * b)
  rw [of_mul, add_mul, mul_add, mul_add, of_mul_self hi a, of_mul_self hi b, zero_add,
    add_zero] at h
  rw [← neg_eq_self (of 2 b * of 2 a)]
  exact eq_neg_of_add_eq_zero_left h

 
theorem steinberg2 (hi : ∃ i : F, i * i = -1) (s t e : Fˣ) (h : (s : F) + t = e) :
    of 2 s * of 2 t = of 2 e * of 2 (s * t) := by
  have hst : of 2 (s * e⁻¹) * of 2 (t * e⁻¹) = 0 :=
    of_mul_of_eq_zero 2 _ _ (by
      have he : (e : F) ≠ 0 := e.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp; linear_combination h)
  simp only [of_mul, of_inv, neg_eq_self] at hst
  rw [add_mul, mul_add, mul_add, of_mul_self hi e, add_zero] at hst
  rw [of_mul, mul_add, of_comm hi e s]
  have h3 : of 2 s * of 2 t = -(of 2 s * of 2 e + of 2 e * of 2 t) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hst)
  rw [h3, neg_eq_self]

 
theorem slot2 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2) :
    of 2 a * of 2 b = of 2 e * of 2 (a * b) := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; subst hx; simp at h
    have he : e = b * (Units.mk0 y hy) ^ 2 := by ext; simp [h, hx]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, add_zero, of_comm hi]
  by_cases hy : y = 0
  · have he : e = a * (Units.mk0 x hx) ^ 2 := by ext; simp [h, hy]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, zero_add]
  set s := a * (Units.mk0 x hx) ^ 2
  set t := b * (Units.mk0 y hy) ^ 2
  have hst := steinberg2 hi s t e (by simp [s, t, h])
  have e1 : of 2 s = of 2 a := by simp only [s, of_mul, of_sq, add_zero]
  have e2 : of 2 t = of 2 b := by simp only [t, of_mul, of_sq, add_zero]
  have e3 : of 2 (s * t) = of 2 (a * b) := by
    simp only [s, t, of_mul, of_sq, add_zero]
  rw [e1, e2, e3] at hst
  exact hst

 
theorem norm_slot (hi : ∃ i : F, i * i = -1) (b u : Fˣ) (x z : F) (h : (u : F) = x ^ 2 + b * z ^ 2) :
    of 2 u * of 2 b = 0 := by
  have := slot2 hi b 1 u z x (by rw [h]; simp; ring)
  rw [of_one, mul_zero, mul_one] at this
  exact this.symm

 
theorem slot3 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y z : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2 + a * b * z ^ 2) :
    ∃ f : Fˣ, of 2 a * of 2 b = of 2 e * of 2 f := by
  by_cases hu : x ^ 2 + (b : F) * z ^ 2 = 0
  · exact ⟨a * b, slot2 hi a b e 0 y (by rw [h]; linear_combination (a : F) * hu)⟩
  set u := Units.mk0 _ hu
  have hub := norm_slot hi b u x z rfl
  refine ⟨a * u * b, ?_⟩
  have h2 := slot2 hi (a * u) b e 1 y (by rw [h]; simp [u]; ring)
  rw [of_mul 2 a u, add_mul, hub, add_zero] at h2
  exact h2

 
theorem slot3_zero (hi : ∃ i : F, i * i = -1) (a b : Fˣ) (x y z : F) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : (a : F) * x ^ 2 + b * y ^ 2 + a * b * z ^ 2 = 0) : of 2 a * of 2 b = 0 := by
  by_cases hu : x ^ 2 + (b : F) * z ^ 2 = 0
  · have hy : (b : F) * y ^ 2 = 0 := by linear_combination h - (a : F) * hu
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hy with hb | hy
      · exact absurd hb b.ne_zero
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
    have hz : z ≠ 0 := by
      rintro rfl
      have : x = 0 := by simpa using hu
      rcases hne with h1 | h1 | h1 <;> contradiction
    have hx : x ≠ 0 := by
      rintro rfl
      have : (b : F) * z ^ 2 = 0 := by simpa using hu
      rcases mul_eq_zero.mp this with hb | hz'
      · exact b.ne_zero hb
      · exact hz (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz')
    have hb : b = -(Units.mk0 x hx * (Units.mk0 z hz)⁻¹) ^ 2 := by
      ext
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hu
    rw [hb, of_neg hi, of_sq, mul_zero]
  · set u := Units.mk0 _ hu
    have hub := norm_slot hi b u x z rfl
    have hy : y ≠ 0 := by
      rintro rfl
      apply hu
      have : (a : F) * (x ^ 2 + b * z ^ 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left a.ne_zero
    
    have ha : a = -(b * (Units.mk0 y hy) ^ 2 * u⁻¹) := by
      ext
      have hu0 : (u : F) ≠ 0 := u.ne_zero
      simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
      simp only [u, Units.val_mk0]
      linear_combination h
    rw [ha, of_neg hi, of_mul, of_mul, of_sq, add_zero, of_inv, neg_eq_self, add_mul,
      of_mul_self hi, hub, add_zero]

 

theorem sum_two (hi : ∃ i : F, i * i = -1) (hu : ∀ q : Fin 5 → F, ∃ v : Fin 5 → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0)
    (a b c d : Fˣ) : ∃ e f : Fˣ, of 2 a * of 2 b + of 2 c * of 2 d = of 2 e * of 2 f := by
  obtain ⟨i, hi'⟩ := hi
  obtain ⟨v, hv0, hv⟩ := hu ![a, b, a * b, c, d]
  replace hv : (a : F) * v 0 ^ 2 + b * v 1 ^ 2 + a * b * v 2 ^ 2 + c * v 3 ^ 2 + d * v 4 ^ 2 = 0 := by
    simpa [Fin.sum_univ_five] using hv
  set E : F := a * v 0 ^ 2 + b * v 1 ^ 2 + a * b * v 2 ^ 2 with hE
  by_cases hE0 : E = 0
  · have hcd : (c : F) * v 3 ^ 2 + d * v 4 ^ 2 = 0 := by linear_combination hv - hE0
    by_cases hx : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0
    · refine ⟨c, d, ?_⟩
      rw [slot3_zero ⟨i, hi'⟩ a b _ _ _ hx hE0, zero_add]
    · push Not at hx
      have hy : v 3 ≠ 0 ∨ v 4 ≠ 0 := by
        by_contra hy; push Not at hy
        apply hv0; funext j; fin_cases j <;> simp [hx, hy]
      refine ⟨a, b, ?_⟩
      have := slot3_zero ⟨i, hi'⟩ c d (v 3) (v 4) 0 (by tauto) (by simpa using hcd)
      rw [this, add_zero]
  · set e := Units.mk0 E hE0
    obtain ⟨f, hf⟩ := slot3 ⟨i, hi'⟩ a b e (v 0) (v 1) (v 2) rfl
    have hcd := slot2 ⟨i, hi'⟩ c d e (i * v 3) (i * v 4) (by
      simp only [e, Units.val_mk0]
      linear_combination (-(c : F) * v 3 ^ 2 - d * v 4 ^ 2) * hi' + hv)
    refine ⟨e, f * (c * d), ?_⟩
    rw [hf, hcd, ← mul_add, ← of_mul]

end OMA.Artin2K

namespace OMA.PfK

theorem sqrt_neg_one (m : ℕ) : ∃ i : MvRatFunc (Fin m) ℂ, i * i = -1 :=
  ⟨algebraMap (MvPolynomial (Fin m) ℂ) _ (MvPolynomial.C Complex.I), by
    rw [← map_mul, ← MvPolynomial.C_mul, Complex.I_mul_I, MvPolynomial.C_neg,
      MvPolynomial.C_1, map_neg, map_one]⟩

end OMA.PfK

namespace OMA.SW

open MilnorK

variable {F : Type*} [Field F]

 
noncomputable def e : List Fˣ → MilnorK F 2
  | [] => 0
  | c :: L => of 2 c * of 2 L.prod + e L

@[simp] lemma e_nil : e ([] : List Fˣ) = 0 := rfl
@[simp] lemma e_cons (c : Fˣ) (L : List Fˣ) : e (c :: L) = of 2 c * of 2 L.prod + e L := rfl

lemma two_add (x : MilnorK F 2) : x + x = 0 := OMA.Artin2K.add_self_eq_zero x

lemma e_cons_congr (c : Fˣ) {L L' : List Fˣ} (he : e L = e L')
    (hp : of 2 L.prod = of 2 L'.prod) : e (c :: L) = e (c :: L') := by
  simp only [e_cons, hp, he]

lemma e_scale (c t : Fˣ) (L : List Fˣ) : e ((c * t ^ 2) :: L) = e (c :: L) := by
  simp only [e_cons, of_mul, OMA.Artin2K.of_sq, add_zero]


lemma e_swap (hi : ∃ i : F, i * i = -1) (a b : Fˣ) (L : List Fˣ) : e (a :: b :: L) = e (b :: a :: L) := by
  simp only [e_cons, List.prod_cons, of_mul, mul_add]
  rw [OMA.Artin2K.of_comm hi a b]; abel

lemma e_pair (hi : ∃ i : F, i * i = -1) (c : Fˣ) (L : List Fˣ) : e (c :: c :: L) = e L := by
  simp only [e_cons, List.prod_cons, of_mul, mul_add, OMA.Artin2K.of_mul_self hi, zero_add]
  rw [← add_assoc, two_add, zero_add]

 
lemma e_move (hi : ∃ i : F, i * i = -1) (c d c' : Fˣ) (x y : F) (h : (c' : F) = c * x ^ 2 + d * y ^ 2) (L : List Fˣ) :
    e (c :: d :: L) = e (c' :: (c * d * c') :: L) := by
  have hs := OMA.Artin2K.slot2 hi c d c' x y h
  rw [of_mul, mul_add] at hs
  simp only [e_cons, List.prod_cons, of_mul, mul_add, add_mul, OMA.Artin2K.of_mul_self hi]
  have h2 : of 2 c' * of 2 L.prod + of 2 c' * of 2 L.prod = 0 := two_add _
  calc of 2 c * of 2 d + of 2 c * of 2 L.prod + (of 2 d * of 2 L.prod + e L)
      = (of 2 c' * of 2 c + of 2 c' * of 2 d) + 0 + 0 + of 2 c * of 2 L.prod +
          of 2 d * of 2 L.prod + e L := by rw [← hs]; abel
    _ = of 2 c' * of 2 c + of 2 c' * of 2 d + 0 +
          (of 2 c' * of 2 L.prod + of 2 c' * of 2 L.prod) + of 2 c * of 2 L.prod +
          of 2 d * of 2 L.prod + e L := by rw [h2]
    _ = _ := by abel

lemma e_append (L₁ L₂ : List Fˣ) :
    e (L₁ ++ L₂) = e L₁ + e L₂ + of 2 L₁.prod * of 2 L₂.prod := by
  induction L₁ with
  | nil => simp
  | cons c L ih =>
    simp only [List.cons_append, e_cons, List.prod_append, List.prod_cons, of_mul, mul_add, ih,
      add_mul]
    abel

 
theorem rep (hi : ∃ i : F, i * i = -1) : ∀ (n : ℕ) (c : Fin n → Fˣ) (x : Fin n → F) (hs : ∑ i, (c i : F) * x i ^ 2 ≠ 0),
    ∃ R : List Fˣ, R.length + 1 = n ∧ e (Units.mk0 _ hs :: R) = e (List.ofFn c) ∧
      of 2 (Units.mk0 _ hs :: R).prod = of 2 (List.ofFn c).prod := by
  intro n
  induction n with
  | zero => intro c x hs; simp at hs
  | succ n ih =>
    intro c x hs
    rw [List.ofFn_succ]
    have hsum : ∑ i, (c i : F) * x i ^ 2 =
        c 0 * x 0 ^ 2 + ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 := Fin.sum_univ_succ _
    by_cases hx0 : x 0 = 0
    · have hs' : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 ≠ 0 := by
        rw [hsum, hx0] at hs; simpa using hs
      obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hs'
      have heq : Units.mk0 _ hs = Units.mk0 _ hs' := by ext; simp [hsum, hx0]
      refine ⟨c 0 :: R, by simp [hR], ?_, ?_⟩
      · rw [heq, e_swap hi]
        exact e_cons_congr (c 0) he (by simpa using hp)
      · rw [heq]
        simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp]; abel
    by_cases hr : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 = 0
    · have heq : Units.mk0 _ hs = c 0 * (Units.mk0 (x 0) hx0) ^ 2 := by
        ext; simp [hsum, hr]
      refine ⟨List.ofFn (fun i ↦ c i.succ), by simp, ?_, ?_⟩
      · rw [heq, e_scale]
      · rw [heq]; simp only [List.prod_cons, of_mul, OMA.Artin2K.of_sq, add_zero]
    · obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hr
      set s' := Units.mk0 _ hr
      have hmove := e_move hi (c 0) s' (Units.mk0 _ hs) (x 0) 1 (by simp [s', hsum]) R
      refine ⟨(c 0 * s' * Units.mk0 _ hs) :: R, by simp [hR], ?_, ?_⟩
      · rw [← hmove]
        exact e_cons_congr (c 0) he hp
      · simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp]
        have h2 := two_add (of 2 (Units.mk0 _ hs))
        calc of 2 (Units.mk0 _ hs) + (of 2 (c 0) + of 2 s' + of 2 (Units.mk0 _ hs) + of 2 R.prod)
            = (of 2 (Units.mk0 _ hs) + of 2 (Units.mk0 _ hs)) + of 2 (c 0) +
                (of 2 s' + of 2 R.prod) := by abel
          _ = _ := by rw [h2, zero_add]

 
theorem red (hi : ∃ i : F, i * i = -1) : ∀ (n : ℕ) (c : Fin n → Fˣ) (x : Fin n → F), x ≠ 0 →
    ∑ i, (c i : F) * x i ^ 2 = 0 →
    ∃ R : List Fˣ, R.length + 2 = n ∧ e R = e (List.ofFn c) ∧
      of 2 R.prod = of 2 (List.ofFn c).prod := by
  intro n
  induction n with
  | zero => intro c x hx _; exact absurd (funext fun i ↦ i.elim0) hx
  | succ n ih =>
    intro c x hx hsum0
    rw [List.ofFn_succ]
    have hsum : ∑ i, (c i : F) * x i ^ 2 =
        c 0 * x 0 ^ 2 + ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 := Fin.sum_univ_succ _
    by_cases hx0 : x 0 = 0
    · have hx' : (fun i : Fin n ↦ x i.succ) ≠ 0 := by
        intro h; apply hx; funext i
        refine Fin.cases hx0 (fun j ↦ ?_) i
        exact congrFun h j
      have hs' : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 = 0 := by
        rw [hsum, hx0] at hsum0; simpa using hsum0
      obtain ⟨R, hR, he, hp⟩ := ih (fun i ↦ c i.succ) (fun i ↦ x i.succ) hx' hs'
      refine ⟨c 0 :: R, by simp; omega, ?_, ?_⟩
      · exact e_cons_congr (c 0) he hp
      · simp only [List.prod_cons, of_mul, hp]
    · have hr : ∑ i : Fin n, (c i.succ : F) * x i.succ ^ 2 ≠ 0 := by
        intro h0
        rw [hsum, h0, add_zero] at hsum0
        exact (mul_ne_zero (c 0).ne_zero (pow_ne_zero 2 hx0)) hsum0
      obtain ⟨R, hR, he, hp⟩ := rep hi n (fun i ↦ c i.succ) (fun i ↦ x i.succ) hr
      obtain ⟨i, hi'⟩ := hi
      have hi0 : i ≠ 0 := by rintro rfl; simp at hi'
      have hs'eq : Units.mk0 _ hr = c 0 * (Units.mk0 (i * x 0) (mul_ne_zero hi0 hx0)) ^ 2 := by
        ext
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
        linear_combination hsum0 - hsum - (c 0 : F) * x 0 ^ 2 * hi'
      refine ⟨R, by omega, ?_, ?_⟩
      · have h1 := e_cons_congr (c 0) he hp
        rw [hs'eq, e_swap ⟨i, hi'⟩, e_scale, e_pair ⟨i, hi'⟩] at h1
        exact h1
      · simp only [List.prod_cons, of_mul] at hp ⊢
        rw [← hp, hs'eq, of_mul, OMA.Artin2K.of_sq, add_zero, ← add_assoc, two_add, zero_add]



 
theorem reduce_all (hi : ∃ i : F, i * i = -1) {m : ℕ} (hu : ∀ (ι : Type) [Fintype ι], 2 ^ m < Fintype.card ι →
      ∀ q : ι → F, ∃ v : ι → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0) :
    ∀ (N : ℕ) (L : List Fˣ), L.length = N → ∃ L' : List Fˣ, L'.length ≤ 2 ^ m ∧
      L'.length % 2 = L.length % 2 ∧ e L' = e L ∧ of 2 L'.prod = of 2 L.prod := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro L hL
    by_cases hN : L.length ≤ 2 ^ m
    · exact ⟨L, hN, rfl, rfl, rfl⟩
    obtain ⟨x, hx0, hx⟩ := hu (Fin L.length) (by simp; omega) (fun i ↦ (L.get i : F))
    obtain ⟨R, hR, he, hp⟩ := red hi L.length L.get x hx0 hx
    rw [List.ofFn_get] at he hp
    obtain ⟨L', h1, h2, h3, h4⟩ := ih R.length (by omega) R rfl
    exact ⟨L', h1, by rw [h2]; omega, h3.trans he, h4.trans hp⟩

 
lemma pair_identity (hi : ∃ i : F, i * i = -1) (a b P : Fˣ) :
    of 2 a * of 2 (b * P) + of 2 b * of 2 P = of 2 (a * P) * of 2 (b * P) := by
  simp only [of_mul, mul_add, add_mul, OMA.Artin2K.of_mul_self hi, add_zero]
  rw [OMA.Artin2K.of_comm hi P b]
  abel

 
theorem odd_count (hi : ∃ i : F, i * i = -1) : ∀ (k : ℕ) (L : List Fˣ), L.length = 2 * k + 1 →
    ∃ s : Fin k → Fin 2 → Fˣ, e L = ∑ t, symbol 2 (s t) := by
  intro k
  induction k with
  | zero =>
    intro L hL
    match L, hL with
    | [c], _ => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    intro L hL
    match L, hL with
    | a :: b :: L'', hL =>
      obtain ⟨s, hs⟩ := ih L'' (by simp at hL; omega)
      refine ⟨Fin.cons ![a * L''.prod, b * L''.prod] s, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [e_cons, List.prod_cons, Fin.cons_succ, ← hs]
      rw [← add_assoc, pair_identity hi a b L''.prod, symbol_pair]

theorem count' (hi : ∃ i : F, i * i = -1) (L : List Fˣ) (hp : of 2 L.prod = 0) :
    ∃ j, 2 * j + 1 ≤ max L.length 1 ∧ ∃ s : Fin j → Fin 2 → Fˣ, e L = ∑ t, symbol 2 (s t) := by
  rcases Nat.even_or_odd L.length with ⟨r, hr⟩ | ⟨k, hk⟩
  · cases L with
    | nil => exact ⟨0, by simp, Fin.elim0, by simp⟩
    | cons c L' =>
      have hc : of 2 c = of 2 L'.prod := by
        simp only [List.prod_cons, of_mul] at hp
        rw [← OMA.Artin2K.neg_eq_self (of 2 L'.prod)]
        exact eq_neg_of_add_eq_zero_left hp
      obtain ⟨k, hk⟩ : ∃ k, L'.length = 2 * k + 1 := ⟨r - 1, by simp at hr; omega⟩
      obtain ⟨s, hs⟩ := odd_count hi k L' hk
      refine ⟨k, by simp; omega, s, ?_⟩
      rw [e_cons, hc, OMA.Artin2K.of_mul_self hi, zero_add, hs]
  · obtain ⟨s, hs⟩ := odd_count hi k L hk
    exact ⟨k, by omega, s, hs⟩

 
theorem grade_eq_e (hi : ∃ i : F, i * i = -1) (x : MilnorK F 2) (hx : x ∈ grade F 2 2) :
    ∃ L : List Fˣ, e L = x ∧ of 2 L.prod = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    have hsym : symbol 2 s = of 2 (s 0) * of 2 (s 1) := by simp [symbol_succ]
    refine ⟨[s 0, s 1, s 0 * s 1], ?_, ?_⟩
    · rw [hsym]
      simp only [e_cons, e_nil, List.prod_cons, List.prod_nil, mul_one, of_one, mul_zero,
        add_zero, of_mul, mul_add, OMA.Artin2K.of_mul_self hi, zero_add]
      rw [OMA.Artin2K.of_comm hi (s 1) (s 0)]
      calc _ = (of 2 (s 0) * of 2 (s 1) + of 2 (s 0) * of 2 (s 1)) + of 2 (s 0) * of 2 (s 1) := by
            abel
        _ = _ := by rw [two_add, zero_add]
    · simp only [List.prod_cons, List.prod_nil, mul_one, of_mul]
      calc _ = (of 2 (s 0) + of 2 (s 0)) + (of 2 (s 1) + of 2 (s 1)) := by abel
        _ = 0 := by rw [two_add, two_add, add_zero]
  | zero => exact ⟨[], rfl, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨L₁, rfl, h₁⟩ := hy
    obtain ⟨L₂, rfl, h₂⟩ := hz
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · rw [e_append, h₁, zero_mul, add_zero]
    · rw [List.prod_append, of_mul, h₁, h₂, add_zero]
  | neg y _ hy =>
    obtain ⟨L, rfl, h⟩ := hy
    exact ⟨L, OMA.Artin2K.neg_eq_self _ |>.symm, h⟩

 

theorem matzri_two (hi : ∃ i : F, i * i = -1) {m : ℕ} (hm : 1 ≤ m)
    (hu : ∀ (ι : Type) [Fintype ι], 2 ^ m < Fintype.card ι →
      ∀ q : ι → F, ∃ v : ι → F, v ≠ 0 ∧ ∑ i, q i * v i ^ 2 = 0) :
    2 ^ (m - 1) - 1 ∈ symbolLengthBounds F 2 2 := by
  intro x hx
  obtain ⟨L, rfl, hp⟩ := grade_eq_e hi x hx
  obtain ⟨L', hlen, -, he, hp'⟩ := reduce_all hi hu L.length L rfl
  obtain ⟨j, hj, s, hs⟩ := count' hi L' (hp'.trans hp)
  refine ⟨j, ?_, s, he.symm.trans hs⟩
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  rcases Nat.lt_or_ge L'.length 1 with h | h
  · simp [Nat.lt_one_iff.mp h] at hj; omega
  · rw [max_eq_left h] at hj; omega

end OMA.SW

namespace OMA.SW

open MilnorK

 
theorem matzri_two_C (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (m - 1) - 1 ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) 2 2 :=
  matzri_two (OMA.PfK.sqrt_neg_one m) hm (fun ι _ hι q ↦ OMA.Artin2.isotropic_gen hι q)

end OMA.SW


theorem _root_.OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H2 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1.H2 :=
  fun m hm ↦ OMA.SW.matzri_two_C m hm
end
end CatalogProof_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H2
end

section
theorem OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2 : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1.H2 :=
  OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1.main OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1 OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H2
end

theorem OMA.solution : type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two :=
  OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1.main OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H1 OMA.closed_R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2