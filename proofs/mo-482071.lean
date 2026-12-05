import OMAStatements.S_mo_482071
import Mathlib

namespace OMA.P482071

open Module MvPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Lower bound: nonzero functionals whose kernels cover `V` and meet trivially. -/
lemma lower (m : ℕ) (φ : Fin m → (V →ₗ[F] F)) (hne : ∀ i, φ i ≠ 0)
    (hcov : ∀ v : V, ∃ i, φ i v = 0) (hinf : (⨅ i, LinearMap.ker (φ i)) = ⊥) :
    finrank F V + Fintype.card F - 1 ≤ m := by
  classical
  obtain ⟨s, hs, hmin⟩ : ∃ s : Finset (Fin m), (⨅ i ∈ s, LinearMap.ker (φ i)) = ⊥ ∧
      ∀ t : Finset (Fin m), (⨅ i ∈ t, LinearMap.ker (φ i)) = ⊥ → s.card ≤ t.card := by
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun s : Finset (Fin m) => (⨅ i ∈ s, LinearMap.ker (φ i)) = ⊥))
      Finset.card ⟨Finset.univ, by simpa using hinf⟩
    exact ⟨s, (Finset.mem_filter.mp hs).2,
      fun t ht => hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  let Φ : V →ₗ[F] (s → F) := LinearMap.pi (fun i : s => φ i)
  have hΦ : ∀ v (i : s), Φ v i = φ i v := fun v i => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi, ← hs, iInf_subtype']
  have hsurj : Function.Surjective Φ := by
    by_contra hns
    have hlt : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.mpr (fun h => hns (LinearMap.range_eq_top.mp h))
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hex : ∃ i0 : s, f (fun j => if i0 = j then 1 else 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf0
      refine LinearMap.ext (fun x => ?_)
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [hall]
    obtain ⟨i0, hi0⟩ := hex
    have hbot : (⨅ i ∈ s.erase (i0 : Fin m), LinearMap.ker (φ i)) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_erase] at hv
      have h0 : f (Φ v) = 0 := hf ⟨v, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ f (Φ v)] at h0
      rw [Finset.sum_eq_single i0] at h0
      · rw [smul_eq_mul, mul_eq_zero] at h0
        have h1 : φ i0 v = 0 := by
          rcases h0 with h0 | h0
          · exact h0
          · exact absurd h0 hi0
        rw [← hs]
        simp only [Submodule.mem_iInf, LinearMap.mem_ker]
        intro i hi
        by_cases hii : i = (i0 : Fin m)
        · rw [hii]; exact h1
        · exact hv i ⟨hii, hi⟩
      · intro b _ hb
        have : φ b v = 0 := hv b ⟨fun h => hb (Subtype.ext h), b.2⟩
        rw [hΦ, this, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have := hmin _ hbot
    have := Finset.card_erase_lt_of_mem i0.2
    omega
  let e : V ≃ₗ[F] (s → F) := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have he : ∀ v (i : s), e v i = φ i v := fun v i => rfl
  have hcard : finrank F V = s.card := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  let L : Fin m → MvPolynomial s F := fun j =>
    ∑ i : s, C ((φ j ∘ₗ e.symm.toLinearMap) (fun k => if i = k then 1 else 0)) * X i
  have heval : ∀ j x, eval x (L j) = φ j (e.symm x) := by
    intro j x
    have h1 := LinearMap.pi_apply_eq_sum_univ (φ j ∘ₗ e.symm.toLinearMap) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1]
    simp only [L, map_sum, map_mul, eval_C, eval_X, LinearMap.comp_apply, LinearEquiv.coe_coe,
      smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hL0 : ∀ j, L j ≠ 0 := by
    intro j h
    have hv : ∃ v, φ j v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne j (LinearMap.ext hall)
    obtain ⟨v, hv⟩ := hv
    have h2 := heval j (e v)
    rw [h, map_zero, LinearEquiv.symm_apply_apply] at h2
    exact hv h2.symm
  let P : MvPolynomial s F := ∏ j ∈ sᶜ, L j
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hL0 j)
  have hLdeg : ∀ j, (L j).totalDegree ≤ 1 := by
    intro j
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  have hdeg : P.totalDegree ≤ sᶜ.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ sᶜ, (L j).totalDegree ≤ ∑ j ∈ sᶜ, 1 := Finset.sum_le_sum (fun j _ => hLdeg j)
      _ = sᶜ.card := by simp
  have hsup : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hP0 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨t, ht, htdeg⟩ := Finset.exists_mem_eq_sup P.support hsup (fun s => s.sum fun _ e => e)
  have htdeg' : P.totalDegree = t.degree := htdeg
  by_contra hlt
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hcc : sᶜ.card = m - s.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨x, hx, hxe⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P t
    (MvPolynomial.mem_support_iff.mp ht) htdeg' (fun _ => Finset.univ.erase (0 : F)) (by
      intro i
      have h1 : t i ≤ t.degree := Finsupp.le_degree i t
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega)
  apply hxe
  obtain ⟨j, hj⟩ := hcov (e.symm x)
  have hjs : j ∈ sᶜ := by
    rw [Finset.mem_compl]
    intro hjs
    have h1 := he (e.symm x) ⟨j, hjs⟩
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 := hx ⟨j, hjs⟩
    rw [Finset.mem_erase] at h2
    apply h2.1
    rw [h1]; exact hj
  show eval x (∏ j ∈ sᶜ, L j) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hjs (by rw [heval]; exact hj)

/-- Transport of a family indexed by a finite type to `Fin`. -/
lemma transport {ι : Type u} [Fintype ι] (n : ℕ) (W : ι → Submodule F V)
    (h1 : ∀ i, finrank F (W i) = n - 1) (h2 : (⋃ i, (W i : Set V)) = Set.univ)
    (h3 : (⨅ i, W i) = ⊥) :
    ∃ W : Fin (Fintype.card ι) → Submodule F V,
        (∀ i, Module.finrank F (W i) = n - 1) ∧
        (⋃ i, (W i : Set V)) = Set.univ ∧
        (⨅ i, W i) = ⊥ := by
  let e := Fintype.equivFin ι
  refine ⟨fun k => W (e.symm k), fun k => h1 _, ?_, ?_⟩
  · rw [← h2]
    exact e.symm.surjective.iUnion_comp (fun i => (W i : Set V))
  · rw [← h3]
    exact e.symm.surjective.iInf_comp W

end OMA.P482071

open Module OMA.P482071 in
theorem OMA.solution : type_of% @OMA.S_mo_482071.main := by
  intro F V _ _ _ _ _ n q hn hq h2
  classical
  constructor
  · -- membership
    let b := Module.finBasis F V
    have hn0 : 0 < finrank F V := by omega
    have hn1 : 1 < finrank F V := by omega
    let i0 : Fin (finrank F V) := ⟨0, hn0⟩
    let i1 : Fin (finrank F V) := ⟨1, hn1⟩
    have h01 : i1 ≠ i0 := by
      intro h; simpa [i0, i1] using congrArg Fin.val h
    let ψ : (F ⊕ {k : Fin (finrank F V) // k ≠ i0}) → (V →ₗ[F] F) := fun x =>
      match x with
      | Sum.inl c => b.coord i0 + c • b.coord i1
      | Sum.inr k => b.coord k
    have hψ : ∀ x, ψ x ≠ 0 := by
      intro x h
      rcases x with c | k
      · have := congrArg (fun g : V →ₗ[F] F => g (b i0)) h
        simp [ψ, Finsupp.single_apply, h01] at this
      · have := congrArg (fun g : V →ₗ[F] F => g (b k)) h
        simp [ψ] at this
    have hcard : Fintype.card (F ⊕ {k : Fin (finrank F V) // k ≠ i0}) = n + q - 1 := by
      rw [Fintype.card_sum, hq]
      simp [Fintype.card_subtype_compl]
      omega
    have key := transport (F := F) (V := V) n (fun x => LinearMap.ker (ψ x)) (by
        intro x
        have := Module.Dual.finrank_ker_add_one_of_ne_zero (hψ x)
        omega) (by
        rw [Set.eq_univ_iff_forall]
        intro v
        rw [Set.mem_iUnion]
        by_cases hv : b.repr v i1 = 0
        · refine ⟨Sum.inr ⟨i1, h01⟩, ?_⟩
          simp [ψ, hv]
        · refine ⟨Sum.inl (-(b.repr v i0) / (b.repr v i1)), ?_⟩
          simp [ψ]
          field_simp
          ring) (by
        rw [eq_bot_iff]
        intro v hv
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
        have hk : ∀ k, k ≠ i0 → b.repr v k = 0 := by
          intro k hk
          have := hv (Sum.inr ⟨k, hk⟩)
          simpa [ψ] using this
        have h0 : b.repr v i0 = 0 := by
          have := hv (Sum.inl 0)
          simpa [ψ] using this
        have : v = 0 := by
          apply b.ext_elem
          intro k
          by_cases hk' : k = i0
          · rw [hk', h0]; simp
          · rw [hk k hk']; simp
        rw [this]; exact Submodule.zero_mem _)
    rw [hcard] at key
    exact key
  · -- lower bound
    intro m hm
    obtain ⟨W, hW1, hW2, hW3⟩ := hm
    have hex : ∀ i, ∃ f : V →ₗ[F] F, f ≠ 0 ∧ W i = LinearMap.ker f := by
      intro i
      have hlt : W i < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro h
        have := hW1 i
        rw [h, finrank_top] at this
        omega
      obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
      refine ⟨f, hf0, Submodule.eq_of_le_of_finrank_eq hf ?_⟩
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
      have := hW1 i
      omega
    choose φ hφ0 hφ using hex
    have := lower m φ hφ0 (by
      intro v
      have hv : v ∈ ⋃ i, (W i : Set V) := by rw [hW2]; trivial
      rw [Set.mem_iUnion] at hv
      obtain ⟨i, hi⟩ := hv
      refine ⟨i, ?_⟩
      have : v ∈ LinearMap.ker (φ i) := by rw [← hφ i]; exact hi
      exact this) (by
      rw [← hW3]
      exact iInf_congr (fun i => (hφ i).symm))
    rw [hn, hq] at this
    exact this
