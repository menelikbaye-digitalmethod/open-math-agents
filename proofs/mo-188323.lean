import OMAStatements.S_mo_188323

/-!
Proof for mo-188323. For a discrete index space Y, C_0(Y) is the algebra of complex functions on Y
vanishing at infinity; each of its elements has countable support, so C_0(Y) is a Z* algebra when
Y is uncountable. Take A = C_0(Y) with Y of the size of the power set of the naturals, and
B = C_0(Y') with Y' of the size of the power set of N + A x A.

Given an extension C and c in C, the image q(c) has countable support S. For y outside S lift the
indicator e_y to u_y in C; then c u_y and u_y c lie in the image of A, giving a pair in A x A. By
Cantor's theorem the map sending y in S to a natural number code and y outside S to its pair is
not injective, so two different y, y' outside S have the same pair. Then d = u_y - u_y' is not
zero and c d = d c = 0.
-/

open OMA.S_mo_188323 Filter Topology
open scoped ZeroAtInfty

universe v

theorem OMA.mo188323_supp {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (f : C₀(Y, ℂ)) :
    {y | f y ≠ 0}.Countable := by
  have hf : Tendsto f cofinite (𝓝 0) := by
    have h := zero_at_infty f
    rwa [Filter.cocompact_eq_cofinite] at h
  have hfin : ∀ n : ℕ, {y | ¬ ‖f y‖ < 1 / ((n : ℝ) + 1)}.Finite := by
    intro n
    have h := hf.eventually (Metric.ball_mem_nhds (0 : ℂ) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    rw [Filter.eventually_cofinite] at h
    simpa [Metric.mem_ball, dist_zero_right] using h
  refine (Set.countable_iUnion fun n => (hfin n).countable).mono fun y hy => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy)
  exact Set.mem_iUnion.mpr ⟨n, not_lt.mpr hn.le⟩

/-- The indicator of the point `j` of a discrete space, as an element of `C₀`. -/
noncomputable def OMA.mo188323_e {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (j : Y) :
    C₀(Y, ℂ) :=
  ⟨⟨Set.indicator {j} fun _ => 1, continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton j).subset fun y hy => ?_
    by_contra hne
    exact hy (show Set.indicator {j} (fun _ => (1 : ℂ)) y = 0 from
      Set.indicator_of_notMem hne _)⟩

theorem OMA.mo188323_e_self {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (j : Y) :
    OMA.mo188323_e j j = 1 := by
  show Set.indicator {j} (fun _ => (1 : ℂ)) j = 1
  exact Set.indicator_of_mem (Set.mem_singleton j) _

theorem OMA.mo188323_e_ne {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {j y : Y}
    (h : y ≠ j) : OMA.mo188323_e j y = 0 := by
  show Set.indicator {j} (fun _ => (1 : ℂ)) y = 0
  exact Set.indicator_of_notMem (fun hmem => h (Set.mem_singleton_iff.mp hmem)) _

/-- If `f` vanishes at `j` then the indicator of `j` annihilates `f` on both sides. -/
theorem OMA.mo188323_ann {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (f : C₀(Y, ℂ))
    (j : Y) (hj : f j = 0) : f * OMA.mo188323_e j = 0 ∧ OMA.mo188323_e j * f = 0 := by
  constructor <;> ext y <;> by_cases hy : y = j
  · subst hy
    simp [hj]
  · simp [OMA.mo188323_e_ne hy]
  · subst hy
    simp [hj]
  · simp [OMA.mo188323_e_ne hy]

theorem OMA.mo188323_e_ne_zero {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (j : Y) :
    OMA.mo188323_e j ≠ 0 := by
  intro h
  have h1 := OMA.mo188323_e_self j
  rw [h] at h1
  simp at h1

theorem OMA.mo188323_zstar {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (hY : ¬ Countable Y) : IsZStar C₀(Y, ℂ) := by
  intro f
  obtain ⟨j, hj⟩ : ∃ j, f j = 0 := by
    by_contra hcon
    push Not at hcon
    apply hY
    have h := OMA.mo188323_supp f
    rw [show {y | f y ≠ 0} = Set.univ from Set.eq_univ_of_forall hcon] at h
    exact Set.countable_univ_iff.mp h
  exact ⟨OMA.mo188323_e j, OMA.mo188323_e_ne_zero j, (OMA.mo188323_ann f j hj).1,
    (OMA.mo188323_ann f j hj).2⟩

theorem OMA.mo188323_ext {A : Type} [NonUnitalCStarAlgebra A] {C : Type v}
    [NonUnitalCStarAlgebra C] (i : A →⋆ₙₐ[ℂ] C)
    (q : C →⋆ₙₐ[ℂ] C₀((Σ _ : Set (ℕ ⊕ (A × A)), Unit), ℂ)) (hq : Function.Surjective q)
    (hex : ∀ c : C, q c = 0 ↔ ∃ a : A, i a = c) : IsZStar C := by
  intro c
  obtain ⟨enc, henc⟩ := Set.countable_iff_exists_injOn.mp (OMA.mo188323_supp (q c))
  choose u hu using fun y => hq (OMA.mo188323_e y)
  have hleft : ∀ y, q c y = 0 → ∃ a : A, i a = c * u y := by
    intro y hy
    refine (hex _).mp ?_
    rw [map_mul, hu]
    exact (OMA.mo188323_ann (q c) y hy).1
  have hright : ∀ y, q c y = 0 → ∃ a : A, i a = u y * c := by
    intro y hy
    refine (hex _).mp ?_
    rw [map_mul, hu]
    exact (OMA.mo188323_ann (q c) y hy).2
  classical
  have hninj := Function.cantor_injective (fun s : Set (ℕ ⊕ (A × A)) =>
    if h : q c ⟨s, ()⟩ = 0 then
      (Sum.inr (Classical.choose (hleft ⟨s, ()⟩ h), Classical.choose (hright ⟨s, ()⟩ h)) :
        ℕ ⊕ (A × A))
    else Sum.inl (enc ⟨s, ()⟩))
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨s, s', hss, hne⟩ := hninj
  have hyy : (⟨s, ()⟩ : Σ _ : Set (ℕ ⊕ (A × A)), Unit) ≠ ⟨s', ()⟩ := by
    intro h
    exact hne (congrArg Sigma.fst h)
  by_cases h1 : q c ⟨s, ()⟩ = 0 <;> by_cases h2 : q c ⟨s', ()⟩ = 0
  · simp only [dif_pos h1, dif_pos h2] at hss
    obtain ⟨hα, hβ⟩ := Prod.mk.inj (Sum.inr.inj hss)
    refine ⟨u ⟨s, ()⟩ - u ⟨s', ()⟩, ?_, ?_, ?_⟩
    · intro h0
      have h3 := congrArg q h0
      rw [map_sub, hu, hu, map_zero] at h3
      have h4 := congrArg (fun g : C₀((Σ _ : Set (ℕ ⊕ (A × A)), Unit), ℂ) => g ⟨s, ()⟩) h3
      simp [OMA.mo188323_e_self, OMA.mo188323_e_ne hyy] at h4
    · rw [mul_sub, ← Classical.choose_spec (hleft ⟨s, ()⟩ h1),
        ← Classical.choose_spec (hleft ⟨s', ()⟩ h2), hα, sub_self]
    · rw [sub_mul, ← Classical.choose_spec (hright ⟨s, ()⟩ h1),
        ← Classical.choose_spec (hright ⟨s', ()⟩ h2), hβ, sub_self]
  · simp [dif_pos h1, dif_neg h2] at hss
  · simp [dif_neg h1, dif_pos h2] at hss
  · simp only [dif_neg h1, dif_neg h2] at hss
    exact absurd (henc h1 h2 (Sum.inl.inj hss)) hyy

theorem OMA.mo188323_unc (X : Type) (g : ℕ → X) (hg : Function.Injective g) :
    ¬ Countable (Σ _ : Set X, Unit) := by
  intro h
  obtain ⟨f, hf⟩ := exists_injective_nat (Σ _ : Set X, Unit)
  refine Function.cantor_injective (fun s : Set X => g (f ⟨s, ()⟩)) fun s s' hss => ?_
  exact congrArg Sigma.fst (hf (hg hss))

theorem OMA.solution : type_of% @OMA.S_mo_188323.main := by
  refine ⟨C₀((Σ _ : Set ℕ, Unit), ℂ),
    C₀((Σ _ : Set (ℕ ⊕ (C₀((Σ _ : Set ℕ, Unit), ℂ) × C₀((Σ _ : Set ℕ, Unit), ℂ))), Unit), ℂ),
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact OMA.mo188323_zstar (OMA.mo188323_unc ℕ id Function.injective_id)
  · exact OMA.mo188323_zstar (OMA.mo188323_unc _ Sum.inl Sum.inl_injective)
  · intro C _ i q _ hq hex
    exact OMA.mo188323_ext i q hq hex
