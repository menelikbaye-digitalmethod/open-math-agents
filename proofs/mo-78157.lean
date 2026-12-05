import OMAStatements.S_mo_78157
import Mathlib

namespace OMA.S_mo_78157

noncomputable def Rf (n : Fin 3 → E) (i : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  ((Submodule.span ℝ ({n i} : Set E)).orthogonal).reflection

lemma Rf_apply (n : Fin 3 → E) (i : Fin 3) (x : E) :
    Rf n i x = x - (2 * (@inner ℝ E _ (n i) x / ‖n i‖ ^ 2)) • n i := by
  unfold Rf
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [neg_sub, mul_smul]
  simp only [two_smul]

lemma Rf_inner (n : Fin 3 → E) (i : Fin 3) (w x : E) :
    @inner ℝ E _ w (Rf n i x) = @inner ℝ E _ w x
      - 2 * (@inner ℝ E _ (n i) x / ‖n i‖ ^ 2) * @inner ℝ E _ w (n i) := by
  rw [Rf_apply, inner_sub_right, inner_smul_right]

lemma Rf_fix (n : Fin 3 → E) (i : Fin 3) (z : E) (h : @inner ℝ E _ (n i) z = 0) :
    Rf n i z = z := by
  rw [Rf_apply, h]; simp

lemma Rf_Rf (n : Fin 3 → E) (i : Fin 3) (x : E) : Rf n i (Rf n i x) = x := by
  unfold Rf; exact Submodule.reflection_reflection _ x

inductive Reach (n : Fin 3 → E) (I : Finset (Fin 3)) (p : E) : E → Prop
  | refl : Reach n I p p
  | step {q : E} (i : Fin 3) (hi : i ∈ I) : Reach n I p q → Reach n I p (Rf n i q)

lemma Reach.norm_eq {n : Fin 3 → E} {I : Finset (Fin 3)} {p q : E} (h : Reach n I p q) :
    ‖q‖ = ‖p‖ := by
  induction h with
  | refl => rfl
  | step i hi h ih => rw [LinearIsometryEquiv.norm_map]; exact ih

lemma Reach.trans' {n : Fin 3 → E} {I J : Finset (Fin 3)} {p q r : E} (hJ : J ⊆ I)
    (h1 : Reach n I p q) (h2 : Reach n J q r) : Reach n I p r := by
  induction h2 with
  | refl => exact h1
  | step i hi h ih => exact Reach.step i (hJ hi) ih

lemma Reach.back {n : Fin 3 → E} {I : Finset (Fin 3)} {p q : E} (U : Set E)
    (hU : ∀ i x, x ∈ U → Rf n i x ∈ U) (h : Reach n I p q) (hq : q ∈ U) : p ∈ U := by
  induction h with
  | refl => exact hq
  | step i hi h ih =>
    apply ih
    have := hU i _ hq
    rwa [Rf_Rf] at this

lemma key (n : Fin 3 → E) (c : E) (hc : ∀ i, 0 < @inner ℝ E _ (n i) c) :
    ∀ I : Finset (Fin 3), ∀ p : E, ∃ q, Reach n I p q ∧ ∀ i ∈ I, 0 ≤ @inner ℝ E _ (n i) q := by
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
  intro p
  have hn0 : ∀ i, 0 < ‖n i‖ := by
    intro i
    apply norm_pos_iff.2
    intro h0
    have := hc i
    rw [h0, inner_zero_left] at this
    exact lt_irrefl _ this
  set O : Set E := {q | Reach n I p q} with hO
  have hOsub : closure O ⊆ Metric.sphere 0 ‖p‖ := by
    apply closure_minimal _ Metric.isClosed_sphere
    intro q hq
    simp only [mem_sphere_iff_norm, sub_zero]
    exact Reach.norm_eq hq
  have hcomp : IsCompact (closure O) :=
    (isCompact_sphere 0 ‖p‖).of_isClosed_subset isClosed_closure hOsub
  have hne : (closure O).Nonempty := ⟨p, subset_closure (Reach.refl)⟩
  obtain ⟨z, hzK, hzmax⟩ := hcomp.exists_isMaxOn hne
    ((continuous_const.inner continuous_id).continuousOn (s := closure O)
      (f := fun q : E => @inner ℝ E _ c q))
  have hKinv : ∀ i ∈ I, ∀ x ∈ closure O, Rf n i x ∈ closure O := by
    intro i hi x hx
    exact map_mem_closure (Rf n i).continuous hx (fun q hq => Reach.step i hi hq)
  have hzC : ∀ i ∈ I, 0 ≤ @inner ℝ E _ (n i) z := by
    intro i hi
    by_contra hneg
    push Not at hneg
    have h1 := hzmax (hKinv i hi z hzK)
    simp only [Set.mem_setOf_eq] at h1
    rw [Rf_inner] at h1
    have h2 : 0 < @inner ℝ E _ c (n i) := by rw [real_inner_comm]; exact hc i
    have h3 : 0 < ‖n i‖ ^ 2 := by have := hn0 i; positivity
    have h4 : @inner ℝ E _ (n i) z / ‖n i‖ ^ 2 < 0 := div_neg_of_neg_of_pos hneg h3
    nlinarith
  set J := I.filter (fun i => @inner ℝ E _ (n i) z = 0) with hJdef
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  by_cases hJ : J = I
  · have hfix : ∀ i ∈ I, @inner ℝ E _ (n i) z = 0 := by
      intro i hi
      rw [← hJ] at hi
      exact (Finset.mem_filter.1 hi).2
    have hinv : ∀ q, Reach n I p q → @inner ℝ E _ z q = @inner ℝ E _ z p := by
      intro q hq
      induction hq with
      | refl => rfl
      | step i hi h ih =>
        rw [Rf_inner, real_inner_comm (n i) z, hfix i hi, mul_zero, sub_zero]
        exact ih
    have hcl : closure O ⊆ {q | @inner ℝ E _ z q = @inner ℝ E _ z p} := by
      apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id)
        continuous_const)
      intro q hq; exact hinv q hq
    have e1 : @inner ℝ E _ z z = @inner ℝ E _ z p := hcl hzK
    have e2 : ‖z‖ = ‖p‖ := by
      have := hOsub hzK
      simpa [mem_sphere_iff_norm] using this
    have hpz : p = z := by
      have h5 : ‖p - z‖ ^ 2 = ‖p‖ ^ 2 - 2 * @inner ℝ E _ p z + ‖z‖ ^ 2 :=
        norm_sub_sq_real p z
      rw [real_inner_comm] at h5
      rw [← e1, real_inner_self_eq_norm_sq] at h5
      have h6 : ‖p - z‖ ^ 2 ≤ 0 := by
        rw [h5, e2]
        nlinarith [norm_nonneg z, norm_nonneg p]
      have h7 : ‖p - z‖ = 0 := by
        have := sq_nonneg ‖p - z‖
        nlinarith [norm_nonneg (p - z)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h7)
    refine ⟨p, Reach.refl, ?_⟩
    rw [hpz]; exact hzC
  · have hJss : J ⊂ I := Finset.ssubset_iff_subset_ne.2 ⟨hJsub, hJ⟩
    have hev : ∀ᶠ x in nhds z, ∀ i : Fin 3, (i ∈ I ∧ i ∉ J) → 0 < @inner ℝ E _ (n i) x := by
      apply Filter.eventually_all.2
      intro i
      by_cases hi : i ∈ I ∧ i ∉ J
      · have hpos : 0 < @inner ℝ E _ (n i) z := by
          rcases (hzC i hi.1).lt_or_eq with h | h
          · exact h
          · exact absurd (Finset.mem_filter.2 ⟨hi.1, h.symm⟩) hi.2
        have hcont : Continuous fun x : E => @inner ℝ E _ (n i) x :=
          continuous_const.inner continuous_id
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
        intro _; exact hx
      · exact Filter.Eventually.of_forall (fun x h => absurd h hi)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hqO, hzq⟩ := Metric.mem_closure_iff.1 hzK ε hε
    obtain ⟨r, hr, hrJ⟩ := ih J hJss q
    have hdist : ∀ r', Reach n J q r' → dist r' z = dist q z := by
      intro r' h
      induction h with
      | refl => rfl
      | step i hi h ih2 =>
        have hz : Rf n i z = z := Rf_fix n i z (Finset.mem_filter.1 hi).2
        calc dist (Rf n i _) z = dist (Rf n i _) (Rf n i z) := by rw [hz]
          _ = _ := LinearIsometryEquiv.dist_map _ _ _
          _ = _ := ih2
    refine ⟨r, Reach.trans' hJsub hqO hr, ?_⟩
    intro i hi
    by_cases hiJ : i ∈ J
    · exact hrJ i hiJ
    · have := hball (y := r) (by rw [hdist r hr, dist_comm]; exact hzq)
      exact (this i ⟨hi, hiJ⟩).le

lemma exists_c (n : Fin 3 → E) (hn : LinearIndependent ℝ n) :
    ∃ c : E, ∀ i, @inner ℝ E _ (n i) c = 1 := by
  let L : E →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi (fun i => (innerSL ℝ (n i)).toLinearMap)
  have hL : ∀ x i, L x i = @inner ℝ E _ (n i) x := by
    intro x i; simp [L]
  have hspan : Submodule.span ℝ (Set.range n) = ⊤ :=
    hn.span_eq_top_of_card_eq_finrank' (by simp)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ i, @inner ℝ E _ (n i) x = 0 := by
      intro i; rw [← hL, hx]; rfl
    have hle : Submodule.span ℝ (Set.range n) ≤ (Submodule.span ℝ ({x} : Set E))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        real_inner_comm]
      exact hx' i
    rw [hspan] at hle
    have hxm : x ∈ (Submodule.span ℝ ({x} : Set E))ᗮ := hle Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hxm
    exact inner_self_eq_zero.1 hxm
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨c, hc⟩ := hsurj (fun _ => 1)
  exact ⟨c, fun i => by rw [← hL, hc]⟩

end OMA.S_mo_78157

open OMA.S_mo_78157 in
theorem OMA.solution : type_of% @OMA.S_mo_78157.main := by
  intro n hn
  obtain ⟨c, hc⟩ := exists_c n hn
  let s : ℕ → Fin 3 := fun k => ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨s, ?_⟩
  have hsucc : ∀ k, region n s (k + 1) = region n s k ∪ (Rf n (s k)) '' region n s k := by
    intro k; rfl
  have hmono : Monotone (region n s) := by
    apply monotone_nat_of_le_succ
    intro k; rw [hsucc]; exact Set.subset_union_left
  have hsph : ∀ k, region n s k ⊆ Metric.sphere (0 : E) 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [mem_sphere_iff_norm, sub_zero]
      exact hx.1
    | succ k ih =>
      rw [hsucc]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact ih hx
      · have := ih hy
        simp only [mem_sphere_iff_norm, sub_zero] at this ⊢
        rw [LinearIsometryEquiv.norm_map]; exact this
  set U := ⋃ k, region n s k with hUdef
  have hU : ∀ i x, x ∈ U → Rf n i x ∈ U := by
    intro i x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    have hs : s (3 * k + i.val) = i := by
      apply Fin.ext
      simp only [s]
      omega
    refine Set.mem_iUnion.2 ⟨3 * k + i.val + 1, ?_⟩
    rw [hsucc, hs]
    exact Or.inr ⟨x, hmono (by omega) hk, rfl⟩
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset hsph
  · intro y hy
    have hy1 : ‖y‖ = 1 := by simpa using hy
    obtain ⟨r, hr, hrC⟩ := key n c (fun i => by rw [hc i]; norm_num) Finset.univ y
    apply Reach.back U hU hr
    refine Set.mem_iUnion.2 ⟨0, ?_⟩
    refine ⟨?_, fun i => hrC i (Finset.mem_univ i)⟩
    rw [Reach.norm_eq hr, hy1]
