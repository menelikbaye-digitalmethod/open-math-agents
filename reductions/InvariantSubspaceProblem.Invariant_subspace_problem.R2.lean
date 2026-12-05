import FormalConjectures.Wikipedia.InvariantSubspaceProblem
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable

-- Credit: @Gus1403

/-!
A finite-window version of the rational orbit-moment criterion of Fang, Hou, Jiang
and Zhang (arXiv:2610.11202, Theorem 4.5). The open part is to exhibit a fixed
nonzero vector, a nonzero observation, and a width that works for arbitrarily long
windows. The scalar step is finite-dimensional linear algebra.
-/

namespace OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2

open Polynomial
open scoped lp

/-- A fixed orbit and observation have finite windows with a common bound on recurrence
order. The coefficients may depend on the length of the window. -/
def H1 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
    ∃ (x : ℓ²(ℕ, ℂ)) (f : ℓ²(ℕ, ℂ) →L[ℂ] ℂ) (d : ℕ), x ≠ 0 ∧ f ≠ 0 ∧
      ∀ N : ℕ, ∃ c : Fin (d + 1) → ℂ, c ≠ 0 ∧
        ∀ n < N, ∑ j : Fin (d + 1), c j * f ((T ^ (n + j.val)) x) = 0

/-- A nonzero null vector for every finite prefix of a fixed-width Hankel matrix
gives one nonzero vector annihilating all its rows. -/
def H2 : Prop :=
  ∀ (m : ℕ → ℂ) (d : ℕ),
    (∀ N : ℕ, ∃ c : Fin (d + 1) → ℂ, c ≠ 0 ∧
       ∀ n < N, ∑ j : Fin (d + 1), c j * m (n + j.val) = 0) →
    ∃ c : Fin (d + 1) → ℂ, c ≠ 0 ∧
      ∀ n : ℕ, ∑ j : Fin (d + 1), c j * m (n + j.val) = 0

/-- A noninjective scalar shift yields a closed invariant eigenline. -/
theorem invariant_of_noninjective_scalar_shift
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) (z : ℂ)
    (h : ¬ Function.Injective (T - z • ContinuousLinearMap.id ℂ H)) :
    ∃ W : Submodule ℂ H, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set H) ∧
      W.map T.toLinearMap ≤ W := by
  let S := T - z • ContinuousLinearMap.id ℂ H
  have hk : S.ker ≠ ⊥ := fun hk => h (LinearMap.ker_eq_bot.mp hk)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hsv : S v = 0 := hv
  have hTv : T v = z • v := sub_eq_zero.mp (by simpa [S] using hsv)
  refine ⟨Submodule.span ℂ {v}, ?_, ?_, Submodule.closed_of_finiteDimensional _, ?_⟩
  · exact Submodule.span_singleton_eq_bot.not.mpr hv0
  · intro htop
    have hle : Module.rank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
      simpa using (rank_span_le (R := ℂ) ({v} : Set H))
    rw [htop, rank_top] at hle
    exact absurd (hdim.trans hle) (by norm_num)
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    change T w ∈ Submodule.span ℂ {v}
    rw [hw, hTv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem of_polynomial_factors (T : H →L[ℂ] H) (P : (H →L[ℂ] H) → Prop)
    (unit : ∀ S, IsUnit S → P S)
    (product : ∀ A B, P A → P B → P (A * B))
    (shift : ∀ z : ℂ, P (T - z • ContinuousLinearMap.id ℂ H))
    (p : ℂ[X]) (hp : p ≠ 0) : P (aeval T p) := by
  revert hp
  have hs := IsAlgClosed.splits p
  induction hs using Submonoid.closure_induction with
  | mem q hq =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hq
    · intro hq0
      rw [aeval_C]
      exact unit _ ((isUnit_iff_ne_zero.mpr (C_ne_zero.mp hq0)).map _)
    · intro _
      rw [aeval_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      simpa only [neg_smul, sub_neg_eq_add, ContinuousLinearMap.one_def] using shift (-a)
  | one =>
    intro _
    rw [aeval_one]
    exact unit _ isUnit_one
  | mul q r _ _ iq ir =>
    intro hqr
    rw [aeval_mul]
    exact product _ _ (iq (left_ne_zero_of_mul hqr)) (ir (right_ne_zero_of_mul hqr))

theorem polynomial_injective (T : H →L[ℂ] H)
    (h : ∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ H))
    (p : ℂ[X]) (hp : p ≠ 0) : Function.Injective (aeval T p) :=
  of_polynomial_factors T (fun S => Function.Injective S)
    (fun _ hu => (ContinuousLinearMap.isHomeomorph_of_isUnit hu).bijective.1)
    (fun _ _ hA hB => hA.comp hB) h p hp

/-- A finite linear recurrence among the orbit moments annihilates the moments of
an explicitly constructed nonzero polynomial in the operator applied to the vector. -/
theorem polynomial_of_finite_recurrence
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (f : H →L[ℂ] ℂ) (d : ℕ)
    (c : Fin (d + 1) → ℂ) (hc : c ≠ 0)
    (h : ∀ n : ℕ, ∑ j : Fin (d + 1), c j * f ((T ^ (n + (j : ℕ))) x) = 0) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ n : ℕ, f ((T ^ n) ((aeval T p) x)) = 0 := by
  classical
  let p : ℂ[X] := ∑ j : Fin (d + 1), monomial (j : ℕ) (c j)
  have coeff_eq (i : Fin (d + 1)) : p.coeff i = c i := by
    simp [p, finsetSum_coeff, coeff_monomial, ← Fin.ext_iff]
  refine ⟨p, ?_, ?_⟩
  · intro hp
    apply hc
    funext i
    simpa [hp] using (coeff_eq i).symm
  · intro n
    simpa only [p, map_sum, aeval_monomial, sum_apply, mul_apply_eq_comp,
      ContinuousLinearMap.algebraMap_apply, map_smul, smul_eq_mul, pow_add] using h n

/-- The common kernel of the observations `f ∘ Tⁿ` is a closed invariant subspace.
It is nontrivial if it contains a nonzero vector and the observation is nonzero. -/
theorem invariant_of_zero_orbit_observations
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H)
    (f : H →L[ℂ] ℂ) (hf : f ≠ 0) (y : H) (hy : y ≠ 0)
    (h : ∀ n : ℕ, f ((T ^ n) y) = 0) :
    ∃ W : Submodule ℂ H, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set H) ∧
      W.map T.toLinearMap ≤ W := by
  let K : ℕ → Submodule ℂ H := fun n => (f.comp (T ^ n)).ker
  let W : Submodule ℂ H := ⨅ n, K n
  have memW (x : H) : x ∈ W ↔ ∀ n : ℕ, f ((T ^ n) x) = 0 := Submodule.mem_iInf K
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hyW := (memW y).2 h
    rw [hbot] at hyW
    exact hy ((Submodule.mem_bot ℂ).1 hyW)
  · intro htop
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ W := by simp [htop]
    simpa using (memW x).1 hx 0
  · change IsClosed ((⨅ n, K n : Submodule ℂ H) : Set H)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n => (f.comp (T ^ n)).isClosed_ker
  · apply Submodule.map_le_iff_le_comap.mpr
    intro x hx
    change T x ∈ W
    apply (memW (T x)).2
    intro n
    simpa only [pow_succ, mul_apply_eq_comp] using (memW x).1 hx (n + 1)

-- The sequence model and its pullback are from the merged first reduction of this problem.
section Proof

open Function InvariantSubspaceProblem

private theorem sequence_model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [CompleteSpace H]
    (hfinite : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let B (i : w) : Set H := Metric.ball (b i) (1 / 2)
  have hSep : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := Metric.mem_ball.mp hxi
    have hj := Metric.mem_ball.mp hxj
    have hdist := dist_triangle_left (b i) (b j) x
    have hs : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ) (b i) (b j), b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  let _ : Countable w := hSep.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hInf : ¬ Finite w := by
    intro h
    let _ := Fintype.ofFinite w
    exact hfinite b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let _ : Infinite w := not_finite_iff_infinite.mp hInf
  let _ : Denumerable w := Classical.choice (nonempty_denumerable w)
  let e := Denumerable.eqv w
  let v (i : ℕ) := b (e.symm i)
  have hv : Orthonormal ℂ v := b.orthonormal.comp e.symm e.symm.injective
  have hrange : Set.range v = Set.range b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp [v]⟩
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hrange, b.dense_span]
  exact ⟨(HilbertBasis.mk hv hspan).repr⟩

private theorem pullback_solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)) (T : H →L[ℂ] H)
    (V : ClosedInvariantSubspace
      (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap))) :
    Nonempty (ClosedInvariantSubspace T) := by
  let S := V.toSubspace.comap e.toLinearEquiv.toLinearMap
  have hSbot : S ≠ ⊥ := by
    intro hs
    apply V.ne_bot
    apply Submodule.comap_injective_of_surjective e.surjective
    simpa only [S, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective] using hs
  have hStop : S ≠ ⊤ := by
    intro hs
    apply V.ne_top
    apply Submodule.comap_injective_of_surjective e.surjective
    simpa only [S, Submodule.comap_top] using hs
  refine ⟨⟨S, hSbot, hStop, V.is_closed.preimage e.continuous, ?_⟩⟩
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  change e (T x) ∈ V.toSubspace
  have hx' : e x ∈ V.toSubspace := hx
  have hm := V.is_fixed (Submodule.mem_map_of_mem hx')
  simpa using hm

theorem main : H1 → H2 → type_of% @InvariantSubspaceProblem.Invariant_subspace_problem := by
  intro windows stabilize H _ _ _ _ hdim T
  by_cases hfinite : FiniteDimensional ℂ H
  · exact Invariant_subspace_problem_finite_dimensional hfinite hdim T
  obtain ⟨e⟩ := sequence_model H hfinite
  let U := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  suffices hU : Nonempty (ClosedInvariantSubspace U) by
    obtain ⟨V⟩ := hU
    exact pullback_solution e T V
  have hdimU : 2 ≤ Module.rank ℂ ℓ²(ℕ, ℂ) := by
    have heq := e.toLinearEquiv.lift_rank_eq
    have hd := Cardinal.lift_le.mpr hdim
    rw [heq] at hd
    simpa using hd
  by_cases hshift : ∀ z : ℂ, Function.Injective (U - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))
  · obtain ⟨x, f, d, hx, hf, hw⟩ := windows U
    obtain ⟨c, hc, hrec⟩ := stabilize (fun n => f ((U ^ n) x)) d hw
    obtain ⟨p, hp, hobs⟩ := polynomial_of_finite_recurrence U x f d c hc hrec
    have hpx : (aeval U p) x ≠ 0 := fun he =>
      hx ((polynomial_injective U hshift p hp) (by simpa only [map_zero] using he))
    obtain ⟨W, hW, hproper, hclosed, hmap⟩ :=
      invariant_of_zero_orbit_observations U f hf ((aeval U p) x) hpx hobs
    exact ⟨⟨W, hW, hproper, hclosed, hmap⟩⟩
  · obtain ⟨z, hz⟩ := Classical.not_forall.mp hshift
    obtain ⟨W, hW, hproper, hclosed, hmap⟩ := invariant_of_noninjective_scalar_shift hdimU U z hz
    exact ⟨⟨W, hW, hproper, hclosed, hmap⟩⟩

end Proof

end OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2
