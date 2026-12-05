import FormalConjectures.ErdosProblems.«1046»

/-!
# Erdős Problem 1046 — Lemniscate diameter

Let `f = ∏ i, (z - w i)` with `n + 1` roots. On functions on `Fin (n + 1) × Fin (n + 1)` consider the
operators `L v = S₁ + S₂ + v • diag (w i - w j)`, with `S₁`, `S₂` the cyclic shifts of the coordinates.
* `L 0` has the constant function 1 as an eigenvector with eigenvalue `2`, so `2 ^ m ≤ ‖L 0 ^ m‖`, and by the maximum
  modulus principle `2 ^ m ≤ ‖M ^ m‖`, where `M` is `L` in the Banach algebra `C(Circle, _)`.
  Gelfand's formula then yields `k ∈ spectrum ℂ M` with `2 ≤ ‖k‖`.
* Hence `k` is an eigenvalue of `L v` for some `‖v‖ = 1`. The operator `A = S₁ + v • diag (w i)` commutes with
  `L v`, so they share an eigenvector, say with `A`-eigenvalue `x`. Going once around in each coordinate gives
  `‖f (x / v)‖ = ‖f ((x - k) / v)‖ = 1`: two points of the lemniscate at distance `‖k‖ ≥ 2`.

Reused from the earlier proof: the idea of deforming `z ↦ f z` to `∏ i, (x - w i v) = 1` (so that for `‖v‖ = 1`
its solutions divided by `v` lie in the lemniscate and for `v = 0` they are roots of unity, giving the
difference `2 = 1 - (-1)`), the maximum modulus principle on the unit disc in `v` applied to high powers of
differences of solutions, and the treatment of degree `0` via `ediam_univ_of_noncompact`, as well as
factoring `f` by `eval_eq_prod_roots_of_monic` with roots listed through `Quot.exists_rep`.
The power sums, symmetric polynomials, passage to `f ^ 2` and roots-of-unity positivity are replaced by the
operators above and Gelfand's formula.
-/

open Finset Metric ContinuousLinearMap Module.End Fin.NatCast

theorem OMA.solution : type_of% @Erdos1046.erdos_1046.variants.diameter := by
  intro f hf _
  obtain ⟨l, hl⟩ := Quot.exists_rep f.roots
  have hE z : f.eval z = (l.map (z - ·)).prod := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf, ← hl]
    simp
  rcases l with _ | ⟨b, t⟩
  · simp [Erdos1046.closedLemniscate, hE, ediam_univ_of_noncompact]
  let w : Fin (t.length + 1) → ℂ := (b :: t).get
  have key {y e} {a : _ → ℂ} {i} (he : ‖e‖ = 1) (hi : a i ≠ 0)
      (h : ∀ i, a (i + 1) = e * (y - w i) * a i) : ‖f.eval y‖ ≤ 1 := by
    have h (k : ℕ) : a (i + k) = (∏ j ∈ range k, e * (y - w (i + j))) * a i := by
      induction k with
      | zero => simp
      | succ k ih => simp [prod_range_succ, ← add_assoc, h, ih]; ring
    have := congr_arg norm (h (t.length + 1))
    simp [hi, prod_range, prod_mul_distrib, he] at this
    rw [hE, ← Fin.prod_univ_fun_getElem, norm_prod]
    exact ((Equiv.prod_comp (Equiv.addLeft i) (‖y - w ·‖)).symm.trans this).le
  let E := Fin (t.length + 1) × Fin (t.length + 1) → ℂ
  let L (v : ℂ) : E →L[ℂ] E := .pi (fun p => .proj (p.1 + 1, p.2) + .proj (p.1, p.2 + 1)) +
    v • .pi fun p => (w p.1 - w p.2) • .proj p
  let M : C(Circle, E →L[ℂ] E) := ⟨(L ·), by fun_prop⟩
  obtain ⟨k, hk, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have h2 := ge_of_tendsto (b := 2)
    (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius M)
      ((Filter.eventually_gt_atTop 0).mono fun m _ => by
    rw [one_div, ENNReal.le_rpow_inv_iff (by positivity), ENNReal.rpow_natCast]
    have := (spectrum.norm_le_norm_of_mem <| spectrum.pow_mem_pow _ m
      (show 2 ∈ spectrum ℂ (L 0) from fun h => one_ne_zero (α := E) <|
        (isUnit_iff_bijective.1 h).1 <| by
          ext; simp [E, L, Algebra.algebraMap_eq_smul_one]; norm_num)).trans <|
      Complex.norm_le_of_forall_mem_frontier_norm_le (f := (L · ^ m))
        (isBounded_ball (x := 0) (r := 1)) (Differentiable.diffContOnCl (by fun_prop))
        (fun v hv => (M ^ m).norm_coe_le_norm ⟨v, by
          simpa [frontier_ball, Submonoid.unitSphere] using hv⟩) (subset_closure (by simp))
    rw [norm_pow, Complex.norm_ofNat] at this
    exact_mod_cast this)
  obtain ⟨v, hv⟩ : ∃ v : Circle, k ∈ spectrum ℂ (L v) := by
    simpa [spectrum.mem_iff, ContinuousMap.isUnit_iff_forall_isUnit, M,
      Algebra.algebraMap_eq_smul_one] using hk
  rw [spectrum_eq, ← hasEigenvalue_iff_mem_spectrum] at hv
  let A : Module.End ℂ E := .pi fun p => .proj (p.1 + 1, p.2) + (v * w p.1) • .proj p
  have := Submodule.nontrivial_iff_ne_bot.2 hv
  obtain ⟨x, hx⟩ := exists_eigenvalue (A.restrict (mapsTo_genEigenspace_of_comm
    (f := ↑(L v)) (by ext; simp [L, A]; ring) k 1))
  obtain ⟨⟨u, hu⟩, h, h0⟩ := hx.exists_hasEigenvector
  obtain ⟨⟨i, j⟩, hi⟩ := Function.ne_iff.1 fun e => h0 (Subtype.ext e)
  have hp p : u (p.1 + 1, p.2) + v * w p.1 * u p = x * u p :=
    congrFun (congrArg Subtype.val (mem_eigenspace_iff.1 h)) p
  have hq p : u (p.1 + 1, p.2) + u (p.1, p.2 + 1) + v * ((w p.1 - w p.2) * u p) = k * u p :=
    congrFun (mem_eigenspace_iff.1 hu) p
  have hv := v.norm_coe
  have hn := v.coe_ne_zero
  refine (hr ▸ h2).trans <| .trans (le_of_eq ?_) <| edist_le_ediam_of_mem
    (key (y := x / v) (a := (u ⟨·, j⟩)) hv hi fun i => ?_)
    (key (y := (x - k) / v) (e := -v) (a := (u ⟨i, ·⟩)) (by simpa) hi fun j => ?_)
  · simp [edist_eq_enorm_sub, ← sub_div, enorm_eq_nnnorm, nnnorm, hv]
  all_goals field_simp
  · linear_combination hp (i, j)
  · linear_combination hq (i, j) - hp (i, j)
