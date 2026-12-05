import OMAStatements.S_mo_254258

/-!
MathOverflow 254258 (Square summable sequences associated to Pisot numbers): the affirmative
answer.

Let `lam` be a Pisot number, `f` its minimal polynomial (monic, with integer coefficients, of
degree `k`), `α` a real number, `c n = round (α * lam ^ n)` and `e n = c n - α * lam ^ n`, and
assume that `∑ e n ^ 2` converges. The proof is the classical one.

1. `e n → 0` (`tendsto_zero_of_summable_sq`).
2. As `f lam = 0`, the integer `∑ i, f_i * c (n + i)` equals `∑ i, f_i * e (n + i)`, which tends
   to `0`; an integer sequence tending to `0` is eventually `0`. So `e` satisfies the linear
   recurrence of `f` from some index `N` on (`residual_eventually_zero`).
3. Over `ℂ`, `f = ∏ (X - z)` over its distinct roots `z` (`map_minpoly_eq_prod`), and a sequence
   annihilated by `∏ z ∈ s, (S - z)`, `S` the shift, is a combination of the geometric sequences
   `z ^ n`, `z ∈ s` (`sol_of_prod`, by induction on `s`). So
   `e (m + N) = b * lam ^ m + ∑ z ≠ lam, β z * z ^ m` for all `m`.
4. `e (m + N) → 0` and `z ^ m → 0` for the other roots, so `b * lam ^ m → 0`; as `lam > 1`, `b = 0`.
5. No root is `0`, so `e n = ∑ z ≠ lam, (β z / z ^ N) * z ^ n` for all `n ≥ N`.
-/

open Polynomial

namespace MO254258

/-- The shift operator on complex sequences. -/
def shift : Module.End ℂ (ℕ → ℂ) where
  toFun u := fun n => u (n + 1)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem shift_apply (u : ℕ → ℂ) (n : ℕ) : shift u n = u (n + 1) := rfl

theorem shift_pow_apply (i : ℕ) : ∀ (u : ℕ → ℂ) (n : ℕ), (shift ^ i) u n = u (n + i) := by
  induction i with
  | zero => intro u n; simp
  | succ i ih =>
    intro u n
    rw [pow_succ, Module.End.mul_apply, ih, shift_apply, add_assoc]

/-- A polynomial in the shift acts on a sequence as the corresponding linear recurrence. -/
theorem aeval_shift_apply (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    (aeval shift p) u n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) := by
  rw [aeval_eq_sum_range]
  simp [LinearMap.sum_apply, Finset.sum_apply, shift_pow_apply]

theorem aeval_shift_X_sub_C (a : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    (aeval shift (X - C a)) u n = u (n + 1) - a * u n := by
  simp [shift_apply]

/-- A sequence annihilated by `∏ z ∈ s, (S - z)` (`S` the shift, the `z` distinct) is a linear
combination of the geometric sequences `z ^ n`, `z ∈ s`. -/
theorem sol_of_prod (s : Finset ℂ) : ∀ u : ℕ → ℂ, (aeval shift (∏ z ∈ s, (X - C z))) u = 0 →
    ∃ β : ℂ → ℂ, ∀ n, u n = ∑ z ∈ s, β z * z ^ n := by
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    refine ⟨fun _ => 0, fun n => ?_⟩
    simp at hu
    simp [hu]
  | insert a t hat ih =>
    intro u hu
    rw [Finset.prod_insert hat, mul_comm, map_mul, Module.End.mul_apply] at hu
    obtain ⟨γ, hγ⟩ := ih _ hu
    have hv : ∀ n, u (n + 1) = a * u n + ∑ z ∈ t, γ z * z ^ n := by
      intro n
      rw [← hγ n, aeval_shift_X_sub_C]
      ring
    refine ⟨fun z => if z = a then u 0 - ∑ w ∈ t, γ w / (w - a) else γ z / (z - a), fun n => ?_⟩
    rw [Finset.sum_insert hat]
    dsimp only
    have hsum : ∀ m : ℕ,
        ∑ z ∈ t, (if z = a then u 0 - ∑ w ∈ t, γ w / (w - a) else γ z / (z - a)) * z ^ m
          = ∑ z ∈ t, γ z / (z - a) * z ^ m := by
      intro m
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [if_neg (ne_of_mem_of_not_mem hz hat)]
    rw [hsum, if_pos rfl]
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [hv n, ihn, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun z hz => ?_)
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hat)
        field_simp
        ring

/-- A real sequence with summable squares tends to `0`. -/
theorem tendsto_zero_of_summable_sq (e : ℕ → ℝ) (hs : Summable (fun n => e n ^ 2)) :
    Filter.Tendsto e Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun n => Real.sqrt (e n ^ 2)) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h2

/-- If `f ∈ ℤ[X]` vanishes at `lam` and the signed errors `e n = round (α lam^n) - α lam^n` tend
to `0`, then `e` satisfies the linear recurrence of `f` from some index on. -/
theorem residual_eventually_zero (f : ℤ[X]) (lam α : ℝ) (hroot : aeval lam f = 0)
    (he : Filter.Tendsto (fun n : ℕ => (round (α * lam ^ n) : ℝ) - α * lam ^ n)
      Filter.atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∑ i ∈ Finset.range (f.natDegree + 1),
      (f.coeff i : ℝ) * ((round (α * lam ^ (n + i)) : ℝ) - α * lam ^ (n + i)) = 0 := by
  have hroot' : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℝ) * lam ^ i = 0 := by
    rw [aeval_eq_sum_range] at hroot
    simpa [zsmul_eq_mul] using hroot
  -- the residual is an integer
  have hint : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      (f.coeff i : ℝ) * ((round (α * lam ^ (n + i)) : ℝ) - α * lam ^ (n + i))
        = ((∑ i ∈ Finset.range (f.natDegree + 1),
            f.coeff i * round (α * lam ^ (n + i)) : ℤ) : ℝ) := by
    intro n
    have h0 : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℝ) * (α * lam ^ (n + i)) = 0 := by
      have : ∀ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℝ) * (α * lam ^ (n + i))
          = (α * lam ^ n) * ((f.coeff i : ℝ) * lam ^ i) := by
        intro i _
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hroot', mul_zero]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
  -- the residual tends to `0`
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (f.natDegree + 1),
      (f.coeff i : ℝ) * ((round (α * lam ^ (n + i)) : ℝ) - α * lam ^ (n + i)))
      Filter.atTop (nhds 0) := by
    have := tendsto_finsetSum (Finset.range (f.natDegree + 1))
      (fun i _ => (he.comp (Filter.tendsto_add_atTop_nat i)).const_mul (f.coeff i : ℝ))
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [hint n] at h1 ⊢
  rw [Real.dist_eq, sub_zero, ← Int.cast_abs] at h1
  have h2 : |∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * round (α * lam ^ (n + i))| < 1 := by
    exact_mod_cast h1
  rw [Int.abs_lt_one_iff.mp h2, Int.cast_zero]

/-- Over `ℂ` the minimal polynomial of an algebraic integer is the product of the `X - z` over
its distinct complex roots `z`. -/
theorem map_minpoly_eq_prod (lam : ℝ) (hint : IsIntegral ℤ lam) :
    (minpoly ℚ lam).map (algebraMap ℚ ℂ)
      = ∏ z ∈ ((minpoly ℚ lam).aroots ℂ).toFinset, (X - C z) := by
  have hQ : IsIntegral ℚ lam := hint.tower_top
  have hsep : ((minpoly ℚ lam).map (algebraMap ℚ ℂ)).Separable :=
    (minpoly.irreducible hQ).separable.map
  have hnodup : ((minpoly ℚ lam).aroots ℂ).Nodup := nodup_roots hsep
  have hprod := (IsAlgClosed.splits ((minpoly ℚ lam).map (algebraMap ℚ ℂ))).eq_prod_roots_of_monic
    ((minpoly.monic hQ).map _)
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  exact hprod

end MO254258

theorem OMA.solution : type_of% @OMA.S_mo_254258.main := by
  intro lam hP α hs
  obtain ⟨hlam, hint, hconj⟩ := hP
  have hQ : IsIntegral ℚ lam := hint.tower_top
  -- step 1: the errors tend to `0`
  have he0 : Filter.Tendsto (fun n : ℕ => OMA.S_mo_254258.nearestErr (α * lam ^ n))
      Filter.atTop (nhds 0) := MO254258.tendsto_zero_of_summable_sq _ hs
  -- step 2: from some `N` on they satisfy the recurrence of the integer minimal polynomial `f`
  obtain ⟨N, hN⟩ :=
    MO254258.residual_eventually_zero (minpoly ℤ lam) lam α (minpoly.aeval ℤ lam) he0
  -- the complex polynomial `P` and its integer coefficients
  have hPf : (minpoly ℚ lam).map (algebraMap ℚ ℂ) = (minpoly ℤ lam).map (algebraMap ℤ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℂ)]
  have hPdeg : ((minpoly ℚ lam).map (algebraMap ℚ ℂ)).natDegree = (minpoly ℤ lam).natDegree := by
    rw [hPf]
    exact (minpoly.monic hint).natDegree_map _
  have hPcoeff : ∀ i, ((minpoly ℚ lam).map (algebraMap ℚ ℂ)).coeff i
      = ((minpoly ℤ lam).coeff i : ℂ) := by
    intro i
    rw [hPf, coeff_map]
    simp
  -- step 3: the shifted complex sequence is a combination of geometric sequences
  have hE : (aeval MO254258.shift ((minpoly ℚ lam).map (algebraMap ℚ ℂ)))
      (fun m : ℕ => ((OMA.S_mo_254258.nearestErr (α * lam ^ (m + N)) : ℝ) : ℂ)) = 0 := by
    funext m
    rw [MO254258.aeval_shift_apply, hPdeg]
    have h := hN (m + N) (Nat.le_add_left N m)
    have h' : ((∑ i ∈ Finset.range ((minpoly ℤ lam).natDegree + 1),
        ((minpoly ℤ lam).coeff i : ℝ) *
          ((round (α * lam ^ (m + N + i)) : ℝ) - α * lam ^ (m + N + i)) : ℝ) : ℂ) = 0 := by
      rw [h, Complex.ofReal_zero]
    rw [Pi.zero_apply, ← h', Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hPcoeff, Nat.add_right_comm m i N]
    simp [OMA.S_mo_254258.nearestErr]
  rw [MO254258.map_minpoly_eq_prod lam hint] at hE
  obtain ⟨β, hβ⟩ := MO254258.sol_of_prod _ _ hE
  -- `lam` is one of the roots
  have hmem : (lam : ℂ) ∈ ((minpoly ℚ lam).aroots ℂ).toFinset := by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero hQ, ?_⟩
    have h := aeval_algebraMap_apply ℂ lam (minpoly ℚ lam)
    rw [minpoly.aeval, map_zero] at h
    exact h
  have hsplit : ∀ m : ℕ, ((OMA.S_mo_254258.nearestErr (α * lam ^ (m + N)) : ℝ) : ℂ)
      = β lam * (lam : ℂ) ^ m + ∑ z ∈ OMA.S_mo_254258.otherRoots lam, β z * z ^ m := by
    intro m
    rw [hβ m]
    exact (Finset.add_sum_erase _ (fun z => β z * z ^ m) hmem).symm
  -- the other roots are in the open unit disc and are not `0`
  have hroots : ∀ z ∈ OMA.S_mo_254258.otherRoots lam, ‖z‖ < 1 ∧ z ≠ 0 := by
    intro z hz
    rw [OMA.S_mo_254258.otherRoots, Finset.mem_erase, Multiset.mem_toFinset] at hz
    refine ⟨hconj z hz.2 hz.1, ?_⟩
    rintro rfl
    have h0 : aeval (0 : ℂ) (minpoly ℚ lam) = 0 := (mem_aroots.mp hz.2).2
    rw [← coeff_zero_eq_aeval_zero'] at h0
    have h1 : (minpoly ℚ lam).coeff 0 = 0 := by
      exact (algebraMap ℚ ℂ).injective (by rw [h0, map_zero])
    have h2 : lam = 0 := (minpoly.coeff_zero_eq_zero hQ).mp h1
    linarith
  -- step 4: the coefficient of `lam ^ m` vanishes
  have hEt : Filter.Tendsto
      (fun m : ℕ => ((OMA.S_mo_254258.nearestErr (α * lam ^ (m + N)) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (he0.comp (Filter.tendsto_add_atTop_nat N))
    rw [Complex.ofReal_zero] at h
    exact h
  have hrest : Filter.Tendsto
      (fun m : ℕ => ∑ z ∈ OMA.S_mo_254258.otherRoots lam, β z * z ^ m)
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum (OMA.S_mo_254258.otherRoots lam)
      (fun z hz => (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hroots z hz).1).const_mul (β z))
    simpa using h
  have hlead : Filter.Tendsto (fun m : ℕ => β lam * (lam : ℂ) ^ m) Filter.atTop (nhds 0) := by
    have h := hEt.sub hrest
    rw [sub_zero] at h
    refine h.congr (fun m => ?_)
    rw [hsplit m]
    ring
  have hβ0 : β lam = 0 := by
    have h := ge_of_tendsto' hlead.norm (b := ‖β lam‖) (fun m => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hlam.le))
    rw [norm_zero] at h
    exact norm_le_zero_iff.mp h
  -- step 5: undo the shift
  refine ⟨fun z => β z / z ^ N, N, fun n hn => ?_⟩
  have h1 := hsplit (n - N)
  rw [Nat.sub_add_cancel hn, hβ0, zero_mul, zero_add] at h1
  rw [h1]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hz0 : z ^ N ≠ 0 := pow_ne_zero N (hroots z hz).2
  have hpow : z ^ n = z ^ (n - N) * z ^ N := by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp
