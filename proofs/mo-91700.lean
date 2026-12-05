import OMAStatements.S_mo_91700

namespace OMA.P_mo_91700

open scoped ComplexOrder NNReal

section BasicEquiv

variable {A C : Type} [Ring A] [PartialOrder A] [Module ℂ A]
  [Ring C] [PartialOrder C] [Module ℂ C]

/-- Equivalence between `φ (a * b) * φ c = φ a * φ (b * c)` and `φ a * φ b = φ 1 * φ (a * b)`
in the unital setting. -/
private lemma assoc_iff_one_mul (φ : A →ₚ[ℂ] C) :
    (∀ a b c : A, φ (a * b) * φ c = φ a * φ (b * c)) ↔
    (∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) := by
  constructor
  · intro h a b
    have h1 := h 1 a b
    simpa only [one_mul] using h1
  · intro h a b c
    rw [h (a * b) c, mul_assoc, ← h a (b * c)]

/-- From `φ a * φ b = φ 1 * φ (a * b)`, `φ 1` commutes with every element in the image of `φ`. -/
private lemma one_commute_of_one_mul (φ : A →ₚ[ℂ] C)
    (h : ∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) (a : A) :
    Commute (φ 1) (φ a) := by
  change φ 1 * φ a = φ a * φ 1
  rw [h a 1, mul_one]

end BasicEquiv

section Helpers

variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Every positive linear map between unital C*-algebras preserves the star involution. -/
private lemma posMap_map_star (φ : A →ₚ[ℂ] C) (a : A) : φ (star a) = star (φ a) := by
  obtain ⟨y, hy_nonneg, _, hy⟩ := CStarAlgebra.exists_sum_four_nonneg a
  have hstar : star a = ∑ i : Fin 4, star (Complex.I ^ (i : ℕ)) • y i := by
    rw [hy, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, (IsSelfAdjoint.of_nonneg (hy_nonneg i)).star_eq]
  rw [hstar, map_sum, hy, map_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, star_smul,
    (IsSelfAdjoint.of_nonneg (φ.map_nonneg (hy_nonneg i))).star_eq]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Finite sums commute with the real continuous functional calculus. -/
private lemma cfc_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : A)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    cfc (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, cfc (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cfc_zero (R := ℝ) (a := x)
  | @insert i s hi ih =>
    have hfi : ContinuousOn (f i) (spectrum ℝ x) :=
      (hf i (Finset.mem_insert_self i s)).continuousOn
    have hfs : ContinuousOn (fun t => ∑ j ∈ s, f j t) (spectrum ℝ x) :=
      (continuous_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)).continuousOn
    simp only [Finset.sum_insert hi]
    rw [cfc_add (f i) (fun t => ∑ j ∈ s, f j t) (a := x) hfi hfs,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- For a positive element `h`, the real CFC square root satisfies `(cfc Real.sqrt h)^2 = h`. -/
private lemma cfc_real_sqrt_mul_self {h : C} (hh : 0 ≤ h) :
    cfc Real.sqrt h * cfc Real.sqrt h = h := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ h) := Real.continuous_sqrt.continuousOn
  rw [← cfc_mul Real.sqrt Real.sqrt h hcont hcont]
  have heq : Set.EqOn (fun t : ℝ => Real.sqrt t * Real.sqrt t) id (spectrum ℝ h) := by
    intro t ht
    exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hh ht)
  rw [cfc_congr heq, cfc_id ℝ h (IsSelfAdjoint.of_nonneg hh)]

end Helpers

section TentFunctions

/-- Uniform grid point `-M + k * (2M / N)` on `[-M, M]`. -/
private noncomputable def tentGrid (M : ℝ) (N k : ℕ) : ℝ :=
  -M + (k : ℝ) * (2 * M / (N : ℝ))

/-- Standard piecewise-linear tent (hat) function centered at `tentGrid M N k`. -/
private noncomputable def tentFun (M : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - tentGrid M N k| / (2 * M / (N : ℝ)))

private lemma tentFun_continuous (M : ℝ) (N k : ℕ) : Continuous (tentFun M N k) := by
  unfold tentFun
  fun_prop

private lemma tentFun_nonneg (M : ℝ) (N k : ℕ) (t : ℝ) : 0 ≤ tentFun M N k t :=
  le_max_left _ _

/-- Tent functions at indices at distance `≥ 2` have disjoint open supports, so their product is 0. -/
private lemma tentFun_mul_eq_zero {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {j k : ℕ} (hjk : 2 ≤ Int.natAbs ((j : ℤ) - (k : ℤ))) (t : ℝ) :
    tentFun M N j t * tentFun M N k t = 0 := by
  set ε : ℝ := 2 * M / (N : ℝ) with hε_def
  have hε : 0 < ε := by positivity
  have hdist : 2 * ε ≤ |tentGrid M N j - tentGrid M N k| := by
    have hdiff : tentGrid M N j - tentGrid M N k = (((j : ℤ) - (k : ℤ)) : ℝ) * ε := by
      unfold tentGrid
      push_cast
      ring
    rw [hdiff, abs_mul, abs_of_pos hε]
    have hnat : (2 : ℝ) ≤ |((j : ℤ) - (k : ℤ) : ℝ)| := by
      have h1 : (2 : ℤ) ≤ ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℤ) := by exact_mod_cast hjk
      rw [Int.natCast_natAbs] at h1
      have h2 : (2 : ℝ) ≤ (|(j : ℤ) - (k : ℤ)| : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h2
    nlinarith
  have htri : |tentGrid M N j - tentGrid M N k| ≤ |t - tentGrid M N j| + |t - tentGrid M N k| := by
    have hsub : tentGrid M N j - tentGrid M N k = (t - tentGrid M N k) - (t - tentGrid M N j) := by
      ring
    rw [hsub]
    calc |(t - tentGrid M N k) - (t - tentGrid M N j)|
        ≤ |t - tentGrid M N k| + |t - tentGrid M N j| := abs_sub _ _
      _ = |t - tentGrid M N j| + |t - tentGrid M N k| := add_comm _ _
  have hcases : ε ≤ |t - tentGrid M N j| ∨ ε ≤ |t - tentGrid M N k| := by
    by_contra h
    push Not at h
    linarith
  rcases hcases with hj | hk
  · have h0 : tentFun M N j t = 0 := by
      unfold tentFun
      rw [← hε_def]
      have hdiv : 1 ≤ |t - tentGrid M N j| / ε := (one_le_div hε).2 hj
      exact max_eq_left (by linarith)
    rw [h0, zero_mul]
  · have h0 : tentFun M N k t = 0 := by
      unfold tentFun
      rw [← hε_def]
      have hdiv : 1 ≤ |t - tentGrid M N k| / ε := (one_le_div hε).2 hk
      exact max_eq_left (by linarith)
    rw [h0, mul_zero]

/-- On `[-M, M]`, the tent functions form an exact partition of unity AND reproduce the identity
function `t` with zero approximation error. -/
private lemma tentFun_sum_eq_one_and_linear {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Set.Icc (-M) M) :
    (∑ k : Fin (N + 1), tentFun M N k t = 1) ∧
    (∑ k : Fin (N + 1), tentGrid M N k * tentFun M N k t = t) := by
  set ε : ℝ := 2 * M / (N : ℝ) with hε_def
  have hε : 0 < ε := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hgridN : tentGrid M N N = M := by
    unfold tentGrid
    field_simp [hN_ne]
    ring
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · subst t
    have hzero : ∀ k : Fin (N + 1), k ≠ Fin.last N → tentFun M N k M = 0 := by
      intro k hk
      have hk_lt : k.1 < N := by
        have h1 : k.1 ≠ N := fun h => hk (Fin.ext h)
        omega
      have hk_le : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk_lt
      have hdiff : ε ≤ M - tentGrid M N k := by
        have h1 : M - tentGrid M N k = ((N : ℝ) - (k.1 : ℝ)) * ε := by
          unfold tentGrid
          dsimp only [ε]
          field_simp [hN_ne]
          ring
        rw [h1]
        nlinarith
      unfold tentFun
      rw [← hε_def]
      have habs : ε ≤ |M - tentGrid M N k| := le_trans hdiff (le_abs_self _)
      have hdiv : 1 ≤ |M - tentGrid M N k| / ε := (one_le_div hε).2 habs
      exact max_eq_left (by linarith)
    have hlast : tentFun M N (Fin.last N) M = 1 := by
      change tentFun M N N M = 1
      unfold tentFun
      rw [hgridN, sub_self, abs_zero, zero_div, sub_zero]
      exact max_eq_right (by norm_num)
    constructor
    · rw [Finset.sum_eq_single (Fin.last N)]
      · exact hlast
      · intro k _ hk; exact hzero k hk
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (Fin.last N)]
      · rw [hlast, mul_one]; exact hgridN
      · intro k _ hk; rw [hzero k hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hu_nonneg : 0 ≤ (t + M) / ε := by
      apply div_nonneg (by linarith [ht.1]) hε.le
    have hu_lt : (t + M) / ε < (N : ℝ) := by
      rw [div_lt_iff₀ hε]
      have hNε : (N : ℝ) * ε = 2 * M := by
        dsimp only [ε]; field_simp [hN_ne]
      linarith
    set m : ℕ := Nat.floor ((t + M) / ε)
    have hm_le : (m : ℝ) ≤ (t + M) / ε := Nat.floor_le hu_nonneg
    have hlt_m1 : (t + M) / ε < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_lt : m < N := by
      have : (m : ℝ) < (N : ℝ) := lt_of_le_of_lt hm_le hu_lt
      exact_mod_cast this
    let k₀ : Fin (N + 1) := ⟨m, by omega⟩
    let k₁ : Fin (N + 1) := ⟨m + 1, by omega⟩
    have hk₀₁ : k₀ ≠ k₁ := by
      intro h
      have := congrArg Fin.val h
      simp [k₀, k₁] at this
    have hgm : tentGrid M N m ≤ t := by
      unfold tentGrid
      have := (le_div_iff₀ hε).1 hm_le
      linarith
    have hgm1 : t < tentGrid M N (m + 1) := by
      unfold tentGrid
      have := (div_lt_iff₀ hε).1 hlt_m1
      push_cast
      linarith
    have hstep : tentGrid M N (m + 1) - tentGrid M N m = ε := by
      unfold tentGrid; push_cast; ring
    have hzero : ∀ k : Fin (N + 1), k ≠ k₀ → k ≠ k₁ → tentFun M N k t = 0 := by
      intro k hk0 hk1
      have hval0 : k.1 ≠ m := fun h => hk0 (Fin.ext h)
      have hval1 : k.1 ≠ m + 1 := fun h => hk1 (Fin.ext h)
      have habs : ε ≤ |t - tentGrid M N k| := by
        by_cases hlt : k.1 < m
        · have hk_le : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          have h1 : tentGrid M N m - tentGrid M N k = ((m : ℝ) - (k.1 : ℝ)) * ε := by
            unfold tentGrid; ring
          have h2 : ε ≤ t - tentGrid M N k := by nlinarith
          exact le_trans h2 (le_abs_self _)
        · have hgt : m + 1 < k.1 := by omega
          have hk_ge : (m : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          have h1 : tentGrid M N k - tentGrid M N (m + 1) = ((k.1 : ℝ) - ((m : ℝ) + 1)) * ε := by
            unfold tentGrid; push_cast; ring
          have h2 : ε ≤ tentGrid M N k - t := by nlinarith
          rw [abs_sub_comm]
          exact le_trans h2 (le_abs_self _)
      unfold tentFun
      rw [← hε_def]
      have hdiv : 1 ≤ |t - tentGrid M N k| / ε := (one_le_div hε).2 habs
      exact max_eq_left (by linarith)
    set lam : ℝ := (t - tentGrid M N m) / ε
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hε.le
    have hlam1 : lam ≤ 1 := (div_le_one hε).2 (by linarith)
    have htk0 : tentFun M N k₀ t = 1 - lam := by
      unfold tentFun
      change max 0 (1 - |t - tentGrid M N m| / ε) = 1 - lam
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have htk1 : tentFun M N k₁ t = lam := by
      unfold tentFun
      change max 0 (1 - |t - tentGrid M N (m + 1)| / ε) = lam
      rw [abs_of_neg (by linarith)]
      have heq : 1 - -(t - tentGrid M N (m + 1)) / ε = lam := by
        dsimp only [lam]
        have h1 : -(t - tentGrid M N (m + 1)) = ε - (t - tentGrid M N m) := by linarith
        rw [h1]
        field_simp [hε.ne']
        ring
      rw [heq]
      exact max_eq_right hlam0
    have hsub_sum : ∀ f : Fin (N + 1) → ℝ,
        (∀ k : Fin (N + 1), k ≠ k₀ → k ≠ k₁ → f k = 0) →
        ∑ k : Fin (N + 1), f k = f k₀ + f k₁ := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ ({k₀, k₁} : Finset (Fin (N + 1))))]
      · rw [Finset.sum_pair hk₀₁]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hf k hk.1 hk.2
    constructor
    · rw [hsub_sum _ hzero, htk0, htk1]; ring
    · rw [hsub_sum _ (fun k h0 h1 => by rw [hzero k h0 h1, mul_zero]), htk0, htk1]
      change tentGrid M N m * (1 - lam) + tentGrid M N (m + 1) * lam = t
      have hlam_mul : lam * ε = t - tentGrid M N m := div_mul_cancel₀ _ hε.ne'
      nlinarith

end TentFunctions

section GeneralUnitalCStar

variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Helper collapsing a tridiagonal double sum over `Fin (N + 1) × Fin (N + 1)`. -/
private lemma sum_tridiag_collapse {E : Type*} [AddCommGroup E] (N : ℕ)
    (F : Fin (N + 1) → Fin (N + 1) → E)
    (hdiag : ∀ j : Fin (N + 1), F j j = 0)
    (hoff : ∀ j k : Fin (N + 1), 2 ≤ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) → F j k = 0) :
    (∑ j : Fin (N + 1), ∑ k : Fin (N + 1), F j k) =
      (∑ k : Fin N, F k.succ k.castSucc) + (∑ k : Fin N, F k.castSucc k.succ) := by
  classical
  have hinner : ∀ j : Fin (N + 1),
      (∑ k : Fin (N + 1), F j k) =
        (∑ k : Fin (N + 1), if j.1 = k.1 + 1 then F j k else 0) +
        (∑ k : Fin (N + 1), if k.1 = j.1 + 1 then F j k else 0) := by
    intro j
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : j.1 = k.1 + 1
    · have h2 : ¬ k.1 = j.1 + 1 := by omega
      rw [if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : k.1 = j.1 + 1
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        by_cases h0 : j = k
        · subst h0; exact hdiag j
        · have hne : j.1 ≠ k.1 := fun h => h0 (Fin.ext h)
          exact hoff j k (by omega)
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · trans (∑ k : Fin (N + 1), ∑ j : Fin (N + 1), if j.1 = k.1 + 1 then F j k else 0)
    · exact Finset.sum_comm
    · rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (N + 1), if j.1 = (Fin.last N).1 + 1 then F j (Fin.last N) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.1 ≠ (Fin.last N).1 + 1 := by rw [Fin.val_last]; omega
        rw [if_neg hne]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k.succ]
      · rw [if_pos (by simp)]
      · intro j _ hj
        have hne : j.1 ≠ k.castSucc.1 + 1 := by
          intro h
          exact hj (Fin.ext (by simpa using h))
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Fin.sum_univ_castSucc]
    have hlast : (∑ k : Fin (N + 1), if k.1 = (Fin.last N).1 + 1 then F (Fin.last N) k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k.1 ≠ (Fin.last N).1 + 1 := by rw [Fin.val_last]; omega
      rw [if_neg hne]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k.succ]
    · rw [if_pos (by simp)]
    · intro j _ hj
      have hne : j.1 ≠ k.castSucc.1 + 1 := by
        intro h
        exact hj (Fin.ext (by simpa using h))
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h

omit [StarOrderedRing A] [StarOrderedRing C] in
/-- Mod-4 decoupling bound for adjacent tent-function products under an orthogonality-preserving
positive linear map. -/
private lemma norm_sum_adjacent_tent_le (φ : A →ₚ[ℂ] C)
    (h_orth : ∀ u v : A, u * v = 0 → φ u * φ v = 0)
    (K : ℝ≥0) (hK : ∀ u : A, ‖φ u‖ ≤ K * ‖u‖)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {a b x : A} (hspec : ∀ t ∈ spectrum ℝ x, t ∈ Set.Icc (-M) M)
    (idx₁ idx₂ : Fin N → Fin (N + 1))
    (h_inj₁ : Function.Injective idx₁) (h_inj₂ : Function.Injective idx₂)
    (h_sep : ∀ k k' : Fin N, k ≠ k' → k.1 % 4 = k'.1 % 4 →
      2 ≤ Int.natAbs ((idx₁ k : ℤ) - (idx₂ k' : ℤ))) :
    ‖∑ k : Fin N, φ (a * cfc (tentFun M N (idx₁ k)) x) *
        φ (cfc (tentFun M N (idx₂ k)) x * b)‖ ≤
      4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ := by
  classical
  set p : Fin (N + 1) → A := fun j => cfc (tentFun M N j) x
  have hp_orth : ∀ j l : Fin (N + 1), 2 ≤ Int.natAbs ((j.1 : ℤ) - (l.1 : ℤ)) →
      φ (a * p j) * φ (p l * b) = 0 := by
    intro j l hjl
    apply h_orth
    have hmul : p j * p l = 0 := by
      dsimp only [p]
      rw [← cfc_mul (tentFun M N j) (tentFun M N l) x (tentFun_continuous M N j).continuousOn
        (tentFun_continuous M N l).continuousOn]
      have h0 : Set.EqOn (fun t => tentFun M N j t * tentFun M N l t) (0 : ℝ → ℝ) (spectrum ℝ x) :=
        fun t _ => tentFun_mul_eq_zero hM hN hjl t
      rw [cfc_congr h0, cfc_zero (R := ℝ) (a := x)]
    calc (a * p j) * (p l * b) = a * (p j * p l) * b := by noncomm_ring
      _ = a * 0 * b := by rw [hmul]
      _ = 0 := by simp
  have hnorm_sub : ∀ (s : Finset (Fin N)) (idx : Fin N → Fin (N + 1)),
      Function.Injective idx → ‖∑ k ∈ s, p (idx k)‖ ≤ 1 := by
    intro s idx hinj
    have hcfc : (∑ k ∈ s, p (idx k)) = cfc (fun t => ∑ k ∈ s, tentFun M N (idx k) t) x :=
      (cfc_finset_sum s (fun k => tentFun M N (idx k)) x
        (fun k _ => tentFun_continuous M N (idx k))).symm
    rw [hcfc]
    refine norm_cfc_le zero_le_one fun t ht => ?_
    have hnonneg : 0 ≤ ∑ k ∈ s, tentFun M N (idx k) t :=
      Finset.sum_nonneg fun k _ => tentFun_nonneg M N (idx k) t
    have hle : (∑ k ∈ s, tentFun M N (idx k) t) ≤ 1 := by
      have h1 : (∑ k ∈ s, tentFun M N (idx k) t) =
          ∑ j ∈ s.image idx, tentFun M N j t := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ h => hinj h)]
      rw [h1]
      calc ∑ j ∈ s.image idx, tentFun M N j t
          ≤ ∑ j : Fin (N + 1), tentFun M N j t :=
            Finset.sum_le_univ_sum_of_nonneg fun j => tentFun_nonneg M N j t
        _ = 1 := (tentFun_sum_eq_one_and_linear hM hN (hspec t ht)).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle
  let gmod : Fin N → Fin 4 := fun k => ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩
  let S : Fin 4 → Finset (Fin N) := fun r => Finset.univ.filter fun k : Fin N => gmod k = r
  have hpart : (∑ k : Fin N, φ (a * p (idx₁ k)) * φ (p (idx₂ k) * b)) =
      ∑ r : Fin 4, ∑ k ∈ S r, φ (a * p (idx₁ k)) * φ (p (idx₂ k) * b) :=
    (Finset.sum_fiberwise_of_maps_to (g := gmod) (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart]
  calc ‖∑ r : Fin 4, ∑ k ∈ S r, φ (a * p (idx₁ k)) * φ (p (idx₂ k) * b)‖
      ≤ ∑ r : Fin 4, ‖∑ k ∈ S r, φ (a * p (idx₁ k)) * φ (p (idx₂ k) * b)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r : Fin 4, (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hfactor : (∑ k ∈ S r, φ (a * p (idx₁ k)) * φ (p (idx₂ k) * b)) =
            (∑ k ∈ S r, φ (a * p (idx₁ k))) * (∑ k' ∈ S r, φ (p (idx₂ k') * b)) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          symm
          rw [Finset.sum_eq_single k]
          · intro k' hk' hne
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
            have hmod : k.1 % 4 = k'.1 % 4 := congrArg Fin.val (hk.trans hk'.symm)
            exact hp_orth (idx₁ k) (idx₂ k') (h_sep k k' hne.symm hmod)
          · intro h; exact absurd hk h
        rw [hfactor]
        have hL : ‖∑ k ∈ S r, φ (a * p (idx₁ k))‖ ≤ (K : ℝ) * ‖a‖ := by
          rw [← map_sum, ← Finset.mul_sum]
          calc ‖φ (a * ∑ k ∈ S r, p (idx₁ k))‖
              ≤ (K : ℝ) * ‖a * ∑ k ∈ S r, p (idx₁ k)‖ := hK _
            _ ≤ (K : ℝ) * (‖a‖ * ‖∑ k ∈ S r, p (idx₁ k)‖) := by
                gcongr; exact norm_mul_le _ _
            _ ≤ (K : ℝ) * (‖a‖ * 1) := by
                gcongr; exact hnorm_sub (S r) idx₁ h_inj₁
            _ = (K : ℝ) * ‖a‖ := by ring
        have hR : ‖∑ k' ∈ S r, φ (p (idx₂ k') * b)‖ ≤ (K : ℝ) * ‖b‖ := by
          rw [← map_sum, ← Finset.sum_mul]
          calc ‖φ ((∑ k' ∈ S r, p (idx₂ k')) * b)‖
              ≤ (K : ℝ) * ‖(∑ k' ∈ S r, p (idx₂ k')) * b‖ := hK _
            _ ≤ (K : ℝ) * (‖∑ k' ∈ S r, p (idx₂ k')‖ * ‖b‖) := by
                gcongr; exact norm_mul_le _ _
            _ ≤ (K : ℝ) * (1 * ‖b‖) := by
                gcongr; exact hnorm_sub (S r) idx₂ h_inj₂
            _ = (K : ℝ) * ‖b‖ := by ring
        calc ‖(∑ k ∈ S r, φ (a * p (idx₁ k))) * (∑ k' ∈ S r, φ (p (idx₂ k') * b))‖
            ≤ ‖∑ k ∈ S r, φ (a * p (idx₁ k))‖ * ‖∑ k' ∈ S r, φ (p (idx₂ k') * b)‖ :=
              norm_mul_le _ _
          _ ≤ ((K : ℝ) * ‖a‖) * ((K : ℝ) * ‖b‖) := by gcongr
          _ = (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ := by ring
    _ = 4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

/-- Key step of Property (i): for any orthogonality-preserving positive linear map `φ : A →ₚ[ℂ] C`,
any `a, b : A`, and any self-adjoint `x : A`, `φ (a * x) * φ b = φ a * φ (x * b)`. -/
private lemma orth_pres_selfAdjoint (φ : A →ₚ[ℂ] C)
    (h_orth : ∀ u v : A, u * v = 0 → φ u * φ v = 0)
    (a b x : A) (hx : IsSelfAdjoint x) :
    φ (a * x) * φ b = φ a * φ (x * b) := by
  obtain ⟨K, hK⟩ := PositiveLinearMap.exists_norm_apply_le φ
  set M : ℝ := ‖x‖ + 1
  have hM : 0 < M := by positivity
  have hspec : ∀ t ∈ spectrum ℝ x, t ∈ Set.Icc (-M) M := by
    intro t ht
    have hle : |t| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using IsometricContinuousFunctionalCalculus.norm_spectrum_le x ht hx
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hbound : ∀ N : ℕ, 0 < N →
      ‖φ (a * x) * φ b - φ a * φ (x * b)‖ ≤
        (16 * M * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖) / (N : ℝ) := by
    intro N hN
    set ε : ℝ := 2 * M / (N : ℝ)
    have hε : 0 < ε := by positivity
    set p : Fin (N + 1) → A := fun j => cfc (tentFun M N j) x
    have hp_one : ∑ j : Fin (N + 1), p j = 1 := by
      have h1 : (∑ j : Fin (N + 1), p j) = cfc (fun t => ∑ j : Fin (N + 1), tentFun M N j t) x :=
        (cfc_finset_sum (Finset.univ : Finset (Fin (N + 1))) (fun j : Fin (N + 1) => tentFun M N j) x
          (fun j _ => tentFun_continuous M N j)).symm
      rw [h1]
      have heq : Set.EqOn (fun t => ∑ j : Fin (N + 1), tentFun M N j t) (1 : ℝ → ℝ)
          (spectrum ℝ x) :=
        fun t ht => (tentFun_sum_eq_one_and_linear hM hN (hspec t ht)).1
      rw [cfc_congr heq, cfc_one (R := ℝ) (a := x) (ha := hx)]
    have hp_x : ∑ j : Fin (N + 1), tentGrid M N j • p j = x := by
      have h1 : (∑ j : Fin (N + 1), tentGrid M N j • p j) =
          cfc (fun t => ∑ j : Fin (N + 1), tentGrid M N j * tentFun M N j t) x := by
        rw [cfc_finset_sum (Finset.univ : Finset (Fin (N + 1)))
          (fun (j : Fin (N + 1)) t => tentGrid M N j * tentFun M N j t) x
          (fun j _ => continuous_const.mul (tentFun_continuous M N j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (cfc_const_mul (tentGrid M N j) (tentFun M N j) x
          (tentFun_continuous M N j).continuousOn).symm
      rw [h1]
      have heq : Set.EqOn (fun t => ∑ j : Fin (N + 1), tentGrid M N j * tentFun M N j t) id
          (spectrum ℝ x) :=
        fun t ht => (tentFun_sum_eq_one_and_linear hM hN (hspec t ht)).2
      rw [cfc_congr heq, cfc_id ℝ x hx]
    have hmap_rsmul : ∀ (r : ℝ) (u : A), φ (r • u) = r • φ u := fun r u => by
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    have hexpand1 : φ (a * x) * φ b =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          tentGrid M N j • (φ (a * p j) * φ (p k * b)) := by
      have hax : a * x = ∑ j : Fin (N + 1), tentGrid M N j • (a * p j) := by
        conv_lhs => rw [← hp_x]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
      have hb : b = ∑ k : Fin (N + 1), p k * b := by
        conv_lhs => rw [← one_mul b, ← hp_one, Finset.sum_mul]
      conv_lhs => rw [hax, hb, map_sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hmap_rsmul, smul_mul_assoc]
    have hexpand2 : φ a * φ (x * b) =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          tentGrid M N k • (φ (a * p j) * φ (p k * b)) := by
      have ha : a = ∑ j : Fin (N + 1), a * p j := by
        conv_lhs => rw [← mul_one a, ← hp_one, Finset.mul_sum]
      have hxb : x * b = ∑ k : Fin (N + 1), tentGrid M N k • (p k * b) := by
        conv_lhs => rw [← hp_x]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc]
      conv_lhs => rw [ha, hxb, map_sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hmap_rsmul, mul_smul_comm]
    have hdiff : φ (a * x) * φ b - φ a * φ (x * b) =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          (tentGrid M N j - tentGrid M N k) • (φ (a * p j) * φ (p k * b)) := by
      rw [hexpand1, hexpand2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_smul]
    have hp_orth : ∀ j k : Fin (N + 1), 2 ≤ Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) →
        (tentGrid M N j - tentGrid M N k) • (φ (a * p j) * φ (p k * b)) = 0 := by
      intro j k hjk
      have h0 : φ (a * p j) * φ (p k * b) = 0 := by
        apply h_orth
        have hmul : p j * p k = 0 := by
          dsimp only [p]
          rw [← cfc_mul (tentFun M N j) (tentFun M N k) x (tentFun_continuous M N j).continuousOn
            (tentFun_continuous M N k).continuousOn]
          have hz : Set.EqOn (fun t => tentFun M N j t * tentFun M N k t) (0 : ℝ → ℝ)
              (spectrum ℝ x) := fun t _ => tentFun_mul_eq_zero hM hN hjk t
          rw [cfc_congr hz, cfc_zero (R := ℝ) (a := x)]
        calc (a * p j) * (p k * b) = a * (p j * p k) * b := by noncomm_ring
          _ = a * 0 * b := by rw [hmul]
          _ = 0 := by simp
      rw [h0, smul_zero]
    rw [hdiff, sum_tridiag_collapse N _ (fun j => by simp) hp_orth]
    have hstep_pos : ∀ k : Fin N, tentGrid M N k.succ - tentGrid M N k.castSucc = ε := by
      intro k; unfold tentGrid; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    have hstep_neg : ∀ k : Fin N, tentGrid M N k.castSucc - tentGrid M N k.succ = -ε := by
      intro k; unfold tentGrid; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    have hsum1 : (∑ k : Fin N, (tentGrid M N k.succ - tentGrid M N k.castSucc) •
        (φ (a * p k.succ) * φ (p k.castSucc * b))) =
        ε • ∑ k : Fin N, φ (a * p k.succ) * φ (p k.castSucc * b) := by
      simp_rw [hstep_pos, ← Finset.smul_sum]
    have hsum2 : (∑ k : Fin N, (tentGrid M N k.castSucc - tentGrid M N k.succ) •
        (φ (a * p k.castSucc) * φ (p k.succ * b))) =
        -(ε • ∑ k : Fin N, φ (a * p k.castSucc) * φ (p k.succ * b)) := by
      simp_rw [hstep_neg, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [hsum1, hsum2]
    have hB1 : ‖∑ k : Fin N, φ (a * p k.succ) * φ (p k.castSucc * b)‖ ≤
        4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ :=
      norm_sum_adjacent_tent_le φ h_orth K hK hM hN hspec Fin.succ Fin.castSucc
        (Fin.succ_injective N) (Fin.castSucc_injective N)
        (fun k k' hne hmod => by
          have hne' : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega)
    have hB2 : ‖∑ k : Fin N, φ (a * p k.castSucc) * φ (p k.succ * b)‖ ≤
        4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖ :=
      norm_sum_adjacent_tent_le φ h_orth K hK hM hN hspec Fin.castSucc Fin.succ
        (Fin.castSucc_injective N) (Fin.succ_injective N)
        (fun k k' hne hmod => by
          have hne' : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega)
    calc ‖ε • (∑ k : Fin N, φ (a * p k.succ) * φ (p k.castSucc * b)) +
            -(ε • ∑ k : Fin N, φ (a * p k.castSucc) * φ (p k.succ * b))‖
        ≤ ‖ε • ∑ k : Fin N, φ (a * p k.succ) * φ (p k.castSucc * b)‖ +
            ‖-(ε • ∑ k : Fin N, φ (a * p k.castSucc) * φ (p k.succ * b))‖ := norm_add_le _ _
      _ = ε * ‖∑ k : Fin N, φ (a * p k.succ) * φ (p k.castSucc * b)‖ +
            ε * ‖∑ k : Fin N, φ (a * p k.castSucc) * φ (p k.succ * b)‖ := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ ε * (4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖) + ε * (4 * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖) := by gcongr
      _ = (16 * M * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖) / (N : ℝ) := by dsimp only [ε]; ring
  set d : ℝ := ‖φ (a * x) * φ b - φ a * φ (x * b)‖
  have hd0 : d = 0 := by
    by_contra hne
    have hpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set C₀ : ℝ := 16 * M * (K : ℝ) ^ 2 * ‖a‖ * ‖b‖
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (C₀ / d)
    have hN_pos : 0 < N + 1 := Nat.succ_pos N
    have hle := hbound (N + 1) hN_pos
    have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have h1 : C₀ < ((N + 1 : ℕ) : ℝ) * d := by
      have hgt : C₀ / d < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (div_lt_iff₀ hpos).1 hgt
    have h2 : d * ((N + 1 : ℕ) : ℝ) ≤ C₀ := (le_div_iff₀ hN1_pos).1 hle
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hd0)

/-- Property (i) for all elements of a unital C*-algebra. -/
private lemma orth_pres_assoc (φ : A →ₚ[ℂ] C)
    (h_orth : ∀ u v : A, u * v = 0 → φ u * φ v = 0)
    (a b c : A) :
    φ (a * b) * φ c = φ a * φ (b * c) := by
  obtain ⟨y, hy_nonneg, _, hy⟩ := CStarAlgebra.exists_sum_four_nonneg b
  conv_lhs => rw [hy, Finset.mul_sum, map_sum, Finset.sum_mul]
  conv_rhs => rw [hy, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
    orth_pres_selfAdjoint φ h_orth a c (y i) (IsSelfAdjoint.of_nonneg (hy_nonneg i))]

/-- Core order inequality behind Property (ii) and ideal closure of `ker φ`:
`star (φ (a * b)) * φ (a * b) ≤ (‖a‖^2 : ℝ) • (star (φ b) * φ b)`. -/
private lemma star_mul_apply_le_sq_smul (φ : A →ₚ[ℂ] C)
    (h_one : ∀ u v : A, φ u * φ v = φ 1 * φ (u * v)) (a b : A) :
    star (φ (a * b)) * φ (a * b) ≤ (‖a‖ ^ 2 : ℝ) • (star (φ b) * φ b) := by
  have h1 : star a * a ≤ algebraMap ℝ A (‖a‖ ^ 2) := CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have h2 : star b * (star a * a) * b ≤ star b * algebraMap ℝ A (‖a‖ ^ 2) * b :=
    star_left_conjugate_le_conjugate h1 b
  have h3 : star (a * b) * (a * b) ≤ (‖a‖ ^ 2 : ℝ) • (star b * b) := by
    have hL : star (a * b) * (a * b) = star b * (star a * a) * b := by
      rw [star_mul]; noncomm_ring
    have hR : star b * algebraMap ℝ A (‖a‖ ^ 2) * b = (‖a‖ ^ 2 : ℝ) • (star b * b) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
    rw [hL, ← hR]
    exact h2
  have h4 : φ (star (a * b) * (a * b)) ≤ (‖a‖ ^ 2 : ℝ) • φ (star b * b) := by
    have hle : φ (star (a * b) * (a * b)) ≤ φ ((‖a‖ ^ 2 : ℝ) • (star b * b)) := φ.monotone h3
    rwa [← Complex.coe_smul, map_smul, Complex.coe_smul] at hle
  set r : C := cfc Real.sqrt (φ 1)
  have hr_sa : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (cfc_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hr_sq : r * r = φ 1 := cfc_real_sqrt_mul_self (φ.map_nonneg zero_le_one)
  have hr_comm : ∀ u : A, Commute r (φ u) := fun u =>
    (one_commute_of_one_mul φ h_one u).cfc_real Real.sqrt
  have h5 := hr_sa.conjugate_le_conjugate h4
  have hL : r * φ (star (a * b) * (a * b)) * r = star (φ (a * b)) * φ (a * b) := by
    rw [mul_assoc, ← (hr_comm _).eq, ← mul_assoc, hr_sq, ← h_one, posMap_map_star]
  have hR : r * ((‖a‖ ^ 2 : ℝ) • φ (star b * b)) * r = (‖a‖ ^ 2 : ℝ) • (star (φ b) * φ b) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← (hr_comm _).eq, ← mul_assoc, hr_sq,
      ← h_one, posMap_map_star]
  rwa [hL, hR] at h5

/-- Property (ii): `‖φ (a * b)‖ ≤ ‖a‖ * ‖φ b‖`. -/
private lemma norm_apply_mul_le (φ : A →ₚ[ℂ] C)
    (h_one : ∀ u v : A, φ u * φ v = φ 1 * φ (u * v)) (a b : A) :
    ‖φ (a * b)‖ ≤ ‖a‖ * ‖φ b‖ := by
  have hle := star_mul_apply_le_sq_smul φ h_one a b
  have hnorm := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg (φ (a * b))) hle
  rw [CStarRing.norm_star_mul_self, norm_smul, CStarRing.norm_star_mul_self,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hnorm
  have hsq : ‖φ (a * b)‖ ^ 2 ≤ (‖a‖ * ‖φ b‖) ^ 2 := by
    calc ‖φ (a * b)‖ ^ 2 = ‖φ (a * b)‖ * ‖φ (a * b)‖ := sq _
      _ ≤ ‖a‖ ^ 2 * (‖φ b‖ * ‖φ b‖) := hnorm
      _ = (‖a‖ * ‖φ b‖) ^ 2 := by ring
  nlinarith [norm_nonneg (φ (a * b)), mul_nonneg (norm_nonneg a) (norm_nonneg (φ b))]

/-- Kernel of `φ` is a closed two-sided *-ideal of `A`. -/
private lemma ker_is_closed_ideal (φ : A →ₚ[ℂ] C)
    (h_one : ∀ u v : A, φ u * φ v = φ 1 * φ (u * v)) :
    IsClosed {a : A | φ a = 0} ∧
    (∀ a x : A, φ x = 0 → φ (a * x) = 0) ∧
    (∀ a x : A, φ x = 0 → φ (x * a) = 0) ∧
    (∀ x : A, φ x = 0 → φ (star x) = 0) := by
  have hcont : Continuous φ := by
    obtain ⟨K, hK⟩ := PositiveLinearMap.exists_norm_apply_le φ
    exact AddMonoidHomClass.continuous_of_bound φ K hK
  have hstar : ∀ x : A, φ x = 0 → φ (star x) = 0 := fun x hx => by
    rw [posMap_map_star, hx, star_zero]
  have hleft : ∀ a x : A, φ x = 0 → φ (a * x) = 0 := fun a x hx => by
    have hle := norm_apply_mul_le φ h_one a x
    rw [hx, norm_zero, mul_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
  have hright : ∀ a x : A, φ x = 0 → φ (x * a) = 0 := fun a x hx => by
    have h1 : φ (star (x * a)) = 0 := by
      rw [star_mul]
      exact hleft (star a) (star x) (hstar x hx)
    simpa [star_star] using hstar _ h1
  exact ⟨isClosed_singleton.preimage hcont, hleft, hright, hstar⟩

/-- Property (iii): if `A` is simple and unital, then `‖φ a‖ = ‖a‖ * ‖φ 1‖` for all `a : A`
(direct elementary proof via continuous functional calculus, without the Winter-Zacharias
structure theorem). -/
private lemma norm_apply_eq_of_simple (φ : A →ₚ[ℂ] C)
    (h_one : ∀ u v : A, φ u * φ v = φ 1 * φ (u * v))
    (hsimple : OMA.S_mo_91700.IsSimpleCStar A) (a : A) :
    ‖φ a‖ = ‖a‖ * ‖φ 1‖ := by
  have hle : ‖φ a‖ ≤ ‖a‖ * ‖φ 1‖ := by
    simpa only [mul_one] using norm_apply_mul_le φ h_one a 1
  by_cases ha : a = 0
  · simp [ha]
  by_cases hh0 : φ 1 = 0
  · rw [hh0, norm_zero, mul_zero] at hle ⊢
    exact le_antisymm hle (norm_nonneg _)
  have : Nontrivial A := ⟨⟨a, 0, ha⟩⟩
  have : Nontrivial C := ⟨⟨φ 1, 0, hh0⟩⟩
  set h : C := φ 1
  have hh_nonneg : 0 ≤ h := φ.map_nonneg zero_le_one
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh_nonneg
  set M : ℝ := ‖h‖
  have hM : 0 < M := norm_pos_iff.2 hh0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set b : A := (‖a‖ ^ 2)⁻¹ • (star a * a)
  have hb_nonneg : 0 ≤ b := smul_nonneg (by positivity) (star_mul_self_nonneg a)
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb_nonneg
  have hb_norm : ‖b‖ = 1 := by
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), CStarRing.norm_star_mul_self,
      ← sq, inv_mul_cancel₀ (by positivity)]
  have hmap_rsmul : ∀ (r : ℝ) (u : A), φ (r • u) = r • φ u := fun r u => by
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have hnorm_sq : ‖φ a‖ ^ 2 = ‖a‖ ^ 2 * ‖h * φ b‖ := by
    have h1 : ‖φ a‖ ^ 2 = ‖h * φ (star a * a)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, ← posMap_map_star, h_one]
    have h2 : (‖a‖ ^ 2 : ℝ) • φ b = φ (star a * a) := by
      dsimp only [b]
      rw [hmap_rsmul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h1, ← h2, mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  suffices hge : M ^ 2 ≤ ‖h * φ b‖ by
    have hsq : (‖a‖ * M) ^ 2 ≤ ‖φ a‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith
    have hge' : ‖a‖ * M ≤ ‖φ a‖ := by nlinarith [norm_nonneg (φ a)]
    exact le_antisymm hle hge'
  by_contra hlt
  push Not at hlt
  set ε : ℝ := min (1 / 4) ((M ^ 2 - ‖h * φ b‖) / (4 * M ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ (M ^ 2 - ‖h * φ b‖) / (4 * M ^ 2) := min_le_right _ _
  set δ : ℝ := ε
  set η : ℝ := ε * M
  have hδ_lt1 : δ < 1 := by linarith
  have hη_pos : 0 < η := mul_pos hε_pos hM
  have hη_ltM : η < M := by nlinarith
  set c₀ : ℝ := (1 - δ) * (M - η) ^ 2 - ‖h * φ b‖
  have hc₀_pos : 0 < c₀ := by
    have hcube : (1 - 3 * ε) * M ^ 2 ≤ (1 - δ) * (M - η) ^ 2 := by
      dsimp only [δ, η]
      have h1 : (1 - ε) * (M - ε * M) ^ 2 - (1 - 3 * ε) * M ^ 2 = ε ^ 2 * (3 - ε) * M ^ 2 := by
        ring
      have h2 : 0 ≤ ε ^ 2 * (3 - ε) * M ^ 2 := by
        have : 0 ≤ 3 - ε := by linarith
        positivity
      linarith
    have h3 : 4 * M ^ 2 * ε ≤ M ^ 2 - ‖h * φ b‖ := by
      have := (le_div_iff₀ (show (0 : ℝ) < 4 * M ^ 2 by positivity)).1 hε_le2
      linarith
    dsimp only [c₀]
    nlinarith
  set f_b : ℝ → ℝ := fun t => max 0 (t - (1 - δ))
  have hf_b_cont : Continuous f_b := by dsimp only [f_b]; fun_prop
  set y : A := cfc f_b b
  have hy_nonneg : 0 ≤ y := cfc_nonneg fun _ _ => le_max_left _ _
  have hy_sa : IsSelfAdjoint y := IsSelfAdjoint.of_nonneg hy_nonneg
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmem : (1 : ℝ) ∈ spectrum ℝ b := by
      rw [← hb_norm]
      exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb_nonneg
    have hle_y : ‖f_b 1‖ ≤ ‖y‖ :=
      norm_apply_le_norm_cfc f_b b hmem hf_b_cont.continuousOn hb_sa
    rw [hy0, norm_zero] at hle_y
    have hf1 : f_b 1 = δ := by
      dsimp only [f_b]
      rw [sub_sub_cancel]
      exact max_eq_right hε_pos.le
    rw [hf1, Real.norm_eq_abs, abs_of_pos hε_pos] at hle_y
    linarith
  have hy_ineq : (1 - δ) • (y * y) ≤ y * b * y := by
    have hsub : y * b * y - (1 - δ) • (y * y) =
        cfc (fun t => f_b t * f_b t * (t - (1 - δ))) b := by
      have hbid : b = cfc id b := (cfc_id ℝ b hb_sa).symm
      have h1 : y * b * y = cfc (fun t => f_b t * t * f_b t) b := by
        dsimp only [y]
        have h_yb : cfc f_b b * b = cfc (fun t => f_b t * t) b := by
          conv_lhs => arg 2; rw [hbid]
          exact (cfc_mul f_b id b hf_b_cont.continuousOn continuous_id.continuousOn).symm
        rw [h_yb]
        exact (cfc_mul (fun t => f_b t * t) f_b b
          (hf_b_cont.mul continuous_id).continuousOn hf_b_cont.continuousOn).symm
      have h2 : (1 - δ) • (y * y) = cfc (fun t => (1 - δ) * (f_b t * f_b t)) b := by
        dsimp only [y]
        rw [← cfc_mul f_b f_b b hf_b_cont.continuousOn hf_b_cont.continuousOn]
        exact (cfc_const_mul (1 - δ) (fun t => f_b t * f_b t) b
          (hf_b_cont.mul hf_b_cont).continuousOn).symm
      rw [h1, h2, ← cfc_sub (f := fun t => f_b t * t * f_b t)
        (g := fun t => (1 - δ) * (f_b t * f_b t)) (a := b)
        ((hf_b_cont.mul continuous_id).mul hf_b_cont).continuousOn
        (continuous_const.mul (hf_b_cont.mul hf_b_cont)).continuousOn]
      refine cfc_congr fun t _ => by ring
    rw [← sub_nonneg, hsub]
    refine cfc_nonneg fun t _ => ?_
    by_cases ht : t ≤ 1 - δ
    · have : f_b t = 0 := max_eq_left (by linarith)
      simp [this]
    · have hpos : 0 ≤ t - (1 - δ) := by linarith
      have hfpos : 0 ≤ f_b t := le_max_left _ _
      positivity
  set f_h : ℝ → ℝ := fun t => max 0 (t - (M - η))
  have hf_h_cont : Continuous f_h := by dsimp only [f_h]; fun_prop
  set z : C := cfc f_h h
  have hz_nonneg : 0 ≤ z := cfc_nonneg fun _ _ => le_max_left _ _
  have hz_sa : IsSelfAdjoint z := IsSelfAdjoint.of_nonneg hz_nonneg
  have hzh_ne : z * h ≠ 0 := by
    intro hzh0
    have hzh_cfc : z * h = cfc (fun t => f_h t * t) h := by
      dsimp only [z]
      have hhid : h = cfc id h := (cfc_id ℝ h hh_sa).symm
      conv_lhs => arg 2; rw [hhid]
      exact (cfc_mul f_h id h hf_h_cont.continuousOn continuous_id.continuousOn).symm
    have hmem : M ∈ spectrum ℝ h := CStarAlgebra.norm_mem_spectrum_of_nonneg hh_nonneg
    have hle_zh : ‖f_h M * M‖ ≤ ‖z * h‖ := by
      rw [hzh_cfc]
      exact norm_apply_le_norm_cfc (fun t => f_h t * t) h hmem
        (hf_h_cont.mul continuous_id).continuousOn hh_sa
    rw [hzh0, norm_zero] at hle_zh
    have hfM : f_h M = η := by
      dsimp only [f_h]
      rw [sub_sub_cancel]
      exact max_eq_right hη_pos.le
    rw [hfM, Real.norm_eq_abs, abs_of_pos (mul_pos hη_pos hM)] at hle_zh
    linarith [mul_pos hη_pos hM]
  have hφy_sa : IsSelfAdjoint (φ y) := IsSelfAdjoint.of_nonneg (φ.map_nonneg hy_nonneg)
  have hh_comm : ∀ u : A, Commute h (φ u) := one_commute_of_one_mul φ h_one
  have hz_comm : ∀ u : A, Commute z (φ u) := fun u => (hh_comm u).cfc_real f_h
  have hφy_ineq : (1 - δ) • (h * h * (φ y * φ y)) ≤ ‖h * φ b‖ • (φ y * φ y) := by
    have h1 : (1 - δ) • φ (y * y) ≤ φ (y * b * y) := by
      have hle' : φ ((1 - δ) • (y * y)) ≤ φ (y * b * y) := φ.monotone hy_ineq
      rwa [hmap_rsmul] at hle'
    set r : C := h * cfc Real.sqrt h
    have hr_sq : r * r = h * h * h := by
      have hc : Commute (cfc Real.sqrt h) h := (Commute.refl h).cfc_real Real.sqrt
      calc r * r = h * (cfc Real.sqrt h * h) * cfc Real.sqrt h := by dsimp only [r]; noncomm_ring
        _ = h * (h * cfc Real.sqrt h) * cfc Real.sqrt h := by rw [hc.eq]
        _ = h * h * (cfc Real.sqrt h * cfc Real.sqrt h) := by noncomm_ring
        _ = h * h * h := by rw [cfc_real_sqrt_mul_self hh_nonneg]
    have hr_sa : IsSelfAdjoint r := by
      have hsqrt_sa : IsSelfAdjoint (cfc Real.sqrt h) :=
        IsSelfAdjoint.of_nonneg (cfc_nonneg fun _ _ => Real.sqrt_nonneg _)
      have hc : Commute (cfc Real.sqrt h) h := (Commute.refl h).cfc_real Real.sqrt
      change star (h * cfc Real.sqrt h) = h * cfc Real.sqrt h
      rw [star_mul, hsqrt_sa.star_eq, hh_sa.star_eq, hc.eq]
    have hr_comm : ∀ u : A, Commute r (φ u) := fun u =>
      (hh_comm u).mul_left ((hh_comm u).cfc_real Real.sqrt)
    have h2 := hr_sa.conjugate_le_conjugate h1
    have hL : r * ((1 - δ) • φ (y * y)) * r = (1 - δ) • (h * h * (φ y * φ y)) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← (hr_comm _).eq, ← mul_assoc, hr_sq,
        mul_assoc, mul_assoc, ← h_one, ← mul_assoc]
    have hR : r * φ (y * b * y) * r = φ y * (h * φ b) * φ y := by
      rw [mul_assoc, ← (hr_comm _).eq, ← mul_assoc, hr_sq]
      calc h * h * h * φ (y * b * y)
          = h * h * (h * φ (y * b * y)) := by noncomm_ring
        _ = h * h * (φ (y * b) * φ y) := by rw [← h_one]
        _ = h * (h * φ (y * b)) * φ y := by noncomm_ring
        _ = h * (φ y * φ b) * φ y := by rw [← h_one]
        _ = (h * φ y) * φ b * φ y := by noncomm_ring
        _ = (φ y * h) * φ b * φ y := by rw [(hh_comm y).eq]
        _ = φ y * (h * φ b) * φ y := by noncomm_ring
    rw [hL, hR] at h2
    have hhb_sa : IsSelfAdjoint (h * φ b) := by
      have hφb_sa : IsSelfAdjoint (φ b) := IsSelfAdjoint.of_nonneg (φ.map_nonneg hb_nonneg)
      change star (h * φ b) = h * φ b
      rw [star_mul, hφb_sa.star_eq, hh_sa.star_eq, ← (hh_comm b).eq]
    have h3 : h * φ b ≤ algebraMap ℝ C ‖h * φ b‖ := hhb_sa.le_algebraMap_norm_self
    have h4 := hφy_sa.conjugate_le_conjugate h3
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at h4
    exact le_trans h2 h4
  have hspec_ineq : c₀ • (z * z) ≤ z * ((1 - δ) • (h * h) - ‖h * φ b‖ • 1) * z := by
    have hsub : z * ((1 - δ) • (h * h) - ‖h * φ b‖ • 1) * z - c₀ • (z * z) =
        cfc (fun t => f_h t * f_h t * ((1 - δ) * (t * t) - ‖h * φ b‖ - c₀)) h := by
      have hhid : h = cfc id h := (cfc_id ℝ h hh_sa).symm
      have h1 : z * ((1 - δ) • (h * h) - ‖h * φ b‖ • 1) * z =
          cfc (fun t => f_h t * ((1 - δ) * (t * t) - ‖h * φ b‖) * f_h t) h := by
        dsimp only [z]
        have hhh : (1 - δ) • (h * h) - ‖h * φ b‖ • (1 : C) =
            cfc (fun t => (1 - δ) * (t * t) - ‖h * φ b‖) h := by
          have ha1 : (1 - δ) • (h * h) = cfc (fun t => (1 - δ) * (t * t)) h := by
            have hsq : h * h = cfc (fun t : ℝ => t * t) h := by
              conv_lhs => rw [hhid]
              exact (cfc_mul id id h continuous_id.continuousOn continuous_id.continuousOn).symm
            rw [hsq]
            exact (cfc_const_mul (1 - δ) (fun t : ℝ => t * t) h
              (continuous_id.mul continuous_id).continuousOn).symm
          have ha2 : ‖h * φ b‖ • (1 : C) = cfc (fun _ : ℝ => ‖h * φ b‖) h := by
            rw [← Algebra.algebraMap_eq_smul_one, cfc_const (‖h * φ b‖) h hh_sa]
          rw [ha1, ha2]
          exact (cfc_sub (f := fun t : ℝ => (1 - δ) * (t * t)) (g := fun _ : ℝ => ‖h * φ b‖)
            (a := h) (continuous_const.mul (continuous_id.mul continuous_id)).continuousOn
            continuous_const.continuousOn).symm
        rw [hhh]
        have hm1 : cfc f_h h * cfc (fun t => (1 - δ) * (t * t) - ‖h * φ b‖) h =
            cfc (fun t => f_h t * ((1 - δ) * (t * t) - ‖h * φ b‖)) h :=
          (cfc_mul f_h (fun t => (1 - δ) * (t * t) - ‖h * φ b‖) h hf_h_cont.continuousOn
            ((continuous_const.mul (continuous_id.mul continuous_id)).sub continuous_const).continuousOn).symm
        rw [hm1]
        exact (cfc_mul (fun t => f_h t * ((1 - δ) * (t * t) - ‖h * φ b‖)) f_h h
          (hf_h_cont.mul ((continuous_const.mul (continuous_id.mul continuous_id)).sub continuous_const)).continuousOn
          hf_h_cont.continuousOn).symm
      have h2 : c₀ • (z * z) = cfc (fun t => c₀ * (f_h t * f_h t)) h := by
        dsimp only [z]
        rw [← cfc_mul f_h f_h h hf_h_cont.continuousOn hf_h_cont.continuousOn]
        exact (cfc_const_mul c₀ (fun t => f_h t * f_h t) h
          (hf_h_cont.mul hf_h_cont).continuousOn).symm
      rw [h1, h2, ← cfc_sub (f := fun t => f_h t * ((1 - δ) * (t * t) - ‖h * φ b‖) * f_h t)
        (g := fun t => c₀ * (f_h t * f_h t)) (a := h)
        ((hf_h_cont.mul ((continuous_const.mul (continuous_id.mul continuous_id)).sub continuous_const)).mul hf_h_cont).continuousOn
        (continuous_const.mul (hf_h_cont.mul hf_h_cont)).continuousOn]
      refine cfc_congr fun t _ => by ring
    rw [← sub_nonneg, hsub]
    refine cfc_nonneg fun t _ => ?_
    by_cases ht : t ≤ M - η
    · have : f_h t = 0 := max_eq_left (by linarith)
      simp [this]
    · have ht_gt : M - η < t := lt_of_not_ge ht
      have hMη : 0 ≤ M - η := by linarith
      have htsq : (M - η) ^ 2 ≤ t * t := by nlinarith
      have hfac : 0 ≤ (1 - δ) * (t * t) - ‖h * φ b‖ - c₀ := by
        dsimp only [c₀]
        nlinarith
      have hfpos : 0 ≤ f_h t := le_max_left _ _
      positivity
  have hzφy0 : z * φ y = 0 := by
    have hconj := hφy_sa.conjugate_le_conjugate hspec_ineq
    have hc1 : φ y * z = z * φ y := (hz_comm y).eq.symm
    have hc2 : φ y * h = h * φ y := (hh_comm y).eq.symm
    have hL : φ y * (c₀ • (z * z)) * φ y = c₀ • ((z * φ y) * (z * φ y)) := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc φ y * (z * z) * φ y = (φ y * z) * (z * φ y) := by simp only [mul_assoc]
        _ = (z * φ y) * (z * φ y) := by rw [hc1]
    have hR : φ y * (z * ((1 - δ) • (h * h) - ‖h * φ b‖ • 1) * z) * φ y =
        z * ((1 - δ) • (h * h * (φ y * φ y)) - ‖h * φ b‖ • (φ y * φ y)) * z := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      congr 1
      · congr 1
        calc φ y * (z * (h * h) * z) * φ y
            = (φ y * z) * (h * (h * (z * φ y))) := by simp only [mul_assoc]
          _ = (z * φ y) * (h * (h * (φ y * z))) := by rw [hc1]
          _ = z * ((φ y * h) * (h * (φ y * z))) := by simp only [mul_assoc]
          _ = z * ((h * φ y) * (h * (φ y * z))) := by rw [hc2]
          _ = z * (h * ((φ y * h) * (φ y * z))) := by simp only [mul_assoc]
          _ = z * (h * ((h * φ y) * (φ y * z))) := by rw [hc2]
          _ = z * (h * h * (φ y * φ y)) * z := by simp only [mul_assoc]
      · congr 1
        calc φ y * (z * z) * φ y = (φ y * z) * (z * φ y) := by simp only [mul_assoc]
          _ = (z * φ y) * (φ y * z) := by rw [hc1]
          _ = z * (φ y * φ y) * z := by simp only [mul_assoc]
    rw [hL, hR] at hconj
    have hR_le0 : z * ((1 - δ) • (h * h * (φ y * φ y)) - ‖h * φ b‖ • (φ y * φ y)) * z ≤ 0 := by
      have hle0 : (1 - δ) • (h * h * (φ y * φ y)) - ‖h * φ b‖ • (φ y * φ y) ≤ 0 :=
        sub_nonpos.2 hφy_ineq
      simpa using hz_sa.conjugate_le_conjugate hle0
    have hzφy_sa : IsSelfAdjoint (z * φ y) := by
      change star (z * φ y) = z * φ y
      rw [star_mul, hφy_sa.star_eq, hz_sa.star_eq, ← (hz_comm y).eq]
    have hsq_nonneg : 0 ≤ (z * φ y) * (z * φ y) := by
      simpa [hzφy_sa.star_eq] using star_mul_self_nonneg (z * φ y)
    have h0 : c₀ • ((z * φ y) * (z * φ y)) = 0 :=
      le_antisymm (le_trans hconj hR_le0) (smul_nonneg hc₀_pos.le hsq_nonneg)
    have hsq0 : (z * φ y) * (z * φ y) = 0 := by
      have := congrArg (fun u : C => c₀⁻¹ • u) h0
      simpa [smul_smul, inv_mul_cancel₀ hc₀_pos.ne'] using this
    have hnorm0 : ‖z * φ y‖ * ‖z * φ y‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hzφy_sa.star_eq, hsq0, norm_zero]
    exact norm_eq_zero.1 (mul_self_eq_zero.1 hnorm0)
  let S : Set A := {x : A | z * φ x = 0}
  have hS_closed : IsClosed S := by
    have hcont_φ : Continuous φ := by
      obtain ⟨K, hK⟩ := PositiveLinearMap.exists_norm_apply_le φ
      exact AddMonoidHomClass.continuous_of_bound φ K hK
    exact isClosed_singleton.preimage (continuous_const.mul hcont_φ)
  have hS_star : ∀ x ∈ S, star x ∈ S := by
    intro x hx
    change z * φ (star x) = 0
    have h1 : z * φ (star x) = star (z * φ x) := by
      rw [star_mul, hz_sa.star_eq, ← posMap_map_star, ← (hz_comm (star x)).eq]
    rw [h1, hx, star_zero]
  have hS_left : ∀ (u x : A), x ∈ S → u * x ∈ S := by
    intro u x hx
    change z * φ (u * x) = 0
    have hle' := hz_sa.conjugate_le_conjugate (star_mul_apply_le_sq_smul φ h_one u x)
    have hL : z * (star (φ (u * x)) * φ (u * x)) * z =
        star (z * φ (u * x)) * (z * φ (u * x)) := by
      have hcu : φ (star (u * x)) * z = z * φ (star (u * x)) := (hz_comm (star (u * x))).eq.symm
      rw [star_mul, hz_sa.star_eq, ← posMap_map_star]
      calc z * (φ (star (u * x)) * φ (u * x)) * z
          = (z * φ (star (u * x))) * (φ (u * x) * z) := by simp only [mul_assoc]
        _ = (φ (star (u * x)) * z) * (z * φ (u * x)) := by rw [← hcu, (hz_comm (u * x)).eq]
    have hR : z * ((‖u‖ ^ 2 : ℝ) • (star (φ x) * φ x)) * z =
        (‖u‖ ^ 2 : ℝ) • (star (z * φ x) * (z * φ x)) := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      have hcx : φ (star x) * z = z * φ (star x) := (hz_comm (star x)).eq.symm
      rw [star_mul, hz_sa.star_eq, ← posMap_map_star]
      calc z * (φ (star x) * φ x) * z
          = (z * φ (star x)) * (φ x * z) := by simp only [mul_assoc]
        _ = (φ (star x) * z) * (z * φ x) := by rw [← hcx, (hz_comm x).eq]
    rw [hL, hR, hx, mul_zero, smul_zero] at hle'
    have h0 : star (z * φ (u * x)) * (z * φ (u * x)) = 0 :=
      le_antisymm hle' (star_mul_self_nonneg _)
    have hnorm0 : ‖z * φ (u * x)‖ * ‖z * φ (u * x)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.1 (mul_self_eq_zero.1 hnorm0)
  have hS_right : ∀ (u x : A), x ∈ S → x * u ∈ S := by
    intro u x hx
    have h1 : star (x * u) ∈ S := by
      rw [star_mul]
      exact hS_left (star u) (star x) (hS_star x hx)
    simpa [star_star] using hS_star _ h1
  have htrich := hsimple S hS_closed
    (by simp [S])
    (fun x hx y hy => by change z * φ (x + y) = 0; rw [map_add, mul_add, hx, hy, add_zero])
    (fun c x hx => by change z * φ (c • x) = 0; rw [map_smul, mul_smul_comm, hx, smul_zero])
    hS_left hS_right hS_star
  rcases htrich with hzero | hall
  · exact hy_ne (hzero y hzφy0)
  · exact hzh_ne (hall 1)

end GeneralUnitalCStar

section MatrixSimplicity

/-- Every full matrix C*-algebra `M_n(ℂ) = CStarMatrix (Fin n) (Fin n) ℂ` is simple. -/
private lemma cstarMatrix_isSimple (n : ℕ) :
    OMA.S_mo_91700.IsSimpleCStar (CStarMatrix (Fin n) (Fin n) ℂ) := by
  intro S _ hzero hadd hsmul hleft hright _
  by_cases htriv : ∀ x ∈ S, x = 0
  · exact Or.inl htriv
  · right
    push Not at htriv
    obtain ⟨a, haS, ha0⟩ := htriv
    have hex : ∃ i j : Fin n, a i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply ha0
      ext i j
      exact hall i j
    obtain ⟨i, j, hij⟩ := hex
    let E : Fin n → Fin n → CStarMatrix (Fin n) (Fin n) ℂ :=
      fun p q => CStarMatrix.ofMatrix (Matrix.single p q (1 : ℂ))
    have hEpp : ∀ p : Fin n, E p p ∈ S := by
      intro p
      have h1 : E p i * a * E j p ∈ S := hright (E j p) _ (hleft (E p i) a haS)
      have h2 : E p i * a * E j p = (a i j) • E p p := by
        ext r s
        simp only [CStarMatrix.mul_apply, CStarMatrix.smul_apply, smul_eq_mul, E,
          CStarMatrix.ofMatrix_apply, Matrix.single_apply]
        by_cases hr : r = p
        · subst r
          by_cases hs : s = p
          · subst s
            simp only [and_self, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single j]
            · simp only [and_self, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hli; simp [Ne.symm hli]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [Ne.symm hs, and_false, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun k _ => by simp
        · simp only [Ne.symm hr, false_and, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun k _ => by simp
      rw [h2] at h1
      have h3 := hsmul (a i j)⁻¹ _ h1
      rwa [smul_smul, inv_mul_cancel₀ hij, one_smul] at h3
    have hsum_mem : ∀ s : Finset (Fin n), (∑ p ∈ s, E p p) ∈ S := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hzero
      | @insert p s hp ih =>
        rw [Finset.sum_insert hp]
        exact hadd _ (hEpp p) _ ih
    have hsum_apply : ∀ (t : Finset (Fin n)) (r s : Fin n),
        (∑ p ∈ t, E p p) r s = ∑ p ∈ t, E p p r s := by
      intro t r s
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert p t hp ih =>
        rw [Finset.sum_insert hp, CStarMatrix.add_apply, ih, Finset.sum_insert hp]
    have hone_eq : (1 : CStarMatrix (Fin n) (Fin n) ℂ) = ∑ p : Fin n, E p p := by
      ext r s
      rw [CStarMatrix.one_apply, hsum_apply]
      simp only [E, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
      by_cases hrs : r = s
      · subst r
        rw [if_pos rfl, Finset.sum_eq_single s]
        · simp
        · intro p _ hps; simp [hps]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hrs]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hps : p = s
        · subst p; simp [Ne.symm hrs]
        · simp [hps]
    have honeS : (1 : CStarMatrix (Fin n) (Fin n) ℂ) ∈ S := by
      rw [hone_eq]
      exact hsum_mem Finset.univ
    intro x
    simpa only [mul_one] using hleft x 1 honeS

end MatrixSimplicity

section SharpnessCounterexample

/-- On the non-simple unital C*-algebra `ℂ²`, the diagonal scaling `φ (z₀, z₁) = (z₀, 2 z₁)` is a
positive orthogonality-preserving map violating `‖φ a‖ = ‖a‖ * ‖φ 1‖`. -/
private lemma counterexample_nonSimple :
    ∃ (φ : (Fin 2 → ℂ) →ₚ[ℂ] (Fin 2 → ℂ)) (a : Fin 2 → ℂ),
      (∀ x y : Fin 2 → ℂ, x * y = 0 → φ x * φ y = 0) ∧
      ‖φ a‖ < ‖a‖ * ‖φ 1‖ := by
  let w : Fin 2 → ℂ := ![1, 2]
  have hw_nonneg : ∀ i : Fin 2, (0 : ℂ) ≤ w i := by
    intro i
    fin_cases i
    · simp [w]
    · change (0 : ℂ) ≤ 2
      rw [Complex.le_def]
      norm_num
  let φ : (Fin 2 → ℂ) →ₚ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun z i => w i * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm]
      monotone' := fun x y hxy i => by
        have hdiff : (0 : ℂ) ≤ y i - x i := sub_nonneg.2 (hxy i)
        have hmul : (0 : ℂ) ≤ w i * (y i - x i) := mul_nonneg (hw_nonneg i) hdiff
        have heq : w i * (y i - x i) = w i * y i - w i * x i := by ring
        rw [heq] at hmul
        exact sub_nonneg.1 hmul }
  let a : Fin 2 → ℂ := ![1, 0]
  refine ⟨φ, a, ?_, ?_⟩
  · intro x y hxy
    ext i
    have hi : x i * y i = 0 := congrFun hxy i
    change (w i * x i) * (w i * y i) = 0
    calc (w i * x i) * (w i * y i) = w i * w i * (x i * y i) := by ring
      _ = 0 := by rw [hi, mul_zero]
  · have hφa : φ a = ![1, 0] := by
      ext i
      fin_cases i
      · change w 0 * a 0 = 1; simp [w, a]
      · change w 1 * a 1 = 0; simp [w, a]
    have hφ1 : φ 1 = ![1, 2] := by
      ext i
      fin_cases i
      · change w 0 * (1 : ℂ) = 1; simp [w]
      · change w 1 * (1 : ℂ) = 2; simp [w]
    have ha_norm : ‖a‖ = 1 := by
      rw [Pi.norm_def]
      simp [a, Fin.univ_succ]
    have hφa_norm : ‖φ a‖ = 1 := by
      rw [hφa, Pi.norm_def]
      simp [Fin.univ_succ]
    have hφ1_norm : ‖φ 1‖ = 2 := by
      rw [hφ1, Pi.norm_def]
      simp [Fin.univ_succ]
    rw [hφa_norm, ha_norm, hφ1_norm]
    norm_num

end SharpnessCounterexample

end OMA.P_mo_91700

theorem OMA.solution : type_of% @OMA.S_mo_91700.main := by
  refine ⟨?_, OMA.P_mo_91700.cstarMatrix_isSimple, OMA.P_mo_91700.counterexample_nonSimple⟩
  intro A C _ _ _ _ _ _ φ
  refine ⟨OMA.P_mo_91700.assoc_iff_one_mul φ, ?_⟩
  intro h_orth
  have h_assoc := OMA.P_mo_91700.orth_pres_assoc φ h_orth
  have h_one := (OMA.P_mo_91700.assoc_iff_one_mul φ).1 h_assoc
  exact ⟨h_assoc,
    OMA.P_mo_91700.norm_apply_mul_le φ h_one,
    OMA.P_mo_91700.ker_is_closed_ideal φ h_one,
    OMA.P_mo_91700.norm_apply_eq_of_simple φ h_one⟩
