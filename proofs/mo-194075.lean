import OMAStatements.S_mo_194075

/-!
# Proof of MO 194075: Specht module as the unique common constituent of `M^λ` and `N^λ`

Proof outline:
1. Establish elementary identities for the row symmetrizer `a_T`, column antisymmetrizer `b_T`,
   and Young symmetrizer `c_T = a_T * b_T` in `ℚ[S_n]`, including `(c_T).coeff 1 = 1` from
   `R_T ∩ C_T = {1}`.
2. Prove the Von Neumann / Young dichotomy lemma by strong induction on rows using `T.antitone`:
   every `g ∈ S_n` either factors as `g = p * q` (`p ∈ R_T, q ∈ C_T`) or admits distinct `x, y`
   in the same row of `T` with `g⁻¹ x, g⁻¹ y` in the same column of `T`. Deduce
   `a_T * x * b_T ∈ ℚ • c_T` for all `x ∈ ℚ[S_n]`.
3. Compute the trace of right multiplication by `c_T` (`= n! ≠ 0`) and apply
   `LinearMap.isNilpotent_trace_of_isNilpotent` to prove `c_T ^ 2 = κ • c_T` with `κ ≠ 0`,
   yielding the nonzero idempotent `e_T = κ⁻¹ • c_T` generating `S^λ = A e_T`.
4. Using the positive-definite involution `q23 (∑ c_g g) = ∑ c_g g⁻¹` and the `G`-invariant
   inner product `q29 x y = (q23 x * y).coeff 1`, prove Maschke orthogonal complementation
   for left `A`-submodules of `A` and deduce irreducibility of `S^λ`.
5. Construct the canonical intertwiner `Φ : M^λ → N^λ` (`x ↦ x * b_T`, image `S^λ`), prove
   `dim_ℚ Hom_A(M^λ, N^λ) = 1`, establish direct-summand retractions and multiplicity `1` of
   `S^λ` in both `M^λ` and `N^λ`, and prove that `S^λ` is the unique simple `A`-module occurring
   in both `M^λ` and `N^λ`.
-/

namespace OMA.P_mo_194075

open OMA.S_mo_194075
open scoped Classical

abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev A (n : ℕ) := MonoidAlgebra ℚ (G n)

noncomputable def q1 {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ rowSubgroup T)

noncomputable def q2 {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ colSubgroup T)

lemma q3 {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ q1 T ↔ g ∈ rowSubgroup T := by
  simp [q1]

lemma q4 {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ q2 T ↔ g ∈ colSubgroup T := by
  simp [q2]

lemma q5 {n : ℕ} (T : YoungTableau n) :
    rowSymm T = ∑ p ∈ q1 T, MonoidAlgebra.single p (1 : ℚ) := by
  unfold rowSymm q1
  congr 1

lemma q6 {n : ℕ} (T : YoungTableau n) :
    colAntiSymm T = ∑ q ∈ q2 T, MonoidAlgebra.single q (Equiv.Perm.sign q : ℚ) := by
  unfold colAntiSymm q2
  congr 1

lemma q7 {n : ℕ} (a a' : G n) (b : ℚ) :
    (MonoidAlgebra.single a b).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

lemma q8 {n : ℕ} (x : A n) :
    x = ∑ g : G n, MonoidAlgebra.single g (x.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, q7]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh; simp [hgh]
  · intro hh; exact False.elim (hh (Finset.mem_univ h))

/-! ### Section 1: Basic identities for `rowSymm`, `colAntiSymm`, and `youngSymm` -/

lemma q9 {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T := by
  rw [q5, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (q3 T).mpr ((rowSubgroup T).mul_mem hp ((q3 T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨p⁻¹ * r, (q3 T).mpr ((rowSubgroup T).mul_mem ((rowSubgroup T).inv_mem hp)
      ((q3 T).mp hr)), by simp⟩
  · intro _ _; rfl

lemma q10 {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    rowSymm T * MonoidAlgebra.single p (1 : ℚ) = rowSymm T := by
  rw [q5, Finset.sum_mul]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => r * p) ?_ ?_ ?_ ?_
  · intro r hr
    exact (q3 T).mpr ((rowSubgroup T).mul_mem ((q3 T).mp hr) hp)
  · intro r₁ _ r₂ _ h
    exact mul_right_cancel h
  · intro r hr
    refine ⟨r * p⁻¹, (q3 T).mpr ((rowSubgroup T).mul_mem ((q3 T).mp hr)
      ((rowSubgroup T).inv_mem hp)), by simp⟩
  · intro _ _; rfl

lemma q11 {n : ℕ} (q : G n) :
    ((Equiv.Perm.sign q : ℤ) : ℚ) * ((Equiv.Perm.sign q : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]

lemma q12 {n : ℕ} (T : YoungTableau n) {q : G n} (hq : q ∈ colSubgroup T) :
    MonoidAlgebra.single q (1 : ℚ) * colAntiSymm T =
      ((Equiv.Perm.sign q : ℤ) : ℚ) • colAntiSymm T := by
  rw [q6, Finset.mul_sum, Finset.smul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul]
  refine Finset.sum_bij (fun r _ => q * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (q4 T).mpr ((colSubgroup T).mul_mem hq ((q4 T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨q⁻¹ * r, (q4 T).mpr ((colSubgroup T).mul_mem ((colSubgroup T).inv_mem hq)
      ((q4 T).mp hr)), by simp⟩
  · intro r _
    congr 1
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, q11, one_mul]

lemma q13 {n : ℕ} (T : YoungTableau n) :
    rowSymm T * rowSymm T = ((q1 T).card : ℚ) • rowSymm T := by
  conv_lhs => arg 1; rw [q5]
  rw [Finset.sum_mul]
  have q41 : ∀ p ∈ q1 T, MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T :=
    fun p hp => q9 T ((q3 T).mp hp)
  rw [Finset.sum_congr rfl q41, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]

lemma q14 {n : ℕ} (T : YoungTableau n) : 0 < (q1 T).card :=
  Finset.card_pos.mpr ⟨1, (q3 T).mpr (rowSubgroup T).one_mem⟩

lemma q15 {n : ℕ} (T : YoungTableau n) {g : G n}
    (hr : g ∈ rowSubgroup T) (hc : g ∈ colSubgroup T) : g = 1 := by
  ext1 x
  apply T.toEquiv.symm.injective
  apply Subtype.ext
  exact Prod.ext (hr x) (hc x)

lemma q16 {n : ℕ} (T : YoungTableau n) :
    (rowSymm T * colAntiSymm T).coeff 1 = 1 := by
  rw [q5, q6, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_sum, q7]
  rw [Finset.sum_eq_single (1 : G n)]
  · rw [Finset.sum_eq_single (1 : G n)]
    · simp
    · intro q _ hq1
      simp [hq1]
    · intro h1
      exact False.elim (h1 ((q4 T).mpr (colSubgroup T).one_mem))
  · intro p hp hp1
    refine Finset.sum_eq_zero fun q hq => ?_
    have q42 : p * q ≠ 1 := by
      intro q136
      have q43 : p = q⁻¹ := eq_inv_of_mul_eq_one_left q136
      have q44 : p ∈ colSubgroup T := q43 ▸ (colSubgroup T).inv_mem ((q4 T).mp hq)
      exact hp1 (q15 T ((q3 T).mp hp) q44)
    simp [q42]
  · intro h1
    exact False.elim (h1 ((q3 T).mpr (rowSubgroup T).one_mem))

lemma q17 {n : ℕ} (T : YoungTableau n) :
    rowSymm T * colAntiSymm T ≠ 0 := by
  intro h0
  have h1 := q16 T
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  norm_num at h1

/-! ### Section 2: Von Neumann / Young dichotomy lemma -/

lemma q18 {n : ℕ} (T : YoungTableau n) (i : Fin T.numRows) :
    (Finset.univ.filter (fun x : Fin n => rowOf T x = i)).card = T.rowLen i := by
  let S := Finset.univ.filter (fun x : Fin n => rowOf T x = i)
  have q45 : S.card = (Finset.range (T.rowLen i)).card := by
    refine Finset.card_bij (fun x _ => colOf T x) ?_ ?_ ?_
    · intro x hx
      have q46 : rowOf T x = i := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_range, ← q46]
      exact (T.toEquiv.symm x).2
    · intro x₁ hx₁ x₂ hx₂ hcol
      have q47 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
      have q48 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      exact Prod.ext (q47.trans q48.symm) hcol
    · intro j hj
      have q49 : j < T.rowLen i := Finset.mem_range.mp hj
      refine ⟨T.toEquiv ⟨(i, j), q49⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rowOf]⟩
      · simp [colOf]
  simpa using q45

lemma q19 {n : ℕ} (T : YoungTableau n) (g : G n) :
    (∃ p ∈ rowSubgroup T, ∃ q ∈ colSubgroup T, g = p * q) ∨
    (∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)) := by
  by_cases hcoll : ∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)
  · exact Or.inr hcoll
  · left
    push Not at hcoll
    have q50 : ∀ x y : Fin n, rowOf T x = rowOf T y → colOf T (g⁻¹ x) = colOf T (g⁻¹ y) → x = y := by
      intro x y hr hc
      by_contra q42
      exact hcoll x y q42 hr hc
    let q51 : Fin T.numRows → Finset (Fin n) :=
      fun i => Finset.univ.filter (fun x : Fin n => rowOf T x = i)
    have q52 : ∀ (k : ℕ) (hk : k < T.numRows),
        (q51 ⟨k, hk⟩).image (fun x => colOf T (g⁻¹ x)) = Finset.range (T.rowLen ⟨k, hk⟩) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        let i : Fin T.numRows := ⟨k, hk⟩
        have q53 : (q51 i).image (fun x => colOf T (g⁻¹ x)) ⊆ Finset.range (T.rowLen i) := by
          intro c hc
          rw [Finset.mem_range]
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          by_contra hge
          push Not at hge
          set c := colOf T (g⁻¹ x)
          let q54 : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => colOf T y = c)
          let q55 : Finset (Fin T.numRows) :=
            Finset.univ.filter (fun r : Fin T.numRows => r < i ∧ c < T.rowLen r)
          have q56 : q54.card = q55.card := by
            refine Finset.card_bij (fun y _ => rowOf T y) ?_ ?_ ?_
            · intro y hy
              have q57 : colOf T y = c := (Finset.mem_filter.mp hy).2
              have q58 : c < T.rowLen (rowOf T y) := q57 ▸ (T.toEquiv.symm y).2
              have q59 : rowOf T y < i := by
                by_contra hnot
                push Not at hnot
                have q60 : T.rowLen (rowOf T y) ≤ T.rowLen i := T.antitone hnot
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q59, q58⟩
            · intro y₁ hy₁ y₂ hy₂ hreq
              have q61 : colOf T y₁ = c := (Finset.mem_filter.mp hy₁).2
              have q62 : colOf T y₂ = c := (Finset.mem_filter.mp hy₂).2
              apply T.toEquiv.symm.injective
              apply Subtype.ext
              exact Prod.ext hreq (q61.trans q62.symm)
            · intro r hr
              have q58 : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
              refine ⟨T.toEquiv ⟨(r, c), q58⟩, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colOf]⟩
              · simp [rowOf]
          have q63 : ∀ r ∈ q55, ∃ z ∈ q51 r, colOf T (g⁻¹ z) = c := by
            intro r hr
            have q64 : r.1 < k := (Finset.mem_filter.mp hr).2.1
            have q58 : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
            have q65 := ih r.1 q64 r.2
            have q66 : c ∈ (q51 r).image (fun z => colOf T (g⁻¹ z)) := by
              rw [show r = ⟨r.1, r.2⟩ from rfl, q65]
              exact Finset.mem_range.mpr q58
            exact Finset.mem_image.mp q66
          let q67 : Fin T.numRows → Fin n := fun r =>
            if hr : r ∈ q55 then Classical.choose (q63 r hr) else x
          have q68 : ∀ r (hr : r ∈ q55), q67 r ∈ q51 r ∧ colOf T (g⁻¹ (q67 r)) = c := by
            intro r hr
            simp only [q67, dif_pos hr]
            exact Classical.choose_spec (q63 r hr)
          let q69 : Finset (Fin n) := q55.image (fun r => g⁻¹ (q67 r))
          have q70 : q69.card = q55.card := by
            refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ q136 => ?_
            have q71 : q67 r₁ = q67 r₂ := g⁻¹.injective q136
            have q47 : rowOf T (q67 r₁) = r₁ := (Finset.mem_filter.mp (q68 r₁ hr₁).1).2
            have q48 : rowOf T (q67 r₂) = r₂ := (Finset.mem_filter.mp (q68 r₂ hr₂).1).2
            rw [← q47, ← q48, q71]
          have q72 : g⁻¹ x ∉ q69 := by
            intro q66
            rcases Finset.mem_image.mp q66 with ⟨r, hr, q136⟩
            have q73 : q67 r = x := g⁻¹.injective q136
            have q74 : rowOf T x = i := (Finset.mem_filter.mp hx).2
            have q75 : rowOf T (q67 r) = r := (Finset.mem_filter.mp (q68 r hr).1).2
            have q59 : r < i := (Finset.mem_filter.mp hr).2.1
            rw [q73, q74] at q75
            exact q59.ne' q75
          have q76 : insert (g⁻¹ x) q69 ⊆ q54 := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · rcases Finset.mem_image.mp hyS with ⟨r, hr, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (q68 r hr).2⟩
          have q77 := Finset.card_le_card q76
          rw [Finset.card_insert_of_notMem q72, q70, ← q56] at q77
          omega
        have q78 : ((q51 i).image (fun x => colOf T (g⁻¹ x))).card =
            (Finset.range (T.rowLen i)).card := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          · exact q18 T i
          · intro x₁ hx₁ x₂ hx₂ hcol
            have q47 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
            have q48 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
            exact q50 x₁ x₂ (q47.trans q48.symm) hcol
        exact Finset.eq_of_subset_of_card_le q53 q78.ge
    have q79 : ∀ x : Fin n, ∃ z : Fin n, rowOf T z = rowOf T x ∧ colOf T (g⁻¹ z) = colOf T x := by
      intro x
      have q80 : colOf T x < T.rowLen (rowOf T x) := (T.toEquiv.symm x).2
      have q81 := q52 (rowOf T x).1 (rowOf T x).2
      have q66 : colOf T x ∈ (q51 (rowOf T x)).image (fun z => colOf T (g⁻¹ z)) := by
        rw [show rowOf T x = ⟨(rowOf T x).1, (rowOf T x).2⟩ from rfl, q81]
        exact Finset.mem_range.mpr q80
      rcases Finset.mem_image.mp q66 with ⟨z, hz, hzc⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2, hzc⟩
    choose pFun hp_row q44 using q79
    have q82 : Function.Injective pFun := by
      intro x y hxy
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change rowOf T x = rowOf T y
        rw [← hp_row x, ← hp_row y, hxy]
      · change colOf T x = colOf T y
        rw [← q44 x, ← q44 y, hxy]
    let p : G n := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp q82)
    have q83 : p ∈ rowSubgroup T := fun x => hp_row x
    let q : G n := p⁻¹ * g
    have q84 : q⁻¹ ∈ colSubgroup T := by
      intro x
      have q85 : q⁻¹ x = g⁻¹ (p x) := by simp [q]
      rw [q85]
      exact q44 x
    have q86 : q ∈ colSubgroup T := by
      simpa using (colSubgroup T).inv_mem q84
    exact ⟨p, q83, q, q86, by simp [q]⟩

lemma q20 {n : ℕ} (T : YoungTableau n) (g : G n) :
    ∃ c : ℚ, rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
      c • (rowSymm T * colAntiSymm T) := by
  rcases q19 T g with ⟨p, hp, q, hq, rfl⟩ | ⟨x, y, hxy, q46, hcol⟩
  · refine ⟨((Equiv.Perm.sign q : ℤ) : ℚ), ?_⟩
    have q87 : MonoidAlgebra.single (p * q) (1 : ℚ) =
        MonoidAlgebra.single p (1 : ℚ) * MonoidAlgebra.single q (1 : ℚ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [q87, ← mul_assoc, q10 T hp, mul_assoc,
      q12 T hq, mul_smul_comm]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    let t : G n := Equiv.swap x y
    let s : G n := Equiv.swap (g⁻¹ x) (g⁻¹ y)
    have q88 : t ∈ rowSubgroup T := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [t, q46]
      · by_cases hzy : z = y
        · subst hzy; simp [t, q46]
        · simp [t, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have q89 : s ∈ colSubgroup T := by
      intro z
      by_cases hzx : z = g⁻¹ x
      · subst hzx; simp only [s, Equiv.swap_apply_left]; exact hcol.symm
      · by_cases hzy : z = g⁻¹ y
        · subst hzy; simp only [s, Equiv.swap_apply_right]; exact hcol
        · simp only [s, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have q90 : t * g = g * s := by
      ext1 z
      change Equiv.swap x y (g z) = g (Equiv.swap (g⁻¹ x) (g⁻¹ y) z)
      by_cases h1 : z = g⁻¹ x
      · subst h1; simp
      · by_cases h2 : z = g⁻¹ y
        · subst h2; simp
        · have q91 : g z ≠ x := fun h => h1 (by simp [← h])
          have q92 : g z ≠ y := fun h => h2 (by simp [← h])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne q91 q92]
    have q93 : ((Equiv.Perm.sign s : ℤ) : ℚ) = -1 := by
      have q42 : g⁻¹ x ≠ g⁻¹ y := fun h => hxy (g⁻¹.injective h)
      dsimp only [s]
      rw [Equiv.Perm.sign_swap q42]
      norm_num
    have q94 : rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
        -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
      have q95 : MonoidAlgebra.single (g * s) (1 : ℚ) =
          MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single s (1 : ℚ) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      calc rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T
          = (rowSymm T * MonoidAlgebra.single t (1 : ℚ)) *
              MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T := by
            rw [q10 T q88]
        _ = rowSymm T * (MonoidAlgebra.single t (1 : ℚ) * MonoidAlgebra.single g (1 : ℚ)) *
              colAntiSymm T := by simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single (t * g) (1 : ℚ) * colAntiSymm T := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
        _ = rowSymm T * MonoidAlgebra.single (g * s) (1 : ℚ) * colAntiSymm T := by rw [q90]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              (MonoidAlgebra.single s (1 : ℚ) * colAntiSymm T) := by
            rw [q95]; simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              ((-1 : ℚ) • colAntiSymm T) := by
            rw [q12 T q89, q93]
        _ = -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
            rw [mul_smul_comm, neg_one_smul]
    have h2 : (2 : ℚ) • (rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr q94
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma q21 {n : ℕ} (T : YoungTableau n) (x : A n) :
    ∃ c : ℚ, rowSymm T * x * colAntiSymm T = c • (rowSymm T * colAntiSymm T) := by
  have hx : x = ∑ g : G n, (x.coeff g) • MonoidAlgebra.single g (1 : ℚ) := by
    conv_lhs => rw [q8 x]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  choose coef hcoef using q20 T
  refine ⟨∑ g : G n, x.coeff g * coef g, ?_⟩
  conv_lhs => rw [hx]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hcoef g, smul_smul]

/-! ### Section 3: Nonzero idempotent `e_T` via trace -/

lemma q22 {n : ℕ} (T : YoungTableau n) :
    ∃ κ : ℚ, κ ≠ 0 ∧ (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
  obtain ⟨κ, hκ⟩ := q21 T (colAntiSymm T * rowSymm T)
  have q96 : (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
    simpa only [mul_assoc] using hκ
  refine ⟨κ, ?_, q96⟩
  intro hκ0
  rw [hκ0, zero_smul] at q96
  let cT : A n := rowSymm T * colAntiSymm T
  let ρ : A n →ₗ[ℚ] A n :=
    { toFun := fun x => x * cT
      map_add' := fun x y => add_mul x y cT
      map_smul' := fun r x => by simp }
  have q97 : IsNilpotent ρ := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    change (x * cT) * cT = 0
    rw [mul_assoc, q96, mul_zero]
  have q98 : LinearMap.trace ℚ (A n) ρ = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent q97).eq_zero
  let b : Module.Basis (G n) ℚ (A n) := MonoidAlgebra.basis (G n) ℚ
  have q99 : LinearMap.trace ℚ (A n) ρ = (Fintype.card (G n) : ℚ) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b ρ, Matrix.trace]
    have q100 : ∀ g : G n, (LinearMap.toMatrix b b ρ) g g = 1 := by
      intro g
      rw [LinearMap.toMatrix_apply]
      have q101 : b g = MonoidAlgebra.single g (1 : ℚ) := rfl
      have q102 : ∀ z : A n, b.repr z g = z.coeff g := fun _ => rfl
      rw [q102, q101]
      change (MonoidAlgebra.single g (1 : ℚ) * cT).coeff g = 1
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel]
      exact q16 T
    simp only [Matrix.diag_apply, q100, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have q103 : (0 : ℚ) < (Fintype.card (G n) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

/-! ### Section 4: Positive-definite involution and Maschke orthogonal complementation -/

noncomputable def q23 {n : ℕ} (x : A n) : A n :=
  ∑ g : G n, MonoidAlgebra.single g⁻¹ (x.coeff g)

lemma q24 {n : ℕ} (x : A n) (g : G n) : (q23 x).coeff g = x.coeff g⁻¹ := by
  unfold q23
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, q7]
  rw [Finset.sum_eq_single g⁻¹]
  · simp
  · intro h _ q42
    have : h⁻¹ ≠ g := fun q136 => q42 (by rw [← q136, inv_inv])
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma q25 {n : ℕ} (x : A n) : q23 (q23 x) = x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [q24]

lemma q26 {n : ℕ} (x y : A n) : q23 (x + y) = q23 x + q23 y := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [q24]

lemma q27 {n : ℕ} (g : G n) (c : ℚ) :
    q23 (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [q24, q7, q7]
  by_cases hgh : g = h⁻¹
  · subst hgh; simp
  · have : g⁻¹ ≠ h := fun q136 => hgh (by rw [← q136, inv_inv])
    simp [hgh, this]

lemma q28 {n : ℕ} (x y : A n) : q23 (x * y) = q23 y * q23 x := by
  have q104 : ∀ (s : Finset (G n)) (f : G n → A n),
      q23 (∑ g ∈ s, f g) = ∑ g ∈ s, q23 (f g) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => apply MonoidAlgebra.coeff_injective; ext g; simp [q24]
    | insert a s ha ih => rw [Finset.sum_insert ha, q26, ih, Finset.sum_insert ha]
  conv_lhs => rw [q8 x, q8 y]
  rw [Finset.sum_mul, q104]
  simp_rw [Finset.mul_sum, q104, MonoidAlgebra.single_mul_single, q27, mul_inv_rev]
  rw [Finset.sum_comm]
  conv_rhs => rw [q8 x, q8 y]
  rw [q104, q104]
  simp_rw [q27]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidAlgebra.single_mul_single, mul_comm]

noncomputable def q29 {n : ℕ} (x y : A n) : ℚ := (q23 x * y).coeff 1

lemma q30 {n : ℕ} (x y : A n) : q29 x y = ∑ g : G n, x.coeff g * y.coeff g := by
  unfold q29 q23
  conv_lhs => rw [q8 y]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_sum, q7]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg
    have q42 : g⁻¹ * h ≠ 1 := fun q136 => hhg (by simpa using congrArg (g * ·) q136)
    simp [q42]
  · intro hg; exact False.elim (hg (Finset.mem_univ g))

lemma q31 {n : ℕ} (x : A n) : q29 x x = 0 ↔ x = 0 := by
  rw [q30]
  constructor
  · intro h0
    have q41 : ∀ g ∈ (Finset.univ : Finset (G n)), x.coeff g * x.coeff g = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_self_nonneg (x.coeff g)).mp h0
    apply MonoidAlgebra.coeff_injective
    ext g
    exact mul_self_eq_zero.mp (q41 g (Finset.mem_univ g))
  · rintro rfl
    simp

lemma q32 {n : ℕ} {x : A n} (h : q23 x * x = 0) : x = 0 := by
  apply (q31 x).mp
  unfold q29
  rw [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

lemma q33 {n : ℕ} (a x y : A n) : q29 (a * x) y = q29 x (q23 a * y) := by
  unfold q29
  rw [q28, mul_assoc]

lemma q34 {n : ℕ} (M : Submodule (A n) (A n))
    (W : Submodule (A n) M) : ∃ W' : Submodule (A n) M, IsCompl W W' := by
  let W' : Submodule (A n) M :=
    { carrier := {m : M | ∀ w : W, q29 m.1 w.1.1 = 0}
      add_mem' := fun {m₁ m₂} hm₁ hm₂ w => by
        change q29 (m₁.1 + m₂.1) w.1.1 = 0
        rw [q30]
        have h1 := hm₁ w; have h2 := hm₂ w
        rw [q30] at h1 h2
        simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        linarith
      zero_mem' := fun w => by
        change q29 0 w.1.1 = 0
        simp [q30]
      smul_mem' := fun a {m} hm w => by
        change q29 (a * m.1) w.1.1 = 0
        rw [q33]
        exact hm ⟨q23 a • w.1, W.smul_mem (q23 a) w.2⟩ }
  refine ⟨W', ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro m hmW hmW'
    have h0 : q29 m.1 m.1 = 0 := hmW' ⟨m, hmW⟩
    exact Subtype.ext ((q31 m.1).mp h0)
  · rw [codisjoint_iff]
    let q105 : Submodule ℚ M := W.restrictScalars ℚ
    let q106 : Submodule ℚ M := W'.restrictScalars ℚ
    have : FiniteDimensional ℚ (A n) := Module.Finite.of_basis (MonoidAlgebra.basis (G n) ℚ)
    have : FiniteDimensional ℚ M := inferInstance
    have : FiniteDimensional ℚ q105 := inferInstance
    have q107 : ∀ (r : ℚ) (x y : A n), q29 x (r • y) = r * q29 x y := by
      intro r x y
      rw [q30, q30, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change x.coeff g * (r * y.coeff g) = r * (x.coeff g * y.coeff g)
      ring
    have q108 : ∀ (r : ℚ) (x y : A n), q29 (r • x) y = r * q29 x y := by
      intro r x y
      rw [q30, q30, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change (r * x.coeff g) * y.coeff g = r * (x.coeff g * y.coeff g)
      ring
    let L : M →ₗ[ℚ] (q105 →ₗ[ℚ] ℚ) :=
      { toFun := fun m =>
          { toFun := fun w => q29 m.1 w.1.1
            map_add' := fun w₁ w₂ => by
              simp only [q30, Submodule.coe_add, MonoidAlgebra.coeff_add,
                Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r w => by
              change q29 m.1 (r • w.1.1) = r * q29 m.1 w.1.1
              exact q107 r m.1 w.1.1 }
        map_add' := fun m₁ m₂ => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, q30,
            Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]
        map_smul' := fun r m => by
          ext w
          change q29 (r • m.1) w.1.1 = r * q29 m.1 w.1.1
          exact q108 r m.1 w.1.1 }
    have q109 : LinearMap.ker L = q106 := by
      ext m
      constructor
      · intro hm w
        exact LinearMap.congr_fun hm ⟨w.1, w.2⟩
      · intro hm
        rw [LinearMap.mem_ker]
        ext w
        exact hm ⟨w.1, w.2⟩
    have q110 := LinearMap.finrank_range_add_finrank_ker L
    rw [q109] at q110
    have q111 : Module.finrank ℚ (LinearMap.range L) ≤ Module.finrank ℚ q105 := by
      calc Module.finrank ℚ (LinearMap.range L)
          ≤ Module.finrank ℚ (q105 →ₗ[ℚ] ℚ) := Submodule.finrank_le _
        _ = Module.finrank ℚ q105 := Subspace.dual_finrank_eq (K := ℚ) (V := q105)
    have q112 : q105 ⊓ q106 = ⊥ := by
      ext m
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨h1, h2⟩
        have h0 : q29 m.1 m.1 = 0 := h2 ⟨m, h1⟩
        exact Subtype.ext ((q31 m.1).mp h0)
      · rintro rfl; exact ⟨W.zero_mem, W'.zero_mem⟩
    have q113 := Submodule.finrank_sup_add_finrank_inf_eq q105 q106
    rw [q112, finrank_bot, add_zero] at q113
    have q114 : q105 ⊔ q106 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ q105 ⊔ q106 := by rw [q114]; trivial
    rcases Submodule.mem_sup.mp hm with ⟨w1, hw1, w2, hw2, rfl⟩
    exact Submodule.add_mem_sup hw1 hw2

lemma q35 {n : ℕ} {M : Submodule (A n) (A n)}
    {W W' : Submodule (A n) M} (hc : IsCompl W W') :
    ∃ π : M →ₗ[A n] W, ∀ w : W, π w.1 = w := by
  let e : (W × W') ≃ₗ[A n] M := Submodule.prodEquivOfIsCompl W W' hc
  refine ⟨LinearMap.fst (A n) W W' |>.comp e.symm.toLinearMap, fun w => ?_⟩
  have h1 : e (w, 0) = w.1 := by simp [e]
  have h2 : e.symm w.1 = (w, 0) := by rw [← h1, e.symm_apply_apply]
  simp [h2]

/-! ### Section 5: Simplicity, intertwiner dimension, direct summands, and uniqueness -/

lemma q36 {n : ℕ}
    {X Y : Type*} [AddCommGroup X] [Module (A n) X]
    [AddCommGroup Y] [Module (A n) Y] [Module ℚ Y] [SMulCommClass (A n) ℚ Y]
    {v : X →ₗ[A n] Y} (hv : v ≠ 0) (hspan : ∀ w : X →ₗ[A n] Y, ∃ c : ℚ, w = c • v) :
    Module.finrank ℚ (X →ₗ[A n] Y) = 1 := by
  let e : ℚ ≃ₗ[ℚ] (X →ₗ[A n] Y) :=
    LinearEquiv.ofBijective
      { toFun := fun c => c • v
        map_add' := fun a b => add_smul a b v
        map_smul' := fun a b => by simp [mul_smul] }
      ⟨fun a b hab => by
          change a • v = b • v at hab
          have h0 : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv),
        fun w => by
          rcases hspan w with ⟨c, rfl⟩
          exact ⟨c, rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

lemma q37 {n : ℕ} {z x : A n} :
    x ∈ Submodule.span (A n) {z} ↔ ∃ r : A n, r * z = x := by
  rw [Submodule.mem_span_singleton]
  rfl

lemma q38 {n : ℕ} (T : YoungTableau n) {κ : ℚ} (hκ : κ ≠ 0)
    (q96 : (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T)) :
    IsSimpleModule (A n) (spechtModule T) := by
  let cT : A n := rowSymm T * colAntiSymm T
  let eT : A n := κ⁻¹ • cT
  have q115 : eT * eT = eT := by
    simp only [eT, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (κ⁻¹ * κ⁻¹) • (cT * cT) = κ⁻¹ • cT
    rw [q96, smul_smul]
    congr 1
    field_simp [hκ]
  have q116 : eT ≠ 0 := by
    intro h0
    have : cT = 0 := by
      have := congrArg (κ • ·) h0
      rw [smul_zero, show κ • eT = (κ * κ⁻¹) • cT by simp [eT, smul_smul],
        mul_inv_cancel₀ hκ, one_smul] at this
      exact this
    exact q17 T this
  have q117 : eT ∈ spechtModule T := by
    refine q37.mpr ⟨κ⁻¹ • (1 : A n), ?_⟩
    change (κ⁻¹ • (1 : A n)) * cT = eT
    simp [eT]
  have q118 : spechtModule T = Submodule.span (A n) {eT} := by
    apply le_antisymm
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      refine q37.mpr ⟨κ • (1 : A n), ?_⟩
      change (κ • (1 : A n)) * (κ⁻¹ • cT) = cT
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact q117
  have q119 : ∀ s : spechtModule T, s.1 * eT = s.1 := by
    intro s
    have hs : s.1 ∈ Submodule.span (A n) {eT} := q118 ▸ s.2
    rcases q37.mp hs with ⟨r, hr⟩
    rw [← hr, mul_assoc, q115]
  have q120 : ∀ x : A n, ∃ α : ℚ, eT * x * eT = α • eT := by
    intro x
    obtain ⟨β, hβ⟩ := q21 T (colAntiSymm T * x * rowSymm T)
    refine ⟨κ⁻¹ * β, ?_⟩
    have q85 : eT * x * eT =
        (κ⁻¹ * κ⁻¹) • (rowSymm T * (colAntiSymm T * x * rowSymm T) * colAntiSymm T) := by
      simp only [eT, cT, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [q85, hβ, smul_smul]
    simp only [eT, smul_smul]
    congr 1
    ring
  have q121 : Nontrivial (spechtModule T) :=
    ⟨⟨⟨eT, q117⟩, 0, fun h => q116 (congrArg Subtype.val h)⟩⟩
  have q122 : IsSimpleOrder (Submodule (A n) (spechtModule T)) := by
    have : Nontrivial (Submodule (A n) (spechtModule T)) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have q66 : (⟨eT, q117⟩ : spechtModule T) ∈ (⊥ : Submodule (A n) (spechtModule T)) := by
        rw [h]; trivial
      rw [Submodule.mem_bot] at q66
      exact q116 (congrArg Subtype.val q66)
    refine ⟨fun W => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have q123 : ∃ w : spechtModule T, w ∈ W ∧ eT * w.1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have q124 : W = ⊥ := by
          rw [eq_bot_iff]
          intro w hw
          rw [Submodule.mem_bot]
          let q125 : spechtModule T := (q23 w.1) • w
          have q126 : q125.1 = q23 w.1 * w.1 := rfl
          have q127 : q125 ∈ W := W.smul_mem (q23 w.1) hw
          have q128 : eT * q125.1 = 0 := hall q125 q127
          have q129 : q125.1 * eT = q125.1 := q119 q125
          have q130 : q125.1 * q125.1 = 0 := by
            calc q125.1 * q125.1 = (q125.1 * eT) * q125.1 := by rw [q129]
              _ = q125.1 * (eT * q125.1) := by rw [mul_assoc]
              _ = 0 := by rw [q128, mul_zero]
          have q131 : q23 q125.1 = q125.1 := by
            rw [q126, q28, q25]
          have q132 : q125.1 = 0 := q32 (by rwa [q131])
          rw [q126] at q132
          exact Subtype.ext (q32 q132)
        exact hW q124
      rcases q123 with ⟨w, hwW, hew⟩
      obtain ⟨α, hα⟩ := q120 w.1
      have q133 : eT * w.1 = α • eT := by
        calc eT * w.1 = eT * (w.1 * eT) := by rw [q119 w]
          _ = eT * w.1 * eT := by rw [mul_assoc]
          _ = α • eT := hα
      have q134 : α ≠ 0 := by
        intro h0; rw [h0, zero_smul] at q133; exact hew q133
      have q135 : (⟨eT, q117⟩ : spechtModule T) ∈ W := by
        let ew : spechtModule T := eT • w
        have h1 : ew ∈ W := W.smul_mem eT hwW
        have h2 := W.smul_mem (α⁻¹ • (1 : A n)) h1
        have q136 : (α⁻¹ • (1 : A n)) • ew = ⟨eT, q117⟩ := by
          apply Subtype.ext
          change (α⁻¹ • (1 : A n)) * (eT * w.1) = eT
          rw [smul_mul_assoc, one_mul, q133, smul_smul, inv_mul_cancel₀ q134, one_smul]
        exact q136 ▸ h2
      rw [eq_top_iff]
      intro s _
      have hs : s.1 ∈ Submodule.span (A n) {eT} := q118 ▸ s.2
      rcases q37.mp hs with ⟨r, hr⟩
      have q137 : s = r • (⟨eT, q117⟩ : spechtModule T) := Subtype.ext hr.symm
      rw [q137]
      exact W.smul_mem r q135
  exact IsSimpleModule.mk

noncomputable def q39 {n : ℕ} (T : YoungTableau n) : permModule T →ₗ[A n] signPermModule T :=
  { toFun := fun m => ⟨m.1 * colAntiSymm T, q37.mpr ⟨m.1, rfl⟩⟩
    map_add' := fun m₁ m₂ => Subtype.ext (add_mul m₁.1 m₂.1 (colAntiSymm T))
    map_smul' := fun r m => Subtype.ext (mul_assoc r m.1 (colAntiSymm T)) }

lemma q40 {n : ℕ} (T : YoungTableau n) :
    q39 T ≠ 0 ∧
    (LinearMap.range (q39 T)).map (signPermModule T).subtype = spechtModule T ∧
    (∀ f : permModule T →ₗ[A n] signPermModule T, ∃ α : ℚ, f = α • q39 T) := by
  let aT : A n := rowSymm T
  let bT : A n := colAntiSymm T
  let cT : A n := aT * bT
  let q138 : ℚ := ((q1 T).card : ℚ)
  have q139 : ((q1 T).card : ℚ) = q138 := rfl
  have q140 : q138 ≠ 0 := Nat.cast_ne_zero.mpr (q14 T).ne'
  let eR : A n := q138⁻¹ • aT
  have q141 : eR * eR = eR := by
    change (q138⁻¹ • aT) * (q138⁻¹ • aT) = q138⁻¹ • aT
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, q13 T, q139, smul_smul]
    congr 1
    field_simp [q140]
  have q142 : eR ∈ permModule T := by
    refine q37.mpr ⟨q138⁻¹ • (1 : A n), ?_⟩
    simp [eR, aT]
  have q143 : ∀ m : permModule T, m.1 * eR = m.1 := by
    intro m
    rcases q37.mp m.2 with ⟨r, hr⟩
    rw [← hr, mul_assoc]
    congr 1
    change aT * (q138⁻¹ • aT) = aT
    rw [mul_smul_comm, q13 T, q139, smul_smul, inv_mul_cancel₀ q140,
      one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : permModule T →ₗ[A n] signPermModule T => (f ⟨eR, q142⟩).1) h0
    simp only [q39, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      eR, smul_mul_assoc] at h1
    have q144 : cT = 0 := (smul_eq_zero.mp h1).resolve_left (inv_ne_zero q140)
    exact q17 T q144
  · apply le_antisymm
    · rintro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases LinearMap.mem_range.mp hy with ⟨m, rfl⟩
      rcases q37.mp m.2 with ⟨r, hr⟩
      refine q37.mpr ⟨r, ?_⟩
      change r * (aT * bT) = m.1 * bT
      rw [← mul_assoc, hr]
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      have q145 : aT ∈ permModule T := Submodule.subset_span (Set.mem_singleton aT)
      exact Submodule.mem_map.mpr ⟨q39 T ⟨aT, q145⟩, LinearMap.mem_range_self (q39 T) _, rfl⟩
  · intro f
    have q146 : (f ⟨eR, q142⟩).1 ∈ signPermModule T := (f ⟨eR, q142⟩).2
    rcases q37.mp q146 with ⟨u, hu⟩
    have q147 : eR * (f ⟨eR, q142⟩).1 = (f ⟨eR, q142⟩).1 := by
      have h1 : eR • (⟨eR, q142⟩ : permModule T) = ⟨eR, q142⟩ := Subtype.ext q141
      have h2 := congrArg (fun m => (f m).1) h1
      rw [map_smul] at h2
      exact h2
    obtain ⟨β, hβ⟩ := q21 T u
    have q148 : (f ⟨eR, q142⟩).1 = (q138⁻¹ * β) • cT := by
      calc (f ⟨eR, q142⟩).1 = eR * (f ⟨eR, q142⟩).1 := q147.symm
        _ = (q138⁻¹ • aT) * (u * bT) := by rw [← hu]
        _ = q138⁻¹ • (aT * u * bT) := by simp only [smul_mul_assoc, mul_assoc]
        _ = (q138⁻¹ * β) • cT := by rw [hβ, smul_smul]
    refine ⟨β, ?_⟩
    ext1 m
    apply Subtype.ext
    have hm : m = m.1 • (⟨eR, q142⟩ : permModule T) := Subtype.ext (q143 m).symm
    conv_lhs => rw [hm]
    rw [map_smul]
    change m.1 * (f ⟨eR, q142⟩).1 = β • (m.1 * bT)
    rw [q148, mul_smul_comm, show m.1 * cT = (m.1 * aT) * bT by simp only [cT, mul_assoc]]
    have q149 : m.1 * aT = q138 • m.1 := by
      have h1 := congrArg (q138 • ·) (q143 m)
      simpa only [eR, mul_smul_comm, smul_smul, mul_inv_cancel₀ q140, one_smul] using h1
    rw [q149, smul_mul_assoc, smul_smul]
    congr 1
    field_simp [q140]

lemma main_for_tableau {n : ℕ} (T : YoungTableau n) :
    IsSimpleModule (A n) (spechtModule T) ∧
    Module.finrank ℚ (permModule T →ₗ[A n] signPermModule T) = 1 ∧
    (∃ Φ : permModule T →ₗ[A n] signPermModule T, Φ ≠ 0 ∧
      (LinearMap.range Φ).map (signPermModule T).subtype = spechtModule T) ∧
    Module.finrank ℚ (spechtModule T →ₗ[A n] permModule T) = 1 ∧
    (∃ (i : spechtModule T →ₗ[A n] permModule T) (p : permModule T →ₗ[A n] spechtModule T),
      p.comp i = LinearMap.id) ∧
    Module.finrank ℚ (spechtModule T →ₗ[A n] signPermModule T) = 1 ∧
    (∃ (j : spechtModule T →ₗ[A n] signPermModule T) (q : signPermModule T →ₗ[A n] spechtModule T),
      q.comp j = LinearMap.id) ∧
    (∀ (U : Type) [AddCommGroup U] [Module (A n) U] [IsSimpleModule (A n) U],
      ((∃ f : U →ₗ[A n] permModule T, f ≠ 0) ∧ (∃ g : U →ₗ[A n] signPermModule T, g ≠ 0)) ↔
        Nonempty (U ≃ₗ[A n] spechtModule T)) := by
  obtain ⟨κ, hκ, q96⟩ := q22 T
  have q150 : IsSimpleModule (A n) (spechtModule T) := q38 T hκ q96
  let aT : A n := rowSymm T
  let bT : A n := colAntiSymm T
  let cT : A n := aT * bT
  let eT : A n := κ⁻¹ • cT
  have q115 : eT * eT = eT := by
    simp only [eT, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (κ⁻¹ * κ⁻¹) • (cT * cT) = κ⁻¹ • cT
    rw [q96, smul_smul]
    congr 1
    field_simp [hκ]
  have q116 : eT ≠ 0 := by
    intro h0
    have : cT = 0 := by
      have := congrArg (κ • ·) h0
      rw [smul_zero, show κ • eT = (κ * κ⁻¹) • cT by simp [eT, smul_smul],
        mul_inv_cancel₀ hκ, one_smul] at this
      exact this
    exact q17 T this
  have q117 : eT ∈ spechtModule T := by
    refine q37.mpr ⟨κ⁻¹ • (1 : A n), ?_⟩
    change (κ⁻¹ • (1 : A n)) * cT = eT
    simp [eT]
  have q118 : spechtModule T = Submodule.span (A n) {eT} := by
    apply le_antisymm
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      refine q37.mpr ⟨κ • (1 : A n), ?_⟩
      change (κ • (1 : A n)) * (κ⁻¹ • cT) = cT
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact q117
  have q119 : ∀ s : spechtModule T, s.1 * eT = s.1 := by
    intro s
    have hs : s.1 ∈ Submodule.span (A n) {eT} := q118 ▸ s.2
    rcases q37.mp hs with ⟨r, hr⟩
    rw [← hr, mul_assoc, q115]
  let Φ : permModule T →ₗ[A n] signPermModule T := q39 T
  obtain ⟨hPhi_ne, hPhi_range, hHom_MN_span⟩ := q40 T
  have q151 : Module.finrank ℚ (permModule T →ₗ[A n] signPermModule T) = 1 :=
    q36 hPhi_ne hHom_MN_span
  have q152 : spechtModule T ≤ signPermModule T := by
    rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
    exact q37.mpr ⟨aT, rfl⟩
  let j : spechtModule T →ₗ[A n] signPermModule T := Submodule.inclusion q152
  have q153 : j ≠ 0 := by
    intro h0
    exact q116 (congrArg (fun f : spechtModule T →ₗ[A n] signPermModule T => (f ⟨eT, q117⟩).1) h0)
  let q : signPermModule T →ₗ[A n] spechtModule T :=
    { toFun := fun y => ⟨y.1 * eT, q118.symm ▸ q37.mpr ⟨y.1, rfl⟩⟩
      map_add' := fun y₁ y₂ => Subtype.ext (add_mul y₁.1 y₂.1 eT)
      map_smul' := fun r y => Subtype.ext (mul_assoc r y.1 eT) }
  have q154 : q.comp j = LinearMap.id := by
    ext1 s
    exact Subtype.ext (q119 s)
  let i : spechtModule T →ₗ[A n] permModule T :=
    { toFun := fun s => ⟨s.1 * aT, q37.mpr ⟨s.1, rfl⟩⟩
      map_add' := fun s₁ s₂ => Subtype.ext (add_mul s₁.1 s₂.1 aT)
      map_smul' := fun r s => Subtype.ext (mul_assoc r s.1 aT) }
  have q155 : i ≠ 0 := by
    intro h0
    have h2 : eT * aT = 0 :=
      congrArg (fun f : spechtModule T →ₗ[A n] permModule T => (f ⟨eT, q117⟩).1) h0
    have h3 : (eT * aT) * bT = 0 := by rw [h2, zero_mul]
    rw [mul_assoc] at h3
    have h4 : eT * cT = κ • eT := by
      calc eT * cT = eT * (κ • eT) := by simp [eT, smul_smul, mul_inv_cancel₀ hκ]
        _ = κ • (eT * eT) := mul_smul_comm _ _ _
        _ = κ • eT := by rw [q115]
    rw [h4] at h3
    exact q116 ((smul_eq_zero.mp h3).resolve_left hκ)
  have q83 : ∀ m : permModule T, κ⁻¹ • (m.1 * bT) ∈ spechtModule T := by
    intro m
    rcases q37.mp m.2 with ⟨r, hr⟩
    refine q37.mpr ⟨κ⁻¹ • r, ?_⟩
    change (κ⁻¹ • r) * (aT * bT) = κ⁻¹ • (m.1 * bT)
    rw [smul_mul_assoc, ← mul_assoc, hr]
  let p : permModule T →ₗ[A n] spechtModule T :=
    { toFun := fun m => ⟨κ⁻¹ • (m.1 * bT), q83 m⟩
      map_add' := fun m₁ m₂ => Subtype.ext (by simp [add_mul, smul_add])
      map_smul' := fun r m => Subtype.ext (by simp [mul_assoc]) }
  have q156 : p.comp i = LinearMap.id := by
    ext1 s
    apply Subtype.ext
    change κ⁻¹ • ((s.1 * aT) * bT) = s.1
    rw [mul_assoc, ← mul_smul_comm]
    exact q119 s
  have q157 : j.comp p = κ⁻¹ • Φ := by
    ext1 m
    rfl
  have q158 : ∀ g : spechtModule T →ₗ[A n] signPermModule T, ∃ α : ℚ, g = α • j := by
    intro g
    obtain ⟨β, hβ⟩ := hHom_MN_span (g.comp p)
    refine ⟨κ * β, ?_⟩
    ext1 s
    have h1 := LinearMap.congr_fun hβ (i s)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
    have q159 : p (i s) = s := LinearMap.congr_fun q156 s
    rw [q159] at h1
    have q160 : Φ (i s) = κ • j s := by
      apply Subtype.ext
      change (s.1 * aT) * bT = κ • s.1
      have q161 : s.1 * cT = κ • s.1 := by
        have h2 := congrArg (κ • ·) (q119 s)
        simpa [eT, mul_smul_comm, smul_smul, mul_inv_cancel₀ hκ] using h2
      rw [mul_assoc]
      exact q161
    rw [h1, q160, smul_smul, mul_comm]
    rfl
  have q162 : Module.finrank ℚ (spechtModule T →ₗ[A n] signPermModule T) = 1 :=
    q36 q153 q158
  have q163 : ∀ h : spechtModule T →ₗ[A n] spechtModule T, ∃ α : ℚ, h = α • LinearMap.id := by
    intro h
    obtain ⟨α, hα⟩ := q158 (j.comp h)
    refine ⟨α, ?_⟩
    ext1 s
    apply Subtype.ext
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hα s)
    exact h1
  have q164 : ∀ f : spechtModule T →ₗ[A n] permModule T, ∃ α : ℚ, f = α • i := by
    intro f
    obtain ⟨α, hα⟩ := q163 (p.comp f)
    refine ⟨α, ?_⟩
    let g : spechtModule T →ₗ[A n] permModule T := f - α • i
    have q165 : p.comp g = 0 := by
      ext1 s
      simp only [g, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
        LinearMap.zero_apply]
      have h1 := LinearMap.congr_fun hα s
      have h2 := LinearMap.congr_fun q156 s
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
      rw [LinearMap.map_smul_of_tower, h1, h2, sub_self]
    have q166 : g = 0 := by
      by_contra hgnz
      have q167 : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker g) with hbot | htop
        · exact hbot
        · exfalso; apply hgnz; ext1 s
          have : s ∈ LinearMap.ker g := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      let W : Submodule (A n) (permModule T) := LinearMap.range g
      obtain ⟨W', hcompl⟩ := q34 (permModule T) W
      obtain ⟨π, hπ⟩ := q35 hcompl
      let eg : spechtModule T ≃ₗ[A n] W := LinearEquiv.ofInjective g q167
      let ψ : permModule T →ₗ[A n] signPermModule T := j.comp (eg.symm.toLinearMap.comp π)
      obtain ⟨β, hβ⟩ := hHom_MN_span ψ
      have h1 := LinearMap.congr_fun hβ (g ⟨eT, q117⟩)
      have h2 : π (g ⟨eT, q117⟩) = eg ⟨eT, q117⟩ :=
        hπ ⟨g ⟨eT, q117⟩, LinearMap.mem_range_self g _⟩
      have q168 : q39 T (g ⟨eT, q117⟩) = 0 := by
        have q169 := LinearMap.congr_fun q165 ⟨eT, q117⟩
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at q169
        have q170 := LinearMap.congr_fun q157 (g ⟨eT, q117⟩)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, q169, map_zero] at q170
        exact (smul_eq_zero.mp q170.symm).resolve_left (inv_ne_zero hκ)
      simp only [ψ, LinearMap.comp_apply, h2, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.smul_apply, q168, smul_zero] at h1
      exact q116 (congrArg Subtype.val h1)
    exact sub_eq_zero.mp q166
  have q171 : Module.finrank ℚ (spechtModule T →ₗ[A n] permModule T) = 1 :=
    q36 q155 q164
  have q172 : ∀ (U : Type) [AddCommGroup U] [Module (A n) U] [IsSimpleModule (A n) U],
      ((∃ f : U →ₗ[A n] permModule T, f ≠ 0) ∧ (∃ g : U →ₗ[A n] signPermModule T, g ≠ 0)) ↔
        Nonempty (U ≃ₗ[A n] spechtModule T) := by
    intro U _ _ _
    constructor
    · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
      have q173 : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker f) with hbot | htop
        · exact hbot
        · exfalso; apply hf; ext1 u
          have : u ∈ LinearMap.ker f := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      have q167 : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker g) with hbot | htop
        · exact hbot
        · exfalso; apply hg; ext1 u
          have : u ∈ LinearMap.ker g := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      let W : Submodule (A n) (permModule T) := LinearMap.range f
      obtain ⟨W', hcompl⟩ := q34 (permModule T) W
      obtain ⟨π, hπ⟩ := q35 hcompl
      let ef : U ≃ₗ[A n] W := LinearEquiv.ofInjective f q173
      let ψ : permModule T →ₗ[A n] signPermModule T := g.comp (ef.symm.toLinearMap.comp π)
      have q174 : ∃ u₀ : U, u₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (LinearMap.ext fun u => by rw [hall u, map_zero]; rfl)
      obtain ⟨u₀, hu₀⟩ := q174
      have q175 : ψ (f u₀) = g u₀ := by
        have h1 : π (f u₀) = ef u₀ := hπ ⟨f u₀, LinearMap.mem_range_self f u₀⟩
        simp [ψ, h1]
      obtain ⟨β, hβ⟩ := hHom_MN_span ψ
      have q176 : q.comp g ≠ 0 := by
        intro h0
        have h1 := LinearMap.congr_fun h0 u₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
        have h2 : g u₀ ∈ LinearMap.range Φ := by
          rw [← q175, hβ, LinearMap.smul_apply]
          have q177 : β • q39 T (f u₀) = (β • (1 : A n)) • Φ (f u₀) := by
            change β • Φ (f u₀) = (β • (1 : A n)) • Φ (f u₀)
            rw [smul_assoc, one_smul]
          rw [q177]
          exact Submodule.smul_mem _ (β • (1 : A n)) (LinearMap.mem_range_self Φ (f u₀))
        rcases LinearMap.mem_range.mp h2 with ⟨m, hm⟩
        have q178 : Φ m = κ • j (p m) := by
          have := LinearMap.congr_fun q157 m
          simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
          have h3 := congrArg (κ • ·) this
          simpa [smul_smul, mul_inv_cancel₀ hκ] using h3.symm
        rw [← hm, q178, LinearMap.map_smul_of_tower] at h1
        have q179 := LinearMap.congr_fun q154 (p m)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at q179
        rw [q179] at h1
        have q180 : p m = 0 := (smul_eq_zero.mp h1).resolve_left hκ
        rw [q180, map_zero, smul_zero] at q178
        rw [q178] at hm
        exact hu₀ (q167 (by rw [← hm, map_zero]))
      have q181 : Function.Injective (q.comp g) := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker (q.comp g)) with hbot | htop
        · exact hbot
        · exfalso; apply q176; ext1 u
          have : u ∈ LinearMap.ker (q.comp g) := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      have q182 : Function.Surjective (q.comp g) := by
        rw [← LinearMap.range_eq_top]
        rcases eq_bot_or_eq_top (LinearMap.range (q.comp g)) with hbot | htop
        · exfalso; apply q176; ext1 u
          have q66 : (q.comp g) u ∈ (⊥ : Submodule (A n) (spechtModule T)) := by
            rw [← hbot]; exact LinearMap.mem_range_self _ u
          rw [Submodule.mem_bot] at q66
          exact q66
        · exact htop
      exact ⟨LinearEquiv.ofBijective (q.comp g) ⟨q181, q182⟩⟩
    · rintro ⟨e⟩
      refine ⟨⟨i.comp e.toLinearMap, ?_⟩, ⟨j.comp e.toLinearMap, ?_⟩⟩
      · intro h0
        apply q155
        ext1 s
        have := LinearMap.congr_fun h0 (e.symm s)
        simpa using this
      · intro h0
        apply q153
        ext1 s
        have := LinearMap.congr_fun h0 (e.symm s)
        simpa using this
  exact ⟨q150, q151, ⟨Φ, hPhi_ne, hPhi_range⟩, q171, ⟨i, p, q156⟩,
    q162, ⟨j, q, q154⟩, q172⟩

end OMA.P_mo_194075

theorem OMA.solution : type_of% @OMA.S_mo_194075.main :=
  fun _n T => OMA.P_mo_194075.main_for_tableau T
