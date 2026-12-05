import OMAStatements.S_oeis_a035312

/-!
# Collisions in the first positive column of a Zorach trial row

For a trial start m after row r, the first two entries are m and m + T r 0.
The latter values are distinct as r varies. Weighting them by the reciprocal
of two raised to the base-eight logarithm (rounded down) gives a uniform
bound on collisions with all old columns from 6d onward. The bound is
12 / 2^d times the total weight of the first entries of the old rows.

The two remaining estimates concern one fixed old column at a time and
the later trial positions k ≥ 2. Together they imply coverage.

Credit: @UlteriorAI. Alex Zorach posed the coverage question (OEIS A035312).
The counting argument for the cubic start bound is adapted from
@connoranderson's reduction of A035313, lefttosolve2/open-math-agents PR 34423.
The A035312 statement is due to @Dugongue.
-/

open scoped Classical

namespace ZorachWeight
open OMA.S_oeis_a035312 Filter Finset
variable {T : ℕ → ℕ → ℕ}

private theorem row_add (h : IsZorach T) {r k : ℕ} (hk : k ≤ r) :
    T (r+1) (k+1) = T (r+1) k + T r k := by
  have hr := (h (r+1)).2.2
  rw [hr (k+1) (by omega), rowFrom, ← hr k (by omega)]
  rfl

private theorem entry_ge_start (h : IsZorach T) (r k : ℕ) (hk : k ≤ r) :
    T r 0 ≤ T r k := by
  rw [(h r).2.2 k hk]
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).trans (Nat.le_add_right _ _)

private theorem start_injective (h : IsZorach T) :
    Function.Injective (fun n => T n 0) := by
  have diff {i n : ℕ} (hi : i < n) : T n 0 ≠ T i 0 :=
    (h n).1.2 0 (by omega) i hi 0 (by omega)
  intro i n he
  rcases lt_trichotomy i n with hlo | rfl | hhi
  · exact ((diff hlo) he.symm).elim
  · rfl
  · exact ((diff hhi) he).elim

private theorem translate (T : ℕ → ℕ → ℕ) (r x k : ℕ) :
    rowFrom T r x k = x + rowFrom T r 0 k := by
  induction k with
  | zero => simp [rowFrom]
  | succ k ih => simp only [rowFrom, ih, Nat.add_assoc]

/-- The counting bound for row starts from the A035313 reduction, in the
indexing and admissibility predicate of A035312. -/
theorem cubic_start (h : IsZorach T) (r : ℕ) : T r 0 ≤ (r+2)^3 := by
  classical
  let positions := range (r+1) ×ˢ (range r ×ˢ range r)
  let bad := positions.image (fun p : ℕ × ℕ × ℕ =>
    T p.2.1 p.2.2 - rowFrom T r 0 p.1)
  let B := (r+2)^3
  have count : bad.card < B := by
    have size := card_image_le (s:=positions) (f:=fun p : ℕ × ℕ × ℕ =>
      T p.2.1 p.2.2 - rowFrom T r 0 p.1)
    change bad.card ≤ positions.card at size
    simp only [positions, card_product, card_range] at size
    dsimp [B]
    nlinarith
  obtain ⟨x,hx,free⟩ : ∃ x ∈ Icc 1 B, x ∉ bad := by
    by_contra! cover
    have le := card_le_card (show Icc 1 B ⊆ bad from cover)
    rw [Nat.card_Icc] at le
    omega
  obtain ⟨hxpos,hxB⟩ := mem_Icc.mp hx
  have admissible : Admissible T r x := by
    refine ⟨hxpos, ?_⟩
    intro k hk i hi j hj hit
    apply free
    apply mem_image.mpr
    refine ⟨(k,i,j), ?_, ?_⟩
    · simp only [positions, mem_product, mem_range]
      omega
    · rw [translate] at hit
      dsimp
      omega
  by_contra! large
  exact (h r).2.1 x (by omega) admissible

private theorem column_double (h : IsZorach T) {r j : ℕ} (hj : j+1 ≤ r) :
    T r j * 2 ≤ T (r+1) (j+2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [row_add h (show j+1 ≤ s+1 by omega), row_add h (show j ≤ s+1 by omega),
    row_add h (show j ≤ s by omega)]
  change T (s+1) j * 2 ≤ _
  omega

private theorem column_eight (h : IsZorach T) {s j : ℕ} (hj : j+6 ≤ s+3) :
    T s j * 8 ≤ T (s+3) (j+6) := by
  have h1 := column_double h (r:=s) (j:=j) (by omega)
  have h2 : T (s+1) (j+2) * 2 ≤ T (s+2) (j+4) := column_double h (r:=s+1) (j:=j+2) (by omega)
  have h3 : T (s+2) (j+4) * 2 ≤ T (s+3) (j+6) := column_double h (r:=s+2) (j:=j+4) (by omega)
  omega

private theorem weight_nonneg (x : ℕ) : 0 ≤ ((2 : ℝ)^Nat.log 8 x)⁻¹ := by positivity

private theorem weight_anti : Antitone (fun x : ℕ => ((2 : ℝ)^Nat.log 8 x)⁻¹) := by
  intro x y hxy
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.log_monotone hxy)

private theorem weight_eight {x : ℕ} (hx : x ≠ 0) :
    ((2 : ℝ) ^ Nat.log 8 (x*8))⁻¹ = ((2 : ℝ)^Nat.log 8 x)⁻¹ / 2 := by
  simp [Nat.log_mul_base (by decide : 1 < 8) hx, pow_succ, div_eq_mul_inv, mul_comm]

/-- Every six columns halve the total weight. The first-column mass
diverges since the greedy starts have a cubic upper bound. -/
theorem column_estimates (h : IsZorach T) :
    let weight (x : ℕ) : ℝ := ((2 : ℝ)^Nat.log 8 x)⁻¹
    let cell (U : ℕ → ℕ → ℕ) (s j : ℕ) : ℝ := if j ≤ s then weight (U s j) else 0
    let columnMass (U : ℕ → ℕ → ℕ) (L j : ℕ) := ∑ s ∈ range L, cell U s j
    (∀ L K d : ℕ, ∑ j ∈ range K, columnMass T L (6*d+j) ≤ (12/2^d)*columnMass T L 0) ∧
    Tendsto (fun L => columnMass T L 0) atTop atTop := by
  intro weight cell columnMass
  have cell_nonneg (T : ℕ → ℕ → ℕ) (s j : ℕ) : 0 ≤ cell T s j := by
    unfold cell
    split
    · exact weight_nonneg _
    · exact le_rfl

  have mass_nonneg (T : ℕ → ℕ → ℕ) (L j : ℕ) : 0 ≤ columnMass T L j :=
    sum_nonneg (fun s _ => cell_nonneg T s j)

  have cell_zero (T : ℕ → ℕ → ℕ) (s : ℕ) : cell T s 0 = weight (T s 0) := by
    simp [cell]

  have mass_le_start (L j : ℕ) :
      columnMass T L j ≤ columnMass T L 0 := by
    apply sum_le_sum
    intro s _
    rw [cell_zero]
    by_cases hj : j ≤ s
    · simpa [cell, hj] using weight_anti (entry_ge_start h s j hj)
    · simp only [cell, if_neg hj]
      exact weight_nonneg _

  have shifted_cell (s j : ℕ) :
      cell T (s+3) (j+6) ≤ cell T s j / 2 := by
    by_cases hj : j+6 ≤ s+3
    · have hjs : j ≤ s := by omega
      have pos := (h s).1.1.trans (entry_ge_start h s j hjs)
      simp only [cell, if_pos hj, if_pos hjs]
      rw [← weight_eight (by omega : T s j ≠ 0)]
      exact weight_anti (column_eight h hj)
    · calc
        _ = 0 := by simp [cell,hj]
        _ ≤ _ := div_nonneg (cell_nonneg T s j) (by norm_num)

  have mass_six (L j : ℕ) :
      columnMass T L (j+6) ≤ columnMass T L j / 2 := by
    have extend : columnMass T L (j+6) ≤ columnMass T (L+3) (j+6) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun s _ _ => cell_nonneg T _ _)
    calc
      columnMass T L (j+6) ≤ columnMass T (3+L) (j+6) := by simpa [Nat.add_comm] using extend
      _ = ∑ s ∈ range L, cell T (s+3) (j+6) := by
        simp only [columnMass, sum_range_add]
        have zero : ∑ s ∈ range 3, cell T s (j+6) = 0 := by
          apply sum_eq_zero
          intro s hs
          have := mem_range.mp hs
          simp [cell, show ¬ j+6 ≤ s by omega]
        simp [zero, Nat.add_comm]
      _ ≤ ∑ s ∈ range L, cell T s j / 2 := sum_le_sum (fun s _ => shifted_cell s j)
      _ = columnMass T L j / 2 := by simp [columnMass, sum_div]

  have total_mass (L K : ℕ) :
      ∑ j ∈ range K, columnMass T L j ≤ 12 * columnMass T L 0 := by
    let C := columnMass T L
    have extend : ∑ j ∈ range K, C j ≤ ∑ j ∈ range (6+K), C j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => mass_nonneg T _ _)
    have initial : ∑ j ∈ range 6, C j ≤ 6 * C 0 := by
      calc
        _ ≤ ∑ _j ∈ range 6, C 0 := sum_le_sum (fun j _ => mass_le_start L j)
        _ = _ := by simp
    have tail : ∑ j ∈ range K, C (6+j) ≤ (∑ j ∈ range K, C j) / 2 := by
      rw [sum_div]
      exact sum_le_sum (fun j _ => by simpa only [Nat.add_comm 6 j] using mass_six L j)
    rw [sum_range_add] at extend
    change ∑ j ∈ range K, C j ≤ 12 * C 0
    linarith


  have column_tail (L K d : ℕ) :
      ∑ j ∈ range K, columnMass T L (6*d+j) ≤ (12 / 2^d) * columnMass T L 0 := by
    have point (j e : ℕ) : columnMass T L (6*e+j) ≤ columnMass T L j / 2^e := by
      induction e with
      | zero => simp
      | succ e ih =>
        rw [show 6*(e+1)+j = (6*e+j)+6 by omega, pow_succ, ← div_div]
        exact (mass_six L (6*e+j)).trans (by linarith)
    have le := sum_le_sum (s:=range K) (fun j _ => point j d)
    rw [← sum_div] at le
    calc
      _ ≤ (∑ j ∈ range K, columnMass T L j) / 2^d := le
      _ ≤ (12 * columnMass T L 0) / 2^d :=
        div_le_div_of_nonneg_right (total_mass L K) (by positivity)
      _ = _ := by ring

  have harmonic_lower (n : ℕ) :
      ((n:ℝ)+2)⁻¹ ≤ weight (T n 0) := by
    have pos := (h n).1.1
    have small := Nat.pow_log_le_self 8 (show T n 0 ≠ 0 by omega)
    have eq (d : ℕ) : (2^d : ℕ)^3 = 8^d := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    have hc : (2^Nat.log 8 (T n 0) : ℕ)^3 ≤ (n+2)^3 := by
      rw [eq]
      exact small.trans (cubic_start h n)
    have hp : (2:ℕ)^Nat.log 8 (T n 0) ≤ n+2 := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hc
    apply inv_anti₀ (by positivity)
    exact_mod_cast hp

  have mass_diverges :
      Tendsto (fun L => columnMass T L 0) atTop atTop := by
    have harm : Tendsto (fun L : ℕ => ∑ n ∈ range L, ((n:ℝ)+2)⁻¹) atTop atTop := by
      rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)]
      have shift := mt (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)⁻¹) 2).1
        Real.not_summable_natCast_inv
      simpa only [Nat.cast_add, Nat.cast_ofNat] using shift
    apply tendsto_atTop_mono _ harm
    intro L
    exact sum_le_sum (fun n _ => by simpa only [cell_zero] using harmonic_lower n)
  exact ⟨column_tail, mass_diverges⟩

/-- The weight of stages in a union is bounded by the sum of the two weights. -/
private theorem sum_cover (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) (L : ℕ) {P Q R : ℕ → Prop}
    (cover : ∀ r, P r → Q r ∨ R r) :
    (∑ r ∈ (range L).filter P, w r) ≤
      (∑ r ∈ (range L).filter Q, w r) + ∑ r ∈ (range L).filter R, w r := by
  classical
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro r _
  have nonneg := hw r
  by_cases hp : P r
  · rcases cover r hp with hq | hr
    · simp only [if_pos hp, if_pos hq]
      split <;> linarith
    · simp only [if_pos hp, if_pos hr]
      split <;> linarith
  · simp only [if_neg hp]
    split <;> split <;> linarith

private theorem prefix_mass_le (w b : ℕ → ℝ) (hb : ∀ r, 0 ≤ b r) (hw : ∀ r, w r ≤ b r)
    (L N : ℕ) (P : ℕ → Prop) (bounded : ∀ r, P r → r < N) :
    (∑ r ∈ (range L).filter P, w r) ≤ ∑ r ∈ range N, b r := by
  calc
    _ ≤ ∑ r ∈ (range L).filter P, b r := sum_le_sum (fun r _ => hw r)
    _ ≤ ∑ r ∈ range N, b r := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        exact mem_range.mpr (bounded r (mem_filter.mp hr).2)
      · exact fun r _ _ => hb r

/-- Distinct translated starts charge distinct earlier cells. In particular,
at arbitrarily late stages the first trial entry avoids all old columns ≥ 30. -/
theorem first_trial_estimates (h : IsZorach T) (m : ℕ) :
    let weight (x : ℕ) : ℝ := ((2 : ℝ)^Nat.log 8 x)⁻¹
    let trialMass (U : ℕ → ℕ → ℕ) (a L : ℕ) (P : ℕ → Prop) :=
      ∑ r ∈ (range L).filter P, weight (a+U r 0)
    let FarHit (U : ℕ → ℕ → ℕ) (a J r : ℕ) : Prop :=
      ∃ p : ℕ × ℕ, p.2 ≤ r ∧ J+p.1 ≤ p.2 ∧ U p.2 (J+p.1) = a+U r 0
    (∀ L d : ℕ, trialMass T m L (FarHit T m (6*d)) ≤
      (12/2^d) * ∑ r ∈ range L, weight (T r 0)) ∧
    (∀ N : ℕ, ∃ r ≥ N, ¬ FarHit T m 30 r) := by
  intro weight trialMass FarHit
  let cell (U : ℕ → ℕ → ℕ) (s j : ℕ) : ℝ := if j ≤ s then weight (U s j) else 0
  let columnMass (U : ℕ → ℕ → ℕ) (L j : ℕ) := ∑ s ∈ range L, cell U s j
  have estimates : (∀ L K d : ℕ, ∑ j ∈ range K, columnMass T L (6*d+j) ≤
      (12/2^d)*columnMass T L 0) ∧ Tendsto (fun L => columnMass T L 0) atTop atTop :=
    column_estimates h
  obtain ⟨column_tail,mass_diverges⟩ := estimates
  have cell_nonneg (T : ℕ → ℕ → ℕ) (s j : ℕ) : 0 ≤ cell T s j := by
    unfold cell
    split
    · exact weight_nonneg _
    · exact le_rfl

  have mass_nonneg (T : ℕ → ℕ → ℕ) (L j : ℕ) : 0 ≤ columnMass T L j :=
    sum_nonneg (fun s _ => cell_nonneg T s j)

  have cell_zero (T : ℕ → ℕ → ℕ) (s : ℕ) : cell T s 0 = weight (T s 0) := by
    simp [cell]
  have far_trial_mass (m L d : ℕ) :
      trialMass T m L (FarHit T m (6*d)) ≤ (12/2^d) * columnMass T L 0 := by
    classical
    let J := 6*d
    let A := (range L).filter (FarHit T m J)
    let f (r : ℕ) : ℕ × ℕ :=
      if e : FarHit T m J r then Classical.choose e else (0,0)
    have spec (r : ℕ) (hr : r ∈ A) :
        (f r).2 ≤ r ∧ J+(f r).1 ≤ (f r).2 ∧ T (f r).2 (J+(f r).1) = m+T r 0 := by
      have hit := (mem_filter.mp hr).2
      simpa only [f, dif_pos hit] using Classical.choose_spec hit
    let value (p : ℕ × ℕ) := cell T p.2 (J+p.1)
    have changeWeight (r : ℕ) (hr : r ∈ A) : weight (m + T r 0) = value (f r) := by
      obtain ⟨_,valid,hit⟩ := spec r hr
      simp [value,cell,valid,hit]
    have inj : Set.InjOn f (A : Set ℕ) := by
      intro r hr s hs eq
      have left := (spec r hr).2.2
      rw [eq] at left
      exact start_injective h (Nat.add_left_cancel (left.symm.trans (spec s hs).2.2))
    have subset : A.image f ⊆ (range L ×ˢ range L) := by
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      have rsmall := mem_range.mp (mem_filter.mp hr).1
      obtain ⟨old,valid,_⟩ := spec r hr
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    calc
      trialMass T m L (FarHit T m (6*d)) = ∑ r ∈ A, value (f r) := sum_congr rfl changeWeight
      _ = ∑ p ∈ A.image f, value p := (sum_image inj).symm
      _ ≤ ∑ p ∈ range L ×ˢ range L, value p :=
        sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => cell_nonneg T _ _)
      _ = ∑ j ∈ range L, columnMass T L (6*d+j) := by rw [sum_product]
      _ ≤ _ := column_tail L L d
  have total_trial_lower (m : ℕ) :
      ∃ C : ℝ, ∀ L, columnMass T L 0 / 2 ≤ C + trialMass T m L (fun _ => True) := by
    classical
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((start_injective h).nat_tendsto_atTop.eventually_ge_atTop m)
    refine ⟨columnMass T N 0, ?_⟩
    intro L
    have point (r : ℕ) : cell T r 0 / 2 ≤
        (if r < N then cell T r 0 else 0) + weight (m + T r 0) := by
      rw [cell_zero]
      by_cases hr : r < N
      · simp only [if_pos hr]
        linarith [weight_nonneg (T r 0), weight_nonneg (m+T r 0)]
      · have big := hN r (by omega)
        have pos := (h r).1.1
        simp only [if_neg hr, zero_add]
        rw [← weight_eight (by omega : T r 0 ≠ 0)]
        exact weight_anti (by omega)
    have initial : (∑ r ∈ range L, if r < N then cell T r 0 else 0) ≤ columnMass T N 0 := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        exact mem_range.mpr (mem_filter.mp hr).2
      · exact fun r _ _ => cell_nonneg T _ _
    have le := sum_le_sum (s:=range L) (fun r _ => point r)
    rw [← sum_div, sum_add_distrib] at le
    simpa [trialMass, columnMass] using
      le.trans (add_le_add initial (le_refl (∑ r ∈ range L, weight (m + T r 0))))
  constructor
  · intro L d
    simpa only [columnMass, cell, Nat.zero_le, if_true] using far_trial_mass m L d
  · intro N
    by_contra! always
    obtain ⟨B,hB⟩ := total_trial_lower m
    obtain ⟨L,_,large⟩ := exists_lt_of_tendsto_atTop mass_diverges 0
      (8 * (B+columnMass T N 0))
    have cover : trialMass T m L (fun _ => True) ≤
        trialMass T m L (fun r => r<N) + trialMass T m L (FarHit T m 30) :=
      sum_cover (fun r => weight (m+T r 0)) (fun r => weight_nonneg _) L
        (fun r _ => by
          by_cases early : r < N
          · exact Or.inl early
          · exact Or.inr (always r (by omega)))
    have initial : trialMass T m L (fun r => r<N) ≤ columnMass T N 0 := by
      simpa only [columnMass, cell, Nat.zero_le, if_true] using
        prefix_mass_le (fun r => weight (m+T r 0)) (fun r => weight (T r 0))
          (fun r => weight_nonneg _) (fun r => weight_anti (by omega)) L N (fun r => r<N) (fun _ e => e)
    have far := far_trial_mass m L 5
    norm_num at far
    linarith [hB L]

end ZorachWeight

namespace OMA.R_oeis_a035312_R1
open OMA.S_oeis_a035312 ZorachWeight Finset Filter

/-- For each fixed old column j, first-trial collisions occurring before m
is represented have zero upper weighted density relative to the row starts. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 0 < m → ∀ j : ℕ,
  let w (x : ℕ) : ℝ := ((2 : ℝ)^Nat.log 8 x)⁻¹
  let mass (L : ℕ) (P : ℕ → Prop) := ∑ r ∈ (range L).filter P, w (m + T r 0)
  let seen (r : ℕ) : Prop := ∃ s ≤ r, ∃ k ≤ s, T s k = m
  let hit (r : ℕ) : Prop := ¬ seen r ∧ ∃ s ≤ r, j ≤ s ∧ T s j = m + T r 0
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L : ℕ,
    mass L hit ≤ ε * (∑ r ∈ range L, w (T r 0)) + C

/-- For each trial, the stages with clear trial columns k ≥ 2 (including
stages after representation) have positive upper weighted density. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 0 < m →
  let w (x : ℕ) : ℝ := ((2 : ℝ)^Nat.log 8 x)⁻¹
  let mass (L : ℕ) (P : ℕ → Prop) := ∑ r ∈ (range L).filter P, w (m + T r 0)
  let clear (r : ℕ) : Prop := (∃ s ≤ r, ∃ j ≤ s, T s j = m) ∨
    ∀ k, 2 ≤ k → k ≤ r+1 → ∀ s ≤ r, ∀ j ≤ s, rowFrom T (r+1) m k ≠ T s j
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ L ≥ N,
    δ * (∑ r ∈ range L, w (T r 0)) ≤ mass L clear

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035312.main := by
  classical
  intro near deep T h m hm
  by_contra! missing
  let w (x : ℕ) : ℝ := ((2 : ℝ)^Nat.log 8 x)⁻¹
  let S (L : ℕ) := ∑ r ∈ range L, w (T r 0)
  let W (L : ℕ) (P : ℕ → Prop) := ∑ r ∈ (range L).filter P, w (m+T r 0)
  let seen (r : ℕ) : Prop := ∃ s ≤ r, ∃ j ≤ s, T s j = m
  let hit (j r : ℕ) : Prop := ¬ seen r ∧ ∃ s ≤ r, j ≤ s ∧ T s j = m+T r 0
  let low (J r : ℕ) : Prop := ∃ j < J, hit j r
  let far (J r : ℕ) : Prop := ∃ p : ℕ × ℕ, p.2 ≤ r ∧ J+p.1 ≤ p.2 ∧
    T p.2 (J+p.1) = m+T r 0
  let clear (r : ℕ) : Prop := seen r ∨
    ∀ k, 2 ≤ k → k ≤ r+1 → ∀ s ≤ r, ∀ j ≤ s, rowFrom T (r+1) m k ≠ T s j
  have absent (r : ℕ) : ¬ seen r := by
    rintro ⟨s,_,j,hj,eq⟩
    exact missing s j hj eq
  have cover (L : ℕ) {P Q R : ℕ → Prop} (by_union : ∀ r, P r → Q r ∨ R r) :
      W L P ≤ W L Q + W L R :=
    sum_cover _ (fun r => weight_nonneg (m+T r 0)) L by_union
  have nonneg (L : ℕ) : 0 ≤ S L := sum_nonneg (fun r _ => weight_nonneg _)
  have band (J : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L, W L (low J) ≤ ε*S L + C := by
    induction J with
    | zero =>
      intro ε pos
      refine ⟨0, ?_⟩
      intro L
      have empty (r : ℕ) : ¬ low 0 r := by rintro ⟨j,hj,_⟩; omega
      simp [W,empty,mul_nonneg pos.le (nonneg L)]
    | succ J ih =>
      intro ε pos
      obtain ⟨A,strip⟩ := ih (ε/2) (by positivity)
      obtain ⟨B,one⟩ := near T h m hm J (ε/2) (by positivity)
      change ∀ L, W L (hit J) ≤ ε/2*S L+B at one
      refine ⟨A+B, ?_⟩
      intro L
      have split (r : ℕ) (he : low (J+1) r) : low J r ∨ hit J r := by
        obtain ⟨j,hj,oneHit⟩ := he
        rcases (show j ≤ J by omega).lt_or_eq with lt | rfl
        · exact Or.inl ⟨j,lt,oneHit⟩
        · exact Or.inr oneHit
      linarith [cover L split, strip L, one L]
  obtain ⟨δ,hδ,opportunities⟩ := deep T h m hm
  change ∀ N : ℕ, ∃ L ≥ N, δ*S L ≤ W L clear at opportunities
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (48/δ) (show 1 < (2:ℝ) by norm_num)
  have tailSmall : (12:ℝ)/2^d ≤ δ/4 := by
    have prod := (div_lt_iff₀ hδ).mp hd
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [prod]
  obtain ⟨C,hC⟩ := band (6*d) (δ/4) (by positivity)
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((start_injective h).nat_tendsto_atTop.eventually_gt_atTop m)
  have divergence : Tendsto S atTop atTop := by
    simpa only [Nat.zero_le, if_true] using (column_estimates h).2
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (divergence.eventually_gt_atTop (2*(C+S X)/δ))
  obtain ⟨L,hL,there⟩ := opportunities N
  have partition (r : ℕ) (hc : clear r) : r < X ∨ (low (6*d) r ∨ far (6*d) r) := by
    by_cases early : r < X
    · exact Or.inl early
    right
    have bad := (h (r+1)).2.1 m (hX _ (by omega))
    unfold Admissible at bad
    push Not at bad
    obtain ⟨k,hk,s,hs,j,hj,eq⟩ := bad hm
    have hsr : s ≤ r := by omega
    have lt : k < 2 := by
      by_contra! large
      exact (hc.resolve_left (absent r)) k large hk s hsr j hj eq
    have ne : k ≠ 0 := by
      rintro rfl
      exact absent r ⟨s,hsr,j,hj,eq.symm⟩
    have one : k = 1 := by omega
    subst k
    have old : T s j = m+T r 0 := by simpa [rowFrom] using eq.symm
    by_cases hjd : j < 6*d
    · exact Or.inl ⟨j,hjd,absent r,s,hsr,hj,old⟩
    · refine Or.inr ⟨(j-6*d,s),hsr,?_,?_⟩ <;> dsimp
      · omega
      · rwa [show 6*d+(j-6*d) = j by omega]
  have split₁ := cover L partition
  have split₂ := cover L (fun r (p : low (6*d) r ∨ far (6*d) r) => p)
  have high : W L (far (6*d)) ≤ (12/2^d)*S L := (first_trial_estimates h m).1 L d
  have tail := high.trans (mul_le_mul_of_nonneg_right tailSmall (nonneg L))
  have initial : W L (fun r => r<X) ≤ S X :=
    prefix_mass_le (fun r => w (m+T r 0)) (fun r => w (T r 0))
      (fun r => weight_nonneg _) (fun r => weight_anti (by omega)) L X (fun r => r<X) (fun _ e => e)
  have large := (div_lt_iff₀ hδ).mp (hN L hL)
  linarith [hC L]

end OMA.R_oeis_a035312_R1
