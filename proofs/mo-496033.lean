import OMAStatements.S_mo_496033

/-!
# Proof of MathOverflow 496033

Proves `OMA.S_mo_496033.main`: given a measurable convex integrand `f : X × (Fin n → ℝ) → ℝ`,
its directional derivative `ψ(x, y; v) = ⨅ k : ℕ, (k + 1) * (f(x, y + (k + 1)⁻¹ • v) - f(x, y))`
is measurable in `(x, y)` for each fixed `v`, sublinear in `v`, and bounded above by
`f(x, y + v) - f(x, y)`. Inductively constructing each coordinate `p_j(x, y)` as the
Hahn-Banach countable infimum over `ℚ^j` preserves measurability (`Measurable.iInf`), and
rational density in `ℝ^n` yields `⟨p(x, y), v⟩ ≤ ψ(x, y; v) ≤ f(x, y + v) - f(x, y)` for all `v`.
-/

open Filter

private noncomputable def diffQuot {n : ℕ} (h : (Fin n → ℝ) → ℝ)
    (y v : Fin n → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * (h (y + t • v) - h y)

private lemma diffQuot_mono {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    diffQuot h y v s ≤ diffQuot h y v t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  let a : ℝ := s / t
  have ha0 : 0 ≤ a := div_nonneg hs.le ht.le
  have ha1 : a ≤ 1 := (div_le_one ht).mpr hst
  have hcomb : y + s • v = (1 - a) • y + a • (y + t • v) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hconv := hc.2 (Set.mem_univ y) (Set.mem_univ (y + t • v))
    (sub_nonneg.mpr ha1) ha0 (by ring)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hdiff : h (y + s • v) - h y ≤ a * (h (y + t • v) - h y) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.le)
  have heq : s⁻¹ * (a * (h (y + t • v) - h y)) = t⁻¹ * (h (y + t • v) - h y) := by
    dsimp [a]
    have hs0 : s ≠ 0 := hs.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  dsimp [diffQuot]
  linarith

private lemma diffQuot_lower {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    h y - h (y - v) ≤ diffQuot h y v t := by
  have h1t : 0 < 1 + t := by linarith
  have ha : 0 ≤ t / (1 + t) := div_nonneg ht.le h1t.le
  have hb : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one h1t.le
  have hab : t / (1 + t) + 1 / (1 + t) = 1 := by
    have hne : 1 + t ≠ 0 := h1t.ne'
    field_simp
    ring
  have hcomb : y = (t / (1 + t)) • (y - v) + (1 / (1 + t)) • (y + t • v) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hne : 1 + t ≠ 0 := h1t.ne'
    field_simp
    ring
  have hconv := hc.2 (Set.mem_univ (y - v)) (Set.mem_univ (y + t • v)) ha hb hab
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h1t.le
  have hne : 1 + t ≠ 0 := h1t.ne'
  have hlhs : (1 + t) * ((t / (1 + t)) * h (y - v) + (1 / (1 + t)) * h (y + t • v)) =
      t * h (y - v) + h (y + t • v) := by
    field_simp
  have ht_ineq : t * (h y - h (y - v)) ≤ h (y + t • v) - h y := by linarith
  have hdiv := mul_le_mul_of_nonneg_left ht_ineq (inv_nonneg.mpr ht.le)
  have hcancel : t⁻¹ * (t * (h y - h (y - v))) = h y - h (y - v) := by
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  dsimp [diffQuot]
  linarith

private lemma diffQuot_subadd {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y u v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    diffQuot h y (u + v) t ≤ diffQuot h y u (2 * t) + diffQuot h y v (2 * t) := by
  have hcomb : y + t • (u + v) = (1 / 2 : ℝ) • (y + (2 * t) • u) + (1 / 2 : ℝ) • (y + (2 * t) • v) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hconv := hc.2 (Set.mem_univ (y + (2 * t) • u)) (Set.mem_univ (y + (2 * t) • v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hdiff : h (y + t • (u + v)) - h y ≤
      (1 / 2 : ℝ) * (h (y + (2 * t) • u) - h y) + (1 / 2 : ℝ) * (h (y + (2 * t) • v) - h y) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)
  have ht0 : t ≠ 0 := ht.ne'
  dsimp [diffQuot]
  have hrhs : t⁻¹ * ((1 / 2 : ℝ) * (h (y + (2 * t) • u) - h y) +
      (1 / 2 : ℝ) * (h (y + (2 * t) • v) - h y)) =
      (2 * t)⁻¹ * (h (y + (2 * t) • u) - h y) + (2 * t)⁻¹ * (h (y + (2 * t) • v) - h y) := by
    field_simp
  linarith

private noncomputable def dirDeriv {n : ℕ} (h : (Fin n → ℝ) → ℝ)
    (y v : Fin n → ℝ) : ℝ :=
  ⨅ k : ℕ, diffQuot h y v ((k : ℝ) + 1)⁻¹

private lemma dirDeriv_bddBelow {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) :
    BddBelow (Set.range fun k : ℕ => diffQuot h y v ((k : ℝ) + 1)⁻¹) := by
  refine ⟨h y - h (y - v), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact diffQuot_lower hc y v (by positivity)

private lemma dirDeriv_antitone {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    diffQuot h y v ((k₂ : ℝ) + 1)⁻¹ ≤ diffQuot h y v ((k₁ : ℝ) + 1)⁻¹ := by
  refine diffQuot_mono hc y v (by positivity) ?_
  refine inv_anti₀ (by positivity) ?_
  have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  linarith

private lemma dirDeriv_le_sub {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) :
    dirDeriv h y v ≤ h (y + v) - h y := by
  have hle := ciInf_le (dirDeriv_bddBelow hc y v) 0
  dsimp [dirDeriv]
  simpa [diffQuot] using hle

private lemma dirDeriv_smul {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y v : Fin n → ℝ) {c : ℝ} (hc0 : 0 ≤ c) :
    dirDeriv h y (c • v) = c * dirDeriv h y v := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · simp [dirDeriv, diffQuot]
  have hscale : ∀ t : ℝ, t ≠ 0 → diffQuot h y (c • v) t = c * diffQuot h y v (t * c) := by
    intro t ht
    dsimp [diffQuot]
    have hsm : t • (c • v) = (t * c) • v := smul_smul t c v
    rw [hsm]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp
  refine le_antisymm ?_ ?_
  · have hdiv : dirDeriv h y (c • v) / c ≤ dirDeriv h y v := by
      refine le_ciInf fun k => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (((k : ℝ) + 1) * c)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have ht_le : ((m : ℝ) + 1)⁻¹ * c ≤ ((k : ℝ) + 1)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ hm_pos, ← div_eq_inv_mul, le_div_iff₀ hk_pos]
        linarith
      have h1 : dirDeriv h y (c • v) ≤ diffQuot h y (c • v) ((m : ℝ) + 1)⁻¹ :=
        ciInf_le (dirDeriv_bddBelow hc y (c • v)) m
      have h2 : diffQuot h y (c • v) ((m : ℝ) + 1)⁻¹ =
          c * diffQuot h y v (((m : ℝ) + 1)⁻¹ * c) :=
        hscale _ (inv_ne_zero hm_pos.ne')
      have h3 : diffQuot h y v (((m : ℝ) + 1)⁻¹ * c) ≤ diffQuot h y v ((k : ℝ) + 1)⁻¹ :=
        diffQuot_mono hc y v (by positivity) ht_le
      rw [div_le_iff₀ hc_pos]
      nlinarith
    calc dirDeriv h y (c • v) = (dirDeriv h y (c • v) / c) * c := by
          have := hc_pos.ne'; field_simp
      _ ≤ dirDeriv h y v * c := mul_le_mul_of_nonneg_right hdiv hc_pos.le
      _ = c * dirDeriv h y v := mul_comm _ _
  · refine le_ciInf fun m => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨k, hk⟩ := exists_nat_ge (((m : ℝ) + 1) / c)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht_le : ((k : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ * c := by
      rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
      have h1 : ((m : ℝ) + 1) / c ≤ (k : ℝ) + 1 := hk.trans (by linarith)
      rw [div_le_iff₀ hc_pos] at h1
      rw [← div_eq_inv_mul, div_le_iff₀ hk_pos]
      linarith
    have h1 : dirDeriv h y v ≤ diffQuot h y v ((k : ℝ) + 1)⁻¹ :=
      ciInf_le (dirDeriv_bddBelow hc y v) k
    have h2 : diffQuot h y v ((k : ℝ) + 1)⁻¹ ≤ diffQuot h y v (((m : ℝ) + 1)⁻¹ * c) :=
      diffQuot_mono hc y v (by positivity) ht_le
    have h3 : c * diffQuot h y v (((m : ℝ) + 1)⁻¹ * c) = diffQuot h y (c • v) ((m : ℝ) + 1)⁻¹ :=
      (hscale _ (inv_ne_zero hm_pos.ne')).symm
    nlinarith

private lemma dirDeriv_add_le {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (y u v : Fin n → ℝ) :
    dirDeriv h y (u + v) ≤ dirDeriv h y u + dirDeriv h y v := by
  have h1 : dirDeriv h y (u + v) - dirDeriv h y v ≤ dirDeriv h y u := by
    refine le_ciInf fun k₁ => ?_
    have h2 : dirDeriv h y (u + v) - diffQuot h y u ((k₁ : ℝ) + 1)⁻¹ ≤ dirDeriv h y v := by
      refine le_ciInf fun k₂ => ?_
      let k := max k₁ k₂
      let m := 2 * k + 1
      have hm_eq : (2 : ℝ) * ((m : ℝ) + 1)⁻¹ = ((k : ℝ) + 1)⁻¹ := by
        dsimp [m]
        push_cast
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have h_le_m := ciInf_le (dirDeriv_bddBelow hc y (u + v)) m
      have h_subadd := diffQuot_subadd hc y u v (t := ((m : ℝ) + 1)⁻¹) (by positivity)
      rw [hm_eq] at h_subadd
      have h_u := dirDeriv_antitone hc y u (le_max_left k₁ k₂)
      have h_v := dirDeriv_antitone hc y v (le_max_right k₁ k₂)
      dsimp [k, dirDeriv] at h_le_m h_u h_v h_subadd ⊢
      linarith
    linarith
  linarith

private noncomputable def basisVec (n j : ℕ) : Fin n → ℝ :=
  fun i => if (i : ℕ) = j then 1 else 0

private noncomputable def coordFun {X : Type} (n : ℕ) (f : X × (Fin n → ℝ) → ℝ) :
    ℕ → (X × (Fin n → ℝ)) → ℝ
  | j, p =>
      ⨅ w : Fin j → ℚ,
        (dirDeriv (fun y => f (p.1, y)) p.2
            ((∑ i : Fin j, (w i : ℝ) • basisVec n i.1) + basisVec n j) -
          ∑ i : Fin j, coordFun n f i.1 p * (w i : ℝ))
  termination_by j _ => j
  decreasing_by exact i.isLt

theorem OMA.solution : type_of% @OMA.S_mo_496033.main := by
  intro X _ n f hf_meas hf_conv
  let psi : (X × (Fin n → ℝ)) → (Fin n → ℝ) → ℝ :=
    fun p v => dirDeriv (fun y => f (p.1, y)) p.2 v
  have hpsi_conv : ∀ p : X × (Fin n → ℝ), ConvexOn ℝ Set.univ (fun y => f (p.1, y)) :=
    fun p => hf_conv p.1
  have hpsi_meas : ∀ v : Fin n → ℝ, Measurable (fun p : X × (Fin n → ℝ) => psi p v) := by
    intro v
    refine Measurable.iInf fun k => ?_
    let shift : X × (Fin n → ℝ) → X × (Fin n → ℝ) :=
      fun p => (p.1, p.2 + ((k : ℝ) + 1)⁻¹ • v)
    have hshift : Measurable shift :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hnum : Measurable (fun p : X × (Fin n → ℝ) => f (shift p) - f p) :=
      (hf_meas.comp hshift).sub hf_meas
    have h_eq : (fun p : X × (Fin n → ℝ) => diffQuot (fun y => f (p.1, y)) p.2 v ((k : ℝ) + 1)⁻¹) =
        fun p => ((k : ℝ) + 1) * (f (shift p) - f p) := by
      ext p
      dsimp [diffQuot, shift]
      rw [inv_inv]
    rw [h_eq]
    exact measurable_const.mul hnum
  have hcoord_meas : ∀ j : ℕ, Measurable (coordFun n f j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have h_eq : coordFun n f j = fun p =>
          ⨅ w : Fin j → ℚ,
            (psi p ((∑ i : Fin j, (w i : ℝ) • basisVec n i.1) + basisVec n j) -
              ∑ i : Fin j, coordFun n f i.1 p * (w i : ℝ)) := by
        ext p
        rw [coordFun]
      rw [h_eq]
      refine Measurable.iInf fun w => ?_
      refine (hpsi_meas _).sub ?_
      refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
      exact (ih i.1 i.isLt).mul measurable_const
  have h_inv_and_bdd : ∀ j : ℕ, ∀ p : X × (Fin n → ℝ),
      (∀ w : Fin j → ℚ,
        (∑ i : Fin j, coordFun n f i.1 p * (w i : ℝ)) ≤
          psi p (∑ i : Fin j, (w i : ℝ) • basisVec n i.1)) := by
    intro j
    induction j with
    | zero =>
      intro p w
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 : psi p 0 = 0 := by
        have := dirDeriv_smul (hpsi_conv p) p.2 (0 : Fin n → ℝ) (le_refl 0)
        simpa [psi] using this
      exact h0.ge
    | succ j ih =>
      intro p w
      have hbdd : BddBelow (Set.range fun w' : Fin j → ℚ =>
          psi p ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) -
            ∑ i : Fin j, coordFun n f i.1 p * (w' i : ℝ)) := by
        refine ⟨-psi p (-basisVec n j), ?_⟩
        rintro _ ⟨w', rfl⟩
        have hih := ih p w'
        have hsub := dirDeriv_add_le (hpsi_conv p) p.2
          ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) (-basisVec n j)
        have hvec : ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) + (-basisVec n j) =
            ∑ i : Fin j, (w' i : ℝ) • basisVec n i.1 := by abel
        rw [hvec] at hsub
        dsimp [psi] at hih ⊢
        linarith
      have hcoord_def : coordFun n f j p =
          ⨅ w' : Fin j → ℚ,
            (psi p ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) -
              ∑ i : Fin j, coordFun n f i.1 p * (w' i : ℝ)) := by
        rw [coordFun]
      let u : Fin j → ℚ := fun i => w i.castSucc
      let q : ℚ := w (Fin.last j)
      have hsum1 : (∑ i : Fin (j + 1), coordFun n f i.1 p * (w i : ℝ)) =
          (∑ i : Fin j, coordFun n f i.1 p * (u i : ℝ)) + coordFun n f j p * (q : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hsum2 : (∑ i : Fin (j + 1), (w i : ℝ) • basisVec n i.1) =
          (∑ i : Fin j, (u i : ℝ) • basisVec n i.1) + (q : ℝ) • basisVec n j := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsum1, hsum2]
      rcases lt_trichotomy q 0 with hq_neg | hq0 | hq_pos
      · let t : ℚ := -q
        have ht0 : 0 < (t : ℝ) := by exact_mod_cast (neg_pos.mpr hq_neg)
        let u' : Fin j → ℚ := fun i => u i / t
        have h_lower : (∑ i : Fin j, coordFun n f i.1 p * (u' i : ℝ)) -
            psi p ((∑ i : Fin j, (u' i : ℝ) • basisVec n i.1) - basisVec n j) ≤
            coordFun n f j p := by
          rw [hcoord_def]
          refine le_ciInf fun w' => ?_
          have hih := ih p (u' + w')
          have hvec1 : (∑ i : Fin j, ((u' + w') i : ℝ) • basisVec n i.1) =
              ((∑ i : Fin j, (u' i : ℝ) • basisVec n i.1) - basisVec n j) +
                ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) := by
            simp only [Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]
            abel
          have hsum_u : (∑ i : Fin j, coordFun n f i.1 p * ((u' + w') i : ℝ)) =
              (∑ i : Fin j, coordFun n f i.1 p * (u' i : ℝ)) +
                (∑ i : Fin j, coordFun n f i.1 p * (w' i : ℝ)) := by
            simp only [Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]
          rw [hvec1, hsum_u] at hih
          have hsub := dirDeriv_add_le (hpsi_conv p) p.2
            ((∑ i : Fin j, (u' i : ℝ) • basisVec n i.1) - basisVec n j)
            ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j)
          dsimp [psi] at hih ⊢
          linarith
        have hmul := mul_le_mul_of_nonneg_left h_lower ht0.le
        have hsm_vec : (t : ℝ) • ((∑ i : Fin j, (u' i : ℝ) • basisVec n i.1) - basisVec n j) =
            (∑ i : Fin j, (u i : ℝ) • basisVec n i.1) + (q : ℝ) • basisVec n j := by
          have ht_ne : (t : ℝ) ≠ 0 := ht0.ne'
          have hq_eq : (q : ℝ) = -(t : ℝ) := by dsimp [t]; push_cast; ring
          rw [smul_sub, Finset.smul_sum, hq_eq, neg_smul, sub_eq_add_neg]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          congr 1
          dsimp [u']
          push_cast
          field_simp
        have hsm_sum : (t : ℝ) * ∑ i : Fin j, coordFun n f i.1 p * (u' i : ℝ) =
            ∑ i : Fin j, coordFun n f i.1 p * (u i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [u']
          push_cast
          have ht_ne : (t : ℝ) ≠ 0 := ht0.ne'
          field_simp
        have h_dir := dirDeriv_smul (hpsi_conv p) p.2
          ((∑ i : Fin j, (u' i : ℝ) • basisVec n i.1) - basisVec n j) ht0.le
        rw [hsm_vec] at h_dir
        have htq : (t : ℝ) * coordFun n f j p = -(coordFun n f j p * (q : ℝ)) := by
          have hq_eq : (q : ℝ) = -(t : ℝ) := by dsimp [t]; push_cast; ring
          rw [hq_eq]; ring
        dsimp [psi] at hmul ⊢
        rw [mul_sub, hsm_sum, ← h_dir] at hmul
        linarith
      · rw [hq0]
        simp only [Rat.cast_zero, mul_zero, add_zero, zero_smul]
        exact ih p u
      · have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq_pos
        let w' : Fin j → ℚ := fun i => u i / q
        have hle := hcoord_def ▸ ciInf_le hbdd w'
        have hmul := mul_le_mul_of_nonneg_left hle hq0.le
        have hsm_vec : (q : ℝ) • ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) =
            (∑ i : Fin j, (u i : ℝ) • basisVec n i.1) + (q : ℝ) • basisVec n j := by
          rw [smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          congr 1
          dsimp [w']
          push_cast
          have hq_ne : (q : ℝ) ≠ 0 := hq0.ne'
          field_simp
        have hsm_sum : (q : ℝ) * ∑ i : Fin j, coordFun n f i.1 p * (w' i : ℝ) =
            ∑ i : Fin j, coordFun n f i.1 p * (u i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w']
          push_cast
          have hq_ne : (q : ℝ) ≠ 0 := hq0.ne'
          field_simp
        have h_dir := dirDeriv_smul (hpsi_conv p) p.2
          ((∑ i : Fin j, (w' i : ℝ) • basisVec n i.1) + basisVec n j) hq0.le
        rw [hsm_vec] at h_dir
        dsimp [psi] at hmul ⊢
        rw [mul_sub, hsm_sum, ← h_dir] at hmul
        linarith
  let g : X × (Fin n → ℝ) → (Fin n → ℝ) := fun p i => coordFun n f i.1 p
  refine ⟨g, measurable_pi_lambda _ (fun i => hcoord_meas i.1), fun x y v => ?_⟩
  let p : X × (Fin n → ℝ) := (x, y)
  have hvec_basis : ∀ z : Fin n → ℝ, z = ∑ i : Fin n, z i • basisVec n i.1 := by
    intro z
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      have hne : (k : ℕ) ≠ (i : ℕ) := fun h => hik (Fin.ext h).symm
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hpsi_coord_bound : ∀ z : Fin n → ℝ,
      psi p z ≤ ∑ i : Fin n, |z i| * (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) := by
    intro z
    conv_lhs => rw [hvec_basis z]
    have hsum_le : ∀ s : Finset (Fin n),
        psi p (∑ i ∈ s, z i • basisVec n i.1) ≤
          ∑ i ∈ s, |z i| * (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : psi p 0 = 0 := by
          have := dirDeriv_smul (hpsi_conv p) p.2 (0 : Fin n → ℝ) (le_refl 0)
          simpa [psi] using this
        exact h0.le
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd := dirDeriv_add_le (hpsi_conv p) p.2
          (z a • basisVec n a.1) (∑ i ∈ s, z i • basisVec n i.1)
        have hterm : psi p (z a • basisVec n a.1) ≤
            |z a| * (|psi p (basisVec n a.1)| + |psi p (-basisVec n a.1)|) := by
          rcases le_total 0 (z a) with hza | hza
          · have h1 := dirDeriv_smul (hpsi_conv p) p.2 (basisVec n a.1) hza
            have h2 : z a * psi p (basisVec n a.1) ≤
                |z a| * (|psi p (basisVec n a.1)| + |psi p (-basisVec n a.1)|) := by
              rw [abs_of_nonneg hza]
              exact mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hza
            dsimp [psi] at h1 ⊢
            linarith
          · have hneg : 0 ≤ -z a := neg_nonneg.mpr hza
            have hvec_neg : z a • basisVec n a.1 = (-z a) • (-basisVec n a.1) := by
              rw [smul_neg, neg_smul, neg_neg]
            have h1 := dirDeriv_smul (hpsi_conv p) p.2 (-basisVec n a.1) hneg
            rw [← hvec_neg] at h1
            have h2 : (-z a) * psi p (-basisVec n a.1) ≤
                |z a| * (|psi p (basisVec n a.1)| + |psi p (-basisVec n a.1)|) := by
              rw [abs_of_nonpos hza]
              exact mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hneg
            dsimp [psi] at h1 ⊢
            linarith
        dsimp [psi] at hadd ⊢
        linarith
    exact hsum_le Finset.univ
  have hgv_le_psi : (∑ i : Fin n, g p i * v i) ≤ psi p v := by
    by_contra hlt
    push Not at hlt
    let eps : ℝ := (∑ i : Fin n, g p i * v i) - psi p v
    have heps : 0 < eps := sub_pos.mpr hlt
    let L : ℝ := 1 + ∑ i : Fin n, (|g p i| + |psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|)
    have hL1 : 1 ≤ L := by
      dsimp [L]
      have hnn : 0 ≤ ∑ i : Fin n, (|g p i| + |psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hL_pos : 0 < L := by linarith
    let δ : ℝ := eps / (2 * L)
    have hδ : 0 < δ := div_pos heps (by positivity)
    have hex : ∀ i : Fin n, ∃ q : ℚ, |v i - (q : ℝ)| < δ := by
      intro i
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : v i - δ < v i + δ)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose w hw using hex
    have hrat := h_inv_and_bdd n p w
    rw [← hvec_basis (fun i => (w i : ℝ))] at hrat
    have h1 : (∑ i : Fin n, g p i * v i) - (∑ i : Fin n, g p i * (w i : ℝ)) ≤
        δ * ∑ i : Fin n, |g p i| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiff : g p i * v i - g p i * (w i : ℝ) = g p i * (v i - (w i : ℝ)) := by ring
      rw [hdiff]
      calc g p i * (v i - (w i : ℝ))
          ≤ |g p i * (v i - (w i : ℝ))| := le_abs_self _
        _ = |g p i| * |v i - (w i : ℝ)| := abs_mul _ _
        _ ≤ |g p i| * δ := mul_le_mul_of_nonneg_left (hw i).le (abs_nonneg _)
        _ = δ * |g p i| := mul_comm _ _
    have h2 : psi p (fun i => (w i : ℝ)) - psi p v ≤
        δ * ∑ i : Fin n, (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) := by
      have hsub := dirDeriv_add_le (hpsi_conv p) p.2 v ((fun i => (w i : ℝ)) - v)
      have hv_eq : v + ((fun i => (w i : ℝ)) - v) = fun i => (w i : ℝ) := by abel
      rw [hv_eq] at hsub
      have hbd := hpsi_coord_bound ((fun i => (w i : ℝ)) - v)
      simp only [Pi.sub_apply] at hbd
      have hsum_bd : (∑ i : Fin n, |(w i : ℝ) - v i| *
          (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|)) ≤
          δ * ∑ i : Fin n, (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hwi : |(w i : ℝ) - v i| ≤ δ := by
          rw [abs_sub_comm]
          exact (hw i).le
        exact mul_le_mul_of_nonneg_right hwi (add_nonneg (abs_nonneg _) (abs_nonneg _))
      dsimp [psi] at hsub hbd ⊢
      linarith
    have hsum_L : (∑ i : Fin n, |g p i|) +
        ∑ i : Fin n, (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) ≤ L := by
      rw [← Finset.sum_add_distrib]
      dsimp [L]
      have hle : (∑ i : Fin n, (|g p i| + (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|))) =
          ∑ i : Fin n, (|g p i| + |psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|) := by
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hrat' : (∑ i : Fin n, g p i * (w i : ℝ)) ≤ psi p (fun i => (w i : ℝ)) := hrat
    have hδL : δ * L = eps / 2 := by
      dsimp [δ]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp
    have hδsum : δ * ((∑ i : Fin n, |g p i|) +
        ∑ i : Fin n, (|psi p (basisVec n i.1)| + |psi p (-basisVec n i.1)|)) ≤ δ * L :=
      mul_le_mul_of_nonneg_left hsum_L hδ.le
    linarith
  exact hgv_le_psi.trans (dirDeriv_le_sub (hpsi_conv p) p.2 v)
