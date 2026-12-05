import OMAStatements.S_oeis_a099617

-- Reduction oeis-a099617.R1 of A099617: Denominators of the coefficients in the Taylor expansion of sec(x) + tan(x) around x=0.
-- Credit: @IvanWest33
-- Eliminates all real analysis (iteratedDeriv of sec + tan and 1/(1 + sin)), rational denominator reduction,
-- n = 0, and p = 2, leaving two pure number-theoretic p-adic valuation bounds on the Euler zigzag sequence:
-- H1 for secant (even-index) numbers at odd primes p | k, and H2 for tangent (odd-index) numbers at primes p | 2k + 1.

namespace OMA.R_oeis_a099617_R1

open Filter Topology BigOperators

private lemma cos_ne_zero_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

private lemma one_sub_sin_ne_zero_of_cos_ne_zero {x : ℝ} (hc : Real.cos x ≠ 0) :
    1 - Real.sin x ≠ 0 := by
  intro h
  have h1 : Real.sin x = 1 := by linarith
  have h2 := Real.sin_sq_add_cos_sq x
  rw [h1] at h2
  have : Real.cos x ^ 2 = 0 := by linarith
  exact hc (sq_eq_zero_iff.mp this)

private lemma hasDerivAt_secPlusTan {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt OMA.S_oeis_a099617.secPlusTan ((1 - Real.sin x)⁻¹) x := by
  have h1 : HasDerivAt (fun y => (Real.cos y)⁻¹) (-(-Real.sin x) / Real.cos x ^ 2) x :=
    (Real.hasDerivAt_cos x).inv hc
  have h2 : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hc
  have h3 := h1.add h2
  have hsub : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hc
  have heq : -(-Real.sin x) / Real.cos x ^ 2 + 1 / Real.cos x ^ 2 = (1 - Real.sin x)⁻¹ := by
    field_simp [hc, hsub]
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [heq] at h3
  exact h3

private lemma deriv_secPlusTan_eventuallyEq_invOnePlusSin_neg :
    deriv OMA.S_oeis_a099617.secPlusTan =ᶠ[𝓝 (0 : ℝ)]
      fun x => OMA.S_oeis_a099617.invOnePlusSin (-x) := by
  filter_upwards [cos_ne_zero_eventually] with x hc
  rw [(hasDerivAt_secPlusTan hc).deriv, OMA.S_oeis_a099617.invOnePlusSin, Real.sin_neg]
  ring_nf

private lemma two_mul_deriv_secPlusTan_eventuallyEq :
    (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) =ᶠ[𝓝 (0 : ℝ)]
      fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x := by
  filter_upwards [cos_ne_zero_eventually] with x hc
  rw [(hasDerivAt_secPlusTan hc).deriv, OMA.S_oeis_a099617.secPlusTan, Real.tan_eq_sin_div_cos]
  have hsub : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hc
  field_simp [hc, hsub]
  nlinarith [Real.sin_sq_add_cos_sq x]

private lemma contDiffAt_secPlusTan (n : ℕ∞) :
    ContDiffAt ℝ n OMA.S_oeis_a099617.secPlusTan 0 := by
  have hcos : ContDiffAt ℝ n Real.cos 0 := Real.contDiff_cos.contDiffAt
  have hsin : ContDiffAt ℝ n Real.sin 0 := Real.contDiff_sin.contDiffAt
  have hne : Real.cos 0 ≠ 0 := by simp
  have h1 : ContDiffAt ℝ n (fun x => (Real.cos x)⁻¹) 0 := hcos.inv hne
  have h2 : ContDiffAt ℝ n (fun x => Real.sin x / Real.cos x) 0 := hsin.div hcos hne
  have h3 := h1.add h2
  have heq : OMA.S_oeis_a099617.secPlusTan = fun x => (Real.cos x)⁻¹ + Real.sin x / Real.cos x := by
    ext x
    simp [OMA.S_oeis_a099617.secPlusTan, Real.tan_eq_sin_div_cos]
  rw [heq]
  exact h3

private lemma iteratedDeriv_secPlusTan_succ (n : ℕ) :
    iteratedDeriv (n + 1) OMA.S_oeis_a099617.secPlusTan 0 =
      (-1 : ℝ) ^ n * iteratedDeriv n OMA.S_oeis_a099617.invOnePlusSin 0 := by
  rw [iteratedDeriv_succ']
  rw [Filter.EventuallyEq.iteratedDeriv_eq n deriv_secPlusTan_eventuallyEq_invOnePlusSin_neg]
  rw [iteratedDeriv_comp_neg]
  simp

private lemma iteratedDeriv_secPlusTan_zero :
    iteratedDeriv 0 OMA.S_oeis_a099617.secPlusTan 0 = 1 := by
  simp [OMA.S_oeis_a099617.secPlusTan]

private lemma iteratedDeriv_secPlusTan_one :
    iteratedDeriv 1 OMA.S_oeis_a099617.secPlusTan 0 = 1 := by
  rw [iteratedDeriv_one, (hasDerivAt_secPlusTan (by simp)).deriv]
  simp

private lemma iteratedDeriv_secPlusTan_rec (m : ℕ) (hm : 1 ≤ m) :
    2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 *
          iteratedDeriv (m - j) OMA.S_oeis_a099617.secPlusTan 0 := by
  have hL :
      iteratedDeriv m (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) 0 =
        2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ']
  have hEq :
      iteratedDeriv m (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) 0 =
        iteratedDeriv m
          (fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq m two_mul_deriv_secPlusTan_eventuallyEq
  have hCD : ContDiffAt ℝ m OMA.S_oeis_a099617.secPlusTan 0 := contDiffAt_secPlusTan m
  have hCDmul : ContDiffAt ℝ m
      (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    hCD.mul hCD
  have hR :
      iteratedDeriv m
          (fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 =
        iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) 0 +
          iteratedDeriv m
            (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    iteratedDeriv_add (contDiffAt_const) hCDmul
  have hC : iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [iteratedDeriv_succ']
    simp
  have hMul :
      iteratedDeriv m
          (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 *
            iteratedDeriv (m - j) OMA.S_oeis_a099617.secPlusTan 0 := by
    exact iteratedDeriv_fun_mul hCD hCD
  rw [← hL, hEq, hR, hC, zero_add, hMul]

private lemma choose_two_mul_eq_two_mul (r : ℕ) (hr : 1 ≤ r) :
    (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h2, h1, Nat.succ_sub_one, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using this
  rw [hsym]
  ring

private lemma sum_even_choose_two_mul (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ (Finset.range (2 * r + 1)).filter Even, (2 * r).choose j = 2 ^ (2 * r - 1) := by
  have hpos : ∑ j ∈ Finset.range (2 * r + 1), ((2 * r).choose j : ℤ) = (2 : ℤ) ^ (2 * r) := by
    have := Nat.sum_range_choose (2 * r)
    exact_mod_cast this
  have halt :
      ∑ j ∈ Finset.range (2 * r + 1), ((-1 : ℤ) ^ j * ((2 * r).choose j : ℤ)) = 0 := by
    have h := add_pow (-1 : ℤ) 1 (2 * r)
    simp only [neg_add_cancel, zero_pow (by omega : 2 * r ≠ 0), one_pow, mul_one] at h
    exact h.symm
  have hadd :
      ∑ j ∈ Finset.range (2 * r + 1), ((1 + (-1 : ℤ) ^ j) * ((2 * r).choose j : ℤ)) =
        (2 : ℤ) ^ (2 * r) := by
    have := congrArg₂ (· + ·) hpos halt
    rw [← Finset.sum_add_distrib, add_zero] at this
    simpa [add_mul] using this
  have hfilt :
      ∑ j ∈ Finset.range (2 * r + 1), ((1 + (-1 : ℤ) ^ j) * ((2 * r).choose j : ℤ)) =
        2 * ∑ j ∈ (Finset.range (2 * r + 1)).filter Even, ((2 * r).choose j : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Even j
    · rw [if_pos hj, hj.neg_one_pow]
      ring
    · rw [if_neg hj, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
      ring
  have h2z :
      2 * ∑ j ∈ (Finset.range (2 * r + 1)).filter Even, ((2 * r).choose j : ℤ) =
        2 * (2 : ℤ) ^ (2 * r - 1) := by
    rw [← hfilt, hadd]
    have hexp : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    ring
  have hEqZ :
      ∑ j ∈ (Finset.range (2 * r + 1)).filter Even, ((2 * r).choose j : ℤ) =
        (2 : ℤ) ^ (2 * r - 1) := by
    linarith
  exact_mod_cast hEqZ

private lemma sum_symm_odd (r : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j ≤ 2 * r + 1, f (2 * r + 1 - j) = f j) :
    ∑ j ∈ Finset.range (2 * r + 2), f j = 2 * ∑ j ∈ Finset.range (r + 1), f j := by
  have hsplit : Finset.range (2 * r + 2) =
      Finset.range (r + 1) ∪ Finset.Ico (r + 1) (2 * r + 2) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) (2 * r + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hbij :
      ∑ j ∈ Finset.Ico (r + 1) (2 * r + 2), f j = ∑ j ∈ Finset.range (r + 1), f j := by
    refine Finset.sum_bij (fun j _ => 2 * r + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 h
      simp only [Finset.mem_Ico] at hj1 hj2
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * r + 1 - j, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact (hf j (by omega)).symm
  rw [hbij, two_mul]

private lemma sum_symm_even (r : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j ≤ 2 * r, f (2 * r - j) = f j) :
    ∑ j ∈ Finset.range (2 * r + 1), f j = 2 * (∑ j ∈ Finset.range r, f j) + f r := by
  have hsplit : Finset.range (2 * r + 1) =
      Finset.range r ∪ ({r} ∪ Finset.Ico (r + 1) (2 * r + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range r) ({r} ∪ Finset.Ico (r + 1) (2 * r + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2
    omega
  have hdisj2 : Disjoint ({r} : Finset ℕ) (Finset.Ico (r + 1) (2 * r + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hbij :
      ∑ j ∈ Finset.Ico (r + 1) (2 * r + 1), f j = ∑ j ∈ Finset.range r, f j := by
    refine Finset.sum_bij (fun j _ => 2 * r - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 h
      simp only [Finset.mem_Ico] at hj1 hj2
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * r - j, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact (hf j (by omega)).symm
  rw [hbij]
  ring

private lemma exists_nat_iteratedDeriv_secPlusTan (m : ℕ) :
    ∃ e : ℕ,
      iteratedDeriv m OMA.S_oeis_a099617.secPlusTan 0 = (e : ℝ) ∧
      0 < e ∧
      (Even m → Odd e) ∧
      (Odd m → 3 ≤ m → Even e) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨1, by simpa using iteratedDeriv_secPlusTan_zero, Nat.one_pos, fun _ => odd_one, ?_⟩
      intro _ h
      omega
    | 1 =>
      refine ⟨1, by simpa using iteratedDeriv_secPlusTan_one, Nat.one_pos, ?_, ?_⟩
      · intro h
        exact absurd h (by decide)
      · intro _ h
        omega
    | k + 2 =>
      let m := k + 1
      have hm : 1 ≤ m := Nat.succ_pos k
      have hsub : ∀ j ≤ m, ∃ e : ℕ,
          iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 = (e : ℝ) ∧
          0 < e ∧ (Even j → Odd e) ∧ (Odd j → 3 ≤ j → Even e) :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      choose f hf_eq hf_pos hf_even hf_odd using hsub
      have hrec := iteratedDeriv_secPlusTan_rec m hm
      have hsum_real :
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 *
              iteratedDeriv (m - j) OMA.S_oeis_a099617.secPlusTan 0 =
            ((∑ j ∈ Finset.range (m + 1),
              if h : j ≤ m then m.choose j * f j h * f (m - j) (by omega) else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [dif_pos hjm, hf_eq j hjm, hf_eq (m - j) (by omega)]
        push_cast
        ring
      let g : ℕ → ℕ := fun j =>
        if h : j ≤ m then m.choose j * f j h * f (m - j) (by omega) else 0
      have hg_symm : ∀ j ≤ m, g (m - j) = g j := by
        intro j hjm
        have h1 : m - j ≤ m := by omega
        simp only [g, dif_pos h1, dif_pos hjm]
        have hsub' : m - (m - j) = j := by omega
        rw [Nat.choose_symm hjm]
        have hfeq : f (m - (m - j)) (by omega) = f j hjm := by
          congr 1
        rw [hfeq]
        ring
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- m = 2 * r (even, r >= 1), so m + 1 = 2 * r + 1 is odd and >= 3
        have hr1 : 1 ≤ r := by omega
        have hm_eq : m = 2 * r := by omega
        have hS := sum_symm_even r g (by simpa [hm_eq] using hg_symm)
        have hgr : g r = (2 * r).choose r * f r (by omega) * f r (by omega) := by
          have hrle : r ≤ m := by omega
          simp only [g, dif_pos hrle]
          have hfeq : f (m - r) (by omega) = f r (by omega) := by
            congr 1
            omega
          have hm_choose : m.choose r = (2 * r).choose r := by rw [hm_eq]
          rw [hfeq, hm_choose]
        have hchoose := choose_two_mul_eq_two_mul r hr1
        let e : ℕ := (∑ j ∈ Finset.range r, g j) +
          (2 * r - 1).choose (r - 1) * f r (by omega) * f r (by omega)
        have h2e : ∑ j ∈ Finset.range (m + 1), g j = 2 * e := by
          rw [hm_eq, hS, hgr, hchoose]
          dsimp [e]
          ring
        have he_real : iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 = (e : ℝ) := by
          have h1 : 2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 = ((2 * e : ℕ) : ℝ) := by
            rw [← h2e, ← hsum_real, hrec]
          push_cast at h1
          linarith
        have he_pos : 0 < e := by
          have hterm : 0 < (2 * r - 1).choose (r - 1) * f r (by omega) * f r (by omega) := by
            refine Nat.mul_pos (Nat.mul_pos ?_ (hf_pos r (by omega))) (hf_pos r (by omega))
            exact Nat.choose_pos (by omega)
          dsimp [e]
          omega
        have he_even : Even e := by
          by_cases hr2 : r = 1
          · -- r = 1, m = 2, e = g 0 + choose 1 0 * f 1 * f 1
            have hf0 : f 0 (by omega) = 1 := by
              have h0 := hf_eq 0 (by omega)
              rw [iteratedDeriv_secPlusTan_zero] at h0
              exact_mod_cast h0.symm
            have hf1 : f 1 (by omega) = 1 := by
              have h1 := hf_eq 1 (by omega)
              rw [iteratedDeriv_secPlusTan_one] at h1
              exact_mod_cast h1.symm
            have hf2_odd : Odd (f 2 (by omega)) := hf_even 2 (by omega) ⟨1, by omega⟩
            have he_val : e = f 2 (by omega) + 1 := by
              have hsum1 : ∑ j ∈ Finset.range r, g j = g 0 := by
                rw [hr2, Finset.range_one, Finset.sum_singleton]
              have hfr : f r (by omega) = 1 := by
                have h1 : f r (by omega) = f 1 (by omega) := by
                  congr 1
                rw [h1, hf1]
              have hc1 : (2 * r - 1).choose (r - 1) = 1 := by
                rw [hr2]
                simp
              have hg0 : g 0 = f 2 (by omega) := by
                simp only [g, dif_pos (by omega : 0 ≤ m)]
                have hfeq : f (m - 0) (by omega) = f 2 (by omega) := by
                  congr 1
                  omega
                rw [Nat.choose_zero_right, hf0, hfeq]
                ring
              dsimp [e]
              rw [hsum1, hg0, hc1, hfr]
            rw [he_val]
            exact hf2_odd.add_odd odd_one
          · -- r >= 2
            have hr_ge2 : 2 ≤ r := by omega
            have hmod : e % 2 =
                ((∑ j ∈ (Finset.range r).filter Even, (2 * r).choose j) +
                  if Even r then (2 * r - 1).choose (r - 1) else 0) % 2 := by
              -- compare parity of each term
              have hsum_mod : (∑ j ∈ Finset.range r, g j) % 2 =
                  (∑ j ∈ (Finset.range r).filter Even, (2 * r).choose j) % 2 := by
                have h1 : (∑ j ∈ Finset.range r, g j) % 2 =
                    (∑ j ∈ Finset.range r, (if Even j then (2 * r).choose j else 0)) % 2 := by
                  conv_lhs => rw [Finset.sum_nat_mod]
                  conv_rhs => rw [Finset.sum_nat_mod]
                  congr 1
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjr : j < r := Finset.mem_range.mp hj
                  have hjm : j ≤ m := by omega
                  simp only [g, dif_pos hjm]
                  have hfeq : f (m - j) (by omega) = f (2 * r - j) (by omega) := by
                    congr 1
                    omega
                  have hm_choose : m.choose j = (2 * r).choose j := by rw [hm_eq]
                  rw [hfeq, hm_choose]
                  by_cases hje : Even j
                  · rw [if_pos hje]
                    have hmj_even : Even (2 * r - j) := by
                      rcases hje with ⟨t, rfl⟩
                      exact ⟨r - t, by omega⟩
                    have ho1 : Odd (f j hjm) := hf_even j hjm hje
                    have ho2 : Odd (f (2 * r - j) (by omega)) :=
                      hf_even (2 * r - j) (by omega) hmj_even
                    have ho : Odd (f j hjm * f (2 * r - j) (by omega)) := ho1.mul ho2
                    rw [Nat.mul_assoc, Nat.mul_mod, Nat.odd_iff.mp ho, mul_one, Nat.mod_mod]
                  · rw [if_neg hje]
                    have hj_odd : Odd j := Nat.not_even_iff_odd.mp hje
                    have hmj_odd : Odd (2 * r - j) := by
                      rcases hj_odd with ⟨t, rfl⟩
                      exact ⟨r - t - 1, by omega⟩
                    have hmj_ge3 : 3 ≤ 2 * r - j := by omega
                    have hev : Even (f (2 * r - j) (by omega)) :=
                      hf_odd (2 * r - j) (by omega) hmj_odd hmj_ge3
                    rw [Nat.mul_mod, Nat.even_iff.mp hev, mul_zero, Nat.zero_mod]
                rw [h1, Finset.sum_filter]
              have hmid_mod :
                  ((2 * r - 1).choose (r - 1) * f r (by omega) * f r (by omega)) % 2 =
                    (if Even r then (2 * r - 1).choose (r - 1) else 0) % 2 := by
                by_cases hre : Even r
                · rw [if_pos hre]
                  have ho : Odd (f r (by omega) * f r (by omega)) :=
                    (hf_even r (by omega) hre).mul (hf_even r (by omega) hre)
                  rw [Nat.mul_assoc, Nat.mul_mod, Nat.odd_iff.mp ho, mul_one, Nat.mod_mod]
                · rw [if_neg hre]
                  have hr_odd : Odd r := Nat.not_even_iff_odd.mp hre
                  have hr_ge3 : 3 ≤ r := by
                    rcases hr_odd with ⟨t, rfl⟩
                    omega
                  have hev : Even (f r (by omega)) := hf_odd r (by omega) hr_odd hr_ge3
                  rw [Nat.mul_mod, Nat.even_iff.mp hev, mul_zero, Nat.zero_mod]
              dsimp [e]
              rw [Nat.add_mod, hsum_mod, hmid_mod, ← Nat.add_mod]
            have hdouble :
                2 * ((∑ j ∈ (Finset.range r).filter Even, (2 * r).choose j) +
                    if Even r then (2 * r - 1).choose (r - 1) else 0) =
                  ∑ j ∈ (Finset.range (2 * r + 1)).filter Even, (2 * r).choose j := by
              have hfc := sum_symm_even r
                (fun j => if Even j then (2 * r).choose j else 0)
                (by
                  intro j hj
                  have hev_iff : Even (2 * r - j) ↔ Even j := by
                    constructor <;> intro h
                    · rcases h with ⟨t, ht⟩
                      exact ⟨r - t, by omega⟩
                    · rcases h with ⟨t, ht⟩
                      exact ⟨r - t, by omega⟩
                  by_cases hje : Even j
                  · rw [if_pos hje, if_pos (hev_iff.mpr hje), Nat.choose_symm hj]
                  · rw [if_neg hje, if_neg (fun h => hje (hev_iff.mp h))])
              rw [Finset.sum_filter, Finset.sum_filter]
              rw [hfc]
              by_cases hre : Even r
              · rw [if_pos hre, if_pos hre, hchoose]
                ring
              · rw [if_neg hre, if_neg hre]
                ring
            rw [sum_even_choose_two_mul r hr1] at hdouble
            have hpow : 2 ^ (2 * r - 1) = 2 * 2 ^ (2 * r - 2) := by
              have hexp : 2 * r - 1 = (2 * r - 2) + 1 := by omega
              rw [hexp, pow_succ]
              ring
            have hsum_val :
                (∑ j ∈ (Finset.range r).filter Even, (2 * r).choose j) +
                    (if Even r then (2 * r - 1).choose (r - 1) else 0) =
                  2 ^ (2 * r - 2) := by
              omega
            rw [Nat.even_iff, hmod, hsum_val]
            have hexp2 : 2 * r - 2 = (2 * r - 3) + 1 := by omega
            rw [hexp2, pow_succ]
            omega
        refine ⟨e, he_real, he_pos, ?_, fun _ _ => he_even⟩
        intro h
        rcases h with ⟨t, ht⟩
        omega
      · -- m = 2 * r + 1 (odd), so m + 1 = 2 * r + 2 is even
        have hm_eq : m = 2 * r + 1 := by omega
        have hS := sum_symm_odd r g (by simpa [hm_eq] using hg_symm)
        let e : ℕ := ∑ j ∈ Finset.range (r + 1), g j
        have h2e : ∑ j ∈ Finset.range (m + 1), g j = 2 * e := by
          have : m + 1 = 2 * r + 2 := by omega
          rw [this, hS]
        have he_real : iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 = (e : ℝ) := by
          have h1 : 2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 = ((2 * e : ℕ) : ℝ) := by
            rw [← h2e, ← hsum_real, hrec]
          push_cast at h1
          linarith
        have he_pos : 0 < e := by
          have h0mem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have hg0 : 0 < g 0 := by
            simp only [g, dif_pos (by omega : 0 ≤ m)]
            exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (hf_pos 0 (by omega)))
              (hf_pos (m - 0) (by omega))
          exact lt_of_lt_of_le hg0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem)
        have he_odd : Odd e := by
          by_cases hr0 : r = 0
          · -- r = 0, m = 1, e = g 0 = 1 * f 0 * f 1 = 1
            have hf0 : f 0 (by omega) = 1 := by
              have h0 := hf_eq 0 (by omega)
              rw [iteratedDeriv_secPlusTan_zero] at h0
              exact_mod_cast h0.symm
            have hf1 : f 1 (by omega) = 1 := by
              have h1 := hf_eq 1 (by omega)
              rw [iteratedDeriv_secPlusTan_one] at h1
              exact_mod_cast h1.symm
            have he1 : e = 1 := by
              dsimp [e]
              rw [hr0, Finset.range_one, Finset.sum_singleton]
              simp only [g, dif_pos (by omega : 0 ≤ m)]
              have hm1 : m = 1 := by omega
              have hfeq : f (m - 0) (by omega) = f 1 (by omega) := by congr 1
              rw [hf0, hfeq, hf1]
              simp [hm1]
            rw [he1]
            exact odd_one
          · -- r >= 1: j = 1 is odd, every other j in range (r + 1) is even
            have hr1 : 1 ≤ r := by omega
            have h1mem : 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
            rw [Nat.odd_iff]
            have hsum_mod : e % 2 = (∑ j ∈ Finset.range (r + 1), if j = 1 then 1 else 0) % 2 := by
              dsimp [e]
              rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjr : j < r + 1 := Finset.mem_range.mp hj
              have hjm : j ≤ m := by omega
              simp only [g, dif_pos hjm]
              by_cases hj1 : j = 1
              · subst hj1
                rw [if_pos rfl]
                have hf1 : f 1 hjm = 1 := by
                  have h1 := hf_eq 1 hjm
                  rw [iteratedDeriv_secPlusTan_one] at h1
                  exact_mod_cast h1.symm
                have h2r_even : Even (m - 1) := ⟨r, by omega⟩
                have ho1 : Odd (m.choose 1) := by
                  rw [Nat.choose_one_right, hm_eq]
                  exact ⟨r, by omega⟩
                have ho2 : Odd (f (m - 1) (by omega)) := hf_even (m - 1) (by omega) h2r_even
                rw [hf1, mul_one, Nat.odd_iff.mp (ho1.mul ho2)]
              · rw [if_neg hj1]
                by_cases hj0 : j = 0
                · subst hj0
                  have hm_odd : Odd (m - 0) := ⟨r, by omega⟩
                  have hm_ge3 : 3 ≤ m - 0 := by omega
                  have hev : Even (f (m - 0) (by omega)) :=
                    hf_odd (m - 0) (by omega) hm_odd hm_ge3
                  rw [Nat.mul_mod, Nat.even_iff.mp hev, mul_zero, Nat.zero_mod]
                · -- 2 <= j <= r, so m - j >= r + 1 >= 2; one of j, m - j is odd and >= 3
                  rcases Nat.even_or_odd j with hje | hjo
                  · have hmj_odd : Odd (m - j) := by
                      rcases hje with ⟨t, rfl⟩
                      exact ⟨r - t, by omega⟩
                    have hmj_ge3 : 3 ≤ m - j := by
                      rcases hmj_odd with ⟨t, ht⟩
                      omega
                    have hev : Even (f (m - j) (by omega)) :=
                      hf_odd (m - j) (by omega) hmj_odd hmj_ge3
                    rw [Nat.mul_mod, Nat.even_iff.mp hev, mul_zero, Nat.zero_mod]
                  · have hj_ge3 : 3 ≤ j := by
                      rcases hjo with ⟨t, ht⟩
                      omega
                    have hev : Even (f j hjm) := hf_odd j hjm hjo hj_ge3
                    rw [Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (f j hjm),
                      Nat.even_iff.mp hev, zero_mul, Nat.zero_mod, mul_zero, Nat.zero_mod]
            rw [hsum_mod, Finset.sum_ite_eq', if_pos h1mem]
        refine ⟨e, he_real, he_pos, fun _ => he_odd, ?_⟩
        intro h _
        rcases h with ⟨t, ht⟩
        omega

private lemma exists_euler_zigzag :
    ∃ E : ℕ → ℕ,
      E 0 = 1 ∧
      E 1 = 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) ∧
      (∀ m : ℕ, 0 < E m) ∧
      (∀ k : ℕ, Odd (E (2 * k))) ∧
      (∀ m : ℕ, iteratedDeriv m OMA.S_oeis_a099617.secPlusTan 0 = (E m : ℝ)) := by
  choose E hE_eq hE_pos hE_even _ using exists_nat_iteratedDeriv_secPlusTan
  refine ⟨E, ?_, ?_, ?_, hE_pos, fun k => hE_even (2 * k) ⟨k, by omega⟩, hE_eq⟩
  · have h := hE_eq 0
    rw [iteratedDeriv_secPlusTan_zero] at h
    exact_mod_cast h.symm
  · have h := hE_eq 1
    rw [iteratedDeriv_secPlusTan_one] at h
    exact_mod_cast h.symm
  · intro m hm
    have hrec := iteratedDeriv_secPlusTan_rec m hm
    simp_rw [hE_eq] at hrec
    exact_mod_cast hrec

private lemma nat_div_rat_den (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den = b / Nat.gcd a b := by
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
  have ha : a / d * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : b / d * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hb'_ne : b / d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hb_eq
    exact hb hb_eq.symm
  have hcop : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_eq : q = ((a / d : ℕ) : ℚ) / ((b / d : ℕ) : ℚ) := by
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    dsimp [q]
    conv_lhs => rw [← ha, ← hb_eq]
    push_cast
    exact mul_div_mul_right ((a / d : ℕ) : ℚ) ((b / d : ℕ) : ℚ) hd_q
  generalize ha' : a / d = a' at hcop hq_eq hb'_ne ⊢
  generalize hb' : b / d = b' at hcop hq_eq hb'_ne ⊢
  have hcross_q : (q.num : ℚ) * (b' : ℚ) = (a' : ℚ) * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (a' : ℚ) / (b' : ℚ) := by
      rw [Rat.num_div_den, hq_eq]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb'_q : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb'_ne
    exact (div_eq_div_iff hden_ne hb'_q).mp hnd
  have hcross_z : q.num * (b' : ℤ) = (a' : ℤ) * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    simpa [Int.cast_mul, Int.cast_natCast] using hcross_q
  have hcross_n : q.num.natAbs * b' = a' * q.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have h1 : b' ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have h2 : q.den ∣ b' :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a', by linarith⟩
  exact Nat.dvd_antisymm h2 h1

private lemma gcd_factorial_succ_eq_of_factorization {E n : ℕ} (hE : 0 < E)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n + 1 → E.factorization p ≤ (n.factorial).factorization p) :
    Nat.gcd E (n + 1).factorial = Nat.gcd E n.factorial := by
  have hne1 : Nat.gcd E (n + 1).factorial ≠ 0 :=
    Nat.gcd_ne_zero_left (Nat.ne_of_gt hE)
  have hne2 : Nat.gcd E n.factorial ≠ 0 :=
    Nat.gcd_ne_zero_left (Nat.ne_of_gt hE)
  apply Nat.eq_of_factorization_eq hne1 hne2
  intro p
  rw [Nat.factorization_gcd (Nat.ne_of_gt hE) (Nat.factorial_ne_zero _),
    Nat.factorization_gcd (Nat.ne_of_gt hE) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.inf_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply]
    by_cases hd : p ∣ n + 1
    · have hle := hval p hp hd
      omega
    · have h0 : (n + 1).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hd
      rw [h0, zero_add]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma rat_den_eq_mul_of_factorization {E n : ℕ} (hE : 0 < E)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n + 1 → E.factorization p ≤ (n.factorial).factorization p) :
    ((E : ℚ) / ((n + 1).factorial : ℚ)).den =
      (n + 1) * (((-1 : ℚ) ^ n * (E : ℚ)) / (n.factorial : ℚ)).den := by
  have hden2 :
      (((-1 : ℚ) ^ n * (E : ℚ)) / (n.factorial : ℚ)).den =
        ((E : ℚ) / (n.factorial : ℚ)).den := by
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, one_mul]
    · rw [hn.neg_one_pow, neg_one_mul, neg_div, Rat.den_neg_eq_den]
  rw [hden2, nat_div_rat_den E (n + 1).factorial (Nat.factorial_ne_zero _),
    nat_div_rat_den E n.factorial (Nat.factorial_ne_zero _),
    gcd_factorial_succ_eq_of_factorization hE hval,
    Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.gcd_dvd_right E n.factorial)]

def H1 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → p ≠ 2 → p ∣ k →
      (E (2 * k)).factorization p ≤ ((2 * k - 1).factorial).factorization p

def H2 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → p ∣ 2 * k + 1 →
      (E (2 * k + 1)).factorization p ≤ ((2 * k).factorial).factorization p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099617.main := by
  intro h1 h2 n
  obtain ⟨E, hE0, hE1, hErec, hEpos, hEeven_odd, hEderiv⟩ := exists_euler_zigzag
  refine ⟨(E (n + 1) : ℚ) / ((n + 1).factorial : ℚ),
    ((-1 : ℚ) ^ n * (E (n + 1) : ℚ)) / (n.factorial : ℚ), ?_, ?_, ?_⟩
  · push_cast
    rw [hEderiv (n + 1)]
  · push_cast
    have hstep := iteratedDeriv_secPlusTan_succ n
    rw [hEderiv (n + 1)] at hstep
    have hmul : (-1 : ℝ) ^ n * (E (n + 1) : ℝ) =
        iteratedDeriv n OMA.S_oeis_a099617.invOnePlusSin 0 := by
      rw [hstep, ← mul_assoc, ← mul_pow]
      simp
    rw [hmul]
  · refine rat_den_eq_mul_of_factorization (hEpos (n + 1)) ?_
    intro p hp hdvd
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have h2k : n + 1 = 2 * k := by omega
      have hn : n = 2 * k - 1 := by omega
      rw [h2k, hn]
      by_cases hp2 : p = 2
      · subst hp2
        have hndvd : ¬ (2 ∣ E (2 * k)) := by
          intro h2
          exact (Nat.not_even_iff_odd.mpr (hEeven_odd k)) (even_iff_two_dvd.mpr h2)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
      · have hpk : p ∣ k := by
          rw [h2k] at hdvd
          rcases hp.dvd_mul.mp hdvd with h2 | hpk
          · exfalso
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            exact hp2 this
          · exact hpk
        exact h1 E hE0 hE1 hErec k p hk1 hp hp2 hpk
    · by_cases hk0 : k = 0
      · exfalso
        have h1eq : n + 1 = 1 := by omega
        rw [h1eq] at hdvd
        exact hp.not_dvd_one hdvd
      · have hk1 : 1 ≤ k := by omega
        have hn : n = 2 * k := by omega
        have h2k1 : n + 1 = 2 * k + 1 := by omega
        rw [h2k1, hn]
        rw [h2k1] at hdvd
        exact h2 E hE0 hE1 hErec k p hk1 hp hdvd

end OMA.R_oeis_a099617_R1
