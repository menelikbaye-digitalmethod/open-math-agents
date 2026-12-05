import OMAStatements.S_mo_492157

namespace OMA.Aux_mo_492157

open Complex MeasureTheory Polynomial OMA.S_mo_492157

private noncomputable def oddPoly {n : ℕ} (a : Fin n → ℝ) : Polynomial ℂ :=
  ∑ k : Fin n, Polynomial.C (a k : ℂ) * Polynomial.X ^ (2 * k.val + 1)

private lemma oddPoly_eval_exp {n : ℕ} (a : Fin n → ℝ) (θ : ℝ) :
    (oddPoly a).eval (Complex.exp ((θ : ℂ) * I)) =
      (oddCosSum a θ : ℂ) + (oddSinSum a θ : ℂ) * I := by
  simp only [oddPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, oddCosSum, oddSinSum]
  have hterm : ∀ k : Fin n,
      (a k : ℂ) * Complex.exp ((θ : ℂ) * I) ^ (2 * k.val + 1) =
        ((a k * Real.cos (((2 * k.val + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) +
          ((a k * Real.sin (((2 * k.val + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I := by
    intro k
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * k.val + 1 : ℕ) : ℂ) * ((θ : ℂ) * I) =
        ((((2 * k.val + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    push_cast
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  rfl

private lemma oddPoly_natDegree {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (htop : a ⟨n - 1, by omega⟩ ≠ 0) :
    (oddPoly a).natDegree = 2 * n - 1 ∧ oddPoly a ≠ 0 := by
  have hcoeff_top : (oddPoly a).coeff (2 * n - 1) = (a ⟨n - 1, by omega⟩ : ℂ) := by
    simp only [oddPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]
    · intro k _ hkne
      have hk_val : k.val ≠ n - 1 := fun h => hkne (Fin.ext h)
      rw [if_neg (by omega)]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hne : oddPoly a ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_top
    exact htop (Complex.ofReal_eq_zero.mp hcoeff_top.symm)
  have hdeg_le : (oddPoly a).natDegree ≤ 2 * n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    simp only [oddPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (by omega)]
  have hle_deg : 2 * n - 1 ≤ (oddPoly a).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff_top]
    exact Complex.ofReal_ne_zero.mpr htop
  exact ⟨le_antisymm hdeg_le hle_deg, hne⟩

private lemma oddPoly_eval_conj {n : ℕ} (a : Fin n → ℝ) (z : ℂ) :
    (oddPoly a).eval (star z) = star ((oddPoly a).eval z) := by
  rw [Complex.star_def]
  simp only [oddPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, Complex.conj_ofReal]

private lemma oddPoly_deriv_eval_conj {n : ℕ} (a : Fin n → ℝ) (z : ℂ) :
    (Polynomial.derivative (oddPoly a)).eval (star z) =
      star ((Polynomial.derivative (oddPoly a)).eval z) := by
  rw [Complex.star_def, oddPoly, derivative_sum]
  simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    map_sum, map_mul, map_pow, map_natCast, Complex.conj_ofReal]

private lemma telescope_range (f : ℕ → ℝ) (z : ℂ) : ∀ m : ℕ,
    (1 - z ^ 2) * (∑ k ∈ Finset.range m, (f k : ℂ) * z ^ (2 * k + 1)) =
      (∑ k ∈ Finset.range m,
        ((if k = 0 then f 0 else f k - f (k - 1) : ℝ) : ℂ) * z ^ (2 * k + 1)) -
        (if m = 0 then 0 else (f (m - 1) : ℂ) * z ^ (2 * m + 1))
  | 0 => by simp
  | m + 1 => by
    have ih := telescope_range f z m
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    cases m with
    | zero =>
      simp only [Nat.zero_add, ↓reduceIte, mul_zero, pow_one, sub_zero, Nat.sub_self, one_ne_zero]
      ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Complex.ofReal_sub]
      generalize (∑ x ∈ Finset.range (k + 1),
        ((if x = 0 then f 0 else f x - f (x - 1) : ℝ) : ℂ) * z ^ (2 * x + 1)) = S
      ring

private lemma enestrom_kakeya {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (ha0 : ∀ k : Fin n, 0 ≤ a k) (hmono : Monotone a)
    (hstrict : ∀ (h : 2 ≤ n), a ⟨n - 2, by omega⟩ < a ⟨n - 1, by omega⟩)
    (hn1 : n = 1 → 0 < a ⟨0, hn⟩) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → (oddPoly a).eval z ≠ 0 := by
  have htop_pos : 0 < a ⟨n - 1, by omega⟩ := by
    by_cases h2 : 2 ≤ n
    · exact lt_of_le_of_lt (ha0 _) (hstrict h2)
    · have : n = 1 := by omega
      subst this
      exact hn1 rfl
  let f : ℕ → ℝ := fun k => if h : k < n then a ⟨k, h⟩ else 0
  let d : ℕ → ℝ := fun k => if k = 0 then f 0 else f k - f (k - 1)
  have hd_nonneg : ∀ k ∈ Finset.range n, 0 ≤ d k := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    by_cases h0 : k = 0
    · subst h0
      simp only [d, f, ↓reduceIte, hkn, ↓reduceDIte]
      exact ha0 _
    · have hk1 : k - 1 < n := by omega
      simp only [d, f, h0, ↓reduceIte, hkn, hk1, ↓reduceDIte]
      exact sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (by omega)))
  have hd_sum : ∑ k ∈ Finset.range n, d k = a ⟨n - 1, by omega⟩ := by
    have htel := telescope_range f 1 n
    simp only [one_pow, sub_self, zero_mul, mul_one,
      show n ≠ 0 by omega, ↓reduceIte] at htel
    have hsum_c : (∑ k ∈ Finset.range n, ((d k : ℝ) : ℂ)) = ((a ⟨n - 1, by omega⟩ : ℝ) : ℂ) := by
      have h1 := sub_eq_zero.mp htel.symm
      simpa [d, f, show n - 1 < n by omega] using h1
    have hre := congrArg Complex.re hsum_c
    simpa [Complex.re_sum] using hre
  have heval_f : ∀ z : ℂ, (oddPoly a).eval z = ∑ k ∈ Finset.range n, (f k : ℂ) * z ^ (2 * k + 1) := by
    intro z
    simp only [oddPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr k.isLt
    · intro k₁ k₂ _ _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro k _; simp [f, k.isLt]
  intro z hz hzero
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith
  have hid := telescope_range f z n
  rw [← heval_f z, hzero, mul_zero, if_neg (show n ≠ 0 by omega)] at hid
  have heq : (a ⟨n - 1, by omega⟩ : ℂ) * z ^ (2 * n + 1) =
      ∑ k ∈ Finset.range n, (d k : ℂ) * z ^ (2 * k + 1) := by
    have hfa : f (n - 1) = a ⟨n - 1, by omega⟩ := by simp [f, show n - 1 < n by omega]
    rw [← hfa]
    exact (eq_of_sub_eq_zero (by simpa [d] using hid.symm)).symm
  rcases lt_or_eq_of_le hz with hz_gt | hz_eq
  · have hnorm := congrArg norm heq
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg htop_pos.le] at hnorm
    have hle1 : ‖∑ k ∈ Finset.range n, (d k : ℂ) * z ^ (2 * k + 1)‖ ≤
        ∑ k ∈ Finset.range n, d k * ‖z‖ ^ (2 * k + 1) := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hd_nonneg k hk)]
    have hle2 : ∑ k ∈ Finset.range n, d k * ‖z‖ ^ (2 * k + 1) ≤
        ∑ k ∈ Finset.range n, d k * ‖z‖ ^ (2 * n - 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      refine mul_le_mul_of_nonneg_left ?_ (hd_nonneg k hk)
      exact pow_le_pow_right₀ hz (by omega)
    rw [← Finset.sum_mul, hd_sum] at hle2
    have hcmp : a ⟨n - 1, by omega⟩ * ‖z‖ ^ (2 * n + 1) ≤
        a ⟨n - 1, by omega⟩ * ‖z‖ ^ (2 * n - 1) := by
      linarith
    have hpow : ‖z‖ ^ (2 * n + 1) ≤ ‖z‖ ^ (2 * n - 1) := le_of_mul_le_mul_left hcmp htop_pos
    have hpow_lt : ‖z‖ ^ (2 * n - 1) < ‖z‖ ^ (2 * n + 1) :=
      pow_lt_pow_right₀ hz_gt (by omega)
    linarith
  · by_cases h2 : 2 ≤ n
    · by_cases hz2 : z ^ 2 = 1
      · have hodd : ∀ k : Fin n, z ^ (2 * k.val + 1) = z := by
          intro k
          rw [pow_add, pow_mul, hz2, one_pow, one_mul, pow_one]
        have hsum_pos : 0 < ∑ k : Fin n, a k :=
          lt_of_lt_of_le htop_pos
            (Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)))
        have hz_eval : (oddPoly a).eval z = (∑ k : Fin n, (a k : ℂ)) * z := by
          simp only [oddPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          simp_rw [hodd, ← Finset.sum_mul]
        rw [hz_eval] at hzero
        rcases mul_eq_zero.mp hzero with hsum0 | hz0
        · have hre : ∑ k : Fin n, a k = 0 := by
            have := congrArg Complex.re hsum0
            simpa [Complex.re_sum] using this
          linarith
        · exact hz_ne hz0
      · let w : ℂ := (z⁻¹) ^ 2
        have hw_norm : ‖w‖ = 1 := by simp [w, ← hz_eq]
        have hw_ne : w ≠ 1 := by
          intro hw1
          apply hz2
          have hinv : (z ^ 2)⁻¹ = 1 := by simpa [w, inv_pow] using hw1
          calc z ^ 2 = ((z ^ 2)⁻¹)⁻¹ := (inv_inv _).symm
          _ = 1⁻¹ := by rw [hinv]
          _ = 1 := inv_one
        have hdiv := congrArg (fun u : ℂ => u * (z⁻¹) ^ (2 * n + 1)) heq
        have hleft : ((a ⟨n - 1, by omega⟩ : ℂ) * z ^ (2 * n + 1)) * (z⁻¹) ^ (2 * n + 1) =
            (a ⟨n - 1, by omega⟩ : ℂ) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
        have hright : ∀ k ∈ Finset.range n,
            ((d k : ℂ) * z ^ (2 * k + 1)) * (z⁻¹) ^ (2 * n + 1) = (d k : ℂ) * w ^ (n - k) := by
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hpow : z ^ (2 * k + 1) * (z⁻¹) ^ (2 * n + 1) = w ^ (n - k) := by
            have hsplit : 2 * n + 1 = (2 * k + 1) + 2 * (n - k) := by omega
            have hinv_split : (z⁻¹) ^ (2 * n + 1) = (z⁻¹) ^ (2 * k + 1) * (z⁻¹) ^ (2 * (n - k)) := by
              rw [hsplit, pow_add]
            rw [hinv_split, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, one_mul,
              pow_mul]
          rw [mul_assoc, hpow]
        rw [hleft, Finset.sum_mul] at hdiv
        rw [Finset.sum_congr rfl hright] at hdiv
        have hre := congrArg Complex.re hdiv
        have hre_sum : ∑ k ∈ Finset.range n, d k * (w ^ (n - k)).re = a ⟨n - 1, by omega⟩ := by
          have h := hre.symm
          simpa [Complex.re_sum] using h
        have htop_d : 0 < d (n - 1) := by
          dsimp only [d, f]
          rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
          exact sub_pos.mpr (hstrict h2)
        have hterm_le : ∀ k ∈ Finset.range n, d k * (w ^ (n - k)).re ≤ d k := by
          intro k hk
          refine mul_le_of_le_one_right (hd_nonneg k hk) ?_
          exact (Complex.re_le_norm _).trans (by simp [hw_norm])
        have hstrict_term : d (n - 1) * (w ^ (n - (n - 1))).re < d (n - 1) := by
          have hw_re_lt : w.re < 1 := by
            refine lt_of_le_of_ne ((Complex.re_le_norm w).trans hw_norm.le) fun h => hw_ne ?_
            have him2 : w.im ^ 2 = 0 := by
              have hns := Complex.normSq_eq_norm_sq w
              rw [Complex.normSq_apply, h, hw_norm] at hns
              nlinarith
            have him0 : w.im = 0 := sq_eq_zero_iff.mp him2
            exact Complex.ext h him0
          have h1 : n - (n - 1) = 1 := by omega
          rw [h1, pow_one]
          exact mul_lt_of_lt_one_right htop_d hw_re_lt
        have hsum_lt : ∑ k ∈ Finset.range n, d k * (w ^ (n - k)).re < ∑ k ∈ Finset.range n, d k :=
          Finset.sum_lt_sum hterm_le ⟨n - 1, Finset.mem_range.mpr (by omega), hstrict_term⟩
        linarith
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      have : (oddPoly a).eval z = (a 0 : ℂ) * z := by simp [oddPoly]
      rw [this] at hzero
      rcases mul_eq_zero.mp hzero with ha | hz0
      · have ha' : a 0 = 0 := Complex.ofReal_eq_zero.mp ha
        have hpos0 : 0 < a 0 := by simpa using hn1 rfl
        linarith
      · exact hz_ne hz0

private lemma poly_log_deriv_aux :
    ∀ (s : Multiset ℂ) (c : ℂ) (z : ℂ), c ≠ 0 → (∀ r ∈ s, z ≠ r) →
      (Polynomial.derivative (Polynomial.C c * (s.map fun r => Polynomial.X - Polynomial.C r).prod)).eval z /
        (Polynomial.C c * (s.map fun r => Polynomial.X - Polynomial.C r).prod).eval z =
        (s.map fun r => (z - r)⁻¹).sum := by
  intro s
  induction s using Multiset.induction with
  | empty =>
    intro c z _ _
    simp
  | cons a s ih =>
    intro c z hc hne
    have ha : z ≠ a := hne a (Multiset.mem_cons_self a s)
    have hs : ∀ r ∈ s, z ≠ r := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
    let Q : Polynomial ℂ := Polynomial.C c * (s.map fun r => Polynomial.X - Polynomial.C r).prod
    have hQne : Q.eval z ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
      refine mul_ne_zero hc (Multiset.prod_ne_zero ?_)
      intro hx
      obtain ⟨r, hr, h0⟩ := Multiset.mem_map.mp hx
      exact hs r hr (sub_eq_zero.mp h0)
    have hprod : Polynomial.C c * ((a ::ₘ s).map fun r => Polynomial.X - Polynomial.C r).prod =
        (Polynomial.X - Polynomial.C a) * Q := by
      simp only [Q, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hprod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Multiset.map_cons, Multiset.sum_cons]
    have hih : (Polynomial.derivative Q).eval z / Q.eval z = (s.map fun r => (z - r)⁻¹).sum :=
      ih c z hc hs
    have hza : z - a ≠ 0 := sub_ne_zero.mpr ha
    rw [← hih]
    field_simp [hza, hQne]

private lemma oddPoly_log_deriv {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (ha0 : ∀ k : Fin n, 0 ≤ a k) (hmono : Monotone a)
    (hstrict : ∀ (h : 2 ≤ n), a ⟨n - 2, by omega⟩ < a ⟨n - 1, by omega⟩)
    (hn1 : n = 1 → 0 < a ⟨0, hn⟩) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (Polynomial.derivative (oddPoly a)).eval z / (oddPoly a).eval z =
      ((oddPoly a).roots.map fun r => (z - r)⁻¹).sum := by
  have htop_ne : a ⟨n - 1, by omega⟩ ≠ 0 := by
    by_cases h2 : 2 ≤ n
    · exact ne_of_gt (lt_of_le_of_lt (ha0 _) (hstrict h2))
    · have : n = 1 := by omega
      subst this
      exact ne_of_gt (hn1 rfl)
  obtain ⟨_, hPne⟩ := oddPoly_natDegree hn a htop_ne
  have hsp : (oddPoly a).Splits := IsAlgClosed.splits (oddPoly a)
  have hfac := hsp.eq_prod_roots
  have hlead : (oddPoly a).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hroots : ∀ r ∈ (oddPoly a).roots, z ≠ r := by
    intro r hr hzr
    have hr0 : (oddPoly a).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    exact enestrom_kakeya hn a ha0 hmono hstrict hn1 r (hzr ▸ hz) hr0
  conv_lhs => rw [hfac]
  exact poly_log_deriv_aux (oddPoly a).roots (oddPoly a).leadingCoeff z hlead hroots

private lemma integral_circle_term {r : ℂ} (hr : ‖r‖ < 1) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r) =
      (2 * Real.pi : ℂ) := by
  let f : ℕ → ℝ → ℂ := fun m t => r ^ m * Complex.exp (-(m : ℂ) * (t : ℂ) * I)
  have hsum_pt : ∀ t : ℝ,
      HasSum (fun m => f m t) (Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) := by
    intro t
    let e : ℂ := Complex.exp ((t : ℂ) * I)
    have he_norm : ‖e‖ = 1 := by simp [e, Complex.norm_exp_ofReal_mul_I]
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have hr_norm : ‖r * e⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, he_norm, inv_one, mul_one]
      exact hr
    have heq_val : e / (e - r) = (1 - r * e⁻¹)⁻¹ := by
      have hed : e - r = e * (1 - r * e⁻¹) := by
        rw [mul_sub, mul_one, mul_comm r e⁻¹, ← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]
      have hsub_ne : 1 - r * e⁻¹ ≠ 0 := by
        intro h0
        have h1 : r * e⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        rw [h1, norm_one] at hr_norm
        exact lt_irrefl _ hr_norm
      rw [hed, div_mul_eq_div_div, div_self he_ne, one_div]
    rw [heq_val]
    have hgeom := hasSum_geometric_of_norm_lt_one hr_norm
    have hfun : (fun m : ℕ => (r * e⁻¹) ^ m) = fun m : ℕ => f m t := by
      ext m
      dsimp only [f]
      rw [mul_pow]
      congr 1
      dsimp only [e]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      ring
    exact hfun ▸ hgeom
  have hcont : ∀ m : ℕ, Continuous (f m) := fun m => by
    dsimp only [f]
    fun_prop
  have hnorm_sum : ∑' m : ℕ,
      ∫⁻ (t : ℝ) in Set.Ioc (-Real.pi) Real.pi, ‖f m t‖ₑ ≠ ⊤ := by
    have hle : ∀ m : ℕ,
        ∫⁻ (t : ℝ) in Set.Ioc (-Real.pi) Real.pi, ‖f m t‖ₑ ≤
          ENNReal.ofReal (2 * Real.pi) * ‖r‖ₑ ^ m := by
      intro m
      have hconst : ∀ t : ℝ, ‖f m t‖ₑ = ‖r‖ₑ ^ m := by
        intro t
        have he_norm : ‖Complex.exp (-(m : ℂ) * (t : ℂ) * I)‖ = 1 := by
          have : -(m : ℂ) * (t : ℂ) * I = ((-(m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [← ofReal_norm, norm_mul, norm_pow, he_norm, mul_one,
          ENNReal.ofReal_pow (norm_nonneg r), ofReal_norm]
      simp_rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, two_mul]
      rw [mul_comm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hlt1 : ‖r‖ₑ < 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hr
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne'
  have htsum_eq : ∫ t in (-Real.pi)..Real.pi,
      Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r) =
      ∑' m : ℕ, ∫ t in (-Real.pi)..Real.pi, f m t := by
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    have hpt : (fun t : ℝ => Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) =
        fun t : ℝ => ∑' m : ℕ, f m t := funext fun t => (hsum_pt t).tsum_eq.symm
    rw [hpt]
    exact MeasureTheory.integral_tsum (fun m => (hcont m).aestronglyMeasurable) hnorm_sum
  rw [htsum_eq, tsum_eq_single 0]
  · simp [f, sub_neg_eq_add, two_mul]
  · intro m hm
    have hmc : -(m : ℂ) * I ≠ 0 := by
      simp [hm]
    let g : ℝ → ℂ := fun x => r ^ m * Complex.exp (-(m : ℂ) * (x : ℂ) * I) / (-(m : ℂ) * I)
    have hder : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt g (f m t) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => -(m : ℂ) * (x : ℂ) * I) (-(m : ℂ) * I) t := by
        have h1 : HasDerivAt (fun x : ℝ => (-(m : ℂ) * I) * (x : ℂ)) (-(m : ℂ) * I) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(m : ℂ) * I)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have hmul_d := ((hlin.cexp).const_mul (r ^ m)).div_const (-(m : ℂ) * I)
      refine hmul_d.congr_deriv ?_
      dsimp only [f]
      field_simp [hmc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hcont m).intervalIntegrable (-Real.pi) Real.pi)]
    have h1 : Complex.exp (-(m : ℂ) * (Real.pi : ℂ) * I) = (-1 : ℂ) ^ m := by
      have : -(m : ℂ) * (Real.pi : ℂ) * I = (m : ℂ) * (-((Real.pi : ℂ) * I)) := by ring
      rw [this, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    have h2 : Complex.exp (-(m : ℂ) * ((-Real.pi : ℝ) : ℂ) * I) = (-1 : ℂ) ^ m := by
      have : -(m : ℂ) * ((-Real.pi : ℝ) : ℂ) * I = (m : ℂ) * ((Real.pi : ℂ) * I) := by push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    dsimp only [g]
    rw [h1, h2, sub_self]

end OMA.Aux_mo_492157

open Complex MeasureTheory Polynomial OMA.S_mo_492157 OMA.Aux_mo_492157 in
theorem OMA.solution : type_of% @OMA.S_mo_492157.main := by
  intro n hn a ha0 hmono hstrict hn1
  have htop_pos : 0 < a ⟨n - 1, by omega⟩ := by
    by_cases h2 : 2 ≤ n
    · exact lt_of_le_of_lt (ha0 _) (hstrict h2)
    · have : n = 1 := by omega
      subst this
      exact hn1 rfl
  have htop_ne : a ⟨n - 1, by omega⟩ ≠ 0 := ne_of_gt htop_pos
  have hdeg : (oddPoly a).natDegree = 2 * n - 1 := (oddPoly_natDegree hn a htop_ne).1
  have hroots_card : (oddPoly a).roots.card = 2 * n - 1 := by
    rw [← (IsAlgClosed.splits (oddPoly a)).natDegree_eq_card_roots, hdeg]
  have hroots_lt : ∀ r ∈ (oddPoly a).roots, ‖r‖ < 1 := by
    intro r hr
    by_contra hge
    push Not at hge
    exact enestrom_kakeya hn a ha0 hmono hstrict hn1 r hge (Polynomial.isRoot_of_mem_roots hr)
  let G : ℝ → ℂ := fun t =>
    Complex.exp ((t : ℂ) * I) * (Polynomial.derivative (oddPoly a)).eval (Complex.exp ((t : ℂ) * I)) /
      (oddPoly a).eval (Complex.exp ((t : ℂ) * I))
  have hP_ne_circle : ∀ t : ℝ, (oddPoly a).eval (Complex.exp ((t : ℂ) * I)) ≠ 0 := fun t =>
    enestrom_kakeya hn a ha0 hmono hstrict hn1 _ (by simp [Complex.norm_exp_ofReal_mul_I])
  have hG_cont : Continuous G := by
    refine Continuous.div ?_ ?_ hP_ne_circle <;> fun_prop
  have hG_eq : ∀ t : ℝ,
      G t = ((oddPoly a).roots.map fun r =>
        Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum := by
    intro t
    dsimp only [G]
    rw [mul_div_assoc, oddPoly_log_deriv hn a ha0 hmono hstrict hn1 _
      (by simp [Complex.norm_exp_ofReal_mul_I]), ← Multiset.sum_map_mul_left]
    congr 1
  have hG_re_pos : ∀ t : ℝ, 0 < (G t).re := by
    intro t
    rw [hG_eq t, ← Complex.reCLM_apply]
    change 0 < (Complex.reCLM.toAddMonoidHom ((oddPoly a).roots.map fun r =>
      Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum)
    rw [AddMonoidHom.map_multiset_sum, Multiset.map_map]
    have hmap_rfl : ((oddPoly a).roots.map (⇑Complex.reCLM.toAddMonoidHom ∘ fun r =>
        Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r))) =
        (oddPoly a).roots.map (fun r =>
          (Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).re) := rfl
    rw [hmap_rfl]
    have hpos_term : ∀ x ∈ (oddPoly a).roots.map (fun r =>
        (Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).re), 0 < x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      have hlt1 : ‖r‖ < 1 := hroots_lt r hr
      let e : ℂ := Complex.exp ((t : ℂ) * I)
      have he1 : ‖e‖ = 1 := by simp [e, Complex.norm_exp_ofReal_mul_I]
      have hed0 : e - r ≠ 0 := by
        intro h0
        have := sub_eq_zero.mp h0
        rw [← this, he1] at hlt1
        exact lt_irrefl 1 hlt1
      have hdiv_re : (e / (e - r)).re = (e * star (e - r)).re / ‖e - r‖ ^ 2 := by
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        simp [mul_div_assoc]
        ring
      rw [hdiv_re]
      refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hed0))
      have hestar : e * star e = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he1, one_pow,
          Complex.ofReal_one]
      have hnum : (e * star (e - r)).re = 1 - (e * star r).re := by
        rw [star_sub, mul_sub, hestar]
        simp
      rw [hnum]
      have hle : (e * star r).re ≤ ‖r‖ := by
        refine (Complex.re_le_norm _).trans_eq ?_
        rw [norm_mul, he1, one_mul, norm_star]
      linarith
    have hmap_ne : ((oddPoly a).roots.map fun r =>
        (Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).re) ≠ 0 := by
      intro h0
      have hcard0 := congrArg Multiset.card h0
      simp [hroots_card] at hcard0
      omega
    have hms_pos : ∀ (s : Multiset ℝ), (∀ x ∈ s, 0 < x) → s ≠ 0 → 0 < s.sum := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _ h; exact absurd rfl h
      | cons a s ih =>
        intro hpos _
        by_cases hs : s = 0
        · subst hs; simp [hpos a (Multiset.mem_cons_self _ _)]
        · rw [Multiset.sum_cons]
          exact add_pos (hpos a (Multiset.mem_cons_self _ _))
            (ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) hs)
    exact hms_pos _ hpos_term hmap_ne
  let Φ : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, I * G t
  let ψ : ℝ → ℝ := fun θ => (Φ θ).im
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (I * G θ) θ := by
    intro θ
    have hc : Continuous (fun t : ℝ => I * G t) := continuous_const.mul hG_cont
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 θ)
      (hc.stronglyMeasurableAtFilter volume (nhds θ))
      hc.continuousAt
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ ((G θ).re) θ := fun θ =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hΦ_deriv θ)).congr_deriv
      (by simp [Complex.imCLM_apply])
  have hR_val : ∀ θ : ℝ,
      (oddPoly a).eval (Complex.exp ((θ : ℂ) * I)) =
        ((∑ k : Fin n, a k : ℝ) : ℂ) * Complex.exp (Φ θ) := by
    intro θ
    let h : ℝ → ℂ := fun t => (oddPoly a).eval (Complex.exp ((t : ℂ) * I)) * Complex.exp (-Φ t)
    have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
      intro t
      have hexp_d : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I))
          (Complex.exp ((t : ℂ) * I) * I) t :=
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I :
          HasDerivAt (fun x : ℝ => (x : ℂ) * I) I t).cexp
      have hP_d : HasDerivAt (fun x : ℝ => (oddPoly a).eval (Complex.exp ((x : ℂ) * I)))
          ((Polynomial.derivative (oddPoly a)).eval (Complex.exp ((t : ℂ) * I)) *
            (Complex.exp ((t : ℂ) * I) * I)) t :=
        (Polynomial.hasDerivAt (oddPoly a) _).comp t hexp_d
      have hE_d : HasDerivAt (fun x : ℝ => Complex.exp (-Φ x))
          (Complex.exp (-Φ t) * (-(I * G t))) t :=
        (hΦ_deriv t).neg.cexp
      refine (hP_d.mul hE_d).congr_deriv ?_
      have hGt : G t = Complex.exp ((t : ℂ) * I) *
          (Polynomial.derivative (oddPoly a)).eval (Complex.exp ((t : ℂ) * I)) /
            (oddPoly a).eval (Complex.exp ((t : ℂ) * I)) := rfl
      rw [hGt]
      have hp0 := hP_ne_circle t
      field_simp [hp0]
      ring
    have hconst : h θ = h 0 := is_const_of_deriv_eq_zero (fun t => (hh_deriv t).differentiableAt)
      (fun t => (hh_deriv t).deriv) θ 0
    have h0_val : h 0 = ((∑ k : Fin n, a k : ℝ) : ℂ) := by
      simp [h, Φ, oddPoly, Polynomial.eval_finsetSum]
    rw [h0_val] at hconst
    calc (oddPoly a).eval (Complex.exp ((θ : ℂ) * I))
        = h θ * Complex.exp (Φ θ) := by
          simp only [h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = ((∑ k : Fin n, a k : ℝ) : ℂ) * Complex.exp (Φ θ) := by rw [hconst]
  let R : ℝ → ℝ := fun θ => (∑ k : Fin n, a k) * Real.exp (Φ θ).re
  have hR_pos : ∀ θ : ℝ, 0 < R θ := by
    intro θ
    have hsum_pos : 0 < ∑ k : Fin n, a k := lt_of_lt_of_le htop_pos
      (Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)))
    exact mul_pos hsum_pos (Real.exp_pos _)
  have huv_eq : ∀ θ : ℝ,
      oddCosSum a θ = R θ * Real.cos (ψ θ) ∧ oddSinSum a θ = R θ * Real.sin (ψ θ) := by
    intro θ
    have hpe := hR_val θ
    rw [oddPoly_eval_exp] at hpe
    have hexp : Complex.exp (Φ θ) =
        ((Real.exp (Φ θ).re * Real.cos (ψ θ) : ℝ) : ℂ) +
          ((Real.exp (Φ θ).re * Real.sin (ψ θ) : ℝ) : ℂ) * I := by
      have hre_im : Φ θ = ((Φ θ).re : ℂ) + ((ψ θ : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [ψ]
      conv_lhs => rw [hre_im, Complex.exp_add, Complex.exp_ofReal_mul_I]
      simp only [← Complex.ofReal_exp, Complex.ofReal_mul]
      ring
    rw [hexp] at hpe
    have hre := congrArg Complex.re hpe
    have him := congrArg Complex.im hpe
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_one, zero_add] at hre him
    exact ⟨by simpa [R, mul_assoc] using hre, by simpa [R, mul_assoc] using him⟩
  have hψ_0 : ψ 0 = 0 := by simp [ψ, Φ]
  have hψ_pi : ψ Real.pi = ((2 * n - 1 : ℕ) : ℝ) * Real.pi := by
    have hG_even : ∀ t : ℝ, (G (-t)).re = (G t).re := by
      intro t
      have hexp_neg : Complex.exp ((-t : ℝ) * I) = star (Complex.exp ((t : ℂ) * I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp
      have hGc : G (-t) = star (G t) := by
        dsimp only [G]
        push_cast
        rw [show (-(t : ℂ)) * I = ((-t : ℝ) : ℂ) * I by push_cast; ring, hexp_neg,
          oddPoly_eval_conj, oddPoly_deriv_eval_conj]
        simp
      rw [hGc, Complex.star_def, Complex.conj_re]
    have hψ_val : ψ Real.pi = ∫ t in (0 : ℝ)..Real.pi, (G t).re := by
      dsimp only [ψ, Φ]
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm
        (show IntervalIntegrable (fun t : ℝ => I * G t) volume 0 Real.pi from
          (continuous_const.mul hG_cont).intervalIntegrable 0 Real.pi)
      rw [← Complex.imCLM_apply (∫ t in (0 : ℝ)..Real.pi, I * G t), ← hcomm]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [Complex.imCLM_apply]
    have hhalf : ∫ t in (-Real.pi)..0, (G t).re = ψ Real.pi := by
      have h := intervalIntegral.integral_comp_neg (fun t => (G t).re) (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero] at h
      simp_rw [hG_even] at h
      exact h.symm.trans hψ_val.symm
    have hG_re_cont : Continuous (fun t : ℝ => (G t).re) := Complex.continuous_re.comp hG_cont
    have hfull_re : ∫ t in (-Real.pi)..Real.pi, (G t).re = 2 * ψ Real.pi := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hG_re_cont.intervalIntegrable (-Real.pi) 0)
        (hG_re_cont.intervalIntegrable 0 Real.pi),
        hhalf, hψ_val, two_mul]
    have hfull_c : ∫ t in (-Real.pi)..Real.pi, G t = ((2 * n - 1 : ℕ) : ℂ) * (2 * Real.pi) := by
      have hG_fun : G = fun t : ℝ => ((oddPoly a).roots.map fun r =>
          Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum := funext hG_eq
      rw [hG_fun]
      have hli : ∀ r ∈ (oddPoly a).roots,
          IntervalIntegrable (fun t : ℝ =>
            Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) volume (-Real.pi) Real.pi := by
        intro r hr
        refine Continuous.intervalIntegrable ?_ _ _
        refine Continuous.div (by fun_prop) (by fun_prop) fun t h0 => ?_
        have hlt1 := hroots_lt r hr
        rw [← sub_eq_zero.mp h0, Complex.norm_exp_ofReal_mul_I] at hlt1
        exact lt_irrefl 1 hlt1
      have hs_ii : ∀ (s : Multiset ℂ),
          (∀ r ∈ s, IntervalIntegrable (fun t : ℝ =>
            Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) volume (-Real.pi) Real.pi) →
          IntervalIntegrable (fun t : ℝ =>
            (s.map fun r => Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum)
            volume (-Real.pi) Real.pi := by
        intro s
        induction s using Multiset.induction with
        | empty => intro _; simp
        | cons r₁ s₁ ihs =>
          intro hs
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (hs r₁ (Multiset.mem_cons_self _ _)).add
            (ihs fun r₂ hr₂ => hs r₂ (Multiset.mem_cons_of_mem hr₂))
      have hsum_int : ∀ (s : Multiset ℂ),
          (∀ r ∈ s, IntervalIntegrable (fun t : ℝ =>
            Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) volume (-Real.pi) Real.pi) →
          ∫ t in (-Real.pi)..Real.pi,
            (s.map fun r => Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum =
          (s.map fun r => ∫ t in (-Real.pi)..Real.pi,
            Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)).sum := by
        intro s
        induction s using Multiset.induction with
        | empty => intro _; simp
        | cons r s' ih =>
          intro hs
          have hs' : ∀ r' ∈ s', IntervalIntegrable (fun t : ℝ =>
              Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r')) volume (-Real.pi) Real.pi :=
            fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
          have hsum_ii := hs_ii s' hs'
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [intervalIntegral.integral_add (hs r (Multiset.mem_cons_self _ _)) hsum_ii, ih hs']
      rw [hsum_int (oddPoly a).roots hli]
      have hmap : ((oddPoly a).roots.map fun r => ∫ t in (-Real.pi)..Real.pi,
            Complex.exp ((t : ℂ) * I) / (Complex.exp ((t : ℂ) * I) - r)) =
          Multiset.replicate (2 * n - 1) (2 * (Real.pi : ℂ)) := by
        refine Multiset.eq_replicate.mpr ⟨by simp [hroots_card], ?_⟩
        rintro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact integral_circle_term (hroots_lt r hr)
      rw [hmap, Multiset.sum_replicate, nsmul_eq_mul]
    have hfull_re2 : ∫ t in (-Real.pi)..Real.pi, (G t).re = ((2 * n - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hre_c := Complex.reCLM.intervalIntegral_comp_comm
        (show IntervalIntegrable G volume (-Real.pi) Real.pi from
          hG_cont.intervalIntegrable (-Real.pi) Real.pi)
      rw [Complex.reCLM_apply, hfull_c] at hre_c
      simpa [Complex.reCLM_apply] using hre_c
    linarith
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun θ => (hψ_deriv θ).continuousAt
  have hψ_strict : StrictMono ψ := strictMono_of_deriv_pos fun θ => by
    rw [(hψ_deriv θ).deriv]
    exact hG_re_pos θ
  have hψ_inj : Set.InjOn ψ (Set.Ico (0 : ℝ) Real.pi) :=
    StrictMonoOn.injOn fun _ _ _ _ h => hψ_strict h
  have hψ_bij : Set.BijOn ψ (Set.Ico (0 : ℝ) Real.pi)
      (Set.Ico (0 : ℝ) (((2 * n - 1 : ℕ) : ℝ) * Real.pi)) := by
    refine ⟨?_, hψ_inj, ?_⟩
    · rintro θ ⟨h0, hpi⟩
      exact ⟨hψ_0 ▸ hψ_strict.monotone h0, hψ_pi ▸ hψ_strict hpi⟩
    · rintro y ⟨hy0, hymax⟩
      rcases eq_or_lt_of_le hy0 with rfl | hy_pos
      · exact ⟨0, Set.left_mem_Ico.mpr Real.pi_pos, hψ_0⟩
      · have hy_mem : y ∈ Set.Ioo (ψ 0) (ψ Real.pi) := by
          rw [hψ_0, hψ_pi]
          exact ⟨hy_pos, hymax⟩
        obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
          intermediate_value_Ioo Real.pi_pos.le hψ_cont.continuousOn hy_mem
        exact ⟨θ, ⟨hθ_mem.1.le, hθ_mem.2⟩, hθ_eq⟩
  have hR_deriv : ∀ θ : ℝ, HasDerivAt R (R θ * (I * G θ).re) θ := by
    intro θ
    have hre : HasDerivAt (fun x => (Φ x).re) (I * G θ).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hΦ_deriv θ)
    have hexp := (Real.hasDerivAt_exp (Φ θ).re).comp θ hre
    simpa [R, mul_assoc] using hexp.const_mul (∑ k : Fin n, a k)
  let Y_cos : Set ℝ := {y ∈ Set.Ico (0 : ℝ) (((2 * n - 1 : ℕ) : ℝ) * Real.pi) | Real.cos y = 0}
  let Y_sin : Set ℝ := {y ∈ Set.Ico (0 : ℝ) (((2 * n - 1 : ℕ) : ℝ) * Real.pi) | Real.sin y = 0}
  have hZ_cos_img : ψ '' {θ ∈ Set.Ico (0 : ℝ) Real.pi | oddCosSum a θ = 0} = Y_cos := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Y_cos]
    constructor
    · rintro ⟨θ, ⟨hθ, hu⟩, rfl⟩
      refine ⟨hψ_bij.mapsTo hθ, ?_⟩
      rw [(huv_eq θ).1, mul_eq_zero] at hu
      exact hu.resolve_left (hR_pos θ).ne'
    · rintro ⟨hy, hcos⟩
      obtain ⟨θ, hθ, rfl⟩ := hψ_bij.surjOn hy
      refine ⟨θ, ⟨hθ, ?_⟩, rfl⟩
      rw [(huv_eq θ).1, hcos, mul_zero]
  have hZ_sin_img : ψ '' {θ ∈ Set.Ico (0 : ℝ) Real.pi | oddSinSum a θ = 0} = Y_sin := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Y_sin]
    constructor
    · rintro ⟨θ, ⟨hθ, hv⟩, rfl⟩
      refine ⟨hψ_bij.mapsTo hθ, ?_⟩
      rw [(huv_eq θ).2, mul_eq_zero] at hv
      exact hv.resolve_left (hR_pos θ).ne'
    · rintro ⟨hy, hsin⟩
      obtain ⟨θ, hθ, rfl⟩ := hψ_bij.surjOn hy
      refine ⟨θ, ⟨hθ, ?_⟩, rfl⟩
      rw [(huv_eq θ).2, hsin, mul_zero]
  have hY_cos_card : Y_cos.ncard = 2 * n - 1 := by
    let g : Fin (2 * n - 1) → ℝ := fun k => ((2 * k.val + 1 : ℕ) : ℝ) * Real.pi / 2
    have hrange : Y_cos = Set.range g := by
      ext y
      simp only [Y_cos, Set.mem_ofPred_eq, Set.mem_range, g]
      constructor
      · rintro ⟨⟨hy0, hymax⟩, hcos⟩
        obtain ⟨m, rfl⟩ := Real.cos_eq_zero_iff.mp hcos
        have hm0 : 0 ≤ m := by
          by_contra hm_lt
          have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hm_lt)
          nlinarith [Real.pi_pos]
        have hm_lt : m < ((2 * n - 1 : ℕ) : ℤ) := by
          by_contra hm_ge
          have hm1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast not_lt.mp hm_ge
          nlinarith [Real.pi_pos]
        refine ⟨⟨m.toNat, by omega⟩, ?_⟩
        have hm_eq : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
        push_cast
        rw [hm_eq]
      · rintro ⟨k, rfl⟩
        refine ⟨⟨?_, ?_⟩, Real.cos_eq_zero_iff.mpr ⟨(k.val : ℤ), by push_cast; ring⟩⟩
        · positivity
        · have hk : ((k.val : ℝ) + 1) ≤ ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
          push_cast
          nlinarith [Real.pi_pos]
    have hinj : Function.Injective g := by
      intro k₁ k₂ hk
      dsimp only [g] at hk
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : ((2 * k₁.val + 1 : ℕ) : ℝ) = ((2 * k₂.val + 1 : ℕ) : ℝ) := by
        nlinarith [Real.pi_pos]
      have h2 : 2 * k₁.val + 1 = 2 * k₂.val + 1 := by exact_mod_cast h1
      exact Fin.ext (by omega)
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hY_sin_card : Y_sin.ncard = 2 * n - 1 := by
    let g : Fin (2 * n - 1) → ℝ := fun k => (k.val : ℝ) * Real.pi
    have hrange : Y_sin = Set.range g := by
      ext y
      simp only [Y_sin, Set.mem_ofPred_eq, Set.mem_range, g]
      constructor
      · rintro ⟨⟨hy0, hymax⟩, hsin⟩
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.mp hsin
        have hm0 : 0 ≤ m := by
          by_contra hm_lt
          have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hm_lt)
          nlinarith [Real.pi_pos]
        have hm_lt : m < ((2 * n - 1 : ℕ) : ℤ) := by
          by_contra hm_ge
          have hm1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast not_lt.mp hm_ge
          nlinarith [Real.pi_pos]
        refine ⟨⟨m.toNat, by omega⟩, ?_⟩
        have hm_eq : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
        rw [hm_eq]
      · rintro ⟨k, rfl⟩
        refine ⟨⟨?_, ?_⟩, Real.sin_eq_zero_iff.mpr ⟨(k.val : ℤ), by push_cast; ring⟩⟩
        · positivity
        · have hk : (k.val : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
          nlinarith [Real.pi_pos]
    have hinj : Function.Injective g := by
      intro k₁ k₂ hk
      dsimp only [g] at hk
      have h1 : (k₁.val : ℝ) = (k₂.val : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hk
      exact Fin.ext (by exact_mod_cast h1)
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← (hψ_inj.mono (fun _ h => h.1)).ncard_image, hZ_cos_img, hY_cos_card]
  · intro θ _ hu
    have hcos0 : Real.cos (ψ θ) = 0 := by
      rw [(huv_eq θ).1, mul_eq_zero] at hu
      exact hu.resolve_left (hR_pos θ).ne'
    have hfun : oddCosSum a = fun x => R x * Real.cos (ψ x) := funext fun x => (huv_eq x).1
    have hd : HasDerivAt (oddCosSum a)
        ((R θ * (I * G θ).re) * Real.cos (ψ θ) + R θ * (-Real.sin (ψ θ) * (G θ).re)) θ := by
      rw [hfun]
      exact (hR_deriv θ).mul ((Real.hasDerivAt_cos (ψ θ)).comp θ (hψ_deriv θ))
    rw [hd.deriv, hcos0, mul_zero, zero_add]
    have hsin_ne : Real.sin (ψ θ) ≠ 0 := by
      have hsq := Real.sin_sq_add_cos_sq (ψ θ)
      rw [hcos0] at hsq
      intro hs0
      rw [hs0] at hsq
      norm_num at hsq
    exact mul_ne_zero (hR_pos θ).ne' (mul_ne_zero (neg_ne_zero.mpr hsin_ne) (hG_re_pos θ).ne')
  · rw [← (hψ_inj.mono (fun _ h => h.1)).ncard_image, hZ_sin_img, hY_sin_card]
  · intro θ _ hv
    have hsin0 : Real.sin (ψ θ) = 0 := by
      rw [(huv_eq θ).2, mul_eq_zero] at hv
      exact hv.resolve_left (hR_pos θ).ne'
    have hfun : oddSinSum a = fun x => R x * Real.sin (ψ x) := funext fun x => (huv_eq x).2
    have hd : HasDerivAt (oddSinSum a)
        ((R θ * (I * G θ).re) * Real.sin (ψ θ) + R θ * (Real.cos (ψ θ) * (G θ).re)) θ := by
      rw [hfun]
      exact (hR_deriv θ).mul ((Real.hasDerivAt_sin (ψ θ)).comp θ (hψ_deriv θ))
    rw [hd.deriv, hsin0, mul_zero, zero_add]
    have hcos_ne : Real.cos (ψ θ) ≠ 0 := by
      have hsq := Real.sin_sq_add_cos_sq (ψ θ)
      rw [hsin0] at hsq
      intro hc0
      rw [hc0] at hsq
      norm_num at hsq
    exact mul_ne_zero (hR_pos θ).ne' (mul_ne_zero hcos_ne (hG_re_pos θ).ne')
