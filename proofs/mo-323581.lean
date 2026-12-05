import OMAStatements.S_mo_323581

-- Problem: On the prime spectrum of R[[X]] when the prime spectrum of R is Noetherian
-- Credit: @mjsechrest2
-- Counterexample: R = ℚ[X_{m,n} : m, n ∈ ℕ] / (X_{m,n}^2).
-- R has only two radical ideals (the unique maximal ideal of nilpotents and ⊤), so HasACCRadical R.
-- In R[[T]], the radical ideals I_N = √(f_0, ..., f_{N-1}) where f_m = ∑_n X_{m,n} T^n form a
-- strictly ascending infinite chain (f_N ∉ I_N because the coefficient of T^{k(k-1)/2} in f_N^k
-- has coefficient ≥ 1 at the squarefree monomial ∏_{i < k} X_{N, i}).

namespace OMA.Mo323581Proof

open MvPolynomial PowerSeries

abbrev P := MvPolynomial (ℕ × ℕ) ℚ

noncomputable def sqIdeal : Ideal P :=
  Ideal.span (Set.range fun p : ℕ × ℕ => (MvPolynomial.X p : P) ^ 2)

abbrev R := P ⧸ sqIdeal

noncomputable def mkR : P →+* R := Ideal.Quotient.mk sqIdeal

noncomputable def ev0P : P →+* ℚ := MvPolynomial.eval (fun _ => (0 : ℚ))

lemma sqIdeal_le_ker_ev0P : sqIdeal ≤ RingHom.ker ev0P := by
  rw [sqIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  simp [RingHom.mem_ker, ev0P]

noncomputable def ev0R : R →+* ℚ :=
  Ideal.Quotient.lift sqIdeal ev0P (fun _ ha => sqIdeal_le_ker_ev0P ha)

lemma ev0R_mkR (p : P) : ev0R (mkR p) = ev0P p := rfl

lemma mkR_X_sq (p : ℕ × ℕ) : (mkR (MvPolynomial.X p)) ^ 2 = 0 := by
  rw [← map_pow, mkR, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨p, rfl⟩

lemma monomial_mem_of_ne_zero {J : Ideal R} (hJ : J.IsRadical)
    (d : (ℕ × ℕ) →₀ ℕ) (hd : d ≠ 0) (c : ℚ) :
    mkR (MvPolynomial.monomial d c) ∈ J := by
  have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  obtain ⟨p, hp⟩ := hsupp
  have hpos : 1 ≤ d p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  have hdecomp : d = (d - Finsupp.single p 1) + Finsupp.single p 1 := by
    ext q
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hmul : MvPolynomial.monomial d c =
      MvPolynomial.monomial (d - Finsupp.single p 1) c * MvPolynomial.X p := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← hdecomp]
  rw [hmul, map_mul]
  have hx : mkR (MvPolynomial.X p) ∈ J := hJ ⟨2, by rw [mkR_X_sq]; exact J.zero_mem⟩
  exact J.mul_mem_left _ hx

lemma ker_ev0R_le_of_isRadical {J : Ideal R} (hJ : J.IsRadical) :
    RingHom.ker ev0R ≤ J := by
  intro r hr
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  change ev0P q = 0 at hr
  have hq : q = ∑ d ∈ q.support, MvPolynomial.monomial d (MvPolynomial.coeff d q) :=
    q.as_sum
  have h0 : MvPolynomial.coeff 0 q = 0 := by
    have hev : ev0P q = MvPolynomial.coeff 0 q := by
      conv_lhs => rw [hq]
      rw [map_sum, Finset.sum_eq_single (0 : (ℕ × ℕ) →₀ ℕ)]
      · simp [ev0P]
      · intro d _ hd0
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hpos : d p ≠ 0 := Finsupp.mem_support_iff.mp hp
        rw [ev0P, MvPolynomial.eval_monomial, Finsupp.prod]
        have hprod : (∏ i ∈ d.support, (0 : ℚ) ^ d i) = 0 :=
          Finset.prod_eq_zero hp (zero_pow hpos)
        rw [hprod, mul_zero]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hev, hr]
  change mkR q ∈ J
  rw [hq, map_sum]
  refine J.sum_mem fun d _ => ?_
  by_cases hd : d = 0
  · subst hd; simp [h0]
  · exact monomial_mem_of_ne_zero hJ d hd _

lemma radical_eq_ker_or_top {J : Ideal R} (hJ : J.IsRadical) :
    J = RingHom.ker ev0R ∨ J = ⊤ := by
  have hle := ker_ev0R_le_of_isRadical hJ
  by_cases h : J = RingHom.ker ev0R
  · exact Or.inl h
  · right
    have hne : ¬ (J ≤ RingHom.ker ev0R) := fun h' => h (le_antisymm h' hle)
    rw [SetLike.not_le_iff_exists] at hne
    obtain ⟨x, hxJ, hxker⟩ := hne
    have hcx : ev0R x ≠ 0 := hxker
    let c : ℚ := ev0R x
    have hsub : x - mkR (MvPolynomial.C c) ∈ RingHom.ker ev0R := by
      simp [RingHom.mem_ker, ev0R_mkR, ev0P, c]
    have hC : mkR (MvPolynomial.C c) ∈ J := by
      have h1 := J.sub_mem hxJ (hle hsub)
      simpa using h1
    rw [Ideal.eq_top_iff_one]
    have hinv : mkR (MvPolynomial.C c⁻¹) * mkR (MvPolynomial.C c) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hcx, map_one, map_one]
    rw [← hinv]
    exact J.mul_mem_left _ hC

lemma hasACCRadical_R : OMA.S_mo_323581.HasACCRadical R := by
  intro I hmono hrad
  by_cases htop : ∃ N : ℕ, I N = ⊤
  · obtain ⟨N, hN⟩ := htop
    refine ⟨N, fun n hn => ?_⟩
    rw [hN]
    exact le_antisymm le_top (hN ▸ hmono hn)
  · have hntop : ∀ N : ℕ, I N ≠ ⊤ := fun N hN => htop ⟨N, hN⟩
    refine ⟨0, fun n _ => ?_⟩
    have h1 : I n = RingHom.ker ev0R := (radical_eq_ker_or_top (hrad n)).resolve_right (hntop n)
    have h2 : I 0 = RingHom.ker ev0R := (radical_eq_ker_or_top (hrad 0)).resolve_right (hntop 0)
    rw [h1, h2]

noncomputable def fP (m : ℕ) : PowerSeries P :=
  PowerSeries.mk fun n => MvPolynomial.X (m, n)

noncomputable def fR (m : ℕ) : PowerSeries R :=
  PowerSeries.map mkR (fP m)

def diagDeg : ℕ → ℕ
  | 0 => 0
  | k + 1 => diagDeg k + k

noncomputable def diagMon (N : ℕ) : ℕ → ((ℕ × ℕ) →₀ ℕ)
  | 0 => 0
  | k + 1 => diagMon N k + Finsupp.single (N, k) 1

lemma diagMon_apply (N k : ℕ) (p : ℕ × ℕ) :
    diagMon N k p = if p.1 = N ∧ p.2 < k then 1 else 0 := by
  induction k with
  | zero => simp [diagMon]
  | succ k ih =>
    rw [diagMon, Finsupp.add_apply, ih, Finsupp.single_apply]
    rcases p with ⟨m, n⟩
    by_cases h1 : m = N
    · subst h1
      by_cases h2 : n < k
      · have hne : (m, k) ≠ (m, n) := by intro h; cases h; omega
        have hlt : n < k + 1 := by omega
        simp [h2, hne, hlt]
      · by_cases h3 : n = k
        · subst h3; simp
        · have hne : (m, k) ≠ (m, n) := by intro h; cases h; omega
          have hnot : ¬ n < k + 1 := by omega
          simp [h2, hne, hnot]
    · have hne : (N, k) ≠ (m, n) := by intro h; cases h; exact h1 rfl
      simp [h1, hne]

lemma coeff_mul_X_eq_zero_of_zero {d : (ℕ × ℕ) →₀ ℕ} {p : ℕ × ℕ} (hd : d p = 0) (g : P) :
    MvPolynomial.coeff d (g * MvPolynomial.X p) = 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx2 : x.2 = Finsupp.single p 1
  · exfalso
    have hsum : (x.1 + x.2) p = d p := congrArg (fun f => f p) hx
    simp [hx2, hd] at hsum
  · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hx2), mul_zero]

lemma coeff_diagMon_mul_X_sq (N k : ℕ) (g : P) (p : ℕ × ℕ) :
    MvPolynomial.coeff (diagMon N k) (g * (MvPolynomial.X p : P) ^ 2) = 0 := by
  rw [pow_two, ← mul_assoc]
  have hle : diagMon N k p ≤ 1 := by
    rw [diagMon_apply]; split_ifs <;> omega
  rw [MvPolynomial.X, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx2 : x.2 = Finsupp.single p 1
  · have hzero : MvPolynomial.coeff x.1 (g * MvPolynomial.monomial (Finsupp.single p 1) 1) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      by_cases hy2 : y.2 = Finsupp.single p 1
      · exfalso
        have hsum : (y.1 + y.2 + x.2) p = diagMon N k p := by
          rw [hy, hx]
        simp [hx2, hy2] at hsum
        omega
      · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hy2), mul_zero]
    rw [hzero, zero_mul]
  · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hx2), mul_zero]

lemma coeff_diagMon_zero_on_sqIdeal (N k : ℕ) :
    ∀ a ∈ sqIdeal, MvPolynomial.coeff (diagMon N k) a = 0 := by
  have hstrong : ∀ a ∈ sqIdeal, ∀ g : P, MvPolynomial.coeff (diagMon N k) (g * a) = 0 := by
    intro a ha
    refine Submodule.span_induction
      (p := fun a _ => ∀ g : P, MvPolynomial.coeff (diagMon N k) (g * a) = 0)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨p, rfl⟩ g
      exact coeff_diagMon_mul_X_sq N k g p
    · intro g; simp
    · intro x y _ _ hx hy g
      rw [mul_add, MvPolynomial.coeff_add, hx g, hy g, add_zero]
    · intro h x _ hx g
      change MvPolynomial.coeff (diagMon N k) (g * (h * x)) = 0
      rw [← mul_assoc]
      exact hx (g * h)
  intro a ha
  simpa using hstrong a ha 1

noncomputable def coeffDiagP (N k : ℕ) : P →+ ℚ where
  toFun := MvPolynomial.coeff (diagMon N k)
  map_zero' := MvPolynomial.coeff_zero _
  map_add' := MvPolynomial.coeff_add _

noncomputable def coeffDiagR (N k : ℕ) : R →+ ℚ :=
  QuotientAddGroup.lift sqIdeal.toAddSubgroup (coeffDiagP N k)
    (fun a ha => coeff_diagMon_zero_on_sqIdeal N k a ha)

lemma coeffDiagR_mkR (N k : ℕ) (p : P) :
    coeffDiagR N k (mkR p) = MvPolynomial.coeff (diagMon N k) p := rfl

lemma coeffDiagR_mul_X_lt (N k m n : ℕ) (hm : m < N) (r : R) :
    coeffDiagR N k (r * mkR (MvPolynomial.X (m, n))) = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
  change coeffDiagR N k (mkR g * mkR (MvPolynomial.X (m, n))) = 0
  rw [← map_mul, coeffDiagR_mkR]
  apply coeff_mul_X_eq_zero_of_zero
  rw [diagMon_apply]
  have hne : m ≠ N := Nat.ne_of_lt hm
  simp [hne]

lemma coeff_fR (m n : ℕ) : PowerSeries.coeff n (fR m) = mkR (MvPolynomial.X (m, n)) := by
  simp [fR, fP]

lemma coeffDiagR_zero_on_span (N k : ℕ) :
    ∀ u ∈ Ideal.span {fR m | m < N}, ∀ t : ℕ, coeffDiagR N k (PowerSeries.coeff t u) = 0 := by
  have hstrong : ∀ u ∈ Ideal.span {fR m | m < N},
      ∀ (v : PowerSeries R) (t : ℕ), coeffDiagR N k (PowerSeries.coeff t (v * u)) = 0 := by
    intro u hu
    refine Submodule.span_induction
      (p := fun u _ => ∀ (v : PowerSeries R) (t : ℕ),
        coeffDiagR N k (PowerSeries.coeff t (v * u)) = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, hm, rfl⟩ v t
      rw [PowerSeries.coeff_mul, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [coeff_fR]
      exact coeffDiagR_mul_X_lt N k m x.2 hm _
    · intro v t; simp
    · intro x y _ _ hx hy v t
      rw [mul_add, map_add, map_add, hx v t, hy v t, add_zero]
    · intro h x _ hx v t
      change coeffDiagR N k (PowerSeries.coeff t (v * (h * x))) = 0
      rw [← mul_assoc]
      exact hx (v * h) t
  intro u hu t
  simpa using hstrong u hu 1 t

lemma coeff_mul_nonneg {a b : P}
    (ha : ∀ d, 0 ≤ MvPolynomial.coeff d a) (hb : ∀ d, 0 ≤ MvPolynomial.coeff d b) :
    ∀ d, 0 ≤ MvPolynomial.coeff d (a * b) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (ha x.1) (hb x.2)

lemma coeff_fP_pow_nonneg (N k : ℕ) :
    ∀ t d, 0 ≤ MvPolynomial.coeff d (PowerSeries.coeff t (fP N ^ k)) := by
  induction k with
  | zero =>
    intro t d
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with ht
    · rw [MvPolynomial.coeff_one]
      split_ifs <;> norm_num
    · simp
  | succ k ih =>
    intro t d
    rw [pow_succ, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    refine coeff_mul_nonneg (ih x.1) ?_ d
    intro e
    simp only [fP, PowerSeries.coeff_mk, MvPolynomial.coeff_X]
    split_ifs <;> norm_num

lemma coeff_mul_X_add (g : P) (d : (ℕ × ℕ) →₀ ℕ) (p : ℕ × ℕ) :
    MvPolynomial.coeff (d + Finsupp.single p 1) (g * MvPolynomial.X p) =
      MvPolynomial.coeff d g := by
  rw [MvPolynomial.X, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, Finsupp.single p 1)]
  · simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = Finsupp.single p 1
    · exfalso
      apply hne
      have hx1 : x.1 = d := by
        have h1 : x.1 + Finsupp.single p 1 = d + Finsupp.single p 1 := hx2 ▸ hx
        exact add_right_cancel h1
      exact Prod.ext hx1 hx2
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hx2), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

lemma one_le_coeff_diagMon_fP_pow (N k : ℕ) :
    (1 : ℚ) ≤ MvPolynomial.coeff (diagMon N k) (PowerSeries.coeff (diagDeg k) (fP N ^ k)) := by
  induction k with
  | zero =>
    simp [diagMon, diagDeg]
  | succ k ih =>
    rw [pow_succ, diagDeg, diagMon, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    have hmem : (diagDeg k, k) ∈ Finset.HasAntidiagonal.antidiagonal (diagDeg k + k) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have hge := Finset.single_le_sum
      (f := fun x : ℕ × ℕ =>
        MvPolynomial.coeff (diagMon N k + Finsupp.single (N, k) 1)
          (PowerSeries.coeff x.1 (fP N ^ k) * PowerSeries.coeff x.2 (fP N)))
      (fun x _ => coeff_mul_nonneg (coeff_fP_pow_nonneg N k x.1)
        (fun e => by simp only [fP, PowerSeries.coeff_mk, MvPolynomial.coeff_X]; split_ifs <;> norm_num) _)
      hmem
    refine ih.trans (le_trans ?_ hge)
    simp only [fP, PowerSeries.coeff_mk]
    rw [coeff_mul_X_add]

lemma fR_not_mem_radical_span (N : ℕ) :
    fR N ∉ (Ideal.span {fR m | m < N}).radical := by
  rintro ⟨k, hk⟩
  have hzero := coeffDiagR_zero_on_span N k (fR N ^ k) hk (diagDeg k)
  have hmap : PowerSeries.coeff (diagDeg k) (fR N ^ k) =
      mkR (PowerSeries.coeff (diagDeg k) (fP N ^ k)) := by
    rw [fR, ← map_pow, PowerSeries.coeff_map]
  rw [hmap, coeffDiagR_mkR] at hzero
  have hpos := one_le_coeff_diagMon_fP_pow N k
  linarith

noncomputable def badChain (N : ℕ) : Ideal (PowerSeries R) :=
  (Ideal.span {fR m | m < N}).radical

lemma badChain_monotone : Monotone badChain := by
  intro a b hab
  apply Ideal.radical_mono
  apply Ideal.span_mono
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, lt_of_lt_of_le hm hab, rfl⟩

lemma badChain_isRadical (N : ℕ) : (badChain N).IsRadical :=
  Ideal.radical_isRadical _

lemma badChain_ne_succ (N : ℕ) : badChain (N + 1) ≠ badChain N := by
  intro heq
  have hmem : fR N ∈ badChain (N + 1) :=
    Ideal.le_radical (Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩)
  rw [heq] at hmem
  exact fR_not_mem_radical_span N hmem

lemma not_hasACCRadical_powerSeries_R :
    ¬ OMA.S_mo_323581.HasACCRadical (PowerSeries R) := by
  intro hacc
  obtain ⟨N, hN⟩ := hacc badChain badChain_monotone badChain_isRadical
  exact badChain_ne_succ N (hN (N + 1) (Nat.le_succ N))

end OMA.Mo323581Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323581.main) := by
  intro h
  exact OMA.Mo323581Proof.not_hasACCRadical_powerSeries_R
    (h OMA.Mo323581Proof.R OMA.Mo323581Proof.hasACCRadical_R)
