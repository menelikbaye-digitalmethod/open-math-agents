import OMAStatements.S_mo_488879

namespace OMA.S_mo_488879.Proof

open Polynomial OMA.S_mo_488879

/-- Newton-type bound: a polynomial of degree `≤ n` taking integral values at `n + 1` distinct
points has its `x^n`-coefficient in `d⁻¹ D` for some nonzero `d`. -/
theorem newton {D : Type} [CommRing D] [IsDomain D] :
    ∀ n : ℕ, ∀ x : ℕ → D, Function.Injective x → ∃ d : D, d ≠ 0 ∧
      ∀ f : (FractionRing D)[X], f.natDegree ≤ n →
        (∀ i ≤ n, f.eval (algebraMap D (FractionRing D) (x i)) ∈
          (algebraMap D (FractionRing D)).range) →
        algebraMap D (FractionRing D) d * f.coeff n ∈ (algebraMap D (FractionRing D)).range := by
  intro n
  induction n with
  | zero =>
    intro x _
    refine ⟨1, one_ne_zero, fun f hf hv => ?_⟩
    rw [map_one, one_mul]
    have := hv 0 le_rfl
    rw [eq_C_of_natDegree_le_zero hf, eval_C] at this
    exact this
  | succ n ih =>
    intro x hx
    obtain ⟨d, hd0, hd⟩ := ih (fun i => x (i + 1))
      (fun a b h => Nat.succ_injective (hx h))
    set P : D := ∏ j ∈ Finset.range (n + 1), (x (j + 1) - x 0) with hP
    have hP0 : P ≠ 0 := by
      rw [hP, Finset.prod_ne_zero_iff]
      intro j _
      exact sub_ne_zero.mpr (fun h => Nat.succ_ne_zero j (hx h))
    refine ⟨d * P, mul_ne_zero hd0 hP0, fun f hf hv => ?_⟩
    set c0 := f.eval (algebraMap D (FractionRing D) (x 0)) with hc0
    set g := (f - C c0) /ₘ (X - C (algebraMap D (FractionRing D) (x 0))) with hg
    have hfac : (X - C (algebraMap D (FractionRing D) (x 0))) * g = f - C c0 := by
      rw [hg, mul_divByMonic_eq_iff_isRoot]
      simp [IsRoot, c0]
    have hgdeg : g.natDegree ≤ n := by
      rw [hg, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_sub_C, natDegree_X_sub_C]
      omega
    have key := hd (C (algebraMap D (FractionRing D) P) * g)
      ((natDegree_C_mul_le _ _).trans hgdeg) ?_
    · have hcoeff : f.coeff (n + 1) = g.coeff n := by
        have h1 : f.coeff (n + 1) = (f - C c0).coeff (n + 1) := by
          rw [coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero n), sub_zero]
        rw [h1, ← hfac, mul_comm, coeff_mul_X_sub_C,
          coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 1), zero_mul, sub_zero]
      rw [coeff_C_mul] at key
      rw [hcoeff, map_mul, mul_assoc]
      exact key
    · intro i hi
      have hev := congrArg (eval (algebraMap D (FractionRing D) (x (i + 1)))) hfac
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
      have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hPf : P = (x (i + 1) - x 0) *
          ∏ j ∈ (Finset.range (n + 1)).erase i, (x (j + 1) - x 0) :=
        (Finset.mul_prod_erase _ _ hmem).symm
      rw [eval_mul, eval_C, hPf, map_mul, map_sub, mul_right_comm, hev]
      exact Subring.mul_mem _
        (Subring.sub_mem _ (hv (i + 1) (by omega)) (hv 0 (by omega))) ⟨_, rfl⟩

/-- The counterexample set `X = {2 ^ (k ^ 3)}`. -/
def a (k : ℕ) : ℤ := 2 ^ (k ^ 3)

theorem a_strictMono : StrictMono a := by
  intro i j hij
  unfold a
  exact pow_lt_pow_right₀ (by norm_num) (Nat.pow_lt_pow_left hij (by norm_num))

def Xs : Set ℤ := Set.range a

theorem Xs_infinite : Xs.Infinite := Set.infinite_range_of_injective a_strictMono.injective

theorem card_span (g : ℤ) : Nat.card (ℤ ⧸ Ideal.span ({g} : Set ℤ)) = g.natAbs := by
  rw [Nat.card_congr (Int.quotientSpanEquivZMod g).toEquiv, Nat.card_zmod]

theorem finite_quot (I : Ideal ℤ) (hI : I ≠ ⊥) : Finite (ℤ ⧸ I) := by
  obtain ⟨g, rfl⟩ : ∃ g : ℤ, I = Ideal.span {g} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  have hg : g ≠ 0 := fun h => hI (by rw [h, Ideal.span_singleton_eq_bot])
  have : NeZero g.natAbs := ⟨Int.natAbs_ne_zero.mpr hg⟩
  exact Finite.of_equiv _ (Int.quotientSpanEquivZMod g).toEquiv.symm

theorem ideal_ne_bot (n : ℕ) : factorialIdeal ℤ Xs n ≠ ⊥ := by
  obtain ⟨d, hd0, hd⟩ := newton n a a_strictMono.injective
  have hmem : d ∈ factorialIdeal ℤ Xs n := by
    intro z hz
    obtain ⟨f, hf, rfl, hfX⟩ := hz
    exact hd f hf (fun i _ => hfX _ ⟨i, rfl⟩)
  intro h
  rw [h] at hmem
  exact hd0 ((Submodule.mem_bot ℤ).mp hmem)

theorem ideal_dvd (n : ℕ) (hn : 1 ≤ n) (z : ℤ) (hz : z ∈ factorialIdeal ℤ Xs n) :
    (2 : ℤ) ^ ((n - 1) ^ 3) ∣ z := by
  set e := (n - 1) ^ 3
  set φ := algebraMap ℤ (FractionRing ℤ)
  have hφ : Function.Injective φ := IsFractionRing.injective ℤ (FractionRing ℤ)
  have h2 : φ (2 ^ e) ≠ 0 := by
    rw [Ne, ← map_zero φ, hφ.eq_iff]
    exact pow_ne_zero _ (by norm_num)
  set Q : (FractionRing ℤ)[X] := ∏ i ∈ Finset.range n, (X - C (φ (a i))) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hQd : Q.natDegree = n := by
    rw [hQ, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  set f : (FractionRing ℤ)[X] := C (φ (2 ^ e))⁻¹ * Q with hf
  have hlc : (φ (2 ^ e))⁻¹ ∈ lcSet ℤ Xs n := by
    refine ⟨f, (natDegree_C_mul_le _ _).trans hQd.le, ?_, ?_⟩
    · rw [hf, coeff_C_mul, ← hQd, ← leadingCoeff, hQm.leadingCoeff, mul_one]
    · rintro x ⟨m, rfl⟩
      have hdvd : (2 : ℤ) ^ e ∣ ∏ i ∈ Finset.range n, (a m - a i) := by
        rcases lt_or_ge m n with hmn | hmn
        · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hmn) (sub_self _)]
          exact dvd_zero _
        · refine dvd_trans ?_ (Finset.dvd_prod_of_mem _
            (Finset.mem_range.mpr (by omega : n - 1 < n)))
          unfold a
          exact dvd_sub (pow_dvd_pow 2 (Nat.pow_le_pow_left (by omega) 3))
            (dvd_refl _)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have : f.eval (φ (a m)) = (φ (2 ^ e))⁻¹ * φ (∏ i ∈ Finset.range n, (a m - a i)) := by
        rw [hf, eval_mul, eval_C, hQ, eval_prod, map_prod]
        simp [map_sub]
      rw [this, hq, map_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  obtain ⟨y, hy⟩ := hz _ hlc
  refine ⟨y, hφ ?_⟩
  rw [map_mul, hy, mul_comm, mul_assoc, inv_mul_cancel₀ h2, mul_one]

theorem card_ge (n : ℕ) : 1 ≤ Nat.card (ℤ ⧸ factorialIdeal ℤ Xs n) ∧
    (1 ≤ n → 2 ^ ((n - 1) ^ 3) ≤ Nat.card (ℤ ⧸ factorialIdeal ℤ Xs n)) := by
  have hne := ideal_ne_bot n
  have hdv := ideal_dvd n
  generalize factorialIdeal ℤ Xs n = I at hne hdv
  obtain ⟨g, rfl⟩ : ∃ g : ℤ, I = Ideal.span {g} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  have hg : g ≠ 0 := fun h => hne (by rw [h, Ideal.span_singleton_eq_bot])
  rw [card_span]
  refine ⟨Int.natAbs_pos.mpr hg, fun hn => ?_⟩
  have h := hdv hn g (Ideal.subset_span rfl)
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at h'
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hg) h'

end OMA.S_mo_488879.Proof

open OMA.S_mo_488879 OMA.S_mo_488879.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488879.main) := by
  intro h
  obtain ⟨c, N, hc⟩ := h ℤ (fun I hI => finite_quot I hI) Xs Xs_infinite
  set b : ℕ → ℝ := fun n => (Nat.card (ℤ ⧸ factorialIdeal ℤ Xs n) : ℝ) with hb
  have hb1 : ∀ n, 1 ≤ b n := fun n => by
    simp only [hb]
    exact_mod_cast (card_ge n).1
  have hbpos : ∀ n, 0 < b n := fun n => lt_of_lt_of_le one_pos (hb1 n)
  set M := max N 2 with hM
  have hM2 : 2 ≤ M := le_max_right _ _
  set C := |c| with hC
  have hC0 : 0 ≤ C := abs_nonneg c
  have hstep : ∀ n, M ≤ n → Real.log (b n) ≤ Real.log (b (n - 1)) + C * n := by
    intro n hn
    have h1 := hc n (by omega) (le_trans (le_max_left _ _) hn)
    unfold bhargavaIndex at h1
    rw [Real.log_div (hbpos n).ne' (hbpos (n - 1)).ne'] at h1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogn : Real.log (n : ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n))
      linarith
    have h2 : c * Real.log n ≤ C * n := by
      calc c * Real.log n ≤ C * Real.log n :=
            mul_le_mul_of_nonneg_right (le_abs_self c) hlog0
        _ ≤ C * n := mul_le_mul_of_nonneg_left hlogn hC0
    simp only [hb] at h1 ⊢
    linarith
  set L := Real.log (b (M - 1)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (hb1 _)
  have hind : ∀ k : ℕ, Real.log (b (M - 1 + k)) ≤ L + C * ((M - 1 + k : ℕ) : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      nlinarith [sq_nonneg ((M - 1 : ℕ) : ℝ)]
    | succ k ih =>
      have hs := hstep (M - 1 + (k + 1)) (by omega)
      have he : M - 1 + (k + 1) - 1 = M - 1 + k := by omega
      rw [he] at hs
      have hcast : ((M - 1 + (k + 1) : ℕ) : ℝ) = ((M - 1 + k : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast] at hs ⊢
      have hx0 : (0 : ℝ) ≤ ((M - 1 + k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  set K0 := ⌈2 * L + 8 * C⌉₊ with hK0
  set t : ℕ := M + K0 with ht
  have hk := hind (K0 + 2)
  have hn : M - 1 + (K0 + 2) = t + 1 := by omega
  rw [hn] at hk
  have hlow : (2 : ℝ) ^ (t ^ 3) ≤ b (t + 1) := by
    have := (card_ge (t + 1)).2 (by omega)
    simp only [Nat.add_sub_cancel] at this
    simp only [hb]
    exact_mod_cast this
  have hlow' : ((t : ℝ) ^ 3) * Real.log 2 ≤ Real.log (b (t + 1)) := by
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have htK : 2 * L + 8 * C + 2 ≤ (t : ℝ) := by
    have h1 : 2 * L + 8 * C ≤ (K0 : ℝ) := Nat.le_ceil _
    have h2 : (t : ℝ) = M + K0 := by rw [ht]; push_cast; ring
    have h3 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hk
  set T : ℝ := (↑t : ℝ) with hT
  have hT1 : 1 ≤ T := by linarith
  -- T^3 log 2 ≤ L + C (T+1)^2, but T^3 log 2 > T^3/2 ≥ ...
  have hA : T ^ 3 / 2 < T ^ 3 * Real.log 2 := by
    have : 0 < T ^ 3 := by positivity
    nlinarith
  have hB : L + C * (T + 1) ^ 2 < T ^ 3 / 2 := by
    have hsq : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have hT2 : 1 ≤ T ^ 2 := by nlinarith
    have e1 : C * (T + 1) ^ 2 ≤ 4 * C * T ^ 2 := by nlinarith
    have e2 : L ≤ L * T ^ 2 := by nlinarith
    have e3 : T ^ 2 * (2 * L + 8 * C + 2) ≤ T ^ 2 * T := by
      exact mul_le_mul_of_nonneg_left htK (by positivity)
    nlinarith
  linarith
