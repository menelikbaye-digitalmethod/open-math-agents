import OMAStatements.S_oeis_a205572

namespace OMA.P_oeis_a205572

open PowerSeries Finset

private noncomputable def D : Module.End ℚ (PowerSeries ℚ) :=
  (PowerSeries.derivative ℚ).toLinearMap

private noncomputable def Δ : Module.End ℚ (PowerSeries ℚ) := D ^ 2 - 1

private def IsH (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n f = (z : ℚ) / (n.factorial : ℚ)

private lemma IsH.zero : IsH 0 := fun _ => ⟨0, by simp⟩

private lemma IsH.add {f g : PowerSeries ℚ} (hf : IsH f) (hg : IsH g) : IsH (f + g) := fun n => by
  obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n
  exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩

private lemma IsH.neg {f : PowerSeries ℚ} (hf : IsH f) : IsH (-f) := fun n => by
  obtain ⟨a, ha⟩ := hf n; exact ⟨-a, by rw [map_neg, ha]; push_cast; ring⟩

private lemma IsH.mul {f g : PowerSeries ℚ} (hf : IsH f) (hg : IsH g) : IsH (f * g) := fun n => by
  choose a ha using hf; choose b hb using hg
  refine ⟨∑ k ∈ range (n + 1), (n.choose k : ℤ) * a k * b (n - k), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i f * coeff j g),
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ha k, hb (n - k)]; push_cast; rw [Nat.cast_choose ℚ hkn]; field_simp

private lemma IsH.deriv {f : PowerSeries ℚ} (hf : IsH f) : IsH (D f) := fun n => by
  obtain ⟨a, ha⟩ := hf (n + 1)
  refine ⟨a, ?_⟩
  change coeff n (PowerSeries.derivative ℚ f) = _
  rw [coeff_derivative, ha, Nat.factorial_succ]; push_cast; field_simp

private lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = f * D g + g * D f := by
  simp [D, smul_eq_mul]

private lemma D_sq_mul (f g : PowerSeries ℚ) :
    (D ^ 2) (f * g) = Δ f * g + f * Δ g + (2 : ℚ) • (f * g + D f * D g) := by
  have h1 : (D ^ 2) (f * g) = D (D (f * g)) := rfl
  have hΔf : Δ f = D (D f) - f := rfl
  have hΔg : Δ g = D (D g) - g := rfl
  rw [h1, D_mul, map_add, D_mul, D_mul, hΔf, hΔg,
    show (2 : ℚ) • (f * g + D f * D g) = 2 * (f * g + D f * D g) by rw [Algebra.smul_def, map_ofNat]]
  ring

private lemma D_comm_Δ : Commute D Δ :=
  (Commute.pow_right rfl 2).sub_right (Commute.one_right D)

private lemma main_ind : ∀ m : ℕ, ∀ F G : PowerSeries ℚ,
    (∀ j : ℕ, IsH ((1 / 2 : ℚ) ^ j • (Δ ^ j) G)) →
    (∀ j < m, IsH ((1 / 2 : ℚ) ^ j • (Δ ^ j) F)) →
    IsH ((1 / 2 : ℚ) ^ m • ((D ^ (2 * m)) (F * G) - (Δ ^ m) F * G)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _; simpa using IsH.zero
  | succ m ihm =>
    intro F G hG hF
    have hstep (X Y : PowerSeries ℚ)
        (hY : ∀ j, IsH ((1 / 2 : ℚ) ^ j • (Δ ^ j) Y))
        (hX : ∀ j ≤ m, IsH ((1 / 2 : ℚ) ^ j • (Δ ^ j) X)) :
        IsH ((1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (X * Y)) := by
      have h1 := ihm X Y hY fun j hj => hX j hj.le
      have h2 := (hX m le_rfl).mul (by simpa using hY 0)
      have heq : (1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (X * Y) =
          (1 / 2 : ℚ) ^ m • ((D ^ (2 * m)) (X * Y) - (Δ ^ m) X * Y) +
            ((1 / 2 : ℚ) ^ m • (Δ ^ m) X) * Y := by
        rw [smul_sub, smul_mul_assoc, sub_add_cancel]
      exact heq ▸ h1.add h2
    have hD2 : (D ^ (2 * (m + 1))) (F * G) = (D ^ (2 * m)) ((D ^ 2) (F * G)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; rfl
    have hrew : (1 / 2 : ℚ) ^ (m + 1) • ((D ^ (2 * (m + 1))) (F * G) - (Δ ^ (m + 1)) F * G) =
        (1 / 2 : ℚ) ^ m • ((D ^ (2 * m)) (((1 / 2 : ℚ) • Δ F) * G) - (Δ ^ m) ((1 / 2 : ℚ) • Δ F) * G) +
        (1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (F * ((1 / 2 : ℚ) • Δ G)) +
        (1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (F * G) +
        (1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (D F * D G) := by
      rw [hD2, D_sq_mul, map_add, map_add, map_smul, map_add, smul_add,
        pow_succ, mul_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul,
        smul_mul_assoc, show (Δ ^ (m + 1)) F = (Δ ^ m) (Δ F) by rw [pow_succ]; rfl]
      module
    rw [hrew]
    have h1 : IsH ((1 / 2 : ℚ) ^ m • ((D ^ (2 * m)) (((1 / 2 : ℚ) • Δ F) * G) -
        (Δ ^ m) ((1 / 2 : ℚ) • Δ F) * G)) := by
      cases m with
      | zero => simpa using IsH.zero
      | succ m' =>
        refine ihm ((1 / 2 : ℚ) • Δ F) G hG fun j hj => ?_
        have heq : (1 / 2 : ℚ) ^ j • (Δ ^ j) ((1 / 2 : ℚ) • Δ F) =
            (1 / 2 : ℚ) ^ (j + 1) • (Δ ^ (j + 1)) F := by
          rw [map_smul, smul_smul, ← pow_succ, pow_succ]; rfl
        exact heq ▸ hF (j + 1) (by omega)
    have h2 : IsH ((1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (F * ((1 / 2 : ℚ) • Δ G))) :=
      hstep F ((1 / 2 : ℚ) • Δ G) (fun j => by
        have heq : (1 / 2 : ℚ) ^ j • (Δ ^ j) ((1 / 2 : ℚ) • Δ G) =
            (1 / 2 : ℚ) ^ (j + 1) • (Δ ^ (j + 1)) G := by
          rw [map_smul, smul_smul, ← pow_succ, pow_succ]; rfl
        exact heq ▸ hG (j + 1)) (fun j hj => hF j (by omega))
    have h3 : IsH ((1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (F * G)) :=
      hstep F G hG fun j hj => hF j (by omega)
    have hcomm (j : ℕ) (X : PowerSeries ℚ) : (Δ ^ j) (D X) = D ((Δ ^ j) X) := by
      have := (D_comm_Δ.pow_right j).symm
      exact LinearMap.congr_fun this X
    have h4 : IsH ((1 / 2 : ℚ) ^ m • (D ^ (2 * m)) (D F * D G)) :=
      hstep (D F) (D G)
        (fun j => by rw [hcomm, ← map_smul]; exact (hG j).deriv)
        (fun j hj => by rw [hcomm, ← map_smul]; exact (hF j (by omega)).deriv)
    exact ((h1.add h2).add h3).add h4

private lemma two_pow_dvd_choose_mul_two_pow (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    2 ^ n ∣ Nat.choose (2 ^ (n - 1)) r * 2 ^ r := by
  by_cases h0 : Nat.choose (2 ^ (n - 1)) r = 0
  · simp [h0]
  have hr0 : r ≠ 0 := by omega
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hmul : r * Nat.choose (2 ^ (n - 1)) r =
      2 ^ (n - 1) * Nat.choose (2 ^ (n - 1) - 1) (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ (n - 1) - 1) (r - 1)
    rw [show 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) by omega, show r - 1 + 1 = r by omega] at h
    linarith
  have hne : Nat.choose (2 ^ (n - 1)) r * 2 ^ r ≠ 0 := mul_ne_zero h0 (by positivity)
  have hne2 : Nat.choose (2 ^ (n - 1) - 1) (r - 1) ≠ 0 := fun hz => by
    rw [hz, mul_zero] at hmul; exact mul_ne_zero hr0 h0 hmul
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne]
  have hf : (r * (Nat.choose (2 ^ (n - 1)) r * 2 ^ r)).factorization 2 =
      (2 ^ (n - 1 + r) * Nat.choose (2 ^ (n - 1) - 1) (r - 1)).factorization 2 := by
    congr 1; rw [← mul_assoc, hmul, pow_add, mul_right_comm]
  rw [Nat.factorization_mul hr0 hne, Nat.factorization_mul (by positivity) hne2,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hf
  have hlt : r.factorization 2 < r :=
    Nat.lt_two_pow_self.trans_le (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r 2))
  omega

private theorem main_proved : type_of% @OMA.S_oeis_a205572.main := by
  intro a hAC
  let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)
  let c : ℕ → ℤ := fun n => if 4 ∣ n then 1 else -1
  let C : PowerSeries ℚ := PowerSeries.mk fun n => (c n : ℚ) / (n.factorial : ℚ)
  have hAC' : A * C = 1 := by
    have hC : C = PowerSeries.mk fun n => (if 4 ∣ n then (1 : ℚ) else -1) / (n.factorial : ℚ) := by
      ext n; simp only [C, c, coeff_mk]; split_ifs <;> simp
    simpa only [A, hC] using hAC
  have hD_egf (u : ℕ → ℤ) (m k : ℕ) :
      coeff k ((D ^ m) (PowerSeries.mk fun n => (u n : ℚ) / (n.factorial : ℚ))) =
        (u (k + m) : ℚ) / (k.factorial : ℚ) := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      change coeff k (PowerSeries.derivative ℚ _) = _
      rw [coeff_derivative, ih (k + 1), Nat.factorial_succ, show k + 1 + m = k + (m + 1) by omega]
      push_cast; field_simp
  have hA0 : IsH A := fun n => ⟨a n, by simp [A]⟩
  have hC_div : ∀ j : ℕ, IsH ((1 / 2 : ℚ) ^ j • (Δ ^ j) C) := by
    have hC0 : IsH C := fun n => ⟨c n, by simp [C]⟩
    have hC1 : IsH ((1 / 2 : ℚ) • Δ C) := fun n => by
      have hc : coeff n (Δ C) = ((c (n + 2) - c n : ℤ) : ℚ) / (n.factorial : ℚ) := by
        change coeff n ((D ^ 2) C - C) = _
        rw [map_sub, hD_egf c 2 n, coeff_mk]; push_cast; ring
      have h2 : (2 : ℤ) ∣ c (n + 2) - c n := by dsimp [c]; split_ifs <;> norm_num
      obtain ⟨z, hz⟩ := h2
      refine ⟨z, ?_⟩
      rw [map_smul, smul_eq_mul, hc, hz]; push_cast; ring
    have hD4C : (D ^ 4) C = C := by
      ext n
      rw [hD_egf c 4 n, coeff_mk]
      have h4 : 4 ∣ n + 4 ↔ 4 ∣ n := ⟨fun ⟨q, hq⟩ => ⟨q - 1, by omega⟩, fun ⟨q, hq⟩ => ⟨q + 1, by omega⟩⟩
      simp [c, h4]
    have hΔ2C : (Δ ^ 2) C = (-2 : ℚ) • Δ C := by
      have h1 : (Δ ^ 2 + (2 : ℚ) • Δ) = D ^ 4 - 1 := by
        simp only [Δ, sq, sub_mul, mul_sub, one_mul, mul_one]
        ext f; simp [two_smul, pow_succ]
      have h2 : (Δ ^ 2) C + (2 : ℚ) • Δ C = 0 := by
        have := LinearMap.congr_fun h1 C
        simpa [hD4C] using this
      rw [eq_neg_of_add_eq_zero_left h2, neg_smul]
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 => simpa using hC0
      | 1 => simpa using hC1
      | j + 2 =>
        have heq : (1 / 2 : ℚ) ^ (j + 2) • (Δ ^ (j + 2)) C =
            -((1 / 2 : ℚ) ^ (j + 1) • (Δ ^ (j + 1)) C) := by
          rw [pow_add Δ j 2, Module.End.mul_apply, hΔ2C, map_smul, smul_smul,
            show (1 / 2 : ℚ) ^ (j + 2) * (-2) = -((1 / 2 : ℚ) ^ (j + 1)) by ring,
            neg_smul, show (Δ ^ (j + 1)) C = (Δ ^ j) (Δ C) by rw [pow_succ]; rfl]
        exact heq ▸ (ih (j + 1) (by omega)).neg
  have hA_div : ∀ m : ℕ, IsH ((1 / 2 : ℚ) ^ m • (Δ ^ m) A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => simpa using hA0
      | succ m =>
        have hD0 : (D ^ (2 * (m + 1))) (A * C) = 0 := by
          rw [hAC', show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, Module.End.mul_apply]
          change (D ^ (2 * m + 1)) (PowerSeries.derivative ℚ 1) = 0
          rw [PowerSeries.derivative_one, map_zero]
        have h1 := main_ind (m + 1) A C hC_div ih
        rw [hD0, zero_sub, smul_neg] at h1
        have h2 := h1.neg.mul hA0
        have heq : -(-((1 / 2 : ℚ) ^ (m + 1) • ((Δ ^ (m + 1)) A * C))) * A =
            (1 / 2 : ℚ) ^ (m + 1) • (Δ ^ (m + 1)) A := by
          rw [neg_neg, smul_mul_assoc, mul_assoc, mul_comm C A, hAC', mul_one]
        exact heq ▸ h2
  intro k n hn
  rw [Int.modEq_iff_dvd, add_comm]
  let N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by
    dsimp [N]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpow : (D ^ (2 * N)) A = ∑ r ∈ range (N + 1), (N.choose r : ℚ) • (Δ ^ r) A := by
    have h1 : D ^ (2 * N) = (Δ + 1) ^ N := by rw [pow_mul, show Δ + 1 = D ^ 2 by simp [Δ]]
    rw [h1, (Commute.one_right Δ).add_pow N, LinearMap.sum_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
      Nat.cast_smul_eq_nsmul]
  have hc := congrArg (coeff k) hpow
  rw [hD_egf a (2 * N) k, h2N, map_sum, sum_range_succ'] at hc
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, Module.End.one_apply,
    A, coeff_mk] at hc
  choose z hz using fun r => hA_div r k
  have hdiff : ((a (k + 2 ^ n) - a k : ℤ) : ℚ) =
      ∑ r ∈ range N, ((N.choose (r + 1) * 2 ^ (r + 1) : ℕ) : ℚ) * (z (r + 1) : ℚ) := by
    have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    apply mul_right_cancel₀ (inv_ne_zero hfk)
    rw [← div_eq_mul_inv, Int.cast_sub, sub_div, hc, add_sub_cancel_right, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hzr := hz (r + 1)
    rw [map_smul, smul_eq_mul] at hzr
    rw [map_smul, smul_eq_mul, ← div_eq_mul_inv]
    have hmul2 : coeff k ((Δ ^ (r + 1)) A) = (2 : ℚ) ^ (r + 1) * ((z (r + 1) : ℚ) / (k.factorial : ℚ)) := by
      rw [← hzr, ← mul_assoc, ← mul_pow, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
    rw [hmul2]; push_cast; ring
  have hint : a (k + 2 ^ n) - a k =
      ∑ r ∈ range N, ((N.choose (r + 1) * 2 ^ (r + 1) : ℕ) : ℤ) * z (r + 1) := by
    exact_mod_cast hdiff
  rw [show a k - a (k + 2 ^ n) = -(a (k + 2 ^ n) - a k) by ring, dvd_neg, hint]
  refine Finset.dvd_sum fun r _ => dvd_mul_of_dvd_left ?_ _
  exact_mod_cast two_pow_dvd_choose_mul_two_pow n (r + 1) hn (by omega)

end OMA.P_oeis_a205572

theorem OMA.solution : type_of% @OMA.S_oeis_a205572.main :=
  OMA.P_oeis_a205572.main_proved
