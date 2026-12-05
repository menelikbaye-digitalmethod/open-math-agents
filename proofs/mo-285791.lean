import OMAStatements.S_mo_285791

open OMA.S_mo_285791

open Filter Topology

-- Two antitone vectors whose threshold sets have equal size have equal threshold sets.
private lemma filt_imp {d : ℕ} {f g : Fin d → ℝ} (hf : Antitone f) (hg : Antitone g) (v : ℝ)
    (h : (Finset.univ.filter (fun i => v ≤ f i)).card =
      (Finset.univ.filter (fun i => v ≤ g i)).card)
    (i : Fin d) (hfi : v ≤ f i) : v ≤ g i := by
  by_contra hgi
  push_neg at hgi
  have h1 : Finset.univ.filter (fun j => v ≤ g j) ⊆ Finset.Iio i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_Iio]
    by_contra hji
    push_neg at hji
    have := hg hji
    linarith
  have h2 : Finset.Iic i ⊆ Finset.univ.filter (fun j => v ≤ f j) := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans hfi (hf hj)
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Fin.card_Iio] at c1
  rw [Fin.card_Iic] at c2
  omega

private lemma band_aux {r x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) (hy1 : y ≤ 1)
    (L : ℕ) (h : ∀ j ≤ L, r ^ j ≤ y → r ^ j ≤ x) : ∀ k ≤ L, y ≤ x / r ∨ y < r ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    by_cases hy : y < 1
    · right
      simpa using hy
    · left
      push_neg at hy
      have hx1 : 1 ≤ x := by simpa using h 0 (Nat.zero_le _) (by simpa using hy)
      have : x ≤ x / r := by
        rw [le_div_iff₀ hr0]
        nlinarith
      linarith
  | succ k ih =>
    intro hk
    rcases ih (by omega) with h1 | h1
    · left
      exact h1
    · by_cases hy : r ^ (k + 1) ≤ y
      · left
        have hx' := h (k + 1) hk hy
        have : r ^ k ≤ x / r := by
          rw [le_div_iff₀ hr0]
          rw [pow_succ] at hx'
          linarith
        linarith
      · right
        push_neg at hy
        exact hy

private lemma band {r x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) (hy1 : y ≤ 1)
    (L : ℕ) (h : ∀ j ≤ L, r ^ j ≤ y → r ^ j ≤ x) : y ≤ x / r + r ^ L := by
  rcases band_aux hr0 hr1 hx hy1 L h L le_rfl with h1 | h1
  · have : 0 ≤ r ^ L := by positivity
    linarith
  · have : 0 ≤ x / r := by positivity
    linarith

private lemma abs_band {r x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (L : ℕ) (h : ∀ j ≤ L, (r ^ j ≤ x ↔ r ^ j ≤ y)) :
    |x - y| ≤ (x + y) * (1 / r - 1) + r ^ L := by
  have h1 := band hr0 hr1 hx hy1 L (fun j hj hy' => (h j hj).2 hy')
  have h2 := band hr0 hr1 hy hx1 L (fun j hj hx' => (h j hj).1 hx')
  have hs : 0 ≤ 1 / r - 1 := by
    rw [sub_nonneg, le_div_iff₀ hr0]
    linarith
  have e1 : x / r = x * (1 / r) := by ring
  have e2 : y / r = y * (1 / r) := by ring
  have m1 := mul_nonneg hx hs
  have m2 := mul_nonneg hy hs
  rw [abs_le]
  constructor <;> nlinarith

private lemma count_bound {ε r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {d N L : ℕ}
    (p : Fin N → Fin d → ℝ)
    (hp : ∀ a : Fin N, Antitone (p a) ∧ (∀ i, 0 ≤ p a i) ∧ (∑ i : Fin d, p a i) = 1)
    (hsep : ∀ a b : Fin N, a ≠ b → ε < ∑ i : Fin d, |p a i - p b i|)
    (hsmall : 2 * (1 / r - 1) + (d : ℝ) * r ^ L ≤ ε) : N ≤ (d + 1) ^ (L + 1) := by
  let code : Fin N → (Fin (L + 1) → Fin (d + 1)) := fun a j =>
    ⟨(Finset.univ.filter (fun i => r ^ (j : ℕ) ≤ p a i)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  have hle1 : ∀ c : Fin N, ∀ i, p c i ≤ 1 := by
    intro c i
    rw [← (hp c).2.2]
    exact Finset.single_le_sum (fun j _ => (hp c).2.1 j) (Finset.mem_univ i)
  have hinj : Function.Injective code := by
    intro a b hab
    by_contra hne
    have hiff : ∀ i : Fin d, ∀ j ≤ L, (r ^ j ≤ p a i ↔ r ^ j ≤ p b i) := by
      intro i j hj
      have hc : (Finset.univ.filter (fun i => r ^ j ≤ p a i)).card =
          (Finset.univ.filter (fun i => r ^ j ≤ p b i)).card :=
        congrArg (fun F => ((F ⟨j, by omega⟩ : Fin (d + 1)) : ℕ)) hab
      exact ⟨filt_imp (hp a).1 (hp b).1 _ hc i, filt_imp (hp b).1 (hp a).1 _ hc.symm i⟩
    have hsum : ∑ i : Fin d, |p a i - p b i| ≤
        ∑ i : Fin d, ((p a i + p b i) * (1 / r - 1) + r ^ L) :=
      Finset.sum_le_sum (fun i _ => abs_band hr0 hr1 ((hp a).2.1 i) ((hp b).2.1 i)
        (hle1 a i) (hle1 b i) L (hiff i))
    have hcomp : ∑ i : Fin d, ((p a i + p b i) * (1 / r - 1) + r ^ L) =
        2 * (1 / r - 1) + (d : ℝ) * r ^ L := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, (hp a).2.2,
        (hp b).2.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have := hsep a b hne
    linarith
  have := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using this

private lemma analytic {r δ t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ L : ℕ,
      (d : ℝ) * r ^ L ≤ δ ∧ ((d : ℝ) + 1) ^ (L + 1) < Real.exp (t * d) := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr1
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := (K : ℝ) / Real.log 2 with hA
  set B : ℝ := (K : ℝ) * (1 + c) + 1 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 1 ≤ B := by
    have : (0 : ℝ) ≤ K * (1 + c) := by positivity
    linarith
  set C : ℝ := (A + B) * (1 + Real.log 2) with hC
  have hC0 : 0 < C := by positivity
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ d : ℕ in atTop,
      (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) (d : ℝ) < t / C :=
    hlim.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 (hev1.and hev2)
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hD d hd
  simp only [one_mul, add_zero] at h1
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
  have hlogd : 0 ≤ Real.log (d : ℝ) := by linarith
  set m := Nat.log 2 d with hm
  refine ⟨K * (m + 1 + c), ?_, ?_⟩
  · have h2m : (d : ℝ) < 2 ^ (m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) d
    have hrL : r ^ (K * (m + 1 + c)) ≤ (1 / 2) ^ (m + 1) * (1 / 2) ^ c := by
      rw [← pow_add, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hK.le _
    have hd2 : (d : ℝ) * (1 / 2) ^ (m + 1) ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      exact h2m.le
    calc (d : ℝ) * r ^ (K * (m + 1 + c)) ≤ d * ((1 / 2) ^ (m + 1) * (1 / 2) ^ c) := by gcongr
      _ = (d * (1 / 2) ^ (m + 1)) * (1 / 2) ^ c := by ring
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  · have hpm : 2 ^ m ≤ d := Nat.pow_log_le_self 2 hd0
    have hpm' : (2 : ℝ) ^ m ≤ d := by exact_mod_cast hpm
    have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log d := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpm'
    have hm' : (m : ℝ) ≤ Real.log d / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      exact hmlog
    have hmA : (K : ℝ) * m ≤ A * Real.log d := by
      calc (K : ℝ) * m ≤ K * (Real.log d / Real.log 2) := by gcongr
        _ = A * Real.log d := by rw [hA]; ring
    have hL1 : ((K * (m + 1 + c) : ℕ) : ℝ) + 1 ≤ A * Real.log d + B := by
      push_cast
      linarith
    have hlogd1 : Real.log ((d : ℝ) + 1) ≤ Real.log d + Real.log 2 := by
      rw [← Real.log_mul hdpos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlogd0 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    have e1 : A * Real.log d + B ≤ (A + B) * Real.log d := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : 0 ≤ Real.log d - 1)]
    have e2 : Real.log d + Real.log 2 ≤ (1 + Real.log 2) * Real.log d := by
      nlinarith [mul_nonneg hl2.le (by linarith : 0 ≤ Real.log d - 1)]
    have hprod : (((K * (m + 1 + c) : ℕ) : ℝ) + 1) * Real.log ((d : ℝ) + 1) ≤
        C * Real.log d ^ 2 := by
      calc (((K * (m + 1 + c) : ℕ) : ℝ) + 1) * Real.log ((d : ℝ) + 1)
          ≤ (A * Real.log d + B) * (Real.log d + Real.log 2) := by
            apply mul_le_mul hL1 hlogd1 hlogd0
            exact add_nonneg (mul_nonneg hA0 hlogd) (by linarith)
        _ ≤ ((A + B) * Real.log d) * ((1 + Real.log 2) * Real.log d) := by
            apply mul_le_mul e1 e2 (by linarith)
            exact mul_nonneg (by linarith) hlogd
        _ = C * Real.log d ^ 2 := by rw [hC]; ring
    have hCt : C * Real.log d ^ 2 < t * d := by
      rw [div_lt_div_iff₀ hdpos hC0] at h1
      linarith
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
    push_cast at hprod ⊢
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  rintro ε hε ⟨t, ht, h⟩
  have hη0 : 0 < ε / 4 := by positivity
  set r : ℝ := 1 / (1 + ε / 4) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by linarith)]
    linarith
  have hrs : 1 / r - 1 = ε / 4 := by
    rw [hr, one_div_one_div]
    ring
  obtain ⟨D, hD⟩ := analytic hr0 hr1 (half_pos hε) ht
  obtain ⟨d, N, p, hDd, hN, hp, hsep⟩ := h D
  obtain ⟨L, hL1, hL2⟩ := hD d hDd
  have hsmall : 2 * (1 / r - 1) + (d : ℝ) * r ^ L ≤ ε := by
    rw [hrs]
    linarith
  have hcount := count_bound hr0 hr1 p hp hsep hsmall
  have hNle : (N : ℝ) ≤ ((d : ℝ) + 1) ^ (L + 1) := by exact_mod_cast hcount
  linarith
