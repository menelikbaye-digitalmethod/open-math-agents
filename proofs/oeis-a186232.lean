import OMAStatements.S_oeis_a186232

namespace A186232aux

open Finset Filter Topology

noncomputable def Pr (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, f i j

lemma Pr_nonneg (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j) (k : ℕ) : 0 ≤ Pr f k := by
  unfold Pr
  apply prod_nonneg
  intro i hi
  apply prod_nonneg
  intro j hj
  exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma Pr_le (f g : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j)
    (hfg : ∀ i j, 1 ≤ i → i ≤ j → f i j ≤ g i j) (k : ℕ) : Pr f k ≤ Pr g k := by
  unfold Pr
  apply Finset.prod_le_prod
  · intro i hi
    apply prod_nonneg
    intro j hj
    exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
  · intro i hi
    apply Finset.prod_le_prod
    · intro j hj
      exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
    · intro j hj
      exact hfg i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma one_le_Pr (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) : 1 ≤ Pr f k := by
  have h := Pr_le (fun _ _ => 1) f (fun _ _ _ _ => zero_le_one) hf k
  simpa [Pr] using h

lemma Pr_mul (f g : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr (fun i j => f i j * g i j) k = Pr f k * Pr g k := by
  unfold Pr
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [prod_mul_distrib]

lemma Pr_congr (f g : ℕ → ℕ → ℝ) (h : ∀ i j, 1 ≤ i → i ≤ j → f i j = g i j) (k : ℕ) :
    Pr f k = Pr g k := by
  unfold Pr
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  exact h i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma Pr_succ (f : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr f (k + 1) = Pr f k * ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
  unfold Pr
  have h1 : ∀ i ∈ Icc 1 (k + 1), ∏ j ∈ Icc i (k + 1), f i j
      = (∏ j ∈ Icc i k, f i j) * f i (k + 1) := by
    intro i hi
    rw [prod_Icc_succ_top (by have := (mem_Icc.mp hi).2; omega)]
  rw [prod_congr rfl h1, prod_mul_distrib]
  congr 1
  rw [prod_Icc_succ_top (by omega)]
  simp

lemma Pr_mono_k (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) :
    Pr f k ≤ Pr f (k + 1) := by
  rw [Pr_succ]
  have h0 : 0 ≤ Pr f k := Pr_nonneg f (fun i j hi hij => le_trans zero_le_one (hf i j hi hij)) k
  have h1 : 1 ≤ ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
    have := Finset.prod_le_prod (s := Icc 1 (k + 1)) (f := fun _ => (1 : ℝ))
      (g := fun i => f i (k + 1)) (fun _ _ => zero_le_one)
      (fun i hi => hf i (k + 1) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    simpa using this
  nlinarith

lemma telescope (i : ℕ) (hi : 1 ≤ i) (d : ℕ) :
    ∏ j ∈ Icc i (i + d), ((i : ℝ) + j) / ((i : ℝ) + j - 1) = (2 * i + d) / (2 * i - 1) := by
  have hpos : (1 : ℝ) ≤ i := by exact_mod_cast hi
  induction d with
  | zero =>
    simp
    ring_nf
  | succ d ih =>
    rw [show i + (d + 1) = (i + d) + 1 by ring, prod_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (2 * (i : ℝ) - 1) ≠ 0 := by linarith
    have h2 : ((i : ℝ) + (i + d + 1) - 1) ≠ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    field_simp
    ring

noncomputable def R (k : ℕ) : ℝ := Pr (fun i j => ((i : ℝ) + j) / ((i : ℝ) + j - 1)) k

lemma R_le (k : ℕ) : R k ≤ (2 * (k : ℝ)) ^ k := by
  unfold R Pr
  have h : ∀ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1) ≤ 2 * (k : ℝ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    have := telescope i h1 (k - i)
    rw [show i + (k - i) = k by omega] at this
    rw [this]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hik : (i : ℝ) ≤ k := by exact_mod_cast h2
    have hd : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := by push_cast [Nat.cast_sub h2]; ring
    rw [hd, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1)
      ≤ ∏ i ∈ Icc 1 k, (2 * (k : ℝ)) := by
        apply Finset.prod_le_prod
        · intro i hi
          apply prod_nonneg
          intro j hj
          have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          apply div_nonneg <;> linarith
        · exact h
    _ = (2 * (k : ℝ)) ^ k := by simp

lemma one_le_R (k : ℕ) : 1 ≤ R k := by
  apply one_le_Pr
  intro i j hi hij
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  rw [le_div_iff₀ (by linarith)]
  linarith

end A186232aux

namespace A186232aux

open Finset Filter Topology

noncomputable def TR (n k : ℕ) : ℝ :=
  if (n - k) % 2 = 0 then
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
      (((n - k : ℕ) : ℝ) + i + j) / ((i : ℝ) + j)
  else 0

noncomputable def aR (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), TR n k

noncomputable def bR (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
    (((n - k : ℕ) : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

noncomputable def fP (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j) / ((i : ℝ) + j)
noncomputable def fQ (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

lemma T_eq (n k : ℕ) : TR n k = if (n - k) % 2 = 0 then Pr (fP (n - k)) k else 0 := rfl

lemma b_eq (n : ℕ) : bR n = ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k := rfl

lemma one_le_fP (m i j : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) : 1 ≤ fP m i j := by
  unfold fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma one_le_fQ (m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : 1 ≤ fQ m i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma fQ_mono (m m' i j : ℕ) (h : m ≤ m') (hi : 1 ≤ i) (hij : i ≤ j) : fQ m i j ≤ fQ m' i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

lemma Q_succ (m k : ℕ) : Pr (fQ (m + 1)) k = Pr (fP m) k * R k := by
  unfold R
  rw [← Pr_mul]
  apply Pr_congr
  intro i j hi hij
  unfold fQ fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h1 : (i : ℝ) + j ≠ 0 := by linarith
  have h2 : (i : ℝ) + j - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma Q_mono_m (m m' k : ℕ) (h : m ≤ m') : Pr (fQ m) k ≤ Pr (fQ m') k :=
  Pr_le _ _ (fun i j hi hij => le_trans zero_le_one (one_le_fQ m i j hi hij))
    (fun i j hi hij => fQ_mono m m' i j h hi hij) k

lemma Q_mono_k (m k : ℕ) : Pr (fQ m) k ≤ Pr (fQ m) (k + 1) :=
  Pr_mono_k _ (fun i j hi hij => one_le_fQ m i j hi hij) k

lemma P_nonneg (m k : ℕ) : 0 ≤ Pr (fP m) k :=
  Pr_nonneg _ (fun i j hi hij => le_trans zero_le_one (one_le_fP m i j hi hij)) k

lemma Q_nonneg (m k : ℕ) : 0 ≤ Pr (fQ m) k :=
  Pr_nonneg _ (fun i j hi hij => le_trans zero_le_one (one_le_fQ m i j hi hij)) k

lemma T_nonneg (n k : ℕ) : 0 ≤ TR n k := by
  rw [T_eq]
  split_ifs
  · exact P_nonneg _ _
  · exact le_refl 0

lemma T_le_a (n k : ℕ) (hk : k ≤ n) : TR n k ≤ aR n := by
  unfold aR
  exact single_le_sum (fun i _ => T_nonneg n i) (mem_range.mpr (by omega))

lemma one_le_a (n : ℕ) : 1 ≤ aR n := by
  have h : TR n n = Pr (fP 0) n := by
    rw [T_eq]; simp
  have := T_le_a n n le_rfl
  have h2 := one_le_Pr (fP 0) (fun i j hi hij => one_le_fP 0 i j hi hij) n
  linarith

lemma one_le_b (n : ℕ) : 1 ≤ bR n := by
  rw [b_eq]
  have := single_le_sum (s := range (n + 1)) (f := fun k => Pr (fQ (n - k)) k)
    (fun k _ => Q_nonneg _ _) (mem_range.mpr (by omega : 0 < n + 1))
  simpa [Pr] using this

lemma a_le_b (n : ℕ) : aR n ≤ bR (n + 1) := by
  unfold aR
  rw [b_eq, Finset.sum_range_succ _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), TR n k ≤ ∑ k ∈ range (n + 1), Pr (fQ (n + 1 - k)) k := by
    apply sum_le_sum
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rw [T_eq]
    split_ifs
    · rw [show n + 1 - k = (n - k) + 1 by omega, Q_succ]
      have := one_le_R k
      have := P_nonneg (n - k) k
      nlinarith
    · exact Q_nonneg _ _
  have h2 := Q_nonneg (n + 1 - (n + 1)) (n + 1)
  linarith

lemma R_le' (k N : ℕ) (hk : k ≤ N) : R k ≤ (2 * (N : ℝ)) ^ N := by
  have h1 := R_le k
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : k = 0 := by omega
    subst this
    simpa using h1
  have hN1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc R k ≤ (2 * (k : ℝ)) ^ k := h1
    _ ≤ (2 * (N : ℝ)) ^ k := by
        apply pow_le_pow_left₀ (by positivity) (by linarith)
    _ ≤ (2 * (N : ℝ)) ^ N := pow_le_pow_right₀ hN1 hk

lemma b_le_a (n : ℕ) : bR n ≤ (2 * ((n : ℝ) + 1)) ^ (n + 2) * aR (n + 1) := by
  set M : ℝ := (2 * (((n + 1 : ℕ) : ℝ))) ^ (n + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have ha0 : 0 ≤ aR (n + 1) := le_trans zero_le_one (one_le_a _)
  have key : ∀ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ M * aR (n + 1) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rcases Nat.mod_two_eq_zero_or_one (n + 1 - k) with h | h
    · have hT : TR (n + 1) k = Pr (fP (n + 1 - k)) k := by rw [T_eq, if_pos h]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n + 1 - k + 1)) k := Q_mono_m _ _ _ (by omega)
      rw [Q_succ, ← hT] at e1
      have hR := R_le' k (n + 1) (by omega)
      have hTa := T_le_a (n + 1) k (by omega)
      have hT0 := T_nonneg (n + 1) k
      have := one_le_R k
      calc Pr (fQ (n - k)) k ≤ TR (n + 1) k * R k := e1
        _ ≤ aR (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * aR (n + 1) := by ring
    · have h' : (n + 1 - (k + 1)) % 2 = 0 := by omega
      have hT : TR (n + 1) (k + 1) = Pr (fP (n - k)) (k + 1) := by
        rw [T_eq, if_pos h', show n + 1 - (k + 1) = n - k by omega]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n - k + 1)) (k + 1) :=
        le_trans (Q_mono_k _ _) (Q_mono_m _ _ _ (by omega))
      rw [Q_succ, ← hT] at e1
      have hR := R_le' (k + 1) (n + 1) (by omega)
      have hTa := T_le_a (n + 1) (k + 1) (by omega)
      have := one_le_R (k + 1)
      calc Pr (fQ (n - k)) k ≤ TR (n + 1) (k + 1) * R (k + 1) := e1
        _ ≤ aR (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * aR (n + 1) := by ring
  rw [b_eq]
  calc ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), M * aR (n + 1) :=
        sum_le_sum key
    _ = ((n : ℝ) + 1) * M * aR (n + 1) := by simp; ring
    _ ≤ (2 * ((n : ℝ) + 1)) * M * aR (n + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_nonneg hM0 ha0
        nlinarith
    _ = (2 * ((n : ℝ) + 1)) ^ (n + 2) * aR (n + 1) := by
        rw [hM]; push_cast; ring

end A186232aux

namespace A186232aux

open Finset Filter Topology

noncomputable def D (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 2)

lemma one_le_D (n : ℕ) : 1 ≤ D n := by
  unfold D
  apply one_le_pow₀
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma eps_tendsto : Tendsto (fun n : ℕ => Real.log (D n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => Real.log (2 * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hx : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := h.comp hx
    refine this.congr' ?_
    filter_upwards with n
    simp [Function.comp]
  have hg12 := hg.const_mul 12
  rw [mul_zero] at hg12
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg12
  · filter_upwards with n
    have := one_le_D n
    have : 0 ≤ Real.log (D n) := Real.log_nonneg this
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold D
    rw [Real.log_pow]
    have hL : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    push_cast
    have : ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1)) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith

lemma ratio1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  field_simp

lemma ratio2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [div_pow]

lemma squeeze (lu lv lD : ℕ → ℝ) (L : ℝ) (h1 : ∀ n, lu n ≤ lD n + lv (n + 1))
    (h2 : ∀ n, lv n ≤ lD n + lu (n + 1))
    (hD : Tendsto (fun n : ℕ => lD n / (n : ℝ) ^ 2) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => lv n / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => lu n / (n : ℝ) ^ 2) atTop (𝓝 L) := by
  have hv1 : Tendsto (fun n : ℕ => lv (n + 1) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hv
    simpa using this
  -- upper bound sequence
  set U : ℕ → ℝ := fun n => lD n / (n : ℝ) ^ 2 +
    lv (n + 1) / ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) with hU
  have hUt : Tendsto U atTop (𝓝 L) := by
    have := hD.add (hv1.mul ratio1)
    simpa using this
  have hUle : ∀ n, 1 ≤ n → lu n / (n : ℝ) ^ 2 ≤ U n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : U n = (lD n + lv (n + 1)) / (n : ℝ) ^ 2 := by
      rw [hU]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (h1 n) (by positivity)
  set W : ℕ → ℝ := fun n => (lv n / (n : ℝ) ^ 2 - lD n / (n : ℝ) ^ 2) *
    ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) with hW
  have hWt : Tendsto W atTop (𝓝 L) := by
    have := (hv.sub hD).mul ratio2
    simpa using this
  have hWle : ∀ n, 1 ≤ n → W n ≤ lu (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : W n = (lv n - lD n) / ((n : ℝ) + 1) ^ 2 := by
      rw [hW]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [h2 n]
  have hU1 : Tendsto (fun n => U (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hUt
  have hsh : Tendsto (fun n : ℕ => lu (n + 1) / (((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hWt hU1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := hWle n hn
      push_cast
      exact this
    · filter_upwards with n
      exact hUle (n + 1) (by omega)
  exact (tendsto_add_atTop_iff_nat 1).mp hsh

lemma dir (u v : ℕ → ℝ) (hu : ∀ n, 1 ≤ u n) (hv : ∀ n, 1 ≤ v n)
    (h1 : ∀ n, u n ≤ D n * v (n + 1)) (h2 : ∀ n, v n ≤ D n * u (n + 1)) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => v n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => u n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c) := by
  have hc1 : 1 ≤ c := by
    apply ge_of_tendsto' hc
    intro n
    exact Real.one_le_rpow (hv n) (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log (v n) / (n : ℝ) ^ 2) atTop (𝓝 (Real.log c)) := by
    have := ((Real.continuousAt_log (by linarith)).tendsto).comp hc
    apply this.congr'
    filter_upwards with n
    simp only [Function.comp]
    rw [Real.log_rpow (by linarith [hv n])]
    ring
  have hu' := squeeze (fun n => Real.log (u n)) (fun n => Real.log (v n))
    (fun n => Real.log (D n)) (Real.log c)
    (fun n => by
      have := hu n; have := hv (n + 1); have := one_le_D n
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (h1 n))
    (fun n => by
      have := hv n; have := hu (n + 1); have := one_le_D n
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (h2 n))
    eps_tendsto hlog
  have := (Real.continuous_exp.tendsto _).comp hu'
  rw [Real.exp_log (by linarith)] at this
  apply this.congr'
  filter_upwards with n
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (by linarith [hu n])]
  ring_nf

end A186232aux


namespace A186232aux

open Finset Filter Topology

noncomputable def Cf (f : ℕ → ℕ → ℝ) (K : ℕ) : ℝ := ∏ J ∈ Icc 1 K, ∏ I ∈ Icc 1 J, f I J

lemma Pr_eq_Cf (f : ℕ → ℕ → ℝ) (K : ℕ) : Pr f K = Cf f K := by
  induction K with
  | zero => simp [Pr, Cf]
  | succ K ih =>
    rw [Pr_succ, ih, Cf, Cf, prod_Icc_succ_top (show 1 ≤ K + 1 by omega)
      (fun J => ∏ I ∈ Icc 1 J, f I J)]

lemma Icc_one_eq (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp; omega

def cdiv (I t : ℕ) : ℕ := (I + t - 1) / t

lemma block (φ : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t) (r : ℕ) :
    ∏ I ∈ Icc 1 (t * r), φ (cdiv I t) = ∏ i ∈ Icc 1 r, φ i ^ t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_Icc_succ_top (by omega), ← ih, Icc_one_eq, Icc_one_eq,
      ← prod_Ioc_consecutive _ (Nat.zero_le (t * r)) (by nlinarith : t * r ≤ t * (r + 1))]
    congr 1
    have h : ∀ I ∈ Ioc (t * r) (t * (r + 1)), φ (cdiv I t) = φ (r + 1) := by
      intro I hI
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
      unfold cdiv
      congr 1
      apply Nat.div_eq_of_lt_le
      · have e : (r + 1) * t = t * r + t := by ring
        omega
      · have e : (r + 1 + 1) * t = t * r + t + t := by ring
        have : t * (r + 1) = t * r + t := by ring
        omega
    rw [prod_congr rfl h, prod_const, Nat.card_Ioc]
    congr 1
    rw [mul_add, mul_one]; omega

lemma cdiv_spec (I t : ℕ) (ht : 1 ≤ t) :
    t * cdiv I t ≤ I + t - 1 ∧ I + t - 1 < t * cdiv I t + t := by
  unfold cdiv
  have h1 := Nat.div_add_mod (I + t - 1) t
  have h2 := Nat.mod_lt (I + t - 1) (by omega : t > 0)
  constructor <;> omega

lemma sub_prod (s s' : Finset ℕ) (f : ℕ → ℝ) (h : s ⊆ s') (h1 : ∀ x ∈ s', 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s', f x := by
  rw [← prod_sdiff h]
  have e1 : 1 ≤ ∏ x ∈ s' \ s, f x := by
    have := Finset.prod_le_prod (s := s' \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun x hx => h1 x (mem_sdiff.mp hx).1)
    simpa using this
  have e2 : 0 ≤ ∏ x ∈ s, f x :=
    prod_nonneg (fun x hx => le_trans zero_le_one (h1 x (h hx)))
  nlinarith

noncomputable def g (m i j : ℕ) : ℝ := ((m : ℝ) + i + j) / ((i : ℝ) + j)

noncomputable def Lc (m k : ℕ) : ℝ := ∏ j ∈ Icc 1 k, ∏ i ∈ Icc 1 (j - 1), g m i j

lemma g_nonneg (m i j : ℕ) : 0 ≤ g m i j := by unfold g; positivity

lemma Qblock (m k t : ℕ) (ht : 1 ≤ t) : Lc m k ^ (t * t) ≤ Pr (fQ (t * m)) (t * k) := by
  rw [Pr_eq_Cf, Cf]
  have hL : Lc m k ^ (t * t) =
      ∏ J ∈ Icc 1 (t * k), (∏ i ∈ Icc 1 (cdiv J t - 1), g m i (cdiv J t)) ^ t := by
    rw [block (fun j => (∏ i ∈ Icc 1 (j - 1), g m i j) ^ t) t ht k, Lc, ← prod_pow]
    apply prod_congr rfl
    intro j _
    rw [pow_mul]
  rw [hL]
  apply Finset.prod_le_prod
  · intro J _
    exact pow_nonneg (prod_nonneg (fun i _ => g_nonneg _ _ _)) t
  intro J hJ
  obtain ⟨hJ1, hJ2⟩ := mem_Icc.mp hJ
  obtain ⟨cJ1, cJ2⟩ := cdiv_spec J t ht
  rw [← prod_pow, ← block (fun i => g m i (cdiv J t)) t ht]
  have hsub : Icc 1 (t * (cdiv J t - 1)) ⊆ Icc 1 J := by
    intro I hI
    obtain ⟨a1, a2⟩ := mem_Icc.mp hI
    apply mem_Icc.mpr
    refine ⟨a1, ?_⟩
    have : t * (cdiv J t - 1) = t * cdiv J t - t := by rw [Nat.mul_sub, mul_one]
    omega
  calc ∏ I ∈ Icc 1 (t * (cdiv J t - 1)), g m (cdiv I t) (cdiv J t)
      ≤ ∏ I ∈ Icc 1 (t * (cdiv J t - 1)), fQ (t * m) I J := by
        apply Finset.prod_le_prod
        · intro I _; exact g_nonneg _ _ _
        intro I hI
        obtain ⟨a1, a2⟩ := mem_Icc.mp (hsub hI)
        obtain ⟨cI1, cI2⟩ := cdiv_spec I t ht
        have hA : (1 : ℝ) ≤ (cdiv I t : ℝ) + cdiv J t := by
          have : 1 ≤ cdiv I t + cdiv J t := by
            by_contra hc
            push Not at hc
            have : cdiv I t = 0 := by omega
            rw [this] at cI2; omega
          exact_mod_cast this
        have hB : (1 : ℝ) ≤ (I : ℝ) + J - 1 := by
          have : (1 : ℝ) ≤ I := by exact_mod_cast a1
          have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
          linarith
        have hBA : (I : ℝ) + J - 1 ≤ t * ((cdiv I t : ℝ) + cdiv J t) := by
          have : I + J ≤ t * cdiv I t + t * cdiv J t + 1 := by omega
          have : ((I + J : ℕ) : ℝ) ≤ ((t * cdiv I t + t * cdiv J t + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at this
          linarith
        unfold g fQ
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    _ ≤ ∏ I ∈ Icc 1 J, fQ (t * m) I J := by
        apply sub_prod _ _ _ hsub
        intro I hI
        obtain ⟨a1, a2⟩ := mem_Icc.mp hI
        exact one_le_fQ _ I J a1 a2

lemma telescope2 (j : ℕ) (hj : 1 ≤ j) (d : ℕ) :
    ∏ i ∈ Icc 1 d, ((i : ℝ) + j) / ((i : ℝ) + j - 1) = (d + j) / j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  induction d with
  | zero => simp; field_simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h2 : ((d + 1 : ℕ) : ℝ) + j - 1 ≠ 0 := by push_cast; linarith
    field_simp
    push_cast
    ring

lemma Q_le_Lc (m k : ℕ) : Pr (fQ m) k ≤ Lc m k * (2 * ((m : ℝ) + 1)) ^ k := by
  have hk : (2 * ((m : ℝ) + 1)) ^ k = ∏ _j ∈ Icc 1 k, (2 * ((m : ℝ) + 1)) := by simp
  rw [Pr_eq_Cf, Cf, Lc, hk, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j hj
    apply prod_nonneg
    intro i hi
    exact le_trans zero_le_one (one_le_fQ m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro j hj
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show Icc 1 j = Icc 1 (j - 1 + 1) by congr 1; omega, prod_Icc_succ_top (by omega),
    show j - 1 + 1 = j by omega]
  have e1 : ∏ i ∈ Icc 1 (j - 1), fQ m i j ≤
      (∏ i ∈ Icc 1 (j - 1), g m i j) * ∏ i ∈ Icc 1 (j - 1), ((i : ℝ) + j) / ((i : ℝ) + j - 1) := by
    rw [← prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i hi
      exact le_trans zero_le_one (one_le_fQ m i j (mem_Icc.mp hi).1 (by
        have := (mem_Icc.mp hi).2; omega))
    intro i hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    unfold fQ g
    have h1 : (i : ℝ) + j ≠ 0 := by linarith
    have h2 : (i : ℝ) + j - 1 ≠ 0 := by linarith
    rw [div_mul_div_comm, mul_comm ((i : ℝ) + j), ← div_mul_div_comm, div_self h1, mul_one]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  rw [telescope2 j hj1] at e1
  have e2 : ((((j - 1 : ℕ) : ℝ) + j) / j) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : j - 1 ≤ j)
    linarith
  have e3 : fQ m j j ≤ (m : ℝ) + 1 := by
    unfold fQ
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have p0 : 0 ≤ ∏ i ∈ Icc 1 (j - 1), g m i j := prod_nonneg (fun i _ => g_nonneg _ _ _)
  have p1 : 0 ≤ ∏ i ∈ Icc 1 (j - 1), fQ m i j := prod_nonneg (fun i hi =>
    le_trans zero_le_one (one_le_fQ m i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)))
  have p2 : 0 ≤ fQ m j j := le_trans zero_le_one (one_le_fQ m j j hj1 le_rfl)
  calc (∏ i ∈ Icc 1 (j - 1), fQ m i j) * fQ m j j
      ≤ ((∏ i ∈ Icc 1 (j - 1), g m i j) * 2) * ((m : ℝ) + 1) := by
        apply mul_le_mul _ e3 p2 (by positivity)
        calc _ ≤ _ := e1
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 p0
    _ = (∏ i ∈ Icc 1 (j - 1), g m i j) * (2 * ((m : ℝ) + 1)) := by ring

end A186232aux

namespace A186232aux

open Finset Filter Topology

lemma keyb (n0 t : ℕ) (ht : 1 ≤ t) :
    (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) ^ (t * t) ≤ bR (t * n0) := by
  obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range (n0 + 1)) (fun k => Pr (fQ (n0 - k)) k)
    ⟨0, by simp⟩
  have hk0' : k0 ≤ n0 := by have := mem_range.mp hk0; omega
  have hb : bR n0 ≤ ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := by
    rw [b_eq]
    calc ∑ k ∈ range (n0 + 1), Pr (fQ (n0 - k)) k ≤ ∑ k ∈ range (n0 + 1), Pr (fQ (n0 - k0)) k0 :=
          sum_le_sum hmax
      _ = ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := by simp
  have hQ := Q_le_Lc (n0 - k0) k0
  have hE : (2 * (((n0 - k0 : ℕ) : ℝ) + 1)) ^ k0 ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := by
    have h1 : ((n0 - k0 : ℕ) : ℝ) ≤ n0 := by exact_mod_cast Nat.sub_le n0 k0
    calc (2 * (((n0 - k0 : ℕ) : ℝ) + 1)) ^ k0 ≤ (2 * ((n0 : ℝ) + 1)) ^ k0 :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := pow_le_pow_right₀ (by
          have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
          linarith) hk0'
  have hLc0 : 0 ≤ Lc (n0 - k0) k0 := prod_nonneg (fun j _ => prod_nonneg (fun i _ => g_nonneg _ _ _))
  have hpos : 0 < (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := by positivity
  have hL : bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) ≤ Lc (n0 - k0) k0 := by
    rw [div_le_iff₀ hpos, pow_succ]
    have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
    have hP : 0 ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := by positivity
    calc bR n0 ≤ ((n0 : ℝ) + 1) * (Lc (n0 - k0) k0 * (2 * ((n0 : ℝ) + 1)) ^ n0) := by
          calc bR n0 ≤ ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := hb
            _ ≤ ((n0 : ℝ) + 1) * (Lc (n0 - k0) k0 * (2 * ((n0 : ℝ) + 1)) ^ n0) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              exact le_trans hQ (mul_le_mul_of_nonneg_left hE hLc0)
      _ ≤ Lc (n0 - k0) k0 * ((2 * ((n0 : ℝ) + 1)) ^ n0 * (2 * ((n0 : ℝ) + 1))) := by
          have := mul_nonneg hLc0 hP
          nlinarith
  have hb0 : 0 ≤ bR n0 := le_trans zero_le_one (one_le_b n0)
  calc (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) ^ (t * t) ≤ Lc (n0 - k0) k0 ^ (t * t) :=
        pow_le_pow_left₀ (by positivity) hL _
    _ ≤ Pr (fQ (t * (n0 - k0))) (t * k0) := Qblock _ _ t ht
    _ ≤ bR (t * n0) := by
        rw [b_eq]
        have hk : t * k0 ∈ range (t * n0 + 1) := mem_range.mpr (by nlinarith)
        have := single_le_sum (f := fun k => Pr (fQ (t * n0 - k)) k)
          (fun k _ => Q_nonneg _ _) hk
        rw [show t * n0 - t * k0 = t * (n0 - k0) by rw [Nat.mul_sub]] at this
        exact this

lemma b_mono_succ (n : ℕ) : bR n ≤ bR (n + 1) := by
  rw [b_eq, b_eq, Finset.sum_range_succ _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), Pr (fQ (n + 1 - k)) k :=
    sum_le_sum (fun k _ => Q_mono_m _ _ _ (by omega))
  have h2 := Q_nonneg (n + 1 - (n + 1)) (n + 1)
  linarith

lemma b_mono : Monotone bR := monotone_nat_of_le_succ b_mono_succ

lemma Q_le_exp (m k : ℕ) : Pr (fQ m) k ≤ Real.exp ((m : ℝ) * k) := by
  rw [Pr_eq_Cf, Cf]
  have hk : Real.exp ((m : ℝ) * k) = ∏ _j ∈ Icc 1 k, Real.exp (m : ℝ) := by
    rw [prod_const, Nat.card_Icc, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hk]
  apply Finset.prod_le_prod
  · intro j _
    apply prod_nonneg
    intro i hi
    exact le_trans zero_le_one (one_le_fQ m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro j hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have he : Real.exp (m : ℝ) = ∏ _i ∈ Icc 1 j, Real.exp ((m : ℝ) / j) := by
    rw [prod_const, Nat.card_Icc, ← Real.exp_nat_mul]; congr 1; push_cast
    field_simp
  rw [he]
  apply Finset.prod_le_prod
  · intro i hi
    exact le_trans zero_le_one (one_le_fQ m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro i hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc fQ m i j = (m : ℝ) / ((i : ℝ) + j - 1) + 1 := by
        unfold fQ
        have : (i : ℝ) + j - 1 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ (m : ℝ) / j + 1 := by
        gcongr
        linarith
    _ ≤ Real.exp ((m : ℝ) / j) := Real.add_one_le_exp _

lemma b_le_exp (n : ℕ) : bR n ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) ^ 2) := by
  rw [b_eq]
  calc ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), Real.exp ((n : ℝ) ^ 2) := by
        apply sum_le_sum
        intro k hk
        have hk' : k ≤ n := by have := mem_range.mp hk; omega
        apply le_trans (Q_le_exp _ _)
        apply Real.exp_le_exp.mpr
        have h1 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
        have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk'
        have : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        nlinarith
    _ = ((n : ℝ) + 1) * Real.exp ((n : ℝ) ^ 2) := by simp

noncomputable def xs (n : ℕ) : ℝ := Real.log (bR n) / (n : ℝ) ^ 2

noncomputable def dl (n : ℕ) : ℝ := ((n : ℝ) + 1) * Real.log (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 2

lemma dl_tendsto : Tendsto dl atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds eps_tendsto
  · filter_upwards with n
    unfold dl
    have : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    positivity
  · filter_upwards with n
    unfold dl D
    rw [Real.log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    push_cast
    nlinarith

lemma xs_nonneg (n : ℕ) : 0 ≤ xs n := by
  unfold xs
  have := Real.log_nonneg (one_le_b n)
  positivity

lemma xs_le (n : ℕ) (hn : 1 ≤ n) : xs n ≤ 3 := by
  unfold xs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := b_le_exp n
  have hb1 := one_le_b n
  have hl : Real.log (bR n) ≤ Real.log ((n : ℝ) + 1) + (n : ℝ) ^ 2 := by
    calc Real.log (bR n) ≤ Real.log (((n : ℝ) + 1) * Real.exp ((n : ℝ) ^ 2)) :=
          Real.log_le_log (by linarith) hb
      _ = Real.log ((n : ℝ) + 1) + (n : ℝ) ^ 2 := by
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hl2 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma lower (n0 : ℕ) (hn0 : 1 ≤ n0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, xs n0 - dl n0 - ε < xs N := by
  set y := xs n0 - dl n0 with hy
  rcases le_or_gt y 0 with h | h
  · filter_upwards with N
    have := xs_nonneg N
    linarith
  have hr : Tendsto (fun N : ℕ => (1 - (n0 : ℝ) / N) ^ 2 * y) atTop (𝓝 ((1 - 0) ^ 2 * y)) := by
    apply Tendsto.mul_const
    apply Tendsto.pow
    apply tendsto_const_nhds.sub
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n0 : ℝ)
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards with N
    ring
  norm_num at hr
  have hev := (tendsto_order.1 hr).1 (y - ε) (by linarith)
  filter_upwards [hev, eventually_ge_atTop n0] with N hN hNn0
  have hN1 : 1 ≤ N := le_trans hn0 hNn0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0r : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0
  set t := N / n0 with ht
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by omega)).mpr hNn0
  have htn : t * n0 ≤ N := Nat.div_mul_le_self N n0
  have htn2 : N < t * n0 + n0 := by
    have h1 : n0 * t + N % n0 = N := by rw [ht]; exact Nat.div_add_mod N n0
    have h2 := Nat.mod_lt N (by omega : n0 > 0)
    have h3 : t * n0 = n0 * t := mul_comm _ _
    omega
  have key := keyb n0 t ht1
  rw [mul_comm t n0] at key
  have hmono := b_mono (show n0 * t ≤ N by rw [mul_comm]; exact htn)
  have hb1 := one_le_b n0
  have hpos : 0 < (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := by positivity
  have hq : 0 < bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := div_pos (by linarith) hpos
  have hlogN : ((t * t : ℕ) : ℝ) * Real.log (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1))
      ≤ Real.log (bR N) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos hq _)
    linarith
  have hlq : Real.log (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) = (n0 : ℝ) ^ 2 * y := by
    rw [hy, Real.log_div (by linarith) hpos.ne', Real.log_pow]
    unfold xs dl
    have : (n0 : ℝ) ≠ 0 := by linarith
    field_simp
    push_cast
    ring
  rw [hlq] at hlogN
  have htr : (N : ℝ) - n0 ≤ (t : ℝ) * n0 := by
    have : ((N : ℕ) : ℝ) ≤ ((t * n0 + n0 : ℕ) : ℝ) := by exact_mod_cast htn2.le
    push_cast at this
    linarith
  have hsq : ((N : ℝ) - n0) ^ 2 ≤ ((t : ℝ) * n0) ^ 2 := by
    have : (0 : ℝ) ≤ (N : ℝ) - n0 := by
      have : (n0 : ℝ) ≤ N := by exact_mod_cast hNn0
      linarith
    nlinarith
  have hx : (1 - (n0 : ℝ) / N) ^ 2 * y ≤ xs N := by
    unfold xs
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - (n0 : ℝ) / N) ^ 2 * y * (N : ℝ) ^ 2 = ((N : ℝ) - n0) ^ 2 * y := by
      field_simp
    rw [e]
    push_cast at hlogN
    nlinarith
  linarith

lemma xs_tendsto : ∃ L : ℝ, Tendsto xs atTop (𝓝 L) := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop xs := by
    refine ⟨3, ?_⟩
    simp only [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact xs_le n hn
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop xs := by
    apply IsBoundedUnder.isCoboundedUnder_le
    refine ⟨0, ?_⟩
    simp only [eventually_map]
    filter_upwards with n
    exact xs_nonneg n
  refine ⟨limsup xs atTop, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := (limsup xs atTop - a') / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hfr := frequently_lt_of_lt_limsup hcobdd (show limsup xs atTop - ε < limsup xs atTop by
      linarith)
    have hd := (tendsto_order.1 dl_tendsto).2 ε hε0
    obtain ⟨n0, h1, h2, h3⟩ := (hfr.and_eventually (hd.and (eventually_ge_atTop 1))).exists
    filter_upwards [lower n0 h3 ε hε0] with N hN
    linarith
  · intro a' ha'
    exact eventually_lt_of_limsup_lt ha' hbdd

end A186232aux

namespace A186232aux

open Finset Filter Topology

lemma bpow_tendsto (L : ℝ) (hL : Tendsto xs atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => bR n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (Real.exp L)) := by
  have := (Real.continuous_exp.tendsto _).comp hL
  apply this.congr'
  filter_upwards with n
  simp only [Function.comp, xs]
  rw [Real.rpow_def_of_pos (by linarith [one_le_b n])]
  ring_nf

lemma hab (n : ℕ) : aR n ≤ D n * bR (n + 1) := by
  have := a_le_b n; have := one_le_D n; have := one_le_b (n + 1)
  nlinarith

lemma cast_a (n : ℕ) : ((OMA.S_oeis_a186232.a n : ℚ) : ℝ) = aR n := by
  unfold OMA.S_oeis_a186232.a aR
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro k _
  unfold OMA.S_oeis_a186232.T TR
  split_ifs <;> push_cast <;> rfl

lemma cast_b (n : ℕ) : ((OMA.S_oeis_a186232.b n : ℚ) : ℝ) = bR n := by
  unfold OMA.S_oeis_a186232.b bR
  push_cast
  rfl

end A186232aux

open A186232aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a186232.main := by
  obtain ⟨L, hL⟩ := xs_tendsto
  have hb := bpow_tendsto L hL
  have ha := dir aR bR one_le_a one_le_b hab (fun n => b_le_a n) _ hb
  refine ⟨Real.exp L, ?_, ?_⟩
  · simp only [cast_a]; exact ha
  · simp only [cast_b]; exact hb

-- The statement statements/oeis-a186232.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
