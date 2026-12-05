import OMAStatements.S_mo_310557

namespace OMA.S_mo_310557.Proof

open Finset Filter Topology

lemma strictMono_add_le {a : ℕ → ℕ} (ha : StrictMono a) (i : ℕ) : a 0 + i ≤ a i := by
  simpa [Nat.add_comm] using ha.add_le_nat i 0

lemma factor_eq_one_add {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (m : ℝ) ^ k / ((m : ℝ) ^ k - 1) = 1 + 1 / ((m : ℝ) ^ k - 1) := by
  have hden : (m : ℝ) ^ k - 1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ (by exact_mod_cast (show 1 < m by omega)) (by omega : k ≠ 0)).ne'
  field_simp [hden]
  ring

lemma summable_inv_sq_succ : Summable (fun i : ℕ => (1 : ℝ) / (i + 1 : ℝ) ^ 2) := by
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact (h2.comp_injective Nat.succ_injective).congr (fun i => by simp [Nat.succ_eq_add_one])

lemma summable_inv_pow_sub_one {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : 2 ≤ a 0)
    {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun i : ℕ => 1 / ((a i : ℝ) ^ k - 1)) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) summable_inv_sq_succ
  · have hai : 2 ≤ a i := le_trans ha0 (le_trans (Nat.le_add_right _ i) (strictMono_add_le ha i))
    have haiR : (2 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hai
    have hpow : (4 : ℝ) ≤ (a i : ℝ) ^ k := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (a i : ℝ) ^ 2 := by gcongr
        _ ≤ (a i : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
    have hden_pos : (0 : ℝ) < (a i : ℝ) ^ k - 1 := by linarith
    exact div_nonneg zero_le_one (le_of_lt hden_pos)
  · have hai : i + 2 ≤ a i := by
      have h1 := strictMono_add_le ha i
      omega
    have haiR : (i : ℝ) + 2 ≤ (a i : ℝ) := by exact_mod_cast hai
    have hpow : ((i : ℝ) + 2) ^ 2 ≤ (a i : ℝ) ^ k := by
      calc
        ((i : ℝ) + 2) ^ 2 ≤ (a i : ℝ) ^ 2 := by gcongr
        _ ≤ (a i : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
    have hden : (i + 1 : ℝ) ^ 2 ≤ (a i : ℝ) ^ k - 1 := by nlinarith
    have hpos : (0 : ℝ) < (i + 1 : ℝ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le hpos hden

lemma multipliable_seq {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : 2 ≤ a 0)
    {k : ℕ} (hk : 2 ≤ k) :
    Multipliable (fun i : ℕ => (a i : ℝ) ^ k / ((a i : ℝ) ^ k - 1)) := by
  have hm := Real.multipliable_one_add_of_summable (summable_inv_pow_sub_one ha ha0 hk)
  refine hm.congr (fun i => ?_)
  have hai : 2 ≤ a i := le_trans ha0 (le_trans (Nat.le_add_right _ i) (strictMono_add_le ha i))
  exact (factor_eq_one_add hai hk).symm

lemma one_lt_factor {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    1 < (m : ℝ) ^ k / ((m : ℝ) ^ k - 1) := by
  rw [factor_eq_one_add hm hk]
  exact lt_add_of_pos_right _ (one_div_pos.mpr (sub_pos.mpr
    (one_lt_pow₀ (by exact_mod_cast (show 1 < m by omega)) (by omega : k ≠ 0))))

lemma lower_bound_f {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : 2 ≤ a 0)
    {k : ℕ} (hk : 2 ≤ k) :
    1 + 1 / (a 0 : ℝ) ^ k < OMA.S_mo_310557.f k a := by
  have hpow : 1 < (a 0 : ℝ) ^ k :=
    one_lt_pow₀ (by exact_mod_cast (show 1 < a 0 by omega)) (by omega : k ≠ 0)
  have hgt : 1 + 1 / (a 0 : ℝ) ^ k <
      (a 0 : ℝ) ^ k / ((a 0 : ℝ) ^ k - 1) := by
    rw [factor_eq_one_add ha0 hk]
    simpa only [add_comm] using
      add_lt_add_left (one_div_lt_one_div_of_lt (sub_pos.mpr hpow) (by linarith)) (1 : ℝ)
  apply hgt.trans_le
  refine ge_of_tendsto (multipliable_seq ha ha0 hk).hasProd.tendsto_prod_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.prod_range_succ']
  apply le_mul_of_one_le_left (zero_le_one.trans (one_lt_factor ha0 hk).le)
  exact Finset.one_le_prod (fun i _ => (one_lt_factor
    (ha0.trans (ha.monotone (Nat.zero_le _))) hk).le)

lemma upper_bound_f {b : ℕ → ℕ} (hb : StrictMono b) {N k : ℕ}
    (hN3 : 3 ≤ N) (hb0N : N ≤ b 0) (hk2 : 2 ≤ k) :
    OMA.S_mo_310557.f k b ≤
      Real.exp ((2 * (∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2)) / (N : ℝ) ^ (k - 2)) := by
  have hb0 : 2 ≤ b 0 := by omega
  let u : ℕ → ℝ := fun i => 1 / ((b i : ℝ) ^ k - 1)
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i => by
    have hbi : 2 ≤ b i := le_trans hb0 (le_trans (Nat.le_add_right _ i) (strictMono_add_le hb i))
    have hbiR : (2 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hbi
    have hpow : (4 : ℝ) ≤ (b i : ℝ) ^ k := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (b i : ℝ) ^ 2 := by gcongr
        _ ≤ (b i : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk2
    have hden_pos : (0 : ℝ) < (b i : ℝ) ^ k - 1 := by linarith
    exact div_nonneg zero_le_one (le_of_lt hden_pos)
  have hu_sum : Summable u := summable_inv_pow_sub_one hb hb0 hk2
  have hu_le : ∀ i : ℕ, u i ≤ (2 / (N : ℝ) ^ (k - 2)) * (1 / (i + 1 : ℝ) ^ 2) := by
    intro i
    have hbi : N + i ≤ b i := le_trans (Nat.add_le_add_right hb0N i) (strictMono_add_le hb i)
    have hbiN : (N : ℝ) + (i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hbi
    have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hbi_ge3 : (3 : ℝ) ≤ (b i : ℝ) := by linarith
    have hpow_ge9 : (9 : ℝ) ≤ (b i : ℝ) ^ k := by
      calc
        (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
        _ ≤ (b i : ℝ) ^ 2 := by gcongr
        _ ≤ (b i : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk2
    have hsub_ge : (b i : ℝ) ^ k / 2 ≤ (b i : ℝ) ^ k - 1 := by linarith
    have hpow_split : (N : ℝ) ^ (k - 2) * (i + 1 : ℝ) ^ 2 ≤ (b i : ℝ) ^ k := by
      have hk_eq : k = (k - 2) + 2 := by omega
      have h1 : (N : ℝ) ^ (k - 2) ≤ (b i : ℝ) ^ (k - 2) := by
        gcongr
        linarith
      have h2 : (i + 1 : ℝ) ^ 2 ≤ (b i : ℝ) ^ 2 := by
        gcongr
        linarith
      calc
        (N : ℝ) ^ (k - 2) * (i + 1 : ℝ) ^ 2 ≤ (b i : ℝ) ^ (k - 2) * (b i : ℝ) ^ 2 := by gcongr
        _ = (b i : ℝ) ^ ((k - 2) + 2) := (pow_add _ _ _).symm
        _ = (b i : ℝ) ^ k := by rw [← hk_eq]
    have hden_ge : ((N : ℝ) ^ (k - 2) * (i + 1 : ℝ) ^ 2) / 2 ≤ (b i : ℝ) ^ k - 1 := by linarith
    have hpos_lhs : 0 < ((N : ℝ) ^ (k - 2) * (i + 1 : ℝ) ^ 2) / 2 := by positivity
    have hstep := one_div_le_one_div_of_le hpos_lhs hden_ge
    calc
      u i = 1 / ((b i : ℝ) ^ k - 1) := rfl
      _ ≤ 1 / (((N : ℝ) ^ (k - 2) * (i + 1 : ℝ) ^ 2) / 2) := hstep
      _ = (2 / (N : ℝ) ^ (k - 2)) * (1 / (i + 1 : ℝ) ^ 2) := by
        have hN0 : (N : ℝ) ^ (k - 2) ≠ 0 := by positivity
        have hi0 : (i + 1 : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hN0, hi0]
  have htsum_le : ∑' i : ℕ, u i ≤ (2 * (∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2)) / (N : ℝ) ^ (k - 2) := by
    have h1 := hu_sum.tsum_le_tsum hu_le (summable_inv_sq_succ.mul_left (2 / (N : ℝ) ^ (k - 2)))
    rw [tsum_mul_left] at h1
    linarith [show (2 / (N : ℝ) ^ (k - 2)) * (∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2) =
      (2 * (∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2)) / (N : ℝ) ^ (k - 2) by ring]
  have hfkb_eq : OMA.S_mo_310557.f k b = ∏' i : ℕ, (1 + u i) := by
    unfold OMA.S_mo_310557.f
    congr 1
    ext i
    have hbi : 2 ≤ b i := le_trans hb0 (le_trans (Nat.le_add_right _ i) (strictMono_add_le hb i))
    exact factor_eq_one_add hbi hk2
  rw [hfkb_eq]
  have hmb1 : Multipliable (fun i : ℕ => 1 + u i) := Real.multipliable_one_add_of_summable hu_sum
  refine hmb1.tprod_le_of_prod_range_le (fun m => ?_)
  calc
    ∏ i ∈ Finset.range m, (1 + u i)
        ≤ Real.exp (∑ i ∈ Finset.range m, u i) := Real.prod_one_add_le_exp_sum _ hu_nonneg
    _ ≤ Real.exp (∑' i : ℕ, u i) := Real.exp_le_exp.mpr (hu_sum.sum_le_tsum _ (fun i _ => hu_nonneg i))
    _ ≤ Real.exp ((2 * (∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2)) / (N : ℝ) ^ (k - 2)) :=
        Real.exp_le_exp.mpr htsum_le

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  nlinarith

lemma contradiction_of_lt {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : 2 ≤ a 0) (hlt0 : a 0 < b 0)
    (heq : ∀ k : ℕ, 2 ≤ k → OMA.S_mo_310557.f k a = OMA.S_mo_310557.f k b) : False := by
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, a 0 = M := ⟨a 0, rfl⟩
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, M + 1 = N := ⟨M + 1, rfl⟩
  have hM2 : 2 ≤ M := by omega
  have hN3 : 3 ≤ N := by omega
  have hb0N : N ≤ b 0 := by omega
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, ∑' i : ℕ, (1 : ℝ) / (i + 1 : ℝ) ^ 2 = C := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [← hC_eq]; exact tsum_nonneg (fun _ => by positivity)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hratio : 1 < (N : ℝ) / (M : ℝ) := by
    rw [one_lt_div hMpos]
    exact_mod_cast (by omega : M < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have ht1 : Tendsto (fun k : ℕ => ((N : ℝ) / (M : ℝ)) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  have ht2 : Tendsto (fun k : ℕ => (N : ℝ) ^ (k - 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hN1).comp (tendsto_sub_atTop_nat 2)
  have hev1 : ∀ᶠ k : ℕ in atTop, 4 * C * (N : ℝ) ^ 2 < ((N : ℝ) / (M : ℝ)) ^ k :=
    ht1.eventually_gt_atTop (4 * C * (N : ℝ) ^ 2)
  have hev2 : ∀ᶠ k : ℕ in atTop, 4 * C ≤ (N : ℝ) ^ (k - 2) :=
    ht2.eventually_ge_atTop (4 * C)
  have hev3 : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_ge_atTop 2
  obtain ⟨k, hk_lt, hk_le, hk2⟩ := (hev1.and (hev2.and hev3)).exists
  have ha_gt := lower_bound_f ha ha0 hk2
  rw [hM_eq] at ha_gt
  have hb_le := upper_bound_f hb hN3 hb0N hk2
  rw [hC_eq] at hb_le
  have hNkpos : (0 : ℝ) < (N : ℝ) ^ (k - 2) := by positivity
  have hx0 : 0 ≤ (2 * C) / (N : ℝ) ^ (k - 2) := by positivity
  have hx1 : (2 * C) / (N : ℝ) ^ (k - 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNkpos (by norm_num)]
    linarith
  have hexp := exp_le_one_add_two_mul hx0 hx1
  have hpow_eq : ((N : ℝ) / (M : ℝ)) ^ k = ((N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2) / (M : ℝ) ^ k := by
    have hk_eq : k = (k - 2) + 2 := by omega
    rw [div_pow]
    congr 1
    calc
      (N : ℝ) ^ k = (N : ℝ) ^ ((k - 2) + 2) := by rw [← hk_eq]
      _ = (N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2 := pow_add _ _ _
  rw [hpow_eq, lt_div_iff₀ (by positivity)] at hk_lt
  have hmain : 4 * C * (M : ℝ) ^ k < (N : ℝ) ^ (k - 2) := by
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hmul : (4 * C * (M : ℝ) ^ k) * (N : ℝ) ^ 2 < (N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hN2pos)
  have hMkpos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  have h2x_lt : 2 * ((2 * C) / (N : ℝ) ^ (k - 2)) < 1 / (M : ℝ) ^ k := by
    calc
      2 * ((2 * C) / (N : ℝ) ^ (k - 2)) = (4 * C) / (N : ℝ) ^ (k - 2) := by ring
      _ < 1 / (M : ℝ) ^ k := by
        rw [div_lt_div_iff₀ hNkpos hMkpos]
        linarith
  have heqk := heq k hk2
  linarith

lemma exists_first_ne {a b : ℕ → ℕ} (hne : a ≠ b) :
    ∃ n : ℕ, (∀ i < n, a i = b i) ∧ a n ≠ b n := by
  have hex : ∃ i, a i ≠ b i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  refine ⟨Nat.find hex, fun i hi => ?_, Nat.find_spec hex⟩
  by_contra hne_i
  exact Nat.find_min hex hi hne_i

lemma eq_shift_of_eq {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : 2 ≤ a 0) (hb0 : 2 ≤ b 0) (n : ℕ) (hlt : ∀ i < n, a i = b i)
    (heq : ∀ k : ℕ, 2 ≤ k → OMA.S_mo_310557.f k a = OMA.S_mo_310557.f k b) :
    ∀ k : ℕ, 2 ≤ k →
      OMA.S_mo_310557.f k (fun i => a (i + n)) = OMA.S_mo_310557.f k (fun i => b (i + n)) := by
  intro k hk
  have ha' : StrictMono (fun i => a (i + n)) := ha.comp (fun _ _ h => by omega)
  have hb' : StrictMono (fun i => b (i + n)) := hb.comp (fun _ _ h => by omega)
  have ha'0 : 2 ≤ a (0 + n) := le_trans ha0 (ha.monotone (Nat.zero_le _))
  have hb'0 : 2 ≤ b (0 + n) := le_trans hb0 (hb.monotone (Nat.zero_le _))
  have hma_shift : Multipliable (fun i => (a (i + n) : ℝ) ^ k / ((a (i + n) : ℝ) ^ k - 1)) :=
    multipliable_seq ha' ha'0 hk
  have hmb_shift : Multipliable (fun i => (b (i + n) : ℝ) ^ k / ((b (i + n) : ℝ) ^ k - 1)) :=
    multipliable_seq hb' hb'0 hk
  have hsa := Multipliable.prod_mul_tprod_nat_mul'
    (f := fun i => (a i : ℝ) ^ k / ((a i : ℝ) ^ k - 1)) (k := n) hma_shift
  have hsb := Multipliable.prod_mul_tprod_nat_mul'
    (f := fun i => (b i : ℝ) ^ k / ((b i : ℝ) ^ k - 1)) (k := n) hmb_shift
  have hpref : (∏ i ∈ Finset.range n, ((a i : ℝ) ^ k / ((a i : ℝ) ^ k - 1))) =
      (∏ i ∈ Finset.range n, ((b i : ℝ) ^ k / ((b i : ℝ) ^ k - 1))) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [hlt i hi]
  have hpref_ne : (∏ i ∈ Finset.range n, ((a i : ℝ) ^ k / ((a i : ℝ) ^ k - 1))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hai : 2 ≤ a i := le_trans ha0 (ha.monotone (Nat.zero_le _))
    have h1 := one_lt_factor hai hk
    linarith
  have hfk := heq k hk
  unfold OMA.S_mo_310557.f at hfk ⊢
  rw [← hsa, ← hsb, ← hpref] at hfk
  exact mul_left_cancel₀ hpref_ne hfk

end OMA.S_mo_310557.Proof

theorem OMA.solution : type_of% @OMA.S_mo_310557.main := by
  intro a b ha hb ha0 hb0 heq
  by_contra hne
  obtain ⟨n, hlt, hn⟩ := OMA.S_mo_310557.Proof.exists_first_ne hne
  have ha' : StrictMono (fun i => a (i + n)) := ha.comp (fun _ _ h => by omega)
  have hb' : StrictMono (fun i => b (i + n)) := hb.comp (fun _ _ h => by omega)
  have ha'0 : 2 ≤ a (0 + n) := le_trans ha0 (ha.monotone (Nat.zero_le _))
  have hb'0 : 2 ≤ b (0 + n) := le_trans hb0 (hb.monotone (Nat.zero_le _))
  have heq' := OMA.S_mo_310557.Proof.eq_shift_of_eq ha hb ha0 hb0 n hlt heq
  rcases lt_trichotomy (a (0 + n)) (b (0 + n)) with hlt0 | heq0 | hgt0
  · exact OMA.S_mo_310557.Proof.contradiction_of_lt ha' hb' ha'0 hlt0 heq'
  · exact hn (by simpa using heq0)
  · exact OMA.S_mo_310557.Proof.contradiction_of_lt hb' ha' hb'0 hgt0 (fun k hk => (heq' k hk).symm)
