import OMAStatements.S_oeis_a060298
import Mathlib

namespace OMA.P_oeis_a060298
open Filter Topology

/-- Pairs (x, y), x, y ≥ 2, with x^y < 10^d. -/
def T (d : ℕ) : Set (ℕ × ℕ) := {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ^ p.2 < 10 ^ d}

/-- The sixth root of ten. -/
noncomputable def q : ℝ := (10 : ℝ) ^ ((1 : ℝ) / 6)

lemma q_pow6 : q ^ 6 = 10 := by
  unfold q
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma q_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma q_pos : 0 < q := lt_trans one_pos q_gt1

lemma sqrt10 : Real.sqrt 10 = q ^ 3 := by
  have h : (10 : ℝ) = (q ^ 3) ^ 2 := by rw [← pow_mul]; exact q_pow6.symm
  have h3 : (0 : ℝ) ≤ q ^ 3 := (pow_pos q_pos 3).le
  calc Real.sqrt 10 = Real.sqrt ((q ^ 3) ^ 2) := by rw [← h]
    _ = q ^ 3 := Real.sqrt_sq h3

lemma ten_pow (d : ℕ) : (10 : ℝ) ^ d = (q ^ d) ^ 6 := by
  rw [← q_pow6, ← pow_mul, ← pow_mul, mul_comm]

lemma Q_ge1 (d : ℕ) : 1 ≤ q ^ d := one_le_pow₀ q_gt1.le

/-- A finite superset of `T d`. -/
noncomputable def F (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 2 ⌈(q ^ d) ^ 3⌉₊ ×ˢ {2}) ∪ (Finset.range ⌈(q ^ d) ^ 2⌉₊ ×ˢ Finset.Ico 3 (4 * d))

lemma T_sub (d : ℕ) : T d ⊆ ↑(F d) := by
  rintro ⟨x, y⟩ ⟨hx, hy, h⟩
  simp only at hx hy h
  have hQ : (0 : ℝ) ≤ q ^ d := (pow_pos q_pos d).le
  have hr : ((x : ℝ)) ^ y < (q ^ d) ^ 6 := by
    rw [← ten_pow]; exact_mod_cast h
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  simp only [F, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_singleton, Finset.mem_range]
  rcases Nat.eq_or_lt_of_le hy with h2 | h3
  · left
    subst h2
    refine ⟨⟨hx, ?_⟩, rfl⟩
    rw [Nat.lt_ceil]
    have : ((x : ℝ)) ^ 2 < ((q ^ d) ^ 3) ^ 2 := by rw [← pow_mul]; exact hr
    exact lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hQ 3) this
  · right
    refine ⟨?_, h3, ?_⟩
    · rw [Nat.lt_ceil]
      have h1 : ((x : ℝ)) ^ 3 ≤ (x : ℝ) ^ y := pow_le_pow_right₀ hx1 h3
      have : ((x : ℝ)) ^ 3 < ((q ^ d) ^ 2) ^ 3 := by
        rw [← pow_mul]; exact lt_of_le_of_lt h1 hr
      exact lt_of_pow_lt_pow_left₀ 3 (pow_nonneg hQ 2) this
    · have h1 : 2 ^ y ≤ x ^ y := Nat.pow_le_pow_left hx y
      have h2 : 10 ^ d ≤ 2 ^ (4 * d) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
        (lt_of_le_of_lt h1 (lt_of_lt_of_le h h2))

lemma F_card (d : ℕ) : (F d).card ≤ ⌈(q ^ d) ^ 3⌉₊ + ⌈(q ^ d) ^ 2⌉₊ * (4 * d) := by
  unfold F
  refine le_trans (Finset.card_union_le _ _) ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Nat.card_Ico,
    Nat.card_Ico, Finset.card_range]
  have : ⌈(q ^ d) ^ 2⌉₊ * (4 * d - 3) ≤ ⌈(q ^ d) ^ 2⌉₊ * (4 * d) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

lemma T_fin (d : ℕ) : (T d).Finite := (F d).finite_toSet.subset (T_sub d)

lemma T_mono (d : ℕ) : T d ⊆ T (d + 1) := by
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h1, h2, lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d))⟩

/-- Number of pairs below 10^d. -/
noncomputable def N (d : ℕ) : ℕ := (T d).ncard

lemma N_upper (d : ℕ) : (N d : ℝ) ≤ (q ^ d) ^ 3 + 1 + ((q ^ d) ^ 2 + 1) * (4 * d) := by
  have hQ : (0 : ℝ) ≤ q ^ d := (pow_pos q_pos d).le
  have h1 : N d ≤ (F d).card := by
    unfold N
    rw [← Set.ncard_coe_finset (F d)]
    exact Set.ncard_le_ncard (T_sub d) (F d).finite_toSet
  have h2 : (N d : ℝ) ≤ (⌈(q ^ d) ^ 3⌉₊ : ℝ) + (⌈(q ^ d) ^ 2⌉₊ : ℝ) * (4 * d) := by
    exact_mod_cast le_trans h1 (F_card d)
  have h3 := Nat.ceil_lt_add_one (pow_nonneg hQ 3)
  have h4 := Nat.ceil_lt_add_one (pow_nonneg hQ 2)
  have h5 : (0 : ℝ) ≤ 4 * (d : ℝ) := by positivity
  have h6 := mul_le_mul_of_nonneg_right h4.le h5
  linarith

lemma N_lower (d : ℕ) : (q ^ d) ^ 3 - 2 ≤ (N d : ℝ) := by
  have hQ : (0 : ℝ) ≤ q ^ d := (pow_pos q_pos d).le
  set c := ⌈(q ^ d) ^ 3⌉₊ with hc
  have hsub : (↑((Finset.Ico 2 c).image (fun x : ℕ => (x, 2))) : Set (ℕ × ℕ)) ⊆ T d := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [Finset.mem_Ico] at hx
    refine ⟨hx.1, le_refl 2, ?_⟩
    have h1 : (x : ℝ) < (q ^ d) ^ 3 := Nat.lt_ceil.mp hx.2
    have h2 : ((x : ℝ)) ^ 2 < (10 : ℝ) ^ d := by
      rw [ten_pow]
      calc ((x : ℝ)) ^ 2 < ((q ^ d) ^ 3) ^ 2 :=
            pow_lt_pow_left₀ h1 (Nat.cast_nonneg x) (by norm_num)
        _ = (q ^ d) ^ 6 := by rw [← pow_mul]
    show x ^ 2 < 10 ^ d
    exact_mod_cast h2
  have h1 : c - 2 ≤ N d := by
    have := Set.ncard_le_ncard hsub (T_fin d)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
      (fun x y h => (Prod.mk.inj h).1), Nat.card_Ico] at this
    exact this
  have h2 : c ≤ N d + 2 := by omega
  have h3 : (c : ℝ) ≤ (N d : ℝ) + 2 := by exact_mod_cast h2
  have h4 : (q ^ d) ^ 3 ≤ (c : ℝ) := Nat.le_ceil _
  linarith

lemma a_succ (d : ℕ) : (OMA.S_oeis_a060298.a (d + 1) : ℝ) = (N (d + 1) : ℝ) - (N d : ℝ) := by
  have hset : {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 10 ^ (d + 1 - 1) ≤ p.1 ^ p.2 ∧
      p.1 ^ p.2 < 10 ^ (d + 1)} = T (d + 1) \ T d := by
    ext p
    simp only [T, Set.mem_sdiff, Set.mem_ofPred_eq, Nat.add_sub_cancel]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.2⟩, fun h' => absurd h'.2.2 (not_lt.mpr h.2.2.1)⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, not_lt.mp (fun h' => h.2 ⟨h.1.1, h.1.2.1, h'⟩), h.1.2.2⟩
  have h1 : OMA.S_oeis_a060298.a (d + 1) = N (d + 1) - N d := by
    unfold OMA.S_oeis_a060298.a N
    rw [hset]
    exact Set.ncard_sdiff (T_mono d) (T_fin d)
  have h2 : N d ≤ N (d + 1) := Set.ncard_le_ncard (T_mono d) (T_fin (d + 1))
  rw [h1, Nat.cast_sub h2]

/-- Normalized count. -/
noncomputable def h (d : ℕ) : ℝ := (N d : ℝ) / (q ^ d) ^ 3

/-- Error term. -/
noncomputable def e (d : ℕ) : ℝ := 8 * ((d : ℝ) ^ 1 / q ^ d) + 2 * ((d : ℝ) ^ 0 / q ^ d)

lemma e_tendsto : Tendsto e atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 q_gt1
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 q_gt1
  have := (h1.const_mul 8).add (h0.const_mul 2)
  rw [show (8 : ℝ) * 0 + 2 * 0 = 0 by norm_num] at this
  exact this

lemma e_mul (d : ℕ) : e d * (q ^ d) ^ 3 = 8 * d * (q ^ d) ^ 2 + 2 * (q ^ d) ^ 2 := by
  have hQ : (0 : ℝ) < q ^ d := pow_pos q_pos d
  unfold e
  field_simp

lemma h_tendsto : Tendsto h atTop (𝓝 1) := by
  have hl : Tendsto (fun d => 1 - e d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub e_tendsto
  have hu : Tendsto (fun d => 1 + e d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add e_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro d
    have hQ : (0 : ℝ) < q ^ d := pow_pos q_pos d
    have hQ1 := Q_ge1 d
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    show 1 - e d ≤ (N d : ℝ) / (q ^ d) ^ 3
    rw [le_div_iff₀ (pow_pos hQ 3), sub_mul, e_mul]
    have := N_lower d
    nlinarith [mul_nonneg hd (pow_nonneg hQ.le 2), pow_le_pow_left₀ zero_le_one hQ1 2]
  · intro d
    have hQ : (0 : ℝ) < q ^ d := pow_pos q_pos d
    have hQ1 := Q_ge1 d
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    show (N d : ℝ) / (q ^ d) ^ 3 ≤ 1 + e d
    rw [div_le_iff₀ (pow_pos hQ 3), add_mul, e_mul]
    have := N_upper d
    have h2 : (1 : ℝ) ≤ (q ^ d) ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hQ1 2
      simpa using this
    nlinarith [mul_nonneg hd (sub_nonneg.mpr h2)]

/-- Normalized sequence term. -/
noncomputable def g (d : ℕ) : ℝ := (OMA.S_oeis_a060298.a (d + 1) : ℝ) / (q ^ (d + 1)) ^ 3

lemma g_eq (d : ℕ) : g d = h (d + 1) - h d * (1 / q ^ 3) := by
  have hq := q_pos
  have hQ : (0 : ℝ) < q ^ d := pow_pos q_pos d
  unfold g h
  rw [a_succ]
  field_simp
  ring

lemma g_tendsto : Tendsto g atTop (𝓝 (1 - 1 / q ^ 3)) := by
  have h1 : Tendsto (fun d => h (d + 1)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr h_tendsto
  have h2 := h1.sub (h_tendsto.mul_const (1 / q ^ 3))
  rw [one_mul] at h2
  exact h2.congr (fun d => (g_eq d).symm)

lemma ten_pow' (m : ℕ) : (10 : ℝ) ^ (m + 1) = (q ^ (2 * m + 1 + 1)) ^ 3 := by
  rw [← q_pow6]; ring

lemma ten_pow'' (m : ℕ) : (10 : ℝ) ^ (m + 1) = (q ^ (2 * m + 1)) ^ 3 * q ^ 3 := by
  rw [← q_pow6]; ring

theorem both :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a060298.a (2 * n) : ℝ) / 10 ^ n) atTop
      (𝓝 (1 - 1 / Real.sqrt 10)) ∧
    Tendsto (fun n : ℕ => (OMA.S_oeis_a060298.a (2 * n - 1) : ℝ) / 10 ^ n) atTop
      (𝓝 (1 / Real.sqrt 10 - 1 / 10)) := by
  have hq := q_pos
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1, sqrt10]
    have ht : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by show m ≤ 2 * m + 1; omega) tendsto_id
    refine (g_tendsto.comp ht).congr (fun m => ?_)
    show g (2 * m + 1) = _
    unfold g
    rw [ten_pow']
    rfl
  · rw [← tendsto_add_atTop_iff_nat 1, sqrt10]
    have ht : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by show m ≤ 2 * m; omega) tendsto_id
    have h2 := (g_tendsto.comp ht).mul_const (1 / q ^ 3)
    have hlim : (1 - 1 / q ^ 3) * (1 / q ^ 3) = 1 / q ^ 3 - 1 / 10 := by
      have : (10 : ℝ) = q ^ 3 * q ^ 3 := by rw [← q_pow6]; ring
      rw [this]
      field_simp
    rw [hlim] at h2
    refine h2.congr (fun m => ?_)
    show g (2 * m) * (1 / q ^ 3) = _
    unfold g
    rw [ten_pow'', show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    field_simp

end OMA.P_oeis_a060298

theorem OMA.solution : type_of% @OMA.S_oeis_a060298.main := OMA.P_oeis_a060298.both
