import OMAStatements.S_mo_437968

namespace MO437968Proof

open Filter Topology OMA.S_mo_437968

def b (n : ℕ) : ℕ :=
  if (Nat.log 100 n) % 2 = 0 then
    (if n % 3 = 1 then 1 else 0)
  else
    (if n % 3 = 2 then 1 else 0)

def f (n : ℕ) : ℂ := (b n : ℂ)

lemma b_le_one (n : ℕ) : b n ≤ 1 := by
  unfold b
  split_ifs <;> omega

lemma b_eq_of_block {k n : ℕ} (hn1 : 100 ^ k ≤ n) (hn2 : n < 100 ^ (k + 1)) :
    b n = if n % 3 = (if k % 2 = 0 then 1 else 2) then 1 else 0 := by
  have hpos : n ≠ 0 := by
    have : 1 ≤ 100 ^ k := Nat.one_le_pow k 100 (by norm_num)
    omega
  have hlog : Nat.log 100 n = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hn2)
    · exact Nat.le_log_of_pow_le (by norm_num) hn1
  unfold b
  rw [hlog]
  by_cases hpar : k % 2 = 0
  · simp [hpar]
  · have hpar1 : k % 2 = 1 := by omega
    simp [hpar1]

lemma S_eq_nat (N a : ℕ) :
    S f (N : ℝ) a 3 =
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD 3]), b n : ℕ) : ℂ) := by
  unfold S f
  rw [Nat.floor_natCast, Nat.cast_sum]

lemma T_eq_S1_add_S2 (N : ℕ) :
    T f (N : ℝ) 3 = S f (N : ℝ) 1 3 + S f (N : ℝ) 2 3 := by
  unfold T S
  rw [Nat.floor_natCast, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hn, hcop⟩
      have hnd : ¬ 3 ∣ n := fun hd => by
        have h1 : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd hd (dvd_refl 3)
        have h2 : Nat.gcd n 3 = 1 := hcop
        omega
      have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · exact Or.inl ⟨hn, by simp [Nat.ModEq, h1]⟩
      · exact Or.inr ⟨hn, by simp [Nat.ModEq, h2]⟩
    · rintro (⟨hn, h1⟩ | ⟨hn, h2⟩)
      · refine ⟨hn, ?_⟩
        rw [Nat.ModEq] at h1
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega))
      · refine ⟨hn, ?_⟩
        rw [Nat.ModEq] at h2
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega))
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have hm1 : n % 3 = 1 := by simpa [Nat.ModEq] using hn1.2
    have hm2 : n % 3 = 2 := by simpa [Nat.ModEq] using hn2.2
    omega

lemma block_sum_ge {k r : ℕ} (hk : 1 ≤ k) (hr : r = 1 ∨ r = 2)
    (hkpar : r = if k % 2 = 0 then 1 else 2) :
    30 * 100 ^ k ≤
      ∑ n ∈ (Finset.Icc 1 (100 ^ (k + 1))).filter (fun n => n ≡ r [MOD 3]), b n := by
  set A := 100 ^ k
  set B := 100 ^ (k + 1)
  have hB : B = 100 * A := by simp [A, B, pow_succ']
  have hA : 100 ≤ A := by
    calc 100 = 100 ^ 1 := by norm_num
      _ ≤ 100 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set I := Finset.Ico (A / 3 + 1) (B / 3)
  let φ : ℕ → ℕ := fun j => 3 * j + r
  have hinj : Function.Injective φ := fun j₁ j₂ h => by dsimp [φ] at h; omega
  have hsub : I.image φ ⊆ (Finset.Icc 1 B).filter (fun n => n ≡ r [MOD 3]) := by
    rw [Finset.subset_iff]
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [φ]; rcases hr with rfl | rfl <;> omega
    · dsimp [φ]; rcases hr with rfl | rfl <;> omega
    · change (3 * j + r) % 3 = r % 3
      rcases hr with rfl | rfl <;> omega
  have hones : ∀ n ∈ I.image φ, b n = 1 := by
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    have hn1 : A ≤ φ j := by dsimp [φ]; omega
    have hn2 : φ j < B := by dsimp [φ]; omega
    rw [b_eq_of_block hn1 hn2, ← hkpar]
    have hmod : (φ j) % 3 = r := by dsimp [φ]; rcases hr with rfl | rfl <;> omega
    simp [hmod]
  calc 30 * A ≤ I.card := by rw [Nat.card_Ico]; omega
    _ = (I.image φ).card := (Finset.card_image_of_injective I hinj).symm
    _ = ∑ n ∈ I.image φ, b n := by
        rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n ≡ r [MOD 3]), b n :=
        Finset.sum_le_sum_of_subset hsub

lemma block_sum_le {k r' : ℕ} (hr' : r' = 1 ∨ r' = 2)
    (hkpar : r' ≠ if k % 2 = 0 then 1 else 2) :
    ∑ n ∈ (Finset.Icc 1 (100 ^ (k + 1))).filter (fun n => n ≡ r' [MOD 3]), b n ≤ 2 * 100 ^ k := by
  set A := 100 ^ k
  set B := 100 ^ (k + 1)
  have hA1 : 1 ≤ A := Nat.one_le_pow k 100 (by norm_num)
  set G := (Finset.Icc 1 B).filter (fun n => n ≡ r' [MOD 3])
  have hsum : ∑ n ∈ G, b n = ∑ n ∈ G.filter (fun n => b n ≠ 0), b n := by
    rw [← Finset.sum_filter_ne_zero]
  have hsub : G.filter (fun n => b n ≠ 0) ⊆ Finset.range A ∪ {B} := by
    rw [Finset.subset_iff]
    intro n hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
    rcases hn with ⟨⟨⟨_, hnB⟩, hmod⟩, hbnz⟩
    by_cases hnA : n < A
    · exact Or.inl hnA
    · have hgeA : A ≤ n := by omega
      rcases lt_or_eq_of_le hnB with hltB | rfl
      · exfalso
        apply hbnz
        rw [b_eq_of_block hgeA hltB]
        have hmod' : n % 3 = r' % 3 := hmod
        have hm : n % 3 = r' := by rcases hr' with rfl | rfl <;> omega
        simp [hm, hkpar]
      · exact Or.inr rfl
  calc ∑ n ∈ G, b n = ∑ n ∈ G.filter (fun n => b n ≠ 0), b n := hsum
    _ ≤ ∑ _n ∈ G.filter (fun n => b n ≠ 0), 1 := Finset.sum_le_sum (fun n _ => b_le_one n)
    _ = (G.filter (fun n => b n ≠ 0)).card := by simp
    _ ≤ (Finset.range A ∪ {B}).card := Finset.card_le_card hsub
    _ ≤ (Finset.range A).card + ({B} : Finset ℕ).card := Finset.card_union_le _ _
    _ = A + 1 := by simp
    _ ≤ 2 * A := by omega

lemma norm_c_le_of_sw {S1 S2 : ℕ} {c : ℂ} {e : ℝ}
    (hT : 0 < S1 + S2) (he : e ≤ 1 / 4)
    (hb : ‖(S1 : ℂ) - c * ((S1 + S2 : ℕ) : ℂ)‖ ≤ e * ‖c * ((S1 + S2 : ℕ) : ℂ)‖) :
    ‖c‖ ≤ 4 / 3 := by
  set T : ℕ := S1 + S2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnormc : ‖c * (T : ℂ)‖ = ‖c‖ * (T : ℝ) := by rw [norm_mul, Complex.norm_natCast]
  have htri : ‖c‖ * (T : ℝ) ≤ (S1 : ℝ) + (1 / 4 : ℝ) * (‖c‖ * (T : ℝ)) := by
    calc ‖c‖ * (T : ℝ) = ‖c * (T : ℂ)‖ := hnormc.symm
      _ = ‖(S1 : ℂ) - ((S1 : ℂ) - c * (T : ℂ))‖ := by ring_nf
      _ ≤ ‖(S1 : ℂ)‖ + ‖(S1 : ℂ) - c * (T : ℂ)‖ := norm_sub_le _ _
      _ ≤ (S1 : ℝ) + e * (‖c‖ * (T : ℝ)) := by
          rw [Complex.norm_natCast, ← hnormc]; gcongr
      _ ≤ (S1 : ℝ) + (1 / 4 : ℝ) * (‖c‖ * (T : ℝ)) := by
          gcongr
  have hST : (S1 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (by omega)
  nlinarith

lemma re_bounds_of_sw {S1 S2 : ℕ} {c : ℂ} {e : ℝ}
    (hT : 0 < S1 + S2) (he : e ≤ 1 / 4) (hc : ‖c‖ ≤ 4 / 3)
    (hb : ‖(S1 : ℂ) - c * ((S1 + S2 : ℕ) : ℂ)‖ ≤ e * ‖c * ((S1 + S2 : ℕ) : ℂ)‖) :
    (S1 : ℝ) - (1 / 3 : ℝ) * ((S1 + S2 : ℕ) : ℝ) ≤ c.re * ((S1 + S2 : ℕ) : ℝ) ∧
    c.re * ((S1 + S2 : ℕ) : ℝ) ≤ (S1 : ℝ) + (1 / 3 : ℝ) * ((S1 + S2 : ℕ) : ℝ) := by
  set T : ℕ := S1 + S2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnormc : ‖c * (T : ℂ)‖ = ‖c‖ * (T : ℝ) := by rw [norm_mul, Complex.norm_natCast]
  have hrhs : ‖(S1 : ℂ) - c * (T : ℂ)‖ ≤ (1 / 3 : ℝ) * (T : ℝ) := by
    calc ‖(S1 : ℂ) - c * (T : ℂ)‖ ≤ e * (‖c‖ * (T : ℝ)) := by rwa [← hnormc]
      _ ≤ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * (T : ℝ)) := by
          apply mul_le_mul he
          · exact mul_le_mul_of_nonneg_right hc hTpos.le
          · exact mul_nonneg (norm_nonneg _) hTpos.le
          · norm_num
      _ = (1 / 3 : ℝ) * (T : ℝ) := by ring
  have hre1 : (S1 : ℝ) - c.re * (T : ℝ) ≤ ‖(S1 : ℂ) - c * (T : ℂ)‖ := by
    have := Complex.re_le_norm ((S1 : ℂ) - c * (T : ℂ))
    simpa using this
  have hre2 : c.re * (T : ℝ) - (S1 : ℝ) ≤ ‖(S1 : ℂ) - c * (T : ℂ)‖ := by
    have := Complex.re_le_norm (c * (T : ℂ) - (S1 : ℂ))
    rw [norm_sub_rev] at this
    simpa using this
  constructor <;> linarith

lemma tendsto_rpow_log (C : ℝ) (hC : 0 < C) :
    Tendsto (fun x => (Real.log x) ^ C) atTop atTop :=
  (tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop

lemma sw_contra {Sx1 Sx2 Sy1 Sy2 A B : ℕ} {c : ℂ} {ex ey : ℝ}
    (_hA : 1 ≤ A) (_hB : 1 ≤ B)
    (hSx1 : 30 * A ≤ Sx1) (hSx2 : Sx2 ≤ 2 * A)
    (hSy2 : 30 * B ≤ Sy2) (hSy1 : Sy1 ≤ 2 * B)
    (hex : ex ≤ 1 / 4) (hey : ey ≤ 1 / 4)
    (hbx : ‖(Sx1 : ℂ) - c * ((Sx1 + Sx2 : ℕ) : ℂ)‖ ≤ ex * ‖c * ((Sx1 + Sx2 : ℕ) : ℂ)‖)
    (hby : ‖(Sy1 : ℂ) - c * ((Sy1 + Sy2 : ℕ) : ℂ)‖ ≤ ey * ‖c * ((Sy1 + Sy2 : ℕ) : ℂ)‖) :
    False := by
  have hTx_pos : 0 < Sx1 + Sx2 := by omega
  have hTy_pos : 0 < Sy1 + Sy2 := by omega
  have hTx_posR : (0 : ℝ) < ((Sx1 + Sx2 : ℕ) : ℝ) := Nat.cast_pos.mpr hTx_pos
  have hTy_posR : (0 : ℝ) < ((Sy1 + Sy2 : ℕ) : ℝ) := Nat.cast_pos.mpr hTy_pos
  have hc_bound : ‖c‖ ≤ 4 / 3 := norm_c_le_of_sw hTx_pos hex hbx
  have hre_x := (re_bounds_of_sw hTx_pos hex hc_bound hbx).1
  have hcre_low : (29 / 48 : ℝ) ≤ c.re := by
    have h1516 : 15 * (Sx1 + Sx2) ≤ 16 * Sx1 := by omega
    have h1516R : (15 : ℝ) * ((Sx1 + Sx2 : ℕ) : ℝ) ≤ 16 * (Sx1 : ℝ) := by exact_mod_cast h1516
    nlinarith
  have hre_y := (re_bounds_of_sw hTy_pos hey hc_bound hby).2
  have hcre_high : c.re ≤ 2 / 5 := by
    have h15 : 15 * Sy1 ≤ Sy1 + Sy2 := by omega
    have h15R : (15 : ℝ) * (Sy1 : ℝ) ≤ ((Sy1 + Sy2 : ℕ) : ℝ) := by exact_mod_cast h15
    nlinarith
  linarith

lemma sw_fails (C : ℝ) (hC : 0 < C) : ¬ SW f (fun x => (Real.log x) ^ C) := by
  intro ⟨g, hg⟩
  rcases hg 3 (by norm_num) 1 (by decide) with ⟨ε, hε, hbound⟩
  have hlog : ∀ᶠ x in atTop, (3 : ℝ) ≤ (Real.log x) ^ C :=
    (tendsto_rpow_log C hC).eventually_ge_atTop 3
  have hsmall : ∀ᶠ x in atTop, |ε x| < 1 / 4 := by
    have := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  have hall : ∀ᶠ x in atTop,
      |ε x| < 1 / 4 ∧ ‖S f x 1 3 - g 1 3 * T f x 3‖ ≤ ε x * ‖g 1 3 * T f x 3‖ := by
    filter_upwards [hlog, hbound, hsmall] with x hxlog hxb hxs
    exact ⟨hxs, hxb hxlog⟩
  rw [eventually_atTop] at hall
  rcases hall with ⟨M, hM⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge M
  let m : ℕ := m₀ + 1
  let Nx : ℕ := 100 ^ (2 * m + 1)
  let Ny : ℕ := 100 ^ (2 * m + 2)
  have hNx_ge : m ≤ Nx := by
    have : 2 * m + 1 ≥ m := by omega
    calc m ≤ 100 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num))
      _ ≤ 100 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) this
  have hMx : M ≤ (Nx : ℝ) := by
    have : (m : ℝ) ≤ (Nx : ℝ) := Nat.cast_le.mpr hNx_ge
    have : M ≤ (m : ℝ) := le_trans hm₀ (by exact_mod_cast (show m₀ ≤ m by omega))
    linarith
  have hMy : M ≤ (Ny : ℝ) := by
    have hxy : Nx ≤ Ny := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hMx (Nat.cast_le.mpr hxy)
  rcases hM (Nx : ℝ) hMx with ⟨hεx, hbx⟩
  rcases hM (Ny : ℝ) hMy with ⟨hεy, hby⟩
  have hS1x_eq : S f (Nx : ℝ) 1 3 =
      ((∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 1 [MOD 3]), b n : ℕ) : ℂ) := S_eq_nat Nx 1
  have hTx_eq : T f (Nx : ℝ) 3 =
      (((∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 1 [MOD 3]), b n +
         ∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 2 [MOD 3]), b n : ℕ) : ℂ)) := by
    rw [T_eq_S1_add_S2, S_eq_nat, S_eq_nat, ← Nat.cast_add]
  have hS1y_eq : S f (Ny : ℝ) 1 3 =
      ((∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 1 [MOD 3]), b n : ℕ) : ℂ) := S_eq_nat Ny 1
  have hTy_eq : T f (Ny : ℝ) 3 =
      (((∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 1 [MOD 3]), b n +
         ∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 2 [MOD 3]), b n : ℕ) : ℂ)) := by
    rw [T_eq_S1_add_S2, S_eq_nat, S_eq_nat, ← Nat.cast_add]
  rw [hS1x_eq, hTx_eq] at hbx
  rw [hS1y_eq, hTy_eq] at hby
  exact sw_contra
    (Nat.one_le_pow (2 * m) 100 (by norm_num))
    (Nat.one_le_pow (2 * m + 1) 100 (by norm_num))
    (block_sum_ge (k := 2 * m) (r := 1) (by omega) (Or.inl rfl) (by simp))
    (block_sum_le (k := 2 * m) (r' := 2) (Or.inr rfl) (by simp))
    (block_sum_ge (k := 2 * m + 1) (r := 2) (by omega) (Or.inr rfl) (by simp))
    (block_sum_le (k := 2 * m + 1) (r' := 1) (Or.inl rfl) (by simp))
    (abs_lt.mp hεx).2.le (abs_lt.mp hεy).2.le hbx hby

theorem main : ∃ f : ℕ → ℂ, ∀ C : ℝ, 0 < C → ¬ SW f (fun x => (Real.log x) ^ C) :=
  ⟨f, sw_fails⟩

end MO437968Proof

theorem OMA.solution : type_of% @OMA.S_mo_437968.main := @MO437968Proof.main
