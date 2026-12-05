import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1

namespace PartATest

def absOff (OFF x : ℕ) : ℕ :=
  if OFF ≤ x then x - OFF else OFF - x

inductive Res where
  | cont (u5 v5 e5 u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1 : ℕ) : Res
  | win : Res
  | fail : Res

def step1G (S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH : ℕ) : Res → Res
  | Res.win => Res.win
  | Res.fail => Res.fail
  | Res.cont u5 v5 e5 u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1 =>
    let scSum := (M * u2 + dOffMH) / D_val + u5
    let svSum := u2 + (M * v2 + dOffMH) / D_val + v5
    if scSum < OFF then Res.fail
    else if svSum < TWO_OFF then Res.fail
    else
      let scOff := scSum - OFF
      let svOff := svSum - TWO_OFF
      let absV2 := absOff OFF v2
      let se := 4 + (absV2 * H * H) / (D_val * D_val) + ((M + H) * e2) / D_val + e5
      let svTerm := (absOff OFF svOff * H) / D_val + 1
      let rhs := OFF + svTerm + se
      if S_val + rhs < scOff then Res.win
      else if scOff ≤ rhs then Res.fail
      else if S_TWO_OFF < scOff then Res.fail
      else if TWO_OFF < svOff then Res.fail
      else Res.cont u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1
        (S_TWO_OFF - scOff) (TWO_OFF - svOff) se

def step8G (S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH : ℕ) (r : Res) : Res :=
  step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
    (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
      (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
        (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
          (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
            (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
              (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH
                (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH r)))))))

def stepLoopG (S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH : ℕ) : ℕ → Res → Bool
  | _, Res.win => true
  | _, Res.fail => false
  | 0, _ => false
  | k + 1, r =>
    stepLoopG S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH k
      (step8G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH r)

noncomputable def valOffG (OFF x : ℕ) : ℝ := (x : ℝ) - (OFF : ℝ)

lemma absOff_cast (OFF x : ℕ) : (absOff OFF x : ℝ) = |valOffG OFF x| := by
  unfold absOff valOffG
  split_ifs with h
  · rw [Nat.cast_sub h, abs_of_nonneg]
    have hx : (OFF : ℝ) ≤ x := by exact_mod_cast h
    linarith only [hx]
  · push Not at h
    rw [Nat.cast_sub h.le, abs_of_nonpos]
    · ring
    · have hx : (x : ℝ) ≤ OFF := by exact_mod_cast h.le
      linarith only [hx]

lemma nat_div_cast_bounds (N D : ℕ) (hD : 0 < D) :
    (N : ℝ) / D - 1 ≤ ((N / D : ℕ) : ℝ) ∧ ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hdiv : D * (N / D) + N % D = N := Nat.div_add_mod N D
  have hmod : N % D < D := Nat.mod_lt N hD
  have hcast : (D : ℝ) * ((N / D : ℕ) : ℝ) + ((N % D : ℕ) : ℝ) = N := by exact_mod_cast hdiv
  have hm0 : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1 : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast hmod
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hDpos]
    nlinarith only [hcast, hm1]
  · rw [le_div_iff₀ hDpos]
    nlinarith only [hcast, hm0]

lemma mulDivOffG_bound (D_val OFF : ℕ) {M x : ℕ} (hD : 0 < D_val) (hMD : M ≤ D_val) :
    |((M * x + (D_val - M) * OFF) / D_val : ℕ) - (OFF : ℝ) - ((M : ℝ) / D_val) * valOffG OFF x| ≤ 1 := by
  obtain ⟨hl, hu⟩ := nat_div_cast_bounds (M * x + (D_val - M) * OFF) D_val hD
  have hexact : ((M * x + (D_val - M) * OFF : ℕ) : ℝ) / D_val - OFF =
      ((M : ℝ) / D_val) * valOffG OFF x := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hMD]
    unfold valOffG
    have hDne : (D_val : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
    ring
  rw [abs_le]
  constructor <;> linarith only [hl, hu, hexact]

lemma abs_add5 (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : |a + b + c| ≤ |a| + |b| + |c| := (abs_add_le (a + b) c).trans (add_le_add h1 le_rfl)
  have h3 : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
    (abs_add_le (a + b + c) d).trans (add_le_add h2 le_rfl)
  exact (abs_add_le (a + b + c + d) e).trans (add_le_add h3 le_rfl)

def ValidStateG (S_val D_val OFF : ℕ) (b : ℝ) (q : ℕ → ℝ) (M _H : ℕ) (k : ℕ) (r : Res) : Prop :=
  match r with
  | Res.win => False
  | Res.fail => True
  | Res.cont u5 v5 e5 u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1 =>
    let δ : ℝ := b - (M : ℝ) / D_val
    |q (k - 5) * S_val - (valOffG OFF u5 + valOffG OFF v5 * δ)| ≤ e5 ∧
    |q (k - 4) * S_val - (valOffG OFF u4 + valOffG OFF v4 * δ)| ≤ e4 ∧
    |q (k - 3) * S_val - (valOffG OFF u3 + valOffG OFF v3 * δ)| ≤ e3 ∧
    |q (k - 2) * S_val - (valOffG OFF u2 + valOffG OFF v2 * δ)| ≤ e2 ∧
    |q (k - 1) * S_val - (valOffG OFF u1 + valOffG OFF v1 * δ)| ≤ e1

lemma step1G_sound
    (S_val D_val OFF TWO_OFF S_TWO_OFF : ℕ)
    (hS : 0 < S_val) (hDnat : 0 < D_val)
    (h2off : TWO_OFF = 2 * OFF) (hs2off : S_TWO_OFF = S_val + TWO_OFF)
    {b : ℝ} {q rc : ℕ → ℝ} {M H k : ℕ}
    (hb0 : 0 ≤ b) (hMD : M + H ≤ D_val) (hδ : |b - (M : ℝ) / D_val| ≤ (H : ℝ) / D_val)
    (hk : 5 ≤ k)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5))
    {r : Res} (hr : ValidStateG S_val D_val OFF b q M H k r) :
    ValidStateG S_val D_val OFF b q M H (k + 1)
      (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H ((D_val - M) * OFF) r) := by
  cases r with
  | win => exact hr
  | fail => simp [step1G, ValidStateG]
  | cont u5 v5 e5 u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1 =>
    rcases hr with ⟨h5, h4, h3, h2, h1⟩
    unfold step1G
    dsimp only
    set dOffMH := (D_val - M) * OFF
    set scSum := (M * u2 + dOffMH) / D_val + u5
    set svSum := u2 + (M * v2 + dOffMH) / D_val + v5
    by_cases g1 : scSum < OFF
    · rw [if_pos g1]; simp [ValidStateG]
    rw [if_neg g1]
    by_cases g2 : svSum < TWO_OFF
    · rw [if_pos g2]; simp [ValidStateG]
    rw [if_neg g2]
    have hsc_ge : OFF ≤ scSum := Nat.le_of_not_lt g1
    have hsv_ge : TWO_OFF ≤ svSum := Nat.le_of_not_lt g2
    set scOff := scSum - OFF
    set svOff := svSum - TWO_OFF
    set se := 4 + (absOff OFF v2 * H * H) / (D_val * D_val) + ((M + H) * e2) / D_val + e5
    set svTerm := (absOff OFF svOff * H) / D_val + 1
    set rhs := OFF + svTerm + se
    have hMD1 : M ≤ D_val := by omega
    have hDpos : (0 : ℝ) < D_val := by exact_mod_cast hDnat
    have hb_le : b ≤ ((M + H : ℕ) : ℝ) / D_val := by
      have h' := (abs_le.mp hδ).2
      rw [Nat.cast_add, add_div]
      linarith only [h']
    have hh_le1 : (H : ℝ) / D_val ≤ 1 := by
      rw [div_le_one hDpos]
      exact_mod_cast (by omega : H ≤ D_val)
    have hδ1 : |b - (M : ℝ) / D_val| ≤ 1 := hδ.trans hh_le1
    set δ : ℝ := b - (M : ℝ) / D_val
    set m : ℝ := (M : ℝ) / D_val
    have hb_eq : b = m + δ := by ring
    have hsc_approx : |valOffG OFF scOff - (m * valOffG OFF u2 + valOffG OFF u5)| ≤ 1 := by
      have hsc_sub : (scOff : ℝ) = (scSum : ℝ) - (OFF : ℝ) := Nat.cast_sub hsc_ge
      have hcast : valOffG OFF scOff = (((M * u2 + dOffMH) / D_val : ℕ) : ℝ) - OFF + valOffG OFF u5 := by
        unfold valOffG
        rw [hsc_sub]
        simp only [scSum, Nat.cast_add]
        ring
      rw [hcast]
      have hbd := mulDivOffG_bound D_val OFF (x := u2) hDnat hMD1
      convert hbd using 2
      ring
    have hsv_approx : |valOffG OFF svOff - (valOffG OFF u2 + m * valOffG OFF v2 + valOffG OFF v5)| ≤ 1 := by
      have hsv_sub : (svOff : ℝ) = (svSum : ℝ) - (TWO_OFF : ℝ) := Nat.cast_sub hsv_ge
      have hcast : valOffG OFF svOff = valOffG OFF u2 + ((((M * v2 + dOffMH) / D_val : ℕ) : ℝ) - OFF) + valOffG OFF v5 := by
        unfold valOffG
        rw [hsv_sub]
        simp only [svSum, h2off, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hcast]
      have hbd := mulDivOffG_bound D_val OFF (x := v2) hDnat hMD1
      convert hbd using 2
      ring
    set s : ℝ := b * q (k - 2) + q (k - 5)
    have hs_main : |s * S_val - (valOffG OFF scOff + valOffG OFF svOff * δ)| ≤ (se : ℝ) := by
      have h_id : s * S_val - (valOffG OFF scOff + valOffG OFF svOff * δ) =
          b * (q (k - 2) * S_val - (valOffG OFF u2 + valOffG OFF v2 * δ))
          + (q (k - 5) * S_val - (valOffG OFF u5 + valOffG OFF v5 * δ))
          + (m * valOffG OFF u2 + valOffG OFF u5 - valOffG OFF scOff)
          + (valOffG OFF u2 + m * valOffG OFF v2 + valOffG OFF v5 - valOffG OFF svOff) * δ
          + valOffG OFF v2 * δ ^ 2 := by
        simp only [s, hb_eq]
        ring
      rw [h_id]
      have ht1 : |b * (q (k - 2) * S_val - (valOffG OFF u2 + valOffG OFF v2 * δ))| ≤
          (((M + H) * e2 / D_val : ℕ) : ℝ) + 1 := by
        rw [abs_mul, abs_of_nonneg hb0]
        have h1' : b * |q (k - 2) * S_val - (valOffG OFF u2 + valOffG OFF v2 * δ)| ≤ (((M + H : ℕ) : ℝ) / D_val) * e2 :=
          mul_le_mul hb_le h2 (abs_nonneg _) (by positivity)
        obtain ⟨hl, _⟩ := nat_div_cast_bounds ((M + H) * e2) D_val hDnat
        have heq : (((M + H : ℕ) : ℝ) / D_val) * e2 = (((M + H) * e2 : ℕ) : ℝ) / D_val := by
          push_cast; ring
        linarith only [h1', hl, heq]
      have ht2 : |(valOffG OFF u2 + m * valOffG OFF v2 + valOffG OFF v5 - valOffG OFF svOff) * δ| ≤ 1 := by
        rw [abs_mul]
        have hsv' : |valOffG OFF u2 + m * valOffG OFF v2 + valOffG OFF v5 - valOffG OFF svOff| ≤ 1 := by
          rw [abs_sub_comm]; exact hsv_approx
        nlinarith only [hsv', hδ1, abs_nonneg δ]
      have ht3 : |valOffG OFF v2 * δ ^ 2| ≤ ((absOff OFF v2 * H * H / (D_val * D_val) : ℕ) : ℝ) + 1 := by
        rw [abs_mul, abs_pow, ← absOff_cast]
        have hsq : |δ| ^ 2 ≤ ((H : ℝ) / D_val) ^ 2 := by
          nlinarith only [hδ, abs_nonneg δ]
        have h2' : (absOff OFF v2 : ℝ) * |δ| ^ 2 ≤ (absOff OFF v2 : ℝ) * ((H : ℝ) / D_val) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        have hD2 : 0 < D_val * D_val := mul_pos hDnat hDnat
        obtain ⟨hl, _⟩ := nat_div_cast_bounds (absOff OFF v2 * H * H) (D_val * D_val) hD2
        have heq : (absOff OFF v2 : ℝ) * ((H : ℝ) / D_val) ^ 2 = ((absOff OFF v2 * H * H : ℕ) : ℝ) / (D_val * D_val : ℕ) := by
          push_cast; ring
        linarith only [h2', hl, heq]
      have ht4 : |m * valOffG OFF u2 + valOffG OFF u5 - valOffG OFF scOff| ≤ 1 := by
        rw [abs_sub_comm]; exact hsc_approx
      have htri := abs_add5
        (b * (q (k - 2) * S_val - (valOffG OFF u2 + valOffG OFF v2 * δ)))
        (q (k - 5) * S_val - (valOffG OFF u5 + valOffG OFF v5 * δ))
        (m * valOffG OFF u2 + valOffG OFF u5 - valOffG OFF scOff)
        ((valOffG OFF u2 + m * valOffG OFF v2 + valOffG OFF v5 - valOffG OFF svOff) * δ)
        (valOffG OFF v2 * δ ^ 2)
      have hse_cast : (se : ℝ) = 4 + ((absOff OFF v2 * H * H / (D_val * D_val) : ℕ) : ℝ) +
          (((M + H) * e2 / D_val : ℕ) : ℝ) + e5 := by
        simp only [se]
        push_cast
        ring
      linarith only [htri, ht1, h5, ht4, ht2, ht3, hse_cast]
    have hsv_term_bd : |valOffG OFF svOff * δ| ≤ (svTerm : ℝ) := by
      rw [abs_mul, ← absOff_cast]
      have h1' : (absOff OFF svOff : ℝ) * |δ| ≤ (absOff OFF svOff : ℝ) * ((H : ℝ) / D_val) :=
        mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)
      obtain ⟨hl, _⟩ := nat_div_cast_bounds (absOff OFF svOff * H) D_val hDnat
      have heq : (absOff OFF svOff : ℝ) * ((H : ℝ) / D_val) = ((absOff OFF svOff * H : ℕ) : ℝ) / D_val := by
        push_cast; ring
      have hcast : (svTerm : ℝ) = ((absOff OFF svOff * H / D_val : ℕ) : ℝ) + 1 := by
        simp only [svTerm]; push_cast; ring
      linarith only [h1', hl, heq, hcast]
    have hs_lo : valOffG OFF scOff - svTerm - se ≤ s * S_val := by
      have h1' := (abs_le.mp hs_main).1
      have h2' := (abs_le.mp hsv_term_bd).1
      linarith only [h1', h2']
    by_cases g3 : S_val + rhs < scOff
    · rw [if_pos g3]
      exfalso
      have hgt : (S_val : ℝ) + (OFF : ℝ) + svTerm + se < scOff := by
        have hlt1 : (S_val + rhs : ℝ) < scOff := by exact_mod_cast g3
        have hrhs : (rhs : ℝ) = (OFF : ℝ) + svTerm + se := by simp only [rhs]; push_cast; ring
        linarith only [hlt1, hrhs]
      have hsc_gt : (S_val : ℝ) < valOffG OFF scOff - svTerm - se := by unfold valOffG; linarith only [hgt]
      have hs_gt : (S_val : ℝ) < s * S_val := lt_of_lt_of_le hsc_gt hs_lo
      have hSpos : (0 : ℝ) < S_val := by exact_mod_cast hS
      have hs1 : 1 < s := by nlinarith only [hs_gt, hSpos]
      have hrelk : rc k = q k + s := by
        have hk' := hrel k hk
        simp only [s]
        linarith only [hk']
      have hqn := hqnn k
      rcases hrc k with hr0 | hr1
      · linarith only [hr0, hrelk, hqn, hs1]
      · linarith only [hr1, hrelk, hqn, hs1]
    rw [if_neg g3]
    by_cases g4 : scOff ≤ rhs
    · rw [if_pos g4]; simp [ValidStateG]
    rw [if_neg g4]
    by_cases g5 : S_TWO_OFF < scOff
    · rw [if_pos g5]; simp [ValidStateG]
    rw [if_neg g5]
    by_cases g6 : TWO_OFF < svOff
    · rw [if_pos g6]; simp [ValidStateG]
    rw [if_neg g6]
    simp only [ValidStateG]
    have hlt : rhs < scOff := Nat.lt_of_not_le g4
    have hs_pos : 0 < s * S_val := by
      have h1' : (OFF : ℝ) + svTerm + se < scOff := by
        have hlt1 : (rhs : ℝ) < scOff := by exact_mod_cast hlt
        have hrhs : (rhs : ℝ) = (OFF : ℝ) + svTerm + se := by simp only [rhs]; push_cast; ring
        linarith only [hlt1, hrhs]
      have h1'' : 0 < valOffG OFF scOff - svTerm - se := by unfold valOffG; linarith only [h1']
      linarith only [h1'', hs_lo]
    have hSpos : (0 : ℝ) < S_val := by exact_mod_cast hS
    have hs_pos' : 0 < s := by nlinarith only [hs_pos, hSpos]
    have hrelk : rc k = q k + s := by
      have hk' := hrel k hk
      simp only [s]
      linarith only [hk']
    have hrk1 : rc k = 1 := by
      rcases hrc k with hr0 | hr1
      · linarith only [hr0, hrelk, hqnn k, hs_pos']
      · exact hr1
    have hqk_eq : q k = 1 - s := by linarith only [hrelk, hrk1]
    have hsc_le : scOff ≤ S_TWO_OFF := Nat.le_of_not_lt g5
    have hsv_le : svOff ≤ TWO_OFF := Nat.le_of_not_lt g6
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hk4 : k + 1 - 5 = k - 4 := by omega
      rw [hk4]; exact h4
    · have hk3 : k + 1 - 4 = k - 3 := by omega
      rw [hk3]; exact h3
    · have hk2 : k + 1 - 3 = k - 2 := by omega
      rw [hk2]; exact h2
    · have hk1 : k + 1 - 2 = k - 1 := by omega
      rw [hk1]; exact h1
    · have hkn : k + 1 - 1 = k := by omega
      rw [hkn, hqk_eq]
      have hu : valOffG OFF (S_TWO_OFF - scOff) = S_val - valOffG OFF scOff := by
        unfold valOffG
        rw [Nat.cast_sub hsc_le]
        simp only [hs2off, h2off, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hv : valOffG OFF (TWO_OFF - svOff) = -valOffG OFF svOff := by
        unfold valOffG
        rw [Nat.cast_sub hsv_le]
        simp only [h2off, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hu, hv]
      have hid : (1 - s) * S_val - (S_val - valOffG OFF scOff + -valOffG OFF svOff * δ) =
          -(s * S_val - (valOffG OFF scOff + valOffG OFF svOff * δ)) := by ring
      rw [hid, abs_neg]
      exact hs_main

lemma step8G_sound
    (S_val D_val OFF TWO_OFF S_TWO_OFF : ℕ)
    (hS : 0 < S_val) (hDnat : 0 < D_val)
    (h2off : TWO_OFF = 2 * OFF) (hs2off : S_TWO_OFF = S_val + TWO_OFF)
    {b : ℝ} {q rc : ℕ → ℝ} {M H k : ℕ}
    (hb0 : 0 ≤ b) (hMD : M + H ≤ D_val) (hδ : |b - (M : ℝ) / D_val| ≤ (H : ℝ) / D_val)
    (hk : 5 ≤ k)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5))
    {r : Res} (hr : ValidStateG S_val D_val OFF b q M H k r) :
    ValidStateG S_val D_val OFF b q M H (k + 8)
      (step8G S_val D_val OFF TWO_OFF S_TWO_OFF M H ((D_val - M) * OFF) r) := by
  unfold step8G
  have hstep : ∀ {j : ℕ} {s : Res}, 5 ≤ j → ValidStateG S_val D_val OFF b q M H j s →
      ValidStateG S_val D_val OFF b q M H (j + 1)
        (step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H ((D_val - M) * OFF) s) :=
    fun hj hs => step1G_sound S_val D_val OFF TWO_OFF S_TWO_OFF hS hDnat h2off hs2off
      hb0 hMD hδ hj hqnn hrc hrel hs
  have h1 := hstep hk hr
  have h2 := hstep (by omega) h1
  have h3 := hstep (by omega) h2
  have h4 := hstep (by omega) h3
  have h5 := hstep (by omega) h4
  have h6 := hstep (by omega) h5
  have h7 := hstep (by omega) h6
  have h8 := hstep (by omega) h7
  simpa only [Nat.add_assoc] using h8

lemma stepLoopG_sound
    (S_val D_val OFF TWO_OFF S_TWO_OFF : ℕ)
    (hS : 0 < S_val) (hDnat : 0 < D_val)
    (h2off : TWO_OFF = 2 * OFF) (hs2off : S_TWO_OFF = S_val + TWO_OFF)
    {b : ℝ} {q rc : ℕ → ℝ} {M H : ℕ}
    (hb0 : 0 ≤ b) (hMD : M + H ≤ D_val) (hδ : |b - (M : ℝ) / D_val| ≤ (H : ℝ) / D_val)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5)) :
    ∀ (steps k : ℕ) (r : Res), 5 ≤ k →
      ValidStateG S_val D_val OFF b q M H k r →
      stepLoopG S_val D_val OFF TWO_OFF S_TWO_OFF M H ((D_val - M) * OFF) steps r = true →
      False := by
  intro steps
  induction steps with
  | zero =>
    intro k r hk hr hloop
    cases r with
    | win => exact hr
    | fail => simp [stepLoopG] at hloop
    | cont => simp [stepLoopG] at hloop
  | succ steps ih =>
    intro k r hk hr hloop
    cases r with
    | win => exact hr
    | fail => simp [stepLoopG] at hloop
    | cont u5 v5 e5 u4 v4 e4 u3 v3 e3 u2 v2 e2 u1 v1 e1 =>
      simp only [stepLoopG] at hloop
      have hr8 := step8G_sound S_val D_val OFF TWO_OFF S_TWO_OFF hS hDnat h2off hs2off
        hb0 hMD hδ hk hqnn hrc hrel hr
      exact ih (k + 8) _ (by omega) hr8 hloop

def S_val : ℕ := 2 ^ 50
def K_val : ℕ := 2 ^ 24
def D_val : ℕ := 2 ^ 25
def S_div_D : ℕ := 2 ^ 25
def S_div_D2 : ℕ := 1
def OFF : ℕ := 2 ^ 72
def TWO_OFF : ℕ := 2 * OFF
def S_TWO_OFF : ℕ := S_val + TWO_OFF

def step1 (M H dOffMH : ℕ) : Res → Res :=
  step1G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH

def step8 (M H dOffMH : ℕ) : Res → Res :=
  step8G S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH

def stepLoop (M H dOffMH : ℕ) : ℕ → Res → Bool :=
  stepLoopG S_val D_val OFF TWO_OFF S_TWO_OFF M H dOffMH

def checkNat (lo hi : ℕ) : Bool :=
  let M := lo + hi
  let H := hi - lo
  let dOffMH := (D_val - M) * OFF
  let u2 := OFF + S_val - M * S_div_D
  let v2 := OFF - S_val
  let u4 := OFF + S_val - M * S_div_D + M * M * S_div_D2
  let v4 := OFF - S_val + 2 * M * S_div_D
  let e4 := H * H * S_div_D2
  stepLoop M H dOffMH 100 (Res.cont OFF OFF 0 u2 v2 0 OFF OFF 0 u4 v4 e4 OFF OFF 0)

lemma checkNat_sound {b : ℝ} {q rc : ℕ → ℝ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi2 : 2 * hi ≤ D_val)
    (hb_lo : (lo : ℝ) / K_val ≤ b) (hb_hi : b ≤ (hi : ℝ) / K_val)
    (hq1 : q 1 = 0) (hq2 : q 2 = 1 - b) (hq3 : q 3 = 0) (hq4 : q 4 = 1 - b + b * b) (hq5 : q 5 = 0)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5))
    (hchk : checkNat lo hi = true) : False := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hb_lo
  set M := lo + hi
  set H := hi - lo
  have hMD : M + H ≤ D_val := by omega
  have hDpos : (0 : ℝ) < D_val := by norm_num [D_val]
  have hKpos : (0 : ℝ) < K_val := by norm_num [K_val]
  have hDK : (D_val : ℝ) = 2 * K_val := by norm_num [D_val, K_val]
  have hδ : |b - (M : ℝ) / D_val| ≤ (H : ℝ) / D_val := by
    rw [abs_le]
    have hm_sub : (M : ℝ) / D_val - (H : ℝ) / D_val = (lo : ℝ) / K_val := by
      have hsub : (M : ℝ) - H = 2 * lo := by
        simp only [M, H]; rw [Nat.cast_add, Nat.cast_sub hlo]; ring
      rw [← sub_div, hsub, hDK]; field_simp
    have hm_add : (M : ℝ) / D_val + (H : ℝ) / D_val = (hi : ℝ) / K_val := by
      have hadd : (M : ℝ) + H = 2 * hi := by
        simp only [M, H]; rw [Nat.cast_add, Nat.cast_sub hlo]; ring
      rw [← add_div, hadd, hDK]; field_simp
    constructor <;> linarith only [hb_lo, hb_hi, hm_sub, hm_add]
  have hS : 0 < S_val := by norm_num [S_val]
  have hDnat : 0 < D_val := by norm_num [D_val]
  have h2off : TWO_OFF = 2 * OFF := rfl
  have hs2off : S_TWO_OFF = S_val + TWO_OFF := rfl
  have hS_off : S_val ≤ OFF := by norm_num [S_val, OFF]
  have hM_le : M ≤ D_val := by omega
  have hMS : M * S_div_D ≤ S_val := by
    have hSD : S_val = D_val * S_div_D := by norm_num [S_val, D_val, S_div_D]
    rw [hSD]
    exact Nat.mul_le_mul_right S_div_D hM_le
  have hSD1 : (S_val : ℝ) = D_val * S_div_D := by norm_num [S_val, D_val, S_div_D]
  have hSD2 : (S_val : ℝ) = D_val ^ 2 * S_div_D2 := by norm_num [S_val, D_val, S_div_D2]
  have hinit : ValidStateG S_val D_val OFF b q M H 6
      (Res.cont OFF OFF 0 (OFF + S_val - M * S_div_D) (OFF - S_val) 0 OFF OFF 0
        (OFF + S_val - M * S_div_D + M * M * S_div_D2) (OFF - S_val + 2 * M * S_div_D)
        (H * H * S_div_D2) OFF OFF 0) := by
    simp only [ValidStateG]
    set δ := b - (M : ℝ) / D_val
    have hzero : valOffG OFF OFF = 0 := by unfold valOffG; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show 6 - 5 = 1 by omega, hq1, hzero]; norm_num
    · rw [show 6 - 4 = 2 by omega, hq2]
      have hu2 : valOffG OFF (OFF + S_val - M * S_div_D) = S_val - M * S_div_D := by
        unfold valOffG; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; ring
      have hv2 : valOffG OFF (OFF - S_val) = -S_val := by
        unfold valOffG; rw [Nat.cast_sub hS_off]; ring
      rw [hu2, hv2]
      have h_eq : (1 - b) * S_val - ((S_val : ℝ) - M * S_div_D + (-S_val) * δ) = 0 := by
        have hb' : b = (M : ℝ) / D_val + δ := by simp only [δ]; ring
        rw [hb', hSD1]
        have hDne : (D_val : ℝ) ≠ 0 := hDpos.ne'
        field_simp
        ring
      rw [h_eq, abs_zero]
      norm_num
    · rw [show 6 - 3 = 3 by omega, hq3, hzero]; norm_num
    · rw [show 6 - 2 = 4 by omega, hq4]
      have hu4 : valOffG OFF (OFF + S_val - M * S_div_D + M * M * S_div_D2) =
          S_val - M * S_div_D + M * M * S_div_D2 := by
        unfold valOffG
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      have hv4 : valOffG OFF (OFF - S_val + 2 * M * S_div_D) = -S_val + 2 * M * S_div_D := by
        unfold valOffG
        rw [Nat.cast_add, Nat.cast_sub hS_off, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [hu4, hv4]
      have h_eq : (1 - b + b * b) * S_val -
          ((S_val : ℝ) - M * S_div_D + M * M * S_div_D2 + (-S_val + 2 * M * S_div_D) * δ) =
          δ ^ 2 * S_val := by
        have hb' : b = (M : ℝ) / D_val + δ := by simp only [δ]; ring
        rw [hb']
        calc (1 - ((M : ℝ) / D_val + δ) + ((M : ℝ) / D_val + δ) * ((M : ℝ) / D_val + δ)) * S_val -
              ((S_val : ℝ) - M * S_div_D + M * M * S_div_D2 + (-S_val + 2 * M * S_div_D) * δ)
            = ((1 - (M : ℝ) / D_val + (M : ℝ) ^ 2 / D_val ^ 2) * S_val -
                ((S_val : ℝ) - M * S_div_D + M * M * S_div_D2)) +
              ((-1 + 2 * ((M : ℝ) / D_val)) * S_val - (-S_val + 2 * M * S_div_D)) * δ +
              δ ^ 2 * S_val := by ring
          _ = δ ^ 2 * S_val := by
              have h1 : (1 - (M : ℝ) / D_val + (M : ℝ) ^ 2 / D_val ^ 2) * S_val =
                  (S_val : ℝ) - M * S_div_D + M * M * S_div_D2 := by
                rw [hSD1]
                have hDne : (D_val : ℝ) ≠ 0 := hDpos.ne'
                have h2' : (M : ℝ) ^ 2 / D_val ^ 2 * (D_val * S_div_D) = (M : ℝ) * M * S_div_D2 := by
                  calc (M : ℝ) ^ 2 / D_val ^ 2 * (D_val * S_div_D)
                      = (M : ℝ) ^ 2 / D_val ^ 2 * (D_val ^ 2 * S_div_D2) := by rw [← hSD1, hSD2]
                    _ = (M : ℝ) * M * S_div_D2 := by field_simp
                calc (1 - (M : ℝ) / D_val + (M : ℝ) ^ 2 / D_val ^ 2) * (D_val * S_div_D)
                    = (D_val * S_div_D) - (M : ℝ) / D_val * (D_val * S_div_D) +
                        (M : ℝ) ^ 2 / D_val ^ 2 * (D_val * S_div_D) := by ring
                  _ = (D_val * S_div_D) - (M : ℝ) * S_div_D + (M : ℝ) * M * S_div_D2 := by
                        rw [h2']; field_simp
              have h2 : (-1 + 2 * ((M : ℝ) / D_val)) * S_val = -S_val + 2 * M * S_div_D := by
                rw [hSD1]; have hDne : (D_val : ℝ) ≠ 0 := hDpos.ne'; field_simp
              rw [h1, h2]; ring
      rw [h_eq, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (Nat.cast_nonneg _)]
      have hsq : δ ^ 2 ≤ ((H : ℝ) / D_val) ^ 2 := by
        rw [← sq_abs δ]
        nlinarith only [hδ, abs_nonneg δ]
      have hle := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg S_val)
      have hrhs : ((H : ℝ) / D_val) ^ 2 * S_val = ((H * H * S_div_D2 : ℕ) : ℝ) := by
        rw [hSD2]; push_cast; have hDne : (D_val : ℝ) ≠ 0 := hDpos.ne'; field_simp
      linarith only [hle, hrhs]
    · rw [show 6 - 1 = 5 by omega, hq5, hzero]; norm_num
  have hloop : stepLoopG S_val D_val OFF TWO_OFF S_TWO_OFF M H ((D_val - M) * OFF) 100
      (Res.cont OFF OFF 0 (OFF + S_val - M * S_div_D) (OFF - S_val) 0 OFF OFF 0
        (OFF + S_val - M * S_div_D + M * M * S_div_D2) (OFF - S_val + 2 * M * S_div_D)
        (H * H * S_div_D2) OFF OFF 0) = true := by
    simpa only [checkNat, stepLoop] using hchk
  exact stepLoopG_sound S_val D_val OFF TWO_OFF S_TWO_OFF hS hDnat h2off hs2off
    hb0 hMD hδ hqnn hrc hrel 100 6 _ (by norm_num) hinit hloop


def coverSeg (lo target : ℕ) : List (ℕ × ℕ) → Bool
  | [] => target ≤ lo
  | (a, hi) :: rest => a ≤ lo && a ≤ hi && 2 * hi ≤ D_val && coverSeg hi target rest

lemma coverSeg_sound {b : ℝ} :
    ∀ (ivls : List (ℕ × ℕ)) (lo target : ℕ),
      coverSeg lo target ivls = true →
      ((lo : ℝ) / K_val < b ∨ ((lo : ℝ) / K_val ≤ b ∧ b < (target : ℝ) / K_val)) →
      b ≤ (target : ℝ) / K_val →
      ∃ p ∈ ivls, p.1 ≤ p.2 ∧ 2 * p.2 ≤ D_val ∧
        (p.1 : ℝ) / K_val ≤ b ∧ b ≤ (p.2 : ℝ) / K_val := by
  intro ivls
  induction ivls with
  | nil =>
    intro lo target hcov hor hhi
    simp only [coverSeg, decide_eq_true_eq] at hcov
    have hKpos : (0 : ℝ) < K_val := by norm_num [K_val]
    have hle : (target : ℝ) / K_val ≤ (lo : ℝ) / K_val := by
      rw [div_le_div_iff_of_pos_right hKpos]
      exact_mod_cast hcov
    rcases hor with hlt | ⟨hlo, hbt⟩
    · linarith only [hlt, hhi, hle]
    · linarith only [hlo, hbt, hle]
  | cons hd rest ih =>
    rcases hd with ⟨a, hi⟩
    intro lo target hcov hor hhi
    simp only [coverSeg, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨⟨ha_lo, ha_hi⟩, h2hi⟩, hrest⟩
    have hKpos : (0 : ℝ) < K_val := by norm_num [K_val]
    have hlo : (lo : ℝ) / K_val ≤ b := by
      rcases hor with hlt | ⟨hle, _⟩
      · exact hlt.le
      · exact hle
    have ha_le : (a : ℝ) / K_val ≤ b := by
      have : (a : ℝ) / K_val ≤ (lo : ℝ) / K_val := by
        rw [div_le_div_iff_of_pos_right hKpos]
        exact_mod_cast ha_lo
      linarith only [this, hlo]
    by_cases hble : b ≤ (hi : ℝ) / K_val
    · exact ⟨(a, hi), by simp, ha_hi, h2hi, ha_le, hble⟩
    · push Not at hble
      obtain ⟨p, hp_mem, hp1, hp2, hp3, hp4⟩ := ih hi target hrest (Or.inl hble) hhi
      exact ⟨p, by simp [hp_mem], hp1, hp2, hp3, hp4⟩

lemma init_coeffs {b : ℝ} {q rc : ℕ → ℝ}
    (hb0 : 0 < b) (hb1 : b < 1)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hq0 : q 0 = 1)
    (hr1 : rc 1 = q 1)
    (hr2 : rc 2 = q 2 + b * q 0)
    (hr3 : rc 3 = q 3 + b * q 1)
    (hr4 : rc 4 = q 4 + b * q 2)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5)) :
    q 1 = 0 ∧ q 2 = 1 - b ∧ q 3 = 0 ∧ q 4 = 1 - b + b * b ∧ q 5 = 0 ∧
      rc 5 = 1 ∧ q 6 = 1 - b + b * b - b * b * b ∧ rc 6 = 1 ∧
      q 7 = b ∧ rc 7 = 1 := by
  rw [hq0, mul_one] at hr2
  have hr1_0 : rc 1 = 0 := by
    by_contra hne
    have hr1_1 : rc 1 = 1 := (hrc 1).resolve_left hne
    have hq1_1 : q 1 = 1 := by linarith only [hr1, hr1_1]
    have hr2_pos : 0 < rc 2 := by linarith only [hr2, hb0, hqnn 2]
    have hr2_1 : rc 2 = 1 := (hrc 2).resolve_left hr2_pos.ne'
    have hq2_eq : q 2 = 1 - b := by linarith only [hr2, hr2_1]
    rw [hq2_eq] at hr4
    have hr4_pos : 0 < rc 4 := by nlinarith only [hr4, hb0, hb1, hqnn 4]
    have hr4_1 : rc 4 = 1 := (hrc 4).resolve_left hr4_pos.ne'
    have hq4_eq : q 4 = 1 - b * (1 - b) := by linarith only [hr4, hr4_1]
    have hr6 := hrel 6 (by norm_num)
    simp only [show 6 - 2 = 4 by omega, show 6 - 5 = 1 by omega, hq4_eq, hq1_1] at hr6
    have hq4_pos : 0 < 1 - b * (1 - b) := by nlinarith only [hb0, hb1]
    have hbp : 0 < b * (1 - b * (1 - b)) := mul_pos hb0 hq4_pos
    have hr6_gt : 1 < rc 6 := by linarith only [hr6, hbp, hqnn 6]
    rcases hrc 6 with h0 | h1
    · linarith only [hr6_gt, h0]
    · linarith only [hr6_gt, h1]
  have hq1 : q 1 = 0 := by linarith only [hr1, hr1_0]
  have hr2_pos : 0 < rc 2 := by linarith only [hr2, hb0, hqnn 2]
  have hr2_1 : rc 2 = 1 := (hrc 2).resolve_left hr2_pos.ne'
  have hq2 : q 2 = 1 - b := by linarith only [hr2, hr2_1]
  rw [hq1, mul_zero, add_zero] at hr3
  have hr3_0 : rc 3 = 0 := by
    by_contra hne
    have hr3_1 : rc 3 = 1 := (hrc 3).resolve_left hne
    have hq3_1 : q 3 = 1 := by linarith only [hr3, hr3_1]
    have hr5 := hrel 5 (by norm_num)
    simp only [show 5 - 2 = 3 by omega, show 5 - 5 = 0 by omega, hq3_1, hq0, mul_one] at hr5
    have hr5_gt : 1 < rc 5 := by linarith only [hr5, hb0, hqnn 5]
    rcases hrc 5 with h0 | h1
    · linarith only [hr5_gt, h0]
    · linarith only [hr5_gt, h1]
  have hq3 : q 3 = 0 := by linarith only [hr3, hr3_0]
  rw [hq2] at hr4
  have hr4_pos : 0 < rc 4 := by nlinarith only [hr4, hb0, hb1, hqnn 4]
  have hr4_1 : rc 4 = 1 := (hrc 4).resolve_left hr4_pos.ne'
  have hq4 : q 4 = 1 - b + b * b := by linarith only [hr4, hr4_1]
  have hr5 := hrel 5 (by norm_num)
  simp only [show 5 - 2 = 3 by omega, show 5 - 5 = 0 by omega, hq3, hq0, mul_zero, add_zero] at hr5
  have hr5_ge : 1 ≤ rc 5 := by linarith only [hr5, hqnn 5]
  have hr5_1 : rc 5 = 1 := (hrc 5).resolve_left (by linarith only [hr5_ge])
  have hq5 : q 5 = 0 := by linarith only [hr5, hr5_1]
  have hr6 := hrel 6 (by norm_num)
  simp only [show 6 - 2 = 4 by omega, show 6 - 5 = 1 by omega, hq4, hq1, add_zero] at hr6
  have hr6_pos : 0 < rc 6 := by nlinarith only [hr6, hb0, hb1, hqnn 6]
  have hr6_1 : rc 6 = 1 := (hrc 6).resolve_left hr6_pos.ne'
  have hq6 : q 6 = 1 - b + b * b - b * b * b := by linarith only [hr6, hr6_1]
  have hr7 := hrel 7 (by norm_num)
  simp only [show 7 - 2 = 5 by omega, show 7 - 5 = 2 by omega, hq5, hq2, mul_zero, add_zero] at hr7
  have hr7_pos : 0 < rc 7 := by linarith only [hr7, hb1, hqnn 7]
  have hr7_1 : rc 7 = 1 := (hrc 7).resolve_left hr7_pos.ne'
  have hq7 : q 7 = b := by linarith only [hr7, hr7_1]
  exact ⟨hq1, hq2, hq3, hq4, hq5, hr5_1, hq6, hr6_1, hq7, hr7_1⟩

lemma high_b_false {b : ℝ} {q rc : ℕ → ℝ}
    (hb12 : 1 / 2 < b) (_hb1 : b < 1)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hq4 : q 4 = 1 - b + b * b) (hq7 : q 7 = b)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5)) : False := by
  have hr9 := hrel 9 (by norm_num)
  simp only [show 9 - 2 = 7 by omega, show 9 - 5 = 4 by omega, hq7, hq4] at hr9
  have hr9_gt : 1 < rc 9 := by nlinarith only [hr9, hb12, hqnn 9]
  rcases hrc 9 with h0 | h1
  · linarith only [hr9_gt, h0]
  · linarith only [hr9_gt, h1]

def chunk0 : List (ℕ × ℕ) := [
  (587202, 591019),
  (591019, 592927),
  (592927, 594836),
  (594836, 598653),
  (598653, 602471),
  (602471, 604379),
  (604379, 605333),
  (605333, 606288),
  (606288, 610106),
  (610106, 612014),
  (612014, 613923),
  (613923, 617741),
  (617741, 618695),
  (618695, 619649),
  (619649, 621558),
  (621558, 625376),
  (625376, 633011),
  (633011, 636828),
  (636828, 638737),
  (638737, 639691),
  (639691, 640646),
  (640646, 644463),
  (644463, 646372),
  (646372, 647326),
  (647326, 648281)
]

set_option maxHeartbeats 1000000 in
theorem thm_0 : chunk0.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk1 : List (ℕ × ℕ) := [
  (648281, 652098),
  (652098, 654007),
  (654007, 654961),
  (654961, 655916),
  (655916, 663551),
  (663551, 671186),
  (671186, 678821),
  (678821, 679775),
  (679775, 680729),
  (680729, 682638),
  (682638, 686456),
  (686456, 688364),
  (688364, 690273),
  (690273, 694091),
  (694091, 695999),
  (695999, 696953),
  (696953, 697908),
  (697908, 701726),
  (701726, 705543),
  (705543, 706497),
  (706497, 707452),
  (707452, 709361),
  (709361, 713178),
  (713178, 715086),
  (715086, 716040)
]

set_option maxHeartbeats 1000000 in
theorem thm_1 : chunk1.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk2 : List (ℕ × ℕ) := [
  (716040, 716995),
  (716995, 724630),
  (724630, 725584),
  (725584, 726538),
  (726538, 728447),
  (728447, 732265),
  (732265, 736082),
  (736082, 739900),
  (739900, 743717),
  (743717, 745626),
  (745626, 747535),
  (747535, 755170),
  (755170, 757078),
  (757078, 758987),
  (758987, 762805),
  (762805, 766622),
  (766622, 768531),
  (768531, 770440),
  (770440, 778075),
  (778075, 779983),
  (779983, 781892),
  (781892, 785710),
  (785710, 789527),
  (789527, 791436),
  (791436, 793345)
]

set_option maxHeartbeats 1000000 in
theorem thm_2 : chunk2.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk3 : List (ℕ × ℕ) := [
  (793345, 800980),
  (800980, 804797),
  (804797, 808615),
  (808615, 816250),
  (816250, 817204),
  (817204, 818158),
  (818158, 820067),
  (820067, 823885),
  (823885, 827702),
  (827702, 829611),
  (829611, 830565),
  (830565, 831520),
  (831520, 839154),
  (839154, 842971),
  (842971, 844880),
  (844880, 846789),
  (846789, 854424),
  (854424, 858241),
  (858241, 862059),
  (862059, 869694),
  (869694, 873511),
  (873511, 877329),
  (877329, 884964),
  (884964, 888781),
  (888781, 892599)
]

set_option maxHeartbeats 1000000 in
theorem thm_3 : chunk3.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk4 : List (ℕ × ℕ) := [
  (892599, 900234),
  (900234, 904051),
  (904051, 905960),
  (905960, 907869),
  (907869, 915504),
  (915504, 919321),
  (919321, 921230),
  (921230, 923139),
  (923139, 938409),
  (938409, 940317),
  (940317, 942226),
  (942226, 946044),
  (946044, 953679),
  (953679, 957496),
  (957496, 958450),
  (958450, 959404),
  (959404, 961313),
  (961313, 968948),
  (968948, 976583),
  (976583, 978491),
  (978491, 980400),
  (980400, 984218),
  (984218, 991853),
  (991853, 995670),
  (995670, 997579)
]

set_option maxHeartbeats 1000000 in
theorem thm_4 : chunk4.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk5 : List (ℕ × ℕ) := [
  (997579, 998533),
  (998533, 999488),
  (999488, 1014758),
  (1014758, 1018575),
  (1018575, 1019529),
  (1019529, 1020484),
  (1020484, 1022393),
  (1022393, 1030028),
  (1030028, 1037663),
  (1037663, 1041480),
  (1041480, 1042434),
  (1042434, 1043389),
  (1043389, 1045298),
  (1045298, 1060568),
  (1060568, 1064385),
  (1064385, 1065339),
  (1065339, 1065816),
  (1065816, 1066294),
  (1066294, 1068203),
  (1068203, 1075838),
  (1075838, 1083472),
  (1083472, 1087289),
  (1087289, 1089198),
  (1089198, 1090152),
  (1090152, 1090629)
]

set_option maxHeartbeats 1000000 in
theorem thm_5 : chunk5.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk6 : List (ℕ × ℕ) := [
  (1090629, 1091107),
  (1091107, 1106377),
  (1106377, 1114012),
  (1114012, 1115920),
  (1115920, 1116397),
  (1116397, 1116874),
  (1116874, 1117829),
  (1117829, 1121647),
  (1121647, 1136917),
  (1136917, 1140734),
  (1140734, 1142643),
  (1142643, 1143597),
  (1143597, 1144074),
  (1144074, 1144552),
  (1144552, 1152187),
  (1152187, 1167457),
  (1167457, 1171274),
  (1171274, 1173183),
  (1173183, 1174137),
  (1174137, 1175092),
  (1175092, 1182727),
  (1182727, 1197997),
  (1197997, 1201814),
  (1201814, 1203722),
  (1203722, 1205631)
]

set_option maxHeartbeats 1000000 in
theorem thm_6 : chunk6.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk7 : List (ℕ × ℕ) := [
  (1205631, 1213266),
  (1213266, 1228536),
  (1228536, 1236171),
  (1236171, 1243806),
  (1243806, 1259076),
  (1259076, 1266711),
  (1266711, 1274346),
  (1274346, 1289616),
  (1289616, 1304886),
  (1304886, 1320156),
  (1320156, 1335425),
  (1335425, 1350695),
  (1350695, 1365965),
  (1365965, 1373600),
  (1373600, 1381235),
  (1381235, 1411775),
  (1411775, 1442315),
  (1442315, 1457584),
  (1457584, 1472854),
  (1472854, 1503394),
  (1503394, 1533934),
  (1533934, 1549204),
  (1549204, 1564474),
  (1564474, 1595013),
  (1595013, 1610283)
]

set_option maxHeartbeats 1000000 in
theorem thm_7 : chunk7.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk8 : List (ℕ × ℕ) := [
  (1610283, 1625553),
  (1625553, 1656093),
  (1656093, 1671363),
  (1671363, 1686633),
  (1686633, 1717172),
  (1717172, 1732442),
  (1732442, 1747712),
  (1747712, 1778252),
  (1778252, 1808792),
  (1808792, 1869871),
  (1869871, 1885141),
  (1885141, 1900411),
  (1900411, 1930951),
  (1930951, 1961490),
  (1961490, 1976760),
  (1976760, 1992030),
  (1992030, 2053110),
  (2053110, 2068379),
  (2068379, 2083649),
  (2083649, 2114189),
  (2114189, 2175269),
  (2175269, 2182903),
  (2182903, 2190538),
  (2190538, 2205808),
  (2205808, 2236348)
]

set_option maxHeartbeats 1000000 in
theorem thm_8 : chunk8.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk9 : List (ℕ × ℕ) := [
  (2236348, 2297428),
  (2297428, 2312697),
  (2312697, 2327967),
  (2327967, 2358507),
  (2358507, 2419587),
  (2419587, 2450127),
  (2450127, 2457762),
  (2457762, 2465397),
  (2465397, 2480667),
  (2480667, 2541747),
  (2541747, 2602826),
  (2602826, 2618096),
  (2618096, 2625731),
  (2625731, 2633366),
  (2633366, 2663906),
  (2663906, 2786065),
  (2786065, 2816604),
  (2816604, 2824239),
  (2824239, 2831874),
  (2831874, 2847144),
  (2847144, 2908224),
  (2908224, 3030383),
  (3030383, 3045652),
  (3045652, 3053287),
  (3053287, 3057104)
]

set_option maxHeartbeats 1000000 in
theorem thm_9 : chunk9.all (fun x => checkNat x.1 x.2) = true := by decide

def chunk10 : List (ℕ × ℕ) := [
  (3057104, 3060922),
  (3060922, 3091462),
  (3091462, 3152542),
  (3152542, 3274701),
  (3274701, 3335780),
  (3335780, 3396860),
  (3396860, 3519020),
  (3519020, 3641179),
  (3641179, 3671718),
  (3671718, 3702258),
  (3702258, 3763338),
  (3763338, 4007656),
  (4007656, 4068735),
  (4068735, 4129815),
  (4129815, 4251974),
  (4251974, 4496293),
  (4496293, 4740611),
  (4740611, 4984929),
  (4984929, 5473566),
  (5473566, 5962202),
  (5962202, 6450839),
  (6450839, 6939475),
  (6939475, 7428112),
  (7428112, 8405385)
]

set_option maxHeartbeats 1000000 in
theorem thm_10 : chunk10.all (fun x => checkNat x.1 x.2) = true := by decide

theorem cov_0 : coverSeg 587202 648281 chunk0 = true := by decide
theorem cov_1 : coverSeg 648281 716040 chunk1 = true := by decide
theorem cov_2 : coverSeg 716040 793345 chunk2 = true := by decide
theorem cov_3 : coverSeg 793345 892599 chunk3 = true := by decide
theorem cov_4 : coverSeg 892599 997579 chunk4 = true := by decide
theorem cov_5 : coverSeg 997579 1090629 chunk5 = true := by decide
theorem cov_6 : coverSeg 1090629 1205631 chunk6 = true := by decide
theorem cov_7 : coverSeg 1205631 1610283 chunk7 = true := by decide
theorem cov_8 : coverSeg 1610283 2236348 chunk8 = true := by decide
theorem cov_9 : coverSeg 2236348 3057104 chunk9 = true := by decide
theorem cov_10 : coverSeg 3057104 8405385 chunk10 = true := by decide

lemma mid_b_false {b : ℝ} {q rc : ℕ → ℝ}
    (hb_lo : 7 / 200 ≤ b) (hb_hi : b ≤ 1 / 2)
    (hq1 : q 1 = 0) (hq2 : q 2 = 1 - b) (hq3 : q 3 = 0)
    (hq4 : q 4 = 1 - b + b * b) (hq5 : q 5 = 0)
    (hqnn : ∀ n, 0 ≤ q n) (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5)) : False := by
  have hlo0 : (587202 : ℝ) / K_val ≤ 7 / 200 := by norm_num [K_val]
  have hhi0 : 1 / 2 < (8405385 : ℝ) / K_val := by norm_num [K_val]
  have hb_lo' : (587202 : ℝ) / K_val ≤ b := by linarith only [hb_lo, hlo0]
  have hb_hi' : b < (8405385 : ℝ) / K_val := by linarith only [hb_hi, hhi0]
  have run_chunk : ∀ (ivls : List (ℕ × ℕ)) (lo hi : ℕ),
      coverSeg lo hi ivls = true → ivls.all (fun x => checkNat x.1 x.2) = true →
      (lo : ℝ) / K_val ≤ b → b < (hi : ℝ) / K_val → False := by
    intro ivls lo hi hcov hall hlo hhi
    obtain ⟨p, hp_mem, hp1, hp2, hp3, hp4⟩ :=
      coverSeg_sound ivls lo hi hcov (Or.inr ⟨hlo, hhi⟩) hhi.le
    exact checkNat_sound hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hq5 hqnn hrc hrel
      (List.all_eq_true.mp hall p hp_mem)
  by_cases h0 : b < (648281 : ℝ) / K_val
  · exact run_chunk chunk0 587202 648281 cov_0 thm_0 hb_lo' h0
  · by_cases h1 : b < (716040 : ℝ) / K_val
    · exact run_chunk chunk1 648281 716040 cov_1 thm_1 (not_lt.mp h0) h1
    · by_cases h2 : b < (793345 : ℝ) / K_val
      · exact run_chunk chunk2 716040 793345 cov_2 thm_2 (not_lt.mp h1) h2
      · by_cases h3 : b < (892599 : ℝ) / K_val
        · exact run_chunk chunk3 793345 892599 cov_3 thm_3 (not_lt.mp h2) h3
        · by_cases h4 : b < (997579 : ℝ) / K_val
          · exact run_chunk chunk4 892599 997579 cov_4 thm_4 (not_lt.mp h3) h4
          · by_cases h5 : b < (1090629 : ℝ) / K_val
            · exact run_chunk chunk5 997579 1090629 cov_5 thm_5 (not_lt.mp h4) h5
            · by_cases h6 : b < (1205631 : ℝ) / K_val
              · exact run_chunk chunk6 1090629 1205631 cov_6 thm_6 (not_lt.mp h5) h6
              · by_cases h7 : b < (1610283 : ℝ) / K_val
                · exact run_chunk chunk7 1205631 1610283 cov_7 thm_7 (not_lt.mp h6) h7
                · by_cases h8 : b < (2236348 : ℝ) / K_val
                  · exact run_chunk chunk8 1610283 2236348 cov_8 thm_8 (not_lt.mp h7) h8
                  · by_cases h9 : b < (3057104 : ℝ) / K_val
                    · exact run_chunk chunk9 2236348 3057104 cov_9 thm_9 (not_lt.mp h8) h9
                    · exact run_chunk chunk10 3057104 8405385 cov_10 thm_10 (not_lt.mp h9) hb_hi'

end PartATest


section PartBSection

open Polynomial Finset

namespace PartB

noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def sPlus : ℝ := Real.sqrt (10 + 2 * s5)
noncomputable def sMinus : ℝ := Real.sqrt (10 - 2 * s5)

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma s5_bounds : (2236 : ℝ) / 1000 < s5 ∧ s5 < 22361 / 10000 := by
  constructor
  · unfold s5
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · unfold s5
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma sPlus_sq : sPlus ^ 2 = 10 + 2 * s5 := by
  unfold sPlus
  exact Real.sq_sqrt (by linarith only [s5_bounds.1])

lemma sMinus_sq : sMinus ^ 2 = 10 - 2 * s5 := by
  unfold sMinus
  exact Real.sq_sqrt (by linarith only [s5_bounds.2])

lemma sPlus_bounds : (3804 : ℝ) / 1000 < sPlus ∧ sPlus < 38045 / 10000 := by
  have hs := s5_bounds
  constructor
  · unfold sPlus
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hs.1]
  · unfold sPlus
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hs.2]

lemma sMinus_bounds : (2351 : ℝ) / 1000 < sMinus ∧ sMinus < 23515 / 10000 := by
  have hs := s5_bounds
  constructor
  · unfold sMinus
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hs.2]
  · unfold sMinus
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [hs.1]

lemma sPlus_mul_sMinus : sPlus * sMinus = 4 * s5 := by
  have h1 : 0 ≤ sPlus * sMinus := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ 4 * s5 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ h1 h2).mp
  calc (sPlus * sMinus) ^ 2
      = sPlus ^ 2 * sMinus ^ 2 := by ring
    _ = (10 + 2 * s5) * (10 - 2 * s5) := by rw [sPlus_sq, sMinus_sq]
    _ = 100 - 4 * s5 ^ 2 := by ring
    _ = 80 := by rw [s5_sq]; norm_num
    _ = 16 * s5 ^ 2 := by rw [s5_sq]; norm_num
    _ = (4 * s5) ^ 2 := by ring

noncomputable def β₀ : ℂ := ⟨(1 - s5) / 4, sPlus / 4⟩
noncomputable def γ₀ : ℂ := ⟨(1 + s5) / 4, sMinus / 4⟩
noncomputable def B₀ : ℂ := ⟨-1 / 2, (1 - s5) / (2 * sPlus)⟩

lemma normSq_β₀ : Complex.normSq β₀ = 1 := by
  rw [Complex.normSq_apply]
  simp only [β₀]
  have h : ((1 - s5) / 4) * ((1 - s5) / 4) + (sPlus / 4) * (sPlus / 4) =
      (1 - 2 * s5 + s5 ^ 2 + sPlus ^ 2) / 16 := by ring
  rw [h, sPlus_sq, s5_sq]
  ring

lemma norm_β₀ : ‖β₀‖ = 1 := by
  rw [Complex.norm_def, normSq_β₀, Real.sqrt_one]

lemma normSq_γ₀ : Complex.normSq γ₀ = 1 := by
  rw [Complex.normSq_apply]
  simp only [γ₀]
  have h : ((1 + s5) / 4) * ((1 + s5) / 4) + (sMinus / 4) * (sMinus / 4) =
      (1 + 2 * s5 + s5 ^ 2 + sMinus ^ 2) / 16 := by ring
  rw [h, sMinus_sq, s5_sq]
  ring

lemma norm_γ₀ : ‖γ₀‖ = 1 := by
  rw [Complex.norm_def, normSq_γ₀, Real.sqrt_one]

lemma γ₀_sq : γ₀ ^ 2 = -starRingEnd ℂ β₀ := by
  have him : (1 + s5) * sMinus = 2 * sPlus := by
    have hs5 := s5_bounds
    have h1 : 0 ≤ (1 + s5) * sMinus :=
      mul_nonneg (by linarith only [hs5.1]) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 2 * sPlus := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ h1 h2).mp
    calc ((1 + s5) * sMinus) ^ 2
        = (1 + 2 * s5 + s5 ^ 2) * sMinus ^ 2 := by ring
      _ = (6 + 2 * s5) * (10 - 2 * s5) := by rw [s5_sq, sMinus_sq]; ring
      _ = 60 + 8 * s5 - 4 * s5 ^ 2 := by ring
      _ = 4 * (10 + 2 * s5) := by rw [s5_sq]; ring
      _ = (2 * sPlus) ^ 2 := by rw [← sPlus_sq]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.neg_re, Complex.conj_re, γ₀, β₀]
    have h : (1 + s5) / 4 * ((1 + s5) / 4) - sMinus / 4 * (sMinus / 4) =
        (1 + 2 * s5 + s5 ^ 2 - sMinus ^ 2) / 16 := by ring
    rw [h, sMinus_sq, s5_sq]
    ring
  · simp only [sq, Complex.mul_im, Complex.neg_im, Complex.conj_im, γ₀, β₀]
    linarith only [him]

lemma β₀_sq : β₀ ^ 2 = -γ₀ := by
  have him : (s5 - 1) * sPlus = 2 * sMinus := by
    have hs5 := s5_bounds
    have h1 : 0 ≤ (s5 - 1) * sPlus :=
      mul_nonneg (by linarith only [hs5.1]) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 2 * sMinus := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ h1 h2).mp
    calc ((s5 - 1) * sPlus) ^ 2
        = (s5 ^ 2 - 2 * s5 + 1) * sPlus ^ 2 := by ring
      _ = (6 - 2 * s5) * (10 + 2 * s5) := by rw [s5_sq, sPlus_sq]; ring
      _ = 60 - 8 * s5 - 4 * s5 ^ 2 := by ring
      _ = 4 * (10 - 2 * s5) := by rw [s5_sq]; ring
      _ = (2 * sMinus) ^ 2 := by rw [← sMinus_sq]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.neg_re, β₀, γ₀]
    have h : (1 - s5) / 4 * ((1 - s5) / 4) - sPlus / 4 * (sPlus / 4) =
        (1 - 2 * s5 + s5 ^ 2 - sPlus ^ 2) / 16 := by ring
    rw [h, sPlus_sq, s5_sq]
    ring
  · simp only [sq, Complex.mul_im, Complex.neg_im, β₀, γ₀]
    linarith only [him]

lemma β₀_ne_zero : β₀ ≠ 0 := by
  intro h
  have := norm_β₀
  rw [h, norm_zero] at this
  norm_num at this

lemma γ₀_ne_zero : γ₀ ≠ 0 := by
  intro h
  have := norm_γ₀
  rw [h, norm_zero] at this
  norm_num at this

lemma conj_mul_β₀ : starRingEnd ℂ β₀ * β₀ = 1 := by
  have h := Complex.normSq_eq_conj_mul_self (z := β₀)
  rw [normSq_β₀] at h
  simpa using h.symm

lemma conj_mul_γ₀ : starRingEnd ℂ γ₀ * γ₀ = 1 := by
  have h := Complex.normSq_eq_conj_mul_self (z := γ₀)
  rw [normSq_γ₀] at h
  simpa using h.symm

lemma β₀_cube : β₀ ^ 3 = starRingEnd ℂ γ₀ := by
  apply mul_right_cancel₀ γ₀_ne_zero
  calc β₀ ^ 3 * γ₀
      = β₀ ^ 2 * β₀ * γ₀ := by ring
    _ = (-γ₀) * β₀ * γ₀ := by rw [β₀_sq]
    _ = -(γ₀ ^ 2) * β₀ := by ring
    _ = -(-starRingEnd ℂ β₀) * β₀ := by rw [γ₀_sq]
    _ = starRingEnd ℂ β₀ * β₀ := by ring
    _ = 1 := conj_mul_β₀
    _ = starRingEnd ℂ γ₀ * γ₀ := conj_mul_γ₀.symm

lemma β₀_pow5 : β₀ ^ 5 = -1 := by
  calc β₀ ^ 5
      = β₀ ^ 3 * β₀ ^ 2 := by ring
    _ = starRingEnd ℂ γ₀ * (-γ₀) := by rw [β₀_cube, β₀_sq]
    _ = -(starRingEnd ℂ γ₀ * γ₀) := by ring
    _ = -1 := by rw [conj_mul_γ₀]

lemma γ₀_pow5 : γ₀ ^ 5 = -1 := by
  calc γ₀ ^ 5
      = (γ₀ ^ 2) ^ 2 * γ₀ := by ring
    _ = (-starRingEnd ℂ β₀) ^ 2 * γ₀ := by rw [γ₀_sq]
    _ = starRingEnd ℂ (β₀ ^ 2) * γ₀ := by rw [neg_sq, map_pow]
    _ = starRingEnd ℂ (-γ₀) * γ₀ := by rw [β₀_sq]
    _ = -(starRingEnd ℂ γ₀ * γ₀) := by rw [map_neg]; ring
    _ = -1 := by rw [conj_mul_γ₀]

lemma γ₀_cube : γ₀ ^ 3 = β₀ := by
  have hsq : γ₀ ^ 2 ≠ 0 := pow_ne_zero 2 γ₀_ne_zero
  apply mul_right_cancel₀ hsq
  calc γ₀ ^ 3 * γ₀ ^ 2
      = γ₀ ^ 5 := by ring
    _ = -1 := γ₀_pow5
    _ = -(starRingEnd ℂ β₀ * β₀) := by rw [conj_mul_β₀]
    _ = β₀ * (-starRingEnd ℂ β₀) := by ring
    _ = β₀ * γ₀ ^ 2 := by rw [γ₀_sq]

lemma β₀_cycl : β₀ ^ 4 - β₀ ^ 3 + β₀ ^ 2 - β₀ + 1 = 0 := by
  have hne : β₀ + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, β₀] at him
    linarith only [sPlus_bounds.1, him]
  apply mul_left_cancel₀ hne
  calc (β₀ + 1) * (β₀ ^ 4 - β₀ ^ 3 + β₀ ^ 2 - β₀ + 1)
      = β₀ ^ 5 + 1 := by ring
    _ = 0 := by rw [β₀_pow5]; ring
    _ = (β₀ + 1) * 0 := by ring

lemma γ₀_cycl : γ₀ ^ 4 - γ₀ ^ 3 + γ₀ ^ 2 - γ₀ + 1 = 0 := by
  have hne : γ₀ + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, γ₀] at him
    linarith only [sMinus_bounds.1, him]
  apply mul_left_cancel₀ hne
  calc (γ₀ + 1) * (γ₀ ^ 4 - γ₀ ^ 3 + γ₀ ^ 2 - γ₀ + 1)
      = γ₀ ^ 5 + 1 := by ring
    _ = 0 := by rw [γ₀_pow5]; ring
    _ = (γ₀ + 1) * 0 := by ring

lemma exists_alpha {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200) :
    ∃ α : ℝ, α ^ 5 + b * α ^ 3 + 1 = 0 ∧
      -1 + b / 5 - (3 / 50) * b ^ 2 ≤ α ∧ α ≤ -1 + b / 5 := by
  set a1 : ℝ := -1 + b / 5 - (3 / 50) * b ^ 2
  set a0 : ℝ := -1 + b / 5
  have ha : a1 ≤ a0 := by dsimp [a1, a0]; nlinarith only [hb0]
  let f : ℝ → ℝ := fun x => x ^ 5 + b * x ^ 3 + 1
  have hcont : ContinuousOn f (Set.Icc a1 a0) := by fun_prop
  have hf1 : f a1 ≤ 0 := by
    set t : ℝ := b / 5 - (3 / 50) * b ^ 2
    have ht0 : 0 ≤ t := by dsimp [t]; nlinarith only [hb0, hb1]
    have ht1 : t ≤ b / 5 := by dsimp [t]; nlinarith only [hb0]
    have htb : t ≤ 7 / 1000 := by linarith only [ht1, hb1]
    have ht_id : 5 * t - b = -(3 / 10) * b ^ 2 := by dsimp [t]; ring
    have ht2_lo : (1 / 26 : ℝ) * b ^ 2 ≤ t ^ 2 := by
      have h1 : (b / 5 - (3 / 50) * (7 / 200) * b) ≤ t := by
        dsimp [t]; nlinarith only [hb0, hb1]
      have h0 : 0 ≤ b / 5 - (3 / 50) * (7 / 200) * b := by nlinarith only [hb0]
      nlinarith only [h0, h1, hb0]
    have ht3 : t ^ 3 ≤ (b / 5) ^ 3 := pow_le_pow_left₀ ht0 ht1 3
    have ht5 : t ^ 5 ≤ (b / 5) ^ 5 := pow_le_pow_left₀ ht0 ht1 5
    have hbt2 : 0 ≤ 3 * b * t ^ 2 := by positivity
    have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
    have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
    have hb5 : b ^ 5 ≤ (343 / 8000000) * b ^ 2 := by nlinarith only [hb0, hb1, hb2, hb3]
    have hbt : b * t ≤ b ^ 2 / 5 := by nlinarith only [hb0, ht1]
    have hexp : f a1 = (5 * t - b) - 10 * t ^ 2 + 10 * t ^ 3 - 5 * t ^ 4 + t ^ 5 +
        3 * b * t - 3 * b * t ^ 2 + b * t ^ 3 := by
      dsimp [f, a1]; rw [show -1 + b / 5 - 3 / 50 * b ^ 2 = -1 + t by dsimp [t]; ring]; ring
    have ht4 : 0 ≤ 5 * t ^ 4 := by positivity
    rw [hexp, ht_id]
    nlinarith only [ht2_lo, ht3, ht5, hbt2, hb3, hb5, hbt, ht4, hb0]
  have hf0 : 0 ≤ f a0 := by
    set t : ℝ := b / 5
    have hexp : f a0 = -10 * t ^ 2 + 10 * t ^ 3 - 5 * t ^ 4 + t ^ 5 +
        3 * b * t - 3 * b * t ^ 2 + b * t ^ 3 := by
      dsimp [f, a0, t]; ring
    have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
    have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
    have hb4 : b ^ 4 ≤ (49 / 40000) * b ^ 2 := by nlinarith only [hb0, hb1, hb2]
    rw [hexp]
    dsimp [t]
    nlinarith only [hb0, hb1, hb2, hb3, hb4]
  have hiv := intermediate_value_Icc ha hcont
  have hmem : (0 : ℝ) ∈ Set.Icc (f a1) (f a0) := ⟨hf1, hf0⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := hiv hmem
  exact ⟨α, hα_eq, hα_mem.1, hα_mem.2⟩

lemma norm_add6 (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le (a + b) c).trans (add_le_add h1 le_rfl)
  have h3 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le (a + b + c) d).trans (add_le_add h2 le_rfl)
  have h4 : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    (norm_add_le (a + b + c + d) e).trans (add_le_add h3 le_rfl)
  exact (norm_add_le (a + b + c + d + e) f).trans (add_le_add h4 le_rfl)

lemma norm_pow_sub_pow_le (z w : ℂ) {M : ℝ} (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 → ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖z - w‖) := by
  intro n hn1 hn4
  interval_cases n
  · have : 1 ≤ M := hM; simp
  · have hid : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [hid, norm_mul]
    have hsum : ‖z + w‖ ≤ 2 * M := (norm_add_le z w).trans (by linarith only [hz, hw])
    calc ‖z - w‖ * ‖z + w‖
        ≤ ‖z - w‖ * (2 * M) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = 2 * M ^ 1 * ‖z - w‖ := by ring
  · have hid : z ^ 3 - w ^ 3 = (z - w) * (z ^ 2 + z * w + w ^ 2) := by ring
    rw [hid, norm_mul]
    have hzz : ‖z ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; nlinarith only [hz, norm_nonneg z, hM]
    have hzw : ‖z * w‖ ≤ M ^ 2 := by rw [norm_mul]; nlinarith only [hz, hw, norm_nonneg z, norm_nonneg w]
    have hww : ‖w ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; nlinarith only [hw, norm_nonneg w, hM]
    have hsum : ‖z ^ 2 + z * w + w ^ 2‖ ≤ 3 * M ^ 2 := by
      have t1 := (norm_add_le (z ^ 2 + z * w) (w ^ 2)).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [t1, hzz, hzw, hww]
    calc ‖z - w‖ * ‖z ^ 2 + z * w + w ^ 2‖
        ≤ ‖z - w‖ * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = 3 * M ^ 2 * ‖z - w‖ := by ring
  · have hid : z ^ 4 - w ^ 4 = (z - w) * (z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3) := by ring
    rw [hid, norm_mul]
    have h3 : ‖z ^ 3‖ ≤ M ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz 3
    have h21 : ‖z ^ 2 * w‖ ≤ M ^ 3 := by
      rw [norm_mul, norm_pow]
      nlinarith only [hz, hw, norm_nonneg z, norm_nonneg w, pow_le_pow_left₀ (norm_nonneg _) hz 2]
    have h12 : ‖z * w ^ 2‖ ≤ M ^ 3 := by
      rw [norm_mul, norm_pow]
      nlinarith only [hz, hw, norm_nonneg z, norm_nonneg w, pow_le_pow_left₀ (norm_nonneg _) hw 2]
    have h03 : ‖w ^ 3‖ ≤ M ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 3
    have hsum : ‖z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3‖ ≤ 4 * M ^ 3 := by
      have t1 := (norm_add_le (z ^ 3 + z ^ 2 * w + z * w ^ 2) (w ^ 3)).trans
        (add_le_add ((norm_add_le (z ^ 3 + z ^ 2 * w) (z * w ^ 2)).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      linarith only [t1, h3, h21, h12, h03]
    calc ‖z - w‖ * ‖z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3‖
        ≤ ‖z - w‖ * (4 * M ^ 3) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = 4 * M ^ 3 * ‖z - w‖ := by ring

lemma exists_root_near {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {ρ₀ : ℂ} (hρ5 : ρ₀ ^ 5 = -1) (hρn : ‖ρ₀‖ = 1) :
    ∃ ρ : ℂ, ρ ^ 5 + (b : ℂ) * ρ ^ 3 + 1 = 0 ∧
      ‖ρ - (ρ₀ + ((b : ℂ) / 5) * ρ₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2 := by
  set center : ℂ := ρ₀ + ((b : ℂ) / 5) * ρ₀ ^ 4
  set rad : ℝ := (3 / 50 : ℝ) * b ^ 2
  set S : Set ℂ := Metric.closedBall center rad
  have hrad : 0 ≤ rad := by positivity
  have hS_ne : Nonempty S := ⟨⟨center, Metric.mem_closedBall_self hrad⟩⟩
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let T : ℂ → ℂ := fun z => z + (ρ₀ / 5) * (z ^ 5 + (b : ℂ) * z ^ 3 + 1)
  have hcenter_norm : ‖center - ρ₀‖ = b / 5 := by
    have heq : center - ρ₀ = ((b : ℂ) / 5) * ρ₀ ^ 4 := by simp only [center]; ring
    rw [heq, norm_mul, norm_pow, hρn, one_pow, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hb0.le]
    norm_num
  have hS_sub : ∀ z ∈ S, ‖z - ρ₀‖ ≤ b / 5 + rad ∧ ‖z‖ ≤ (101 : ℝ) / 100 := by
    intro z hz
    have hdz : ‖z - center‖ ≤ rad := by simpa [S, dist_eq_norm] using hz
    have hz_r0 : ‖z - ρ₀‖ ≤ b / 5 + rad := by
      have ht := (norm_add_le (z - center) (center - ρ₀)).trans (add_le_add hdz hcenter_norm.le)
      rw [sub_add_sub_cancel] at ht
      linarith only [ht]
    have hb_small : b / 5 + rad ≤ 1 / 100 := by
      dsimp [rad]
      nlinarith only [hb0, hb1]
    have hz_norm : ‖z‖ ≤ 101 / 100 := by
      have := (norm_add_le (z - ρ₀) ρ₀).trans (add_le_add (hz_r0.trans hb_small) hρn.le)
      simpa only [sub_add_cancel] using (this.trans (by norm_num))
    exact ⟨hz_r0, hz_norm⟩
  have hLip : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖T z₁ - T z₂‖ ≤ (1 / 10 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨hd₁, hn₁⟩ := hS_sub z₁ hz₁
    obtain ⟨hd₂, hn₂⟩ := hS_sub z₂ hz₂
    have hid : T z₁ - T z₂ = (z₁ - z₂) * (1 + (ρ₀ / 5) *
        (z₁ ^ 4 + z₁ ^ 3 * z₂ + z₁ ^ 2 * z₂ ^ 2 + z₁ * z₂ ^ 3 + z₂ ^ 4 +
          (b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))) := by
      dsimp [T]; ring
    have h5id : (1 : ℂ) = -(ρ₀ / 5 * (5 * ρ₀ ^ 4)) := by
      calc (1 : ℂ) = -(-1) := by ring
        _ = -(ρ₀ ^ 5) := by rw [hρ5]
        _ = -(ρ₀ / 5 * (5 * ρ₀ ^ 4)) := by ring
    have hfac : 1 + (ρ₀ / 5) *
        (z₁ ^ 4 + z₁ ^ 3 * z₂ + z₁ ^ 2 * z₂ ^ 2 + z₁ * z₂ ^ 3 + z₂ ^ 4 +
          (b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)) =
        (ρ₀ / 5) * ((z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) +
          (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4) + (z₁ * z₂ ^ 3 - ρ₀ ^ 4) + (z₂ ^ 4 - ρ₀ ^ 4) +
          (b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)) := by
      conv_lhs => rw [h5id]
      ring
    have hM : (1 : ℝ) ≤ 101 / 100 := by norm_num
    have hρ₀_le : ‖ρ₀‖ ≤ 101 / 100 := hρn.le.trans (by norm_num)
    have hb_r01 : ‖z₁ - ρ₀‖ ≤ 1 / 100 := hd₁.trans (by dsimp [rad]; nlinarith only [hb0, hb1])
    have hb_r02 : ‖z₂ - ρ₀‖ ≤ 1 / 100 := hd₂.trans (by dsimp [rad]; nlinarith only [hb0, hb1])
    have h41 : ‖z₁ ^ 4 - ρ₀ ^ 4‖ ≤ 4 * (101 / 100 : ℝ) ^ 3 * (1 / 100) := by
      have hsub := norm_pow_sub_pow_le z₁ ρ₀ hM hn₁ hρ₀_le 4 (by norm_num) (by norm_num)
      exact hsub.trans (mul_le_mul_of_nonneg_left hb_r01 (by positivity))
    have h42 : ‖z₂ ^ 4 - ρ₀ ^ 4‖ ≤ 4 * (101 / 100 : ℝ) ^ 3 * (1 / 100) := by
      have hsub := norm_pow_sub_pow_le z₂ ρ₀ hM hn₂ hρ₀_le 4 (by norm_num) (by norm_num)
      exact hsub.trans (mul_le_mul_of_nonneg_left hb_r02 (by positivity))
    have h31_2 : ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ ≤ 4 * (101 / 100 : ℝ) ^ 3 * (1 / 100) := by
      have hde : z₁ ^ 3 * z₂ - ρ₀ ^ 4 = (z₁ ^ 3 - ρ₀ ^ 3) * z₂ + ρ₀ ^ 3 * (z₂ - ρ₀) := by ring
      rw [hde]
      have a1 := norm_pow_sub_pow_le z₁ ρ₀ hM hn₁ hρ₀_le 3 (by norm_num) (by norm_num)
      have t1 : ‖(z₁ ^ 3 - ρ₀ ^ 3) * z₂‖ ≤ 3 * (101 / 100 : ℝ) ^ 2 * (1 / 100) * (101 / 100) := by
        rw [norm_mul]
        exact mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left hb_r01 (by positivity))) hn₂
          (norm_nonneg _) (by positivity)
      have t2 : ‖ρ₀ ^ 3 * (z₂ - ρ₀)‖ ≤ 1 / 100 := by
        rw [norm_mul, norm_pow, hρn, one_pow, one_mul]
        exact hb_r02
      exact (norm_add_le _ _).trans (by linarith only [t1, t2])
    have h22 : ‖z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4‖ ≤ 4 * (101 / 100 : ℝ) ^ 3 * (1 / 100) := by
      have hde : z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4 = (z₁ ^ 2 - ρ₀ ^ 2) * z₂ ^ 2 + ρ₀ ^ 2 * (z₂ ^ 2 - ρ₀ ^ 2) := by ring
      rw [hde]
      have a1 : ‖z₁ ^ 2 - ρ₀ ^ 2‖ ≤ 2 * (101 / 100 : ℝ) ^ (2 - 1) * ‖z₁ - ρ₀‖ :=
        norm_pow_sub_pow_le z₁ ρ₀ hM hn₁ hρ₀_le 2 (by norm_num) (by norm_num)
      have a2 : ‖z₂ ^ 2 - ρ₀ ^ 2‖ ≤ 2 * (101 / 100 : ℝ) ^ (2 - 1) * ‖z₂ - ρ₀‖ :=
        norm_pow_sub_pow_le z₂ ρ₀ hM hn₂ hρ₀_le 2 (by norm_num) (by norm_num)
      have t1 : ‖(z₁ ^ 2 - ρ₀ ^ 2) * z₂ ^ 2‖ ≤ 2 * (101 / 100 : ℝ) * (1 / 100) * (101 / 100) ^ 2 := by
        rw [norm_mul, norm_pow]
        have a1' : ‖z₁ ^ 2 - ρ₀ ^ 2‖ ≤ 2 * (101 / 100 : ℝ) * (1 / 100) := by
          simpa using a1.trans (mul_le_mul_of_nonneg_left hb_r01 (by positivity))
        exact mul_le_mul a1' (pow_le_pow_left₀ (norm_nonneg _) hn₂ 2) (by positivity) (by positivity)
      have t2 : ‖ρ₀ ^ 2 * (z₂ ^ 2 - ρ₀ ^ 2)‖ ≤ 2 * (101 / 100 : ℝ) * (1 / 100) := by
        rw [norm_mul, norm_pow, hρn, one_pow, one_mul]
        simpa using a2.trans (mul_le_mul_of_nonneg_left hb_r02 (by positivity))
      exact (norm_add_le _ _).trans (by linarith only [t1, t2])
    have h13 : ‖z₁ * z₂ ^ 3 - ρ₀ ^ 4‖ ≤ 4 * (101 / 100 : ℝ) ^ 3 * (1 / 100) := by
      have hde : z₁ * z₂ ^ 3 - ρ₀ ^ 4 = (z₁ - ρ₀) * z₂ ^ 3 + ρ₀ * (z₂ ^ 3 - ρ₀ ^ 3) := by ring
      rw [hde]
      have a2 := norm_pow_sub_pow_le z₂ ρ₀ hM hn₂ hρ₀_le 3 (by norm_num) (by norm_num)
      have t1 : ‖(z₁ - ρ₀) * z₂ ^ 3‖ ≤ (1 / 100) * (101 / 100 : ℝ) ^ 3 := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul hb_r01 (pow_le_pow_left₀ (norm_nonneg _) hn₂ 3) (by positivity) (by positivity)
      have t2 : ‖ρ₀ * (z₂ ^ 3 - ρ₀ ^ 3)‖ ≤ 3 * (101 / 100 : ℝ) ^ 2 * (1 / 100) := by
        rw [norm_mul, hρn, one_mul]
        simpa using a2.trans (mul_le_mul_of_nonneg_left hb_r02 (by positivity))
      exact (norm_add_le _ _).trans (by linarith only [t1, t2])
    have hbterm : ‖(b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)‖ ≤ (7 / 200) * (3 * (101 / 100 : ℝ) ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le]
      have t1 : ‖z₁ ^ 2‖ ≤ (101 / 100 : ℝ) ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hn₁ 2
      have t2 : ‖z₁ * z₂‖ ≤ (101 / 100 : ℝ) ^ 2 := by rw [norm_mul]; nlinarith only [hn₁, hn₂, norm_nonneg z₁, norm_nonneg z₂]
      have t3 : ‖z₂ ^ 2‖ ≤ (101 / 100 : ℝ) ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hn₂ 2
      have hsum : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ ≤ 3 * (101 / 100 : ℝ) ^ 2 :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith only [t1, t2, t3])
      exact mul_le_mul hb1.le hsum (norm_nonneg _) (by positivity)
    have hinner : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) +
        (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4) + (z₁ * z₂ ^ 3 - ρ₀ ^ 4) + (z₂ ^ 4 - ρ₀ ^ 4) +
        (b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)‖ ≤ 1 / 2 := by
      have h1 : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4)‖ ≤ ‖z₁ ^ 4 - ρ₀ ^ 4‖ + ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ :=
        norm_add_le _ _
      have h2 : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) + (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4)‖ ≤
          ‖z₁ ^ 4 - ρ₀ ^ 4‖ + ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ + ‖z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4‖ :=
        (norm_add_le _ _).trans (add_le_add h1 le_rfl)
      have h3 : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) + (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4) +
          (z₁ * z₂ ^ 3 - ρ₀ ^ 4)‖ ≤ ‖z₁ ^ 4 - ρ₀ ^ 4‖ + ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ +
          ‖z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4‖ + ‖z₁ * z₂ ^ 3 - ρ₀ ^ 4‖ :=
        (norm_add_le _ _).trans (add_le_add h2 le_rfl)
      have h4 : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) + (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4) +
          (z₁ * z₂ ^ 3 - ρ₀ ^ 4) + (z₂ ^ 4 - ρ₀ ^ 4)‖ ≤ ‖z₁ ^ 4 - ρ₀ ^ 4‖ + ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ +
          ‖z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4‖ + ‖z₁ * z₂ ^ 3 - ρ₀ ^ 4‖ + ‖z₂ ^ 4 - ρ₀ ^ 4‖ :=
        (norm_add_le _ _).trans (add_le_add h3 le_rfl)
      have h5 : ‖(z₁ ^ 4 - ρ₀ ^ 4) + (z₁ ^ 3 * z₂ - ρ₀ ^ 4) + (z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4) +
          (z₁ * z₂ ^ 3 - ρ₀ ^ 4) + (z₂ ^ 4 - ρ₀ ^ 4) + (b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)‖ ≤
          ‖z₁ ^ 4 - ρ₀ ^ 4‖ + ‖z₁ ^ 3 * z₂ - ρ₀ ^ 4‖ + ‖z₁ ^ 2 * z₂ ^ 2 - ρ₀ ^ 4‖ +
          ‖z₁ * z₂ ^ 3 - ρ₀ ^ 4‖ + ‖z₂ ^ 4 - ρ₀ ^ 4‖ + ‖(b : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)‖ :=
        (norm_add_le _ _).trans (add_le_add h4 le_rfl)
      linarith only [h5, h41, h31_2, h22, h13, h42, hbterm]
    have hr05 : ‖ρ₀ / 5‖ = 1 / 5 := by rw [norm_div, hρn, Complex.norm_ofNat]
    rw [hid, hfac, norm_mul, norm_mul, hr05]
    calc ‖z₁ - z₂‖ * ((1 / 5 : ℝ) * ‖_‖)
        ≤ ‖z₁ - z₂‖ * ((1 / 5 : ℝ) * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by norm_num)) (norm_nonneg _)
      _ = (1 / 10 : ℝ) * ‖z₁ - z₂‖ := by ring
  have hTcenter : ‖T center - center‖ ≤ (9 / 10 : ℝ) * rad := by
    set t : ℂ := ((b : ℂ) / 5) * ρ₀ ^ 4
    have ht_norm : ‖t‖ = b / 5 := by
      dsimp [t]; rw [norm_mul, norm_pow, hρn, one_pow, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
    have h5t : 5 * ρ₀ ^ 4 * t + (b : ℂ) * ρ₀ ^ 3 = 0 := by
      have h8 : ρ₀ ^ 8 = -ρ₀ ^ 3 := by calc ρ₀ ^ 8 = ρ₀ ^ 5 * ρ₀ ^ 3 := by ring
        _ = (-1) * ρ₀ ^ 3 := by rw [hρ5]
        _ = -ρ₀ ^ 3 := by ring
      calc 5 * ρ₀ ^ 4 * t + (b : ℂ) * ρ₀ ^ 3
          = (b : ℂ) * ρ₀ ^ 8 + (b : ℂ) * ρ₀ ^ 3 := by dsimp [t]; ring
        _ = 0 := by rw [h8]; ring
    have hsqt : 10 * ρ₀ ^ 3 * t ^ 2 + 3 * (b : ℂ) * ρ₀ ^ 2 * t = -((b : ℂ) ^ 2 / 5) * ρ₀ := by
      have h11 : ρ₀ ^ 11 = ρ₀ := by calc ρ₀ ^ 11 = (ρ₀ ^ 5) ^ 2 * ρ₀ := by ring
        _ = (-1) ^ 2 * ρ₀ := by rw [hρ5]
        _ = ρ₀ := by ring
      have h6 : ρ₀ ^ 6 = -ρ₀ := by calc ρ₀ ^ 6 = ρ₀ ^ 5 * ρ₀ := by ring
        _ = -ρ₀ := by rw [hρ5]; ring
      calc 10 * ρ₀ ^ 3 * t ^ 2 + 3 * (b : ℂ) * ρ₀ ^ 2 * t
          = (2 / 5 : ℂ) * (b : ℂ) ^ 2 * ρ₀ ^ 11 + (3 / 5 : ℂ) * (b : ℂ) ^ 2 * ρ₀ ^ 6 := by
              dsimp [t]; ring
        _ = -((b : ℂ) ^ 2 / 5) * ρ₀ := by rw [h11, h6]; ring
    have hexp : center ^ 5 + (b : ℂ) * center ^ 3 + 1 =
        -((b : ℂ) ^ 2 / 5) * ρ₀ + 10 * ρ₀ ^ 2 * t ^ 3 + 5 * ρ₀ * t ^ 4 + t ^ 5 +
        3 * (b : ℂ) * ρ₀ * t ^ 2 + (b : ℂ) * t ^ 3 := by
      have hcent : center = ρ₀ + t := rfl
      rw [hcent]
      calc (ρ₀ + t) ^ 5 + (b : ℂ) * (ρ₀ + t) ^ 3 + 1
          = (ρ₀ ^ 5 + 1) + (5 * ρ₀ ^ 4 * t + (b : ℂ) * ρ₀ ^ 3) +
            (10 * ρ₀ ^ 3 * t ^ 2 + 3 * (b : ℂ) * ρ₀ ^ 2 * t) +
            10 * ρ₀ ^ 2 * t ^ 3 + 5 * ρ₀ * t ^ 4 + t ^ 5 +
            3 * (b : ℂ) * ρ₀ * t ^ 2 + (b : ℂ) * t ^ 3 := by ring
        _ = -((b : ℂ) ^ 2 / 5) * ρ₀ + 10 * ρ₀ ^ 2 * t ^ 3 + 5 * ρ₀ * t ^ 4 + t ^ 5 +
            3 * (b : ℂ) * ρ₀ * t ^ 2 + (b : ℂ) * t ^ 3 := by
              rw [hρ5, h5t, hsqt]; ring
    have hpoly_norm : ‖center ^ 5 + (b : ℂ) * center ^ 3 + 1‖ ≤ (21 / 100 : ℝ) * b ^ 2 := by
      rw [hexp]
      have hn1 : ‖-((b : ℂ) ^ 2 / 5) * ρ₀‖ = b ^ 2 / 5 := by
        rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb0.le,
          Complex.norm_ofNat, hρn, mul_one]
      have hn2 : ‖10 * ρ₀ ^ 2 * t ^ 3‖ = 10 * (b / 5) ^ 3 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hρn, one_pow, mul_one, ht_norm, Complex.norm_ofNat]
      have hn3 : ‖5 * ρ₀ * t ^ 4‖ = 5 * (b / 5) ^ 4 := by
        rw [norm_mul, norm_mul, norm_pow, hρn, mul_one, ht_norm, Complex.norm_ofNat]
      have hn4 : ‖t ^ 5‖ = (b / 5) ^ 5 := by rw [norm_pow, ht_norm]
      have hn5 : ‖3 * (b : ℂ) * ρ₀ * t ^ 2‖ = 3 * b * (b / 5) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hb0.le, hρn, mul_one, ht_norm]
      have hn6 : ‖(b : ℂ) * t ^ 3‖ = b * (b / 5) ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb0.le, ht_norm]
      have htri := norm_add6 (-((b : ℂ) ^ 2 / 5) * ρ₀) (10 * ρ₀ ^ 2 * t ^ 3)
        (5 * ρ₀ * t ^ 4) (t ^ 5) (3 * (b : ℂ) * ρ₀ * t ^ 2) ((b : ℂ) * t ^ 3)
      rw [hn1, hn2, hn3, hn4, hn5, hn6] at htri
      have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
      have hb4 : b ^ 4 ≤ (1 / 500 : ℝ) * b ^ 2 := by nlinarith only [hb0, hb1, hb3]
      have hb5 : b ^ 5 ≤ (1 / 10000 : ℝ) * b ^ 2 := by nlinarith only [hb0, hb1, hb4]
      have hid : b ^ 2 / 5 + 10 * (b / 5) ^ 3 + 5 * (b / 5) ^ 4 + (b / 5) ^ 5 +
          3 * b * (b / 5) ^ 2 + b * (b / 5) ^ 3 =
          b ^ 2 / 5 + (1 / 5) * b ^ 3 + (2 / 125) * b ^ 4 + (1 / 3125) * b ^ 5 := by ring
      calc ‖-((b : ℂ) ^ 2 / 5) * ρ₀ + 10 * ρ₀ ^ 2 * t ^ 3 + 5 * ρ₀ * t ^ 4 + t ^ 5 +
            3 * (b : ℂ) * ρ₀ * t ^ 2 + (b : ℂ) * t ^ 3‖
          ≤ b ^ 2 / 5 + (1 / 5) * b ^ 3 + (2 / 125) * b ^ 4 + (1 / 3125) * b ^ 5 := by
            rw [hid] at htri; exact htri
        _ ≤ (21 / 100 : ℝ) * b ^ 2 := by
          have h3 := mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℝ) ≤ 1 / 5)
          have h4 := mul_le_mul_of_nonneg_left hb4 (by norm_num : (0 : ℝ) ≤ 2 / 125)
          have h5 := mul_le_mul_of_nonneg_left hb5 (by norm_num : (0 : ℝ) ≤ 1 / 3125)
          linarith only [h3, h4, h5, sq_nonneg b]
    have hdiff : T center - center = (ρ₀ / 5) * (center ^ 5 + (b : ℂ) * center ^ 3 + 1) := by
      dsimp [T]; ring
    rw [hdiff, norm_mul, norm_div, hρn, Complex.norm_ofNat]
    calc (1 / 5 : ℝ) * ‖center ^ 5 + (b : ℂ) * center ^ 3 + 1‖
        ≤ (1 / 5 : ℝ) * ((21 / 100 : ℝ) * b ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly_norm (by norm_num)
      _ ≤ (9 / 10 : ℝ) * rad := by dsimp [rad]; nlinarith only [hb0]
  have hT_self : ∀ z ∈ S, T z ∈ S := by
    intro z hz
    have hdz : dist z center ≤ rad := by simpa [S] using hz
    have h1 : dist (T z) center ≤ dist (T z) (T center) + dist (T center) center := dist_triangle _ _ _
    have h2 : dist (T z) (T center) ≤ (1 / 10 : ℝ) * dist z center := by
      simpa only [dist_eq_norm] using hLip z hz center (Metric.mem_closedBall_self hrad)
    have h3 : dist (T center) center ≤ (9 / 10 : ℝ) * rad := by
      simpa only [dist_eq_norm] using hTcenter
    show T z ∈ S
    change dist (T z) center ≤ rad
    linarith only [h1, h2, h3, hdz]
  let f : S → S := fun x => ⟨T x.1, hT_self x.1 x.2⟩
  have hK : ((1 / 10 : NNReal)) < 1 := by norm_num
  have hf_lip : LipschitzWith (1 / 10 : NNReal) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [f, Subtype.dist_eq, dist_eq_norm] using hLip x.1 x.2 y.1 y.2
  have hf_contr : ContractingWith (1 / 10 : NNReal) f := ⟨hK, hf_lip⟩
  let fp := ContractingWith.fixedPoint f hf_contr
  have hfp := ContractingWith.fixedPoint_isFixedPt hf_contr
  have hTeq : T fp.1 = fp.1 := congrArg Subtype.val hfp
  have hzero : fp.1 ^ 5 + (b : ℂ) * fp.1 ^ 3 + 1 = 0 := by
    have h1 : (ρ₀ / 5) * (fp.1 ^ 5 + (b : ℂ) * fp.1 ^ 3 + 1) = 0 := by
      have : T fp.1 - fp.1 = 0 := sub_eq_zero.mpr hTeq
      simpa only [T, add_sub_cancel_left] using this
    have hr05_ne : ρ₀ / 5 ≠ 0 := div_ne_zero (by
      intro h; have := hρn; rw [h, norm_zero] at this; norm_num at this) (by norm_num)
    exact (mul_eq_zero.mp h1).resolve_left hr05_ne
  refine ⟨fp.1, hzero, ?_⟩
  have hmem : dist fp.1 center ≤ rad := Metric.mem_closedBall.mp fp.2
  rw [dist_eq_norm] at hmem
  exact hmem

noncomputable def uSeq (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1 - b
  | 3 => 0
  | 4 => 1 - b + b ^ 2
  | n + 5 => 1 - b * uSeq b (n + 3) - uSeq b n

lemma uSeq_rec (b : ℝ) (n : ℕ) (hn : 5 ≤ n) :
    uSeq b n = 1 - b * uSeq b (n - 2) - uSeq b (n - 5) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [uSeq]

noncomputable def Q_poly (b : ℝ) (ρ : ℂ) : ℂ[X] :=
  X ^ 4 + C ρ * X ^ 3 + C (ρ ^ 2 + (b : ℂ)) * X ^ 2 +
    C (ρ ^ 3 + (b : ℂ) * ρ) * X + C (ρ ^ 4 + (b : ℂ) * ρ ^ 2)

lemma Q_poly_natDegree (b : ℝ) (ρ : ℂ) : (Q_poly b ρ).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [h0, h1, h2, h3, h4]

lemma Q_poly_mul (b : ℝ) {ρ : ℂ} (hρ : ρ ^ 5 + (b : ℂ) * ρ ^ 3 + 1 = 0) :
    (X - C ρ) * Q_poly b ρ = X ^ 5 + C (b : ℂ) * X ^ 3 + 1 := by
  have hid : (X - C ρ) * Q_poly b ρ - (X ^ 5 + C (b : ℂ) * X ^ 3 + 1) =
      C (-(ρ ^ 5 + (b : ℂ) * ρ ^ 3 + 1)) := by
    simp only [Q_poly, map_add, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hρ, neg_zero, map_zero] at hid
  exact sub_eq_zero.mp hid

lemma Q_poly_eval_self (b : ℝ) {ρ : ℂ} (hρ : ρ ^ 5 + (b : ℂ) * ρ ^ 3 + 1 = 0) :
    (Q_poly b ρ).eval ρ = 5 * ρ ^ 4 + 3 * (b : ℂ) * ρ ^ 2 := by
  have hmul := Q_poly_mul b hρ
  have hderiv := congrArg Polynomial.derivative hmul
  have hL : Polynomial.derivative ((X - C ρ) * Q_poly b ρ) =
      Q_poly b ρ + (X - C ρ) * Polynomial.derivative (Q_poly b ρ) := by
    rw [Polynomial.derivative_mul]
    simp
  have hR : Polynomial.derivative (X ^ 5 + C (b : ℂ) * X ^ 3 + (1 : ℂ[X])) =
      5 * X ^ 4 + 3 * C (b : ℂ) * X ^ 2 := by
    simp [Polynomial.C_ofNat]
    ring
  rw [hL, hR] at hderiv
  have hev := congrArg (Polynomial.eval ρ) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Polynomial.eval_pow, Polynomial.eval_ofNat] at hev
  simpa [mul_assoc] using hev

lemma Q_poly_coeff_sum {b : ℝ} (hb0 : 0 ≤ b) (ρ : ℂ) :
    let y0 : ℂ := ((1 + b) / (2 + b) : ℝ)
    let y1 : ℂ := (-1 / (2 + b) : ℝ)
    let y2 : ℂ := ((1 - b - b ^ 2) / (2 + b) : ℝ)
    let y3 : ℂ := (-1 / (2 + b) : ℝ)
    let y4 : ℂ := ((1 - b + b ^ 2 + b ^ 3) / (2 + b) : ℝ)
    y0 * (Q_poly b ρ).coeff 0 + y1 * (Q_poly b ρ).coeff 1 +
      y2 * (Q_poly b ρ).coeff 2 + y3 * (Q_poly b ρ).coeff 3 +
      y4 * (Q_poly b ρ).coeff 4 =
      ((1 + (b : ℂ)) * ρ ^ 4 - ρ ^ 3 + ρ ^ 2 - (1 + (b : ℂ)) * ρ + 1) / (2 + (b : ℂ)) := by
  have h0 : (Q_poly b ρ).coeff 0 = ρ ^ 4 + (b : ℂ) * ρ ^ 2 := by
    simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h1 : (Q_poly b ρ).coeff 1 = ρ ^ 3 + (b : ℂ) * ρ := by
    simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h2 : (Q_poly b ρ).coeff 2 = ρ ^ 2 + (b : ℂ) := by
    simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h3 : (Q_poly b ρ).coeff 3 = ρ := by
    simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h4 : (Q_poly b ρ).coeff 4 = 1 := by
    simp only [Q_poly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [h0, h1, h2, h3, h4]
  dsimp only
  push_cast
  have hbne : (2 : ℂ) + b ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.ofReal_re, Complex.zero_re] at hre
    linarith only [hb0, hre]
  field_simp
  ring

noncomputable def cNum (b : ℝ) (ρ : ℂ) : ℂ :=
  (1 + (b : ℂ)) * ρ ^ 4 - ρ ^ 3 + ρ ^ 2 - (1 + (b : ℂ)) * ρ + 1

noncomputable def cComplex (b : ℝ) (ρ : ℂ) : ℂ :=
  cNum b ρ / ((2 + (b : ℂ)) * (5 * ρ ^ 4 + 3 * (b : ℂ) * ρ ^ 2))

noncomputable def cReal (b α : ℝ) : ℝ :=
  ((1 + b) * α ^ 4 - α ^ 3 + α ^ 2 - (1 + b) * α + 1) /
    ((2 + b) * (5 * α ^ 4 + 3 * b * α ^ 2))

lemma cComplex_ofReal (b α : ℝ) : cComplex b (α : ℂ) = (cReal b α : ℂ) := by
  unfold cComplex cNum cReal
  push_cast
  rfl

lemma cComplex_conj (b : ℝ) (ρ : ℂ) :
    cComplex b (starRingEnd ℂ ρ) = starRingEnd ℂ (cComplex b ρ) := by
  unfold cComplex cNum
  simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, Complex.conj_ofReal]

lemma root_conj_eq_zero {b : ℝ} {ρ : ℂ} (hρ : ρ ^ 5 + (b : ℂ) * ρ ^ 3 + 1 = 0) :
    (starRingEnd ℂ ρ) ^ 5 + (b : ℂ) * (starRingEnd ℂ ρ) ^ 3 + 1 = 0 := by
  have h := congrArg (starRingEnd ℂ) hρ
  simpa only [map_add, map_mul, map_pow, map_one, map_zero, Complex.conj_ofReal] using h

lemma uSeq_closed_form {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {α : ℝ} (hα : α ^ 5 + b * α ^ 3 + 1 = 0)
    (hα_lo : -1 + b / 5 - (3 / 50) * b ^ 2 ≤ α) (hα_hi : α ≤ -1 + b / 5)
    {β : ℂ} (hβ : β ^ 5 + (b : ℂ) * β ^ 3 + 1 = 0)
    (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2)
    {γ : ℂ} (hγ : γ ^ 5 + (b : ℂ) * γ ^ 3 + 1 = 0)
    (hγ_near : ‖γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    ∀ n : ℕ, uSeq b n = 1 / (2 + b) + cReal b α * α ^ n +
      2 * (cComplex b β * β ^ n).re + 2 * (cComplex b γ * γ ^ n).re := by
  let roots : Fin 5 → ℂ := ![(α : ℂ), β, starRingEnd ℂ β, γ, starRingEnd ℂ γ]
  have hαC : (α : ℂ) ^ 5 + (b : ℂ) * (α : ℂ) ^ 3 + 1 = 0 := by exact_mod_cast hα
  have hroots_zero : ∀ i : Fin 5, (roots i) ^ 5 + (b : ℂ) * (roots i) ^ 3 + 1 = 0 := by
    intro i
    fin_cases i
    · exact hαC
    · exact hβ
    · exact root_conj_eq_zero hβ
    · exact hγ
    · exact root_conj_eq_zero hγ
  have hβ0_4 : β₀ ^ 4 = -starRingEnd ℂ β₀ := by
    apply mul_right_cancel₀ β₀_ne_zero
    calc β₀ ^ 4 * β₀ = β₀ ^ 5 := by ring
      _ = -1 := β₀_pow5
      _ = -(starRingEnd ℂ β₀ * β₀) := by rw [conj_mul_β₀]
      _ = (-starRingEnd ℂ β₀) * β₀ := by ring
  have hγ0_4 : γ₀ ^ 4 = -starRingEnd ℂ γ₀ := by
    apply mul_right_cancel₀ γ₀_ne_zero
    calc γ₀ ^ 4 * γ₀ = γ₀ ^ 5 := by ring
      _ = -1 := γ₀_pow5
      _ = -(starRingEnd ℂ γ₀ * γ₀) := by rw [conj_mul_γ₀]
      _ = (-starRingEnd ℂ γ₀) * γ₀ := by ring
  have hβ_im : 9 / 10 < β.im := by
    have him := (Complex.abs_im_le_norm (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4))).trans hβ_near
    have hrad : (3 / 50 : ℝ) * b ^ 2 ≤ 1 / 1000 := by nlinarith only [hb0, hb1]
    have hcenter_im : (β₀ + ((b : ℂ) / 5) * β₀ ^ 4).im = (1 + b / 5) * (sPlus / 4) := by
      rw [hβ0_4]
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.conj_im,
        Complex.div_ofNat_im, Complex.ofReal_im, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.neg_re, Complex.conj_re, β₀]
      ring
    have h1 : 95 / 100 < (β₀ + ((b : ℂ) / 5) * β₀ ^ 4).im := by
      rw [hcenter_im]
      nlinarith only [sPlus_bounds.1, hb0]
    have h2 := (abs_le.mp (him.trans hrad)).1
    simp only [Complex.sub_im] at h2
    linarith only [h1, h2]
  have hγ_im : 5 / 10 < γ.im ∧ γ.im < 7 / 10 := by
    have him := (Complex.abs_im_le_norm (γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4))).trans hγ_near
    have hrad : (3 / 50 : ℝ) * b ^ 2 ≤ 1 / 1000 := by nlinarith only [hb0, hb1]
    have hcenter_im : (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4).im = (1 + b / 5) * (sMinus / 4) := by
      rw [hγ0_4]
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.conj_im,
        Complex.div_ofNat_im, Complex.ofReal_im, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.neg_re, Complex.conj_re, γ₀]
      ring
    have hlo : 58 / 100 < (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4).im := by
      rw [hcenter_im]
      nlinarith only [sMinus_bounds.1, hb0]
    have hhi : (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4).im < 60 / 100 := by
      rw [hcenter_im]
      nlinarith only [sMinus_bounds.2, hb0, hb1]
    have h2 := abs_le.mp (him.trans hrad)
    simp only [Complex.sub_im] at h2
    constructor <;> linarith only [hlo, hhi, h2.1, h2.2]
  have hroots_inj : Function.Injective roots := by
    have him0 : (roots 0).im = 0 := by simp [roots]
    have him1 : 9 / 10 < (roots 1).im := by simpa [roots] using hβ_im
    have him2 : (roots 2).im < -(9 / 10) := by
      have : (roots 2).im = -β.im := by simp [roots]
      linarith only [this, hβ_im]
    have him3 : 5 / 10 < (roots 3).im ∧ (roots 3).im < 7 / 10 := by simpa [roots] using hγ_im
    have him4 : -(7 / 10) < (roots 4).im ∧ (roots 4).im < -(5 / 10) := by
      have : (roots 4).im = -γ.im := by simp [roots]
      constructor <;> linarith only [this, hγ_im.1, hγ_im.2]
    intro i j hij
    have him : (roots i).im = (roots j).im := congrArg Complex.im hij
    fin_cases i <;> fin_cases j <;> dsimp at him ⊢ <;> try exact rfl
    all_goals linarith only [him, him0, him1, him2, him3.1, him3.2, him4.1, him4.2]
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have hroots_norm : ∀ i : Fin 5, 98 / 100 ≤ ‖roots i‖ ∧ ‖roots i‖ ≤ 102 / 100 := by
    have hα_n : 98 / 100 ≤ ‖(α : ℂ)‖ ∧ ‖(α : ℂ)‖ ≤ 102 / 100 := by
      rw [Complex.norm_real, Real.norm_of_nonpos (by nlinarith only [hb0, hb1, hα_hi])]
      constructor <;> nlinarith only [hb0, hb1, hα_lo, hα_hi]
    have hβ_n : 98 / 100 ≤ ‖β‖ ∧ ‖β‖ ≤ 102 / 100 := by
      have hcn : ‖β₀ + ((b : ℂ) / 5) * β₀ ^ 4‖ ≤ 1 + b / 5 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_β₀, norm_mul, norm_pow, norm_β₀, one_pow, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
      have hcn_lo : 1 - b / 5 ≤ ‖β₀ + ((b : ℂ) / 5) * β₀ ^ 4‖ := by
        have htri := norm_add_le (β₀ + ((b : ℂ) / 5) * β₀ ^ 4) (-(((b : ℂ) / 5) * β₀ ^ 4))
        have heq : β₀ + ((b : ℂ) / 5) * β₀ ^ 4 + -(((b : ℂ) / 5) * β₀ ^ 4) = β₀ := by ring
        rw [heq, norm_β₀, norm_neg, norm_mul, norm_pow, norm_β₀, one_pow, mul_one, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hb0.le, Complex.norm_ofNat] at htri
        linarith only [htri]
      have h1 := norm_sub_norm_le β (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)
      have h2 := norm_sub_norm_le (β₀ + ((b : ℂ) / 5) * β₀ ^ 4) β
      rw [norm_sub_rev] at h2
      constructor <;> nlinarith only [h1, h2, hcn, hcn_lo, hβ_near, hb0, hb1, hb2]
    have hγ_n : 98 / 100 ≤ ‖γ‖ ∧ ‖γ‖ ≤ 102 / 100 := by
      have hcn : ‖γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4‖ ≤ 1 + b / 5 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_γ₀, norm_mul, norm_pow, norm_γ₀, one_pow, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
      have hcn_lo : 1 - b / 5 ≤ ‖γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4‖ := by
        have htri := norm_add_le (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4) (-(((b : ℂ) / 5) * γ₀ ^ 4))
        have heq : γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4 + -(((b : ℂ) / 5) * γ₀ ^ 4) = γ₀ := by ring
        rw [heq, norm_γ₀, norm_neg, norm_mul, norm_pow, norm_γ₀, one_pow, mul_one, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hb0.le, Complex.norm_ofNat] at htri
        linarith only [htri]
      have h1 := norm_sub_norm_le γ (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)
      have h2 := norm_sub_norm_le (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4) γ
      rw [norm_sub_rev] at h2
      constructor <;> nlinarith only [h1, h2, hcn, hcn_lo, hγ_near, hb0, hb1, hb2]
    intro i
    fin_cases i
    · exact hα_n
    · exact hβ_n
    · simpa [roots] using hβ_n
    · exact hγ_n
    · simpa [roots] using hγ_n
  have hderiv_ne : ∀ i : Fin 5, 5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2 ≠ 0 := by
    intro i h0
    obtain ⟨hn_lo, hn_hi⟩ := hroots_norm i
    have htri := norm_sub_norm_le (5 * (roots i) ^ 4) (- (3 * (b : ℂ) * (roots i) ^ 2))
    rw [sub_neg_eq_add, h0, norm_zero, norm_mul, norm_pow, Complex.norm_ofNat] at htri
    have hb_norm : ‖-(3 * (b : ℂ) * (roots i) ^ 2)‖ = 3 * b * ‖roots i‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hb0.le]
    rw [hb_norm] at htri
    have h4 : (98 / 100 : ℝ) ^ 4 ≤ ‖roots i‖ ^ 4 := pow_le_pow_left₀ (by norm_num) hn_lo 4
    have h2 : ‖roots i‖ ^ 2 ≤ (102 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn_hi 2
    have h2nn : 0 ≤ ‖roots i‖ ^ 2 := sq_nonneg _
    have hble : 3 * b * ‖roots i‖ ^ 2 ≤ 3 * (7 / 200) * (102 / 100) ^ 2 := by
      nlinarith only [hb0, hb1, h2, h2nn]
    linarith only [htri, h4, hble]
  let L : Fin 5 → ℂ[X] := fun i =>
    C (1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) * Q_poly b (roots i)
  have hL_deg : ∀ i : Fin 5, (L i).natDegree ≤ 4 := fun i =>
    (Polynomial.natDegree_C_mul_le _ _).trans (Q_poly_natDegree b (roots i))
  have hL_eval : ∀ i j : Fin 5, (L i).eval (roots j) = if i = j then 1 else 0 := by
    intro i j
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Q_poly_eval_self b (hroots_zero i)]
      exact one_div_mul_cancel (hderiv_ne i)
    · rw [if_neg hij]
      have hmul := congrArg (Polynomial.eval (roots j)) (Q_poly_mul b (hroots_zero i))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] at hmul
      have hrtj : (roots j) ^ 5 + (b : ℂ) * (roots j) ^ 3 + 1 = 0 := hroots_zero j
      rw [hrtj] at hmul
      have hdiff : roots j - roots i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hroots_inj h).symm)
      have hq0 : (Q_poly b (roots i)).eval (roots j) = 0 := (mul_eq_zero.mp hmul).resolve_left hdiff
      rw [hq0, mul_zero]
  have hbasis : ∀ k : ℕ, k ≤ 4 →
      (∑ i : Fin 5, C ((roots i) ^ k) * L i) = X ^ k := by
    intro k hk
    let F : ℂ[X] := (∑ i : Fin 5, C ((roots i) ^ k) * L i) - X ^ k
    have hF_deg : F.natDegree ≤ 4 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg i)
      · exact (Polynomial.natDegree_X_pow_le k).trans hk
    have hF_eval : ∀ j : Fin 5, F.eval (roots j) = 0 := by
      intro j
      simp only [F, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hs : ∑ i : Fin 5, (roots i) ^ k * (L i).eval (roots j) =
          ∑ i : Fin 5, (if i = j then (roots i) ^ k else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hL_eval i j]
        split_ifs <;> ring
      rw [hs, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    by_contra hne
    have hFne : F ≠ 0 := sub_ne_zero.mpr hne
    let Z : Finset ℂ := Finset.univ.image roots
    have hZ_card : Z.card = 5 := by
      rw [Finset.card_image_of_injective Finset.univ hroots_inj]
      simp
    have hZ_sub : Z.val ⊆ F.roots := by
      intro z hz
      simp only [Z, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨j, rfl⟩
      rw [Polynomial.mem_roots hFne]
      exact hF_eval j
    have hle := Polynomial.card_le_degree_of_subset_roots hZ_sub
    omega
  let yInit : Fin 5 → ℂ := ![
    ((1 + b) / (2 + b) : ℝ),
    (-1 / (2 + b) : ℝ),
    ((1 - b - b ^ 2) / (2 + b) : ℝ),
    (-1 / (2 + b) : ℝ),
    ((1 - b + b ^ 2 + b ^ 3) / (2 + b) : ℝ)
  ]
  let cR : Fin 5 → ℂ := fun i => ∑ j : Fin 5, yInit j * (L i).coeff (j : ℕ)
  let zSeq : ℕ → ℂ := fun n => ∑ i : Fin 5, cR i * (roots i) ^ n
  have hz_init : ∀ k : Fin 5, zSeq (k : ℕ) = yInit k := by
    intro k
    dsimp [zSeq, cR]
    calc ∑ i : Fin 5, (∑ j : Fin 5, yInit j * (L i).coeff (j : ℕ)) * (roots i) ^ (k : ℕ)
        = ∑ i : Fin 5, ∑ j : Fin 5, yInit j * ((roots i) ^ (k : ℕ) * (L i).coeff (j : ℕ)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j : Fin 5, yInit j * (∑ i : Fin 5, C ((roots i) ^ (k : ℕ)) * L i).coeff (j : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum]
      _ = ∑ j : Fin 5, yInit j * (X ^ (k : ℕ) : ℂ[X]).coeff (j : ℕ) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hbasis (k : ℕ) (Nat.le_of_lt_succ k.isLt)]
      _ = ∑ j : Fin 5, (if j = k then yInit j else 0) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hcx : (X ^ (k : ℕ) : ℂ[X]).coeff (j : ℕ) = if j = k then 1 else 0 := by
              rw [Polynomial.coeff_X_pow]
              simp only [Fin.ext_iff, eq_comm]
            rw [hcx]
            split_ifs <;> simp
      _ = yInit k := by simp
  have hz_rec : ∀ n : ℕ, 5 ≤ n →
      zSeq n = - (b : ℂ) * zSeq (n - 2) - zSeq (n - 5) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep : ∀ i : Fin 5,
        (roots i) ^ (m + 5) + (b : ℂ) * (roots i) ^ (m + 3) + (roots i) ^ m = 0 := by
      intro i
      calc (roots i) ^ (m + 5) + (b : ℂ) * (roots i) ^ (m + 3) + (roots i) ^ m
          = (roots i) ^ m * ((roots i) ^ 5 + (b : ℂ) * (roots i) ^ 3 + 1) := by ring
        _ = 0 := by rw [hroots_zero i, mul_zero]
    dsimp [zSeq]
    have hsum0 : ∑ i : Fin 5, cR i *
        ((roots i) ^ (m + 5) + (b : ℂ) * (roots i) ^ (m + 3) + (roots i) ^ m) = 0 := by
      simp only [hstep, mul_zero, Finset.sum_const_zero]
    have hsplit : ∑ i : Fin 5, cR i *
        ((roots i) ^ (m + 5) + (b : ℂ) * (roots i) ^ (m + 3) + (roots i) ^ m) =
        (∑ i : Fin 5, cR i * (roots i) ^ (m + 5)) +
          (b : ℂ) * (∑ i : Fin 5, cR i * (roots i) ^ (m + 3)) +
          (∑ i : Fin 5, cR i * (roots i) ^ m) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit] at hsum0
    simp only [Nat.add_sub_cancel, show m + 5 - 2 = m + 3 by omega]
    linear_combination hsum0
  have hu_eq : ∀ n : ℕ, (uSeq b n : ℂ) = 1 / ((2 : ℂ) + b) + zSeq n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hbne : (2 : ℂ) + b ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith only [hb0, this]
      have h04 : ∀ fk : Fin 5, (uSeq b (fk : ℕ) : ℂ) = 1 / ((2 : ℂ) + b) + zSeq (fk : ℕ) := by
        intro fk
        rw [hz_init fk]
        fin_cases fk <;> dsimp [uSeq, yInit] <;> push_cast <;> field_simp <;> ring
      rcases lt_or_ge n 5 with hn5 | hn5
      · exact h04 ⟨n, hn5⟩
      · rw [uSeq_rec b n hn5, hz_rec n hn5]
        have ih2 := ih (n - 2) (by omega)
        have ih5 := ih (n - 5) (by omega)
        push_cast
        rw [ih2, ih5]
        field_simp
        ring
  have hcR_eq : ∀ i : Fin 5, cR i = cComplex b (roots i) := by
    intro i
    dsimp [cR, L, cComplex]
    have hcoeff : ∀ j : ℕ,
        (C (1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) * Q_poly b (roots i)).coeff j =
          (1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) * (Q_poly b (roots i)).coeff j :=
      fun j => Polynomial.coeff_C_mul (Q_poly b (roots i))
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, hcoeff]
    have hsum : yInit 0 * (Q_poly b (roots i)).coeff 0 + yInit 1 * (Q_poly b (roots i)).coeff 1 +
        yInit 2 * (Q_poly b (roots i)).coeff 2 + yInit 3 * (Q_poly b (roots i)).coeff 3 +
        yInit 4 * (Q_poly b (roots i)).coeff 4 =
        cNum b (roots i) / (2 + (b : ℂ)) := by
      simpa only [yInit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        cNum] using Q_poly_coeff_sum hb0.le (roots i)
    have hfac : yInit 0 * ((1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (Q_poly b (roots i)).coeff 0) +
        yInit 1 * ((1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (Q_poly b (roots i)).coeff 1) +
        yInit 2 * ((1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (Q_poly b (roots i)).coeff 2) +
        yInit 3 * ((1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (Q_poly b (roots i)).coeff 3) +
        yInit 4 * ((1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (Q_poly b (roots i)).coeff 4) =
        (1 / (5 * (roots i) ^ 4 + 3 * (b : ℂ) * (roots i) ^ 2)) *
          (yInit 0 * (Q_poly b (roots i)).coeff 0 + yInit 1 * (Q_poly b (roots i)).coeff 1 +
           yInit 2 * (Q_poly b (roots i)).coeff 2 + yInit 3 * (Q_poly b (roots i)).coeff 3 +
           yInit 4 * (Q_poly b (roots i)).coeff 4) := by ring
    rw [hfac, hsum]
    have h1 := hderiv_ne i
    have h2 : (2 : ℂ) + b ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith only [hb0, this]
    field_simp
  intro n
  have hre := congrArg Complex.re (hu_eq n)
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have h1 : (1 / ((2 : ℂ) + b)).re = 1 / (2 + b) := by
    have heq : (1 / ((2 : ℂ) + b)) = ((1 / (2 + b) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_re]
  have hz_re : (zSeq n).re = cReal b α * α ^ n +
      2 * (cComplex b β * β ^ n).re + 2 * (cComplex b γ * γ ^ n).re := by
    dsimp [zSeq]
    simp only [Fin.sum_univ_five, hcR_eq, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.add_re]
    have ha_re : (cComplex b (α : ℂ) * (α : ℂ) ^ n).re = cReal b α * α ^ n := by
      rw [cComplex_ofReal]
      have heq : (cReal b α : ℂ) * (α : ℂ) ^ n = ((cReal b α * α ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.ofReal_re]
    have hb_re : (cComplex b β * β ^ n).re +
        (cComplex b (starRingEnd ℂ β) * (starRingEnd ℂ β) ^ n).re =
        2 * (cComplex b β * β ^ n).re := by
      rw [cComplex_conj, ← map_pow, ← map_mul, Complex.conj_re]; ring
    have hg_re : (cComplex b γ * γ ^ n).re +
        (cComplex b (starRingEnd ℂ γ) * (starRingEnd ℂ γ) ^ n).re =
        2 * (cComplex b γ * γ ^ n).re := by
      rw [cComplex_conj, ← map_pow, ← map_mul, Complex.conj_re]; ring
    linarith only [ha_re, hb_re, hg_re]
  rw [h1, hz_re] at hre
  linarith only [hre]


lemma norm_add9 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℂ) :
    ‖x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9‖ ≤
      ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ + ‖x8‖ + ‖x9‖ := by
  have h6 := norm_add6 x1 x2 x3 x4 x5 x6
  have h7 : ‖x1 + x2 + x3 + x4 + x5 + x6 + x7‖ ≤
      ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ :=
    (norm_add_le _ _).trans (add_le_add h6 le_rfl)
  have h8 : ‖x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8‖ ≤
      ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ + ‖x8‖ :=
    (norm_add_le _ _).trans (add_le_add h7 le_rfl)
  exact (norm_add_le _ _).trans (add_le_add h8 le_rfl)

lemma norm_pow_sub_pow_le_all (z w : ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * M ^ k * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : z ^ (k + 1) - w ^ (k + 1) = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by ring
    rw [hid]
    have h1 : ‖(z - w) * z ^ k‖ ≤ M ^ k * ‖z - w‖ := by
      rw [norm_mul, norm_pow]
      have hzk : ‖z‖ ^ k ≤ M ^ k := pow_le_pow_left₀ (norm_nonneg _) hz k
      nlinarith only [hzk, norm_nonneg (z - w)]
    have h2 : ‖w * (z ^ k - w ^ k)‖ ≤ (k : ℝ) * M ^ (k + 1) * ‖z - w‖ := by
      rw [norm_mul]
      have hm := mul_le_mul hw ih (norm_nonneg _) (by positivity)
      calc ‖w‖ * ‖z ^ k - w ^ k‖
          ≤ M * ((k : ℝ) * M ^ k * ‖z - w‖) := hm
        _ = (k : ℝ) * M ^ (k + 1) * ‖z - w‖ := by rw [pow_succ]; ring
    have hMk : M ^ k ≤ M ^ (k + 1) := by
      rw [pow_succ]
      have hMk0 : 0 ≤ M ^ k := by positivity
      nlinarith only [hM, hMk0]
    have h1' : M ^ k * ‖z - w‖ ≤ M ^ (k + 1) * ‖z - w‖ :=
      mul_le_mul_of_nonneg_right hMk (norm_nonneg _)
    have htri := (norm_add_le ((z - w) * z ^ k) (w * (z ^ k - w ^ k))).trans
      (add_le_add h1 h2)
    push_cast
    linarith only [htri, h1']

lemma normSq_one_add_mul_unit {b : ℝ} {u : ℂ} (hu : Complex.normSq u = 1) :
    Complex.normSq (1 + ((b : ℂ) / 5) * u) = 1 + (2 / 5 : ℝ) * b * u.re + b ^ 2 / 25 := by
  rw [Complex.normSq_apply]
  have hu' : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.div_ofNat_im, Complex.ofReal_im, Complex.add_im, Complex.one_im,
    Complex.mul_im]
  linear_combination (b ^ 2 / 25) * hu'

lemma beta_modulus_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {β : ℂ} (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    (1 + (159 / 1000 : ℝ) * b ≤ ‖β‖) ∧
    (‖β‖ ≤ 1 + (16181 / 100000 : ℝ) * b + (8 / 100 : ℝ) * b ^ 2) ∧
    (‖β‖ ≤ (1006 / 1000 : ℝ)) ∧
    (‖β - β₀‖ ≤ (203 / 1000 : ℝ) * b) := by
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have hβ_β0 : ‖β - β₀‖ ≤ (203 / 1000 : ℝ) * b := by
    have htri := norm_add_le (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)) (((b : ℂ) / 5) * β₀ ^ 4)
    have hid : β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4) + ((b : ℂ) / 5) * β₀ ^ 4 = β - β₀ := by ring
    rw [hid] at htri
    have h2 : ‖((b : ℂ) / 5) * β₀ ^ 4‖ = b / 5 := by
      rw [norm_mul, norm_pow, norm_β₀, one_pow, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
    nlinarith only [htri, hβ_near, h2, hb0, hb1]
  set t : ℂ := 1 + ((b : ℂ) / 5) * β₀ ^ 3
  have ht_id : β * starRingEnd ℂ β₀ - t =
      (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)) * starRingEnd ℂ β₀ := by
    calc β * starRingEnd ℂ β₀ - (1 + ((b : ℂ) / 5) * β₀ ^ 3)
        = β * starRingEnd ℂ β₀ - (starRingEnd ℂ β₀ * β₀ +
            ((b : ℂ) / 5) * β₀ ^ 3 * (starRingEnd ℂ β₀ * β₀)) := by rw [conj_mul_β₀]; ring
      _ = (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)) * starRingEnd ℂ β₀ := by ring
  have hconj_n : ‖starRingEnd ℂ β₀‖ = 1 := by simp [norm_β₀]
  have hdiff_n : ‖β * starRingEnd ℂ β₀ - t‖ ≤ (3 / 50 : ℝ) * b ^ 2 := by
    rw [ht_id, norm_mul, hconj_n, mul_one]
    exact hβ_near
  have hβ_prod : ‖β * starRingEnd ℂ β₀‖ = ‖β‖ := by rw [norm_mul, hconj_n, mul_one]
  have hns_u : Complex.normSq (β₀ ^ 3) = 1 := by
    rw [map_pow, normSq_β₀, one_pow]
  have hns_t : Complex.normSq t = 1 + (1 + s5) / 10 * b + b ^ 2 / 25 := by
    have h := normSq_one_add_mul_unit (b := b) hns_u
    have hre : (β₀ ^ 3).re = (1 + s5) / 4 := by
      rw [β₀_cube]
      simp only [Complex.conj_re, γ₀]
    rw [hre] at h
    linarith only [h]
  have ht_lo : 1 + (1618 / 10000 : ℝ) * b ≤ ‖t‖ := by
    rw [Complex.norm_def]
    apply Real.le_sqrt_of_sq_le
    rw [hns_t]
    have hs5 := s5_bounds.1
    nlinarith only [hb0, hs5]
  have ht_hi : ‖t‖ ≤ 1 + (16181 / 100000 : ℝ) * b + (2 / 100 : ℝ) * b ^ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [hns_t]
      have hs5 := s5_bounds.2
      have h0 : 0 ≤ (16181 / 100000 : ℝ) * b + (2 / 100 : ℝ) * b ^ 2 := by positivity
      nlinarith only [hb0, hb1, hs5, h0]
  have h1 := norm_sub_norm_le t (β * starRingEnd ℂ β₀)
  rw [norm_sub_rev, hβ_prod] at h1
  have h2 := norm_sub_norm_le (β * starRingEnd ℂ β₀) t
  rw [hβ_prod] at h2
  have hβ_lo : 1 + (159 / 1000 : ℝ) * b ≤ ‖β‖ := by nlinarith only [h1, hdiff_n, ht_lo, hb0, hb1]
  have hβ_hi : ‖β‖ ≤ 1 + (16181 / 100000 : ℝ) * b + (8 / 100 : ℝ) * b ^ 2 := by
    nlinarith only [h2, hdiff_n, ht_hi]
  have hβ_num : ‖β‖ ≤ (1006 / 1000 : ℝ) := by nlinarith only [hβ_hi, hb0, hb1, hb2]
  exact ⟨hβ_lo, hβ_hi, hβ_num, hβ_β0⟩

lemma gamma_modulus_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {γ : ℂ} (hγ_near : ‖γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    (‖γ‖ ≤ 1 - (618 / 10000 : ℝ) * b + (9 / 100 : ℝ) * b ^ 2) ∧
    (‖γ‖ ≤ 1) ∧
    (99 / 100 ≤ ‖γ‖) ∧
    (‖γ - γ₀‖ ≤ (203 / 1000 : ℝ) * b) := by
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have hγ_γ0 : ‖γ - γ₀‖ ≤ (203 / 1000 : ℝ) * b := by
    have htri := norm_add_le (γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)) (((b : ℂ) / 5) * γ₀ ^ 4)
    have hid : γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4) + ((b : ℂ) / 5) * γ₀ ^ 4 = γ - γ₀ := by ring
    rw [hid] at htri
    have h2 : ‖((b : ℂ) / 5) * γ₀ ^ 4‖ = b / 5 := by
      rw [norm_mul, norm_pow, norm_γ₀, one_pow, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
    nlinarith only [htri, hγ_near, h2, hb0, hb1]
  set t : ℂ := 1 + ((b : ℂ) / 5) * γ₀ ^ 3
  have ht_id : γ * starRingEnd ℂ γ₀ - t =
      (γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)) * starRingEnd ℂ γ₀ := by
    calc γ * starRingEnd ℂ γ₀ - (1 + ((b : ℂ) / 5) * γ₀ ^ 3)
        = γ * starRingEnd ℂ γ₀ - (starRingEnd ℂ γ₀ * γ₀ +
            ((b : ℂ) / 5) * γ₀ ^ 3 * (starRingEnd ℂ γ₀ * γ₀)) := by rw [conj_mul_γ₀]; ring
      _ = (γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)) * starRingEnd ℂ γ₀ := by ring
  have hconj_n : ‖starRingEnd ℂ γ₀‖ = 1 := by simp [norm_γ₀]
  have hdiff_n : ‖γ * starRingEnd ℂ γ₀ - t‖ ≤ (3 / 50 : ℝ) * b ^ 2 := by
    rw [ht_id, norm_mul, hconj_n, mul_one]
    exact hγ_near
  have hγ_prod : ‖γ * starRingEnd ℂ γ₀‖ = ‖γ‖ := by rw [norm_mul, hconj_n, mul_one]
  have hns_u : Complex.normSq (γ₀ ^ 3) = 1 := by
    rw [map_pow, normSq_γ₀, one_pow]
  have hns_t : Complex.normSq t = 1 + (1 - s5) / 10 * b + b ^ 2 / 25 := by
    have h := normSq_one_add_mul_unit (b := b) hns_u
    have hre : (γ₀ ^ 3).re = (1 - s5) / 4 := by
      rw [γ₀_cube]
      simp only [β₀]
    rw [hre] at h
    linarith only [h]
  have ht_hi : ‖t‖ ≤ 1 - (618 / 10000 : ℝ) * b + (3 / 100 : ℝ) * b ^ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff]
    constructor
    · nlinarith only [hb0, hb1]
    · rw [hns_t]
      have hs5 := s5_bounds.1
      have h0 : 0 ≤ (618 / 10000 : ℝ) * b := by positivity
      have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
      nlinarith only [hb0, hb1, hb2, hb3, hs5, h0]
  have h2 := norm_sub_norm_le (γ * starRingEnd ℂ γ₀) t
  rw [hγ_prod] at h2
  have hγ_hi : ‖γ‖ ≤ 1 - (618 / 10000 : ℝ) * b + (9 / 100 : ℝ) * b ^ 2 := by
    nlinarith only [h2, hdiff_n, ht_hi]
  have hγ_le1 : ‖γ‖ ≤ 1 := by nlinarith only [hγ_hi, hb0, hb1]
  have hγ_lo : 99 / 100 ≤ ‖γ‖ := by
    have h1 := norm_sub_norm_le γ₀ γ
    rw [norm_sub_rev, norm_γ₀] at h1
    nlinarith only [h1, hγ_γ0, hb0, hb1]
  exact ⟨hγ_hi, hγ_le1, hγ_lo, hγ_γ0⟩

lemma root_product_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {α : ℝ} (hα_lo : -1 + b / 5 - (3 / 50) * b ^ 2 ≤ α) (hα_hi : α ≤ -1 + b / 5)
    {β γ : ℂ}
    (hβ_hi : ‖β‖ ≤ 1 + (16181 / 100000 : ℝ) * b + (8 / 100 : ℝ) * b ^ 2)
    (hγ_hi : ‖γ‖ ≤ 1 - (618 / 10000 : ℝ) * b + (9 / 100 : ℝ) * b ^ 2) :
    (α < 0) ∧ (|α| ≤ 1) ∧ (|α| * ‖β‖ ≤ 1) ∧ (‖γ‖ ^ 3 * ‖β‖ ≤ 1) := by
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
  have hb4 : b ^ 4 ≤ (49 / 40000) * b ^ 2 := by nlinarith only [hb0, hb1, hb2]
  have hα_neg : α < 0 := by linarith only [hα_hi, hb1]
  have hα_abs : |α| = -α := abs_of_neg hα_neg
  have hα_bd : |α| ≤ 1 - b / 5 + (3 / 50) * b ^ 2 := by linarith only [hα_lo, hα_abs]
  have hα_le1 : |α| ≤ 1 := by nlinarith only [hα_bd, hb0, hb1]
  have hαβ : |α| * ‖β‖ ≤ 1 := by
    have hα_nn : 0 ≤ |α| := abs_nonneg α
    have hβ_nn : 0 ≤ ‖β‖ := norm_nonneg β
    have hprod := mul_le_mul hα_bd hβ_hi hβ_nn (by nlinarith only [hb0, hb1])
    have hlin : (1 - b / 5 + (3 / 50) * b ^ 2) *
        (1 + (16181 / 100000 : ℝ) * b + (8 / 100 : ℝ) * b ^ 2) ≤ 1 := by
      nlinarith only [hb0, hb1, hb2, hb3, hb4]
    exact hprod.trans hlin
  have hγ_lin : ‖γ‖ ≤ 1 - (586 / 10000 : ℝ) * b := by nlinarith only [hγ_hi, hb0, hb1]
  have hγ3 : ‖γ‖ ^ 3 ≤ 1 - (1758 / 10000 : ℝ) * b + (11 / 1000 : ℝ) * b ^ 2 := by
    have hγ_nn : 0 ≤ ‖γ‖ := norm_nonneg γ
    have h1 : ‖γ‖ ^ 3 ≤ (1 - (586 / 10000 : ℝ) * b) ^ 3 :=
      pow_le_pow_left₀ hγ_nn hγ_lin 3
    have h2 : (1 - (586 / 10000 : ℝ) * b) ^ 3 ≤
        1 - (1758 / 10000 : ℝ) * b + (11 / 1000 : ℝ) * b ^ 2 := by
      nlinarith only [hb0, hb1, hb2, hb3]
    exact h1.trans h2
  have hγβ : ‖γ‖ ^ 3 * ‖β‖ ≤ 1 := by
    have hγ3_nn : 0 ≤ ‖γ‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    have hβ_nn : 0 ≤ ‖β‖ := norm_nonneg β
    have hprod := mul_le_mul hγ3 hβ_hi hβ_nn (by nlinarith only [hb0, hb1])
    have hlin : (1 - (1758 / 10000 : ℝ) * b + (11 / 1000 : ℝ) * b ^ 2) *
        (1 + (16181 / 100000 : ℝ) * b + (8 / 100 : ℝ) * b ^ 2) ≤ 1 := by
      nlinarith only [hb0, hb1, hb2, hb3, hb4]
    exact hprod.trans hlin
  exact ⟨hα_neg, hα_le1, hαβ, hγβ⟩

lemma cReal_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {α : ℝ} (hα_lo : -1 + b / 5 - (3 / 50) * b ^ 2 ≤ α) (hα_hi : α ≤ -1 + b / 5) :
    0 ≤ cReal b α ∧ cReal b α ≤ 53 / 100 := by
  have h1 : -1 ≤ α := by nlinarith only [hα_lo, hb0, hb1]
  have h2 : α ≤ -(993 / 1000) := by linarith only [hα_hi, hb1]
  have hα2_lo : 986 / 1000 ≤ α ^ 2 := by nlinarith only [h2]
  have hα2_hi : α ^ 2 ≤ 1 := by nlinarith only [h1, h2]
  have hα3_lo : -1 ≤ α ^ 3 := by nlinarith only [h1, hα2_hi]
  have hα3_hi : α ^ 3 ≤ -(979 / 1000) := by nlinarith only [h2, hα2_lo]
  have hα4_lo : 972 / 1000 ≤ α ^ 4 := by nlinarith only [hα2_lo]
  have hα4_hi : α ^ 4 ≤ 1 := by nlinarith only [hα2_hi]
  set num := (1 + b) * α ^ 4 - α ^ 3 + α ^ 2 - (1 + b) * α + 1
  set den := (2 + b) * (5 * α ^ 4 + 3 * b * α ^ 2)
  have hnum_lo : 49 / 10 ≤ num := by
    dsimp [num]
    nlinarith only [hb0, hb1, h1, h2, hα2_lo, hα3_hi, hα4_lo]
  have hnum_hi : num ≤ 507 / 100 := by
    dsimp [num]
    nlinarith only [hb0, hb1, h1, h2, hα2_hi, hα3_lo, hα4_hi]
  have hden_lo : 972 / 100 ≤ den := by
    dsimp [den]
    have h3b : 0 ≤ 3 * b * α ^ 2 := by positivity
    nlinarith only [hb0, hα4_lo, h3b]
  have hden_pos : 0 < den := by linarith only [hden_lo]
  constructor
  · exact div_nonneg (by linarith only [hnum_lo]) hden_pos.le
  · rw [cReal, div_le_iff₀ hden_pos]
    linarith only [hnum_hi, hden_lo]

noncomputable def L1 (ρ₀ : ℂ) : ℂ :=
  (4 * ρ₀ ^ 4 - 4 * ρ₀ ^ 2 - 2 * ρ₀ - 2) / 5

lemma L1_β₀_norm : ‖L1 β₀‖ ≤ 53 / 50 := by
  have hβ0_4 : β₀ ^ 4 = -starRingEnd ℂ β₀ := by
    apply mul_right_cancel₀ β₀_ne_zero
    calc β₀ ^ 4 * β₀ = β₀ ^ 5 := by ring
      _ = -1 := β₀_pow5
      _ = -(starRingEnd ℂ β₀ * β₀) := by rw [conj_mul_β₀]
      _ = (-starRingEnd ℂ β₀) * β₀ := by ring
  have hns : Complex.normSq (L1 β₀) = 2 - (2 / 5 : ℝ) * s5 := by
    have hL : L1 β₀ = (-4 * starRingEnd ℂ β₀ + 4 * γ₀ - 2 * β₀ - 2) / 5 := by
      dsimp [L1]; rw [hβ0_4, β₀_sq]; ring
    rw [hL, Complex.normSq_apply]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.neg_im, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      β₀, γ₀]
    have hcalc : ((-4 * ((1 - s5) / 4) + 4 * ((1 + s5) / 4) - 2 * ((1 - s5) / 4) - 2) / 5) ^ 2 +
        ((4 * (sPlus / 4) + 4 * (sMinus / 4) - 2 * (sPlus / 4)) / 5) ^ 2 =
        (25 * (1 - 2 * s5 + s5 ^ 2) / 4 + (sPlus ^ 2 / 4 + sPlus * sMinus + sMinus ^ 2)) / 25 := by
      ring
    calc _ = (25 * (1 - 2 * s5 + s5 ^ 2) / 4 +
          (sPlus ^ 2 / 4 + sPlus * sMinus + sMinus ^ 2)) / 25 := by linarith only [hcalc]
      _ = (25 * (1 - 2 * s5 + 5) / 4 + ((10 + 2 * s5) / 4 + 4 * s5 + (10 - 2 * s5))) / 25 := by
          rw [s5_sq, sPlus_sq, sMinus_sq, sPlus_mul_sMinus]
      _ = 2 - (2 / 5 : ℝ) * s5 := by ring
  rw [Complex.norm_def, Real.sqrt_le_iff]
  constructor
  · norm_num
  · rw [hns]
    linarith only [s5_bounds.1]

lemma L1_γ₀_norm : ‖L1 γ₀‖ ≤ 171 / 100 := by
  have hγ0_4 : γ₀ ^ 4 = -starRingEnd ℂ γ₀ := by
    apply mul_right_cancel₀ γ₀_ne_zero
    calc γ₀ ^ 4 * γ₀ = γ₀ ^ 5 := by ring
      _ = -1 := γ₀_pow5
      _ = -(starRingEnd ℂ γ₀ * γ₀) := by rw [conj_mul_γ₀]
      _ = (-starRingEnd ℂ γ₀) * γ₀ := by ring
  have hns : Complex.normSq (L1 γ₀) = 2 + (2 / 5 : ℝ) * s5 := by
    have hL : L1 γ₀ = (-4 * starRingEnd ℂ γ₀ + 4 * starRingEnd ℂ β₀ - 2 * γ₀ - 2) / 5 := by
      dsimp [L1]; rw [hγ0_4, γ₀_sq]; ring
    rw [hL, Complex.normSq_apply]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.neg_im, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      β₀, γ₀]
    have hcalc : ((-4 * ((1 + s5) / 4) + 4 * ((1 - s5) / 4) - 2 * ((1 + s5) / 4) - 2) / 5) ^ 2 +
        ((4 * (sMinus / 4) - 4 * (sPlus / 4) - 2 * (sMinus / 4)) / 5) ^ 2 =
        (25 * (1 + 2 * s5 + s5 ^ 2) / 4 + (sMinus ^ 2 / 4 - sPlus * sMinus + sPlus ^ 2)) / 25 := by
      ring
    calc _ = (25 * (1 + 2 * s5 + s5 ^ 2) / 4 +
          (sMinus ^ 2 / 4 - sPlus * sMinus + sPlus ^ 2)) / 25 := by linarith only [hcalc]
      _ = (25 * (1 + 2 * s5 + 5) / 4 + ((10 - 2 * s5) / 4 - 4 * s5 + (10 + 2 * s5))) / 25 := by
          rw [s5_sq, sPlus_sq, sMinus_sq, sPlus_mul_sMinus]
      _ = 2 + (2 / 5 : ℝ) * s5 := by ring
  rw [Complex.norm_def, Real.sqrt_le_iff]
  constructor
  · norm_num
  · rw [hns]
    linarith only [s5_bounds.2]

lemma cNum_near_bound {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {ρ ρ₀ : ℂ} (hρ5 : ρ₀ ^ 5 = -1)
    (hρc : ρ₀ ^ 4 - ρ₀ ^ 3 + ρ₀ ^ 2 - ρ₀ + 1 = 0) (hρn : ‖ρ₀‖ = 1)
    (hρ_near : ‖ρ - (ρ₀ + ((b : ℂ) / 5) * ρ₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    ‖cNum b ρ‖ ≤ b * ‖L1 ρ₀‖ + (22 / 10 : ℝ) * b ^ 2 := by
  set t : ℂ := ((b : ℂ) / 5) * ρ₀ ^ 4
  set z₀ : ℂ := ρ₀ + t
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have hb3 : b ^ 3 ≤ (7 / 200) * b ^ 2 := by nlinarith only [hb0, hb1]
  have hb4 : b ^ 4 ≤ (49 / 40000) * b ^ 2 := by nlinarith only [hb0, hb1, hb2]
  have hb5 : b ^ 5 ≤ (343 / 8000000) * b ^ 2 := by nlinarith only [hb0, hb1, hb4]
  have ht_norm : ‖t‖ = b / 5 := by
    dsimp [t]; rw [norm_mul, norm_pow, hρn, one_pow, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
  have hz₀_norm : ‖z₀‖ ≤ 101 / 100 := by
    refine (norm_add_le ρ₀ t).trans ?_
    rw [hρn, ht_norm]
    linarith only [hb1]
  have hρ_norm : ‖ρ‖ ≤ 101 / 100 := by
    have htri := norm_add_le (ρ - z₀) z₀
    rw [sub_add_cancel] at htri
    have hrad : (3 / 50 : ℝ) * b ^ 2 ≤ 1 / 1000 := by nlinarith only [hb0, hb1]
    have hz₀' : ‖z₀‖ ≤ 1 + b / 5 := by
      refine (norm_add_le ρ₀ t).trans ?_
      rw [hρn, ht_norm]
    linarith only [htri, hρ_near, hz₀', hb1, hrad]
  have hdiff_num : ‖cNum b ρ - cNum b z₀‖ ≤ (7 / 10 : ℝ) * b ^ 2 := by
    have hid : cNum b ρ - cNum b z₀ =
        (1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4) - (ρ ^ 3 - z₀ ^ 3) +
        (ρ ^ 2 - z₀ ^ 2) - (1 + (b : ℂ)) * (ρ - z₀) := by
      dsimp [cNum]; ring
    rw [hid]
    have hM : (1 : ℝ) ≤ 101 / 100 := by norm_num
    have h1 : ‖ρ - z₀‖ ≤ (3 / 50 : ℝ) * b ^ 2 := hρ_near
    have h2 := norm_pow_sub_pow_le ρ z₀ hM hρ_norm hz₀_norm 2 (by norm_num) (by norm_num)
    have h3 := norm_pow_sub_pow_le ρ z₀ hM hρ_norm hz₀_norm 3 (by norm_num) (by norm_num)
    have h4 := norm_pow_sub_pow_le ρ z₀ hM hρ_norm hz₀_norm 4 (by norm_num) (by norm_num)
    have h1b : ‖1 + (b : ℂ)‖ ≤ 1 + b := by
      refine (norm_add_le 1 (b : ℂ)).trans ?_
      rw [norm_one, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    have ht1 : ‖(1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4)‖ ≤ (1 + b) * (4 * (101 / 100 : ℝ) ^ 3 * ((3 / 50 : ℝ) * b ^ 2)) := by
      rw [norm_mul]
      exact mul_le_mul h1b (h4.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (norm_nonneg _) (by positivity)
    have ht2 : ‖ρ ^ 3 - z₀ ^ 3‖ ≤ 3 * (101 / 100 : ℝ) ^ 2 * ((3 / 50 : ℝ) * b ^ 2) := by
      simpa using h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have ht3 : ‖ρ ^ 2 - z₀ ^ 2‖ ≤ 2 * (101 / 100 : ℝ) * ((3 / 50 : ℝ) * b ^ 2) := by
      simpa using h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have ht4 : ‖(1 + (b : ℂ)) * (ρ - z₀)‖ ≤ (1 + b) * ((3 / 50 : ℝ) * b ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul h1b h1 (norm_nonneg _) (by positivity)
    have htri := norm_add6 ((1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4)) (-(ρ ^ 3 - z₀ ^ 3))
      (ρ ^ 2 - z₀ ^ 2) (-((1 + (b : ℂ)) * (ρ - z₀))) 0 0
    simp only [add_zero, norm_zero, norm_neg] at htri
    have hid2 : (1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4) - (ρ ^ 3 - z₀ ^ 3) + (ρ ^ 2 - z₀ ^ 2) -
        (1 + (b : ℂ)) * (ρ - z₀) =
        (1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4) + -(ρ ^ 3 - z₀ ^ 3) + (ρ ^ 2 - z₀ ^ 2) +
        -((1 + (b : ℂ)) * (ρ - z₀)) := by ring
    rw [← hid2] at htri
    have h1b_le : 1 + b ≤ 1035 / 1000 := by linarith only [hb1]
    calc ‖(1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4) - (ρ ^ 3 - z₀ ^ 3) + (ρ ^ 2 - z₀ ^ 2) -
          (1 + (b : ℂ)) * (ρ - z₀)‖
        ≤ ‖(1 + (b : ℂ)) * (ρ ^ 4 - z₀ ^ 4)‖ + ‖ρ ^ 3 - z₀ ^ 3‖ + ‖ρ ^ 2 - z₀ ^ 2‖ +
          ‖(1 + (b : ℂ)) * (ρ - z₀)‖ := htri
      _ ≤ (7 / 10 : ℝ) * b ^ 2 := by nlinarith only [ht1, ht2, ht3, ht4, h1b_le, hb0]
  have hlin : (4 * ρ₀ ^ 3 - 3 * ρ₀ ^ 2 + 2 * ρ₀ - 1) * t + (b : ℂ) * (ρ₀ ^ 4 - ρ₀) =
      (b : ℂ) * L1 ρ₀ := by
    have h7 : ρ₀ ^ 7 = -ρ₀ ^ 2 := by calc ρ₀ ^ 7 = ρ₀ ^ 5 * ρ₀ ^ 2 := by ring
      _ = -ρ₀ ^ 2 := by rw [hρ5]; ring
    have h6 : ρ₀ ^ 6 = -ρ₀ := by calc ρ₀ ^ 6 = ρ₀ ^ 5 * ρ₀ := by ring
      _ = -ρ₀ := by rw [hρ5]; ring
    dsimp [t, L1]
    calc (4 * ρ₀ ^ 3 - 3 * ρ₀ ^ 2 + 2 * ρ₀ - 1) * ((b : ℂ) / 5 * ρ₀ ^ 4) + (b : ℂ) * (ρ₀ ^ 4 - ρ₀)
        = (b : ℂ) * ((4 * ρ₀ ^ 7 - 3 * ρ₀ ^ 6 + 2 * ρ₀ ^ 5 - ρ₀ ^ 4) / 5 + ρ₀ ^ 4 - ρ₀) := by ring
      _ = (b : ℂ) * ((4 * (-ρ₀ ^ 2) - 3 * (-ρ₀) + 2 * (-1) - ρ₀ ^ 4) / 5 + ρ₀ ^ 4 - ρ₀) := by
          rw [h7, h6, hρ5]
      _ = (b : ℂ) * ((4 * ρ₀ ^ 4 - 4 * ρ₀ ^ 2 - 2 * ρ₀ - 2) / 5) := by ring
  have hrem_id : cNum b z₀ - (b : ℂ) * L1 ρ₀ =
      t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1) + (b : ℂ) * t * (4 * ρ₀ ^ 3 - 1) +
      t ^ 3 * (4 * ρ₀ - 1) + 6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2 +
      t ^ 4 + 4 * (b : ℂ) * t ^ 3 * ρ₀ + (b : ℂ) * t ^ 4 := by
    calc cNum b z₀ - (b : ℂ) * L1 ρ₀
        = ((ρ₀ ^ 4 - ρ₀ ^ 3 + ρ₀ ^ 2 - ρ₀ + 1)) +
          ((4 * ρ₀ ^ 3 - 3 * ρ₀ ^ 2 + 2 * ρ₀ - 1) * t + (b : ℂ) * (ρ₀ ^ 4 - ρ₀) - (b : ℂ) * L1 ρ₀) +
          (t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1) + (b : ℂ) * t * (4 * ρ₀ ^ 3 - 1) +
           t ^ 3 * (4 * ρ₀ - 1) + 6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2 +
           t ^ 4 + 4 * (b : ℂ) * t ^ 3 * ρ₀ + (b : ℂ) * t ^ 4) := by dsimp [cNum, z₀]; ring
      _ = _ := by rw [hρc, hlin, sub_self, zero_add, zero_add]
  have hrem_norm : ‖cNum b z₀ - (b : ℂ) * L1 ρ₀‖ ≤ (15 / 10 : ℝ) * b ^ 2 := by
    rw [hrem_id]
    have n1 : ‖t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1)‖ ≤ 10 * (b / 5) ^ 2 := by
      rw [norm_mul, norm_pow, ht_norm]
      have htri : ‖6 * ρ₀ ^ 2 - 3 * ρ₀ + 1‖ ≤ 10 := by
        have ht := (norm_add_le (6 * ρ₀ ^ 2 - 3 * ρ₀) 1).trans (add_le_add (norm_sub_le _ _) norm_one.le)
        have h6 : ‖6 * ρ₀ ^ 2‖ = 6 := by rw [norm_mul, norm_pow, hρn, one_pow, mul_one, Complex.norm_ofNat]
        have h3 : ‖3 * ρ₀‖ = 3 := by rw [norm_mul, hρn, mul_one, Complex.norm_ofNat]
        linarith only [ht, h6, h3]
      calc (b / 5) ^ 2 * ‖6 * ρ₀ ^ 2 - 3 * ρ₀ + 1‖
          ≤ (b / 5) ^ 2 * 10 := mul_le_mul_of_nonneg_left htri (sq_nonneg _)
        _ = 10 * (b / 5) ^ 2 := by ring
    have n2 : ‖(b : ℂ) * t * (4 * ρ₀ ^ 3 - 1)‖ ≤ 5 * b * (b / 5) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, ht_norm]
      have htri : ‖4 * ρ₀ ^ 3 - 1‖ ≤ 5 := by
        have ht := (norm_sub_le (4 * ρ₀ ^ 3) 1).trans (add_le_add le_rfl norm_one.le)
        have h4 : ‖4 * ρ₀ ^ 3‖ = 4 := by rw [norm_mul, norm_pow, hρn, one_pow, mul_one, Complex.norm_ofNat]
        linarith only [ht, h4]
      calc b * (b / 5) * ‖4 * ρ₀ ^ 3 - 1‖ ≤ b * (b / 5) * 5 :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 5 * b * (b / 5) := by ring
    have n3 : ‖t ^ 3 * (4 * ρ₀ - 1)‖ ≤ 5 * (b / 5) ^ 3 := by
      rw [norm_mul, norm_pow, ht_norm]
      have htri : ‖4 * ρ₀ - 1‖ ≤ 5 := by
        have ht := (norm_sub_le (4 * ρ₀) 1).trans (add_le_add le_rfl norm_one.le)
        have h4 : ‖4 * ρ₀‖ = 4 := by rw [norm_mul, hρn, mul_one, Complex.norm_ofNat]
        linarith only [ht, h4]
      nlinarith only [htri, pow_nonneg (div_nonneg hb0.le (by norm_num : (0 : ℝ) ≤ 5)) 3]
    have n4 : ‖6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2‖ = 6 * b * (b / 5) ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, ht_norm, hρn, one_pow, mul_one]
    have n5 : ‖t ^ 4‖ = (b / 5) ^ 4 := by rw [norm_pow, ht_norm]
    have n6 : ‖4 * (b : ℂ) * t ^ 3 * ρ₀‖ = 4 * b * (b / 5) ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, ht_norm, hρn, mul_one]
    have n7 : ‖(b : ℂ) * t ^ 4‖ = b * (b / 5) ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb0.le, ht_norm]
    have htri : ‖t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1) + (b : ℂ) * t * (4 * ρ₀ ^ 3 - 1) +
        t ^ 3 * (4 * ρ₀ - 1) + 6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2 +
        t ^ 4 + 4 * (b : ℂ) * t ^ 3 * ρ₀ + (b : ℂ) * t ^ 4‖ ≤
        10 * (b / 5) ^ 2 + 5 * b * (b / 5) + 5 * (b / 5) ^ 3 +
        6 * b * (b / 5) ^ 2 + (b / 5) ^ 4 + 4 * b * (b / 5) ^ 3 + b * (b / 5) ^ 4 := by
      have h6 := norm_add6 (t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1)) ((b : ℂ) * t * (4 * ρ₀ ^ 3 - 1))
        (t ^ 3 * (4 * ρ₀ - 1)) (6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2) (t ^ 4) (4 * (b : ℂ) * t ^ 3 * ρ₀)
      have h7 := norm_add_le
        (t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1) + (b : ℂ) * t * (4 * ρ₀ ^ 3 - 1) +
          t ^ 3 * (4 * ρ₀ - 1) + 6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2 +
          t ^ 4 + 4 * (b : ℂ) * t ^ 3 * ρ₀) ((b : ℂ) * t ^ 4)
      have htri := h7.trans (add_le_add h6 le_rfl)
      linarith only [htri, n1, n2, n3, n4, n5, n6, n7]
    have hid : 10 * (b / 5) ^ 2 + 5 * b * (b / 5) + 5 * (b / 5) ^ 3 +
        6 * b * (b / 5) ^ 2 + (b / 5) ^ 4 + 4 * b * (b / 5) ^ 3 + b * (b / 5) ^ 4 =
        (7 / 5 : ℝ) * b ^ 2 + (7 / 25 : ℝ) * b ^ 3 + (21 / 625 : ℝ) * b ^ 4 + (1 / 625 : ℝ) * b ^ 5 := by
      ring
    have hb4' : b ^ 4 ≤ (1 / 500 : ℝ) * b ^ 2 := by nlinarith only [hb0, hb1, hb3]
    have hb5' : b ^ 5 ≤ (1 / 10000 : ℝ) * b ^ 2 := by nlinarith only [hb0, hb1, hb4']
    calc ‖t ^ 2 * (6 * ρ₀ ^ 2 - 3 * ρ₀ + 1) + (b : ℂ) * t * (4 * ρ₀ ^ 3 - 1) +
          t ^ 3 * (4 * ρ₀ - 1) + 6 * (b : ℂ) * t ^ 2 * ρ₀ ^ 2 +
          t ^ 4 + 4 * (b : ℂ) * t ^ 3 * ρ₀ + (b : ℂ) * t ^ 4‖
        ≤ (7 / 5 : ℝ) * b ^ 2 + (7 / 25 : ℝ) * b ^ 3 + (21 / 625 : ℝ) * b ^ 4 +
          (1 / 625 : ℝ) * b ^ 5 := by rw [hid] at htri; exact htri
      _ ≤ (15 / 10 : ℝ) * b ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℝ) ≤ 7 / 25)
        have h4 := mul_le_mul_of_nonneg_left hb4' (by norm_num : (0 : ℝ) ≤ 21 / 625)
        have h5 := mul_le_mul_of_nonneg_left hb5' (by norm_num : (0 : ℝ) ≤ 1 / 625)
        linarith only [h3, h4, h5, sq_nonneg b]
  have htri := norm_add6 (cNum b ρ - cNum b z₀) (cNum b z₀ - (b : ℂ) * L1 ρ₀) ((b : ℂ) * L1 ρ₀) 0 0 0
  simp only [add_zero, sub_add_sub_cancel, sub_add_cancel, norm_zero] at htri
  have hbl : ‖(b : ℂ) * L1 ρ₀‖ = b * ‖L1 ρ₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le]
  linarith only [htri, hdiff_num, hrem_norm, hbl]

lemma cComplex_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {β : ℂ} (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2)
    {γ : ℂ} (hγ_near : ‖γ - (γ₀ + ((b : ℂ) / 5) * γ₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    2 * ‖cComplex b β‖ ≤ (1 / 4 : ℝ) * b ∧ 2 * ‖cComplex b γ‖ ≤ (2 / 5 : ℝ) * b := by
  obtain ⟨_, _, hβ_num, _⟩ := beta_modulus_bounds hb0 hb1 hβ_near
  obtain ⟨_, hγ_le1, hγ_lo, _⟩ := gamma_modulus_bounds hb0 hb1 hγ_near
  have hβ_lo : 99 / 100 ≤ ‖β‖ := by
    have h1 := norm_sub_norm_le β₀ β
    rw [norm_sub_rev, norm_β₀] at h1
    have h2 : ‖β - β₀‖ ≤ (203 / 1000 : ℝ) * b := (beta_modulus_bounds hb0 hb1 hβ_near).2.2.2
    nlinarith only [h1, h2, hb0, hb1]
  have hden_bd : ∀ ρ : ℂ, 99 / 100 ≤ ‖ρ‖ → ‖ρ‖ ≤ 1006 / 1000 →
      (92 / 10 : ℝ) ≤ ‖(2 + (b : ℂ)) * (5 * ρ ^ 4 + 3 * (b : ℂ) * ρ ^ 2)‖ := by
    intro ρ hlo hhi
    have h2b : 2 ≤ ‖(2 + (b : ℂ))‖ := by
      have hre : ‖(2 + (b : ℂ))‖ = 2 + b := by
        have : (2 + (b : ℂ)) = ((2 + b : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hb0])]
      linarith only [hre, hb0]
    have h54 : (5 * (99 / 100 : ℝ) ^ 4) ≤ ‖5 * ρ ^ 4‖ := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
      have := pow_le_pow_left₀ (by norm_num) hlo 4
      linarith only [this]
    have h32 : ‖-(3 * (b : ℂ) * ρ ^ 2)‖ ≤ 3 * (7 / 200) * (1006 / 1000) ^ 2 := by
      rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hb0.le]
      have := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      nlinarith only [hb0, hb1, this, sq_nonneg ‖ρ‖]
    have htri := norm_sub_norm_le (5 * ρ ^ 4) (-(3 * (b : ℂ) * ρ ^ 2))
    rw [sub_neg_eq_add] at htri
    have hd : (46 / 10 : ℝ) ≤ ‖5 * ρ ^ 4 + 3 * (b : ℂ) * ρ ^ 2‖ := by
      linarith only [htri, h54, h32]
    rw [norm_mul]
    nlinarith only [h2b, hd]
  have hd_β := hden_bd β hβ_lo hβ_num
  have hd_γ := hden_bd γ hγ_lo (by linarith only [hγ_le1])
  have hn_β : ‖cNum b β‖ ≤ (114 / 100 : ℝ) * b := by
    have h1 := cNum_near_bound hb0 hb1 β₀_pow5 β₀_cycl norm_β₀ hβ_near
    have h2 := L1_β₀_norm
    nlinarith only [h1, h2, hb0, hb1]
  have hn_γ : ‖cNum b γ‖ ≤ (179 / 100 : ℝ) * b := by
    have h1 := cNum_near_bound hb0 hb1 γ₀_pow5 γ₀_cycl norm_γ₀ hγ_near
    have h2 := L1_γ₀_norm
    nlinarith only [h1, h2, hb0, hb1]
  constructor
  · unfold cComplex
    rw [norm_div]
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hd_β])]
    nlinarith only [hn_β, hd_β, hb0, hb1]
  · unfold cComplex
    rw [norm_div]
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hd_γ])]
    nlinarith only [hn_γ, hd_γ, hb0, hb1]


lemma poly10_tail_le {δ : ℂ} (hδ_small : ‖δ‖ ≤ (1 / 100 : ℝ)) :
    ‖45 + 120 * δ + 210 * δ ^ 2 + 252 * δ ^ 3 + 210 * δ ^ 4 +
      120 * δ ^ 5 + 45 * δ ^ 6 + 10 * δ ^ 7 + δ ^ 8‖ ≤ 47 := by
  have htri := norm_add9 (45 : ℂ) (120 * δ) (210 * δ ^ 2) (252 * δ ^ 3) (210 * δ ^ 4)
    (120 * δ ^ 5) (45 * δ ^ 6) (10 * δ ^ 7) (δ ^ 8)
  have hp2 : ∀ k : ℕ, 2 ≤ k → ‖δ ^ k‖ ≤ (1 / 10000 : ℝ) := fun k hk => by
    rw [norm_pow]
    have h1 : ‖δ‖ ^ k ≤ (1 / 100 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hδ_small k
    have h2 : (1 / 100 : ℝ) ^ k ≤ (1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith only [h1, h2]
  have h0 : ‖(45 : ℂ)‖ = 45 := Complex.norm_ofNat 45
  have h1 : ‖120 * δ‖ ≤ 120 * (1 / 100 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; nlinarith only [hδ_small]
  have h2 : ‖210 * δ ^ 2‖ ≤ 210 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 2 (by norm_num)) (by norm_num)
  have h3 : ‖252 * δ ^ 3‖ ≤ 252 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 3 (by norm_num)) (by norm_num)
  have h4 : ‖210 * δ ^ 4‖ ≤ 210 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 4 (by norm_num)) (by norm_num)
  have h5 : ‖120 * δ ^ 5‖ ≤ 120 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 5 (by norm_num)) (by norm_num)
  have h6 : ‖45 * δ ^ 6‖ ≤ 45 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 6 (by norm_num)) (by norm_num)
  have h7 : ‖10 * δ ^ 7‖ ≤ 10 * (1 / 10000 : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hp2 7 (by norm_num)) (by norm_num)
  have h8 := hp2 8 (by norm_num)
  linarith only [htri, h0, h1, h2, h3, h4, h5, h6, h7, h8]

lemma beta_pow10_approx {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {β : ℂ} (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    ‖β ^ 10 - (1 + 2 * (b : ℂ) * β₀ ^ 3)‖ ≤ (255 / 100 : ℝ) * b ^ 2 := by
  set w' : ℂ := (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)) * starRingEnd ℂ β₀
  set δ : ℂ := ((b : ℂ) / 5) * β₀ ^ 3 + w'
  have hw'_norm : ‖w'‖ ≤ (3 / 50 : ℝ) * b ^ 2 := by
    dsimp [w']
    rw [norm_mul]
    have hcn : ‖starRingEnd ℂ β₀‖ = 1 := by simp [norm_β₀]
    rw [hcn, mul_one]
    exact hβ_near
  have hδ_norm : ‖δ‖ ≤ (203 / 1000 : ℝ) * b := by
    have htri := norm_add_le (((b : ℂ) / 5) * β₀ ^ 3) w'
    have h1 : ‖((b : ℂ) / 5) * β₀ ^ 3‖ = b / 5 := by
      rw [norm_mul, norm_pow, norm_β₀, one_pow, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
    nlinarith only [htri, h1, hw'_norm, hb0, hb1]
  have hδ_small : ‖δ‖ ≤ (1 / 100 : ℝ) := by nlinarith only [hδ_norm, hb0, hb1]
  have hβ_fac : β = β₀ * (1 + δ) := by
    calc β = (β * starRingEnd ℂ β₀) * β₀ := by rw [mul_assoc, conj_mul_β₀, mul_one]
      _ = β₀ * (1 + δ) := by
          have hid : β * starRingEnd ℂ β₀ = 1 + δ := by
            calc β * starRingEnd ℂ β₀
                = (starRingEnd ℂ β₀ * β₀) +
                  ((b : ℂ) / 5) * β₀ ^ 3 * (starRingEnd ℂ β₀ * β₀) +
                  (β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)) * starRingEnd ℂ β₀ := by ring
              _ = 1 + δ := by rw [conj_mul_β₀]; dsimp [δ, w']; ring
          rw [hid]; ring
  have hβ10 : β ^ 10 = (1 + δ) ^ 10 := by
    rw [hβ_fac, mul_pow]
    have h010 : β₀ ^ 10 = 1 := by calc β₀ ^ 10 = (β₀ ^ 5) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [β₀_pow5]
      _ = 1 := by ring
    rw [h010, one_mul]
  have htail_id : (1 + δ) ^ 10 - (1 + 10 * δ) = δ ^ 2 * (45 + 120 * δ + 210 * δ ^ 2 +
      252 * δ ^ 3 + 210 * δ ^ 4 + 120 * δ ^ 5 + 45 * δ ^ 6 + 10 * δ ^ 7 + δ ^ 8) := by ring
  have hpoly_le : ‖45 + 120 * δ + 210 * δ ^ 2 + 252 * δ ^ 3 + 210 * δ ^ 4 +
      120 * δ ^ 5 + 45 * δ ^ 6 + 10 * δ ^ 7 + δ ^ 8‖ ≤ 47 := poly10_tail_le hδ_small
  have htail_norm : ‖(1 + δ) ^ 10 - (1 + 10 * δ)‖ ≤ 47 * ((203 / 1000 : ℝ) * b) ^ 2 := by
    rw [htail_id, norm_mul, norm_pow]
    have hδ2 : ‖δ‖ ^ 2 ≤ ((203 / 1000 : ℝ) * b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2
    exact (mul_le_mul hδ2 hpoly_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hid2 : β ^ 10 - (1 + 2 * (b : ℂ) * β₀ ^ 3) =
      ((1 + δ) ^ 10 - (1 + 10 * δ)) + 10 * w' := by
    rw [hβ10]; dsimp [δ]; ring
  rw [hid2]
  have h10w : ‖10 * w'‖ ≤ (3 / 5 : ℝ) * b ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith only [hw'_norm]
  have htri := (norm_add_le _ _).trans (add_le_add htail_norm h10w)
  nlinarith only [htri, sq_nonneg b]

lemma beta_inv3_approx {b : ℝ} (hb0 : 0 < b) (hb1 : b < 7 / 200)
    {β : ℂ} (hβ : β ^ 5 + (b : ℂ) * β ^ 3 + 1 = 0)
    (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2) :
    β⁻¹ ^ 3 = -(β ^ 2 + (b : ℂ)) ∧
    ‖β⁻¹ ^ 3 - (γ₀ - (3 / 5 : ℂ) * (b : ℂ))‖ ≤ (1 / 5 : ℝ) * b ^ 2 := by
  obtain ⟨hβ_lo, _, _, _⟩ := beta_modulus_bounds hb0 hb1 hβ_near
  have hβ_ne : β ≠ 0 := by
    intro h; rw [h, norm_zero] at hβ_lo; linarith only [hβ_lo, hb0]
  have hinv3 : β⁻¹ ^ 3 = -(β ^ 2 + (b : ℂ)) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hβ_ne)
    calc β ^ 3 * β⁻¹ ^ 3 = (β * β⁻¹) ^ 3 := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hβ_ne, one_pow]
      _ = -(β ^ 5 + (b : ℂ) * β ^ 3) := by
          have h := eq_neg_of_add_eq_zero_left hβ; rw [h]; ring
      _ = β ^ 3 * (-(β ^ 2 + (b : ℂ))) := by ring
  refine ⟨hinv3, ?_⟩
  rw [hinv3]
  set t : ℂ := ((b : ℂ) / 5) * β₀ ^ 4
  set z₀ : ℂ := β₀ + t
  set w : ℂ := β - z₀
  have ht_norm : ‖t‖ = b / 5 := by
    dsimp [t]; rw [norm_mul, norm_pow, norm_β₀, one_pow, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hb0.le, Complex.norm_ofNat]
  have hz₀_norm : ‖z₀‖ ≤ 101 / 100 := by
    refine (norm_add_le β₀ t).trans ?_
    rw [norm_β₀, ht_norm]
    linarith only [hb1]
  have hw_norm : ‖w‖ ≤ (3 / 50 : ℝ) * b ^ 2 := hβ_near
  have hid : -(β ^ 2 + (b : ℂ)) - (γ₀ - (3 / 5 : ℂ) * (b : ℂ)) =
      -(t ^ 2 + 2 * w * z₀ + w ^ 2) := by
    have h2t : 2 * β₀ * t = -(2 / 5 : ℂ) * (b : ℂ) := by
      dsimp [t]; calc 2 * β₀ * ((b : ℂ) / 5 * β₀ ^ 4)
          = (2 / 5 : ℂ) * (b : ℂ) * β₀ ^ 5 := by ring
        _ = -(2 / 5 : ℂ) * (b : ℂ) := by rw [β₀_pow5]; ring
    have hβ_eq : β = z₀ + w := by dsimp [w]; ring
    rw [hβ_eq]
    calc -((z₀ + w) ^ 2 + (b : ℂ)) - (γ₀ - (3 / 5 : ℂ) * (b : ℂ))
        = -(β₀ ^ 2 + γ₀) - (2 * β₀ * t + (2 / 5 : ℂ) * (b : ℂ)) -
          (t ^ 2 + 2 * w * z₀ + w ^ 2) := by dsimp [z₀]; ring
      _ = -(t ^ 2 + 2 * w * z₀ + w ^ 2) := by rw [β₀_sq, neg_add_cancel, h2t]; ring
  rw [hid, norm_neg]
  have n1 : ‖t ^ 2‖ = (b / 5) ^ 2 := by rw [norm_pow, ht_norm]
  have n2 : ‖2 * w * z₀‖ ≤ 2 * ((3 / 50 : ℝ) * b ^ 2) * (101 / 100) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw_norm (by norm_num)) hz₀_norm
      (norm_nonneg _) (by positivity)
  have n3 : ‖w ^ 2‖ ≤ ((3 / 50 : ℝ) * b ^ 2) ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  have hb2 : b ^ 2 ≤ 49 / 40000 := by nlinarith only [hb0, hb1]
  have htri := (norm_add_le (t ^ 2 + 2 * w * z₀) (w ^ 2)).trans (add_le_add (norm_add_le _ _) le_rfl)
  nlinarith only [htri, n1, n2, n3, hb0, hb1, hb2]


private lemma nat_sub_helpers (N M₀ : ℕ) (hNM₀ : N = M₀ + 5) (hN11 : 11 ≤ N) :
    (6 ≤ M₀) ∧ (N - 2 = M₀ + 3) ∧ (M₀ < N) ∧ (M₀ + 3 < N) ∧
    (M₀ + 1 = N - 4) ∧ (M₀ + 2 = N - 3) ∧ (M₀ + 4 = N - 1) ∧ (M₀ + 6 = N + 1) ∧
    (N - 1 < N) ∧ (N - 2 < N) ∧ (N - 3 < N) ∧ (N - 4 < N) ∧ (N - 5 < N) ∧
    (5 ≤ N + 1) ∧ (5 ≤ N + 2) ∧ (5 ≤ N + 3) ∧ (5 ≤ N + 4) ∧ (5 ≤ N + 5) ∧ (5 ≤ N + 6) ∧ (5 ≤ N + 8) ∧
    (N + 1 - 2 = N - 1) ∧ (N + 1 - 5 = N - 4) ∧
    (N + 2 - 2 = N) ∧ (N + 2 - 5 = N - 3) ∧
    (N + 3 - 2 = N + 1) ∧ (N + 3 - 5 = N - 2) ∧
    (N + 4 - 2 = N + 2) ∧ (N + 4 - 5 = N - 1) ∧
    (N + 5 - 2 = N + 3) ∧ (N + 5 - 5 = N) ∧
    (N + 6 - 2 = N + 4) ∧ (N + 6 - 5 = N + 1) ∧
    (N + 8 - 2 = N + 6) ∧ (N + 8 - 5 = N + 3) := by
  omega

private lemma low_b_u8_neg {b α : ℝ} {β γ : ℂ} {N M₀ : ℕ}
    (hb0 : 0 < b) (hb1 : b < 7 / 200) (hNM₀ : N = M₀ + 5)
    (hα_lo : -1 + b / 5 - (3 / 50 : ℝ) * b ^ 2 ≤ α) (hα_hi : α ≤ -1 + b / 5)
    (hα_le1 : |α| ≤ 1)
    (hβ : β ^ 5 + (b : ℂ) * β ^ 3 + 1 = 0)
    (hβ_near : ‖β - (β₀ + ((b : ℂ) / 5) * β₀ ^ 4)‖ ≤ (3 / 50 : ℝ) * b ^ 2)
    (hβ_lo : 1 + (159 / 1000 : ℝ) * b ≤ ‖β‖)
    (hγ_le1 : ‖γ‖ ≤ 1)
    (hγ_γ0 : ‖γ - γ₀‖ ≤ (203 / 1000 : ℝ) * b)
    (hu_M₀ : uSeq b M₀ = 0) (hu_M₀3 : uSeq b (M₀ + 3) = 0)
    (hu_cf : ∀ n, uSeq b n = 1 / (2 + b) + cReal b α * α ^ n +
      2 * (cComplex b β * β ^ n).re + 2 * (cComplex b γ * γ ^ n).re)
    (hAm0 : |cReal b α * α ^ M₀| ≤ (29 / 100 : ℝ) * b)
    (hCm0 : 2 * ‖cComplex b γ * γ ^ M₀‖ ≤ (11 / 100 : ℝ) * b) :
    uSeq b (N + 8) < 0 := by
  set B : ℂ := 2 * cComplex b β * β ^ M₀
  have hB_pow : ∀ k : ℕ, 2 * cComplex b β * β ^ (M₀ + k) = B * β ^ k := by
    intro k; dsimp [B]; rw [pow_add]; ring
  -- Now prove uSeq b (N + 8) < 0 via beta^10 = p + q * beta^{-3}!
  obtain ⟨hinv3, hinv3_approx⟩ := beta_inv3_approx hb0 hb1 hβ hβ_near
  have hβ10_approx := beta_pow10_approx hb0 hb1 hβ_near
  set inv3 : ℂ := β⁻¹ ^ 3
  have him_m3 : 58 / 100 < inv3.im ∧ inv3.im < 60 / 100 := by
    have h1 := (Complex.abs_im_le_norm (inv3 - (γ₀ - (3 / 5 : ℂ) * (b : ℂ)))).trans hinv3_approx
    have hrad : (1 / 5 : ℝ) * b ^ 2 ≤ 1 / 1000 := by nlinarith only [hb0, hb1]
    have h2 := abs_le.mp (h1.trans hrad)
    have h0 : (γ₀ - (3 / 5 : ℂ) * (b : ℂ)).im = sMinus / 4 := by
      simp [γ₀, Complex.ofReal_im]
    simp only [Complex.sub_im, h0] at h2
    constructor <;> linarith only [h2.1, h2.2, sMinus_bounds.1, sMinus_bounds.2]
  have hre_m3 : (1 + s5) / 4 - (3 / 5 : ℝ) * b - (1 / 5 : ℝ) * b ^ 2 ≤ inv3.re ∧
      inv3.re ≤ (1 + s5) / 4 - (3 / 5 : ℝ) * b + (1 / 5 : ℝ) * b ^ 2 := by
    have h1 := (Complex.abs_re_le_norm (inv3 - (γ₀ - (3 / 5 : ℂ) * (b : ℂ)))).trans hinv3_approx
    have h2 := abs_le.mp h1
    have h0 : (γ₀ - (3 / 5 : ℂ) * (b : ℂ)).re = (1 + s5) / 4 - (3 / 5 : ℝ) * b := by
      simp [γ₀]
    simp only [Complex.sub_re, h0] at h2
    constructor <;> linarith only [h2.1, h2.2]
  have him_10 : -(sMinus / 2) * b - (255 / 100 : ℝ) * b ^ 2 ≤ (β ^ 10).im ∧
      (β ^ 10).im ≤ -(sMinus / 2) * b + (255 / 100 : ℝ) * b ^ 2 := by
    have h1 := (Complex.abs_im_le_norm (β ^ 10 - (1 + 2 * (b : ℂ) * β₀ ^ 3))).trans hβ10_approx
    have h2 := abs_le.mp h1
    have h0 : (1 + 2 * (b : ℂ) * β₀ ^ 3).im = -(sMinus / 2) * b := by
      rw [β₀_cube]; simp [γ₀]; ring
    simp only [Complex.sub_im, h0] at h2
    constructor <;> linarith only [h2.1, h2.2]
  have hre_10 : 1 + (1 + s5) / 2 * b - (255 / 100 : ℝ) * b ^ 2 ≤ (β ^ 10).re ∧
      (β ^ 10).re ≤ 1 + (1 + s5) / 2 * b + (255 / 100 : ℝ) * b ^ 2 := by
    have h1 := (Complex.abs_re_le_norm (β ^ 10 - (1 + 2 * (b : ℂ) * β₀ ^ 3))).trans hβ10_approx
    have h2 := abs_le.mp h1
    have h0 : (1 + 2 * (b : ℂ) * β₀ ^ 3).re = 1 + (1 + s5) / 2 * b := by
      rw [β₀_cube]; simp [γ₀]; ring
    simp only [Complex.sub_re, h0] at h2
    constructor <;> linarith only [h2.1, h2.2]
  set qC : ℝ := (β ^ 10).im / inv3.im
  set pC : ℝ := (β ^ 10).re - qC * inv3.re
  have hβ10_lin : β ^ 10 = (pC : ℂ) + (qC : ℂ) * inv3 := by
    have him_ne : inv3.im ≠ 0 := (lt_trans (by norm_num) him_m3.1).ne'
    apply Complex.ext
    · simp [pC, qC]
    · simp [pC, qC]; field_simp
  have hqC_bd : -(22 / 10 : ℝ) * b ≤ qC ∧ qC ≤ -(18 / 10 : ℝ) * b := by
    have him_pos : 0 < inv3.im := lt_trans (by norm_num) him_m3.1
    have hhi_neg : -(sMinus / 2) * b + (255 / 100 : ℝ) * b ^ 2 ≤ -(108 / 100 : ℝ) * b := by
      have hsM := sMinus_bounds.1
      nlinarith only [hb0, hb1, hsM]
    have hlo_neg : -(127 / 100 : ℝ) * b ≤ -(sMinus / 2) * b - (255 / 100 : ℝ) * b ^ 2 := by
      have hsM := sMinus_bounds.2
      nlinarith only [hb0, hb1, hsM]
    constructor
    · rw [le_div_iff₀ him_pos]
      nlinarith only [him_m3.1, him_10.1, hlo_neg, hb0]
    · rw [div_le_iff₀ him_pos]
      nlinarith only [him_m3.2, him_10.2, hhi_neg, hb0]
  have hpC_bd : |pC - 1| ≤ (36 / 10 : ℝ) * b := by
    have hre_m3_abs : |inv3.re| ≤ 85 / 100 := by
      rw [abs_le]; constructor <;> nlinarith only [hre_m3.1, hre_m3.2, s5_bounds.1, s5_bounds.2, hb0, hb1]
    have hre10_diff : |(β ^ 10).re - 1| ≤ (172 / 100 : ℝ) * b := by
      rw [abs_le]; constructor <;> nlinarith only [hre_10.1, hre_10.2, s5_bounds.1, s5_bounds.2, hb0, hb1]
    have hq_abs : |qC| ≤ (22 / 10 : ℝ) * b := by
      rw [abs_le]; constructor <;> linarith only [hqC_bd.1, hqC_bd.2, hb0]
    have hqm : |qC * inv3.re| ≤ (22 / 10 : ℝ) * b * (85 / 100) := by
      rw [abs_mul]; exact mul_le_mul hq_abs hre_m3_abs (abs_nonneg _) (by positivity)
    have hid : pC - 1 = ((β ^ 10).re - 1) - qC * inv3.re := by simp [pC]; ring
    rw [hid]
    have htri := (abs_sub _ _).trans (add_le_add hre10_diff hqm)
    linarith only [htri, hb0]
  have h_1mpq : 1 - pC - qC ≤ -(105 / 100 : ℝ) * b := by
    have hid : 1 - pC - qC = (1 - (β ^ 10).re) + (-qC) * (1 - inv3.re) := by
      dsimp [pC]; ring
    have h1 : 1 - (β ^ 10).re ≤ -(1 + s5) / 2 * b + (255 / 100 : ℝ) * b ^ 2 := by
      linarith only [hre_10.1]
    have h2 : 0 ≤ -qC ∧ -qC ≤ (22 / 10 : ℝ) * b := ⟨by linarith only [hqC_bd.2, hb0], by linarith only [hqC_bd.1]⟩
    have h3 : 0 ≤ 1 - inv3.re ∧ 1 - inv3.re ≤ (3 - s5) / 4 + (3 / 5 : ℝ) * b + (1 / 5 : ℝ) * b ^ 2 := by
      constructor
      · nlinarith only [hre_m3.2, s5_bounds.2, hb0, hb1]
      · linarith only [hre_m3.1]
    have h4 : (-qC) * (1 - inv3.re) ≤ (22 / 10 : ℝ) * b * ((3 - s5) / 4 + (3 / 5 : ℝ) * b + (1 / 5 : ℝ) * b ^ 2) :=
      mul_le_mul h2.2 h3.2 h3.1 (by positivity)
    have hs5 := s5_bounds.1
    have hb2b : b ^ 2 ≤ (7 / 200 : ℝ) * b := by nlinarith only [hb0, hb1]
    have hb3b : b ^ 3 ≤ (49 / 40000 : ℝ) * b := by nlinarith only [hb0, hb1, hb2b]
    rw [hid]
    nlinarith only [h1, h4, hs5, hb0, hb2b, hb3b]
  have hB_cancel : (B * β ^ 13).re - pC * (B * β ^ 3).re - qC * B.re = 0 := by
    have hβ_ne : β ≠ 0 := by intro h; rw [h, norm_zero] at hβ_lo; linarith only [hβ_lo, hb0]
    have hinv_cancel : inv3 * β ^ 3 = 1 := by
      dsimp [inv3]; calc β⁻¹ ^ 3 * β ^ 3 = (β⁻¹ * β) ^ 3 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hβ_ne, one_pow]
    have halg : B * β ^ 13 - (pC : ℂ) * (B * β ^ 3) - (qC : ℂ) * B = 0 := by
      calc B * β ^ 13 - (pC : ℂ) * (B * β ^ 3) - (qC : ℂ) * B
          = B * β ^ 3 * (β ^ 10 - (pC : ℂ) - (qC : ℂ) * inv3) + (qC : ℂ) * B * (inv3 * β ^ 3 - 1) := by ring
        _ = 0 := by rw [hβ10_lin, hinv_cancel]; ring
    have hre0 := congrArg Complex.re halg
    simpa [Complex.sub_re, Complex.mul_re] using hre0
  have hu8_eq : uSeq b (N + 8) = (1 - pC - qC) / (2 + b) +
      cReal b α * α ^ M₀ * (α ^ 13 - pC * α ^ 3 - qC) +
      2 * (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ))).re := by
    have hM13 : N + 8 = M₀ + 13 := by rw [hNM₀, Nat.add_assoc]
    rw [hM13]
    have h8 := hu_cf (M₀ + 13)
    have h3 := hu_cf (M₀ + 3)
    have h0 := hu_cf M₀
    have hsum : uSeq b (M₀ + 13) = uSeq b (M₀ + 13) - pC * uSeq b (M₀ + 3) - qC * uSeq b M₀ := by
      rw [hu_M₀, hu_M₀3]; ring
    have hB13 : 2 * (cComplex b β * β ^ (M₀ + 13)).re = (B * β ^ 13).re := by
      have : 2 * (cComplex b β * β ^ (M₀ + 13)) = B * β ^ 13 := by rw [← hB_pow 13]; ring
      simpa using congrArg Complex.re this
    have hB3 : 2 * (cComplex b β * β ^ (M₀ + 3)).re = (B * β ^ 3).re := by
      have : 2 * (cComplex b β * β ^ (M₀ + 3)) = B * β ^ 3 := by rw [← hB_pow 3]; ring
      simpa using congrArg Complex.re this
    have hB0' : 2 * (cComplex b β * β ^ M₀).re = B.re := by
      have : 2 * (cComplex b β * β ^ M₀) = B := by dsimp [B]; ring
      simpa using congrArg Complex.re this
    have hA_fac : cReal b α * α ^ (M₀ + 13) - pC * (cReal b α * α ^ (M₀ + 3)) - qC * (cReal b α * α ^ M₀) =
        cReal b α * α ^ M₀ * (α ^ 13 - pC * α ^ 3 - qC) := by
      rw [show M₀ + 13 = M₀ + 13 from rfl, pow_add α M₀ 13, pow_add α M₀ 3]; ring
    have hC_fac : 2 * (cComplex b γ * γ ^ (M₀ + 13)).re - pC * (2 * (cComplex b γ * γ ^ (M₀ + 3)).re) -
        qC * (2 * (cComplex b γ * γ ^ M₀).re) =
        2 * (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ))).re := by
      have hc : 2 * (cComplex b γ * γ ^ (M₀ + 13)) - (pC : ℂ) * (2 * (cComplex b γ * γ ^ (M₀ + 3))) -
          (qC : ℂ) * (2 * (cComplex b γ * γ ^ M₀)) =
          2 * (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ))) := by
        rw [pow_add γ M₀ 13, pow_add γ M₀ 3]; ring
      have := congrArg Complex.re hc
      simpa [Complex.sub_re, Complex.mul_re] using this
    rw [hsum, h8, h3, h0, hB13, hB3, hB0']
    have h_const : 1 / (2 + b) - pC * (1 / (2 + b)) - qC * (1 / (2 + b)) =
        (1 - pC - qC) / (2 + b) := by ring
    linarith only [h_const, hB_cancel, hA_fac, hC_fac]
  have hmain8 : (1 - pC - qC) / (2 + b) ≤ -(51 / 100 : ℝ) * b := by
    rw [div_le_iff₀ (by linarith only [hb0])]
    nlinarith only [h_1mpq, hb0, hb1]
  have hA_err8 : cReal b α * α ^ M₀ * (α ^ 13 - pC * α ^ 3 - qC) ≤ (9 / 100 : ℝ) * b := by
    have hα10 : |α ^ 10 - 1| ≤ 2 * b := by
      have hid : (α : ℂ) ^ 10 - (-1 : ℂ) ^ 10 = ((α ^ 10 - 1 : ℝ) : ℂ) := by push_cast; ring
      have h1 := norm_pow_sub_pow_le_all (α : ℂ) (-1 : ℂ) le_rfl (by simpa using hα_le1) (by norm_num) 10
      rw [hid, Complex.norm_real, Real.norm_eq_abs] at h1
      simp only [one_pow, mul_one, Nat.cast_ofNat] at h1
      have hdiff : ‖(α : ℂ) - (-1 : ℂ)‖ ≤ b / 5 := by
        have : (α : ℂ) - (-1 : ℂ) = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_le]; constructor <;> nlinarith only [hα_lo, hα_hi, hb0, hb1]
      linarith only [h1, hdiff]
    have hfac : |α ^ 13 - pC * α ^ 3 - qC| ≤ (78 / 10 : ℝ) * b := by
      have hid : α ^ 13 - pC * α ^ 3 - qC = α ^ 3 * (α ^ 10 - 1) + (1 - pC) * α ^ 3 - qC := by ring
      rw [hid]
      have ha3 : |α ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hα_le1
      have t1 : |α ^ 3 * (α ^ 10 - 1)| ≤ 2 * b := by
        rw [abs_mul]; exact (mul_le_mul ha3 hα10 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have t2 : |(1 - pC) * α ^ 3| ≤ (36 / 10 : ℝ) * b := by
        have h1p : |1 - pC| ≤ (36 / 10 : ℝ) * b := by rw [abs_sub_comm]; exact hpC_bd
        rw [abs_mul]; exact (mul_le_mul h1p ha3 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have t3 : |qC| ≤ (22 / 10 : ℝ) * b := by rw [abs_le]; constructor <;> linarith only [hqC_bd.1, hqC_bd.2, hb0]
      exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)).trans_eq (by ring)
    have hle : |cReal b α * α ^ M₀ * (α ^ 13 - pC * α ^ 3 - qC)| ≤ ((29 / 100 : ℝ) * b) * ((78 / 10 : ℝ) * b) := by
      rw [abs_mul]; exact mul_le_mul hAm0 hfac (abs_nonneg _) (by positivity)
    have hbnd : ((29 / 100 : ℝ) * b) * ((78 / 10 : ℝ) * b) ≤ (9 / 100 : ℝ) * b := by
      nlinarith only [hb0, hb1]
    exact (le_abs_self _).trans (hle.trans hbnd)
  have hC_err8 : 2 * (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ))).re ≤ (4 / 100 : ℝ) * b := by
    have hγ10 : ‖γ ^ 10 - 1‖ ≤ (22 / 10 : ℝ) * b := by
      have h010 : γ₀ ^ 10 = 1 := by calc γ₀ ^ 10 = (γ₀ ^ 5) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [γ₀_pow5]
        _ = 1 := by ring
      rw [← h010]
      have h1 := norm_pow_sub_pow_le_all γ γ₀ (by norm_num : (1 : ℝ) ≤ 1006 / 1000)
        (hγ_le1.trans (by norm_num)) (norm_γ₀.le.trans (by norm_num)) 10
      have h2 := mul_le_mul_of_nonneg_left hγ_γ0 (by positivity : 0 ≤ (10 : ℝ) * (1006 / 1000 : ℝ) ^ 10)
      nlinarith only [h1, h2, hb0]
    have hfac : ‖γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ)‖ ≤ (8 : ℝ) * b := by
      have hid : γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ) =
          γ ^ 3 * (γ ^ 10 - 1) + (1 - (pC : ℂ)) * γ ^ 3 - (qC : ℂ) := by ring
      rw [hid]
      have hg3 : ‖γ ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hγ_le1
      have t1 : ‖γ ^ 3 * (γ ^ 10 - 1)‖ ≤ (22 / 10 : ℝ) * b := by
        rw [norm_mul]; exact (mul_le_mul hg3 hγ10 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have t2 : ‖(1 - (pC : ℂ)) * γ ^ 3‖ ≤ (36 / 10 : ℝ) * b := by
        rw [norm_mul]
        have hp : ‖1 - (pC : ℂ)‖ ≤ (36 / 10 : ℝ) * b := by
          have : 1 - (pC : ℂ) = ((1 - pC : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hpC_bd
        exact (mul_le_mul hp hg3 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have t3 : ‖(qC : ℂ)‖ ≤ (22 / 10 : ℝ) * b := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [hqC_bd.1, hqC_bd.2, hb0]
      exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)).trans_eq (by ring)
    have hle : 2 * (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ))).re ≤
        2 * ‖cComplex b γ * γ ^ M₀‖ * ‖γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ)‖ := by
      have h1 := Complex.re_le_norm (cComplex b γ * γ ^ M₀ * (γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ)))
      rw [norm_mul] at h1
      linarith only [h1]
    have hle2 : 2 * ‖cComplex b γ * γ ^ M₀‖ * ‖γ ^ 13 - (pC : ℂ) * γ ^ 3 - (qC : ℂ)‖ ≤
        ((11 / 100 : ℝ) * b) * ((8 : ℝ) * b) :=
      mul_le_mul hCm0 hfac (norm_nonneg _) (by positivity)
    nlinarith only [hle, hle2, hb0, hb1]
  have hu8_neg : uSeq b (N + 8) < 0 := by linarith only [hu8_eq, hmain8, hA_err8, hC_err8, hb0]
  exact hu8_neg

lemma low_b_false {b : ℝ} {q rc : ℕ → ℝ}
    (hb0 : 0 < b) (hb1 : b < 7 / 200)
    (hq0 : q 0 = 1) (hq1 : q 1 = 0) (hq2 : q 2 = 1 - b) (hq3 : q 3 = 0)
    (hq4 : q 4 = 1 - b + b * b) (hq5 : q 5 = 0) (hr5 : rc 5 = 1)
    (hq6 : q 6 = 1 - b + b * b - b * b * b) (hr6 : rc 6 = 1)
    (hq7 : q 7 = b) (hr7 : rc 7 = 1)
    (hqnn : ∀ n, 0 ≤ q n)
    (hrc : ∀ n, rc n = 0 ∨ rc n = 1)
    (hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5))
    (hrc_tail : ∃ n, 5 ≤ n ∧ rc n = 0) : False := by
  classical
  have hb_lt1 : b < 1 := by linarith only [hb1]
  have hr8_gt : 0 < rc 8 := by
    have h := hrel 8 (by norm_num)
    simp only [show 8 - 2 = 6 by omega, show 8 - 5 = 3 by omega, hq6, hq3, add_zero] at h
    have hp1 : 0 < 1 - b + b * b - b * b * b := by
      have hsub : 0 < 1 - b := by linarith only [hb_lt1]
      have hmul : 0 < b * b * (1 - b) := mul_pos (mul_pos hb0 hb0) hsub
      linarith only [hsub, hmul]
    have hbp : 0 < b * (1 - b + b * b - b * b * b) := mul_pos hb0 hp1
    linarith only [h, hqnn 8, hbp]
  have hr8 : rc 8 = 1 := (hrc 8).resolve_left hr8_gt.ne'
  have hq8 : q 8 = 1 - b + b * b - b * b * b + b * b * b * b := by
    have h := hrel 8 (by norm_num)
    simp only [show 8 - 2 = 6 by omega, show 8 - 5 = 3 by omega, hq6, hq3, add_zero, hr8] at h
    linarith only [h]
  have hr9_gt : 0 < rc 9 := by
    have h := hrel 9 (by norm_num)
    simp only [show 9 - 2 = 7 by omega, show 9 - 5 = 4 by omega, hq7, hq4] at h
    nlinarith only [h, hqnn 9, hb0, hb1]
  have hr9 : rc 9 = 1 := (hrc 9).resolve_left hr9_gt.ne'
  have hr10_gt : 0 < rc 10 := by
    have h := hrel 10 (by norm_num)
    simp only [show 10 - 2 = 8 by omega, show 10 - 5 = 5 by omega, hq8, hq5, add_zero] at h
    have hp1 : 0 < 1 - b + b * b - b * b * b + b * b * b * b := by
      have hsub : 0 < 1 - b := by linarith only [hb_lt1]
      have hmul : 0 < b * b * (1 - b) := mul_pos (mul_pos hb0 hb0) hsub
      have h4 : 0 < b * b * b * b := by positivity
      linarith only [hsub, hmul, h4]
    have hbp : 0 < b * (1 - b + b * b - b * b * b + b * b * b * b) := mul_pos hb0 hp1
    linarith only [h, hqnn 10, hbp]
  have hr10 : rc 10 = 1 := (hrc 10).resolve_left hr10_gt.ne'
  have hr_init : ∀ n, 5 ≤ n → n ≤ 10 → rc n = 1 := by
    intro n hn5 hn10
    interval_cases n <;> assumption
  let N := Nat.find hrc_tail
  have hN_spec := Nat.find_spec hrc_tail
  have hN5 : 5 ≤ N := hN_spec.1
  have hrcN : rc N = 0 := hN_spec.2
  have hN_min : ∀ n, 5 ≤ n → n < N → rc n = 1 := by
    intro n hn5 hnN
    exact (hrc n).resolve_left (fun h0 => Nat.find_min hrc_tail hnN ⟨hn5, h0⟩)
  have hN11 : 11 ≤ N := by
    by_contra hlt
    have hle : N ≤ 10 := by omega
    have hrN1 := hr_init N hN5 hle
    linarith only [hrcN, hrN1]
  have hq_eq_u : ∀ n, n < N → q n = uSeq b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnN
      rcases lt_or_ge n 5 with hn5 | hn5
      · interval_cases n
        · simp [hq0, uSeq]
        · simp [hq1, uSeq]
        · simp [hq2, uSeq]
        · simp [hq3, uSeq]
        · simp [hq4, uSeq]; ring
      · have hrn : rc n = 1 := hN_min n hn5 hnN
        have hreln := hrel n hn5
        rw [hrn] at hreln
        rw [uSeq_rec b n hn5, ← ih (n - 2) (by omega) (by omega), ← ih (n - 5) (by omega) (by omega)]
        linarith only [hreln]
  suffices h_core : ∀ (N M₀ : ℕ), N = M₀ + 5 → 11 ≤ N → rc N = 0 →
      (∀ n, n < N → q n = uSeq b n) → False from
    h_core N (N - 5) (by omega) hN11 hrcN hq_eq_u
  clear hN5 hrcN hN_min hN11 hq_eq_u hN_spec N
  intro N M₀ hNM₀ hN11 hrcN hq_eq_u
  have hN5 : 5 ≤ N := by omega
  have hN_zeros : q N = 0 ∧ q (N - 2) = 0 ∧ q (N - 5) = 0 := by
    have h := hrel N hN5
    rw [hrcN] at h
    have hqn := hqnn N
    have hq2' := hqnn (N - 2)
    have hq5' := hqnn (N - 5)
    have hbq2 : 0 ≤ b * q (N - 2) := mul_nonneg hb0.le hq2'
    have hq_N : q N = 0 := by linarith only [h, hqn, hbq2, hq5']
    have hq_5 : q (N - 5) = 0 := by linarith only [h, hqn, hbq2, hq5']
    have hbq_0 : b * q (N - 2) = 0 := by linarith only [h, hqn, hbq2, hq5']
    have hq_2 : q (N - 2) = 0 := (mul_eq_zero.mp hbq_0).resolve_left hb0.ne'
    exact ⟨hq_N, hq_2, hq_5⟩
  obtain ⟨hM₀_6, hN_2, hM0_lt, hM3_lt, hM1_eq, hM2_eq, hM4_eq, hM6_eq,
      hN_lt1, hN_lt2, hN_lt3, hN_lt4, hN_lt5,
      h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_8,
      hN12, hN15, hN22, hN25, hN32, hN35, hN42, hN45, hN52, hN55, hN62, hN65, hN82, hN85⟩ :=
    nat_sub_helpers N M₀ hNM₀ hN11
  have hu_M₀ : uSeq b M₀ = 0 := by
    rw [← hq_eq_u M₀ hM0_lt, show M₀ = N - 5 from by rw [hNM₀, Nat.add_sub_cancel], hN_zeros.2.2]
  have hu_M₀3 : uSeq b (M₀ + 3) = 0 := by
    rw [← hq_eq_u (M₀ + 3) hM3_lt, ← hN_2, hN_zeros.2.1]
  obtain ⟨α, hα, hα_lo, hα_hi⟩ := exists_alpha hb0 hb1
  obtain ⟨β, hβ, hβ_near⟩ := exists_root_near hb0 hb1 β₀_pow5 norm_β₀
  obtain ⟨γ, hγ, hγ_near⟩ := exists_root_near hb0 hb1 γ₀_pow5 norm_γ₀
  have hu_cf := uSeq_closed_form hb0 hb1 hα hα_lo hα_hi hβ hβ_near hγ hγ_near
  obtain ⟨hβ_lo, hβ_hi, hβ_num, hβ_β0⟩ := beta_modulus_bounds hb0 hb1 hβ_near
  obtain ⟨hγ_hi, hγ_le1, hγ_lo, hγ_γ0⟩ := gamma_modulus_bounds hb0 hb1 hγ_near
  obtain ⟨hα_neg, hα_le1, hαβ, hγβ⟩ := root_product_bounds hb0 hb1 hα_lo hα_hi hβ_hi hγ_hi
  obtain ⟨hcα_nn, hcα_hi⟩ := cReal_bounds hb0 hb1 hα_lo hα_hi
  obtain ⟨hcβ_hi, hcγ_hi⟩ := cComplex_bounds hb0 hb1 hβ_near hγ_near
  have hβ_ge1 : 1 ≤ ‖β‖ := by linarith only [hβ_lo, hb0]
  have hβ_pow_ge : (186 / 100 : ℝ) ≤ b * ‖β‖ ^ M₀ := by
    have hm_exists : ∃ m : ℕ, m ≤ M₀ + 3 ∧ uSeq b m = 0 ∧ 0 ≤ α ^ m := by
      by_cases he : M₀ % 2 = 0
      · refine ⟨M₀, Nat.le_add_right M₀ 3, hu_M₀, ?_⟩
        rw [show M₀ = 2 * (M₀ / 2) from by have := Nat.div_add_mod M₀ 2; linarith only [this, he], pow_mul]
        exact pow_nonneg (sq_nonneg α) _
      · refine ⟨M₀ + 3, le_rfl, hu_M₀3, ?_⟩
        have he3 : (M₀ + 3) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one M₀ with h0 | h1
          · exact absurd h0 he
          · rw [Nat.add_mod, h1]
        rw [show M₀ + 3 = 2 * ((M₀ + 3) / 2) from by
          have := Nat.div_add_mod (M₀ + 3) 2; linarith only [this, he3], pow_mul]
        exact pow_nonneg (sq_nonneg α) _
    obtain ⟨m, hm_le, hum, hα_pow_nn⟩ := hm_exists
    have hmain : (49 / 100 : ℝ) ≤ 1 / (2 + b) + cReal b α * α ^ m := by
      have h1 : (49 / 100 : ℝ) ≤ 1 / (2 + b) := by
        rw [le_div_iff₀ (by linarith only [hb0])]
        linarith only [hb1]
      have h2 : 0 ≤ cReal b α * α ^ m := mul_nonneg hcα_nn hα_pow_nn
      linarith only [h1, h2]
    have hcf_m := hu_cf m
    rw [hum] at hcf_m
    have hre_bd : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
    have hb_bd : -(2 * (cComplex b β * β ^ m).re) ≤ 2 * ‖cComplex b β‖ * ‖β‖ ^ m := by
      have h1 := hre_bd (-(cComplex b β * β ^ m))
      rw [Complex.neg_re, norm_neg, norm_mul, norm_pow] at h1
      linarith only [h1]
    have hg_bd : -(2 * (cComplex b γ * γ ^ m).re) ≤ 2 * ‖cComplex b γ‖ * ‖γ‖ ^ m := by
      have h1 := hre_bd (-(cComplex b γ * γ ^ m))
      rw [Complex.neg_re, norm_neg, norm_mul, norm_pow] at h1
      linarith only [h1]
    have hβ_mono : ‖β‖ ^ m ≤ ‖β‖ ^ (M₀ + 3) := pow_le_pow_right₀ hβ_ge1 hm_le
    have hγ_mono : ‖γ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hγ_le1
    have htβ : 2 * ‖cComplex b β‖ * ‖β‖ ^ m ≤ (1 / 4 : ℝ) * b * ‖β‖ ^ (M₀ + 3) := by
      calc 2 * ‖cComplex b β‖ * ‖β‖ ^ m
          ≤ ((1 / 4 : ℝ) * b) * ‖β‖ ^ m := mul_le_mul_of_nonneg_right hcβ_hi (pow_nonneg (norm_nonneg _) _)
        _ ≤ ((1 / 4 : ℝ) * b) * ‖β‖ ^ (M₀ + 3) := mul_le_mul_of_nonneg_left hβ_mono (by positivity)
    have htγ : 2 * ‖cComplex b γ‖ * ‖γ‖ ^ m ≤ (7 / 500 : ℝ) := by
      have h1 : 2 * ‖cComplex b γ‖ * ‖γ‖ ^ m ≤ 2 * ‖cComplex b γ‖ * 1 :=
        mul_le_mul_of_nonneg_left hγ_mono (by positivity)
      linarith only [h1, hcγ_hi, hb1]
    have hstep1 : (476 / 1000 : ℝ) ≤ (1 / 4 : ℝ) * b * ‖β‖ ^ (M₀ + 3) := by
      linarith only [hmain, hcf_m, hb_bd, hg_bd, htβ, htγ]
    have hβ3 : ‖β‖ ^ 3 ≤ (1019 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hβ_num 3
      linarith only [h1]
    have hpow3 : ‖β‖ ^ (M₀ + 3) = ‖β‖ ^ M₀ * ‖β‖ ^ 3 := pow_add ‖β‖ M₀ 3
    rw [hpow3] at hstep1
    have hstep2 : (1904 / 1000 : ℝ) ≤ (b * ‖β‖ ^ M₀) * (1019 / 1000 : ℝ) := by
      have hbM0 : 0 ≤ b * ‖β‖ ^ M₀ := by positivity
      have hle := mul_le_mul_of_nonneg_left hβ3 hbM0
      linarith only [hstep1, hle]
    linarith only [hstep2]
  have hα_M₀ : |α| ^ M₀ ≤ (54 / 100 : ℝ) * b := by
    have hprod : (|α| * ‖β‖) ^ M₀ ≤ 1 := pow_le_one₀ (by positivity) hαβ
    rw [mul_pow] at hprod
    have hle : (186 / 100 : ℝ) * |α| ^ M₀ ≤ (b * ‖β‖ ^ M₀) * |α| ^ M₀ :=
      mul_le_mul_of_nonneg_right hβ_pow_ge (pow_nonneg (abs_nonneg _) _)
    have hle2 : (b * ‖β‖ ^ M₀) * |α| ^ M₀ = b * (|α| ^ M₀ * ‖β‖ ^ M₀) := by ring
    have hle3 : b * (|α| ^ M₀ * ‖β‖ ^ M₀) ≤ b * 1 := mul_le_mul_of_nonneg_left hprod hb0.le
    linarith only [hle, hle2, hle3, hb0]
  have hγ_M₀ : ‖γ‖ ^ M₀ ≤ (27 / 100 : ℝ) := by
    have hprod : (‖γ‖ ^ 3 * ‖β‖) ^ M₀ ≤ 1 := pow_le_one₀ (by positivity) hγβ
    rw [mul_pow, ← pow_mul, mul_comm 3 M₀, pow_mul] at hprod
    have hle : (186 / 100 : ℝ) * (‖γ‖ ^ M₀) ^ 3 ≤ (b * ‖β‖ ^ M₀) * (‖γ‖ ^ M₀) ^ 3 :=
      mul_le_mul_of_nonneg_right hβ_pow_ge (pow_nonneg (pow_nonneg (norm_nonneg _) _) 3)
    have hle2 : (b * ‖β‖ ^ M₀) * (‖γ‖ ^ M₀) ^ 3 = b * ((‖γ‖ ^ M₀) ^ 3 * ‖β‖ ^ M₀) := by ring
    have hle3 : b * ((‖γ‖ ^ M₀) ^ 3 * ‖β‖ ^ M₀) ≤ 7 / 200 := by
      have := mul_le_mul_of_nonneg_left hprod hb0.le
      linarith only [this, hb1]
    have hcube : (‖γ‖ ^ M₀) ^ 3 ≤ (27 / 100 : ℝ) ^ 3 := by linarith only [hle, hle2, hle3]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (norm_nonneg _) _) (by norm_num) (by norm_num : 3 ≠ 0)).mp hcube
  have hAC_bd : ∀ n, M₀ ≤ n →
      |cReal b α * α ^ n| ≤ (29 / 100 : ℝ) * b ∧
      2 * ‖cComplex b γ * γ ^ n‖ ≤ (11 / 100 : ℝ) * b ∧
      |cReal b α * α ^ n + 2 * (cComplex b γ * γ ^ n).re| ≤ (2 / 5 : ℝ) * b := by
    intro n hn
    have hα_n : |α| ^ n ≤ |α| ^ M₀ := pow_le_pow_of_le_one (abs_nonneg _) hα_le1 hn
    have hA : |cReal b α * α ^ n| ≤ (29 / 100 : ℝ) * b := by
      rw [abs_mul, abs_of_nonneg hcα_nn, abs_pow]
      have h1 : cReal b α * |α| ^ n ≤ (53 / 100 : ℝ) * ((54 / 100 : ℝ) * b) :=
        mul_le_mul hcα_hi (hα_n.trans hα_M₀) (pow_nonneg (abs_nonneg _) _) (by norm_num)
      linarith only [h1, hb0]
    have hγ_n : ‖γ‖ ^ n ≤ ‖γ‖ ^ M₀ := pow_le_pow_of_le_one (norm_nonneg _) hγ_le1 hn
    have hC : 2 * ‖cComplex b γ * γ ^ n‖ ≤ (11 / 100 : ℝ) * b := by
      rw [norm_mul, norm_pow]
      have h1 : 2 * (‖cComplex b γ‖ * ‖γ‖ ^ n) = (2 * ‖cComplex b γ‖) * ‖γ‖ ^ n := by ring
      rw [h1]
      have h2 := mul_le_mul hcγ_hi (hγ_n.trans hγ_M₀) (pow_nonneg (norm_nonneg _) _) (by positivity)
      linarith only [h2, hb0]
    have hCre : |2 * (cComplex b γ * γ ^ n).re| ≤ 2 * ‖cComplex b γ * γ ^ n‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    have hsum : |cReal b α * α ^ n + 2 * (cComplex b γ * γ ^ n).re| ≤ (2 / 5 : ℝ) * b := by
      have htri := (abs_add_le _ _).trans (add_le_add hA (hCre.trans hC))
      linarith only [htri]
    exact ⟨hA, hC, hsum⟩
  set B : ℂ := 2 * cComplex b β * β ^ M₀
  have hB_pow : ∀ k : ℕ, 2 * cComplex b β * β ^ (M₀ + k) = B * β ^ k := by
    intro k; dsimp [B]; rw [pow_add]; ring
  have hB_re : |B.re - (-1 / 2 : ℝ)| ≤ (65 / 100 : ℝ) * b := by
    have h0 := hu_cf M₀
    rw [hu_M₀] at h0
    have h2m : 2 * (cComplex b β * β ^ M₀).re = B.re := by
      have : (2 : ℂ) * (cComplex b β * β ^ M₀) = B := by dsimp [B]; ring
      have hre := congrArg Complex.re this
      simpa using hre
    have hhalf : |1 / (2 + b) - (1 / 2 : ℝ)| ≤ b / 4 := by
      have hid : 1 / (2 + b) - (1 / 2 : ℝ) = -b / (2 * (2 + b)) := by
        have hne : 2 + b ≠ 0 := by linarith only [hb0]
        field_simp; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg hb0.le, abs_of_nonneg (by linarith only [hb0])]
      rw [div_le_div_iff₀ (by linarith only [hb0]) (by norm_num)]
      nlinarith only [hb0]
    have hAC := (hAC_bd M₀ le_rfl).2.2
    have hid : B.re - (-1 / 2 : ℝ) = -(1 / (2 + b) - 1 / 2) - (cReal b α * α ^ M₀ + 2 * (cComplex b γ * γ ^ M₀).re) := by
      linarith only [h0, h2m]
    rw [hid]
    have h1 : |-(1 / (2 + b) - (1 / 2 : ℝ))| ≤ b / 4 := by rw [abs_neg]; exact hhalf
    have htri := (abs_sub _ _).trans (add_le_add h1 hAC)
    linarith only [htri]
  have hB3_re : |(B * β ^ 3).re - (-1 / 2 : ℝ)| ≤ (65 / 100 : ℝ) * b := by
    have h3 := hu_cf (M₀ + 3)
    rw [hu_M₀3] at h3
    have hhalf : |1 / (2 + b) - (1 / 2 : ℝ)| ≤ b / 4 := by
      have hid : 1 / (2 + b) - (1 / 2 : ℝ) = -b / (2 * (2 + b)) := by
        have hne : 2 + b ≠ 0 := by linarith only [hb0]
        field_simp; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg hb0.le, abs_of_nonneg (by linarith only [hb0])]
      rw [div_le_div_iff₀ (by linarith only [hb0]) (by norm_num)]
      nlinarith only [hb0]
    have hAC := (hAC_bd (M₀ + 3) (Nat.le_add_right M₀ 3)).2.2
    have hid : (B * β ^ 3).re - (-1 / 2 : ℝ) =
        -(1 / (2 + b) - 1 / 2) - (cReal b α * α ^ (M₀ + 3) + 2 * (cComplex b γ * γ ^ (M₀ + 3)).re) := by
      have h2m : 2 * (cComplex b β * β ^ (M₀ + 3)).re = (B * β ^ 3).re := by
        have : (2 : ℂ) * (cComplex b β * β ^ (M₀ + 3)) = B * β ^ 3 := by
          rw [← hB_pow 3]; ring
        simpa using congrArg Complex.re this
      linarith only [h3, h2m]
    rw [hid]
    have h1 : |-(1 / (2 + b) - (1 / 2 : ℝ))| ≤ b / 4 := by rw [abs_neg]; exact hhalf
    have htri := (abs_sub _ _).trans (add_le_add h1 hAC)
    linarith only [htri]
  have hβ3_diff : ‖β ^ 3 - β₀ ^ 3‖ ≤ (621 / 1000 : ℝ) * b := by
    have h1 := norm_pow_sub_pow_le_all β β₀ (by norm_num : (1 : ℝ) ≤ 1006 / 1000) hβ_num
      (norm_β₀.le.trans (by norm_num)) 3
    have h2 : (3 : ℝ) * (1006 / 1000 : ℝ) ^ 3 * ‖β - β₀‖ ≤ (621 / 1000 : ℝ) * b := by
      have := mul_le_mul_of_nonneg_left hβ_β0 (by positivity : 0 ≤ (3 : ℝ) * (1006 / 1000 : ℝ) ^ 3)
      nlinarith only [this, hb0]
    exact h1.trans h2
  have hβ3_diff_num : ‖β ^ 3 - β₀ ^ 3‖ ≤ 22 / 1000 := by nlinarith only [hβ3_diff, hb0, hb1]
  have hB0_re : B₀.re = -1 / 2 := rfl
  have hB0_3_re : (B₀ * β₀ ^ 3).re = -1 / 2 := by
    rw [β₀_cube]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, B₀, γ₀]
    have hsP : sPlus ≠ 0 := (lt_trans (by norm_num) sPlus_bounds.1).ne'
    have hs5_ne : 5 + s5 ≠ 0 := by linarith only [s5_bounds.1]
    have h10_ne : 10 + 2 * s5 ≠ 0 := by linarith only [s5_bounds.1]
    have hid : (-1 / 2 : ℝ) * ((1 + s5) / 4) - (1 - s5) / (2 * sPlus) * (-(sMinus / 4)) =
        (-1 / 2) * ((1 + s5) / 4) + (1 - s5) * (sPlus * sMinus) / (8 * sPlus ^ 2) := by
      field_simp; ring
    rw [hid, sPlus_mul_sMinus, sPlus_sq]
    have s5_cu : s5 ^ 3 = 5 * s5 := by
      calc s5 ^ 3 = s5 ^ 2 * s5 := by ring
        _ = 5 * s5 := by rw [s5_sq]
    have h1 : (1 - s5) * (4 * s5) / (8 * (10 + 2 * s5)) = (s5 - 5) / (4 * (5 + s5)) := by
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) h10_ne) (mul_ne_zero (by norm_num) hs5_ne)]
      ring_nf; rw [s5_sq, s5_cu]; ring
    rw [h1]
    calc (-1 / 2 : ℝ) * ((1 + s5) / 4) + (s5 - 5) / (4 * (5 + s5))
        = ((-1 - s5) * (5 + s5) + 2 * (s5 - 5)) / (8 * (5 + s5)) := by
          field_simp [hs5_ne]; ring
      _ = (-4 * (5 + s5)) / (8 * (5 + s5)) := by
          congr 1; ring_nf; rw [s5_sq]; ring
      _ = -1 / 2 := by field_simp [hs5_ne]; ring
  have hB_re_abs : |B.re| ≤ 523 / 1000 := by
    have := abs_le.mp hB_re
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, hb0, hb1]
  have hB3_re_abs : |(B * β ^ 3).re| ≤ 523 / 1000 := by
    have := abs_le.mp hB3_re
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, hb0, hb1]
  have hβ3_im_bd : (β ^ 3).im ≤ -(565 / 1000) := by
    have h0 : (β₀ ^ 3).im = -(sMinus / 4) := by rw [β₀_cube]; simp [γ₀]
    have hdiff := (Complex.abs_im_le_norm (β ^ 3 - β₀ ^ 3)).trans hβ3_diff_num
    have h1 := (abs_le.mp hdiff).2
    simp only [Complex.sub_im, h0] at h1
    linarith only [h1, sMinus_bounds.1]
  have hβ3_re_bd : |(β ^ 3).re| ≤ 832 / 1000 := by
    have h0 : (β₀ ^ 3).re = (1 + s5) / 4 := by rw [β₀_cube]; simp [γ₀]
    have hdiff := (Complex.abs_im_le_norm (β ^ 3 - β₀ ^ 3))
    have hdiffre := (Complex.abs_re_le_norm (β ^ 3 - β₀ ^ 3)).trans hβ3_diff_num
    have h1 := abs_le.mp hdiffre
    simp only [Complex.sub_re, h0] at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, s5_bounds.1, s5_bounds.2]
  have hB_im_coarse : |B.im| ≤ 17 / 10 := by
    have hmul : (B * β ^ 3).re = B.re * (β ^ 3).re - B.im * (β ^ 3).im := by simp [Complex.mul_re]
    have h1 : |B.im * (β ^ 3).im| ≤ |(B * β ^ 3).re| + |B.re * (β ^ 3).re| := by
      have : B.im * (β ^ 3).im = B.re * (β ^ 3).re - (B * β ^ 3).re := by linarith only [hmul]
      rw [this]
      exact (abs_sub _ _).trans (by rw [add_comm])
    have h2 : |B.re * (β ^ 3).re| ≤ (523 / 1000) * (832 / 1000) := by
      rw [abs_mul]
      exact mul_le_mul hB_re_abs hβ3_re_bd (abs_nonneg _) (by norm_num)
    have h3 : (565 / 1000 : ℝ) * |B.im| ≤ |B.im * (β ^ 3).im| := by
      have hneg : (565 / 1000 : ℝ) ≤ |(β ^ 3).im| := by
        rw [abs_of_neg (by linarith only [hβ3_im_bd])]; linarith only [hβ3_im_bd]
      rw [abs_mul, mul_comm |B.im|]
      exact mul_le_mul_of_nonneg_right hneg (abs_nonneg _)
    linarith only [h1, h2, h3, hB3_re_abs]
  have hB_norm_coarse : ‖B‖ ≤ 223 / 100 := by
    have h1 := (Complex.norm_le_abs_re_add_abs_im B)
    linarith only [h1, hB_re_abs, hB_im_coarse]
  have hΔ_bd_helper : ∀ M_B : ℝ, ‖B‖ ≤ M_B →
      ‖B - B₀‖ ≤ 23 / 1000 + (42 / 1000 + M_B * (22 / 1000)) / (587 / 1000) := by
    intro M_B hMB
    have hΔ_re : |(B - B₀).re| ≤ 23 / 1000 := by
      simp only [Complex.sub_re, hB0_re]; nlinarith only [hB_re, hb0, hb1]
    have hΔ3_re : |((B - B₀) * β₀ ^ 3).re| ≤ 23 / 1000 + M_B * (22 / 1000) := by
      have hid : (B - B₀) * β₀ ^ 3 = (B * β ^ 3 - B₀ * β₀ ^ 3) - B * (β ^ 3 - β₀ ^ 3) := by ring
      rw [hid, Complex.sub_re]
      have h1 : |(B * β ^ 3 - B₀ * β₀ ^ 3).re| ≤ 23 / 1000 := by
        simp only [Complex.sub_re, hB0_3_re]; nlinarith only [hB3_re, hb0, hb1]
      have h2 : |(B * (β ^ 3 - β₀ ^ 3)).re| ≤ M_B * (22 / 1000) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul hMB hβ3_diff_num (norm_nonneg _) (le_trans (norm_nonneg _) hMB)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hΔ_im : |(B - B₀).im| ≤ (42 / 1000 + M_B * (22 / 1000)) / (587 / 1000) := by
      have hmul : ((B - B₀) * β₀ ^ 3).re =
          (B - B₀).re * (β₀ ^ 3).re - (B - B₀).im * (β₀ ^ 3).im := by simp [Complex.mul_re]
      have hre3 : |(β₀ ^ 3).re| ≤ 81 / 100 := by
        rw [β₀_cube]; simp only [γ₀, Complex.conj_re]
        rw [abs_of_nonneg (by linarith only [s5_bounds.1])]; linarith only [s5_bounds.2]
      have him3 : (587 / 1000 : ℝ) ≤ -(β₀ ^ 3).im := by
        rw [β₀_cube]; simp only [γ₀, Complex.conj_im]; linarith only [sMinus_bounds.1]
      have h1 : |(B - B₀).im * (β₀ ^ 3).im| ≤ |((B - B₀) * β₀ ^ 3).re| + |(B - B₀).re * (β₀ ^ 3).re| := by
        have : (B - B₀).im * (β₀ ^ 3).im = (B - B₀).re * (β₀ ^ 3).re - ((B - B₀) * β₀ ^ 3).re := by
          linarith only [hmul]
        rw [this]; exact (abs_sub _ _).trans (by rw [add_comm])
      have h2 : |(B - B₀).re * (β₀ ^ 3).re| ≤ (23 / 1000) * (81 / 100) := by
        rw [abs_mul]; exact mul_le_mul hΔ_re hre3 (abs_nonneg _) (by norm_num)
      have h3 : (587 / 1000 : ℝ) * |(B - B₀).im| ≤ |(B - B₀).im * (β₀ ^ 3).im| := by
        have hneg : (587 / 1000 : ℝ) ≤ |(β₀ ^ 3).im| := by
          rw [abs_of_neg (by linarith only [him3])]; linarith only [him3]
        rw [abs_mul, mul_comm |(B - B₀).im|]
        exact mul_le_mul_of_nonneg_right hneg (abs_nonneg _)
      have h4 : (587 / 1000 : ℝ) * |(B - B₀).im| ≤ 42 / 1000 + M_B * (22 / 1000) := by
        linarith only [h3, h1, h2, hΔ3_re]
      rw [le_div_iff₀ (by norm_num)]
      linarith only [h4]
    have htri := Complex.norm_le_abs_re_add_abs_im (B - B₀)
    linarith only [htri, hΔ_re, hΔ_im]
  have hΔ_bd1 := hΔ_bd_helper (223 / 100) hB_norm_coarse
  have hB0_norm : ‖B₀‖ ≤ 53 / 100 := by
    rw [Complex.norm_def, Real.sqrt_le_iff]
    constructor
    · norm_num
    · rw [Complex.normSq_apply]
      simp only [B₀]
      have hsP := sPlus_bounds.1
      have hs5 := s5_bounds.1
      have hs5' := s5_bounds.2
      have hid : (-1 / 2 : ℝ) * (-1 / 2) + (1 - s5) / (2 * sPlus) * ((1 - s5) / (2 * sPlus)) =
          1 / 4 + (1 - s5) ^ 2 / (4 * sPlus ^ 2) := by ring
      rw [hid, sPlus_sq]
      have hsq : (1 - s5) ^ 2 ≤ (124 / 100 : ℝ) ^ 2 := by nlinarith only [hs5, hs5']
      have hden : 57 ≤ 4 * (10 + 2 * s5) := by linarith only [hs5]
      have hdiv : (1 - s5) ^ 2 / (4 * (10 + 2 * s5)) ≤ (124 / 100) ^ 2 / 57 :=
        div_le_div₀ (sq_nonneg _) hsq (by norm_num) hden
      linarith only [hdiv]
  have hB_norm_fine : ‖B‖ ≤ 85 / 100 := by
    have h1 := norm_add_le (B - B₀) B₀
    rw [sub_add_cancel] at h1
    linarith only [h1, hΔ_bd1, hB0_norm]
  have hΔ_bd : ‖B - B₀‖ ≤ 127 / 1000 := by
    have := hΔ_bd_helper (85 / 100) hB_norm_fine
    linarith only [this]
  have hB0_vals :
      (1 / 2 + (B₀ * β₀).re = (1 + s5) / 4) ∧
      (1 / 2 + (B₀ * β₀ ^ 2).re = (1 + s5) / 4) ∧
      (1 / 2 + (B₀ * β₀ ^ 4).re = 1 / 2) ∧
      (1 / 2 + (B₀ * β₀ ^ 6).re = (3 - s5) / 4) := by
    have hsPm : sMinus / sPlus = (s5 - 1) / 2 := by
      have hsP : sPlus ≠ 0 := (lt_trans (by norm_num) sPlus_bounds.1).ne'
      rw [div_eq_iff hsP]
      have h1 : (s5 - 1) * sPlus = 2 * sMinus := by
        apply (sq_eq_sq₀ (mul_nonneg (by linarith only [s5_bounds.1]) (Real.sqrt_nonneg _))
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
        calc ((s5 - 1) * sPlus) ^ 2 = (s5 ^ 2 - 2 * s5 + 1) * sPlus ^ 2 := by ring
          _ = (6 - 2 * s5) * (10 + 2 * s5) := by rw [s5_sq, sPlus_sq]; ring
          _ = 4 * (10 - 2 * s5) := by ring_nf; rw [s5_sq]; ring
          _ = (2 * sMinus) ^ 2 := by rw [← sMinus_sq]; ring
      linarith only [h1]
    have h1 : (B₀ * β₀).re = (s5 - 1) / 4 := by
      simp only [Complex.mul_re, B₀, β₀]
      have hsP : sPlus ≠ 0 := (lt_trans (by norm_num) sPlus_bounds.1).ne'
      field_simp; ring
    have h2 : (B₀ * β₀ ^ 2).re = (s5 - 1) / 4 := by
      rw [β₀_sq]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, B₀, γ₀]
      have hsP : sPlus ≠ 0 := (lt_trans (by norm_num) sPlus_bounds.1).ne'
      have hterm : (1 - s5) / (2 * sPlus) * -(sMinus / 4) = -(((1 - s5) / 8) * (sMinus / sPlus)) := by ring
      rw [hterm, hsPm]; ring_nf; rw [s5_sq]; ring
    have h4 : (B₀ * β₀ ^ 4).re = 0 := by
      have hβ4 : β₀ ^ 4 = -starRingEnd ℂ β₀ := by
        apply mul_right_cancel₀ β₀_ne_zero
        calc β₀ ^ 4 * β₀ = β₀ ^ 5 := by ring
          _ = -1 := β₀_pow5
          _ = -(starRingEnd ℂ β₀ * β₀) := by rw [conj_mul_β₀]
          _ = (-starRingEnd ℂ β₀) * β₀ := by ring
      rw [hβ4]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, B₀, β₀]
      have hsP : sPlus ≠ 0 := (lt_trans (by norm_num) sPlus_bounds.1).ne'
      field_simp; ring
    have h6 : (B₀ * β₀ ^ 6).re = -(s5 - 1) / 4 := by
      have hβ6 : β₀ ^ 6 = -β₀ := by calc β₀ ^ 6 = β₀ ^ 5 * β₀ := by ring
        _ = -β₀ := by rw [β₀_pow5]; ring
      rw [hβ6, mul_neg, Complex.neg_re, h1]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, h4, h6]
  have hu_near : ∀ k : ℕ, k ≤ 6 →
      |uSeq b (M₀ + k) - (1 / 2 + (B₀ * β₀ ^ k).re)| ≤ 179 / 1000 := by
    intro k hk
    have hcf := hu_cf (M₀ + k)
    have hhalf : |1 / (2 + b) - (1 / 2 : ℝ)| ≤ 9 / 1000 := by
      have hid : 1 / (2 + b) - (1 / 2 : ℝ) = -b / (2 * (2 + b)) := by
        have hne : 2 + b ≠ 0 := by linarith only [hb0]
        field_simp; ring
      rw [hid, abs_div, abs_neg, abs_of_nonneg hb0.le, abs_of_nonneg (by linarith only [hb0])]
      rw [div_le_div_iff₀ (by linarith only [hb0]) (by norm_num)]
      nlinarith only [hb0, hb1]
    have hAC : |cReal b α * α ^ (M₀ + k) + 2 * (cComplex b γ * γ ^ (M₀ + k)).re| ≤ 14 / 1000 := by
      have := (hAC_bd (M₀ + k) (Nat.le_add_right M₀ k)).2.2
      nlinarith only [this, hb0, hb1]
    have hβ_pow : ‖β‖ ^ k ≤ 1037 / 1000 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hβ_num k
      have h2 : (1006 / 1000 : ℝ) ^ k ≤ (1006 / 1000 : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by norm_num) hk
      linarith only [h1, h2]
    have hβk_diff : ‖β ^ k - β₀ ^ k‖ ≤ 45 / 1000 := by
      have h1 := norm_pow_sub_pow_le_all β β₀ (by norm_num : (1 : ℝ) ≤ 1006 / 1000) hβ_num
        (norm_β₀.le.trans (by norm_num)) k
      have hk_le : (k : ℝ) ≤ 6 := by exact_mod_cast hk
      have hM_le : (1006 / 1000 : ℝ) ^ k ≤ (1006 / 1000 : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by norm_num) hk
      have hdiff_le : ‖β - β₀‖ ≤ 7105 / 1000000 := by nlinarith only [hβ_β0, hb0, hb1]
      have h2 := mul_le_mul (mul_le_mul hk_le hM_le (by positivity) (by norm_num)) hdiff_le
        (norm_nonneg _) (by positivity)
      linarith only [h1, h2]
    have hB_err : |(B * β ^ k).re - (B₀ * β₀ ^ k).re| ≤ 156 / 1000 := by
      have hid : (B * β ^ k).re - (B₀ * β₀ ^ k).re =
          ((B - B₀) * β ^ k).re + (B₀ * (β ^ k - β₀ ^ k)).re := by
        rw [← Complex.add_re, ← Complex.sub_re]; congr 1; ring
      rw [hid]
      have e1 : |((B - B₀) * β ^ k).re| ≤ (127 / 1000) * (1037 / 1000) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul hΔ_bd hβ_pow (pow_nonneg (norm_nonneg _) _) (by norm_num)
      have e2 : |(B₀ * (β ^ k - β₀ ^ k)).re| ≤ (53 / 100) * (45 / 1000) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul hB0_norm hβk_diff (norm_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith only [e1, e2])
    have h2m : 2 * (cComplex b β * β ^ (M₀ + k)).re = (B * β ^ k).re := by
      have : 2 * (cComplex b β * β ^ (M₀ + k)) = B * β ^ k := by rw [← hB_pow k]; ring
      have := congrArg Complex.re this
      simpa [Complex.mul_re] using this
    have hid2 : uSeq b (M₀ + k) - (1 / 2 + (B₀ * β₀ ^ k).re) =
        (1 / (2 + b) - 1 / 2) + ((B * β ^ k).re - (B₀ * β₀ ^ k).re) +
        (cReal b α * α ^ (M₀ + k) + 2 * (cComplex b γ * γ ^ (M₀ + k)).re) := by
      linarith only [hcf, h2m]
    rw [hid2]
    have htri1 := abs_add_le (1 / (2 + b) - 1 / 2) ((B * β ^ k).re - (B₀ * β₀ ^ k).re)
    have htri2 := abs_add_le ((1 / (2 + b) - 1 / 2) + ((B * β ^ k).re - (B₀ * β₀ ^ k).re))
      (cReal b α * α ^ (M₀ + k) + 2 * (cComplex b γ * γ ^ (M₀ + k)).re)
    linarith only [htri1, htri2, hhalf, hB_err, hAC]
  have hu_N4_pos : 0 < uSeq b (N - 4) := by
    have h1 := (abs_le.mp (hu_near 1 (by norm_num))).1
    rw [hM1_eq, pow_one, hB0_vals.1] at h1
    linarith only [h1, s5_bounds.1]
  have hu_N3_pos : 0 < uSeq b (N - 3) := by
    have h1 := (abs_le.mp (hu_near 2 (by norm_num))).1
    rw [hM2_eq, hB0_vals.2.1] at h1
    linarith only [h1, s5_bounds.1]
  have hu_N1_pos : 0 < uSeq b (N - 1) := by
    have h1 := (abs_le.mp (hu_near 4 (by norm_num))).1
    rw [hM4_eq, hB0_vals.2.2.1] at h1
    linarith only [h1]
  have hu_N_p1_pos : 0 < uSeq b (N + 1) := by
    have h1 := (abs_le.mp (hu_near 6 (by norm_num))).1
    rw [hM6_eq, hB0_vals.2.2.2] at h1
    linarith only [h1, s5_bounds.2]
  have hrc1 : rc (N + 1) = 1 ∧ q (N + 1) = uSeq b (N + 1) := by
    have h := hrel (N + 1) h5_1
    rw [hN12, hN15, hq_eq_u (N - 1) hN_lt1, hq_eq_u (N - 4) hN_lt4] at h
    have hpos : 0 < rc (N + 1) := by nlinarith only [h, hqnn (N + 1), hb0, hu_N1_pos, hu_N4_pos]
    have hr := (hrc (N + 1)).resolve_left hpos.ne'
    have hu := uSeq_rec b (N + 1) h5_1
    rw [hN12, hN15] at hu
    exact ⟨hr, by linarith only [h, hr, hu]⟩
  have hrc2 : rc (N + 2) = 1 ∧ q (N + 2) = uSeq b (N + 2) + b := by
    have h := hrel (N + 2) h5_2
    rw [hN22, hN25, hN_zeros.1, hq_eq_u (N - 3) hN_lt3, mul_zero, add_zero] at h
    have hpos : 0 < rc (N + 2) := by linarith only [h, hqnn (N + 2), hu_N3_pos]
    have hr := (hrc (N + 2)).resolve_left hpos.ne'
    have hu := uSeq_rec b (N + 2) h5_2
    rw [hN22, hN25] at hu
    have huN : uSeq b N = 1 := by
      have hu' := uSeq_rec b N hN5
      rw [← hq_eq_u (N - 2) hN_lt2, ← hq_eq_u (N - 5) hN_lt5,
        hN_zeros.2.1, hN_zeros.2.2] at hu'
      linarith only [hu']
    rw [huN] at hu
    exact ⟨hr, by linarith only [h, hr, hu]⟩
  have hrc3 : rc (N + 3) = 1 ∧ q (N + 3) = uSeq b (N + 3) := by
    have h := hrel (N + 3) h5_3
    rw [hN32, hN35, hrc1.2, hN_zeros.2.1, add_zero] at h
    have hbp : 0 < b * uSeq b (N + 1) := mul_pos hb0 hu_N_p1_pos
    have hpos : 0 < rc (N + 3) := by linarith only [h, hqnn (N + 3), hbp]
    have hr := (hrc (N + 3)).resolve_left hpos.ne'
    have hu := uSeq_rec b (N + 3) h5_3
    rw [hN32, hN35, ← hq_eq_u (N - 2) hN_lt2, hN_zeros.2.1] at hu
    exact ⟨hr, by linarith only [h, hr, hu]⟩
  have hrc4 : rc (N + 4) = 1 ∧ q (N + 4) = uSeq b (N + 4) - b ^ 2 := by
    have h := hrel (N + 4) h5_4
    rw [hN42, hN45, hq_eq_u (N - 1) hN_lt1] at h
    have hbq : 0 ≤ b * q (N + 2) := mul_nonneg hb0.le (hqnn (N + 2))
    have hpos : 0 < rc (N + 4) := by linarith only [h, hqnn (N + 4), hbq, hu_N1_pos]
    have hr := (hrc (N + 4)).resolve_left hpos.ne'
    have hu := uSeq_rec b (N + 4) h5_4
    rw [hN42, hN45] at hu
    rw [hrc2.2] at h
    have hq : q (N + 4) = uSeq b (N + 4) - b ^ 2 := by
      have hmul : b * (uSeq b (N + 2) + b) = b * uSeq b (N + 2) + b ^ 2 := by ring
      linarith only [h, hr, hu, hmul]
    exact ⟨hr, hq⟩
  have hu3_bd : 0 < uSeq b (N + 3) ∧ uSeq b (N + 3) ≤ 1 := by
    have hu := uSeq_rec b (N + 3) h5_3
    rw [hN32, hN35, ← hq_eq_u (N - 2) hN_lt2, hN_zeros.2.1, sub_zero] at hu
    have hq1_le : uSeq b (N + 1) ≤ 1 := by
      have h := hrel (N + 1) h5_1
      rw [hN12, hN15, hq_eq_u (N - 1) hN_lt1, hq_eq_u (N - 4) hN_lt4] at h
      have hbq : 0 ≤ b * uSeq b (N - 1) := mul_nonneg hb0.le (by rw [← hq_eq_u (N - 1) hN_lt1]; exact hqnn _)
      linarith only [h, hrc1.1, hrc1.2, hbq, hu_N4_pos]
    constructor
    · rw [hu]; nlinarith only [hb0, hb1, hq1_le]
    · rw [hu]; nlinarith only [hb0, hu_N_p1_pos]
  have hrc5 : rc (N + 5) = 1 ∧ q (N + 5) = 1 - b * uSeq b (N + 3) := by
    have h := hrel (N + 5) h5_5
    rw [hN52, hN55, hrc3.2, hN_zeros.1, add_zero] at h
    have hbp : 0 < b * uSeq b (N + 3) := mul_pos hb0 hu3_bd.1
    have hpos : 0 < rc (N + 5) := by linarith only [h, hqnn (N + 5), hbp]
    have hr := (hrc (N + 5)).resolve_left hpos.ne'
    exact ⟨hr, by linarith only [h, hr]⟩
  have hrc6 : rc (N + 6) = 1 ∧ q (N + 6) = uSeq b (N + 6) + b ^ 3 := by
    have h := hrel (N + 6) h5_6
    rw [hN62, hN65, hrc1.2] at h
    have hbq : 0 ≤ b * q (N + 4) := mul_nonneg hb0.le (hqnn (N + 4))
    have hpos : 0 < rc (N + 6) := by linarith only [h, hqnn (N + 6), hbq, hu_N_p1_pos]
    have hr := (hrc (N + 6)).resolve_left hpos.ne'
    have hu := uSeq_rec b (N + 6) h5_6
    rw [hN62, hN65] at hu
    rw [hrc4.2] at h
    exact ⟨hr, by linarith only [h, hr, hu]⟩
  have hu8_pos : b ^ 4 ≤ uSeq b (N + 8) := by
    have h := hrel (N + 8) h5_8
    rw [hN82, hN85, hrc6.2, hrc3.2] at h
    have hu := uSeq_rec b (N + 8) h5_8
    rw [hN82, hN85] at hu
    have hrc8_le : rc (N + 8) ≤ 1 := by rcases hrc (N + 8) with h0 | h1; linarith only [h0]; linarith only [h1]
    have hqn8 := hqnn (N + 8)
    linarith only [h, hu, hrc8_le, hqn8]
  have hu8_neg : uSeq b (N + 8) < 0 :=
    low_b_u8_neg hb0 hb1 hNM₀ hα_lo hα_hi hα_le1 hβ hβ_near hβ_lo hγ_le1 hγ_γ0
      hu_M₀ hu_M₀3 hu_cf (hAC_bd M₀ le_rfl).1 (hAC_bd M₀ le_rfl).2.1
  have hb4_pos : 0 < b ^ 4 := pow_pos hb0 4
  linarith only [hu8_pos, hu8_neg, hb4_pos]

end PartB

end PartBSection

private lemma prod_coeff_1 (b : ℝ) (Q : Polynomial ℝ) :
    ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff 1 = Q.coeff 1 := by
  simp [add_mul, mul_assoc, Polynomial.coeff_X_pow_mul']

private lemma prod_coeff_2 (b : ℝ) (Q : Polynomial ℝ) :
    ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff 2 =
      Q.coeff 2 + b * Q.coeff 0 := by
  simp [add_mul, mul_assoc, Polynomial.coeff_X_pow_mul']

private lemma prod_coeff_3 (b : ℝ) (Q : Polynomial ℝ) :
    ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff 3 =
      Q.coeff 3 + b * Q.coeff 1 := by
  simp [add_mul, mul_assoc, Polynomial.coeff_X_pow_mul']

private lemma prod_coeff_4 (b : ℝ) (Q : Polynomial ℝ) :
    ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff 4 =
      Q.coeff 4 + b * Q.coeff 2 := by
  simp [add_mul, mul_assoc, Polynomial.coeff_X_pow_mul']

private lemma prod_coeff_ge5 (b : ℝ) (Q : Polynomial ℝ) (n : ℕ) (hn : 5 ≤ n) :
    ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff n =
      Q.coeff n + b * Q.coeff (n - 2) + Q.coeff (n - 5) := by
  have h2 : 2 ≤ n := by omega
  simp [add_mul, mul_assoc, Polynomial.coeff_X_pow_mul', hn, h2]

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H1 := by
  intro b hb0 hb1 Q _ hqnn hq0 _ hzo _
  let rc : ℕ → ℝ :=
    fun n => ((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).coeff n
  let q : ℕ → ℝ := Q.coeff
  have hrc : ∀ n, rc n = 0 ∨ rc n = 1 :=
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hzo
  have hr1 : rc 1 = q 1 := prod_coeff_1 b Q
  have hr2 : rc 2 = q 2 + b * q 0 := prod_coeff_2 b Q
  have hr3 : rc 3 = q 3 + b * q 1 := prod_coeff_3 b Q
  have hr4 : rc 4 = q 4 + b * q 2 := prod_coeff_4 b Q
  have hrel : ∀ n, 5 ≤ n → rc n = q n + b * q (n - 2) + q (n - 5) := prod_coeff_ge5 b Q
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hr5, hq6, hr6, hq7, hr7⟩ :=
    PartATest.init_coeffs hb0 hb1 hqnn hrc hq0 hr1 hr2 hr3 hr4 hrel
  by_cases hlt : b < 7 / 200
  · have hrc_tail : ∃ n, 5 ≤ n ∧ rc n = 0 := by
      refine ⟨((1 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.X ^ 5) * Q).natDegree + 6,
        by omega, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    exact PartB.low_b_false hb0 hlt hq0 hq1 hq2 hq3 hq4 hq5 hr5 hq6 hr6 hq7 hr7
      hqnn hrc hrel hrc_tail
  · push Not at hlt
    by_cases hle : b ≤ 1 / 2
    · exact PartATest.mid_b_false hlt hle hq1 hq2 hq3 hq4 hq5 hqnn hrc hrel
    · push Not at hle
      exact PartATest.high_b_false hle hb1 hqnn hrc hq4 hq7 hrel
