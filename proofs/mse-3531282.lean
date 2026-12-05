import OMAStatements.S_mse_3531282

namespace MSE3531282Cert

/-!
Kernel-verified numerical certificates for mse-3531282:
1. Step 4 pointwise bound `step4_pointwise_bound` via pure-Int dyadic interval splitting.
2. Step 5 positivity `a0Fn_pos` via 3-piece Bernstein decomposition.
3. Step 5 calibration lower bound `phiFn` on [0, 1] via 36 uniform slices,
   analytic bound on (0, 1/36], and pure-Int Bernstein + quadratic-v certificates on [1/36, 1].
-/

-- ============================================================
-- Section 1: Elementary Real bounds (div, log, cos)
-- ============================================================

private def fdiv (a d : Int) : Int := a / d
private def cdiv (a d : Int) : Int := -((-a) / d)

private lemma fdiv_le_div (a d : Int) (hd : 0 < d) :
    ((fdiv a d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  have h1 : (a / d) * d ≤ a := Int.ediv_mul_le a (ne_of_gt hd)
  have h2 : (((a / d) * d : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr h1
  push_cast at h2
  dsimp [fdiv]
  linarith

private lemma div_le_cdiv (a d : Int) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdiv a d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have h1 : ((-a) / d) * d ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hd)
  have h2 : ((((-a) / d) * d : Int) : ℝ) ≤ ((-a : Int) : ℝ) := Int.cast_le.mpr h1
  dsimp [cdiv]
  push_cast at h2 ⊢
  linarith

private lemma nat_div_le_real (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast h1

private lemma real_le_nat_cdiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

private lemma antideriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hp : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact hp t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma hd_add {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => f x + g x) (f' + g') t := hf.add hg

private lemma hd_sub {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => f x - g x) (f' - g') t := hf.sub hg

private lemma hd_cmul {f : ℝ → ℝ} {f' t : ℝ} (c : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => c * f x) (c * f') t := hf.const_mul c

private lemma hd_cdiv {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (c : ℝ) :
    HasDerivAt (fun x => f x / c) (f' / c) t := hf.div_const c

private lemma log_ratio_bounds (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + (9 / 28) * u ^ 7 := by
  have h1mu : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 0 < 1 - t := fun t ht => by linarith [ht.2]
  have h1pu : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 0 < 1 + t := fun t ht => by linarith [ht.1]
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  rw [hlog_eq]
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
    have hfderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt f (1 / (1 + t) + 1 / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt (h1pu t ht))
      have h2 : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        have hsub : HasDerivAt (fun s => 1 - s) (0 - 1) t :=
          hd_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)
        convert hsub.log (ne_of_gt (h1mu t ht)) using 1
        ring
      have h3 : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t := by
        have ha := hasDerivAt_id' t
        have hb := hd_cdiv (hasDerivAt_pow 3 t) 3
        have hc := hd_cdiv (hasDerivAt_pow 5 t) 5
        convert hd_cmul 2 (hd_add (hd_add ha hb) hc) using 1
        norm_num
      convert hd_sub (hd_sub h1 h2) h3 using 1
      ring
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
        (fun t ht => (hfderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hfderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hfderiv t ht').deriv]
          have hp := h1pu t ht'
          have hm := h1mu t ht'
          have hident : 1 / (1 + t) + 1 / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4) =
              2 * t ^ 6 / ((1 + t) * (1 - t)) := by
            field_simp
            ring
          rw [hident]
          positivity)
    have h0 : f 0 = 0 := by simp [f]
    have hle : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    dsimp [f] at hle
    linarith
  · let g : ℝ → ℝ := fun t =>
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + (9 / 28) * t ^ 7 - (Real.log (1 + t) - Real.log (1 - t))
    have hgderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4) + (9 / 4) * t ^ 6 - (1 / (1 + t) + 1 / (1 - t))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt (h1pu t ht))
      have h2 : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        have hsub : HasDerivAt (fun s => 1 - s) (0 - 1) t :=
          hd_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)
        convert hsub.log (ne_of_gt (h1mu t ht)) using 1
        ring
      have h3 : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5) + (9 / 28) * s ^ 7)
          (2 * (1 + t ^ 2 + t ^ 4) + (9 / 4) * t ^ 6) t := by
        have ha := hasDerivAt_id' t
        have hb := hd_cdiv (hasDerivAt_pow 3 t) 3
        have hc := hd_cdiv (hasDerivAt_pow 5 t) 5
        have hd := hd_cmul (9 / 28 : ℝ) (hasDerivAt_pow 7 t)
        convert hd_add (hd_cmul 2 (hd_add (hd_add ha hb) hc)) hd using 1
        norm_num; ring
      convert hd_sub h3 (hd_sub h1 h2) using 1
      ring
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
        (fun t ht => (hgderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hgderiv t ht').deriv]
          have hp := h1pu t ht'
          have hm := h1mu t ht'
          have hident : 2 * (1 + t ^ 2 + t ^ 4) + (9 / 4) * t ^ 6 - (1 / (1 + t) + 1 / (1 - t)) =
              t ^ 6 * (1 - 9 * t ^ 2) / (4 * (1 + t) * (1 - t)) := by
            field_simp
            ring
          rw [hident]
          have ht2 : 0 ≤ 1 - 9 * t ^ 2 := by nlinarith [ht'.1, ht'.2]
          positivity)
    have h0 : g 0 = 0 := by simp [g]
    have hle : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    dsimp [g] at hle
    linarith

private def logReduceUp (a b : Nat) (k : Int) (fuel : Nat) : Nat × Nat × Int :=
  match fuel with
  | 0 => (a, b, k)
  | fuel' + 1 =>
    if a >= 2 * b then logReduceUp a (2 * b) (k + 1) fuel'
    else (a, b, k)

private def logReduceDown (a b : Nat) (k : Int) (fuel : Nat) : Nat × Nat × Int :=
  match fuel with
  | 0 => (a, b, k)
  | fuel' + 1 =>
    if a < b then logReduceDown (2 * a) b (k - 1) fuel'
    else (a, b, k)

private def logBoundsInt (num den : Nat) : Int × Int :=
  let (a, b, k) :=
    if num >= 2 * den then logReduceUp num den 0 24
    else if num < den then logReduceDown num den 0 24
    else (num, den, 0)
  let mlo : Nat := ((a - b) * 30000) / (a + b)
  let mhi : Nat := if mlo + 1 <= 10000 then mlo + 1 else 10000
  let m2 := mlo * mlo; let m3 := m2 * mlo; let m5 := m3 * m2
  let loX : Nat := (200 * mlo) / 3 + (2 * m3) / 81000000 + (2 * m5) / 121500000000000000
  let h2 := mhi * mhi; let h3 := h2 * mhi; let h5 := h3 * h2; let h7 := h5 * h2
  let hiX : Nat := (200 * mhi + 2) / 3
    + (2 * h3 + 80999999) / 81000000
    + (2 * h5 + 121499999999999999) / 121500000000000000
    + (h7 + 68039999999999999999999999) / 68040000000000000000000000
  if k >= 0 then
    ((loX : Int) + k * 693147, (hiX : Int) + k * 693148)
  else
    ((loX : Int) + k * 693148, (hiX : Int) + k * 693147)

private lemma logReduceUp_spec (fuel : Nat) :
    ∀ a b : Nat, ∀ k : Int, 0 < b → b ≤ a → a < b * 2 ^ (fuel + 1) →
      let r := logReduceUp a b k fuel
      0 < r.2.1 ∧ r.2.1 ≤ r.1 ∧ r.1 < 2 * r.2.1 ∧
      (a : ℝ) / (b : ℝ) * (2 : ℝ) ^ k = (r.1 : ℝ) / (r.2.1 : ℝ) * (2 : ℝ) ^ r.2.2 := by
  induction fuel with
  | zero =>
    intro a b k hb hba hlt
    dsimp only [logReduceUp]
    simp only [Nat.zero_add, pow_one] at hlt
    exact ⟨hb, hba, by omega, rfl⟩
  | succ n ih =>
    intro a b k hb hba hlt
    dsimp only [logReduceUp]
    split_ifs with h
    · have h2b : 0 < 2 * b := by omega
      have hlt' : a < (2 * b) * 2 ^ (n + 1) := by
        have : (2 * b) * 2 ^ (n + 1) = b * 2 ^ (n + 1 + 1) := by ring
        omega
      have hspec := ih a (2 * b) (k + 1) h2b h hlt'
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
      rw [← hspec.2.2.2]
      push_cast
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · dsimp only
      exact ⟨hb, hba, by omega, rfl⟩

private lemma logReduceDown_spec (fuel : Nat) :
    ∀ a b : Nat, ∀ k : Int, 0 < a → a < b → b ≤ a * 2 ^ fuel →
      let r := logReduceDown a b k fuel
      0 < r.2.1 ∧ r.2.1 ≤ r.1 ∧ r.1 < 2 * r.2.1 ∧
      (a : ℝ) / (b : ℝ) * (2 : ℝ) ^ k = (r.1 : ℝ) / (r.2.1 : ℝ) * (2 : ℝ) ^ r.2.2 := by
  induction fuel with
  | zero =>
    intro a b k ha hab hle
    simp only [pow_zero, mul_one] at hle
    omega
  | succ n ih =>
    intro a b k ha hab hle
    dsimp only [logReduceDown]
    rw [if_pos hab]
    by_cases h2 : 2 * a < b
    · have hle' : b ≤ (2 * a) * 2 ^ n := by
        have : (2 * a) * 2 ^ n = a * 2 ^ (n + 1) := by ring
        omega
      have hspec := ih (2 * a) b (k - 1) (by omega) h2 hle'
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
      rw [← hspec.2.2.2]
      push_cast
      rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · have hstep : logReduceDown (2 * a) b (k - 1) n = (2 * a, b, k - 1) := by
        cases n with
        | zero => rfl
        | succ m => simp [logReduceDown, h2]
      rw [hstep]
      dsimp only
      refine ⟨by omega, by omega, by omega, ?_⟩
      push_cast
      rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring

private lemma logBoundsInt_sound (num den : Nat) (hnum : 0 < num) (hden : 0 < den)
    (hhi : num < den * 2 ^ 25) (hlo : den ≤ num * 2 ^ 24) :
    ((logBoundsInt num den).1 : ℝ) / 1000000 ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logBoundsInt num den).2 : ℝ) / 1000000 := by
  have hred : ∃ a b : Nat, ∃ k : Int,
      (if num >= 2 * den then logReduceUp num den 0 24
       else if num < den then logReduceDown num den 0 24
       else (num, den, 0)) = (a, b, k) ∧
      0 < b ∧ b ≤ a ∧ a < 2 * b ∧
      (num : ℝ) / (den : ℝ) = (a : ℝ) / (b : ℝ) * (2 : ℝ) ^ k := by
    by_cases h1 : num ≥ 2 * den
    · have hs := logReduceUp_spec 24 num den 0 hden (by omega) hhi
      refine ⟨(logReduceUp num den 0 24).1, (logReduceUp num den 0 24).2.1,
              (logReduceUp num den 0 24).2.2, ?_, hs.1, hs.2.1, hs.2.2.1, ?_⟩
      · simp [h1]
      · simpa using hs.2.2.2
    · by_cases h2 : num < den
      · have hs := logReduceDown_spec 24 num den 0 hnum h2 hlo
        refine ⟨(logReduceDown num den 0 24).1, (logReduceDown num den 0 24).2.1,
                (logReduceDown num den 0 24).2.2, ?_, hs.1, hs.2.1, hs.2.2.1, ?_⟩
        · simp [h1, h2]
        · simpa using hs.2.2.2
      · refine ⟨num, den, 0, ?_, hden, by omega, by omega, by simp⟩
        simp [h1, h2]
  rcases hred with ⟨a, b, k, hred_eq, hb, hba, ha2b, hratio⟩
  have hlog_split : Real.log ((num : ℝ) / (den : ℝ)) = Real.log ((a : ℝ) / (b : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hratio, Real.log_mul (ne_of_gt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hb)))
        (ne_of_gt (zpow_pos (by norm_num) k)), Real.log_zpow]
  set u : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
  have ha2bR : (a : ℝ) < 2 * (b : ℝ) := by exact_mod_cast ha2b
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hab_u : (a : ℝ) / (b : ℝ) = (1 + u) / (1 - u) := by
    have h1 : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
    have h2 : 1 - u ≠ 0 := by linarith
    have hbn : (b : ℝ) ≠ 0 := ne_of_gt hbR
    dsimp [u]
    field_simp [h1, h2, hbn]
    ring
  set mlo : Nat := ((a - b) * 30000) / (a + b)
  set mhi : Nat := if mlo + 1 <= 10000 then mlo + 1 else 10000
  have hmlo_le : mlo ≤ 10000 := by
    dsimp [mlo]
    exact Nat.div_le_of_le_mul (by omega)
  have hulo_le : (mlo : ℝ) / 30000 ≤ u := by
    dsimp [u]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have h1 : mlo * (a + b) ≤ (a - b) * 30000 := Nat.div_mul_le_self _ _
    have h2 : ((mlo * (a + b) : Nat) : ℝ) ≤ (((a - b) * 30000 : Nat) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hba] at h2
    push_cast at h2
    linarith
  have huhi_ge : u ≤ (mhi : ℝ) / 30000 := by
    dsimp [mhi]
    split_ifs with h
    · dsimp [u]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have h1 : (a - b) * 30000 < (mlo + 1) * (a + b) := by
        have hlt := Nat.lt_div_mul_add (a := (a - b) * 30000) (b := a + b) (by omega)
        dsimp [mlo]
        linarith
      have h2 : (((a - b) * 30000 : Nat) : ℝ) ≤ (((mlo + 1) * (a + b) : Nat) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt h1)
      rw [Nat.cast_mul, Nat.cast_sub hba, Nat.cast_mul, Nat.cast_add] at h2
      push_cast at h2 ⊢
      linarith
    · have : ((10000 : Nat) : ℝ) / 30000 = 1 / 3 := by norm_num
      rw [this]
      exact hu1
  have huhi_le : (mhi : ℝ) / 30000 ≤ 1 / 3 := by
    have : mhi ≤ 10000 := by dsimp [mhi]; split_ifs <;> omega
    have hR : (mhi : ℝ) ≤ 10000 := Nat.cast_le.mpr this
    linarith
  have hulo_0 : 0 ≤ (mlo : ℝ) / 30000 := by positivity
  have huhi_0 : 0 ≤ (mhi : ℝ) / 30000 := by positivity
  have hmono_log : ∀ v1 v2 : ℝ, 0 ≤ v1 → v1 ≤ v2 → v2 ≤ 1 / 3 →
      Real.log ((1 + v1) / (1 - v1)) ≤ Real.log ((1 + v2) / (1 - v2)) := by
    intro v1 v2 hv1 hv12 hv2
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlo_ab : 2 * ((mlo : ℝ) / 30000 + ((mlo : ℝ) / 30000) ^ 3 / 3 + ((mlo : ℝ) / 30000) ^ 5 / 5) ≤
      Real.log ((a : ℝ) / (b : ℝ)) := by
    rw [hab_u]
    exact (log_ratio_bounds ((mlo : ℝ) / 30000) hulo_0 (hulo_le.trans hu1)).1.trans
      (hmono_log _ _ hulo_0 hulo_le hu1)
  have hhi_ab : Real.log ((a : ℝ) / (b : ℝ)) ≤
      2 * ((mhi : ℝ) / 30000 + ((mhi : ℝ) / 30000) ^ 3 / 3 + ((mhi : ℝ) / 30000) ^ 5 / 5) +
      (9 / 28) * ((mhi : ℝ) / 30000) ^ 7 := by
    rw [hab_u]
    exact (hmono_log _ _ hu0 huhi_ge huhi_le).trans
      (log_ratio_bounds ((mhi : ℝ) / 30000) huhi_0 huhi_le).2
  set m2 := mlo * mlo; set m3 := m2 * mlo; set m5 := m3 * m2
  set loX : Nat := (200 * mlo) / 3 + (2 * m3) / 81000000 + (2 * m5) / 121500000000000000
  set h2 := mhi * mhi; set h3 := h2 * mhi; set h5 := h3 * h2; set h7 := h5 * h2
  set hiX : Nat := (200 * mhi + 2) / 3
    + (2 * h3 + 80999999) / 81000000
    + (2 * h5 + 121499999999999999) / 121500000000000000
    + (h7 + 68039999999999999999999999) / 68040000000000000000000000
  have hloX_le : (loX : ℝ) / 1000000 ≤
      2 * ((mlo : ℝ) / 30000 + ((mlo : ℝ) / 30000) ^ 3 / 3 + ((mlo : ℝ) / 30000) ^ 5 / 5) := by
    have t1 := nat_div_le_real (200 * mlo) 3 (by norm_num)
    have t3 := nat_div_le_real (2 * m3) 81000000 (by norm_num)
    have t5 := nat_div_le_real (2 * m5) 121500000000000000 (by norm_num)
    have hm3 : (m3 : ℝ) = (mlo : ℝ) ^ 3 := by dsimp [m3, m2]; push_cast; ring
    have hm5 : (m5 : ℝ) = (mlo : ℝ) ^ 5 := by dsimp [m5, m3, m2]; push_cast; ring
    dsimp [loX]
    push_cast at t1 t3 t5 ⊢
    rw [hm3] at t3; rw [hm5] at t5
    linarith
  have hhiX_ge : 2 * ((mhi : ℝ) / 30000 + ((mhi : ℝ) / 30000) ^ 3 / 3 + ((mhi : ℝ) / 30000) ^ 5 / 5) +
      (9 / 28) * ((mhi : ℝ) / 30000) ^ 7 ≤ (hiX : ℝ) / 1000000 := by
    have t1 := real_le_nat_cdiv (200 * mhi) 3 (by norm_num)
    have t3 := real_le_nat_cdiv (2 * h3) 81000000 (by norm_num)
    have t5 := real_le_nat_cdiv (2 * h5) 121500000000000000 (by norm_num)
    have t7 := real_le_nat_cdiv h7 68040000000000000000000000 (by norm_num)
    have hh3 : (h3 : ℝ) = (mhi : ℝ) ^ 3 := by dsimp [h3, h2]; push_cast; ring
    have hh5 : (h5 : ℝ) = (mhi : ℝ) ^ 5 := by dsimp [h5, h3, h2]; push_cast; ring
    have hh7 : (h7 : ℝ) = (mhi : ℝ) ^ 7 := by dsimp [h7, h5, h3, h2]; push_cast; ring
    dsimp [hiX]
    push_cast at t1 t3 t5 t7 ⊢
    rw [hh3] at t3; rw [hh5] at t5; rw [hh7] at t7
    linarith
  have hln2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  have hdef : logBoundsInt num den =
      if k >= 0 then ((loX : Int) + k * 693147, (hiX : Int) + k * 693148)
      else ((loX : Int) + k * 693148, (hiX : Int) + k * 693147) := by
    dsimp only [logBoundsInt]
    rw [hred_eq]
  rw [hdef, hlog_split]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkl := mul_le_mul_of_nonneg_left hln2_lo hkR
    have hkh := mul_le_mul_of_nonneg_left hln2_hi hkR
    constructor
    · push_cast; linarith only [hloX_le, hlo_ab, hkl]
    · push_cast; linarith only [hhiX_ge, hhi_ab, hkh]
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
    have hkl := mul_le_mul_of_nonpos_left hln2_hi hkR
    have hkh := mul_le_mul_of_nonpos_left hln2_lo hkR
    constructor
    · push_cast; linarith only [hloX_le, hlo_ab, hkl]
    · push_cast; linarith only [hhiX_ge, hhi_ab, hkh]

private lemma hd_pow_div (n : Nat) (c t : ℝ) :
    HasDerivAt (fun s => s ^ (n + 1) / c) (((n + 1 : Nat) : ℝ) * t ^ n / c) t := by
  simpa using hd_cdiv (hasDerivAt_pow (n + 1) t) c

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t :=
    antideriv_nonneg (f' := fun t => 1 - Real.cos t) (by simp)
      (fun t => hd_sub (hasDerivAt_id' t) (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t])
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    antideriv_nonneg (f' := fun t => t - Real.sin t) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_cos t)
          (hd_sub (hasDerivAt_const t (1 : ℝ)) (hd_pow_div 1 2 t)) using 1
        push_cast; ring)
      (fun t ht => h1 t ht)
  linarith [h2 x hx]

private lemma cos_ge_taylor14 (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht => by
    linarith [cos_ge_one_sub_sq_div_two t ht]
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    antideriv_nonneg (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_sin t)
          (hd_sub (hasDerivAt_id' t) (hd_pow_div 2 6 t)) using 1
        push_cast; ring)
      (fun t ht => h2 t ht)
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    antideriv_nonneg (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ)) (hd_pow_div 1 2 t))
          (hd_pow_div 3 24 t)) (Real.hasDerivAt_cos t) using 1
        push_cast; ring)
      (fun t ht => h3 t ht)
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    antideriv_nonneg (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hasDerivAt_id' t) (hd_pow_div 2 6 t))
          (hd_pow_div 4 120 t)) (Real.hasDerivAt_sin t) using 1
        push_cast; ring)
      (fun t ht => h4 t ht)
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    antideriv_nonneg (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_cos t)
          (hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ)) (hd_pow_div 1 2 t))
            (hd_pow_div 3 24 t)) (hd_pow_div 5 720 t)) using 1
        push_cast; ring)
      (fun t ht => h5 t ht)
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    antideriv_nonneg (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_sin t)
          (hd_sub (hd_add (hd_sub (hasDerivAt_id' t) (hd_pow_div 2 6 t))
            (hd_pow_div 4 120 t)) (hd_pow_div 6 5040 t)) using 1
        push_cast; ring)
      (fun t ht => h6 t ht)
  have h8 : ∀ t, 0 ≤ t → 0 ≤
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    antideriv_nonneg (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ))
          (hd_pow_div 1 2 t)) (hd_pow_div 3 24 t))
          (hd_pow_div 5 720 t)) (hd_pow_div 7 40320 t))
          (Real.hasDerivAt_cos t) using 1
        push_cast; ring)
      (fun t ht => h7 t ht)
  have h9 : ∀ t, 0 ≤ t → 0 ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    antideriv_nonneg (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_id' t)
          (hd_pow_div 2 6 t)) (hd_pow_div 4 120 t))
          (hd_pow_div 6 5040 t)) (hd_pow_div 8 362880 t))
          (Real.hasDerivAt_sin t) using 1
        push_cast; ring)
      (fun t ht => h8 t ht)
  have h10 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) :=
    antideriv_nonneg (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_cos t)
          (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ))
            (hd_pow_div 1 2 t)) (hd_pow_div 3 24 t))
            (hd_pow_div 5 720 t)) (hd_pow_div 7 40320 t))
            (hd_pow_div 9 3628800 t)) using 1
        push_cast; ring)
      (fun t ht => h9 t ht)
  have h11 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) :=
    antideriv_nonneg (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_sin t)
          (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_id' t)
            (hd_pow_div 2 6 t)) (hd_pow_div 4 120 t))
            (hd_pow_div 6 5040 t)) (hd_pow_div 8 362880 t))
            (hd_pow_div 10 39916800 t)) using 1
        push_cast; ring)
      (fun t ht => h10 t ht)
  have h12 : ∀ t, 0 ≤ t → 0 ≤
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
        t ^ 12 / 479001600) - Real.cos t :=
    antideriv_nonneg (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800)) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ))
          (hd_pow_div 1 2 t)) (hd_pow_div 3 24 t))
          (hd_pow_div 5 720 t)) (hd_pow_div 7 40320 t))
          (hd_pow_div 9 3628800 t)) (hd_pow_div 11 479001600 t))
          (Real.hasDerivAt_cos t) using 1
        push_cast; ring)
      (fun t ht => h11 t ht)
  have h13 : ∀ t, 0 ≤ t → 0 ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
        t ^ 13 / 6227020800) - Real.sin t :=
    antideriv_nonneg (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t) (by simp)
      (fun t => by
        convert hd_sub (hd_add (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_id' t)
          (hd_pow_div 2 6 t)) (hd_pow_div 4 120 t))
          (hd_pow_div 6 5040 t)) (hd_pow_div 8 362880 t))
          (hd_pow_div 10 39916800 t)) (hd_pow_div 12 6227020800 t))
          (Real.hasDerivAt_sin t) using 1
        push_cast; ring)
      (fun t ht => h12 t ht)
  have h14 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
        t ^ 12 / 479001600 - t ^ 14 / 87178291200) :=
    antideriv_nonneg (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t) (by simp)
      (fun t => by
        convert hd_sub (Real.hasDerivAt_cos t)
          (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hd_add (hd_sub (hasDerivAt_const t (1 : ℝ))
            (hd_pow_div 1 2 t)) (hd_pow_div 3 24 t))
            (hd_pow_div 5 720 t)) (hd_pow_div 7 40320 t))
            (hd_pow_div 9 3628800 t)) (hd_pow_div 11 479001600 t))
            (hd_pow_div 13 87178291200 t)) using 1
        push_cast; ring)
      (fun t ht => h13 t ht)
  linarith [h14 x hx]

-- ============================================================
-- Section 2: Step 4 Definitions and Target Theorem 1
-- ============================================================

noncomputable def gEps (s : ℝ) : ℝ :=
  (3 / 20 : ℝ) * s ^ 2 + (51 / 50) * s ^ 4 - (26 / 25) * s ^ 6 +
    (17 / 20) * (s ^ 2 * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2)

noncomputable def hEps (s : ℝ) : ℝ :=
  (51 / 40 : ℝ) * s * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
    (121 / 100) * s - (51 / 20) * s ^ 3 + (91 / 50) * s ^ 5 -
    (17 / 20) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2)

private lemma gEps_neg (s : ℝ) : gEps (-s) = gEps s := by
  unfold gEps; ring

private lemma hEps_neg (s : ℝ) : hEps (-s) = -hEps s := by
  unfold hEps; rw [neg_sq]; ring

private lemma sqrt_add_sq_le (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ 3 / 8 + (2 / 3) * (a ^ 2 + b ^ 2) := by
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsq : (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hnonneg
  nlinarith [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - 3 / 4)]

private def sqInt : Int → Int
  | Int.ofNat n => ((n * n : Nat) : Int)
  | Int.negSucc n => (((n + 1) * (n + 1) : Nat) : Int)

private lemma sqInt_eq (z : Int) : sqInt z = z * z := by
  cases z with
  | ofNat n => simp [sqInt]
  | negSucc n => simp [sqInt, Int.negSucc_eq]; ring

private def mulScaleLo (p q D : Nat) : Int → Int
  | Int.ofNat n => fdiv ((p : Int) * (n : Int)) (D : Int)
  | Int.negSucc n => fdiv ((q : Int) * Int.negSucc n) (D : Int)

private def mulScaleHi (p q D : Nat) : Int → Int
  | Int.ofNat n => cdiv ((q : Int) * (n : Int)) (D : Int)
  | Int.negSucc n => cdiv ((p : Int) * Int.negSucc n) (D : Int)

private lemma mulScaleLo_le (p q D : Nat) (hD : (0 : Int) < (D : Int)) (z : Int) (s v : ℝ)
    (hs0 : 0 ≤ s) (hsa : (p : ℝ) / (D : ℝ) ≤ s) (hsb : s ≤ (q : ℝ) / (D : ℝ))
    (hz : (z : ℝ) / 1000000 ≤ v) :
    (mulScaleLo p q D z : ℝ) / 1000000 ≤ s * v := by
  cases z with
  | ofNat n =>
    dsimp only [mulScaleLo]
    have hf := fdiv_le_div ((p : Int) * (n : Int)) (D : Int) hD
    have hn0 : (0 : ℝ) ≤ ((n : Int) : ℝ) := by exact_mod_cast Int.natCast_nonneg n
    have hmul : ((p : ℝ) / (D : ℝ)) * (((n : Int) : ℝ) / 1000000) ≤ s * v :=
      mul_le_mul hsa hz (div_nonneg hn0 (by norm_num)) hs0
    have heq : (((p : Int) * (n : Int) : Int) : ℝ) / ((D : Int) : ℝ) / 1000000 =
        ((p : ℝ) / (D : ℝ)) * (((n : Int) : ℝ) / 1000000) := by push_cast; ring
    linarith only [hf, hmul, heq]
  | negSucc n =>
    dsimp only [mulScaleLo]
    have hf := fdiv_le_div ((q : Int) * Int.negSucc n) (D : Int) hD
    have hn0 : ((Int.negSucc n : Int) : ℝ) ≤ 0 := by
      rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul1 : ((q : ℝ) / (D : ℝ)) * (((Int.negSucc n : Int) : ℝ) / 1000000) ≤
        s * (((Int.negSucc n : Int) : ℝ) / 1000000) :=
      mul_le_mul_of_nonpos_right hsb (div_nonpos_of_nonpos_of_nonneg hn0 (by norm_num))
    have hmul2 : s * (((Int.negSucc n : Int) : ℝ) / 1000000) ≤ s * v :=
      mul_le_mul_of_nonneg_left hz hs0
    have heq : (((q : Int) * Int.negSucc n : Int) : ℝ) / ((D : Int) : ℝ) / 1000000 =
        ((q : ℝ) / (D : ℝ)) * (((Int.negSucc n : Int) : ℝ) / 1000000) := by push_cast; ring
    linarith only [hf, hmul1, hmul2, heq]

private lemma mulScaleHi_ge (p q D : Nat) (hD : (0 : Int) < (D : Int)) (z : Int) (s v : ℝ)
    (hs0 : 0 ≤ s) (hsa : (p : ℝ) / (D : ℝ) ≤ s) (hsb : s ≤ (q : ℝ) / (D : ℝ))
    (hz : v ≤ (z : ℝ) / 1000000) :
    s * v ≤ (mulScaleHi p q D z : ℝ) / 1000000 := by
  cases z with
  | ofNat n =>
    dsimp only [mulScaleHi]
    have hc := div_le_cdiv ((q : Int) * (n : Int)) (D : Int) hD
    have hn0 : (0 : ℝ) ≤ ((n : Int) : ℝ) := by exact_mod_cast Int.natCast_nonneg n
    have hmul1 : s * v ≤ s * (((n : Int) : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left hz hs0
    have hmul2 : s * (((n : Int) : ℝ) / 1000000) ≤ ((q : ℝ) / (D : ℝ)) * (((n : Int) : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_right hsb (div_nonneg hn0 (by norm_num))
    have heq : (((q : Int) * (n : Int) : Int) : ℝ) / ((D : Int) : ℝ) / 1000000 =
        ((q : ℝ) / (D : ℝ)) * (((n : Int) : ℝ) / 1000000) := by push_cast; ring
    linarith only [hc, hmul1, hmul2, heq]
  | negSucc n =>
    dsimp only [mulScaleHi]
    have hc := div_le_cdiv ((p : Int) * Int.negSucc n) (D : Int) hD
    have hn0 : ((Int.negSucc n : Int) : ℝ) ≤ 0 := by
      rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul1 : s * v ≤ s * (((Int.negSucc n : Int) : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left hz hs0
    have hmul2 : s * (((Int.negSucc n : Int) : ℝ) / 1000000) ≤
        ((p : ℝ) / (D : ℝ)) * (((Int.negSucc n : Int) : ℝ) / 1000000) :=
      mul_le_mul_of_nonpos_right hsa (div_nonpos_of_nonpos_of_nonneg hn0 (by norm_num))
    have heq : (((p : Int) * Int.negSucc n : Int) : ℝ) / ((D : Int) : ℝ) / 1000000 =
        ((p : ℝ) / (D : ℝ)) * (((Int.negSucc n : Int) : ℝ) / 1000000) := by push_cast; ring
    linarith only [hc, hmul1, hmul2, heq]

private def step4GHi (p d : Nat) : Int :=
  let S : Nat := 1000000
  let D : Nat := 2 ^ d
  let D2 := D * D; let D4 := D2 * D2; let D6 := D4 * D2
  let q := p + 1
  let q2 := q * q; let q4 := q2 * q2
  let p2 := p * p; let p3 := p2 * p; let p6 := p3 * p3
  ((150000 * q2 + D2 - 1) / D2 : Nat)
    + ((1020000 * q4 + D4 - 1) / D4 : Nat)
    - ((1040000 * p6) / D6 : Nat)
    + ((850000 * q2 + q2 * S + D2 - 1) / (q2 * S + D2) : Nat)

private def step4TLogLo (p d : Nat) : Int :=
  let S : Nat := 1000000
  let D : Nat := 2 ^ d
  let D2 := D * D
  fdiv (51 * mulScaleLo p (p + 1) D (logBoundsInt (p * p * S + D2) (D2 * S)).1) 40

private def step4TLogHi (p d : Nat) : Int :=
  let S : Nat := 1000000
  let D : Nat := 2 ^ d
  let D2 := D * D
  let q := p + 1
  cdiv (51 * mulScaleHi p q D (logBoundsInt (q * q * S + D2) (D2 * S)).2) 40

private def step4RatLo (p d : Nat) : Nat :=
  let S : Nat := 1000000
  let D : Nat := 2 ^ d
  let D2 := D * D
  let q := p + 1
  (850000 * p * D) / (q * q * S + D2)

private def step4RatHi (p d : Nat) : Nat :=
  let S : Nat := 1000000
  let D : Nat := 2 ^ d
  let D2 := D * D
  let q := p + 1
  let raw := (850000 * q * D + p * p * S + D2 - 1) / (p * p * S + D2)
  if raw <= 425 then raw else 425

private def step4HLo (p d : Nat) : Int :=
  let D : Nat := 2 ^ d
  let D2 := D * D; let D3 := D2 * D; let D5 := D3 * D2
  let q := p + 1; let q3 := q * q * q
  let p2 := p * p; let p5 := p2 * p2 * p
  step4TLogLo p d + ((1210000 * p) / D : Nat) - ((2550000 * q3 + D3 - 1) / D3 : Nat) +
    ((1820000 * p5) / D5 : Nat) - (step4RatHi p d : Int)

private def step4HHi (p d : Nat) : Int :=
  let D : Nat := 2 ^ d
  let D2 := D * D; let D3 := D2 * D; let D5 := D3 * D2
  let q := p + 1; let q2 := q * q; let q5 := q2 * q2 * q
  let p3 := p * p * p
  step4TLogHi p d + ((1210000 * q + D - 1) / D : Nat) - ((2550000 * p3) / D3 : Nat) +
    ((1820000 * q5 + D5 - 1) / D5 : Nat) - (step4RatLo p d : Int)

private def checkStep4Core (gHi hLo hHi : Int) : Bool :=
  (3000000 * gHi + 2 * sqInt hLo <= 876000000000) &&
  (3000000 * gHi + 2 * sqInt hHi <= 876000000000)

private def checkStep4Int (p d : Nat) : Bool :=
  checkStep4Core (step4GHi p d) (step4HLo p d) (step4HHi p d)

private def verifyStep4 (p d fuel : Nat) : Bool :=
  if checkStep4Int p d then true
  else match fuel with
    | 0 => false
    | fuel' + 1 => verifyStep4 (2 * p) (d + 1) fuel' && verifyStep4 (2 * p + 1) (d + 1) fuel'

private theorem step4_check : verifyStep4 0 0 12 = true := by decide

private lemma step4_log_range_ok (x2 D2 : Nat) (hD2 : 0 < D2) (hx : x2 ≤ D2) :
    x2 * 1000000 + D2 < D2 * 1000000 * 2 ^ 25 ∧
    D2 * 1000000 ≤ (x2 * 1000000 + D2) * 2 ^ 24 := by
  have h1 : x2 * 1000000 ≤ D2 * 1000000 := Nat.mul_le_mul_right 1000000 hx
  have h2 : D2 * 1000000 ≤ D2 * 2 ^ 24 := Nat.mul_le_mul_left D2 (by norm_num)
  have h3 : D2 * 2 ^ 24 ≤ (x2 * 1000000 + D2) * 2 ^ 24 := Nat.mul_le_mul_right (2 ^ 24) (Nat.le_add_left _ _)
  have h4 : D2 * 1000000 + D2 < D2 * (1000000 * 2 ^ 25) := by
    have hc : 1000001 < 1000000 * 2 ^ 25 := by norm_num
    have hmul : D2 * 1000001 < D2 * (1000000 * 2 ^ 25) := Nat.mul_lt_mul_of_pos_left hc hD2
    have heq : D2 * 1000000 + D2 = D2 * 1000001 := by ring
    rw [heq]; exact hmul
  refine ⟨?_, le_trans h2 h3⟩
  rw [Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.add_le_add_right h1 D2) h4

private lemma step4_g_bound (p d : Nat) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    gEps s ≤ (step4GHi p d : ℝ) / 1000000 := by
  unfold step4GHi
  dsimp only
  set S : Nat := 1000000
  set D : Nat := 2 ^ d
  set D2 := D * D; set D4 := D2 * D2; set D6 := D4 * D2
  set q := p + 1; set q2 := q * q; set q4 := q2 * q2
  set p2 := p * p; set p3 := p2 * p; set p6 := p3 * p3
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  set a : ℝ := (p : ℝ) / (D : ℝ)
  set b : ℝ := (q : ℝ) / (D : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hsa : a ≤ s := by simpa [a, D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ b := by simpa [b, q, D] using hs2
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hD4pos : 0 < D4 := Nat.mul_pos hD2pos hD2pos
  have hD6pos : 0 < D6 := Nat.mul_pos hD4pos hD2pos
  have hD2R : (D2 : ℝ) = (D : ℝ) ^ 2 := by dsimp [D2]; push_cast; ring
  have hD4R : (D4 : ℝ) = (D : ℝ) ^ 4 := by dsimp [D4, D2]; push_cast; ring
  have hD6R : (D6 : ℝ) = (D : ℝ) ^ 6 := by dsimp [D6, D4, D2]; push_cast; ring
  have hp6R : (p6 : ℝ) = (p : ℝ) ^ 6 := by dsimp [p6, p3, p2]; push_cast; ring
  have hq2R : (q2 : ℝ) = (q : ℝ) ^ 2 := by dsimp [q2]; push_cast; ring
  have hq4R : (q4 : ℝ) = (q : ℝ) ^ 4 := by dsimp [q4, q2]; push_cast; ring
  have hs2_le : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs0 hsb 2
  have hs4_le : s ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hs0 hsb 4
  have ha6_le : a ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ ha0 hsa 6
  have hrat_g : (s ^ 2 * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
      (b ^ 2 * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs2_le]
  have hrat_g_eq : (17 / 20 : ℝ) * ((b ^ 2 * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2)) =
      ((850000 * q2 : Nat) : ℝ) / ((q2 * S + D2 : Nat) : ℝ) / 1000000 := by
    dsimp [b, S]; push_cast; rw [hq2R, hD2R]
    have hne1 : ((q : ℝ) / (D : ℝ)) ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
    have hne2 : (q : ℝ) ^ 2 * 1000000 + (D : ℝ) ^ 2 ≠ 0 := by positivity
    have hne3 : (D : ℝ) ≠ 0 := ne_of_gt hDR
    field_simp [hne1, hne2, hne3]; ring
  have hg1 := real_le_nat_cdiv (150000 * q2) D2 hD2pos
  have hg2 := real_le_nat_cdiv (1020000 * q4) D4 hD4pos
  have hg3 := nat_div_le_real (1040000 * p6) D6 hD6pos
  have hg4 := real_le_nat_cdiv (850000 * q2) (q2 * S + D2) (Nat.add_pos_right _ hD2pos)
  rw [← Nat.add_assoc] at hg4
  have h1 : (3 / 20 : ℝ) * b ^ 2 = ((150000 * q2 : Nat) : ℝ) / (D2 : ℝ) / 1000000 := by
    dsimp [b]; push_cast; rw [hq2R, hD2R]; field_simp [ne_of_gt hDR]; ring
  have h2 : (51 / 50 : ℝ) * b ^ 4 = ((1020000 * q4 : Nat) : ℝ) / (D4 : ℝ) / 1000000 := by
    dsimp [b]; push_cast; rw [hq4R, hD4R]; field_simp [ne_of_gt hDR]; ring
  have h3 : (26 / 25 : ℝ) * a ^ 6 = ((1040000 * p6 : Nat) : ℝ) / (D6 : ℝ) / 1000000 := by
    dsimp [a]; push_cast; rw [hp6R, hD6R]; field_simp [ne_of_gt hDR]; ring
  unfold gEps
  have hg_step : (3 / 20 : ℝ) * s ^ 2 + 51 / 50 * s ^ 4 - 26 / 25 * s ^ 6 +
      17 / 20 * (s ^ 2 * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
      (3 / 20 : ℝ) * b ^ 2 + 51 / 50 * b ^ 4 - 26 / 25 * a ^ 6 +
      17 / 20 * ((b ^ 2 * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2)) := by
    have : 17 / 20 * (s ^ 2 * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) =
        17 / 20 * ((s ^ 2 * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2)) := by ring
    rw [this]; linarith only [hs2_le, hs4_le, ha6_le, hrat_g]
  rw [Int.cast_add, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  linarith only [hg_step, h1, h2, h3, hrat_g_eq, hg1, hg2, hg3, hg4]

private lemma step4_tlog_lo_le (p d : Nat) (hp : p + 1 ≤ 2 ^ d) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    (step4TLogLo p d : ℝ) / 1000000 ≤ (51 / 40 : ℝ) * s * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
  unfold step4TLogLo
  dsimp only
  set S : Nat := 1000000
  set D : Nat := 2 ^ d
  set D2 := D * D
  set q := p + 1
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hDint : (0 : Int) < (D : Int) := Int.natCast_pos.mpr hDpos
  have ha0 : 0 ≤ (p : ℝ) / (D : ℝ) := by positivity
  have hsa : (p : ℝ) / (D : ℝ) ≤ s := by simpa [D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ (q : ℝ) / (D : ℝ) := by simpa [q, D] using hs2
  have hD2R : (D2 : ℝ) = (D : ℝ) ^ 2 := by dsimp [D2]; push_cast; ring
  have hp2_le_D2 : p * p ≤ D2 := Nat.mul_le_mul (by omega) (by omega)
  have hrng := step4_log_range_ok (p * p) D2 hD2pos hp2_le_D2
  have hlog := logBoundsInt_sound (p * p * S + D2) (D2 * S) (Nat.add_pos_right _ hD2pos) (Nat.mul_pos hD2pos (by norm_num)) hrng.1 hrng.2
  have hlog_eq : ((p * p * S + D2 : Nat) : ℝ) / ((D2 * S : Nat) : ℝ) = ((p : ℝ) / (D : ℝ)) ^ 2 + (1 / 1000 : ℝ) ^ 2 := by
    dsimp [S]; push_cast; rw [hD2R]; field_simp [ne_of_gt hDR]; ring
  have hlog_s : ((logBoundsInt (p * p * S + D2) (D2 * S)).1 : ℝ) / 1000000 ≤ Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
    have h1 := hlog.1; rw [hlog_eq] at h1
    exact h1.trans (Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num))
      (add_le_add (pow_le_pow_left₀ ha0 hsa 2) le_rfl))
  have hsl := mulScaleLo_le p q D hDint (logBoundsInt (p * p * S + D2) (D2 * S)).1 s
    (Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2)) hs0 hsa hsb hlog_s
  have hf := fdiv_le_div (51 * mulScaleLo p q D (logBoundsInt (p * p * S + D2) (D2 * S)).1) 40 (by norm_num)
  push_cast at hf
  linarith only [hf, hsl]

private lemma step4_tlog_hi_ge (p d : Nat) (hp : p + 1 ≤ 2 ^ d) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    (51 / 40 : ℝ) * s * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤ (step4TLogHi p d : ℝ) / 1000000 := by
  unfold step4TLogHi
  dsimp only
  set S : Nat := 1000000
  set D : Nat := 2 ^ d
  set D2 := D * D
  set q := p + 1
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hDint : (0 : Int) < (D : Int) := Int.natCast_pos.mpr hDpos
  have ha0 : 0 ≤ (p : ℝ) / (D : ℝ) := by positivity
  have hsa : (p : ℝ) / (D : ℝ) ≤ s := by simpa [D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ (q : ℝ) / (D : ℝ) := by simpa [q, D] using hs2
  have hD2R : (D2 : ℝ) = (D : ℝ) ^ 2 := by dsimp [D2]; push_cast; ring
  have hq2_le_D2 : q * q ≤ D2 := Nat.mul_le_mul hp hp
  have hrng := step4_log_range_ok (q * q) D2 hD2pos hq2_le_D2
  have hlog := logBoundsInt_sound (q * q * S + D2) (D2 * S) (Nat.add_pos_right _ hD2pos) (Nat.mul_pos hD2pos (by norm_num)) hrng.1 hrng.2
  have hlog_eq : ((q * q * S + D2 : Nat) : ℝ) / ((D2 * S : Nat) : ℝ) = ((q : ℝ) / (D : ℝ)) ^ 2 + (1 / 1000 : ℝ) ^ 2 := by
    dsimp [S]; push_cast; rw [hD2R]; field_simp [ne_of_gt hDR]; ring
  have hlog_s : Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤ ((logBoundsInt (q * q * S + D2) (D2 * S)).2 : ℝ) / 1000000 := by
    have h1 := hlog.2; rw [hlog_eq] at h1
    exact (Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg s) (by norm_num))
      (add_le_add (pow_le_pow_left₀ hs0 hsb 2) le_rfl)).trans h1
  have hsl := mulScaleHi_ge p q D hDint (logBoundsInt (q * q * S + D2) (D2 * S)).2 s
    (Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2)) hs0 hsa hsb hlog_s
  have hc := div_le_cdiv (51 * mulScaleHi p q D (logBoundsInt (q * q * S + D2) (D2 * S)).2) 40 (by norm_num)
  push_cast at hc
  linarith only [hc, hsl]

private lemma step4_rat_lo_le (p d : Nat) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    (step4RatLo p d : ℝ) / 1000000 ≤ (17 / 20 : ℝ) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
  unfold step4RatLo
  dsimp only
  set S : Nat := 1000000
  set D : Nat := 2 ^ d
  set D2 := D * D
  set q := p + 1
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hD2R : (D2 : ℝ) = (D : ℝ) ^ 2 := by dsimp [D2]; push_cast; ring
  set a : ℝ := (p : ℝ) / (D : ℝ)
  set b : ℝ := (q : ℝ) / (D : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hsa : a ≤ s := by simpa [a, D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ b := by simpa [b, q, D] using hs2
  have hspos : 0 < s ^ 2 + (1 / 1000 : ℝ) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (by norm_num)
  have h1 := nat_div_le_real (850000 * p * D) (q * q * S + D2) (Nat.add_pos_right _ hD2pos)
  have h2 : ((850000 * p * D : Nat) : ℝ) / ((q * q * S + D2 : Nat) : ℝ) / 1000000 =
      (17 / 20 : ℝ) * (a * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
    dsimp [a, b, S]; push_cast; rw [hD2R]
    have hne1 : (D : ℝ) ≠ 0 := ne_of_gt hDR
    have hne2 : (q : ℝ) * (q : ℝ) * 1000000 + (D : ℝ) ^ 2 ≠ 0 := by positivity
    have hne3 : ((q : ℝ) / (D : ℝ)) ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]; ring
  have h3 : (a * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
      (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) :=
    div_le_div₀ (mul_nonneg hs0 (by norm_num)) (mul_le_mul_of_nonneg_right hsa (by norm_num))
      hspos (add_le_add (pow_le_pow_left₀ hs0 hsb 2) le_rfl)
  have h4 : (17 / 20 : ℝ) * (a * (1 / 1000 : ℝ) ^ 2) / (b ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
      (17 / 20 : ℝ) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
    have : ∀ x y : ℝ, (17 / 20 : ℝ) * x / y = (17 / 20 : ℝ) * (x / y) := fun _ _ => by ring
    rw [this, this]; linarith only [h3]
  linarith only [h1, h2, h4]

private lemma step4_rat_hi_ge (p d : Nat) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    (17 / 20 : ℝ) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤ (step4RatHi p d : ℝ) / 1000000 := by
  unfold step4RatHi
  dsimp only
  set S : Nat := 1000000
  set D : Nat := 2 ^ d
  set D2 := D * D
  set q := p + 1
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hD2R : (D2 : ℝ) = (D : ℝ) ^ 2 := by dsimp [D2]; push_cast; ring
  set a : ℝ := (p : ℝ) / (D : ℝ)
  set b : ℝ := (q : ℝ) / (D : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hsa : a ≤ s := by simpa [a, D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ b := by simpa [b, q, D] using hs2
  have hspos : 0 < s ^ 2 + (1 / 1000 : ℝ) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (by norm_num)
  have hcap : (17 / 20 : ℝ) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
      (425 : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hspos (by norm_num)]
    have hsq : 0 ≤ (s - 1 / 1000) ^ 2 := sq_nonneg _
    have hid : (s - 1 / 1000) ^ 2 = s ^ 2 - s / 500 + 1 / 1000000 := by ring
    linarith only [hsq, hid]
  split_ifs
  · have h1 := real_le_nat_cdiv (850000 * q * D) (p * p * S + D2) (Nat.add_pos_right _ hD2pos)
    rw [← Nat.add_assoc] at h1
    have h2 : ((850000 * q * D : Nat) : ℝ) / ((p * p * S + D2 : Nat) : ℝ) / 1000000 =
        (17 / 20 : ℝ) * (b * (1 / 1000 : ℝ) ^ 2) / (a ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
      dsimp [a, b, S]; push_cast; rw [hD2R]
      have hne1 : (D : ℝ) ≠ 0 := ne_of_gt hDR
      have hne2 : (p : ℝ) * (p : ℝ) * 1000000 + (D : ℝ) ^ 2 ≠ 0 := by positivity
      have hne3 : ((p : ℝ) / (D : ℝ)) ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]; ring
    have hapos : 0 < a ^ 2 + (1 / 1000 : ℝ) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg a) (by norm_num)
    have h3 : (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
        (b * (1 / 1000 : ℝ) ^ 2) / (a ^ 2 + (1 / 1000 : ℝ) ^ 2) :=
      div_le_div₀ (mul_nonneg (hs0.trans hsb) (by norm_num)) (mul_le_mul_of_nonneg_right hsb (by norm_num))
        hapos (add_le_add (pow_le_pow_left₀ ha0 hsa 2) le_rfl)
    have h4 : (17 / 20 : ℝ) * (s * (1 / 1000 : ℝ) ^ 2) / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) ≤
        (17 / 20 : ℝ) * (b * (1 / 1000 : ℝ) ^ 2) / (a ^ 2 + (1 / 1000 : ℝ) ^ 2) := by
      have : ∀ x y : ℝ, (17 / 20 : ℝ) * x / y = (17 / 20 : ℝ) * (x / y) := fun _ _ => by ring
      rw [this, this]; linarith only [h3]
    linarith only [h1, h2, h4]
  · simpa using hcap

private lemma step4_h_lo_le (p d : Nat) (hp : p + 1 ≤ 2 ^ d) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    (step4HLo p d : ℝ) / 1000000 ≤ hEps s := by
  have htlog := step4_tlog_lo_le p d hp s hs1 hs2
  have hrat := step4_rat_hi_ge p d s hs1 hs2
  unfold step4HLo
  dsimp only
  set D : Nat := 2 ^ d
  set D2 := D * D; set D3 := D2 * D; set D5 := D3 * D2
  set q := p + 1; set q3 := q * q * q
  set p2 := p * p; set p5 := p2 * p2 * p
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hD3pos : 0 < D3 := Nat.mul_pos hD2pos hDpos
  have hD5pos : 0 < D5 := Nat.mul_pos hD3pos hD2pos
  set a : ℝ := (p : ℝ) / (D : ℝ)
  set b : ℝ := (q : ℝ) / (D : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hsa : a ≤ s := by simpa [a, D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ b := by simpa [b, q, D] using hs2
  have hD3R : (D3 : ℝ) = (D : ℝ) ^ 3 := by dsimp [D3, D2]; push_cast; ring
  have hD5R : (D5 : ℝ) = (D : ℝ) ^ 5 := by dsimp [D5, D3, D2]; push_cast; ring
  have hq3R : (q3 : ℝ) = (q : ℝ) ^ 3 := by dsimp [q3]; push_cast; ring
  have hp5R : (p5 : ℝ) = (p : ℝ) ^ 5 := by dsimp [p5, p2]; push_cast; ring
  have hb3 : s ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hs0 hsb 3
  have ha5 : a ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ ha0 hsa 5
  have c1l := nat_div_le_real (1210000 * p) D hDpos
  have c3h := real_le_nat_cdiv (2550000 * q3) D3 hD3pos
  have c5l := nat_div_le_real (1820000 * p5) D5 hD5pos
  have e1a : (121 / 100 : ℝ) * a = ((1210000 * p : Nat) : ℝ) / (D : ℝ) / 1000000 := by
    dsimp [a]; push_cast; ring
  have e3b : (51 / 20 : ℝ) * b ^ 3 = ((2550000 * q3 : Nat) : ℝ) / (D3 : ℝ) / 1000000 := by
    dsimp [b]; push_cast; rw [hq3R, hD3R]; field_simp [ne_of_gt hDR]; ring
  have e5a : (91 / 50 : ℝ) * a ^ 5 = ((1820000 * p5 : Nat) : ℝ) / (D5 : ℝ) / 1000000 := by
    dsimp [a]; push_cast; rw [hp5R, hD5R]; field_simp [ne_of_gt hDR]; ring
  rw [Int.cast_sub, Int.cast_add, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  unfold hEps
  linarith only [htlog, hsa, c1l, e1a, hb3, c3h, e3b, ha5, c5l, e5a, hrat]

private lemma step4_h_hi_ge (p d : Nat) (hp : p + 1 ≤ 2 ^ d) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    hEps s ≤ (step4HHi p d : ℝ) / 1000000 := by
  have htlog := step4_tlog_hi_ge p d hp s hs1 hs2
  have hrat := step4_rat_lo_le p d s hs1 hs2
  unfold step4HHi
  dsimp only
  set D : Nat := 2 ^ d
  set D2 := D * D; set D3 := D2 * D; set D5 := D3 * D2
  set q := p + 1; set q2 := q * q; set q5 := q2 * q2 * q
  set p3 := p * p * p
  have hDpos : 0 < D := Nat.pow_pos (by norm_num)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD2pos : 0 < D2 := Nat.mul_pos hDpos hDpos
  have hD3pos : 0 < D3 := Nat.mul_pos hD2pos hDpos
  have hD5pos : 0 < D5 := Nat.mul_pos hD3pos hD2pos
  set a : ℝ := (p : ℝ) / (D : ℝ)
  set b : ℝ := (q : ℝ) / (D : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hsa : a ≤ s := by simpa [a, D] using hs1
  have hs0 : 0 ≤ s := ha0.trans hsa
  have hsb : s ≤ b := by simpa [b, q, D] using hs2
  have hD3R : (D3 : ℝ) = (D : ℝ) ^ 3 := by dsimp [D3, D2]; push_cast; ring
  have hD5R : (D5 : ℝ) = (D : ℝ) ^ 5 := by dsimp [D5, D3, D2]; push_cast; ring
  have hp3R : (p3 : ℝ) = (p : ℝ) ^ 3 := by dsimp [p3]; push_cast; ring
  have hq5R : (q5 : ℝ) = (q : ℝ) ^ 5 := by dsimp [q5, q2]; push_cast; ring
  have ha3 : a ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ ha0 hsa 3
  have hb5 : s ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hs0 hsb 5
  have c1h := real_le_nat_cdiv (1210000 * q) D hDpos
  have c3l := nat_div_le_real (2550000 * p3) D3 hD3pos
  have c5h := real_le_nat_cdiv (1820000 * q5) D5 hD5pos
  have e1b : (121 / 100 : ℝ) * b = ((1210000 * q : Nat) : ℝ) / (D : ℝ) / 1000000 := by
    dsimp [b]; push_cast; ring
  have e3a : (51 / 20 : ℝ) * a ^ 3 = ((2550000 * p3 : Nat) : ℝ) / (D3 : ℝ) / 1000000 := by
    dsimp [a]; push_cast; rw [hp3R, hD3R]; field_simp [ne_of_gt hDR]; ring
  have e5b : (91 / 50 : ℝ) * b ^ 5 = ((1820000 * q5 : Nat) : ℝ) / (D5 : ℝ) / 1000000 := by
    dsimp [b]; push_cast; rw [hq5R, hD5R]; field_simp [ne_of_gt hDR]; ring
  rw [Int.cast_sub, Int.cast_add, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  unfold hEps
  linarith only [htlog, hsb, c1h, e1b, ha3, c3l, e3a, hb5, c5h, e5b, hrat]

private lemma checkStep4Core_sound (gHi hLo hHi : Int)
    (hchk : checkStep4Core gHi hLo hHi = true)
    (gVal hVal : ℝ) (hg : gVal ≤ (gHi : ℝ) / 1000000)
    (hlo : (hLo : ℝ) / 1000000 ≤ hVal) (hhi : hVal ≤ (hHi : ℝ) / 1000000) :
    gVal + (2 / 3 : ℝ) * hVal ^ 2 ≤ 292 / 1000 := by
  unfold checkStep4Core at hchk
  rw [Bool.and_eq_true] at hchk
  have h1 : 3000000 * gHi + 2 * (hLo * hLo) ≤ 876000000000 := by
    have := of_decide_eq_true hchk.1
    rwa [sqInt_eq] at this
  have h2 : 3000000 * gHi + 2 * (hHi * hHi) ≤ 876000000000 := by
    have := of_decide_eq_true hchk.2
    rwa [sqInt_eq] at this
  have h1R : (3000000 : ℝ) * (gHi : ℝ) + 2 * (hLo : ℝ) ^ 2 ≤ 876000000000 := by
    have hR : ((3000000 * gHi + 2 * (hLo * hLo) : Int) : ℝ) ≤ (876000000000 : Int) :=
      Int.cast_le.mpr h1
    push_cast at hR
    have hsq : (hLo : ℝ) * (hLo : ℝ) = (hLo : ℝ) ^ 2 := (sq _).symm
    linarith only [hR, hsq]
  have h2R : (3000000 : ℝ) * (gHi : ℝ) + 2 * (hHi : ℝ) ^ 2 ≤ 876000000000 := by
    have hR : ((3000000 * gHi + 2 * (hHi * hHi) : Int) : ℝ) ≤ (876000000000 : Int) :=
      Int.cast_le.mpr h2
    push_cast at hR
    have hsq : (hHi : ℝ) * (hHi : ℝ) = (hHi : ℝ) ^ 2 := (sq _).symm
    linarith only [hR, hsq]
  rcases le_total 0 hVal with hp | hn
  · have hsq_le : hVal ^ 2 ≤ ((hHi : ℝ) / 1000000) ^ 2 := pow_le_pow_left₀ hp hhi 2
    have hdiv : ((hHi : ℝ) / 1000000) ^ 2 = (hHi : ℝ) ^ 2 / 1000000000000 := by ring
    linarith only [hg, hsq_le, h2R, hdiv]
  · have hneg : -hVal ≤ -((hLo : ℝ) / 1000000) := by linarith only [hlo]
    have hsq : (-hVal) ^ 2 ≤ (-((hLo : ℝ) / 1000000)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hn]) hneg 2
    have hdiv : (-((hLo : ℝ) / 1000000)) ^ 2 = (hLo : ℝ) ^ 2 / 1000000000000 := by ring
    have heq1 : (-hVal) ^ 2 = hVal ^ 2 := by ring
    linarith only [hg, hsq, heq1, h1R, hdiv]

private lemma checkStep4Int_sound (p d : Nat) (hp : p + 1 ≤ 2 ^ d)
    (hchk : checkStep4Int p d = true) (s : ℝ)
    (hs1 : (p : ℝ) / (2 ^ d : ℝ) ≤ s) (hs2 : s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ)) :
    gEps s + (2 / 3 : ℝ) * hEps s ^ 2 ≤ 292 / 1000 :=
  checkStep4Core_sound (step4GHi p d) (step4HLo p d) (step4HHi p d) hchk (gEps s) (hEps s)
    (step4_g_bound p d s hs1 hs2)
    (step4_h_lo_le p d hp s hs1 hs2)
    (step4_h_hi_ge p d hp s hs1 hs2)

private lemma verifyStep4_sound (fuel : Nat) :
    ∀ p d : Nat, p + 1 ≤ 2 ^ d → verifyStep4 p d fuel = true →
      ∀ s : ℝ, (p : ℝ) / (2 ^ d : ℝ) ≤ s → s ≤ ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ) →
        gEps s + (2 / 3 : ℝ) * hEps s ^ 2 ≤ 292 / 1000 := by
  induction fuel with
  | zero =>
    intro p d hp hv s hs1 hs2
    simp only [verifyStep4] at hv
    split_ifs at hv with hchk
    exact checkStep4Int_sound p d hp hchk s hs1 hs2
  | succ n ih =>
    intro p d hp hv s hs1 hs2
    simp only [verifyStep4] at hv
    split_ifs at hv with hchk
    · exact checkStep4Int_sound p d hp hchk s hs1 hs2
    · rw [Bool.and_eq_true] at hv
      have hmid : (((2 * p + 1 : Nat) : ℝ) / (2 ^ (d + 1) : ℝ)) ≤ s ∨
          s ≤ (((2 * p + 1 : Nat) : ℝ) / (2 ^ (d + 1) : ℝ)) := le_total _ _
      rcases hmid with hR | hL
      · apply ih (2 * p + 1) (d + 1) (by rw [pow_succ]; omega) hv.2 s hR
        have : (((2 * p + 1 + 1 : Nat) : ℝ) / (2 ^ (d + 1) : ℝ)) = ((p + 1 : Nat) : ℝ) / (2 ^ d : ℝ) := by
          push_cast; rw [pow_succ]; ring
        linarith
      · apply ih (2 * p) (d + 1) (by rw [pow_succ]; omega) hv.1 s _ hL
        have : ((2 * p : Nat) : ℝ) / (2 ^ (d + 1) : ℝ) = (p : ℝ) / (2 ^ d : ℝ) := by
          push_cast; rw [pow_succ]; ring
        linarith

private lemma step4_unit_bound (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    gEps s + (2 / 3 : ℝ) * hEps s ^ 2 ≤ 292 / 1000 := by
  apply verifyStep4_sound 12 0 0 (by norm_num) step4_check s
  · simp [hs0]
  · simp [hs1]

theorem step4_pointwise_bound (s1 s2 : ℝ) (hs1 : s1 ∈ Set.Icc (-1 : ℝ) 1) (hs2 : s2 ∈ Set.Icc (-1 : ℝ) 1) :
    gEps s1 + gEps s2 + Real.sqrt (hEps s1 ^ 2 + hEps s2 ^ 2) ≤ 959 / 1000 := by
  have h1 : gEps s1 + (2 / 3 : ℝ) * hEps s1 ^ 2 ≤ 292 / 1000 := by
    rcases le_total 0 s1 with hpos | hneg
    · exact step4_unit_bound s1 hpos hs1.2
    · have := step4_unit_bound (-s1) (by linarith) (by linarith [hs1.1])
      rw [gEps_neg, hEps_neg] at this
      simpa using this
  have h2 : gEps s2 + (2 / 3 : ℝ) * hEps s2 ^ 2 ≤ 292 / 1000 := by
    rcases le_total 0 s2 with hpos | hneg
    · exact step4_unit_bound s2 hpos hs2.2
    · have := step4_unit_bound (-s2) (by linarith) (by linarith [hs2.1])
      rw [gEps_neg, hEps_neg] at this
      simpa using this
  linarith [sqrt_add_sq_le (hEps s1) (hEps s2)]

-- ============================================================
-- Section 3: Step 5 Definitions and Target Theorem 2 (a0Fn_pos)
-- ============================================================

noncomputable def qFn (r : ℝ) : ℝ := 1 + (114 / 100 : ℝ) * r - (89 / 100) * r ^ 2 + (473 / 100) * r ^ 3
noncomputable def sFn (r : ℝ) : ℝ := -(33 / 100 : ℝ) - (56 / 100) * r - (36 / 100) * r ^ 2
noncomputable def bFn (r : ℝ) : ℝ := -(322 / 100 : ℝ) - (35 / 100) * r - (650 / 100) * r ^ 2
noncomputable def gamFn (r : ℝ) : ℝ := (225 / 100 : ℝ) - (540 / 100) * r + (106 / 100) * r ^ 2 - (69 / 100) * r ^ 3
noncomputable def gFn (r : ℝ) : ℝ := (1 - r) ^ 3 * qFn r
noncomputable def hFn (r : ℝ) : ℝ := (1 - r) ^ 3 * sFn r
noncomputable def betaFn (r : ℝ) : ℝ := (1 - r) ^ 2 * r * bFn r
noncomputable def wFn (r : ℝ) : ℝ := 4 * (1 - r ^ 2) * r
noncomputable def tlam : ℝ := 219 / 400

noncomputable def gDerivFn (r : ℝ) : ℝ :=
  -3 * (1 - r) ^ 2 * qFn r + (1 - r) ^ 3 * ((114 / 100 : ℝ) - 2 * (89 / 100) * r + 3 * (473 / 100) * r ^ 2)
noncomputable def hDerivFn (r : ℝ) : ℝ :=
  -3 * (1 - r) ^ 2 * sFn r + (1 - r) ^ 3 * (-(56 / 100 : ℝ) - 2 * (36 / 100) * r)
noncomputable def betaDerivFn (r : ℝ) : ℝ :=
  (-2 * (1 - r) * r + (1 - r) ^ 2) * bFn r + (1 - r) ^ 2 * r * (-(35 / 100 : ℝ) - 2 * (650 / 100) * r)
noncomputable def gamDerivFn (r : ℝ) : ℝ :=
  -(540 / 100 : ℝ) + 2 * (106 / 100) * r - 3 * (69 / 100) * r ^ 2

noncomputable def a1Fn (r : ℝ) : ℝ := (1 / 2 : ℝ) * (1 - r) * r * (bFn r) ^ 2
noncomputable def a0Fn (r : ℝ) : ℝ := -gamDerivFn r - a1Fn r
noncomputable def PFn (r x y2 : ℝ) : ℝ :=
  -betaDerivFn r - 2 * gamFn r * wFn r - (1 - r) ^ 2 * bFn r * (x * qFn r + 2 * (1 - y2) * sFn r)
noncomputable def CZFn (r x y2 : ℝ) : ℝ :=
  (gDerivFn r + tlam * wFn r) * x - (hDerivFn r + betaFn r * wFn r) * y2 +
    (1 - r) ^ 3 / (2 * r) * ((1 - x ^ 2) * (1 - (qFn r) ^ 2) - y2 * (1 + 4 * x * qFn r * sFn r + 4 * (1 - y2) * (sFn r) ^ 2))

noncomputable def PsiFn (r x y Z : ℝ) : ℝ :=
  (a0Fn r + a1Fn r * y ^ 2) * Z ^ 2 + (y * PFn r x (y ^ 2)) * Z + CZFn r x (y ^ 2)

noncomputable def LFn (r : ℝ) : ℝ :=
  Real.cos (min Real.pi (2 * Real.sqrt 2 * Real.log (1 / (1 - r))))

theorem a0Fn_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < a0Fn r := by
  by_cases h1 : r ≤ 1 / 2
  · set t : ℝ := 2 * r
    set u : ℝ := 1 - t
    have ht : 0 ≤ t := by linarith
    have hu : 0 ≤ u := by linarith
    have hid : a0Fn r - 1 / 10 = (53 / 10 : ℝ) * u ^ 6 + (281479 / 10000 : ℝ) * t * u ^ 5 + (627713 / 10000 : ℝ) * t ^ 2 * u ^ 4 + (11699707 / 160000 : ℝ) * t ^ 3 * u ^ 3 + (14684951 / 320000 : ℝ) * t ^ 4 * u ^ 2 + (558723 / 40000 : ℝ) * t ^ 5 * u + (32149 / 20000 : ℝ) * t ^ 6 := by
      unfold a0Fn gamDerivFn a1Fn bFn; dsimp [u, t]; ring
    have hnn : 0 ≤ a0Fn r - 1 / 10 := by rw [hid]; positivity
    linarith
  · by_cases h2 : r ≤ 3 / 4
    · set t : ℝ := 4 * r - 2
      set u : ℝ := 1 - t
      have ht : 0 ≤ t := by linarith
      have hu : 0 ≤ u := by linarith
      have hid : a0Fn r - 1 / 10 = (32149 / 20000 : ℝ) * u ^ 6 + (598641 / 80000 : ℝ) * t * u ^ 5 + (17080031 / 1280000 : ℝ) * t ^ 2 * u ^ 4 + (14153399 / 1280000 : ℝ) * t ^ 3 * u ^ 3 + (5153581 / 1280000 : ℝ) * t ^ 4 * u ^ 2 + (108269 / 204800 : ℝ) * t ^ 5 * u + (1980637 / 20480000 : ℝ) * t ^ 6 := by
        unfold a0Fn gamDerivFn a1Fn bFn; dsimp [u, t]; ring
      have hnn : 0 ≤ a0Fn r - 1 / 10 := by rw [hid]; positivity
      linarith
    · set t : ℝ := 4 * r - 3
      set u : ℝ := 1 - t
      have ht : 0 ≤ t := by linarith
      have hu : 0 ≤ u := by linarith
      have hid : a0Fn r - 1 / 10 = (1980637 / 20480000 : ℝ) * u ^ 6 + (1617593 / 2560000 : ℝ) * t * u ^ 5 + (23256629 / 5120000 : ℝ) * t ^ 2 * u ^ 4 + (19814369 / 1280000 : ℝ) * t ^ 3 * u ^ 3 + (7855159 / 320000 : ℝ) * t ^ 4 * u ^ 2 + (1465551 / 80000 : ℝ) * t ^ 5 * u + (21 / 4 : ℝ) * t ^ 6 := by
        unfold a0Fn gamDerivFn a1Fn bFn; dsimp [u, t]; ring
      have hnn : 0 ≤ a0Fn r - 1 / 10 := by rw [hid]; positivity
      linarith

-- ============================================================
-- Section 4: Step 5 Polynomial & Bernstein Machinery
-- ============================================================

private def N_00 : List Int := [0, (-2462400000000), 11236747200000, (-30456896336000), 56573595056000, (-55955679584000), 5420500400000, 93298524281000, (-262008991278000), 515047089755000, (-834544025040000), 1085216120211000, (-1080124891590000), 807729109925000, (-403494305500000), 94525502500000]
private def N_10 : List Int := [0, (-187445145600000000), 210209765068800000, 2814816460953600000, (-10852090850995200000), 20590138440000000000, (-32038739407987200000), 49701825144230400000, (-67644065803046400000), 74570782432896000000, (-65686439790720000000), 39709630771200000000, (-11188622016000000000)]
private def N_20 : List Int := [0, 2462400000000, (-11236747200000), 30456896336000, (-56573595056000), 55955679584000, (-5420500400000), (-93298524281000), 262008991278000, (-515047089755000), 834544025040000, (-1085216120211000), 1080124891590000, (-807729109925000), 403494305500000, (-94525502500000)]
private def N_01 : List Int := [(-1550448000000), 4103195200000, (-4149084000000), (-49423988064000), 277493870344000, (-463015291816000), 111064092000000, 417542672119000, (-498043446722000), 235074771445000, 451830614040000, (-1255636393211000), 1539122503590000, (-1477291869925000), 1027104305500000, (-314225502500000)]
private def N_11 : List Int := [51321600000000, (-103167936000000), 466650604800000, (-1709189193600000), 2952856598400000, (-2146103085600000), (-2810712592800000), 8220824359200000, (-7663694680800000), (-2069608507200000), 21367428796800000, (-29517335553600000), 16223948438400000, (-4485148128000000), 1221929280000000]
private def N_21 : List Int := [0, (-2256974997258240000000), 8537253250498560000000, (-20717939471523840000000), 41648289363394560000000, (-60361608213872640000000), 66909064731033600000000, (-60358364808192000000000), 35797185515520000000000, (-9196905369600000000000)]
private def N_02 : List Int := [470448000000, (-2404835200000), 15234048800000, (-44098485200000), 79815616200000, (-133051899000000), 247183836600000, (-381394783800000), 504452671200000, (-613753827200000), 369332288000000, 145244893600000, (-449635692000000), 666515720000000, (-623610000000000), 219700000000000]
private def S_00 : List Int := [0, 6093597400104960000000, (-8242380394416046080000), 6914201849985761280000, (-22415692991673139200000), 21120239322169344000000, (-21271168702218240000000), 23838378718003200000000]
private def S_01 : List Int := [0, 0, 5850079192893358080000, (-4578322846612193280000), 22415692991673139200000, (-21120239322169344000000), 21271168702218240000000, (-23838378718003200000000)]

private noncomputable def evalPoly : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly cs x

private noncomputable def evalHom : List Int → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => (c : ℝ)
  | c :: cs, u, v => (c : ℝ) * u ^ cs.length + v * evalHom cs u v

private lemma evalHom_cons (c : Int) (cs : List Int) (u v : ℝ) :
    evalHom (c :: cs) u v = (c : ℝ) * u ^ cs.length + v * evalHom cs u v := by
  cases cs with
  | nil => simp [evalHom]
  | cons x xs => rfl

private def listAddMul (a : Int) : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => (a * x) :: listAddMul a xs []
  | x :: xs, y :: ys => (a * x + y) :: listAddMul a xs ys

private def mulLinearAdd (i c : Int) : List Int → List Int
  | [] => [c]
  | q0 :: qs => (i * q0 + c) :: listAddMul i qs (q0 :: qs)

private def shiftScale (i : Int) : List Int → Int × List Int
  | [] => (1, [])
  | [c] => (1, [c])
  | c :: cs =>
    let (pw, q) := shiftScale i cs
    let pw' := 36 * pw
    (pw', mulLinearAdd i (c * pw') q)

private def shiftPoly (i : Int) (p : List Int) : List Int := (shiftScale i p).2

private def subPhiAux (p0 slope prevS : Int) : List Int → List Int → List Int
  | [], _ => []
  | n :: ns, [] => (n - slope * prevS) :: subPhiAux p0 slope 0 ns []
  | n :: ns, s :: ss => (n - p0 * s - slope * prevS) :: subPhiAux p0 slope s ns ss

private def subPhi (cN cS : List Int) (p0 slope : Int) : List Int := subPhiAux p0 slope 0 cN cS

private def bernStepAux (prev c : Int) : List Int → List Int
  | [] => [prev + c]
  | x :: xs => (prev + x) :: bernStepAux x c xs

private def bernStep (b : List Int) (c : Int) : List Int :=
  match b with
  | [] => [c]
  | b0 :: bs => b0 :: bernStepAux b0 c bs

private def bernElevAux (prev : Int) : List Int → List Int
  | [] => [prev]
  | x :: xs => (prev + x) :: bernElevAux x xs

private def bernElev (n : Nat) (b : List Int) : List Int :=
  match n with
  | 0 => b
  | n' + 1 =>
    match b with
    | [] => []
    | b0 :: bs => bernElev n' (b0 :: bernElevAux b0 bs)

private def toBern15 (cs : List Int) : List Int :=
  bernElev (16 - cs.length) (cs.foldl bernStep [])

private lemma evalPoly_listAddMul (a : Int) (xs ys : List Int) (s : ℝ) :
    evalPoly (listAddMul a xs ys) s = (a : ℝ) * evalPoly xs s + evalPoly ys s := by
  induction xs generalizing ys with
  | nil => simp [listAddMul, evalPoly]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [listAddMul, evalPoly]
      rw [ih []]
      simp only [evalPoly]
      push_cast; ring
    | cons y ys =>
      simp only [listAddMul, evalPoly]
      rw [ih ys]
      push_cast; ring

private lemma evalPoly_mulLinearAdd (i c : Int) (qs : List Int) (s : ℝ) :
    evalPoly (mulLinearAdd i c qs) s = ((i : ℝ) + s) * evalPoly qs s + (c : ℝ) := by
  cases qs with
  | nil => simp [mulLinearAdd, evalPoly]
  | cons q0 qs =>
    simp only [mulLinearAdd, evalPoly, evalPoly_listAddMul]
    push_cast; ring

private lemma length_listAddMul (a : Int) (xs ys : List Int) :
    (listAddMul a xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [listAddMul]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listAddMul, ih]
    | cons y ys => simp [listAddMul, ih]

private lemma length_mulLinearAdd (i c : Int) (qs : List Int) :
    (mulLinearAdd i c qs).length = qs.length + 1 := by
  cases qs with
  | nil => simp [mulLinearAdd]
  | cons q0 qs =>
    simp only [mulLinearAdd, List.length_cons, length_listAddMul]
    omega

private lemma shiftScale_spec (i : Int) (p : List Int) (hp : p ≠ []) (s : ℝ) :
    (shiftScale i p).1 = 36 ^ (p.length - 1) ∧
    (shiftScale i p).2.length = p.length ∧
    evalPoly (shiftScale i p).2 s =
      (36 : ℝ) ^ (p.length - 1) * evalPoly p (((i : ℝ) + s) / 36) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [shiftScale, evalPoly]
    | cons c2 cs2 =>
      have hne : c2 :: cs2 ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hpw, hlen, hev⟩ := ih hne
      simp only [shiftScale]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpw]; simp [pow_succ]; ring
      · rw [length_mulLinearAdd, hlen]; simp
      · rw [evalPoly_mulLinearAdd, hev, hpw]
        simp only [evalPoly, List.length_cons, Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]
        field_simp
        ring

private lemma evalPoly_subPhiAux (p0 slope prevS : Int) (cN cS : List Int)
    (hlen : cS.length < cN.length) (s : ℝ) :
    evalPoly (subPhiAux p0 slope prevS cN cS) s =
      evalPoly cN s - ((p0 : ℝ) + (slope : ℝ) * s) * evalPoly cS s - (slope : ℝ) * (prevS : ℝ) := by
  induction cN generalizing cS prevS with
  | nil => simp at hlen
  | cons n ns ih =>
    cases cS with
    | nil =>
      cases ns with
      | nil =>
        simp only [subPhiAux, evalPoly]
        push_cast; ring
      | cons n2 ns2 =>
        have hlt : ([] : List Int).length < (n2 :: ns2).length := by simp
        change evalPoly ((n - slope * prevS) :: subPhiAux p0 slope 0 (n2 :: ns2) []) s = _
        conv_lhs => rw [evalPoly]
        rw [ih 0 [] hlt]
        simp only [evalPoly]
        push_cast; ring
    | cons sv ss =>
      have hlt : ss.length < ns.length := by simp at hlen; omega
      change evalPoly ((n - p0 * sv - slope * prevS) :: subPhiAux p0 slope sv ns ss) s = _
      conv_lhs => rw [evalPoly]
      rw [ih sv ss hlt]
      simp only [evalPoly]
      push_cast; ring

private lemma length_subPhiAux (p0 slope prevS : Int) (cN cS : List Int) :
    (subPhiAux p0 slope prevS cN cS).length = cN.length := by
  induction cN generalizing cS prevS with
  | nil => simp [subPhiAux]
  | cons n ns ih =>
    cases cS with
    | nil => simp [subPhiAux, ih]
    | cons sv ss => simp [subPhiAux, ih]

private lemma length_bernStepAux (prev c : Int) (bs : List Int) :
    (bernStepAux prev c bs).length = bs.length + 1 := by
  induction bs generalizing prev with
  | nil => simp [bernStepAux]
  | cons x xs ih => simp [bernStepAux, ih]

private lemma length_bernStep (b : List Int) (c : Int) :
    (bernStep b c).length = b.length + 1 := by
  cases b with
  | nil => simp [bernStep]
  | cons b0 bs => simp [bernStep, length_bernStepAux]

private lemma evalHom_bernStepAux (prev c : Int) (bs : List Int) (u v : ℝ) :
    evalHom (bernStepAux prev c bs) u v =
      (prev : ℝ) * u ^ bs.length + (u + v) * evalHom bs u v + (c : ℝ) * v ^ bs.length := by
  induction bs generalizing prev with
  | nil =>
    simp only [bernStepAux, evalHom, List.length_nil, pow_zero]
    push_cast; ring
  | cons x xs ih =>
    simp only [bernStepAux]
    rw [evalHom_cons, length_bernStepAux, ih x, evalHom_cons]
    simp only [List.length_cons]
    push_cast
    rw [pow_succ, pow_succ]
    ring

private lemma evalHom_bernStep (b : List Int) (c : Int) (u v : ℝ) :
    evalHom (bernStep b c) u v = (u + v) * evalHom b u v + (c : ℝ) * v ^ b.length := by
  cases b with
  | nil => simp [bernStep, evalHom]
  | cons b0 bs =>
    simp only [bernStep]
    rw [evalHom_cons, length_bernStepAux, evalHom_bernStepAux, evalHom_cons]
    simp only [List.length_cons]
    rw [pow_succ, pow_succ]
    ring

private lemma evalHom_foldl_bernStep (cs acc : List Int) (s : ℝ) :
    evalHom (cs.foldl bernStep acc) (1 - s) s =
      evalHom acc (1 - s) s + s ^ acc.length * evalPoly cs s ∧
    (cs.foldl bernStep acc).length = acc.length + cs.length := by
  induction cs generalizing acc with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    simp only [List.foldl_cons, evalPoly, List.length_cons]
    obtain ⟨hev, hlen⟩ := ih (bernStep acc c)
    rw [hev, hlen, evalHom_bernStep, length_bernStep]
    constructor
    · rw [pow_succ]; ring
    · omega

private lemma length_bernElevAux (prev : Int) (bs : List Int) :
    (bernElevAux prev bs).length = bs.length + 1 := by
  induction bs generalizing prev with
  | nil => simp [bernElevAux]
  | cons x xs ih => simp [bernElevAux, ih]

private lemma evalHom_bernElevAux (prev : Int) (bs : List Int) (u v : ℝ) :
    evalHom (bernElevAux prev bs) u v =
      (prev : ℝ) * u ^ bs.length + (u + v) * evalHom bs u v := by
  induction bs generalizing prev with
  | nil => simp [bernElevAux, evalHom]
  | cons x xs ih =>
    simp only [bernElevAux]
    rw [evalHom_cons, length_bernElevAux, ih x, evalHom_cons]
    simp only [List.length_cons]
    push_cast
    rw [pow_succ]
    ring

private lemma evalHom_bernElev (n : Nat) (b : List Int) (hb : b ≠ []) (s : ℝ) :
    evalHom (bernElev n b) (1 - s) s = evalHom b (1 - s) s ∧
    (bernElev n b).length = b.length + n := by
  induction n generalizing b with
  | zero => simp [bernElev]
  | succ m ih =>
    cases b with
    | nil => exact absurd rfl hb
    | cons b0 bs =>
      simp only [bernElev]
      have hne' : b0 :: bernElevAux b0 bs ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hev, hlen⟩ := ih (b0 :: bernElevAux b0 bs) hne'
      rw [hev, hlen, List.length_cons, length_bernElevAux]
      constructor
      · rw [evalHom_cons, length_bernElevAux, evalHom_bernElevAux, evalHom_cons]
        rw [pow_succ]; ring
      · simp only [List.length_cons]; omega

private lemma toBern15_spec (cs : List Int) (h1 : 1 ≤ cs.length) (h16 : cs.length ≤ 16) (s : ℝ) :
    evalHom (toBern15 cs) (1 - s) s = evalPoly cs s ∧ (toBern15 cs).length = 16 := by
  dsimp [toBern15]
  obtain ⟨hev0, hlen0⟩ := evalHom_foldl_bernStep cs [] s
  have hne : cs.foldl bernStep [] ≠ [] := by
    intro h
    rw [h] at hlen0
    simp at hlen0
    omega
  obtain ⟨hev1, hlen1⟩ := evalHom_bernElev (16 - cs.length) (cs.foldl bernStep []) hne s
  rw [hev1, hev0, hlen1, hlen0]
  constructor
  · simp [evalHom]
  · simp; omega

private structure PatchGeom where
  Dx2 : Int
  Dx4 : Int
  Dx_nx0 : Int
  nx0_2 : Int
  Dx_ndx : Int
  two_nx0_ndx : Int
  ndx_2 : Int
  Dx3_nx0 : Int
  Dx2_nx0_2 : Int
  Dx3_ndx : Int
  Dx2_2nx0_ndx : Int
  Dx2_ndx_2 : Int
  w0 : Int
  w1 : Int
  w2 : Int
  ww0 : Int
  ww1 : Int
  ww2 : Int
  ww3 : Int
  ww4 : Int

private def mkPatchGeom (nx0 ndx Dx : Int) : PatchGeom :=
  let Dx2 := Dx * Dx
  let Dx_nx0 := Dx * nx0
  let nx0_2 := nx0 * nx0
  let Dx_ndx := Dx * ndx
  let two_nx0_ndx := 2 * nx0 * ndx
  let ndx_2 := ndx * ndx
  let w0 := Dx2 - nx0_2
  let w1 := -two_nx0_ndx
  let w2 := -ndx_2
  { Dx2 := Dx2, Dx4 := Dx2 * Dx2, Dx_nx0 := Dx_nx0, nx0_2 := nx0_2,
    Dx_ndx := Dx_ndx, two_nx0_ndx := two_nx0_ndx, ndx_2 := ndx_2,
    Dx3_nx0 := Dx2 * Dx_nx0, Dx2_nx0_2 := Dx2 * nx0_2,
    Dx3_ndx := Dx2 * Dx_ndx, Dx2_2nx0_ndx := Dx2 * two_nx0_ndx, Dx2_ndx_2 := Dx2 * ndx_2,
    w0 := w0, w1 := w1, w2 := w2,
    ww0 := w0 * w0, ww1 := 2 * w0 * w1, ww2 := w1 * w1 + 2 * w0 * w2,
    ww3 := 2 * w1 * w2, ww4 := w2 * w2 }

private def okQuad (p0 p1 p2 : Int) : Bool :=
  p0 >= 0 && p2 >= 0 && (p1 >= 0 || 4 * p0 * p2 >= p1 * p1)

private def checkQuadV (g : PatchGeom) (c00 c10 c20 c01 c11 c21 c02 : Int) : Bool :=
  let f0_0 := c00 * g.Dx4 + c10 * g.Dx3_nx0 + c20 * g.Dx2_nx0_2
  let f0_1 := c10 * g.Dx3_ndx + c20 * g.Dx2_2nx0_ndx
  let f0_2 := c20 * g.Dx2_ndx_2
  let b0 := c01 * g.Dx2 + c11 * g.Dx_nx0 + c21 * g.nx0_2
  let b1 := c11 * g.Dx_ndx + c21 * g.two_nx0_ndx
  let b2 := c21 * g.ndx_2
  let f1_0 := b0 * g.w0
  let f1_1 := b0 * g.w1 + b1 * g.w0
  let f1_2 := b0 * g.w2 + b1 * g.w1 + b2 * g.w0
  let f1_3 := b1 * g.w2 + b2 * g.w1
  let f1_4 := b2 * g.w2
  let f2_0 := c02 * g.ww0; let f2_1 := c02 * g.ww1; let f2_2 := c02 * g.ww2
  let f2_3 := c02 * g.ww3; let f2_4 := c02 * g.ww4
  let g1_0 := 2 * f0_0 + f1_0; let g1_1 := 2 * f0_1 + f1_1; let g1_2 := 2 * f0_2 + f1_2
  let g2_0 := f0_0 + f1_0 + f2_0; let g2_1 := f0_1 + f1_1 + f2_1; let g2_2 := f0_2 + f1_2 + f2_2
  let g2_3 := f1_3 + f2_3; let g2_4 := f1_4 + f2_4
  okQuad f0_0 g1_0 g2_0 &&
  okQuad (4 * f0_0 + f0_1) (4 * g1_0 + g1_1) (4 * g2_0 + g2_1) &&
  okQuad (6 * f0_0 + 3 * f0_1 + f0_2) (6 * g1_0 + 3 * g1_1 + g1_2) (6 * g2_0 + 3 * g2_1 + g2_2) &&
  okQuad (4 * f0_0 + 3 * f0_1 + 2 * f0_2) (4 * g1_0 + 3 * g1_1 + 2 * g1_2 + f1_3) (4 * g2_0 + 3 * g2_1 + 2 * g2_2 + g2_3) &&
  okQuad (f0_0 + f0_1 + f0_2) (g1_0 + g1_1 + g1_2 + f1_3 + f1_4) (g2_0 + g2_1 + g2_2 + g2_3 + g2_4)

private def checkAll7 (g : PatchGeom) :
    List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | [], [], [], [], [], [], [] => true
  | c00 :: r00, c10 :: r10, c20 :: r20, c01 :: r01, c11 :: r11, c21 :: r21, c02 :: r02 =>
    checkQuadV g c00 c10 c20 c01 c11 c21 c02 &&
    checkAll7 g r00 r10 r20 r01 r11 r21 r02
  | _, _, _, _, _, _, _ => false

private def checkAll7Two (g1 g2 : PatchGeom) :
    List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | [], [], [], [], [], [], [] => true
  | c00 :: r00, c10 :: r10, c20 :: r20, c01 :: r01, c11 :: r11, c21 :: r21, c02 :: r02 =>
    checkQuadV g1 c00 c10 c20 c01 c11 c21 c02 &&
    checkQuadV g2 c00 c10 c20 c01 c11 c21 c02 &&
    checkAll7Two g1 g2 r00 r10 r20 r01 r11 r21 r02
  | _, _, _, _, _, _, _ => false

private def checkSlice (i p0 p1 lNum nt : Int) : Bool :=
  let slope := p1 - p0
  let cS00 := shiftPoly i S_00
  let cS01 := shiftPoly i S_01
  let b00 := toBern15 (subPhi (shiftPoly i N_00) cS00 p0 slope)
  let b10 := toBern15 (shiftPoly i N_10)
  let b20 := toBern15 (shiftPoly i N_20)
  let b01 := toBern15 (subPhi (shiftPoly i N_01) cS01 p0 slope)
  let b11 := toBern15 (shiftPoly i N_11)
  let b21 := toBern15 (shiftPoly i N_21)
  let b02 := toBern15 (shiftPoly i N_02)
  let ndx : Int := 500 - lNum
  if nt == 1 then
    checkAll7 (mkPatchGeom lNum ndx 500) b00 b10 b20 b01 b11 b21 b02
  else if nt == 2 then
    checkAll7Two (mkPatchGeom (2 * lNum) ndx 1000) (mkPatchGeom (2 * lNum + ndx) ndx 1000)
      b00 b10 b20 b01 b11 b21 b02
  else false

private def cosTaylor14Num (b : Int) : Int :=
  let M2 : Int := 100000000
  let M4 := M2 * M2
  let M6 := M4 * M2
  let M8 := M4 * M4
  let M10 := M8 * M2
  let M12 := M8 * M4
  let M14 := M12 * M2
  let b2 := b * b
  let b4 := b2 * b2
  let b6 := b4 * b2
  let b8 := b4 * b4
  let b10 := b8 * b2
  let b12 := b8 * b4
  let b14 := b12 * b2
  87178291200 * M14 - 43589145600 * b2 * M12 + 3632428800 * b4 * M10 -
    121080960 * b6 * M8 + 2162160 * b8 * M6 - 24024 * b10 * M4 +
    182 * b12 * M2 - b14

private def checkLBound (i lNum bVal : Int) : Bool :=
  if lNum == -500 then true
  else
    let den : Nat := 35 - i.toNat
    let logHi : Int := (logBoundsInt 36 den).2
    let M14 : Int := (10000 : Int) ^ 14
    (1 <= i) && (i <= 34) && (0 < bVal) && (bVal <= 31415) &&
    (0 <= logHi) && (8 * logHi * logHi <= (bVal * 100) * (bVal * 100)) &&
    (lNum * 87178291200 * M14 <= 500 * cosTaylor14Num bVal)

private lemma okQuad_sound {p0 p1 p2 : Int} (hok : okQuad p0 p1 p2 = true) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (p0 : ℝ) * (1 - v) ^ 2 + (p1 : ℝ) * v * (1 - v) + (p2 : ℝ) * v ^ 2 := by
  simp only [okQuad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hp0, hp2⟩, hp1 | hdisc⟩
  · have h0 : (0 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0
    have h1 : (0 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1
    have h2 : (0 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hp2
    have h1mv : 0 ≤ 1 - v := by linarith
    positivity
  · have h0 : (0 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0
    have h2 : (0 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hp2
    have hd : (p1 : ℝ) ^ 2 ≤ 4 * (p0 : ℝ) * (p2 : ℝ) := by
      have : ((p1 * p1 : Int) : ℝ) ≤ ((4 * p0 * p2 : Int) : ℝ) := Int.cast_le.mpr hdisc
      push_cast at this; linarith
    rcases eq_or_lt_of_le h0 with h0z | h0pos
    · have hp1z : (p1 : ℝ) = 0 := by nlinarith [sq_nonneg (p1 : ℝ)]
      rw [← h0z, hp1z]
      positivity
    · have h4 : 4 * (p0 : ℝ) * ((p0 : ℝ) * (1 - v) ^ 2 + (p1 : ℝ) * v * (1 - v) + (p2 : ℝ) * v ^ 2) =
          (2 * (p0 : ℝ) * (1 - v) + (p1 : ℝ) * v) ^ 2 + (4 * (p0 : ℝ) * (p2 : ℝ) - (p1 : ℝ) ^ 2) * v ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (p0 : ℝ) * (1 - v) + (p1 : ℝ) * v), sq_nonneg v]

private lemma checkQuadV_sound (nx0 ndx Dx c00 c10 c20 c01 c11 c21 c02 : Int) (hDx : Dx ≠ 0)
    (hchk : checkQuadV (mkPatchGeom nx0 ndx Dx) c00 c10 c20 c01 c11 c21 c02 = true)
    (t v : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let x := ((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)
    let u := (1 - x ^ 2) * v
    0 ≤ (Dx : ℝ) ^ 4 *
      ((c00 : ℝ) + (c10 : ℝ) * x + (c20 : ℝ) * x ^ 2 +
        ((c01 : ℝ) + (c11 : ℝ) * x + (c21 : ℝ) * x ^ 2) * u + (c02 : ℝ) * u ^ 2) := by
  set g := mkPatchGeom nx0 ndx Dx
  set f0_0 := c00 * g.Dx4 + c10 * g.Dx3_nx0 + c20 * g.Dx2_nx0_2
  set f0_1 := c10 * g.Dx3_ndx + c20 * g.Dx2_2nx0_ndx
  set f0_2 := c20 * g.Dx2_ndx_2
  set b0 := c01 * g.Dx2 + c11 * g.Dx_nx0 + c21 * g.nx0_2
  set b1 := c11 * g.Dx_ndx + c21 * g.two_nx0_ndx
  set b2 := c21 * g.ndx_2
  set f1_0 := b0 * g.w0
  set f1_1 := b0 * g.w1 + b1 * g.w0
  set f1_2 := b0 * g.w2 + b1 * g.w1 + b2 * g.w0
  set f1_3 := b1 * g.w2 + b2 * g.w1
  set f1_4 := b2 * g.w2
  set f2_0 := c02 * g.ww0
  set f2_1 := c02 * g.ww1
  set f2_2 := c02 * g.ww2
  set f2_3 := c02 * g.ww3
  set f2_4 := c02 * g.ww4
  set g1_0 := 2 * f0_0 + f1_0
  set g1_1 := 2 * f0_1 + f1_1
  set g1_2 := 2 * f0_2 + f1_2
  set g2_0 := f0_0 + f1_0 + f2_0
  set g2_1 := f0_1 + f1_1 + f2_1
  set g2_2 := f0_2 + f1_2 + f2_2
  set g2_3 := f1_3 + f2_3
  set g2_4 := f1_4 + f2_4
  have hchk' : okQuad f0_0 g1_0 g2_0 = true ∧
      okQuad (4 * f0_0 + f0_1) (4 * g1_0 + g1_1) (4 * g2_0 + g2_1) = true ∧
      okQuad (6 * f0_0 + 3 * f0_1 + f0_2) (6 * g1_0 + 3 * g1_1 + g1_2) (6 * g2_0 + 3 * g2_1 + g2_2) = true ∧
      okQuad (4 * f0_0 + 3 * f0_1 + 2 * f0_2) (4 * g1_0 + 3 * g1_1 + 2 * g1_2 + f1_3) (4 * g2_0 + 3 * g2_1 + 2 * g2_2 + g2_3) = true ∧
      okQuad (f0_0 + f0_1 + f0_2) (g1_0 + g1_1 + g1_2 + f1_3 + f1_4) (g2_0 + g2_1 + g2_2 + g2_3 + g2_4) = true := by
    dsimp only [checkQuadV] at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨hchk.1.1.1.1, hchk.1.1.1.2, hchk.1.1.2, hchk.1.2, hchk.2⟩
  have q0 := okQuad_sound hchk'.1 hv0 hv1
  have q1 := okQuad_sound hchk'.2.1 hv0 hv1
  have q2 := okQuad_sound hchk'.2.2.1 hv0 hv1
  have q3 := okQuad_sound hchk'.2.2.2.1 hv0 hv1
  have q4 := okQuad_sound hchk'.2.2.2.2 hv0 hv1
  set x : ℝ := ((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)
  set u : ℝ := (1 - x ^ 2) * v
  have hDxR : (Dx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDx
  have hid : (Dx : ℝ) ^ 4 *
      ((c00 : ℝ) + (c10 : ℝ) * x + (c20 : ℝ) * x ^ 2 +
        ((c01 : ℝ) + (c11 : ℝ) * x + (c21 : ℝ) * x ^ 2) * u + (c02 : ℝ) * u ^ 2) =
      ((f0_0 : ℝ) * (1 - v) ^ 2 + (g1_0 : ℝ) * v * (1 - v) + (g2_0 : ℝ) * v ^ 2) * (1 - t) ^ 4 +
      (((4 * f0_0 + f0_1 : Int) : ℝ) * (1 - v) ^ 2 + ((4 * g1_0 + g1_1 : Int) : ℝ) * v * (1 - v) + ((4 * g2_0 + g2_1 : Int) : ℝ) * v ^ 2) * t * (1 - t) ^ 3 +
      (((6 * f0_0 + 3 * f0_1 + f0_2 : Int) : ℝ) * (1 - v) ^ 2 + ((6 * g1_0 + 3 * g1_1 + g1_2 : Int) : ℝ) * v * (1 - v) + ((6 * g2_0 + 3 * g2_1 + g2_2 : Int) : ℝ) * v ^ 2) * t ^ 2 * (1 - t) ^ 2 +
      (((4 * f0_0 + 3 * f0_1 + 2 * f0_2 : Int) : ℝ) * (1 - v) ^ 2 + ((4 * g1_0 + 3 * g1_1 + 2 * g1_2 + f1_3 : Int) : ℝ) * v * (1 - v) + ((4 * g2_0 + 3 * g2_1 + 2 * g2_2 + g2_3 : Int) : ℝ) * v ^ 2) * t ^ 3 * (1 - t) +
      (((f0_0 + f0_1 + f0_2 : Int) : ℝ) * (1 - v) ^ 2 + ((g1_0 + g1_1 + g1_2 + f1_3 + f1_4 : Int) : ℝ) * v * (1 - v) + ((g2_0 + g2_1 + g2_2 + g2_3 + g2_4 : Int) : ℝ) * v ^ 2) * t ^ 4 := by
    dsimp only [x, u, g2_0, g2_1, g2_2, g2_3, g2_4, g1_0, g1_1, g1_2,
      f2_0, f2_1, f2_2, f2_3, f2_4, f1_0, f1_1, f1_2, f1_3, f1_4,
      b0, b1, b2, f0_0, f0_1, f0_2, g, mkPatchGeom]
    push_cast
    field_simp [hDxR]
    ring
  change 0 ≤ (Dx : ℝ) ^ 4 *
    ((c00 : ℝ) + (c10 : ℝ) * x + (c20 : ℝ) * x ^ 2 +
      ((c01 : ℝ) + (c11 : ℝ) * x + (c21 : ℝ) * x ^ 2) * u + (c02 : ℝ) * u ^ 2)
  rw [hid]
  have h1mt : 0 ≤ 1 - t := by linarith
  positivity

private lemma checkAll7_sound (nx0 ndx Dx : Int) (hDx : Dx ≠ 0)
    (b00 b10 b20 b01 b11 b21 b02 : List Int)
    (hl1 : b10.length = b00.length) (hl2 : b20.length = b00.length)
    (hl3 : b01.length = b00.length) (hl4 : b11.length = b00.length)
    (hl5 : b21.length = b00.length) (hl6 : b02.length = b00.length)
    (hchk : checkAll7 (mkPatchGeom nx0 ndx Dx) b00 b10 b20 b01 b11 b21 b02 = true)
    (s t v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let x := ((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)
    let u := (1 - x ^ 2) * v
    0 ≤ evalHom b00 (1 - s) s + evalHom b10 (1 - s) s * x + evalHom b20 (1 - s) s * x ^ 2 +
      (evalHom b01 (1 - s) s + evalHom b11 (1 - s) s * x + evalHom b21 (1 - s) s * x ^ 2) * u +
      evalHom b02 (1 - s) s * u ^ 2 := by
  induction b00 generalizing b10 b20 b01 b11 b21 b02 with
  | nil =>
    cases b10 with | cons _ _ => simp at hl1 | nil =>
    cases b20 with | cons _ _ => simp at hl2 | nil =>
    cases b01 with | cons _ _ => simp at hl3 | nil =>
    cases b11 with | cons _ _ => simp at hl4 | nil =>
    cases b21 with | cons _ _ => simp at hl5 | nil =>
    cases b02 with | cons _ _ => simp at hl6 | nil =>
    simp [evalHom]
  | cons c00 r00 ih =>
    cases b10 with | nil => simp at hl1 | cons c10 r10 =>
    cases b20 with | nil => simp at hl2 | cons c20 r20 =>
    cases b01 with | nil => simp at hl3 | cons c01 r01 =>
    cases b11 with | nil => simp at hl4 | cons c11 r11 =>
    cases b21 with | nil => simp at hl5 | cons c21 r21 =>
    cases b02 with | nil => simp at hl6 | cons c02 r02 =>
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2 hl3 hl4 hl5 hl6
    simp only [checkAll7, Bool.and_eq_true] at hchk
    have hhead := checkQuadV_sound nx0 ndx Dx c00 c10 c20 c01 c11 c21 c02 hDx hchk.1 t v ht0 ht1 hv0 hv1
    have htail := ih r10 r20 r01 r11 r21 r02 hl1 hl2 hl3 hl4 hl5 hl6 hchk.2
    have hDx4pos : (0 : ℝ) < (Dx : ℝ) ^ 4 := by
      have : (Dx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDx
      positivity
    have hhead' : 0 ≤ (c00 : ℝ) + (c10 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
        (c20 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2 +
        ((c01 : ℝ) + (c11 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
          (c21 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) *
          ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) +
        (c02 : ℝ) * ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) ^ 2 :=
      nonneg_of_mul_nonneg_right hhead hDx4pos
    dsimp only at htail ⊢
    rw [evalHom_cons, evalHom_cons, evalHom_cons, evalHom_cons, evalHom_cons, evalHom_cons, evalHom_cons]
    rw [hl1, hl2, hl3, hl4, hl5, hl6]
    have h1ms : 0 ≤ 1 - s := by linarith
    have hcomb :
        ((c00 : ℝ) * (1 - s) ^ r00.length + s * evalHom r00 (1 - s) s) +
        ((c10 : ℝ) * (1 - s) ^ r00.length + s * evalHom r10 (1 - s) s) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
        ((c20 : ℝ) * (1 - s) ^ r00.length + s * evalHom r20 (1 - s) s) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2 +
        (((c01 : ℝ) * (1 - s) ^ r00.length + s * evalHom r01 (1 - s) s) +
          ((c11 : ℝ) * (1 - s) ^ r00.length + s * evalHom r11 (1 - s) s) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
          ((c21 : ℝ) * (1 - s) ^ r00.length + s * evalHom r21 (1 - s) s) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) *
          ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) +
        ((c02 : ℝ) * (1 - s) ^ r00.length + s * evalHom r02 (1 - s) s) *
          ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) ^ 2 =
        (1 - s) ^ r00.length *
          ((c00 : ℝ) + (c10 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
            (c20 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2 +
            ((c01 : ℝ) + (c11 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
              (c21 : ℝ) * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) *
              ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) +
            (c02 : ℝ) * ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) ^ 2) +
        s *
          (evalHom r00 (1 - s) s + evalHom r10 (1 - s) s * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
            evalHom r20 (1 - s) s * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2 +
            (evalHom r01 (1 - s) s + evalHom r11 (1 - s) s * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) +
              evalHom r21 (1 - s) s * (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) *
              ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) +
            evalHom r02 (1 - s) s * ((1 - (((nx0 : ℝ) + (ndx : ℝ) * t) / (Dx : ℝ)) ^ 2) * v) ^ 2) := by ring
    rw [hcomb]
    positivity

private lemma checkAll7Two_split (g1 g2 : PatchGeom)
    (b00 b10 b20 b01 b11 b21 b02 : List Int)
    (h : checkAll7Two g1 g2 b00 b10 b20 b01 b11 b21 b02 = true) :
    checkAll7 g1 b00 b10 b20 b01 b11 b21 b02 = true ∧
    checkAll7 g2 b00 b10 b20 b01 b11 b21 b02 = true := by
  induction b00 generalizing b10 b20 b01 b11 b21 b02 with
  | nil =>
    cases b10 <;> cases b20 <;> cases b01 <;> cases b11 <;> cases b21 <;> cases b02 <;>
      simp [checkAll7Two, checkAll7] at h ⊢
  | cons c00 r00 ih =>
    cases b10 <;> cases b20 <;> cases b01 <;> cases b11 <;> cases b21 <;> cases b02 <;>
      simp [checkAll7Two] at h
    rcases h with ⟨⟨h1, h2⟩, hrest⟩
    obtain ⟨hr1, hr2⟩ := ih _ _ _ _ _ _ hrest
    simp [checkAll7, h1, h2, hr1, hr2]

private lemma poly_identity (r x u phi : ℝ) (hr : r ≠ 0) :
    (50000000 : ℝ) * 1000 * (36 : ℝ) ^ 15 *
      (4 * (a0Fn r + a1Fn r * u) * (2 * r * (CZFn r x u - phi)) - 2 * r * u * (PFn r x u) ^ 2) =
    ((36 : ℝ) ^ 15 * evalPoly N_00 r - (1000 * phi) * ((36 : ℝ) ^ 7 * evalPoly S_00 r)) +
    ((36 : ℝ) ^ 12 * evalPoly N_10 r) * x +
    ((36 : ℝ) ^ 15 * evalPoly N_20 r) * x ^ 2 +
    (((36 : ℝ) ^ 15 * evalPoly N_01 r - (1000 * phi) * ((36 : ℝ) ^ 7 * evalPoly S_01 r)) +
     ((36 : ℝ) ^ 14 * evalPoly N_11 r) * x +
     ((36 : ℝ) ^ 9 * evalPoly N_21 r) * x ^ 2) * u +
    ((36 : ℝ) ^ 15 * evalPoly N_02 r) * u ^ 2 := by
  unfold a0Fn a1Fn CZFn PFn gDerivFn hDerivFn betaDerivFn gamDerivFn
    betaFn gamFn wFn tlam qFn sFn bFn
  dsimp only [N_00, N_10, N_20, N_01, N_11, N_21, N_02, S_00, S_01, evalPoly]
  push_cast
  field_simp [hr]
  ring

private lemma checkSlice_sound (i p0 p1 lNum nt : Int) (hi : 1 ≤ i) (hi35 : i ≤ 35)
    (hl1 : lNum < 500)
    (hchk : checkSlice i p0 p1 lNum nt = true)
    (r x y Z : ℝ) (hr1 : (i : ℝ) / 36 ≤ r) (hr2 : r ≤ ((i : ℝ) + 1) / 36)
    (hxL : (lNum : ℝ) / 500 ≤ x) (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    ((p0 : ℝ) + ((p1 - p0 : Int) : ℝ) * (36 * r - (i : ℝ))) / 1000 ≤ PsiFn r x y Z := by
  have hrpos : 0 < r := by
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hr1lt : r ≤ 1 := by
    have : (i : ℝ) ≤ 35 := by exact_mod_cast hi35
    linarith
  set s : ℝ := 36 * r - (i : ℝ)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hr_eq : r = ((i : ℝ) + s) / 36 := by dsimp [s]; ring
  set phi : ℝ := ((p0 : ℝ) + ((p1 - p0 : Int) : ℝ) * s) / 1000
  set u : ℝ := y ^ 2
  have hu0 : 0 ≤ u := sq_nonneg y
  have hu_le : u ≤ 1 - x ^ 2 := by dsimp [u]; linarith
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hv_ex : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ u = (1 - x ^ 2) * v := by
    by_cases h1mx2 : 1 - x ^ 2 = 0
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      linarith
    · have hpos : 0 < 1 - x ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm h1mx2)
      refine ⟨u / (1 - x ^ 2), div_nonneg hu0 (le_of_lt hpos), (div_le_one hpos).mpr hu_le, ?_⟩
      field_simp
  rcases hv_ex with ⟨v, hv0, hv1, hu_eq⟩
  set slope : Int := p1 - p0
  set cS00 := shiftPoly i S_00
  set cS01 := shiftPoly i S_01
  set b00 := toBern15 (subPhi (shiftPoly i N_00) cS00 p0 slope)
  set b10 := toBern15 (shiftPoly i N_10)
  set b20 := toBern15 (shiftPoly i N_20)
  set b01 := toBern15 (subPhi (shiftPoly i N_01) cS01 p0 slope)
  set b11 := toBern15 (shiftPoly i N_11)
  set b21 := toBern15 (shiftPoly i N_21)
  set b02 := toBern15 (shiftPoly i N_02)
  have hS00 := shiftScale_spec i S_00 (by decide) s
  have hS01 := shiftScale_spec i S_01 (by decide) s
  have hN00 := shiftScale_spec i N_00 (by decide) s
  have hN10 := shiftScale_spec i N_10 (by decide) s
  have hN20 := shiftScale_spec i N_20 (by decide) s
  have hN01 := shiftScale_spec i N_01 (by decide) s
  have hN11 := shiftScale_spec i N_11 (by decide) s
  have hN21 := shiftScale_spec i N_21 (by decide) s
  have hN02 := shiftScale_spec i N_02 (by decide) s
  have hb00 := toBern15_spec (subPhi (shiftPoly i N_00) cS00 p0 slope)
    (by dsimp [subPhi]; rw [length_subPhiAux, shiftPoly, hN00.2.1]; decide)
    (by dsimp [subPhi]; rw [length_subPhiAux, shiftPoly, hN00.2.1]; decide) s
  have hb10 := toBern15_spec (shiftPoly i N_10)
    (by rw [shiftPoly, hN10.2.1]; decide) (by rw [shiftPoly, hN10.2.1]; decide) s
  have hb20 := toBern15_spec (shiftPoly i N_20)
    (by rw [shiftPoly, hN20.2.1]; decide) (by rw [shiftPoly, hN20.2.1]; decide) s
  have hb01 := toBern15_spec (subPhi (shiftPoly i N_01) cS01 p0 slope)
    (by dsimp [subPhi]; rw [length_subPhiAux, shiftPoly, hN01.2.1]; decide)
    (by dsimp [subPhi]; rw [length_subPhiAux, shiftPoly, hN01.2.1]; decide) s
  have hb11 := toBern15_spec (shiftPoly i N_11)
    (by rw [shiftPoly, hN11.2.1]; decide) (by rw [shiftPoly, hN11.2.1]; decide) s
  have hb21 := toBern15_spec (shiftPoly i N_21)
    (by rw [shiftPoly, hN21.2.1]; decide) (by rw [shiftPoly, hN21.2.1]; decide) s
  have hb02 := toBern15_spec (shiftPoly i N_02)
    (by rw [shiftPoly, hN02.2.1]; decide) (by rw [shiftPoly, hN02.2.1]; decide) s
  have hndxpos : (0 : ℝ) < (500 - lNum : Int) := by
    have : (0 : Int) < 500 - lNum := by omega
    exact Int.cast_pos.mpr this
  have hndxne : (500 : ℝ) - (lNum : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 500 - (lNum : ℝ) := by push_cast at hndxpos; exact hndxpos
    exact ne_of_gt this
  have hpoly_nonneg :
      0 ≤ evalHom b00 (1 - s) s + evalHom b10 (1 - s) s * x + evalHom b20 (1 - s) s * x ^ 2 +
        (evalHom b01 (1 - s) s + evalHom b11 (1 - s) s * x + evalHom b21 (1 - s) s * x ^ 2) * u +
        evalHom b02 (1 - s) s * u ^ 2 := by
    dsimp only [checkSlice] at hchk
    change (if nt == 1 then
      checkAll7 (mkPatchGeom lNum (500 - lNum) 500) b00 b10 b20 b01 b11 b21 b02
    else if nt == 2 then
      checkAll7Two (mkPatchGeom (2 * lNum) (500 - lNum) 1000)
        (mkPatchGeom (2 * lNum + (500 - lNum)) (500 - lNum) 1000) b00 b10 b20 b01 b11 b21 b02
    else false) = true at hchk
    split_ifs at hchk with hnt1 hnt2
    · set t : ℝ := (500 * x - (lNum : ℝ)) / ((500 - lNum : Int) : ℝ)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hndxpos)
      have ht1 : t ≤ 1 := by
        dsimp [t]; rw [div_le_one hndxpos]; push_cast; linarith
      have hx_t : x = ((lNum : ℝ) + ((500 - lNum : Int) : ℝ) * t) / (500 : Int) := by
        dsimp [t]; push_cast; field_simp [hndxne]; ring
      have hres := checkAll7_sound lNum (500 - lNum) 500 (by decide) b00 b10 b20 b01 b11 b21 b02
        (by rw [hb10.2, hb00.2]) (by rw [hb20.2, hb00.2]) (by rw [hb01.2, hb00.2])
        (by rw [hb11.2, hb00.2]) (by rw [hb21.2, hb00.2]) (by rw [hb02.2, hb00.2])
        hchk s t v hs0 hs1 ht0 ht1 hv0 hv1
      dsimp only at hres
      rw [← hx_t, ← hu_eq] at hres
      exact hres
    · obtain ⟨hchkL, hchkR⟩ := checkAll7Two_split _ _ b00 b10 b20 b01 b11 b21 b02 hchk
      set xmid : ℝ := ((2 * lNum + (500 - lNum) : Int) : ℝ) / 1000
      rcases le_total x xmid with hxLhalf | hxRhalf
      · set t : ℝ := (1000 * x - ((2 * lNum : Int) : ℝ)) / ((500 - lNum : Int) : ℝ)
        have ht0 : 0 ≤ t := div_nonneg (by push_cast; linarith) (le_of_lt hndxpos)
        have ht1 : t ≤ 1 := by
          dsimp [t]
          rw [div_le_one hndxpos]
          dsimp [xmid] at hxLhalf
          push_cast at hxLhalf ⊢
          linarith
        have hx_t : x = (((2 * lNum : Int) : ℝ) + ((500 - lNum : Int) : ℝ) * t) / (1000 : Int) := by
          dsimp [t]; push_cast; field_simp [hndxne]; ring
        have hres := checkAll7_sound (2 * lNum) (500 - lNum) 1000 (by decide) b00 b10 b20 b01 b11 b21 b02
          (by rw [hb10.2, hb00.2]) (by rw [hb20.2, hb00.2]) (by rw [hb01.2, hb00.2])
          (by rw [hb11.2, hb00.2]) (by rw [hb21.2, hb00.2]) (by rw [hb02.2, hb00.2])
          hchkL s t v hs0 hs1 ht0 ht1 hv0 hv1
        dsimp only at hres
        rw [← hx_t, ← hu_eq] at hres
        exact hres
      · set t : ℝ := (1000 * x - ((2 * lNum + (500 - lNum) : Int) : ℝ)) / ((500 - lNum : Int) : ℝ)
        have ht0 : 0 ≤ t := by
          apply div_nonneg _ (le_of_lt hndxpos)
          dsimp [xmid] at hxRhalf; push_cast at hxRhalf ⊢; linarith
        have ht1 : t ≤ 1 := by
          dsimp [t]; rw [div_le_one hndxpos]; push_cast; linarith
        have hx_t : x = (((2 * lNum + (500 - lNum) : Int) : ℝ) + ((500 - lNum : Int) : ℝ) * t) / (1000 : Int) := by
          dsimp [t]; push_cast; field_simp [hndxne]; ring
        have hres := checkAll7_sound (2 * lNum + (500 - lNum)) (500 - lNum) 1000 (by decide)
          b00 b10 b20 b01 b11 b21 b02
          (by rw [hb10.2, hb00.2]) (by rw [hb20.2, hb00.2]) (by rw [hb01.2, hb00.2])
          (by rw [hb11.2, hb00.2]) (by rw [hb21.2, hb00.2]) (by rw [hb02.2, hb00.2])
          hchkR s t v hs0 hs1 ht0 ht1 hv0 hv1
        dsimp only at hres
        rw [← hx_t, ← hu_eq] at hres
        exact hres
  have hphi_eq : (p0 : ℝ) + (slope : ℝ) * s = 1000 * phi := by
    dsimp [phi, slope]; push_cast; ring
  have hev00 : evalHom b00 (1 - s) s =
      (36 : ℝ) ^ 15 * evalPoly N_00 r - (1000 * phi) * ((36 : ℝ) ^ 7 * evalPoly S_00 r) := by
    rw [hb00.1]
    dsimp only [subPhi, cS00, shiftPoly]
    rw [evalPoly_subPhiAux p0 slope 0 _ _ (by rw [hS00.2.1, hN00.2.1]; decide) s]
    rw [hN00.2.2, hS00.2.2, ← hr_eq, hphi_eq]
    have hlenN : N_00.length - 1 = 15 := by decide
    have hlenS : S_00.length - 1 = 7 := by decide
    rw [hlenN, hlenS]
    simp
  have hev01 : evalHom b01 (1 - s) s =
      (36 : ℝ) ^ 15 * evalPoly N_01 r - (1000 * phi) * ((36 : ℝ) ^ 7 * evalPoly S_01 r) := by
    rw [hb01.1]
    dsimp only [subPhi, cS01, shiftPoly]
    rw [evalPoly_subPhiAux p0 slope 0 _ _ (by rw [hS01.2.1, hN01.2.1]; decide) s]
    rw [hN01.2.2, hS01.2.2, ← hr_eq, hphi_eq]
    have hlenN : N_01.length - 1 = 15 := by decide
    have hlenS : S_01.length - 1 = 7 := by decide
    rw [hlenN, hlenS]
    simp
  have hev10 : evalHom b10 (1 - s) s = (36 : ℝ) ^ 12 * evalPoly N_10 r := by
    rw [hb10.1, shiftPoly, hN10.2.2, ← hr_eq]
    have : N_10.length - 1 = 12 := by decide
    rw [this]
  have hev20 : evalHom b20 (1 - s) s = (36 : ℝ) ^ 15 * evalPoly N_20 r := by
    rw [hb20.1, shiftPoly, hN20.2.2, ← hr_eq]
    have : N_20.length - 1 = 15 := by decide
    rw [this]
  have hev11 : evalHom b11 (1 - s) s = (36 : ℝ) ^ 14 * evalPoly N_11 r := by
    rw [hb11.1, shiftPoly, hN11.2.2, ← hr_eq]
    have : N_11.length - 1 = 14 := by decide
    rw [this]
  have hev21 : evalHom b21 (1 - s) s = (36 : ℝ) ^ 9 * evalPoly N_21 r := by
    rw [hb21.1, shiftPoly, hN21.2.2, ← hr_eq]
    have : N_21.length - 1 = 9 := by decide
    rw [this]
  have hev02 : evalHom b02 (1 - s) s = (36 : ℝ) ^ 15 * evalPoly N_02 r := by
    rw [hb02.1, shiftPoly, hN02.2.2, ← hr_eq]
    have : N_02.length - 1 = 15 := by decide
    rw [this]
  rw [hev00, hev10, hev20, hev01, hev11, hev21, hev02, ← poly_identity r x u phi (ne_of_gt hrpos)] at hpoly_nonneg
  have hscale : (0 : ℝ) < (50000000 : ℝ) * 1000 * (36 : ℝ) ^ 15 := by norm_num
  have hdisc_nonneg : 0 ≤ 4 * (a0Fn r + a1Fn r * u) * (2 * r * (CZFn r x u - phi)) - 2 * r * u * (PFn r x u) ^ 2 :=
    nonneg_of_mul_nonneg_right hpoly_nonneg hscale
  have ha0 : 0 < a0Fn r := a0Fn_pos r (le_of_lt hrpos) hr1lt
  have ha1 : 0 ≤ a1Fn r := by
    unfold a1Fn
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1lt
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mr) (le_of_lt hrpos)) (sq_nonneg _)
  have hApos : 0 < a0Fn r + a1Fn r * u := add_pos_of_pos_of_nonneg ha0 (mul_nonneg ha1 hu0)
  have hsq_id : 8 * r * (a0Fn r + a1Fn r * u) * (PsiFn r x y Z - phi) =
      2 * r * (2 * (a0Fn r + a1Fn r * u) * Z + y * PFn r x u) ^ 2 +
      (4 * (a0Fn r + a1Fn r * u) * (2 * r * (CZFn r x u - phi)) - 2 * r * u * (PFn r x u) ^ 2) := by
    unfold PsiFn; dsimp [u]; ring
  have hmul_pos : 0 < 8 * r * (a0Fn r + a1Fn r * u) :=
    mul_pos (mul_pos (by norm_num) hrpos) hApos
  have hprod_nn : 0 ≤ 8 * r * (a0Fn r + a1Fn r * u) * (PsiFn r x y Z - phi) := by
    rw [hsq_id]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hrpos)) (sq_nonneg _)) hdisc_nonneg
  have hsub_nn : 0 ≤ PsiFn r x y Z - phi := nonneg_of_mul_nonneg_right hprod_nn hmul_pos
  exact sub_nonneg.mp hsub_nn

private lemma checkLBound_sound (i lNum bVal : Int) (hchk : checkLBound i lNum bVal = true)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hrup : r ≤ ((i : ℝ) + 1) / 36) :
    (lNum : ℝ) / 500 ≤ LFn r := by
  dsimp only [checkLBound] at hchk
  split_ifs at hchk with hneg
  · have hl : lNum = -500 := by simpa using hneg
    rw [hl]
    have : ((-500 : Int) : ℝ) / 500 = -1 := by norm_num
    rw [this]
    exact Real.neg_one_le_cos _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hi1, hi34⟩, hb0⟩, hbpi⟩, hlog0⟩, hBsq⟩, hcos_ineq⟩
    set den : Nat := 35 - i.toNat
    have hden_pos : 0 < den := by dsimp [den]; omega
    have hden_eq : (den : ℝ) = 35 - (i : ℝ) := by
      have hi_nonneg : 0 ≤ i := by omega
      have h1 : (i.toNat : Int) = i := Int.toNat_of_nonneg hi_nonneg
      have h2 : i.toNat ≤ 35 := by omega
      dsimp [den]
      rw [Nat.cast_sub h2]
      have h3 : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast h1
      rw [h3]; norm_num
    have h1mr : (den : ℝ) / 36 ≤ 1 - r := by rw [hden_eq]; linarith
    have hinv_le : 1 / (1 - r) ≤ (36 : ℝ) / (den : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (Nat.cast_pos.mpr hden_pos)]
      linarith
    have hlog_le1 : Real.log (1 / (1 - r)) ≤ Real.log ((36 : ℝ) / (den : ℝ)) :=
      Real.log_le_log (div_pos one_pos (by linarith)) hinv_le
    have hlog_b := logBoundsInt_sound 36 den (by norm_num) hden_pos (by omega) (by dsimp [den]; omega)
    set logHi : Int := (logBoundsInt 36 den).2
    have hlog_le2 : Real.log (1 / (1 - r)) ≤ (logHi : ℝ) / 1000000 :=
      hlog_le1.trans (by simpa [logHi] using hlog_b.2)
    have hlog_nn : 0 ≤ Real.log (1 / (1 - r)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    set B : ℝ := (bVal : ℝ) / 10000
    have hBpos : 0 < B := div_pos (Int.cast_pos.mpr hb0) (by norm_num)
    have hBpi : B ≤ Real.pi := by
      have hbR : (bVal : ℝ) ≤ 31415 := Int.cast_le.mpr hbpi
      have hpi := Real.pi_gt_d6
      dsimp [B]; linarith
    have htheta_le_B : 2 * Real.sqrt 2 * Real.log (1 / (1 - r)) ≤ B := by
      have h1 : 2 * Real.sqrt 2 * Real.log (1 / (1 - r)) ≤ 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000) :=
        mul_le_mul_of_nonneg_left hlog_le2 (by positivity)
      have h2 : 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000) ≤ B := by
        have hsqR : 8 * (logHi : ℝ) ^ 2 ≤ ((bVal : ℝ) * 100) ^ 2 := by
          have : ((8 * logHi * logHi : Int) : ℝ) ≤ (((bVal * 100) * (bVal * 100) : Int) : ℝ) :=
            Int.cast_le.mpr hBsq
          push_cast at this; linarith only [this]
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hlogHi_nn : (0 : ℝ) ≤ (logHi : ℝ) := by exact_mod_cast hlog0
        have hlhs_nn : 0 ≤ 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000) := by positivity
        have hsq_lhs : (2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) ^ 2 =
            8 * ((logHi : ℝ) / 1000000) ^ 2 := by
          rw [mul_pow, mul_pow, hsq2]; ring
        have hdiv : ((logHi : ℝ) / 1000000) ^ 2 = (logHi : ℝ) ^ 2 / 1000000000000 := by ring
        have hBdiv : B ^ 2 = ((bVal : ℝ) * 100) ^ 2 / 1000000000000 := by dsimp [B]; ring
        have hsq_le : (2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) ^ 2 ≤ B ^ 2 := by
          linarith only [hsq_lhs, hsqR, hdiv, hBdiv]
        have hprod : 0 ≤ (B - 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) *
            (B + 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) := by
          have hid : (B - 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) *
              (B + 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) =
              B ^ 2 - (2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000)) ^ 2 := by ring
          linarith only [hsq_le, hid]
        have hsum : 0 < B + 2 * Real.sqrt 2 * ((logHi : ℝ) / 1000000) := by linarith only [hBpos, hlhs_nn]
        have hdiff := nonneg_of_mul_nonneg_left hprod hsum
        linarith only [hdiff]
      exact h1.trans h2
    have hmin_nn : 0 ≤ min Real.pi (2 * Real.sqrt 2 * Real.log (1 / (1 - r))) :=
      le_min (le_of_lt Real.pi_pos) (by positivity)
    have hmin_le_B : min Real.pi (2 * Real.sqrt 2 * Real.log (1 / (1 - r))) ≤ B :=
      (min_le_right _ _).trans htheta_le_B
    have hcos_mono : Real.cos B ≤ LFn r := by
      unfold LFn
      exact Real.strictAntiOn_cos.antitoneOn ⟨hmin_nn, min_le_left _ _⟩ ⟨le_of_lt hBpos, hBpi⟩ hmin_le_B
    have htaylor := cos_ge_taylor14 B (le_of_lt hBpos)
    have hrat_le : (lNum : ℝ) / 500 ≤
        1 - B ^ 2 / 2 + B ^ 4 / 24 - B ^ 6 / 720 + B ^ 8 / 40320 - B ^ 10 / 3628800 +
          B ^ 12 / 479001600 - B ^ 14 / 87178291200 := by
      have hineqR : ((lNum * 87178291200 * (10000 : Int) ^ 14 : Int) : ℝ) ≤
          ((500 * cosTaylor14Num bVal : Int) : ℝ) := Int.cast_le.mpr hcos_ineq
      dsimp only [cosTaylor14Num] at hineqR
      push_cast at hineqR
      dsimp only [B]
      linarith
    exact hrat_le.trans (htaylor.trans hcos_mono)

-- ============================================================
-- Section 5: Certified Slice Data, Analytic Slice 0, and Target Theorem 3
-- ============================================================

private def slicesChunk0 : List (Int × Int × Int × Int × Int × Int) := [(1, (-1910), (-1828), 493, 1619, 1), (2, (-1861), (-1753), 484, 2463, 1), (3, (-1775), (-1647), 472, 3333, 1), (4, (-1663), (-1527), 455, 4230, 1), (5, (-1540), (-1403), 434, 5159, 1)]
private def slicesChunk1 : List (Int × Int × Int × Int × Int × Int) := [(6, (-1412), (-1278), 409, 6117, 1), (7, (-1284), (-1153), 378, 7111, 1), (8, (-1162), (-1035), 343, 8138, 1), (9, (-1040), (-917), 302, 9205, 2), (10, (-930), (-814), 256, 10315, 2)]
private def slicesChunk2 : List (Int × Int × Int × Int × Int × Int) := [(11, (-831), (-723), 205, 11471, 2), (12, (-741), (-642), 149, 12674, 2), (13, (-662), (-571), 88, 13931, 2), (14, (-591), (-510), 23, 15246, 2), (15, (-521), (-457), (-46), 16627, 2)]
private def slicesChunk3 : List (Int × Int × Int × Int × Int × Int) := [(16, (-458), (-411), (-118), 18077, 2), (17, (-412), (-371), (-191), 19608, 2), (18, (-371), (-335), (-263), 21224, 2), (19, (-336), (-304), (-331), 22938, 2), (20, (-305), (-277), (-394), 24764, 2)]
private def slicesChunk4 : List (Int × Int × Int × Int × Int × Int) := [(21, (-278), (-253), (-446), 26716, 2), (22, (-263), (-242), (-484), 28811, 2), (23, (-252), (-236), (-500), 31076, 2), (24, (-218), (-209), (-500), 0, 2), (25, (-209), (-210), (-500), 0, 2)]
private def slicesChunk5 : List (Int × Int × Int × Int × Int × Int) := [(26, (-205), (-221), (-500), 0, 2), (27, (-214), (-236), (-500), 0, 1), (28, (-238), (-256), (-500), 0, 1), (29, (-263), (-277), (-500), 0, 1), (30, (-282), (-286), (-500), 0, 1)]
private def slicesChunk6 : List (Int × Int × Int × Int × Int × Int) := [(31, (-285), (-272), (-500), 0, 2), (32, (-275), (-243), (-500), 0, 1), (33, (-235), (-186), (-500), 0, 1), (34, (-181), (-108), (-500), 0, 1), (35, (-109), (-5), (-500), 0, 1)]

private def allSlices : List (Int × Int × Int × Int × Int × Int) :=
  slicesChunk0 ++ slicesChunk1 ++ slicesChunk2 ++ slicesChunk3 ++
  slicesChunk4 ++ slicesChunk5 ++ slicesChunk6

private theorem step5_chunk0 :
    slicesChunk0.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk1 :
    slicesChunk1.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk2 :
    slicesChunk2.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk3 :
    slicesChunk3.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk4 :
    slicesChunk4.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk5 :
    slicesChunk5.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide
private theorem step5_chunk6 :
    slicesChunk6.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by decide

private theorem step5_L_check :
    allSlices.all (fun (i, _, _, lNum, bVal, _) => checkLBound i lNum bVal && decide (lNum < 500)) = true := by decide

private lemma allSlices_certified :
    allSlices.all (fun (i, p0, p1, lNum, _, nt) => checkSlice i p0 p1 lNum nt) = true := by
  dsimp only [allSlices]
  simp only [List.all_append, step5_chunk0, step5_chunk1, step5_chunk2, step5_chunk3,
    step5_chunk4, step5_chunk5, step5_chunk6, Bool.and_self]

private def sliceParams : Fin 36 → Int × Int × Int × Int × Int
  | ⟨0, _⟩ => (-2000, -2000, -500, 0, 0)
  | ⟨1, _⟩ => ((-1910), (-1828), 493, 1619, 1)
  | ⟨2, _⟩ => ((-1861), (-1753), 484, 2463, 1)
  | ⟨3, _⟩ => ((-1775), (-1647), 472, 3333, 1)
  | ⟨4, _⟩ => ((-1663), (-1527), 455, 4230, 1)
  | ⟨5, _⟩ => ((-1540), (-1403), 434, 5159, 1)
  | ⟨6, _⟩ => ((-1412), (-1278), 409, 6117, 1)
  | ⟨7, _⟩ => ((-1284), (-1153), 378, 7111, 1)
  | ⟨8, _⟩ => ((-1162), (-1035), 343, 8138, 1)
  | ⟨9, _⟩ => ((-1040), (-917), 302, 9205, 2)
  | ⟨10, _⟩ => ((-930), (-814), 256, 10315, 2)
  | ⟨11, _⟩ => ((-831), (-723), 205, 11471, 2)
  | ⟨12, _⟩ => ((-741), (-642), 149, 12674, 2)
  | ⟨13, _⟩ => ((-662), (-571), 88, 13931, 2)
  | ⟨14, _⟩ => ((-591), (-510), 23, 15246, 2)
  | ⟨15, _⟩ => ((-521), (-457), (-46), 16627, 2)
  | ⟨16, _⟩ => ((-458), (-411), (-118), 18077, 2)
  | ⟨17, _⟩ => ((-412), (-371), (-191), 19608, 2)
  | ⟨18, _⟩ => ((-371), (-335), (-263), 21224, 2)
  | ⟨19, _⟩ => ((-336), (-304), (-331), 22938, 2)
  | ⟨20, _⟩ => ((-305), (-277), (-394), 24764, 2)
  | ⟨21, _⟩ => ((-278), (-253), (-446), 26716, 2)
  | ⟨22, _⟩ => ((-263), (-242), (-484), 28811, 2)
  | ⟨23, _⟩ => ((-252), (-236), (-500), 31076, 2)
  | ⟨24, _⟩ => ((-218), (-209), (-500), 0, 2)
  | ⟨25, _⟩ => ((-209), (-210), (-500), 0, 2)
  | ⟨26, _⟩ => ((-205), (-221), (-500), 0, 2)
  | ⟨27, _⟩ => ((-214), (-236), (-500), 0, 1)
  | ⟨28, _⟩ => ((-238), (-256), (-500), 0, 1)
  | ⟨29, _⟩ => ((-263), (-277), (-500), 0, 1)
  | ⟨30, _⟩ => ((-282), (-286), (-500), 0, 1)
  | ⟨31, _⟩ => ((-285), (-272), (-500), 0, 2)
  | ⟨32, _⟩ => ((-275), (-243), (-500), 0, 1)
  | ⟨33, _⟩ => ((-235), (-186), (-500), 0, 1)
  | ⟨34, _⟩ => ((-181), (-108), (-500), 0, 1)
  | ⟨35, _⟩ => ((-109), (-5), (-500), 0, 1)
  | ⟨_, _⟩ => (-2000, -2000, -500, 0, 0)

private def phiP0 (i : Fin 36) : Int := (sliceParams i).1
private def phiP1 (i : Fin 36) : Int := (sliceParams i).2.1
private def phiLNum (i : Fin 36) : Int := (sliceParams i).2.2.1
private def phiBVal (i : Fin 36) : Int := (sliceParams i).2.2.2.1
private def phiNt (i : Fin 36) : Int := (sliceParams i).2.2.2.2

private theorem sliceParams_mem_allSlices :
    ∀ i : Fin 36, 1 ≤ i.1 →
      ((i.1 : Int), phiP0 i, phiP1 i, phiLNum i, phiBVal i, phiNt i) ∈ allSlices := by decide

private theorem sum_phi_endpoints :
    (∑ i : Fin 36, (phiP0 i + phiP1 i)) = -48508 := by decide

noncomputable def phiSlice (i : Fin 36) (r : ℝ) : ℝ :=
  Set.indicator (Set.Ioc ((i.1 : ℝ) / 36) (((i.1 : ℝ) + 1) / 36))
    (fun r => ((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000) r

noncomputable def phiFn (r : ℝ) : ℝ := ∑ i : Fin 36, phiSlice i r

private lemma phiSlice_intervalIntegrable (i : Fin 36) :
    IntervalIntegrable (phiSlice i) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun r : ℝ =>
      ((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000) := by
    fun_prop
  have hint : MeasureTheory.IntegrableOn
      (fun r : ℝ => ((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000)
      (Set.Ioc 0 1) MeasureTheory.volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact hint.indicator measurableSet_Ioc

theorem phiFn_intervalIntegrable : IntervalIntegrable phiFn MeasureTheory.volume 0 1 := by
  unfold phiFn
  exact IntervalIntegrable.sum Finset.univ (fun i _ => phiSlice_intervalIntegrable i)

private lemma phiSlice_integral (i : Fin 36) :
    (∫ r in (0 : ℝ)..1, phiSlice i r) = ((phiP0 i + phiP1 i : Int) : ℝ) / 72000 := by
  set a : ℝ := (i.1 : ℝ) / 36
  set b : ℝ := ((i.1 : ℝ) + 1) / 36
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb1 : b ≤ 1 := by
    have hi : (i.1 : ℝ) + 1 ≤ 36 := by exact_mod_cast i.2
    dsimp [b]; linarith
  have hstep1 : (∫ r in (0 : ℝ)..1, phiSlice i r) =
      ∫ r in a..b, ((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000 := by
    unfold phiSlice
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le hab,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc a b = Set.Ioc a b :=
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc ha0 hb1)
    rw [hinter]
  rw [hstep1]
  let F : ℝ → ℝ := fun r =>
    ((phiP0 i : ℝ) * (36 * r - (i.1 : ℝ)) +
      ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ)) ^ 2 / 2) / 36000
  have hFderiv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt F (((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000) r := by
    intro r _
    have hlin : HasDerivAt (fun t => 36 * t - (i.1 : ℝ)) 36 r := by
      simpa using (hd_cmul (36 : ℝ) (hasDerivAt_id' r)).sub_const (i.1 : ℝ)
    have hsq : HasDerivAt (fun t => (36 * t - (i.1 : ℝ)) ^ 2) ((2 : Nat) * (36 * r - (i.1 : ℝ)) ^ (2 - 1) * 36) r := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (36 * r - (i.1 : ℝ))).comp r hlin
    have h1 := hd_cmul (phiP0 i : ℝ) hlin
    have h2 := hd_cdiv (hd_cmul ((phiP1 i - phiP0 i : Int) : ℝ) hsq) 2
    convert hd_cdiv (hd_add h1 h2) 36000 using 1
    norm_num; ring
  have hcont : Continuous (fun r : ℝ =>
      ((phiP0 i : ℝ) + ((phiP1 i - phiP0 i : Int) : ℝ) * (36 * r - (i.1 : ℝ))) / 1000) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hcont.intervalIntegrable a b)]
  dsimp only [F, a, b]
  push_cast
  ring

theorem phiFn_integral_ge : (∫ r in (0 : ℝ)..1, phiFn r) ≥ -(675 / 1000 : ℝ) := by
  have heq : (∫ r in (0 : ℝ)..1, phiFn r) = -(48508 / 72000 : ℝ) := by
    unfold phiFn
    rw [intervalIntegral.integral_finsetSum (fun i _ => phiSlice_intervalIntegrable i)]
    simp_rw [phiSlice_integral]
    rw [← Finset.sum_div]
    have hsumR : (∑ i : Fin 36, ((phiP0 i + phiP1 i : Int) : ℝ)) = (-48508 : ℝ) := by
      rw [← Int.cast_sum, sum_phi_endpoints]
      norm_num
    rw [hsumR]
    norm_num
  rw [heq]
  norm_num

-- Clean small-context polynomial helpers on [0, 1/36] for slice 0
private lemma slice0_poly_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 36) :
    1 ≤ qFn r ∧ qFn r ≤ 104 / 100 ∧
    -(35 / 100 : ℝ) ≤ sFn r ∧ sFn r ≤ -(33 / 100 : ℝ) ∧
    -(33 / 10 : ℝ) ≤ bFn r ∧ bFn r ≤ -(322 / 100 : ℝ) ∧
    0 ≤ wFn r ∧ wFn r ≤ 1 / 9 ∧
    2 ≤ gamFn r ∧ gamFn r ≤ 225 / 100 ∧
    -(1 / 10 : ℝ) ≤ betaFn r ∧ betaFn r ≤ 0 := by
  have hr2_hi : r ^ 2 ≤ 1 / 1296 := by
    have : r ^ 2 ≤ (1 / 36 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
    linarith only [this]
  have hr2_lo : 0 ≤ r ^ 2 := sq_nonneg r
  have hr3_hi : r ^ 3 ≤ 1 / 46656 := by
    have : r ^ 3 ≤ (1 / 36 : ℝ) ^ 3 := pow_le_pow_left₀ hr0 hr1 3
    linarith only [this]
  have hr3_lo : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hb_lo : -(33 / 10 : ℝ) ≤ bFn r := by unfold bFn; linarith only [hr0, hr1, hr2_lo, hr2_hi]
  have hb_hi : bFn r ≤ -(322 / 100 : ℝ) := by unfold bFn; linarith only [hr0, hr2_lo]
  have hw_lo : 0 ≤ wFn r := by
    unfold wFn
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hr2_hi])) hr0
  have hw_hi : wFn r ≤ 1 / 9 := by
    unfold wFn
    have h1 : 4 * (1 - r ^ 2) * r = 4 * r - 4 * r ^ 3 := by ring
    linarith only [h1, hr1, hr3_lo]
  have h1mr2_le : (1 - r) ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [hr1]) (by linarith only [hr0])
  have hbeta_lo : -(1 / 10 : ℝ) ≤ betaFn r := by
    unfold betaFn
    have h1 : (1 - r) ^ 2 * r ≤ 1 / 36 := by
      have : (1 - r) ^ 2 * r ≤ 1 * (1 / 36) := mul_le_mul h1mr2_le hr1 hr0 (by norm_num)
      linarith only [this]
    have h2 : (1 - r) ^ 2 * r * (-(33 / 10 : ℝ)) ≤ (1 - r) ^ 2 * r * bFn r :=
      mul_le_mul_of_nonneg_left hb_lo (mul_nonneg (sq_nonneg _) hr0)
    linarith only [h1, h2]
  have hbeta_hi : betaFn r ≤ 0 := by
    unfold betaFn
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hr0) (by linarith only [hb_hi])
  have hr2_le_r : r ^ 2 ≤ r / 36 := by
    have : r * r ≤ r * (1 / 36) := mul_le_mul_of_nonneg_left hr1 hr0
    linarith only [this, sq r]
  refine ⟨by unfold qFn; linarith only [hr0, hr2_le_r, hr3_lo],
    by unfold qFn; linarith only [hr1, hr2_lo, hr3_hi],
    by unfold sFn; linarith only [hr1, hr2_hi],
    by unfold sFn; linarith only [hr0, hr2_lo],
    hb_lo, hb_hi, hw_lo, hw_hi,
    by unfold gamFn; linarith only [hr1, hr2_lo, hr3_hi],
    by unfold gamFn; linarith only [hr0, hr2_le_r, hr3_lo],
    hbeta_lo, hbeta_hi⟩

private lemma slice0_deriv_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 36) :
    -(192 / 100 : ℝ) ≤ gDerivFn r ∧
    hDerivFn r ≤ 1 ∧
    5 ≤ a0Fn r ∧
    -(4 : ℝ) ≤ betaDerivFn r ∧ betaDerivFn r ≤ 4 := by
  have hr2 : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 / 1296 := ⟨sq_nonneg r, by nlinarith⟩
  have h1mr2 : (35 / 36 : ℝ) ^ 2 ≤ (1 - r) ^ 2 ∧ (1 - r) ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h1mr3 : (35 / 36 : ℝ) ^ 3 ≤ (1 - r) ^ 3 ∧ (1 - r) ^ 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hpb := slice0_poly_bounds r hr0 hr1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · set u : ℝ := 1 / 36 - r
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hid : gDerivFn r + 192 / 100 =
        29 / 3600 + (28 / 25) * u + 27 * u ^ 2 +
        r ^ 2 * (123 / 50 - 72 * r) + r ^ 4 * (377 / 5 - (1419 / 50) * r) := by
      unfold gDerivFn qFn; dsimp [u]; ring
    have ht1 : 0 ≤ 123 / 50 - 72 * r := by linarith
    have ht2 : 0 ≤ 377 / 5 - (1419 / 50) * r := by linarith
    have hnn : 0 ≤ gDerivFn r + 192 / 100 := by rw [hid]; positivity
    linarith
  · unfold hDerivFn
    have hs' : -(56 / 100 : ℝ) - 2 * (36 / 100) * r ≤ 0 := by linarith
    have h1 : -3 * (1 - r) ^ 2 * sFn r ≤ 3 * 1 * (35 / 100 : ℝ) := by
      have : -(35 / 100 : ℝ) ≤ sFn r := hpb.2.2.1
      have : (1 - r) ^ 2 * (-sFn r) ≤ 1 * (35 / 100 : ℝ) :=
        mul_le_mul h1mr2.2 (by linarith) (by linarith [hpb.2.2.2.1]) (by norm_num)
      linarith
    have h2 : (1 - r) ^ 3 * (-(56 / 100 : ℝ) - 2 * (36 / 100) * r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [h1mr3.1]) hs'
    have h3 : (1 - r) ^ 3 * (-(56 / 100 : ℝ) - 2 * (36 / 100) * r) ≤ (35 / 36 : ℝ) ^ 3 * (-(56 / 100 : ℝ)) := by
      have ha : (1 - r) ^ 3 * (-(56 / 100 : ℝ) - 2 * (36 / 100) * r) ≤ (1 - r) ^ 3 * (-(56 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [h1mr3.1])
      have hb : (1 - r) ^ 3 * (-(56 / 100 : ℝ)) ≤ (35 / 36 : ℝ) ^ 3 * (-(56 / 100 : ℝ)) :=
        mul_le_mul_of_nonpos_right h1mr3.1 (by norm_num)
      linarith
    linarith
  · unfold a0Fn gamDerivFn a1Fn
    have hb2 : (bFn r) ^ 2 ≤ (33 / 10 : ℝ) ^ 2 := by
      have : 0 ≤ (33 / 10 - bFn r) * (33 / 10 + bFn r) :=
        mul_nonneg (by linarith [hpb.2.2.2.2.2.1]) (by linarith [hpb.2.2.2.2.1])
      linarith
    have hprod : (1 - r) * r ≤ 1 / 36 := by nlinarith
    have ha1 : (1 / 2 : ℝ) * (1 - r) * r * (bFn r) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 36) * (33 / 10 : ℝ) ^ 2 := by
      have : ((1 - r) * r) * (bFn r) ^ 2 ≤ (1 / 36 : ℝ) * (33 / 10 : ℝ) ^ 2 :=
        mul_le_mul hprod hb2 (sq_nonneg _) (by norm_num)
      linarith
    linarith [hr2.1, hr2.2]
  · have hexp : betaDerivFn r + 4 =
        39 / 50 + r * (609 / 50 - (1353 / 50) * r) + r ^ 3 * (253 / 5 - (65 / 2) * r) := by
      unfold betaDerivFn bFn; ring
    have ht1 : 0 ≤ 609 / 50 - (1353 / 50) * r := by linarith
    have ht2 : 0 ≤ 253 / 5 - (65 / 2) * r := by linarith
    have hnn : 0 ≤ betaDerivFn r + 4 := by rw [hexp]; positivity
    linarith
  · have hexp : 4 - betaDerivFn r =
        361 / 50 - (609 / 50) * r + r ^ 2 * (1353 / 50 - (253 / 5) * r) + (65 / 2) * r ^ 4 := by
      unfold betaDerivFn bFn; ring
    have ht0 : 0 ≤ 361 / 50 - (609 / 50) * r := by linarith
    have ht1 : 0 ≤ 1353 / 50 - (253 / 5) * r := by linarith
    have hnn : 0 ≤ 4 - betaDerivFn r := by rw [hexp]; positivity
    linarith

-- Analytic geometry bounds on slice 0: r in (0, 1/36]
private lemma step5_slice0_geom (r x y : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 36)
    (hxL : LFn r ≤ x) (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    (99 / 100 : ℝ) ≤ x ∧ x ≤ 1 ∧ 1 - x ^ 2 ≤ 8 / 1225 ∧
    y ^ 2 ≤ 8 / 1225 ∧ y ^ 2 / (2 * r) ≤ 144 / 1225 := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1mr_ge : (35 / 36 : ℝ) ≤ 1 - r := by linarith
  have hlog_le : Real.log (1 / (1 - r)) ≤ r / (1 - r) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mr_pos)
    have heq : 1 / (1 - r) - 1 = r / (1 - r) := by field_simp; ring
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / (1 - r)) :=
    Real.log_nonneg ((one_le_div h1mr_pos).mpr (by linarith))
  set theta : ℝ := 2 * Real.sqrt 2 * Real.log (1 / (1 - r))
  have htheta_nn : 0 ≤ theta := by dsimp [theta]; positivity
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hr_div_le : r / (1 - r) ≤ 1 / 35 := by
    rw [div_le_div_iff₀ h1mr_pos (by norm_num)]
    linarith
  have htheta_le : theta ≤ 2 * Real.sqrt 2 * (r / (1 - r)) := by
    dsimp [theta]; nlinarith [Real.sqrt_nonneg 2]
  have htheta_le_pi : theta ≤ Real.pi := by
    have h1 : theta ≤ 4 / 35 := by nlinarith [Real.sqrt_nonneg 2]
    linarith [Real.pi_gt_d6]
  have hLFn_eq : LFn r = Real.cos theta := by
    unfold LFn; dsimp [theta]; rw [min_eq_right htheta_le_pi]
  have h1mx_le : 1 - x ≤ 4 * (r ^ 2 / (1 - r) ^ 2) := by
    have hcos : 1 - theta ^ 2 / 2 ≤ Real.cos theta := cos_ge_one_sub_sq_div_two theta htheta_nn
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htsq : theta ^ 2 ≤ 8 * (r ^ 2 / (1 - r) ^ 2) := by
      have h1 : theta ^ 2 ≤ (2 * Real.sqrt 2 * (r / (1 - r))) ^ 2 :=
        pow_le_pow_left₀ htheta_nn htheta_le 2
      have h2 : (2 * Real.sqrt 2 * (r / (1 - r))) ^ 2 = 8 * (r ^ 2 / (1 - r) ^ 2) := by
        rw [mul_pow, mul_pow, div_pow, hsq2]; ring
      linarith
    rw [hLFn_eq] at hxL
    linarith
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hr_div_sq : r ^ 2 / (1 - r) ^ 2 ≤ 1 / 1225 := by
    have : (r / (1 - r)) ^ 2 ≤ (1 / 35) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hr0) (le_of_lt h1mr_pos)) hr_div_le 2
    rw [div_pow] at this
    linarith
  have h1mx_num : 1 - x ≤ 4 / 1225 := by linarith
  have hx_ge : (99 / 100 : ℝ) ≤ x := by linarith
  have h1mx2_le : 1 - x ^ 2 ≤ 8 * (r ^ 2 / (1 - r) ^ 2) := by
    have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    have hle1 : (1 + x) * (1 - x) ≤ 2 * (1 - x) := by nlinarith
    linarith
  have hu_le_1mx2 : y ^ 2 ≤ 1 - x ^ 2 := by linarith
  have h1mx2_num : 1 - x ^ 2 ≤ 8 / 1225 := by linarith
  have hu_le_num : y ^ 2 ≤ 8 / 1225 := by linarith
  have hu_div_2r : y ^ 2 / (2 * r) ≤ 144 / 1225 := by
    have h1 : y ^ 2 / (2 * r) ≤ (8 * (r ^ 2 / (1 - r) ^ 2)) / (2 * r) :=
      div_le_div_of_nonneg_right (hu_le_1mx2.trans h1mx2_le) (by positivity)
    have h2 : (8 * (r ^ 2 / (1 - r) ^ 2)) / (2 * r) = 4 * r / (1 - r) ^ 2 := by
      field_simp [ne_of_gt hr0, ne_of_gt h1mr_pos]; ring
    have h3 : 4 * r / (1 - r) ^ 2 ≤ 144 / 1225 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (35 / 36 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
      nlinarith
    linarith
  exact ⟨hx_ge, hx1, h1mx2_num, hu_le_num, hu_div_2r⟩

-- Analytic bound on slice 0: r in (0, 1/36]
private lemma step5_slice0_bound (r x y Z : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 36)
    (hxL : LFn r ≤ x) (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    -(2 : ℝ) ≤ PsiFn r x y Z := by
  have h1mr_pos : 0 < 1 - r := by linarith
  obtain ⟨hx_ge, hx1, h1mx2_num, hu_le_num, hu_div_2r⟩ := step5_slice0_geom r x y hr0 hr1 hxL hxy
  set u : ℝ := y ^ 2
  have hu0 : 0 ≤ u := sq_nonneg y
  obtain ⟨hq_lo, hq_hi, hs_lo, hs_hi, hb_lo, hb_hi, hw_nn, hw_hi, hgam_lo, hgam_hi, hbeta_lo, hbeta_hi⟩ :=
    slice0_poly_bounds r (le_of_lt hr0) hr1
  obtain ⟨hgD_lo, hhD_hi, ha0_ge, hbD_lo, hbD_hi⟩ :=
    slice0_deriv_bounds r (le_of_lt hr0) hr1
  have hterm1 : -(192 / 100 : ℝ) ≤ (gDerivFn r + tlam * wFn r) * x := by
    have h1 : -(192 / 100 : ℝ) ≤ gDerivFn r + tlam * wFn r := by unfold tlam; linarith only [hgD_lo, hw_nn]
    have h2 : -(192 / 100 : ℝ) * 1 ≤ -(192 / 100 : ℝ) * x := by linarith only [hx1]
    have h3 : -(192 / 100 : ℝ) * x ≤ (gDerivFn r + tlam * wFn r) * x :=
      mul_le_mul_of_nonneg_right h1 (by linarith only [hx_ge])
    linarith only [h2, h3]
  have hterm2 : -(8 / 1225 : ℝ) ≤ -((hDerivFn r + betaFn r * wFn r) * u) := by
    have hbw : betaFn r * wFn r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbeta_hi hw_nn
    have h1 : (hDerivFn r + betaFn r * wFn r) * u ≤ 1 * u :=
      mul_le_mul_of_nonneg_right (by linarith only [hhD_hi, hbw]) hu0
    linarith only [h1, hu_le_num]
  have hterm3 : -(16 / 1225 : ℝ) ≤ (1 - r) ^ 3 / (2 * r) * ((1 - x ^ 2) * (1 - (qFn r) ^ 2)) := by
    have hfac : (1 - (qFn r) ^ 2) / (2 * r) =
        -((114 / 100 : ℝ) - (89 / 100) * r + (473 / 100) * r ^ 2) * (1 + qFn r) / 2 := by
      unfold qFn; have := ne_of_gt hr0; field_simp; ring
    have hfac_ge : -(2 : ℝ) ≤ (1 - (qFn r) ^ 2) / (2 * r) := by
      rw [hfac]
      have h1 : (114 / 100 : ℝ) - (89 / 100) * r + (473 / 100) * r ^ 2 ≤ 12 / 10 := by
        have hr2 : r ^ 2 ≤ 1 / 1296 := by
          have : r ^ 2 ≤ (1 / 36 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hr0) hr1 2
          linarith only [this]
        linarith only [hr0, hr1, hr2]
      have h2 : 0 ≤ (114 / 100 : ℝ) - (89 / 100) * r + (473 / 100) * r ^ 2 := by
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        linarith only [hr1, hr2]
      have h3 : 1 + qFn r ≤ 21 / 10 := by linarith only [hq_hi]
      have hprod := mul_le_mul h1 h3 (by linarith only [hq_lo]) (by norm_num)
      linarith only [hprod]
    have hrew : (1 - r) ^ 3 / (2 * r) * ((1 - x ^ 2) * (1 - (qFn r) ^ 2)) =
        (1 - r) ^ 3 * (1 - x ^ 2) * ((1 - (qFn r) ^ 2) / (2 * r)) := by ring
    rw [hrew]
    have h1mr3_nn : 0 ≤ (1 - r) ^ 3 := pow_nonneg (le_of_lt h1mr_pos) 3
    have h1mr3_le : (1 - r) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt h1mr_pos) (by linarith only [hr0])
    have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by linarith only [hxy, hu0]
    have hcoeff_nn : 0 ≤ (1 - r) ^ 3 * (1 - x ^ 2) := mul_nonneg h1mr3_nn h1mx2_nn
    have hcoeff_le : (1 - r) ^ 3 * (1 - x ^ 2) ≤ 8 / 1225 := by
      have h1 : (1 - r) ^ 3 * (1 - x ^ 2) ≤ 1 * (1 - x ^ 2) :=
        mul_le_mul_of_nonneg_right h1mr3_le h1mx2_nn
      linarith only [h1, h1mx2_num]
    have hstep := mul_le_mul_of_nonneg_left hfac_ge hcoeff_nn
    linarith only [hstep, hcoeff_le]
  have hterm4 : -(144 / 6125 : ℝ) ≤
      -((1 - r) ^ 3 / (2 * r) * (u * (1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2))) := by
    have hxq : (99 / 100 : ℝ) ≤ x * qFn r := by
      calc (99 / 100 : ℝ) = (99 / 100 : ℝ) * 1 := by ring
        _ ≤ x * qFn r := mul_le_mul hx_ge hq_lo (by norm_num) (by linarith)
    have h4xqs : 4 * x * qFn r * sFn r ≤ -(130 / 100 : ℝ) := by
      have ha : (4 * (99 / 100 : ℝ)) * sFn r ≤ (4 * (99 / 100 : ℝ)) * (-(33 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_hi (by norm_num)
      have hb : 4 * (x * qFn r) * sFn r ≤ 4 * (99 / 100 : ℝ) * sFn r :=
        mul_le_mul_of_nonpos_right (by linarith only [hxq]) (by linarith only [hs_hi])
      linarith only [ha, hb]
    have h4s2 : 4 * (1 - u) * (sFn r) ^ 2 ≤ 49 / 100 := by
      have hs2 : (sFn r) ^ 2 ≤ (35 / 100 : ℝ) ^ 2 := by
        have hmul : 0 ≤ (35 / 100 - sFn r) * (35 / 100 + sFn r) :=
          mul_nonneg (by linarith only [hs_hi]) (by linarith only [hs_lo])
        have hid : (35 / 100 - sFn r) * (35 / 100 + sFn r) = (35 / 100 : ℝ) ^ 2 - (sFn r) ^ 2 := by ring
        linarith only [hmul, hid]
      have h1 : 4 * (1 - u) * (sFn r) ^ 2 ≤ 4 * 1 * (35 / 100 : ℝ) ^ 2 :=
        mul_le_mul (by linarith only [hu0]) hs2 (sq_nonneg _) (by norm_num)
      linarith only [h1]
    have hbr : 1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2 ≤ 1 / 5 := by
      linarith only [h4xqs, h4s2]
    have hrew : (1 - r) ^ 3 / (2 * r) * (u * (1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2)) =
        (1 - r) ^ 3 * (u / (2 * r)) * (1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2) := by ring
    rw [hrew]
    have h1mr3_nn : 0 ≤ (1 - r) ^ 3 := pow_nonneg (le_of_lt h1mr_pos) 3
    have h1mr3_le : (1 - r) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt h1mr_pos) (by linarith only [hr0])
    have hu2r_nn : 0 ≤ u / (2 * r) := div_nonneg hu0 (mul_nonneg (by norm_num) (le_of_lt hr0))
    have hcoeff_nn : 0 ≤ (1 - r) ^ 3 * (u / (2 * r)) := mul_nonneg h1mr3_nn hu2r_nn
    have hcoeff_le : (1 - r) ^ 3 * (u / (2 * r)) ≤ 144 / 1225 := by
      have h1 : (1 - r) ^ 3 * (u / (2 * r)) ≤ 1 * (u / (2 * r)) :=
        mul_le_mul_of_nonneg_right h1mr3_le hu2r_nn
      linarith only [h1, hu_div_2r]
    have hstep := mul_le_mul_of_nonneg_left hbr hcoeff_nn
    linarith only [hstep, hcoeff_le]
  have hCZ : -(192 / 100 : ℝ) - 8 / 1225 - 16 / 1225 - 144 / 6125 ≤ CZFn r x u := by
    unfold CZFn
    have hsplit : (1 - r) ^ 3 / (2 * r) *
        ((1 - x ^ 2) * (1 - (qFn r) ^ 2) - u * (1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2)) =
        (1 - r) ^ 3 / (2 * r) * ((1 - x ^ 2) * (1 - (qFn r) ^ 2)) -
        (1 - r) ^ 3 / (2 * r) * (u * (1 + 4 * x * qFn r * sFn r + 4 * (1 - u) * (sFn r) ^ 2)) := by ring
    rw [hsplit]
    linarith only [hterm1, hterm2, hterm3, hterm4]
  have ha1_nn : 0 ≤ a1Fn r := by
    unfold a1Fn
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt h1mr_pos)) (le_of_lt hr0)) (sq_nonneg _)
  have hP_abs : -(10 : ℝ) ≤ PFn r x u ∧ PFn r x u ≤ 10 := by
    unfold PFn
    have hgw_nn : 0 ≤ 2 * gamFn r * wFn r :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hgam_lo])) hw_nn
    have hgw_le : 2 * gamFn r * wFn r ≤ 1 := by
      have h1 : 2 * gamFn r * wFn r ≤ 2 * (225 / 100 : ℝ) * (1 / 9) :=
        mul_le_mul (by linarith only [hgam_hi]) hw_hi hw_nn (by norm_num)
      linarith only [h1]
    have hxq_lo : 0 ≤ x * qFn r := mul_nonneg (by linarith only [hx_ge]) (by linarith only [hq_lo])
    have hxq_hi : x * qFn r ≤ 104 / 100 := by
      have h1 : x * qFn r ≤ 1 * (104 / 100 : ℝ) := mul_le_mul hx1 hq_hi (by linarith only [hq_lo]) (by norm_num)
      linarith only [h1]
    have h2s_lo : -(7 / 10 : ℝ) ≤ 2 * (1 - u) * sFn r := by
      have h1 : 2 * (1 - u) * (-(35 / 100 : ℝ)) ≤ 2 * (1 - u) * sFn r :=
        mul_le_mul_of_nonneg_left hs_lo (by linarith only [hu_le_num])
      linarith only [h1, hu0]
    have h2s_hi : 2 * (1 - u) * sFn r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu_le_num]) (by linarith only [hs_hi])
    have hbr_lo : -(1 : ℝ) ≤ x * qFn r + 2 * (1 - u) * sFn r := by linarith only [hxq_lo, h2s_lo]
    have hbr_hi : x * qFn r + 2 * (1 - u) * sFn r ≤ 11 / 10 := by linarith only [hxq_hi, h2s_hi]
    have h1mr2_nn : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
    have h1mr2_le : (1 - r) ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt h1mr_pos) (by linarith only [hr0])
    have hb2_lo : -(33 / 10 : ℝ) ≤ (1 - r) ^ 2 * bFn r := by
      have h1 : (1 - r) ^ 2 * (-(33 / 10 : ℝ)) ≤ (1 - r) ^ 2 * bFn r :=
        mul_le_mul_of_nonneg_left hb_lo h1mr2_nn
      linarith only [h1, h1mr2_le]
    have hb2_hi : (1 - r) ^ 2 * bFn r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mr2_nn (by linarith only [hb_hi])
    have hprod_lo : -(5 : ℝ) ≤ (1 - r) ^ 2 * bFn r * (x * qFn r + 2 * (1 - u) * sFn r) := by
      have h1 : (1 - r) ^ 2 * bFn r * (11 / 10 : ℝ) ≤ (1 - r) ^ 2 * bFn r * (x * qFn r + 2 * (1 - u) * sFn r) :=
        mul_le_mul_of_nonpos_left hbr_hi hb2_hi
      linarith only [h1, hb2_lo]
    have hprod_hi : (1 - r) ^ 2 * bFn r * (x * qFn r + 2 * (1 - u) * sFn r) ≤ 5 := by
      have h1 : (1 - r) ^ 2 * bFn r * (x * qFn r + 2 * (1 - u) * sFn r) ≤ (1 - r) ^ 2 * bFn r * (-(1 : ℝ)) :=
        mul_le_mul_of_nonpos_left hbr_lo hb2_hi
      linarith only [h1, hb2_lo]
    constructor <;> linarith only [hbD_lo, hbD_hi, hgw_nn, hgw_le, hprod_lo, hprod_hi]
  have hP2 : (PFn r x u) ^ 2 ≤ 100 := by
    have hmul : 0 ≤ (10 - PFn r x u) * (10 + PFn r x u) :=
      mul_nonneg (by linarith only [hP_abs.2]) (by linarith only [hP_abs.1])
    have hid : (10 - PFn r x u) * (10 + PFn r x u) = 100 - (PFn r x u) ^ 2 := by ring
    linarith only [hmul, hid]
  have hApos : 0 < a0Fn r + a1Fn r * u := by linarith only [ha0_ge, mul_nonneg ha1_nn hu0]
  have hsq_comp : 4 * (a0Fn r + a1Fn r * u) * (PsiFn r x y Z - CZFn r x u) + u * (PFn r x u) ^ 2 =
      (2 * (a0Fn r + a1Fn r * u) * Z + y * PFn r x u) ^ 2 := by
    unfold PsiFn; dsimp [u]; ring
  have hPsi_ge : CZFn r x u - u * (PFn r x u) ^ 2 / (4 * (a0Fn r + a1Fn r * u)) ≤ PsiFn r x y Z := by
    have hnn : 0 ≤ 4 * (a0Fn r + a1Fn r * u) * (PsiFn r x y Z - CZFn r x u) + u * (PFn r x u) ^ 2 := by
      rw [hsq_comp]; exact sq_nonneg _
    have hmul : 0 < 4 * (a0Fn r + a1Fn r * u) := mul_pos (by norm_num) hApos
    have heq : 4 * (a0Fn r + a1Fn r * u) *
        (PsiFn r x y Z - CZFn r x u + u * (PFn r x u) ^ 2 / (4 * (a0Fn r + a1Fn r * u))) =
        4 * (a0Fn r + a1Fn r * u) * (PsiFn r x y Z - CZFn r x u) + u * (PFn r x u) ^ 2 := by
      field_simp [ne_of_gt hApos]
    have hpos_sum : 0 ≤ PsiFn r x y Z - CZFn r x u + u * (PFn r x u) ^ 2 / (4 * (a0Fn r + a1Fn r * u)) :=
      nonneg_of_mul_nonneg_right (heq.symm ▸ hnn) hmul
    linarith only [hpos_sum]
  have hpen : u * (PFn r x u) ^ 2 / (4 * (a0Fn r + a1Fn r * u)) ≤ 40 / 1225 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hApos)]
    have hnum : u * (PFn r x u) ^ 2 ≤ (8 / 1225 : ℝ) * 100 :=
      mul_le_mul hu_le_num hP2 (sq_nonneg _) (by norm_num)
    have hden : 20 ≤ 4 * (a0Fn r + a1Fn r * u) := by linarith only [ha0_ge, mul_nonneg ha1_nn hu0]
    linarith only [hnum, hden]
  linarith only [hCZ, hPsi_ge, hpen]

theorem step5_calibration_bound :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x y Z : ℝ, LFn r ≤ x → x ^ 2 + y ^ 2 ≤ 1 → phiFn r ≤ PsiFn r x y Z := by
  intro r hr x y Z hxL hxy
  have h36r_pos : 0 < 36 * r := by linarith [hr.1]
  have h36r_lt : 36 * r < 36 := by linarith [hr.2]
  set k : Nat := Nat.ceil (36 * r) - 1
  have hceil_pos : 1 ≤ Nat.ceil (36 * r) := by
    have : 0 < Nat.ceil (36 * r) := Nat.ceil_pos.mpr h36r_pos
    omega
  have hceil_le : Nat.ceil (36 * r) ≤ 36 :=
    Nat.ceil_le.mpr (by norm_num; linarith [hr.2])
  have hk_lt : k < 36 := by dsimp [k]; omega
  let idx : Fin 36 := ⟨k, hk_lt⟩
  have hmem_idx : r ∈ Set.Ioc ((idx.1 : ℝ) / 36) (((idx.1 : ℝ) + 1) / 36) := by
    have hk1 : (idx.1 : ℝ) + 1 = (Nat.ceil (36 * r) : ℝ) := by
      dsimp [idx, k]
      have : Nat.ceil (36 * r) - 1 + 1 = Nat.ceil (36 * r) := by omega
      exact_mod_cast this
    constructor
    · rw [div_lt_iff₀ (by norm_num)]
      have hlt : (k : ℝ) < 36 * r := by
        by_contra hge
        push Not at hge
        have : Nat.ceil (36 * r) ≤ k := Nat.ceil_le.mpr hge
        dsimp [k] at this
        omega
      dsimp [idx]; linarith
    · rw [le_div_iff₀ (by norm_num), hk1]
      linarith [Nat.le_ceil (36 * r)]
  have hphi_eq : phiFn r =
      ((phiP0 idx : ℝ) + ((phiP1 idx - phiP0 idx : Int) : ℝ) * (36 * r - (idx.1 : ℝ))) / 1000 := by
    unfold phiFn
    rw [Finset.sum_eq_single idx]
    · unfold phiSlice
      exact Set.indicator_of_mem hmem_idx _
    · intro j _ hji
      unfold phiSlice
      apply Set.indicator_of_notMem
      intro hmem_j
      apply hji
      ext
      have h1 : (j.1 : ℝ) < (idx.1 : ℝ) + 1 := by linarith [hmem_j.1, hmem_idx.2]
      have h2 : (idx.1 : ℝ) < (j.1 : ℝ) + 1 := by linarith [hmem_idx.1, hmem_j.2]
      have h1N : j.1 < idx.1 + 1 := by exact_mod_cast h1
      have h2N : idx.1 < j.1 + 1 := by exact_mod_cast h2
      omega
    · intro hnot
      exact absurd (Finset.mem_univ idx) hnot
  rw [hphi_eq]
  by_cases hidx0 : idx.1 = 0
  · have hidx_eq : idx = ⟨0, by norm_num⟩ := Fin.ext hidx0
    rw [hidx_eq]
    have hval : ((phiP0 ⟨0, by norm_num⟩ : ℝ) +
        ((phiP1 ⟨0, by norm_num⟩ - phiP0 ⟨0, by norm_num⟩ : Int) : ℝ) * (36 * r - ((0 : Nat) : ℝ))) / 1000 =
        -(2 : ℝ) := by
      have hp0 : phiP0 ⟨0, by norm_num⟩ = -2000 := rfl
      have hp1 : phiP1 ⟨0, by norm_num⟩ = -2000 := rfl
      rw [hp0, hp1]
      norm_num
    rw [hval]
    have hr_le : r ≤ 1 / 36 := by
      have := hmem_idx.2
      rw [hidx0] at this
      simpa using this
    exact step5_slice0_bound r x y Z hr.1 hr_le hxL hxy
  · have hge1 : 1 ≤ idx.1 := by omega
    have hmem_all := sliceParams_mem_allSlices idx hge1
    have hchk_slice : checkSlice (idx.1 : Int) (phiP0 idx) (phiP1 idx) (phiLNum idx) (phiNt idx) = true := by
      have := List.all_eq_true.mp allSlices_certified _ hmem_all
      simpa using this
    have hchk_L_and : checkLBound (idx.1 : Int) (phiLNum idx) (phiBVal idx) = true ∧ phiLNum idx < 500 := by
      have := List.all_eq_true.mp step5_L_check _ hmem_all
      simpa [Bool.and_eq_true] using this
    have hL_le : (phiLNum idx : ℝ) / 500 ≤ LFn r := by
      apply checkLBound_sound (idx.1 : Int) (phiLNum idx) (phiBVal idx) hchk_L_and.1 r hr.1 hr.2
      have := hmem_idx.2
      simpa using this
    have hres := checkSlice_sound (idx.1 : Int) (phiP0 idx) (phiP1 idx) (phiLNum idx) (phiNt idx)
      (by omega) (by have := idx.2; omega) hchk_L_and.2 hchk_slice r x y Z
      (by simpa using le_of_lt hmem_idx.1) (by simpa using hmem_idx.2) (hL_le.trans hxL) hxy
    simpa using hres

end MSE3531282Cert

open scoped Real Topology BigOperators NNReal
open Set Filter MeasureTheory Metric

namespace MSE3531282Analytic

open MSE3531282Cert (gEps hEps qFn sFn bFn gamFn gFn hFn betaFn wFn tlam
  gDerivFn hDerivFn betaDerivFn gamDerivFn a1Fn a0Fn PFn CZFn PsiFn LFn)

abbrev R2 := OMA.S_mse_3531282.R2
abbrev closedDisk := OMA.S_mse_3531282.closedDisk
abbrev Cinf : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Basic R2 <-> C helpers and partial derivatives -/

noncomputable def vx : R2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
noncomputable def vy : R2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

noncomputable def toC_clm : R2 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

@[simp] lemma toC_re (p : R2) : (toC_clm p).re = p 0 := by
  simp [toC_clm]

@[simp] lemma toC_im (p : R2) : (toC_clm p).im = p 1 := by
  simp [toC_clm]

lemma norm_toC (p : R2) : ‖toC_clm p‖ = ‖p‖ := by
  have h1 : ‖toC_clm p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
    ring
  have h2 : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toC_clm p), norm_nonneg p]

noncomputable def ofC_clm : ℂ →L[ℝ] R2 :=
  Complex.reCLM.smulRight vx + Complex.imCLM.smulRight vy

@[simp] lemma ofC_apply_0 (z : ℂ) : ofC_clm z 0 = z.re := by
  simp [ofC_clm, vx, vy]

@[simp] lemma ofC_apply_1 (z : ℂ) : ofC_clm z 1 = z.im := by
  simp [ofC_clm, vx, vy]

@[simp] lemma toC_ofC (z : ℂ) : toC_clm (ofC_clm z) = z := by
  apply Complex.ext <;> simp

@[simp] lemma ofC_toC (p : R2) : ofC_clm (toC_clm p) = p := by
  ext i
  fin_cases i <;> simp

lemma norm_ofC (z : ℂ) : ‖ofC_clm z‖ = ‖z‖ := by
  rw [← norm_toC, toC_ofC]

noncomputable def polarPt (r α : ℝ) : R2 :=
  r • (Real.cos α • vx + Real.sin α • vy)

@[simp] lemma polarPt_0 (r α : ℝ) : polarPt r α 0 = r * Real.cos α := by
  simp [polarPt, vx, vy]

@[simp] lemma polarPt_1 (r α : ℝ) : polarPt r α 1 = r * Real.sin α := by
  simp [polarPt, vx, vy]

lemma toC_polarPt (r α : ℝ) : toC_clm (polarPt r α) = (r : ℂ) * Complex.exp (Complex.I * α) := by
  apply Complex.ext
  · rw [toC_re, polarPt_0, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  · rw [toC_im, polarPt_1, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

lemma norm_polarPt (r α : ℝ) : ‖polarPt r α‖ = |r| := by
  rw [← norm_toC, toC_polarPt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

lemma polarPt_mem_closedDisk {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    polarPt r α ∈ closedDisk := by
  change ‖polarPt r α - 0‖ ≤ 1
  rw [sub_zero, norm_polarPt, abs_of_nonneg hr0]
  exact hr1

lemma polarPt_mem_ball {r α R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    polarPt r α ∈ ball (0 : R2) R := by
  rw [mem_ball_zero_iff, norm_polarPt, abs_of_nonneg hr0]
  exact hrR

noncomputable def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : R2 → E) (p : R2) : E :=
  fderiv ℝ F p vx

noncomputable def dy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : R2 → E) (p : R2) : E :=
  fderiv ℝ F p vy

lemma r2_decomp (v : R2) : v = v 0 • vx + v 1 • vy := by
  ext i
  fin_cases i <;> simp [vx, vy]

lemma fderiv_r2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R2 → E) (p v : R2) :
    fderiv ℝ F p v = v 0 • dx F p + v 1 • dy F p := by
  conv_lhs => rw [r2_decomp v]
  simp [dx, dy]

/-! ### Step 1A: Smooth Polar Lift on an Open Ball -/

private lemma exists_angle_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * φ) = z := by
  refine ⟨Complex.arg z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private lemma normSq_eq_one_deriv_re_zero {R : ℝ} {G : R2 → ℂ}
    (hG : ContDiffOn ℝ Cinf G (ball (0 : R2) R))
    (hnorm : ∀ p ∈ ball (0 : R2) R, ‖G p‖ = 1)
    {p : R2} (hp : p ∈ ball (0 : R2) R) (v : R2) :
    (fderiv ℝ G p v * star (G p)).re = 0 := by
  have hGdiff : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
  have h1 : (fun q => (G q * star (G q)).re) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    have hnq : ‖G q‖ = 1 := hnorm q hq
    have : G q * star (G q) = ((‖G q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    rw [this, hnq]
    simp
  have hderiv0 : HasFDerivAt (fun q => (G q * star (G q)).re) (0 : R2 →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).congr_of_eventuallyEq h1
  have hGstar : HasFDerivAt (fun q => star (G q))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G p)) p :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hGdiff.hasFDerivAt
  have hmul : HasFDerivAt (fun q => G q * star (G q))
      (G p • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G p)) +
        star (G p) • fderiv ℝ G p) p :=
    hGdiff.hasFDerivAt.mul hGstar
  have hre : HasFDerivAt (fun q => (G q * star (G q)).re)
      (Complex.reCLM.comp (G p • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G p)) +
        star (G p) • fderiv ℝ G p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hmul
  have heq := hre.unique hderiv0
  have hv := congrArg (fun L => L v) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
    Complex.reCLM_apply, ContinuousLinearMap.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, Complex.add_re] at hv
  have hconj : (G p * star (fderiv ℝ G p v)).re = (fderiv ℝ G p v * star (G p)).re := by
    simp [Complex.star_def, Complex.mul_re]
    ring
  have hmulcomm : (star (G p) * fderiv ℝ G p v).re = (fderiv ℝ G p v * star (G p)).re := by
    rw [mul_comm]
  change (G p * star (fderiv ℝ G p v)).re + (star (G p) * fderiv ℝ G p v).re = 0 at hv
  linarith

private lemma fderiv_G_eq_I_mul_im {R : ℝ} {G : R2 → ℂ}
    (hG : ContDiffOn ℝ Cinf G (ball (0 : R2) R))
    (hnorm : ∀ p ∈ ball (0 : R2) R, ‖G p‖ = 1)
    {p : R2} (hp : p ∈ ball (0 : R2) R) (v : R2) :
    fderiv ℝ G p v = Complex.I * ((fderiv ℝ G p v * star (G p)).im : ℂ) * G p := by
  have hre := normSq_eq_one_deriv_re_zero hG hnorm hp v
  have hmul1 : fderiv ℝ G p v * star (G p) = Complex.I * ((fderiv ℝ G p v * star (G p)).im : ℂ) := by
    apply Complex.ext
    · rw [hre, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    · simp
  have hGstarG : star (G p) * G p = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm p hp]
    simp
  calc
    fderiv ℝ G p v = fderiv ℝ G p v * (star (G p) * G p) := by rw [hGstarG, mul_one]
    _ = (fderiv ℝ G p v * star (G p)) * G p := by ring
    _ = Complex.I * ((fderiv ℝ G p v * star (G p)).im : ℂ) * G p := by
      conv_lhs => rw [hmul1]

private noncomputable def polarOmega (G : R2 → ℂ) (p : R2) : R2 →L[ℝ] ℝ :=
  Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ).flip (star (G p))).comp (fderiv ℝ G p))

private lemma polarOmega_apply (G : R2 → ℂ) (p v : R2) :
    polarOmega G p v = (fderiv ℝ G p v * star (G p)).im := by
  change ((fderiv ℝ G p v) * star (G p)).im = _
  rfl

private lemma contDiffOn_fderiv_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} {f : E → F}
    (hf : ContDiffOn ℝ Cinf f (ball (0 : E) R)) :
    ContDiffOn ℝ Cinf (fderiv ℝ f) (ball (0 : E) R) := by
  have h1 : ContDiffOn ℝ Cinf (fderivWithin ℝ f (ball (0 : E) R)) (ball (0 : E) R) :=
    hf.fderivWithin isOpen_ball.uniqueDiffOn (m := Cinf) (by simp [Cinf])
  exact h1.congr fun p hp => (fderivWithin_of_isOpen isOpen_ball hp).symm

private lemma contDiffOn_polarOmega {R : ℝ} {G : R2 → ℂ}
    (hG : ContDiffOn ℝ Cinf G (ball (0 : R2) R)) :
    ContDiffOn ℝ Cinf (polarOmega G) (ball (0 : R2) R) := by
  have hfd : ContDiffOn ℝ Cinf (fderiv ℝ G) (ball (0 : R2) R) := contDiffOn_fderiv_ball hG
  have hstar : ContDiffOn ℝ Cinf (fun p => star (G p)) (ball (0 : R2) R) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hG
  have hL : ContDiffOn ℝ Cinf (fun p => (ContinuousLinearMap.mul ℝ ℂ).flip (star (G p))) (ball (0 : R2) R) :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip).contDiff.comp_contDiffOn hstar
  have hmul : ContDiffOn ℝ Cinf
      (fun p => ((ContinuousLinearMap.mul ℝ ℂ).flip (star (G p))).comp (fderiv ℝ G p))
      (ball (0 : R2) R) :=
    hL.clm_comp hfd
  exact contDiffOn_const.clm_comp hmul

private lemma polarOmega_curl_zero {R : ℝ} {G : R2 → ℂ}
    (hG : ContDiffOn ℝ Cinf G (ball (0 : R2) R))
    (hnorm : ∀ p ∈ ball (0 : R2) R, ‖G p‖ = 1)
    {p : R2} (hp : p ∈ ball (0 : R2) R) (v w : R2) :
    fderiv ℝ (fun q => polarOmega G q v) p w = fderiv ℝ (fun q => polarOmega G q w) p v := by
  have hformula (u1 u2 : R2) :
      fderiv ℝ (fun q => polarOmega G q u1) p u2 =
        (fderiv ℝ (fderiv ℝ G) p u2 u1 * star (G p)).im := by
    have hfdG : ContDiffAt ℝ Cinf (fderiv ℝ G) p :=
      (contDiffOn_fderiv_ball hG).contDiffAt (isOpen_ball.mem_nhds hp)
    have hfd_u1 : HasFDerivAt (fun q => fderiv ℝ G q u1)
        ((ContinuousLinearMap.apply ℝ ℂ u1).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
      (ContinuousLinearMap.apply ℝ ℂ u1).hasFDerivAt.comp p
        (hfdG.differentiableAt (by simp [Cinf])).hasFDerivAt
    have hGdiff : DifferentiableAt ℝ G p :=
      (hG.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
    have hstar : HasFDerivAt (fun q => star (G q))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G p)) p :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hGdiff.hasFDerivAt
    have hprod := hfd_u1.mul hstar
    have him : HasFDerivAt (fun q => (fderiv ℝ G q u1 * star (G q)).im) _ p :=
      Complex.imCLM.hasFDerivAt.comp p hprod
    have hEq : (fun q => polarOmega G q u1) = fun q => (fderiv ℝ G q u1 * star (G q)).im := by
      ext q; exact polarOmega_apply G q u1
    rw [hEq, him.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.apply_apply,
      Complex.imCLM_apply, ContinuousLinearMap.coe_coe, Complex.conjCLE_apply,
      smul_eq_mul, Complex.add_im]
    have h1 := fderiv_G_eq_I_mul_im hG hnorm hp u1
    have h2 := fderiv_G_eq_I_mul_im hG hnorm hp u2
    have hGstarG : G p * star (G p) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm p hp]; simp
    have hreal : (fderiv ℝ G p u1 * star (fderiv ℝ G p u2)).im = 0 := by
      rw [h1, h2]
      have hstar2 : star (Complex.I * ((fderiv ℝ G p u2 * star (G p)).im : ℂ) * G p) =
          (-Complex.I) * ((fderiv ℝ G p u2 * star (G p)).im : ℂ) * star (G p) := by
        simp [mul_assoc, Complex.star_def]
      rw [hstar2]
      have hsimp : (Complex.I * ((fderiv ℝ G p u1 * star (G p)).im : ℂ) * G p) *
          (-Complex.I * ((fderiv ℝ G p u2 * star (G p)).im : ℂ) * star (G p)) =
          (((fderiv ℝ G p u1 * star (G p)).im * (fderiv ℝ G p u2 * star (G p)).im : ℝ) : ℂ) *
            (G p * star (G p)) := by
        push_cast
        ring_nf
        simp [Complex.I_sq]
      rw [hsimp, hGstarG, mul_one, Complex.ofReal_im]
    have hswapmul : (star (G p) * fderiv ℝ (fderiv ℝ G) p u2 u1).im =
        (fderiv ℝ (fderiv ℝ G) p u2 u1 * star (G p)).im := by rw [mul_comm]
    change (fderiv ℝ G p u1 * star (fderiv ℝ G p u2)).im +
        (star (G p) * fderiv ℝ (fderiv ℝ G) p u2 u1).im = _
    rw [hreal, zero_add, hswapmul]
  rw [hformula v w, hformula w v]
  have hsymm : IsSymmSndFDerivAt ℝ G p :=
    (hG.contDiffAt (isOpen_ball.mem_nhds hp)).isSymmSndFDerivAt
      (by
        have : minSmoothness ℝ 2 = ((2 : ℕ∞) : WithTop ℕ∞) := by simp [minSmoothness]
        rw [this]; exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hsymm w v]

private noncomputable def polarF (G : R2 → ℂ) (q : R2) (s : ℝ) : ℝ :=
  polarOmega G (s • q) q

private noncomputable def polarF' (G : R2 → ℂ) (q : R2) (s : ℝ) : R2 →L[ℝ] ℝ :=
  polarOmega G (s • q) +
    s • ((ContinuousLinearMap.apply ℝ ℝ q).comp (fderiv ℝ (polarOmega G) (s • q)))

lemma smooth_polar_lift {R : ℝ} (hR : 0 < R) {G : R2 → ℂ}
    (hG : ContDiffOn ℝ Cinf G (ball (0 : R2) R))
    (hnorm : ∀ p ∈ ball (0 : R2) R, ‖G p‖ = 1) :
    ∃ Φ : R2 → ℝ, ContDiffOn ℝ Cinf Φ (ball (0 : R2) R) ∧
      ∀ p ∈ ball (0 : R2) R, G p = Complex.exp (Complex.I * Φ p) := by
  have h0mem : (0 : R2) ∈ ball (0 : R2) R := mem_ball_self hR
  obtain ⟨Φ₀, hΦ₀⟩ := exists_angle_of_norm_eq_one (G 0) (hnorm 0 h0mem)
  let Φ : R2 → ℝ := fun p => Φ₀ + ∫ s in (0 : ℝ)..1, polarF G p s
  have hω_smooth : ContDiffOn ℝ Cinf (polarOmega G) (ball (0 : R2) R) := contDiffOn_polarOmega hG
  have hFDeriv : ∀ p ∈ ball (0 : R2) R, HasFDerivAt Φ (polarOmega G p) p := by
    intro p hp
    have hpR : ‖p‖ < R := mem_ball_zero_iff.mp hp
    let δ : ℝ := (R - ‖p‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball_sub : closedBall p δ ⊆ ball (0 : R2) R := by
      intro q hq
      rw [mem_ball_zero_iff]
      have h1 : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by
        simpa [sub_add_cancel] using norm_add_le (q - p) p
      have h2 : ‖q - p‖ ≤ δ := mem_closedBall_iff_norm.mp hq
      dsimp only [δ] at h2
      linarith
    have hs_mem : ∀ q ∈ closedBall p δ, ∀ s ∈ Icc (0 : ℝ) 1, s • q ∈ ball (0 : R2) R := by
      intro q hq s hs
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hqR : ‖q‖ < R := mem_ball_zero_iff.mp (hball_sub hq)
      calc s * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg q)
        _ = ‖q‖ := one_mul _
        _ < R := hqR
    have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ ball p δ,
        HasFDerivAt (fun x => polarF G x s) (polarF' G q s) q := by
      intro s hs q hq
      have hsq : s • q ∈ ball (0 : R2) R := hs_mem q (ball_subset_closedBall hq) s hs
      have hω_at : DifferentiableAt ℝ (polarOmega G) (s • q) :=
        (hω_smooth.contDiffAt (isOpen_ball.mem_nhds hsq)).differentiableAt (by simp [Cinf])
      have h1 : HasFDerivAt (fun x : R2 => polarOmega G (s • x))
          ((fderiv ℝ (polarOmega G) (s • q)).comp (s • ContinuousLinearMap.id ℝ R2)) q :=
        hω_at.hasFDerivAt.comp q ((hasFDerivAt_id q).const_smul s)
      have h2 := h1.clm_apply (hasFDerivAt_id q)
      have heq : (polarOmega G (s • q)).comp (ContinuousLinearMap.id ℝ R2) +
          ((fderiv ℝ (polarOmega G) (s • q)).comp (s • ContinuousLinearMap.id ℝ R2)).flip (id q) =
          polarF' G q s := by
        ext v
        change polarOmega G (s • q) v + fderiv ℝ (polarOmega G) (s • q) (s • v) q =
          polarOmega G (s • q) v + s * fderiv ℝ (polarOmega G) (s • q) v q
        rw [map_smul]
        simp [smul_eq_mul]
      rw [heq] at h2
      exact h2
    have hF'_cont : ContinuousOn (fun x : R2 × ℝ => polarF' G x.1 x.2) (closedBall p δ ×ˢ Icc (0 : ℝ) 1) := by
      have hfdω : ContDiffOn ℝ Cinf (fderiv ℝ (polarOmega G)) (ball (0 : R2) R) :=
        contDiffOn_fderiv_ball hω_smooth
      have hsmul_cont : ContinuousOn (fun x : R2 × ℝ => x.2 • x.1) (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
        (continuous_snd.smul continuous_fst).continuousOn
      have hmaps : MapsTo (fun x : R2 × ℝ => x.2 • x.1) (closedBall p δ ×ˢ Icc (0 : ℝ) 1) (ball (0 : R2) R) :=
        fun x hx => hs_mem x.1 hx.1 x.2 hx.2
      have h1 : ContinuousOn (fun x : R2 × ℝ => polarOmega G (x.2 • x.1)) (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
        hω_smooth.continuousOn.comp hsmul_cont hmaps
      have h2 : ContinuousOn (fun x : R2 × ℝ => fderiv ℝ (polarOmega G) (x.2 • x.1))
          (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
        hfdω.continuousOn.comp hsmul_cont hmaps
      have h3 : ContinuousOn (fun x : R2 × ℝ => ContinuousLinearMap.apply ℝ ℝ x.1)
          (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
        (ContinuousLinearMap.flip (ContinuousLinearMap.id ℝ (R2 →L[ℝ] ℝ))).continuous.comp_continuousOn
          continuous_fst.continuousOn
      have h4 : ContinuousOn
          (fun x : R2 × ℝ => (ContinuousLinearMap.apply ℝ ℝ x.1).comp (fderiv ℝ (polarOmega G) (x.2 • x.1)))
          (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
        (ContinuousLinearMap.compL ℝ R2 (R2 →L[ℝ] ℝ) ℝ).continuous₂.comp_continuousOn (h3.prodMk h2)
      exact h1.add (continuous_snd.continuousOn.smul h4)
    have hcomp : IsCompact (closedBall p δ ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p δ).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
    have hF_cont_s : ∀ q ∈ ball p δ, ContinuousOn (fun s => polarF G q s) (Icc (0 : ℝ) 1) := by
      intro q hq
      have h1 : ContinuousOn (fun s : ℝ => polarOmega G (s • q)) (Icc (0 : ℝ) 1) :=
        hω_smooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          (fun s hs => hs_mem q (ball_subset_closedBall hq) s hs)
      change ContinuousOn ((ContinuousLinearMap.apply ℝ ℝ q) ∘ fun s : ℝ => polarOmega G (s • q)) (Icc (0 : ℝ) 1)
      exact (ContinuousLinearMap.apply ℝ ℝ q).continuous.comp_continuousOn h1
    have hF'_cont_s : ContinuousOn (fun s => polarF' G p s) (Icc (0 : ℝ) 1) := by
      have hg : ContinuousOn (fun s : ℝ => (p, s)) (Icc (0 : ℝ) 1) :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact ContinuousOn.comp (g := fun x : R2 × ℝ => polarF' G x.1 x.2)
        (f := fun s : ℝ => (p, s)) hF'_cont hg
        (fun s hs => ⟨mem_closedBall_self hδ.le, hs⟩)
    have hparam : HasFDerivAt (fun q => ∫ s in (0 : ℝ)..1, polarF G q s)
        (∫ s in (0 : ℝ)..1, polarF' G p s) p := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (F := polarF G) (F' := polarF' G) (s := ball p δ)
        (bound := fun _ => C) (isOpen_ball.mem_nhds (mem_ball_self hδ)) ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with q hq
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ((hF_cont_s q hq).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · exact (hF_cont_s p (mem_ball_self hδ)).intervalIntegrable_of_Icc (by norm_num)
      · rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (hF'_cont_s.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs q hq
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        exact hC (q, s) ⟨ball_subset_closedBall hq, Ioc_subset_Icc_self hs⟩
      · exact intervalIntegrable_const
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs q hq
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        exact hF_deriv s (Ioc_subset_Icc_self hs) q hq
    have hΦ_deriv : HasFDerivAt Φ (∫ s in (0 : ℝ)..1, polarF' G p s) p :=
      hparam.const_add Φ₀
    have hint_eq : (∫ s in (0 : ℝ)..1, polarF' G p s) = polarOmega G p := by
      ext v
      have hcomm : (∫ s in (0 : ℝ)..1, polarF' G p s) v = ∫ s in (0 : ℝ)..1, (polarF' G p s) v := by
        simpa using ContinuousLinearMap.intervalIntegral_apply
          (hF'_cont_s.intervalIntegrable_of_Icc (by norm_num)) v
      rw [hcomm]
      have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t * polarOmega G (t • p) v) ((polarF' G p s) v) s := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hsp : s • p ∈ ball (0 : R2) R := hs_mem p (mem_closedBall_self hδ.le) s hs
        have hω_at : DifferentiableAt ℝ (polarOmega G) (s • p) :=
          (hω_smooth.contDiffAt (isOpen_ball.mem_nhds hsp)).differentiableAt (by simp [Cinf])
        have hωv_fderiv : HasFDerivAt (fun q => polarOmega G q v)
            ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (polarOmega G) (s • p))) (s • p) :=
          (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (s • p) hω_at.hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => t • p) p s := by
          simpa using (hasDerivAt_id s).smul_const p
        have hcomp_s : HasDerivAt (fun t : ℝ => polarOmega G (t • p) v)
            (fderiv ℝ (polarOmega G) (s • p) p v) s := by
          change HasDerivAt ((fun q => polarOmega G q v) ∘ fun t : ℝ => t • p)
            (((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (polarOmega G) (s • p))) p) s
          exact hωv_fderiv.comp_hasDerivAt s hline
        have hprod := (hasDerivAt_id' s).mul hcomp_s
        have hcurl := polarOmega_curl_zero hG hnorm hsp v p
        have hLHS : fderiv ℝ (fun q => polarOmega G q v) (s • p) p =
            fderiv ℝ (polarOmega G) (s • p) p v := by
          rw [hωv_fderiv.fderiv]; rfl
        have hωp_fderiv : HasFDerivAt (fun q => polarOmega G q p)
            ((ContinuousLinearMap.apply ℝ ℝ p).comp (fderiv ℝ (polarOmega G) (s • p))) (s • p) :=
          (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp (s • p) hω_at.hasFDerivAt
        have hRHS : fderiv ℝ (fun q => polarOmega G q p) (s • p) v =
            fderiv ℝ (polarOmega G) (s • p) v p := by
          rw [hωp_fderiv.fderiv]; rfl
        have hswap : fderiv ℝ (polarOmega G) (s • p) p v = fderiv ℝ (polarOmega G) (s • p) v p := by
          linarith
        have hF'_val : (polarF' G p s) v = polarOmega G (s • p) v + s * fderiv ℝ (polarOmega G) (s • p) v p := by
          rfl
        have heq_val : 1 * polarOmega G (s • p) v + s * fderiv ℝ (polarOmega G) (s • p) p v =
            (polarF' G p s) v := by
          rw [hF'_val, hswap]; ring
        rw [heq_val] at hprod
        exact hprod
      have hint_v : IntervalIntegrable (fun s => (polarF' G p s) v) volume 0 1 :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hF'_cont_s).intervalIntegrable_of_Icc
          (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_v]
      simp
    rwa [hint_eq] at hΦ_deriv
  refine ⟨Φ, ?_, ?_⟩
  · rw [contDiffOn_infty]
    intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun p hp => (hFDeriv p hp).continuousAt.continuousWithinAt
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun p hp => (hFDeriv p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hm : ContDiffOn ℝ m (polarOmega G) (ball (0 : R2) R) :=
        hω_smooth.of_le (show ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
          WithTop.coe_le_coe.mpr le_top)
      refine hm.congr fun p hp => ?_
      rw [fderivWithin_of_isOpen isOpen_ball hp, (hFDeriv p hp).fderiv]
  · intro p hp
    let H : ℝ → ℂ := fun s => G (s • p) * Complex.exp (-Complex.I * Φ (s • p))
    have hs_ball : ∀ s ∈ Icc (0 : ℝ) 1, s • p ∈ ball (0 : R2) R := by
      intro s hs
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hpR : ‖p‖ < R := mem_ball_zero_iff.mp hp
      calc s * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg p)
        _ = ‖p‖ := one_mul _
        _ < R := hpR
    have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H 0 s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hsp := hs_ball s hs
      have hline : HasDerivAt (fun t : ℝ => t • p) p s := by
        simpa using (hasDerivAt_id s).smul_const p
      have hGd : HasDerivAt (fun t : ℝ => G (t • p)) (fderiv ℝ G (s • p) p) s :=
        ((hG.contDiffAt (isOpen_ball.mem_nhds hsp)).differentiableAt (by simp [Cinf])).hasFDerivAt.comp_hasDerivAt s hline
      have hΦd : HasDerivAt (fun t : ℝ => Φ (t • p)) (polarOmega G (s • p) p) s := by
        change HasDerivAt (Φ ∘ fun t : ℝ => t • p) (polarOmega G (s • p) p) s
        exact (hFDeriv (s • p) hsp).comp_hasDerivAt s hline
      have hΦc : HasDerivAt (fun t : ℝ => -Complex.I * (Φ (t • p) : ℂ))
          (-Complex.I * (polarOmega G (s • p) p : ℂ)) s := by
        simpa using hΦd.ofReal_comp.const_mul (-Complex.I)
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * Φ (t • p)))
          (Complex.exp (-Complex.I * Φ (s • p)) * (-Complex.I * (polarOmega G (s • p) p : ℂ))) s :=
        hΦc.cexp
      have hprod := hGd.mul hexp
      have hzero : fderiv ℝ G (s • p) p * Complex.exp (-Complex.I * ↑(Φ (s • p))) +
          G (s • p) * (Complex.exp (-Complex.I * ↑(Φ (s • p))) * (-Complex.I * ↑(polarOmega G (s • p) p))) = 0 := by
        rw [polarOmega_apply]
        conv_lhs => arg 1; arg 1; rw [fderiv_G_eq_I_mul_im hG hnorm hsp p]
        ring
      rw [hzero] at hprod
      exact hprod
    have hH_eq : H 1 = H 0 := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hint
      exact sub_eq_zero.mp hint.symm
    have hH0 : H 0 = 1 := by
      simp only [H, zero_smul]
      have hΦzero : Φ 0 = Φ₀ := by simp [Φ, polarF]
      rw [hΦzero, ← hΦ₀, ← Complex.exp_add]
      have : Complex.I * (Φ₀ : ℂ) + -Complex.I * (Φ₀ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hH1 : G p * Complex.exp (-Complex.I * Φ p) = 1 := by
      simpa [H] using hH_eq.trans hH0
    calc
      G p = G p * (Complex.exp (-Complex.I * Φ p) * Complex.exp (Complex.I * Φ p)) := by
        rw [← Complex.exp_add]
        have : -Complex.I * (Φ p : ℂ) + Complex.I * (Φ p : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
      _ = (G p * Complex.exp (-Complex.I * Φ p)) * Complex.exp (Complex.I * Φ p) := by ring
      _ = Complex.exp (Complex.I * Φ p) := by rw [hH1, one_mul]

/-! ### Step 1B: Complex Polar Decomposition, Rotation Normalization & Cartan-Riccati System -/

noncomputable def fC (f : R2 → R2) (p : R2) : ℂ := toC_clm (f p)

noncomputable def fz (f : R2 → R2) (p : R2) : ℂ :=
  (1 / 2 : ℂ) * (dx (fC f) p - Complex.I * dy (fC f) p)

noncomputable def fzbar (f : R2 → R2) (p : R2) : ℂ :=
  (1 / 2 : ℂ) * (dx (fC f) p + Complex.I * dy (fC f) p)

lemma dx_fC_eq (f : R2 → R2) (p : R2) (hf : DifferentiableAt ℝ f p) :
    dx (fC f) p = toC_clm (fderiv ℝ f p vx) := by
  have h : HasFDerivAt (fC f) (toC_clm.comp (fderiv ℝ f p)) p :=
    toC_clm.hasFDerivAt.comp p hf.hasFDerivAt
  rw [dx, h.fderiv]
  rfl

lemma dy_fC_eq (f : R2 → R2) (p : R2) (hf : DifferentiableAt ℝ f p) :
    dy (fC f) p = toC_clm (fderiv ℝ f p vy) := by
  have h : HasFDerivAt (fC f) (toC_clm.comp (fderiv ℝ f p)) p :=
    toC_clm.hasFDerivAt.comp p hf.hasFDerivAt
  rw [dy, h.fderiv]
  rfl

lemma norm_fz_fzbar_of_hyp {f : R2 → R2} {p : R2} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f p)
    (hdet : (OMA.S_mse_3531282.matrixOfCLM (fderiv ℝ f p)).det = 1)
    (hfrob : (∑ i : Fin 2, ∑ j : Fin 2, (OMA.S_mse_3531282.matrixOfCLM (fderiv ℝ f p) i j) ^ 2) =
      Real.exp (-t) ^ 2 + Real.exp t ^ 2) :
    ‖fz f p‖ = Real.cosh t ∧ ‖fzbar f p‖ = Real.sinh t := by
  set M := OMA.S_mse_3531282.matrixOfCLM (fderiv ℝ f p)
  have hdx := dx_fC_eq f p hf
  have hdy := dy_fC_eq f p hf
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hfrob' : M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 =
      Real.exp (-t) ^ 2 + Real.exp t ^ 2 := by
    simpa [Fin.sum_univ_two, add_assoc] using hfrob
  have hfz_re : (fz f p).re = (M 0 0 + M 1 1) / 2 := by
    rw [fz, hdx, hdy]; simp [M, OMA.S_mse_3531282.matrixOfCLM, vx, vy]; ring
  have hfz_im : (fz f p).im = (M 1 0 - M 0 1) / 2 := by
    rw [fz, hdx, hdy]; simp [M, OMA.S_mse_3531282.matrixOfCLM, vx, vy]; ring
  have hfzb_re : (fzbar f p).re = (M 0 0 - M 1 1) / 2 := by
    rw [fzbar, hdx, hdy]; simp [M, OMA.S_mse_3531282.matrixOfCLM, vx, vy]; ring
  have hfzb_im : (fzbar f p).im = (M 1 0 + M 0 1) / 2 := by
    rw [fzbar, hdx, hdy]; simp [M, OMA.S_mse_3531282.matrixOfCLM, vx, vy]; ring
  have hnz : ‖fz f p‖ ^ 2 = ((M 0 0 + M 1 1) / 2) ^ 2 + ((M 1 0 - M 0 1) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hfz_re, hfz_im]; ring
  have hnzb : ‖fzbar f p‖ ^ 2 = ((M 0 0 - M 1 1) / 2) ^ 2 + ((M 1 0 + M 0 1) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hfzb_re, hfzb_im]; ring
  have hch_sh : Real.cosh t ^ 2 + Real.sinh t ^ 2 = (Real.exp (-t) ^ 2 + Real.exp t ^ 2) / 2 := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hch_sub : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  have hsq_alg1 : ((M 0 0 + M 1 1) / 2) ^ 2 + ((M 1 0 - M 0 1) / 2) ^ 2 =
      (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) / 4 := by ring
  have hsq_alg2 : ((M 0 0 - M 1 1) / 2) ^ 2 + ((M 1 0 + M 0 1) / 2) ^ 2 =
      (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 - 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) / 4 := by ring
  have hsq1 : ‖fz f p‖ ^ 2 = Real.cosh t ^ 2 := by rw [hnz, hsq_alg1, hfrob', hdet']; linarith
  have hsq2 : ‖fzbar f p‖ ^ 2 = Real.sinh t ^ 2 := by rw [hnzb, hsq_alg2, hfrob', hdet']; linarith
  have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hch_pos.le).mp hsq1,
    (sq_eq_sq₀ (norm_nonneg _) hsh_pos.le).mp hsq2⟩

noncomputable def rotCLM (γ : ℝ) : R2 →L[ℝ] R2 :=
  ofC_clm.comp (((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (Complex.I * γ))).comp toC_clm)

lemma toC_rotCLM (γ : ℝ) (p : R2) :
    toC_clm (rotCLM γ p) = Complex.exp (Complex.I * γ) * toC_clm p := by
  simp [rotCLM]

lemma norm_rotCLM (γ : ℝ) (p : R2) : ‖rotCLM γ p‖ = ‖p‖ := by
  rw [← norm_toC, toC_rotCLM, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_toC]

lemma rotCLM_zero (γ : ℝ) : rotCLM γ 0 = 0 := map_zero _

lemma rotCLM_mem_closedDisk {γ : ℝ} {p : R2} (hp : p ∈ closedDisk) :
    rotCLM γ p ∈ closedDisk := by
  change ‖rotCLM γ p - 0‖ ≤ 1
  rw [sub_zero, norm_rotCLM]
  simpa [closedDisk, OMA.S_mse_3531282.closedDisk] using hp

lemma rotCLM_mem_ball {γ R : ℝ} {p : R2} (hp : p ∈ ball (0 : R2) R) :
    rotCLM γ p ∈ ball (0 : R2) R := by
  rw [mem_ball_zero_iff, norm_rotCLM]
  exact mem_ball_zero_iff.mp hp

lemma fz_rot_conj {f : R2 → R2} {α β : ℝ} {p : R2} (hf : DifferentiableAt ℝ f (rotCLM β p)) :
    fz (fun q => rotCLM (-α) (f (rotCLM β q))) p =
      Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) * fz f (rotCLM β p) ∧
    fzbar (fun q => rotCLM (-α) (f (rotCLM β q))) p =
      Complex.exp (Complex.I * ((-β - α : ℝ) : ℂ)) * fzbar f (rotCLM β p) := by
  let g : R2 → R2 := fun q => rotCLM (-α) (f (rotCLM β q))
  have hg_fC : fC g = fun q => Complex.exp (Complex.I * (-α)) * fC f (rotCLM β q) := by
    ext q; simp [fC, g, toC_rotCLM]
  have hfC_diff : DifferentiableAt ℝ (fC f) (rotCLM β p) :=
    toC_clm.differentiableAt.comp (rotCLM β p) hf
  have hcomp : HasFDerivAt (fC g)
      (((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (Complex.I * (-α)))).comp
        ((fderiv ℝ (fC f) (rotCLM β p)).comp (rotCLM β))) p := by
    rw [hg_fC]
    exact ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (Complex.I * (-α)))).hasFDerivAt.comp p
      (hfC_diff.hasFDerivAt.comp p (rotCLM β).hasFDerivAt)
  have hrot_vx : rotCLM β vx = Real.cos β • vx + Real.sin β • vy := by
    ext i
    have h0 : toC_clm vx = 1 := by apply Complex.ext <;> simp [vx]
    have h1 : toC_clm (rotCLM β vx) = Complex.exp (Complex.I * β) := by
      rw [toC_rotCLM, h0, mul_one]
    have hre : (rotCLM β vx) 0 = Real.cos β := by
      rw [← toC_re, h1, mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (rotCLM β vx) 1 = Real.sin β := by
      rw [← toC_im, h1, mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    fin_cases i
    · simpa [vx, vy] using hre
    · simpa [vx, vy] using him
  have hrot_vy : rotCLM β vy = (-Real.sin β) • vx + Real.cos β • vy := by
    ext i
    have h0 : toC_clm vy = Complex.I := by apply Complex.ext <;> simp [vy]
    have h1 : toC_clm (rotCLM β vy) = Complex.exp (Complex.I * β) * Complex.I := by
      rw [toC_rotCLM, h0]
    have hre : (rotCLM β vy) 0 = -Real.sin β := by
      rw [← toC_re, h1, mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (rotCLM β vy) 1 = Real.cos β := by
      rw [← toC_im, h1, mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    fin_cases i
    · simpa [vx, vy] using hre
    · simpa [vx, vy] using him
  have hdx_g : dx (fC g) p = Complex.exp (Complex.I * (-α)) *
      ((Real.cos β : ℂ) * dx (fC f) (rotCLM β p) + (Real.sin β : ℂ) * dy (fC f) (rotCLM β p)) := by
    rw [dx, hcomp.fderiv]
    change Complex.exp (Complex.I * (-α)) * fderiv ℝ (fC f) (rotCLM β p) (rotCLM β vx) = _
    rw [hrot_vx, map_add, map_smul, map_smul]
    simp [Complex.real_smul, dx, dy]
  have hdy_g : dy (fC g) p = Complex.exp (Complex.I * (-α)) *
      ((-(Real.sin β : ℂ)) * dx (fC f) (rotCLM β p) + (Real.cos β : ℂ) * dy (fC f) (rotCLM β p)) := by
    rw [dy, hcomp.fderiv]
    change Complex.exp (Complex.I * (-α)) * fderiv ℝ (fC f) (rotCLM β p) (rotCLM β vy) = _
    rw [hrot_vy, map_add, map_smul, map_smul]
    simp [Complex.real_smul, dx, dy]
  have hexp_pos : (Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) = Complex.exp (Complex.I * β) := by
    conv_rhs => rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hexp_neg : (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) = Complex.exp (Complex.I * (-β)) := by
    conv_rhs => rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
  constructor
  · change fz g p = _
    rw [fz, fz, hdx_g, hdy_g]
    have hsplit : Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (-α)) * Complex.exp (Complex.I * β) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, ← hexp_pos]
    ring_nf
    simp [Complex.I_sq]
    ring
  · change fzbar g p = _
    rw [fzbar, fzbar, hdx_g, hdy_g]
    have hsplit : Complex.exp (Complex.I * ((-β - α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (-α)) * Complex.exp (Complex.I * (-β)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, ← hexp_neg]
    ring_nf
    simp [Complex.I_sq]
    ring

lemma normalized_polar_decomp {t : ℝ} (ht : 0 < t) {U : Set R2} {f : R2 → R2}
    (hU : IsOpen U) (hDU : closedDisk ⊆ U) (hf : ContDiffOn ℝ Cinf f U)
    (hmap : Set.MapsTo f closedDisk closedDisk)
    (hM : ∀ p ∈ closedDisk,
      let M := OMA.S_mse_3531282.matrixOfCLM (fderiv ℝ f p)
      M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) = Real.exp (-t) ^ 2 + Real.exp t ^ 2) :
    ∃ (R : ℝ) (f' : R2 → R2) (ψ θ : R2 → ℝ),
      1 < R ∧
      ContDiffOn ℝ Cinf f' (ball (0 : R2) R) ∧
      Set.MapsTo f' closedDisk closedDisk ∧
      ContDiffOn ℝ Cinf ψ (ball (0 : R2) R) ∧
      ContDiffOn ℝ Cinf θ (ball (0 : R2) R) ∧
      ψ 0 = 0 ∧ θ 0 = 0 ∧
      (∀ p ∈ closedDisk, fz f' p = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ p)) ∧
      (∀ p ∈ closedDisk, fzbar f' p = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (ψ p + 2 * θ p))) := by
  have hfC : ContDiffOn ℝ Cinf (fC f) U := toC_clm.contDiff.comp_contDiffOn hf
  have hfd_fC : ContDiffOn ℝ Cinf (fderiv ℝ (fC f)) U := by
    have h1 := hfC.fderivWithin hU.uniqueDiffOn (m := Cinf) (by simp [Cinf])
    exact h1.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm
  have hdx_smooth : ContDiffOn ℝ Cinf (dx (fC f)) U :=
    (ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn hfd_fC
  have hdy_smooth : ContDiffOn ℝ Cinf (dy (fC f)) U :=
    (ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn hfd_fC
  have hfz_smooth : ContDiffOn ℝ Cinf (fz f) U :=
    contDiffOn_const.mul (hdx_smooth.sub (contDiffOn_const.mul hdy_smooth))
  have hfzb_smooth : ContDiffOn ℝ Cinf (fzbar f) U :=
    contDiffOn_const.mul (hdx_smooth.add (contDiffOn_const.mul hdy_smooth))
  -- Open neighborhood W of closedDisk where fz and fzbar do not vanish
  let W : Set R2 := U ∩ {p | fz f p ≠ 0} ∩ {p | fzbar f p ≠ 0}
  have hW_open : IsOpen W := by
    have h1 : IsOpen (U ∩ {p | fz f p ≠ 0}) :=
      hfz_smooth.continuousOn.isOpen_inter_preimage hU isOpen_ne
    have h2 : IsOpen (U ∩ {p | fzbar f p ≠ 0}) :=
      hfzb_smooth.continuousOn.isOpen_inter_preimage hU isOpen_ne
    have hWeq : W = (U ∩ {p | fz f p ≠ 0}) ∩ (U ∩ {p | fzbar f p ≠ 0}) := by
      ext p; simp [W]; tauto
    rw [hWeq]
    exact h1.inter h2
  have hDW : closedDisk ⊆ W := by
    intro p hp
    have hdiff : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hU.mem_nhds (hDU hp))).differentiableAt (by simp [Cinf])
    have ⟨hnz, hnzb⟩ := norm_fz_fzbar_of_hyp ht hdiff (hM p hp).1 (hM p hp).2
    refine ⟨⟨hDU hp, ?_⟩, ?_⟩
    · intro h0; rw [h0, norm_zero] at hnz; linarith [Real.cosh_pos t]
    · intro h0; rw [h0, norm_zero] at hnzb; linarith [Real.sinh_pos_iff.mpr ht]
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall (0 : R2) 1).exists_thickening_subset_open hW_open hDW
  let R : ℝ := 1 + ε
  have h1R : 1 < R := by dsimp [R]; linarith
  have hRpos : 0 < R := by linarith
  have hballW : ball (0 : R2) R ⊆ W := by
    intro p hp
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hp1 : ‖p‖ ≤ 1
    · exact ⟨p, by simpa [mem_closedBall_zero_iff] using hp1, by rw [dist_self]; exact hε⟩
    · push_neg at hp1
      have hp0 : 0 < ‖p‖ := by linarith
      refine ⟨(‖p‖⁻¹) • p, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp0.le),
          inv_mul_cancel₀ hp0.ne']
      · rw [dist_eq_norm]
        have hsub : p - (‖p‖⁻¹) • p = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
          have : ‖p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le; linarith)]
        have hmul : (1 - ‖p‖⁻¹) * ‖p‖ = ‖p‖ - 1 := by field_simp [hp0.ne']
        rw [hmul]
        have hpR : ‖p‖ < R := mem_ball_zero_iff.mp hp
        dsimp [R] at hpR; linarith
  have hballU : ball (0 : R2) R ⊆ U := fun p hp => (hballW hp).1.1
  -- Smooth unit-norm fields G1 = fz / ‖fz‖, G2 = fzbar / ‖fzbar‖ on ball 0 R
  let G1 : R2 → ℂ := fun p => fz f p / (‖fz f p‖ : ℂ)
  let G2 : R2 → ℂ := fun p => fzbar f p / (‖fzbar f p‖ : ℂ)
  have hnorm_smooth : ∀ {F : R2 → ℂ}, ContDiffOn ℝ Cinf F (ball (0 : R2) R) →
      (∀ p ∈ ball (0 : R2) R, F p ≠ 0) →
      ContDiffOn ℝ Cinf (fun p => F p / (‖F p‖ : ℂ)) (ball (0 : R2) R) := by
    intro F hF hFne
    have hnormF : ContDiffOn ℝ Cinf (fun p => ‖F p‖) (ball (0 : R2) R) := by
      intro p hp
      exact ((hF p hp).norm ℝ (hFne p hp))
    have hinvF : ContDiffOn ℝ Cinf (fun p => (‖F p‖)⁻¹) (ball (0 : R2) R) :=
      hnormF.inv (fun p hp => norm_ne_zero_iff.mpr (hFne p hp))
    have hinvC : ContDiffOn ℝ Cinf (fun p => ((‖F p‖⁻¹ : ℝ) : ℂ)) (ball (0 : R2) R) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hinvF
    have hEq : (fun p => F p / (‖F p‖ : ℂ)) = fun p => F p * ((‖F p‖⁻¹ : ℝ) : ℂ) := by
      ext p; simp [div_eq_mul_inv, Complex.ofReal_inv]
    rw [hEq]
    exact hF.mul hinvC
  have hG1_smooth : ContDiffOn ℝ Cinf G1 (ball (0 : R2) R) :=
    hnorm_smooth (hfz_smooth.mono hballU) (fun p hp => (hballW hp).1.2)
  have hG2_smooth : ContDiffOn ℝ Cinf G2 (ball (0 : R2) R) :=
    hnorm_smooth (hfzb_smooth.mono hballU) (fun p hp => (hballW hp).2)
  have hG1_norm : ∀ p ∈ ball (0 : R2) R, ‖G1 p‖ = 1 := by
    intro p hp
    have hne : ‖fz f p‖ ≠ 0 := norm_ne_zero_iff.mpr (hballW hp).1.2
    simp [G1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hne]
  have hG2_norm : ∀ p ∈ ball (0 : R2) R, ‖G2 p‖ = 1 := by
    intro p hp
    have hne : ‖fzbar f p‖ ≠ 0 := norm_ne_zero_iff.mpr (hballW hp).2
    simp [G2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hne]
  obtain ⟨ψ₀, hψ₀_sm, hψ₀_eq⟩ := smooth_polar_lift hRpos hG1_smooth hG1_norm
  obtain ⟨φ₀, hφ₀_sm, hφ₀_eq⟩ := smooth_polar_lift hRpos hG2_smooth hG2_norm
  let θ₀ : R2 → ℝ := fun p => (φ₀ p - ψ₀ p) / 2
  let β : ℝ := θ₀ 0
  let α : ℝ := ψ₀ 0 + θ₀ 0
  let f' : R2 → R2 := fun p => rotCLM (-α) (f (rotCLM β p))
  let ψ : R2 → ℝ := fun p => ψ₀ (rotCLM β p) + β - α
  let θ : R2 → ℝ := fun p => θ₀ (rotCLM β p) - β
  have hDball : closedDisk ⊆ ball (0 : R2) R := by
    intro p hp
    rw [mem_ball_zero_iff]
    have : ‖p‖ ≤ 1 := by simpa [closedDisk, OMA.S_mse_3531282.closedDisk] using hp
    linarith
  have hrot_maps : MapsTo (rotCLM β) (ball (0 : R2) R) (ball (0 : R2) R) :=
    fun p hp => rotCLM_mem_ball hp
  refine ⟨R, f', ψ, θ, h1R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rotCLM (-α)).contDiff.comp_contDiffOn
      ((hf.mono hballU).comp (rotCLM β).contDiff.contDiffOn hrot_maps)
  · intro p hp
    exact rotCLM_mem_closedDisk (hmap (rotCLM_mem_closedDisk hp))
  · exact ((hψ₀_sm.comp (rotCLM β).contDiff.contDiffOn hrot_maps).add contDiffOn_const).sub contDiffOn_const
  · have hθ₀_sm : ContDiffOn ℝ Cinf θ₀ (ball (0 : R2) R) :=
      (hφ₀_sm.sub hψ₀_sm).div_const 2
    exact (hθ₀_sm.comp (rotCLM β).contDiff.contDiffOn hrot_maps).sub contDiffOn_const
  · simp [ψ, α, β, rotCLM_zero]
  · simp [θ, β, rotCLM_zero]
  · intro p hp
    have hqD : rotCLM β p ∈ closedDisk := rotCLM_mem_closedDisk hp
    have hqB : rotCLM β p ∈ ball (0 : R2) R := hDball hqD
    have hdiff : DifferentiableAt ℝ f (rotCLM β p) :=
      (hf.contDiffAt (hU.mem_nhds (hDU hqD))).differentiableAt (by simp [Cinf])
    have ⟨hnz, _⟩ := norm_fz_fzbar_of_hyp ht hdiff (hM _ hqD).1 (hM _ hqD).2
    have h1 := (fz_rot_conj (α := α) (β := β) hdiff).1
    have hG1q := hψ₀_eq (rotCLM β p) hqB
    have hfzq : fz f (rotCLM β p) = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ₀ (rotCLM β p)) := by
      have hne : (‖fz f (rotCLM β p)‖ : ℂ) ≠ 0 := by
        rw [hnz]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
      have := congrArg (fun z => z * (‖fz f (rotCLM β p)‖ : ℂ)) hG1q
      simp only [G1, div_mul_cancel₀ _ hne] at this
      rw [this, hnz, mul_comm]
    change fz f' p = _
    rw [h1, hfzq]
    have hexp : Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) * Complex.exp (Complex.I * ↑(ψ₀ (rotCLM β p))) =
        Complex.exp (Complex.I * ↑(ψ p)) := by
      rw [← Complex.exp_add]; congr 1; simp [ψ]; ring
    calc Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) * ((Real.cosh t : ℂ) * Complex.exp (Complex.I * ↑(ψ₀ (rotCLM β p))))
        = (Real.cosh t : ℂ) * (Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) * Complex.exp (Complex.I * ↑(ψ₀ (rotCLM β p)))) := by ring
      _ = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ↑(ψ p)) := by rw [hexp]
  · intro p hp
    have hqD : rotCLM β p ∈ closedDisk := rotCLM_mem_closedDisk hp
    have hqB : rotCLM β p ∈ ball (0 : R2) R := hDball hqD
    have hdiff : DifferentiableAt ℝ f (rotCLM β p) :=
      (hf.contDiffAt (hU.mem_nhds (hDU hqD))).differentiableAt (by simp [Cinf])
    have ⟨_, hnzb⟩ := norm_fz_fzbar_of_hyp ht hdiff (hM _ hqD).1 (hM _ hqD).2
    have h2 := (fz_rot_conj (α := α) (β := β) hdiff).2
    have hG2q := hφ₀_eq (rotCLM β p) hqB
    have hfzbq : fzbar f (rotCLM β p) = (Real.sinh t : ℂ) * Complex.exp (Complex.I * φ₀ (rotCLM β p)) := by
      have hne : (‖fzbar f (rotCLM β p)‖ : ℂ) ≠ 0 := by
        rw [hnzb]; exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
      have := congrArg (fun z => z * (‖fzbar f (rotCLM β p)‖ : ℂ)) hG2q
      simp only [G2, div_mul_cancel₀ _ hne] at this
      rw [this, hnzb, mul_comm]
    change fzbar f' p = _
    rw [h2, hfzbq]
    have hexp : Complex.exp (Complex.I * ((-β - α : ℝ) : ℂ)) * Complex.exp (Complex.I * ↑(φ₀ (rotCLM β p))) =
        Complex.exp (Complex.I * (↑(ψ p) + 2 * ↑(θ p))) := by
      rw [← Complex.exp_add]; congr 1
      have harg : -β - α + φ₀ (rotCLM β p) = ψ p + 2 * θ p := by
        simp [ψ, θ, θ₀]; ring
      have := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) harg
      push_cast at this ⊢
      linear_combination this
    calc Complex.exp (Complex.I * ((-β - α : ℝ) : ℂ)) * ((Real.sinh t : ℂ) * Complex.exp (Complex.I * ↑(φ₀ (rotCLM β p))))
        = (Real.sinh t : ℂ) * (Complex.exp (Complex.I * ((-β - α : ℝ) : ℂ)) * Complex.exp (Complex.I * ↑(φ₀ (rotCLM β p)))) := by ring
      _ = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (↑(ψ p) + 2 * ↑(θ p))) := by rw [hexp]

/-! ### Orthonormal Frame, Cartan Integrability & Riccati System -/

noncomputable def frameE1 (θ : R2 → ℝ) (p : R2) : R2 :=
  Real.cos (θ p) • vx + Real.sin (θ p) • vy

noncomputable def frameE2 (θ : R2 → ℝ) (p : R2) : R2 :=
  (-Real.sin (θ p)) • vx + Real.cos (θ p) • vy

lemma norm_frameE1 (θ : R2 → ℝ) (p : R2) : ‖frameE1 θ p‖ = 1 := by
  have h : ‖frameE1 θ p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [frameE1, vx, vy, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (frameE1 θ p)]

lemma norm_frameE2 (θ : R2 → ℝ) (p : R2) : ‖frameE2 θ p‖ = 1 := by
  have h : ‖frameE2 θ p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [frameE2, vx, vy, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (frameE2 θ p)]

noncomputable def dir1 (θ h : R2 → ℝ) (p : R2) : ℝ :=
  fderiv ℝ h p (frameE1 θ p)

noncomputable def dir2 (θ h : R2 → ℝ) (p : R2) : ℝ :=
  fderiv ℝ h p (frameE2 θ p)

lemma dir1_eq (θ h : R2 → ℝ) (p : R2) :
    dir1 θ h p = Real.cos (θ p) * dx h p + Real.sin (θ p) * dy h p := by
  simp [dir1, frameE1, dx, dy]

lemma dir2_eq (θ h : R2 → ℝ) (p : R2) :
    dir2 θ h p = -Real.sin (θ p) * dx h p + Real.cos (θ p) * dy h p := by
  simp [dir2, frameE2, dx, dy]

lemma dx_dy_sq_eq_dir1_dir2_sq (θ h : R2 → ℝ) (p : R2) :
    dx h p ^ 2 + dy h p ^ 2 = dir1 θ h p ^ 2 + dir2 θ h p ^ 2 := by
  rw [dir1_eq, dir2_eq]
  have hcs := Real.cos_sq_add_sin_sq (θ p)
  nlinarith [sq_nonneg (Real.cos (θ p)), sq_nonneg (Real.sin (θ p))]

lemma contDiffOn_dir1 {R : ℝ} {θ h : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hh : ContDiffOn ℝ Cinf h (ball (0 : R2) R)) :
    ContDiffOn ℝ Cinf (dir1 θ h) (ball (0 : R2) R) := by
  have hfd := contDiffOn_fderiv_ball hh
  have hdx : ContDiffOn ℝ Cinf (dx h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vx).contDiff.comp_contDiffOn hfd
  have hdy : ContDiffOn ℝ Cinf (dy h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vy).contDiff.comp_contDiffOn hfd
  have hEq : dir1 θ h = fun p => Real.cos (θ p) * dx h p + Real.sin (θ p) * dy h p := by
    ext p; exact dir1_eq θ h p
  rw [hEq]
  exact ((Real.contDiff_cos.comp_contDiffOn hθ).mul hdx).add
    ((Real.contDiff_sin.comp_contDiffOn hθ).mul hdy)

lemma contDiffOn_dir2 {R : ℝ} {θ h : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hh : ContDiffOn ℝ Cinf h (ball (0 : R2) R)) :
    ContDiffOn ℝ Cinf (dir2 θ h) (ball (0 : R2) R) := by
  have hfd := contDiffOn_fderiv_ball hh
  have hdx : ContDiffOn ℝ Cinf (dx h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vx).contDiff.comp_contDiffOn hfd
  have hdy : ContDiffOn ℝ Cinf (dy h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vy).contDiff.comp_contDiffOn hfd
  have hEq : dir2 θ h = fun p => -Real.sin (θ p) * dx h p + Real.cos (θ p) * dy h p := by
    ext p; exact dir2_eq θ h p
  rw [hEq]
  exact (((Real.contDiff_sin.comp_contDiffOn hθ).neg).mul hdx).add
    ((Real.contDiff_cos.comp_contDiffOn hθ).mul hdy)

lemma clairaut_dx_dy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {F : R2 → E} (hF : ContDiffOn ℝ Cinf F (ball (0 : R2) R))
    {p : R2} (hp : p ∈ ball (0 : R2) R) :
    dy (dx F) p = dx (dy F) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((contDiffOn_fderiv_ball hF).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
  have hdx_d : HasFDerivAt (dx F) ((ContinuousLinearMap.apply ℝ E vx).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ E vx).hasFDerivAt.comp p hfd.hasFDerivAt
  have hdy_d : HasFDerivAt (dy F) ((ContinuousLinearMap.apply ℝ E vy).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ E vy).hasFDerivAt.comp p hfd.hasFDerivAt
  rw [dy, dx, hdx_d.fderiv, hdy_d.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm : IsSymmSndFDerivAt ℝ F p :=
    (hF.contDiffAt (isOpen_ball.mem_nhds hp)).isSymmSndFDerivAt
      (by
        have : minSmoothness ℝ 2 = ((2 : ℕ∞) : WithTop ℕ∞) := by simp
        rw [this]; exact WithTop.coe_le_coe.mpr le_top)
  exact hsymm vy vx

lemma cartan_psi_derivs {R t : ℝ} (h1R : 1 < R) {f' : R2 → R2} {ψ θ : R2 → ℝ}
    (hf' : ContDiffOn ℝ Cinf f' (ball (0 : R2) R))
    (hψ : ContDiffOn ℝ Cinf ψ (ball (0 : R2) R))
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hfz : ∀ p ∈ closedDisk, fz f' p = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ p))
    (hfzb : ∀ p ∈ closedDisk, fzbar f' p = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (ψ p + 2 * θ p)))
    {p : R2} (hp : p ∈ ball (0 : R2) 1) :
    dir1 θ ψ p = (Real.exp (2 * t) - 1) * dir1 θ θ p ∧
    dir2 θ ψ p = (Real.exp (-2 * t) - 1) * dir2 θ θ p := by
  have hpR : p ∈ ball (0 : R2) R := ball_subset_ball h1R.le hp
  have hball_sub : ball (0 : R2) 1 ⊆ closedDisk := ball_subset_closedBall
  have hnhds : ball (0 : R2) 1 ∈ 𝓝 p := isOpen_ball.mem_nhds hp
  have hfC : ContDiffOn ℝ Cinf (fC f') (ball (0 : R2) R) := toC_clm.contDiff.comp_contDiffOn hf'
  have hdx_sm : ContDiffOn ℝ Cinf (dx (fC f')) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hfC)
  have hdy_sm : ContDiffOn ℝ Cinf (dy (fC f')) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hfC)
  have hdx_d : DifferentiableAt ℝ (dx (fC f')) p :=
    (hdx_sm.contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  have hdy_d : DifferentiableAt ℝ (dy (fC f')) p :=
    (hdy_sm.contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  -- Compute dx/dy of fz and fzbar from their definitions
  have hfz_fderiv : HasFDerivAt (fz f')
      ((1 / 2 : ℂ) • (fderiv ℝ (dx (fC f')) p - Complex.I • fderiv ℝ (dy (fC f')) p)) p := by
    have hEq : fz f' = fun q => (1 / 2 : ℂ) • (dx (fC f') q - Complex.I • dy (fC f') q) := by
      ext q; simp [fz, smul_eq_mul]
    rw [hEq]
    exact (hdx_d.hasFDerivAt.sub (hdy_d.hasFDerivAt.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hfzb_fderiv : HasFDerivAt (fzbar f')
      ((1 / 2 : ℂ) • (fderiv ℝ (dx (fC f')) p + Complex.I • fderiv ℝ (dy (fC f')) p)) p := by
    have hEq : fzbar f' = fun q => (1 / 2 : ℂ) • (dx (fC f') q + Complex.I • dy (fC f') q) := by
      ext q; simp [fzbar, smul_eq_mul]
    rw [hEq]
    exact (hdx_d.hasFDerivAt.add (hdy_d.hasFDerivAt.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  -- Clairaut: (fz)_zbar = (fzbar)_z, i.e. dx(fz) + I dy(fz) = dx(fzbar) - I dy(fzbar)
  have hmix : dx (fz f') p + Complex.I * dy (fz f') p =
      dx (fzbar f') p - Complex.I * dy (fzbar f') p := by
    have hcl := clairaut_dx_dy hfC hpR
    rw [dx, dy, dx, dy, hfz_fderiv.fderiv, hfzb_fderiv.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, smul_eq_mul]
    change (1 / 2 : ℂ) * (dx (dx (fC f')) p - Complex.I * dx (dy (fC f')) p) +
        Complex.I * ((1 / 2 : ℂ) * (dy (dx (fC f')) p - Complex.I * dy (dy (fC f')) p)) =
      (1 / 2 : ℂ) * (dx (dx (fC f')) p + Complex.I * dx (dy (fC f')) p) -
        Complex.I * ((1 / 2 : ℂ) * (dy (dx (fC f')) p + Complex.I * dy (dy (fC f')) p))
    rw [hcl]
    ring_nf
  -- Also compute dx/dy of fz and fzbar from polar formulas on ball 0 1!
  have hψ_d : DifferentiableAt ℝ ψ p :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  have hθ_d : DifferentiableAt ℝ θ p :=
    (hθ.contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  have hfz_ev : fz f' =ᶠ[𝓝 p] fun q => (Real.cosh t : ℂ) • Complex.exp (Complex.I * (ψ q : ℂ)) := by
    filter_upwards [hnhds] with q hq
    simpa [smul_eq_mul] using hfz q (hball_sub hq)
  have hfzb_ev : fzbar f' =ᶠ[𝓝 p] fun q => (Real.sinh t : ℂ) • Complex.exp (Complex.I * ((ψ q + 2 * θ q : ℝ) : ℂ)) := by
    filter_upwards [hnhds] with q hq
    have := hfzb q (hball_sub hq)
    simpa [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] using this
  have hcexp_fderiv : ∀ {u : R2 → ℝ}, DifferentiableAt ℝ u p →
      HasFDerivAt (fun q => Complex.exp (Complex.I * (u q : ℂ)))
        ((Complex.exp (Complex.I * (u p : ℂ)) * Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ u p))) p := by
    intro u hu
    have h1 : HasFDerivAt (fun q => Complex.I • (u q : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ u p))) p :=
      (Complex.ofRealCLM.hasFDerivAt.comp p hu.hasFDerivAt).const_smul Complex.I
    have h1' : HasFDerivAt (fun q => Complex.I * (u q : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ u p))) p := by
      simpa [smul_eq_mul] using h1
    have h2 := h1'.cexp
    rw [mul_smul]
    exact h2
  have hfz_fd2 : HasFDerivAt (fz f')
      ((Real.cosh t : ℂ) • ((Complex.exp (Complex.I * (ψ p : ℂ)) * Complex.I) •
        (Complex.ofRealCLM.comp (fderiv ℝ ψ p)))) p := by
    exact ((hcexp_fderiv hψ_d).const_smul (Real.cosh t : ℂ)).congr_of_eventuallyEq hfz_ev
  have hφ_d : DifferentiableAt ℝ (fun q => ψ q + 2 * θ q) p :=
    hψ_d.add (hθ_d.const_mul 2)
  have hfzb_fd2 : HasFDerivAt (fzbar f')
      ((Real.sinh t : ℂ) • ((Complex.exp (Complex.I * ((ψ p + 2 * θ p : ℝ) : ℂ)) * Complex.I) •
        (Complex.ofRealCLM.comp (fderiv ℝ (fun q => ψ q + 2 * θ q) p)))) p := by
    exact ((hcexp_fderiv hφ_d).const_smul (Real.sinh t : ℂ)).congr_of_eventuallyEq hfzb_ev
  have hφ_fderiv : HasFDerivAt (fun q => ψ q + 2 * θ q) (fderiv ℝ ψ p + (2 : ℝ) • fderiv ℝ θ p) p := by
    have hEq : (fun q => ψ q + 2 * θ q) = fun q => ψ q + (2 : ℝ) • θ q := by ext q; simp [smul_eq_mul]
    rw [hEq]
    exact hψ_d.hasFDerivAt.add (hθ_d.hasFDerivAt.const_smul (2 : ℝ))
  have hφ_dx : dx (fun q => ψ q + 2 * θ q) p = dx ψ p + 2 * dx θ p := by
    rw [dx, hφ_fderiv.fderiv]; simp [dx, smul_eq_mul]
  have hφ_dy : dy (fun q => ψ q + 2 * θ q) p = dy ψ p + 2 * dy θ p := by
    rw [dy, hφ_fderiv.fderiv]; simp [dy, smul_eq_mul]
  -- Plug into hmix and cancel I * exp (I * (ψ p + θ p))
  rw [dx, dy, dx, dy, hfz_fd2.fderiv, hfzb_fd2.fderiv] at hmix
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul] at hmix
  change (Real.cosh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p)) * Complex.I * ↑(dx ψ p)) +
      Complex.I * ((Real.cosh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p)) * Complex.I * ↑(dy ψ p))) =
    (Real.sinh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p + 2 * θ p)) * Complex.I * ↑(dx (fun q => ψ q + 2 * θ q) p)) -
      Complex.I * ((Real.sinh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p + 2 * θ p)) * Complex.I * ↑(dy (fun q => ψ q + 2 * θ q) p))) at hmix
  rw [hφ_dx, hφ_dy] at hmix
  -- Multiply both sides by (-I) * exp(-I * (ψ p + θ p))!
  have hmul_eq := congrArg (fun z => (-Complex.I) * Complex.exp (-Complex.I * ↑(ψ p + θ p)) * z) hmix
  have hL : (-Complex.I) * Complex.exp (-Complex.I * ↑(ψ p + θ p)) *
      ((Real.cosh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p)) * Complex.I * ↑(dx ψ p)) +
        Complex.I * ((Real.cosh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p)) * Complex.I * ↑(dy ψ p)))) =
      (Real.cosh t : ℂ) * Complex.exp (Complex.I * ↑(-θ p)) * (↑(dx ψ p) + Complex.I * ↑(dy ψ p)) := by
    have he1 : Complex.exp (-Complex.I * ↑(ψ p + θ p)) * Complex.exp (Complex.I * ↑(ψ p)) =
        Complex.exp (Complex.I * ↑(-θ p)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (Real.cosh t : ℂ) * (Complex.exp (-Complex.I * ↑(ψ p + θ p)) * Complex.exp (Complex.I * ↑(ψ p))) *
          ((-Complex.I) * Complex.I) * (↑(dx ψ p) + Complex.I * ↑(dy ψ p)) := by ring
      _ = _ := by rw [he1]; simp [Complex.I_sq]
  have hR : (-Complex.I) * Complex.exp (-Complex.I * ↑(ψ p + θ p)) *
      ((Real.sinh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p + 2 * θ p)) * Complex.I * ↑(dx ψ p + 2 * dx θ p)) -
        Complex.I * ((Real.sinh t : ℂ) * (Complex.exp (Complex.I * ↑(ψ p + 2 * θ p)) * Complex.I * ↑(dy ψ p + 2 * dy θ p)))) =
      (Real.sinh t : ℂ) * Complex.exp (Complex.I * ↑(θ p)) *
        (↑(dx ψ p + 2 * dx θ p) - Complex.I * ↑(dy ψ p + 2 * dy θ p)) := by
    have he2 : Complex.exp (-Complex.I * ↑(ψ p + θ p)) * Complex.exp (Complex.I * ↑(ψ p + 2 * θ p)) =
        Complex.exp (Complex.I * ↑(θ p)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (Real.sinh t : ℂ) * (Complex.exp (-Complex.I * ↑(ψ p + θ p)) * Complex.exp (Complex.I * ↑(ψ p + 2 * θ p))) *
          ((-Complex.I) * Complex.I) * (↑(dx ψ p + 2 * dx θ p) - Complex.I * ↑(dy ψ p + 2 * dy θ p)) := by ring
      _ = _ := by rw [he2]; simp [Complex.I_sq]
  rw [hL, hR] at hmul_eq
  -- Expand exp(±I θ) = cos θ ± I sin θ and equate real & imaginary parts!
  have hexp_m : Complex.exp (Complex.I * ↑(-θ p)) = (Real.cos (θ p) : ℂ) - Complex.I * (Real.sin (θ p) : ℂ) := by
    rw [mul_comm Complex.I, Complex.ofReal_neg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
  have hexp_p : Complex.exp (Complex.I * ↑(θ p)) = (Real.cos (θ p) : ℂ) + Complex.I * (Real.sin (θ p) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  rw [hexp_m, hexp_p] at hmul_eq
  have hre_eq := congrArg Complex.re hmul_eq
  have him_eq := congrArg Complex.im hmul_eq
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre_eq him_eq
  have hdir1_eq : Real.cosh t * dir1 θ ψ p = Real.sinh t * (dir1 θ ψ p + 2 * dir1 θ θ p) := by
    rw [dir1_eq, dir1_eq]; linarith
  have hdir2_eq : Real.cosh t * dir2 θ ψ p = -Real.sinh t * (dir2 θ ψ p + 2 * dir2 θ θ p) := by
    rw [dir2_eq, dir2_eq]; linarith
  have hexp_pos_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hexp_neg_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
  constructor
  · have h1 : Real.exp (-t) * dir1 θ ψ p = (Real.exp t - Real.exp (-t)) * dir1 θ θ p := by
      rw [Real.cosh_eq, Real.sinh_eq] at hdir1_eq; nlinarith
    have h2 : (Real.exp t * Real.exp (-t)) * dir1 θ ψ p =
        (Real.exp t * Real.exp t - Real.exp t * Real.exp (-t)) * dir1 θ θ p := by
      linear_combination Real.exp t * h1
    have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
    rw [h3, h4, one_mul] at h2
    exact h2
  · have h1 : Real.exp t * dir2 θ ψ p = -(Real.exp t - Real.exp (-t)) * dir2 θ θ p := by
      rw [Real.cosh_eq, Real.sinh_eq] at hdir2_eq; nlinarith
    have h2 : (Real.exp (-t) * Real.exp t) * dir2 θ ψ p =
        (Real.exp (-t) * Real.exp (-t) - Real.exp (-t) * Real.exp t) * dir2 θ θ p := by
      linear_combination Real.exp (-t) * h1
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; ring_nf
    rw [h3, h4, one_mul] at h2
    exact h2

lemma frame_commutator {R : ℝ} {θ h : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hh : ContDiffOn ℝ Cinf h (ball (0 : R2) R))
    {p : R2} (hp : p ∈ ball (0 : R2) R) :
    dir1 θ (dir2 θ h) p - dir2 θ (dir1 θ h) p =
      -(dir1 θ θ p) * dir1 θ h p - (dir2 θ θ p) * dir2 θ h p := by
  have hθd : DifferentiableAt ℝ θ p :=
    (hθ.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
  have hfd_h := contDiffOn_fderiv_ball hh
  have hdx_sm : ContDiffOn ℝ Cinf (dx h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vx).contDiff.comp_contDiffOn hfd_h
  have hdy_sm : ContDiffOn ℝ Cinf (dy h) (ball (0 : R2) R) :=
    (ContinuousLinearMap.apply ℝ ℝ vy).contDiff.comp_contDiffOn hfd_h
  have hdx_d : DifferentiableAt ℝ (dx h) p :=
    (hdx_sm.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
  have hdy_d : DifferentiableAt ℝ (dy h) p :=
    (hdy_sm.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp [Cinf])
  have hcos_d : HasFDerivAt (fun q => Real.cos (θ q)) ((-Real.sin (θ p)) • fderiv ℝ θ p) p :=
    (Real.hasDerivAt_cos (θ p)).comp_hasFDerivAt p hθd.hasFDerivAt
  have hsin_d : HasFDerivAt (fun q => Real.sin (θ q)) ((Real.cos (θ p)) • fderiv ℝ θ p) p :=
    (Real.hasDerivAt_sin (θ p)).comp_hasFDerivAt p hθd.hasFDerivAt
  have hdir1_fderiv : HasFDerivAt (dir1 θ h)
      (((Real.cos (θ p) • fderiv ℝ (dx h) p + dx h p • ((-Real.sin (θ p)) • fderiv ℝ θ p)) +
        (Real.sin (θ p) • fderiv ℝ (dy h) p + dy h p • ((Real.cos (θ p)) • fderiv ℝ θ p)))) p := by
    have hEq : dir1 θ h = fun q => Real.cos (θ q) * dx h q + Real.sin (θ q) * dy h q := by
      ext q; exact dir1_eq θ h q
    rw [hEq]
    exact (hcos_d.mul hdx_d.hasFDerivAt).add (hsin_d.mul hdy_d.hasFDerivAt)
  have hdir2_fderiv : HasFDerivAt (dir2 θ h)
      ((((-Real.sin (θ p)) • fderiv ℝ (dx h) p + dx h p • (-((Real.cos (θ p)) • fderiv ℝ θ p))) +
        (Real.cos (θ p) • fderiv ℝ (dy h) p + dy h p • ((-Real.sin (θ p)) • fderiv ℝ θ p)))) p := by
    have hEq : dir2 θ h = fun q => (-Real.sin (θ q)) * dx h q + Real.cos (θ q) * dy h q := by
      ext q; exact dir2_eq θ h q
    rw [hEq]
    exact (hsin_d.neg.mul hdx_d.hasFDerivAt).add (hcos_d.mul hdy_d.hasFDerivAt)
  have hcl := clairaut_dx_dy hh hp
  rw [dir1, dir2, hdir2_fderiv.fderiv, hdir1_fderiv.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul]
  have h_e1_dx : fderiv ℝ (dx h) p (frameE1 θ p) = Real.cos (θ p) * dx (dx h) p + Real.sin (θ p) * dy (dx h) p :=
    dir1_eq θ (dx h) p
  have h_e1_dy : fderiv ℝ (dy h) p (frameE1 θ p) = Real.cos (θ p) * dx (dy h) p + Real.sin (θ p) * dy (dy h) p :=
    dir1_eq θ (dy h) p
  have h_e2_dx : fderiv ℝ (dx h) p (frameE2 θ p) = -Real.sin (θ p) * dx (dx h) p + Real.cos (θ p) * dy (dx h) p :=
    dir2_eq θ (dx h) p
  have h_e2_dy : fderiv ℝ (dy h) p (frameE2 θ p) = -Real.sin (θ p) * dx (dy h) p + Real.cos (θ p) * dy (dy h) p :=
    dir2_eq θ (dy h) p
  rw [h_e1_dx, h_e1_dy, h_e2_dx, h_e2_dy, hcl]
  change (-Real.sin (θ p) * (Real.cos (θ p) * dx (dx h) p + Real.sin (θ p) * dx (dy h) p) +
        dx h p * -(Real.cos (θ p) * dir1 θ θ p) +
      (Real.cos (θ p) * (Real.cos (θ p) * dx (dy h) p + Real.sin (θ p) * dy (dy h) p) +
        dy h p * (-Real.sin (θ p) * dir1 θ θ p))) -
    (Real.cos (θ p) * (-Real.sin (θ p) * dx (dx h) p + Real.cos (θ p) * dx (dy h) p) +
        dx h p * (-Real.sin (θ p) * dir2 θ θ p) +
      (Real.sin (θ p) * (-Real.sin (θ p) * dx (dy h) p + Real.cos (θ p) * dy (dy h) p) +
        dy h p * (Real.cos (θ p) * dir2 θ θ p))) = _
  rw [dir1_eq θ h p, dir2_eq θ h p]
  ring

lemma riccati_equations {R t : ℝ} (h1R : 1 < R) (ht : 0 < t) {f' : R2 → R2} {ψ θ : R2 → ℝ}
    (hf' : ContDiffOn ℝ Cinf f' (ball (0 : R2) R))
    (hψ : ContDiffOn ℝ Cinf ψ (ball (0 : R2) R))
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hfz : ∀ p ∈ closedDisk, fz f' p = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ p))
    (hfzb : ∀ p ∈ closedDisk, fzbar f' p = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (ψ p + 2 * θ p)))
    {p : R2} (hp : p ∈ ball (0 : R2) 1) :
    dir2 θ (dir1 θ θ) p = (dir1 θ θ p) ^ 2 ∧
    dir1 θ (dir2 θ θ) p = -(dir2 θ θ p) ^ 2 := by
  have hpR : p ∈ ball (0 : R2) R := ball_subset_ball h1R.le hp
  have hnhds : ball (0 : R2) 1 ∈ 𝓝 p := isOpen_ball.mem_nhds hp
  have hcomm_θ := frame_commutator hθ hθ hpR
  have hcomm_ψ := frame_commutator hθ hψ hpR
  have hψ1_ev : dir1 θ ψ =ᶠ[𝓝 p] fun q => (Real.exp (2 * t) - 1) * dir1 θ θ q := by
    filter_upwards [hnhds] with q hq using (cartan_psi_derivs h1R hf' hψ hθ hfz hfzb hq).1
  have hψ2_ev : dir2 θ ψ =ᶠ[𝓝 p] fun q => (Real.exp (-2 * t) - 1) * dir2 θ θ q := by
    filter_upwards [hnhds] with q hq using (cartan_psi_derivs h1R hf' hψ hθ hfz hfzb hq).2
  have hθ1_d : DifferentiableAt ℝ (dir1 θ θ) p :=
    ((contDiffOn_dir1 hθ hθ).contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  have hθ2_d : DifferentiableAt ℝ (dir2 θ θ) p :=
    ((contDiffOn_dir2 hθ hθ).contDiffAt (isOpen_ball.mem_nhds hpR)).differentiableAt (by simp [Cinf])
  have hd2_ψ1 : dir2 θ (dir1 θ ψ) p = (Real.exp (2 * t) - 1) * dir2 θ (dir1 θ θ) p := by
    have hfd : HasFDerivAt (dir1 θ ψ) ((Real.exp (2 * t) - 1) • fderiv ℝ (dir1 θ θ) p) p :=
      (hθ1_d.hasFDerivAt.const_smul (Real.exp (2 * t) - 1)).congr_of_eventuallyEq hψ1_ev
    rw [dir2, hfd.fderiv]; simp [dir2, smul_eq_mul]
  have hd1_ψ2 : dir1 θ (dir2 θ ψ) p = (Real.exp (-2 * t) - 1) * dir1 θ (dir2 θ θ) p := by
    have hfd : HasFDerivAt (dir2 θ ψ) ((Real.exp (-2 * t) - 1) • fderiv ℝ (dir2 θ θ) p) p :=
      (hθ2_d.hasFDerivAt.const_smul (Real.exp (-2 * t) - 1)).congr_of_eventuallyEq hψ2_ev
    rw [dir1, hfd.fderiv]; simp [dir1, smul_eq_mul]
  have ⟨hψ1p, hψ2p⟩ := cartan_psi_derivs h1R hf' hψ hθ hfz hfzb hp
  rw [hd1_ψ2, hd2_ψ1, hψ1p, hψ2p] at hcomm_ψ
  have hne : Real.exp (2 * t) - Real.exp (-2 * t) ≠ 0 := by
    have : Real.exp (-2 * t) < Real.exp (2 * t) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h1 : (Real.exp (2 * t) - Real.exp (-2 * t)) * (dir2 θ (dir1 θ θ) p - dir1 θ θ p ^ 2) = 0 := by
    linear_combination (Real.exp (-2 * t) - 1) * hcomm_θ - hcomm_ψ
  have hd2 : dir2 θ (dir1 θ θ) p = dir1 θ θ p ^ 2 := by
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact absurd h0 hne
    · linarith
  exact ⟨hd2, by linarith⟩

/-! ### Step 2: Picard-Lindelof Riccati Bounds & Radial Growth -/

lemma riccati_ode_bound {R : ℝ} (h1R : 1 < R) {V : R2 → R2} {u : R2 → ℝ}
    (hV : ContDiffOn ℝ Cinf V (ball (0 : R2) R))
    (hVnorm : ∀ p ∈ ball (0 : R2) R, ‖V p‖ = 1)
    (hu : ContDiffOn ℝ Cinf u (ball (0 : R2) R))
    (hric : ∀ p ∈ ball (0 : R2) 1, fderiv ℝ u p (V p) = (u p) ^ 2)
    {p : R2} (hp : p ∈ ball (0 : R2) 1) :
    |u p| ≤ 1 / (1 - ‖p‖) := by
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  have h1mp : 0 < 1 - ‖p‖ := by linarith
  let R' : ℝ := (1 + R) / 2
  have h1R' : 1 < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hDball : closedDisk ⊆ ball (0 : R2) R := fun q hq => by
    rw [mem_ball_zero_iff]
    have : ‖q‖ ≤ 1 := by simpa [closedDisk, OMA.S_mse_3531282.closedDisk] using hq
    linarith
  have hcbR'_ball : closedBall (0 : R2) R' ⊆ ball (0 : R2) R := fun q hq => by
    rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hq; linarith
  have hfdV_cont : ContinuousOn (fderiv ℝ V) (closedBall (0 : R2) R') :=
    (contDiffOn_fderiv_ball hV).continuousOn.mono hcbR'_ball
  obtain ⟨K0, hK0⟩ := (isCompact_closedBall (0 : R2) R').exists_bound_of_continuousOn hfdV_cont
  let K : ℝ≥0 := ⟨max K0 0, le_max_right _ _⟩
  have hVLip_ball : LipschitzOnWith K V (ball (0 : R2) R') := by
    apply (convex_ball (0 : R2) R').lipschitzOnWith_of_nnnorm_fderivWithin_le (𝕜 := ℝ)
    · intro q hq
      exact ((hV.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR'R.le hq))).differentiableAt
        (by simp [Cinf])).differentiableWithinAt
    · intro q hq
      rw [fderivWithin_of_isOpen isOpen_ball hq]
      change ‖fderiv ℝ V q‖ ≤ max K0 0
      exact (hK0 q (ball_subset_closedBall hq)).trans (le_max_left _ _)
  have hVLip : LipschitzOnWith K V closedDisk := by
    refine hVLip_ball.mono fun q hq => ?_
    rw [mem_ball_zero_iff]
    have : ‖q‖ ≤ 1 := by simpa [closedDisk, OMA.S_mse_3531282.closedDisk] using hq
    linarith
  -- For any r0 ∈ (0, 1 - ‖p‖), prove |u p| ≤ 1 / r0 via Picard-Lindelof on [-r0, r0]
  have hstep : ∀ r0 : ℝ, 0 < r0 → r0 < 1 - ‖p‖ → |u p| ≤ 1 / r0 := by
    intro r0 hr0 hr0lt
    have hcb_ball : closedBall p r0 ⊆ ball (0 : R2) 1 := by
      intro q hq
      rw [mem_ball_zero_iff]
      have h1 : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by simpa [sub_add_cancel] using norm_add_le (q - p) p
      have h2 : ‖q - p‖ ≤ r0 := mem_closedBall_iff_norm.mp hq
      linarith
    have hcb_D : closedBall p r0 ⊆ closedDisk := hcb_ball.trans ball_subset_closedBall
    let t₀ : Icc (-r0) r0 := ⟨0, ⟨by linarith, hr0.le⟩⟩
    let r0nn : ℝ≥0 := ⟨r0, hr0.le⟩
    have hPL : IsPicardLindelof (fun (_ : ℝ) x => V x) t₀ p r0nn 0 1 K :=
      { lipschitzOnWith := fun _ _ => hVLip.mono hcb_D
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x hx => by
          simp [hVnorm x (hDball (hcb_D hx))]
        mul_max_le := by
          change (1 : ℝ) * max (r0 - 0) (0 - (-r0)) ≤ r0 - 0
          simp [max_self] }
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
    let γ : ℝ → R2 := (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α).compProj
    have hγ0 : γ 0 = p := by
      have h0mem : (0 : ℝ) ∈ Icc (-r0) r0 := ⟨by linarith, hr0.le⟩
      have : γ 0 = (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α) t₀ := by
        simp [γ, ODE.FunSpace.compProj_apply, projIcc_of_mem _ h0mem, t₀]
      rw [this, ODE.FunSpace.next_apply]
      exact ODE.picard_apply₀
    have hγ_mem : ∀ s ∈ Icc (-r0) r0, γ s ∈ closedBall p r0 := fun s _ =>
      (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α).compProj_mem_closedBall hPL.mul_max_le
    have hγ_cont : ContinuousOn γ (Icc (-r0) r0) :=
      (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α).lipschitzWith.continuous.comp_continuousOn
        continuous_projIcc.continuousOn
    have hγ_eq_picard : ∀ s ∈ Icc (-r0) r0, γ s = ODE.picard (fun _ x => V x) 0 p γ s := by
      intro s hs
      have h1 : γ s = (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α) ⟨s, hs⟩ := by
        simp [γ, ODE.FunSpace.compProj_apply, projIcc_of_mem _ hs]
      have hnext : (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) α) ⟨s, hs⟩ =
          ODE.picard (fun _ x => V x) t₀ p α.compProj s :=
        ODE.FunSpace.next_apply hPL (mem_closedBall_self le_rfl) α
      have hαeq : α.compProj = γ := by
        ext t; simp [γ, ODE.FunSpace.compProj_apply, hα.eq]
      rw [h1, hnext, hαeq]
    have hγ_deriv : ∀ s ∈ Icc (-r0) r0, HasDerivWithinAt γ (V (γ s)) (Icc (-r0) r0) s := by
      intro s hs
      have hVf : ContinuousOn (Function.uncurry (fun (_ : ℝ) x => V x)) (Icc (-r0) r0 ×ˢ closedBall p r0) :=
        (hV.continuousOn.mono (hcb_D.trans hDball)).comp continuous_snd.continuousOn (fun x hx => hx.2)
      have hpic := ODE.hasDerivWithinAt_picard_Icc (t₀ := (0 : ℝ)) ⟨by linarith, hr0.le⟩
        hVf hγ_cont hγ_mem p hs
      exact hpic.congr hγ_eq_picard (hγ_eq_picard s hs)
    let y : ℝ → ℝ := fun s => u (γ s)
    have hy_deriv : ∀ s ∈ Icc (-r0) r0, HasDerivWithinAt y ((y s) ^ 2) (Icc (-r0) r0) s := by
      intro s hs
      have hγs_b1 : γ s ∈ ball (0 : R2) 1 := hcb_ball (hγ_mem s hs)
      have hγs_bR : γ s ∈ ball (0 : R2) R := ball_subset_ball h1R.le hγs_b1
      have hud : DifferentiableAt ℝ u (γ s) :=
        (hu.contDiffAt (isOpen_ball.mem_nhds hγs_bR)).differentiableAt (by simp [Cinf])
      have hcomp : HasDerivWithinAt (u ∘ γ) (fderiv ℝ u (γ s) (V (γ s))) (Icc (-r0) r0) s :=
        hud.hasFDerivAt.comp_hasDerivWithinAt s (hγ_deriv s hs)
      rw [hric (γ s) hγs_b1] at hcomp
      exact hcomp
    have hy0 : y 0 = u p := by simp [y, hγ0]
    have hy_mono : MonotoneOn y (Icc (-r0) r0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (-r0) r0)
      · exact fun s hs => (hy_deriv s hs).continuousWithinAt
      · exact fun s hs => (hy_deriv s (interior_subset hs)).differentiableWithinAt.mono interior_subset
      · intro s hs
        have hmem : s ∈ Icc (-r0) r0 := interior_subset hs
        have hopen : Icc (-r0) r0 ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
        have hd : HasDerivAt y ((y s) ^ 2) s := (hy_deriv s hmem).hasDerivAt hopen
        rw [hd.deriv]
        exact sq_nonneg _
    rw [abs_le]
    constructor
    · -- Lower bound: -(1 / r0) ≤ u p
      by_cases hneg : u p < 0
      · have hy_neg : ∀ s ∈ Icc (-r0) 0, y s < 0 := by
          intro s hs
          have hle : y s ≤ y 0 := hy_mono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, hr0.le⟩ hs.2
          linarith
        have hinv_deriv : ∀ s ∈ Icc (-r0) 0, HasDerivWithinAt (fun t => -(y t)⁻¹) 1 (Icc (-r0) 0) s := by
          intro s hs
          have hy_s : HasDerivWithinAt y ((y s) ^ 2) (Icc (-r0) 0) s :=
            (hy_deriv s ⟨hs.1, by linarith [hs.2]⟩).mono (Icc_subset_Icc_right hr0.le)
          have hne : y s ≠ 0 := (hy_neg s hs).ne
          have h1 : HasDerivWithinAt (fun t => -(y t)⁻¹) (-(-y s ^ 2 / y s ^ 2)) (Icc (-r0) 0) s :=
            (hy_s.inv hne).neg
          have hval : -(-y s ^ 2 / y s ^ 2) = 1 := by field_simp [hne]
          rw [hval] at h1
          exact h1
        have hdiff_const : ∀ s ∈ Icc (-r0) 0, HasDerivWithinAt (fun t => -(y t)⁻¹ - t) 0 (Icc (-r0) 0) s := by
          intro s hs
          have hsub : HasDerivWithinAt (fun t => -(y t)⁻¹ - t) (1 - 1) (Icc (-r0) 0) s :=
            (hinv_deriv s hs).sub (hasDerivAt_id' s).hasDerivWithinAt
          rw [sub_self] at hsub
          exact hsub
        have heq := (convex_Icc (-r0) 0).is_const_of_fderivWithin_eq_zero
          (fun s hs => (hdiff_const s hs).differentiableWithinAt)
          (fun s hs => by
            have h1 := (hdiff_const s hs).hasFDerivWithinAt
            rw [h1.fderivWithin (uniqueDiffOn_Icc (by linarith : -r0 < 0) s hs)]
            ext; simp)
          (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
        have hyr_neg : y (-r0) < 0 := hy_neg (-r0) (left_mem_Icc.mpr (by linarith))
        have hpos_r : 0 < -(y (-r0))⁻¹ := by
          rw [neg_pos, inv_lt_zero]; exact hyr_neg
        have hpos_0 : -(y 0)⁻¹ = r0 + -(y (-r0))⁻¹ := by linarith
        have hgt : r0 < -(u p)⁻¹ := by rw [← hy0]; linarith
        have hup_pos : 0 < -u p := by linarith
        have hmul : r0 * (-u p) < 1 := by
          have := mul_lt_mul_of_pos_right hgt hup_pos
          rw [show -(u p)⁻¹ * (-u p) = 1 by field_simp [hneg.ne]] at this
          exact this
        rw [le_iff_lt_or_eq]; left
        rw [neg_lt, lt_div_iff₀ hr0]; linarith
      · push_neg at hneg
        have : -(1 / r0) ≤ 0 := by
          have : 0 ≤ 1 / r0 := by positivity
          linarith
        linarith
    · -- Upper bound: u p ≤ 1 / r0
      by_cases hpos : 0 < u p
      · have hy_pos : ∀ s ∈ Icc 0 r0, 0 < y s := by
          intro s hs
          have hle : y 0 ≤ y s := hy_mono ⟨by linarith, hr0.le⟩ ⟨by linarith [hs.1], hs.2⟩ hs.1
          linarith
        have hinv_deriv : ∀ s ∈ Icc 0 r0, HasDerivWithinAt (fun t => -(y t)⁻¹) 1 (Icc 0 r0) s := by
          intro s hs
          have hy_s : HasDerivWithinAt y ((y s) ^ 2) (Icc 0 r0) s :=
            (hy_deriv s ⟨by linarith [hs.1], hs.2⟩).mono (Icc_subset_Icc_left (by linarith))
          have hne : y s ≠ 0 := (hy_pos s hs).ne'
          have h1 : HasDerivWithinAt (fun t => -(y t)⁻¹) (-(-y s ^ 2 / y s ^ 2)) (Icc 0 r0) s :=
            (hy_s.inv hne).neg
          have hval : -(-y s ^ 2 / y s ^ 2) = 1 := by field_simp [hne]
          rw [hval] at h1
          exact h1
        have hdiff_const : ∀ s ∈ Icc 0 r0, HasDerivWithinAt (fun t => -(y t)⁻¹ - t) 0 (Icc 0 r0) s := by
          intro s hs
          have hsub : HasDerivWithinAt (fun t => -(y t)⁻¹ - t) (1 - 1) (Icc 0 r0) s :=
            (hinv_deriv s hs).sub (hasDerivAt_id' s).hasDerivWithinAt
          rw [sub_self] at hsub
          exact hsub
        have heq := (convex_Icc (0 : ℝ) r0).is_const_of_fderivWithin_eq_zero
          (fun s hs => (hdiff_const s hs).differentiableWithinAt)
          (fun s hs => by
            have h1 := (hdiff_const s hs).hasFDerivWithinAt
            rw [h1.fderivWithin (uniqueDiffOn_Icc hr0 s hs)]
            ext; simp)
          (right_mem_Icc.mpr hr0.le) (left_mem_Icc.mpr hr0.le)
        have hyr_pos : 0 < y r0 := hy_pos r0 (right_mem_Icc.mpr hr0.le)
        have hpos_r : 0 < (y r0)⁻¹ := inv_pos.mpr hyr_pos
        have hgt : r0 < (u p)⁻¹ := by rw [← hy0]; linarith
        have hmul : r0 * u p < 1 := by
          have := mul_lt_mul_of_pos_right hgt hpos
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        rw [le_div_iff₀ hr0]; linarith
      · push_neg at hpos
        exact hpos.trans (by positivity)
  -- Conclude |u p| ≤ 1 / (1 - ‖p‖) by contradiction!
  by_contra hlt
  push_neg at hlt
  have hup_pos : 0 < |u p| := lt_trans (by positivity) hlt
  have hinv_lt : 1 / |u p| < 1 - ‖p‖ := by
    rw [div_lt_iff₀ hup_pos]
    have := (div_lt_iff₀ h1mp).mp hlt
    linarith
  let r0 : ℝ := (1 / |u p| + (1 - ‖p‖)) / 2
  have hr0_pos : 0 < r0 := by dsimp [r0]; positivity
  have hr0_lt : r0 < 1 - ‖p‖ := by dsimp [r0]; linarith
  have hbd := hstep r0 hr0_pos hr0_lt
  have h1 : 1 / |u p| < r0 := by dsimp [r0]; linarith
  have h2 : 1 / r0 < |u p| := by
    rw [div_lt_iff₀ hr0_pos]
    have := (div_lt_iff₀ hup_pos).mp h1
    linarith
  linarith

lemma radial_growth_of_dir_bound {R C : ℝ} (h1R : 1 < R) (hC : 0 ≤ C) {θ h : R2 → ℝ}
    (hh : ContDiffOn ℝ Cinf h (ball (0 : R2) R))
    (hh0 : h 0 = 0)
    (hb1 : ∀ p ∈ ball (0 : R2) 1, |dir1 θ h p| ≤ C / (1 - ‖p‖))
    (hb2 : ∀ p ∈ ball (0 : R2) 1, |dir2 θ h p| ≤ C / (1 - ‖p‖))
    {p : R2} (hp : p ∈ ball (0 : R2) 1) :
    |h p| ≤ C * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) := by
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  have hs_ball : ∀ s ∈ Icc (0 : ℝ) 1, s • p ∈ ball (0 : R2) 1 := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg p)
      _ = ‖p‖ := one_mul _
      _ < 1 := hp1
  have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => h (t • p)) (fderiv ℝ h (s • p) p) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hspR : s • p ∈ ball (0 : R2) R := ball_subset_ball h1R.le (hs_ball s hs)
    have hhd : DifferentiableAt ℝ h (s • p) :=
      (hh.contDiffAt (isOpen_ball.mem_nhds hspR)).differentiableAt (by simp [Cinf])
    have hline : HasDerivAt (fun t : ℝ => t • p) p s := by
      simpa using (hasDerivAt_id s).smul_const p
    exact hhd.hasFDerivAt.comp_hasDerivAt s hline
  have hcont_d : ContinuousOn (fun s : ℝ => fderiv ℝ h (s • p) p) (Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s : ℝ => fderiv ℝ h (s • p)) (Icc (0 : ℝ) 1) :=
      (contDiffOn_fderiv_ball hh).continuousOn.comp
        (continuous_id.smul continuous_const).continuousOn
        (fun s hs => ball_subset_ball h1R.le (hs_ball s hs))
    exact (ContinuousLinearMap.apply ℝ ℝ p).continuous.comp_continuousOn h1
  have hftc : h p = ∫ s in (0 : ℝ)..1, fderiv ℝ h (s • p) p := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
      (hcont_d.intervalIntegrable_of_Icc (by norm_num))
    simpa [hh0] using this.symm
  -- Pointwise derivative bound |fderiv h (s•p) p| ≤ C * sqrt 2 * ‖p‖ / (1 - s * ‖p‖)
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ h (s • p) p| ≤ C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖) := by
    intro s hs
    have hsp := hs_ball s hs
    have hsp_norm : ‖s • p‖ = s * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hdenom_pos : 0 < 1 - s * ‖p‖ := by
      rw [← hsp_norm]; linarith [mem_ball_zero_iff.mp hsp]
    have hcs : |fderiv ℝ h (s • p) p| ^ 2 ≤ (dx h (s • p) ^ 2 + dy h (s • p) ^ 2) * ‖p‖ ^ 2 := by
      rw [sq_abs, fderiv_r2_apply h (s • p) p]
      have hnp2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hnp2]
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (p 0 * dy h (s • p) - p 1 * dx h (s • p))]
    have h1 := hb1 (s • p) hsp
    have h2 := hb2 (s • p) hsp
    rw [hsp_norm] at h1 h2
    have hsq1 : dir1 θ h (s • p) ^ 2 ≤ (C / (1 - s * ‖p‖)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (dir1 θ h (s • p)), show 0 ≤ C / (1 - s * ‖p‖) by positivity]) h1
    have hsq2 : dir2 θ h (s • p) ^ 2 ≤ (C / (1 - s * ‖p‖)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (dir2 θ h (s • p)), show 0 ≤ C / (1 - s * ‖p‖) by positivity]) h2
    have hsum : dx h (s • p) ^ 2 + dy h (s • p) ^ 2 ≤ 2 * (C / (1 - s * ‖p‖)) ^ 2 := by
      rw [dx_dy_sq_eq_dir1_dir2_sq θ h (s • p)]; linarith
    have hsq_all : |fderiv ℝ h (s • p) p| ^ 2 ≤ (C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) ^ 2 := by
      have hsq2r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc |fderiv ℝ h (s • p) p| ^ 2 ≤ (dx h (s • p) ^ 2 + dy h (s • p) ^ 2) * ‖p‖ ^ 2 := hcs
        _ ≤ (2 * (C / (1 - s * ‖p‖)) ^ 2) * ‖p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
        _ = (C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) ^ 2 := by
            ring_nf; rw [hsq2r]
    nlinarith [abs_nonneg (fderiv ℝ h (s • p) p), show 0 ≤ C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖) by positivity]
  -- Integrate the majorant C * sqrt 2 * ‖p‖ / (1 - s * ‖p‖) from 0 to 1!
  have hmaj_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => C * Real.sqrt 2 * Real.log (1 / (1 - t * ‖p‖)))
        (C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hpos : 0 < 1 - s * ‖p‖ := by
      have : s * ‖p‖ ≤ ‖p‖ := by nlinarith [norm_nonneg p, hs.1, hs.2]
      linarith
    have hinner : HasDerivAt (fun t : ℝ => 1 - t * ‖p‖) (-‖p‖) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).mul_const ‖p‖)
      have hval : (0 : ℝ) - 1 * ‖p‖ = -‖p‖ := by ring
      rw [hval] at h1
      exact h1
    have hlog : HasDerivAt (fun t : ℝ => -Real.log (1 - t * ‖p‖)) (‖p‖ / (1 - s * ‖p‖)) s := by
      have h1 := (hinner.log hpos.ne').neg
      have hval : -(-‖p‖ / (1 - s * ‖p‖)) = ‖p‖ / (1 - s * ‖p‖) := by ring
      rw [hval] at h1
      exact h1
    have hmul := hlog.const_mul (C * Real.sqrt 2)
    have hval2 : C * Real.sqrt 2 * (‖p‖ / (1 - s * ‖p‖)) = C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖) := by ring
    rw [hval2] at hmul
    have hEq : (fun t : ℝ => C * Real.sqrt 2 * Real.log (1 / (1 - t * ‖p‖))) =
        fun t : ℝ => C * Real.sqrt 2 * (-Real.log (1 - t * ‖p‖)) := by
      ext t; rw [one_div, Real.log_inv]
    rw [hEq]
    exact hmul
  have hmaj_cont : ContinuousOn (fun s : ℝ => C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
    · intro s hs
      have : s * ‖p‖ ≤ ‖p‖ := by nlinarith [norm_nonneg p, hs.1, hs.2]
      linarith
  have hmaj_int : ∫ s in (0 : ℝ)..1, (C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) =
      C * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hmaj_deriv
      (hmaj_cont.intervalIntegrable_of_Icc (by norm_num))]
    simp
  rw [hftc, ← hmaj_int]
  calc |∫ s in (0 : ℝ)..1, fderiv ℝ h (s • p) p|
      ≤ ∫ s in (0 : ℝ)..1, |fderiv ℝ h (s • p) p| := by
        exact intervalIntegral.norm_integral_le_integral_norm
          (f := fun s => fderiv ℝ h (s • p) p) (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ ∫ s in (0 : ℝ)..1, (C * Real.sqrt 2 * ‖p‖ / (1 - s * ‖p‖)) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (continuous_abs.comp_continuousOn hcont_d).intervalIntegrable_of_Icc (by norm_num)
        · exact hmaj_cont.intervalIntegrable_of_Icc (by norm_num)
        · exact hpt

lemma step2_all_bounds {R t : ℝ} (h1R : 1 < R) (ht : 0 < t) {f' : R2 → R2} {ψ θ : R2 → ℝ}
    (hf' : ContDiffOn ℝ Cinf f' (ball (0 : R2) R))
    (hψ : ContDiffOn ℝ Cinf ψ (ball (0 : R2) R))
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hψ0 : ψ 0 = 0) (hθ0 : θ 0 = 0)
    (hfz : ∀ p ∈ closedDisk, fz f' p = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ p))
    (hfzb : ∀ p ∈ closedDisk, fzbar f' p = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (ψ p + 2 * θ p)))
    {p : R2} (hp : p ∈ ball (0 : R2) 1) :
    |dir1 θ θ p| ≤ 1 / (1 - ‖p‖) ∧
    |dir2 θ θ p| ≤ 1 / (1 - ‖p‖) ∧
    |θ p| ≤ Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) ∧
    |ψ p| ≤ (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) := by
  have hE1_sm : ContDiffOn ℝ Cinf (frameE1 θ) (ball (0 : R2) R) :=
    ((Real.contDiff_cos.comp_contDiffOn hθ).smul contDiffOn_const).add
      ((Real.contDiff_sin.comp_contDiffOn hθ).smul contDiffOn_const)
  have hE2_sm : ContDiffOn ℝ Cinf (frameE2 θ) (ball (0 : R2) R) :=
    (((Real.contDiff_sin.comp_contDiffOn hθ).neg).smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hθ).smul contDiffOn_const)
  have hb1 : ∀ q ∈ ball (0 : R2) 1, |dir1 θ θ q| ≤ 1 / (1 - ‖q‖) := by
    intro q hq
    exact riccati_ode_bound h1R hE2_sm (fun z _ => norm_frameE2 θ z)
      (contDiffOn_dir1 hθ hθ) (fun z hz => (riccati_equations h1R ht hf' hψ hθ hfz hfzb hz).1) hq
  have hb2 : ∀ q ∈ ball (0 : R2) 1, |dir2 θ θ q| ≤ 1 / (1 - ‖q‖) := by
    intro q hq
    have hneg_ric : ∀ z ∈ ball (0 : R2) 1,
        fderiv ℝ (fun w => -dir2 θ θ w) z (frameE1 θ z) = (-dir2 θ θ z) ^ 2 := by
      intro z hz
      have hsm := ((contDiffOn_dir2 hθ hθ).contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball h1R.le hz))).differentiableAt (by simp [Cinf])
      have hneg_eq : (fun w => -dir2 θ θ w) = -dir2 θ θ := rfl
      rw [hneg_eq, hsm.hasFDerivAt.neg.fderiv]
      change -(dir1 θ (dir2 θ θ) z) = (-dir2 θ θ z) ^ 2
      rw [(riccati_equations h1R ht hf' hψ hθ hfz hfzb hz).2]
      ring
    have h := riccati_ode_bound h1R hE1_sm (fun z _ => norm_frameE1 θ z)
      (contDiffOn_dir2 hθ hθ).neg hneg_ric hq
    simpa [abs_neg] using h
  have hθ_bd : |θ p| ≤ Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) := by
    simpa [one_mul] using radial_growth_of_dir_bound h1R (by norm_num : (0 : ℝ) ≤ 1)
      hθ hθ0 hb1 hb2 hp
  have he2t : 0 ≤ Real.exp (2 * t) - 1 := by
    have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    linarith
  have hψ_b1 : ∀ q ∈ ball (0 : R2) 1, |dir1 θ ψ q| ≤ (Real.exp (2 * t) - 1) / (1 - ‖q‖) := by
    intro q hq
    rw [(cartan_psi_derivs h1R hf' hψ hθ hfz hfzb hq).1, abs_mul, abs_of_nonneg he2t]
    calc (Real.exp (2 * t) - 1) * |dir1 θ θ q|
        ≤ (Real.exp (2 * t) - 1) * (1 / (1 - ‖q‖)) := mul_le_mul_of_nonneg_left (hb1 q hq) he2t
      _ = (Real.exp (2 * t) - 1) / (1 - ‖q‖) := by ring
  have hψ_b2 : ∀ q ∈ ball (0 : R2) 1, |dir2 θ ψ q| ≤ (Real.exp (2 * t) - 1) / (1 - ‖q‖) := by
    intro q hq
    rw [(cartan_psi_derivs h1R hf' hψ hθ hfz hfzb hq).2, abs_mul]
    have h1m : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have habs : |Real.exp (-2 * t) - 1| ≤ Real.exp (2 * t) - 1 := by
      rw [abs_of_nonpos (by linarith)]
      have hprod : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
      have hge1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
      nlinarith [Real.exp_pos (-2 * t)]
    calc |Real.exp (-2 * t) - 1| * |dir2 θ θ q|
        ≤ (Real.exp (2 * t) - 1) * (1 / (1 - ‖q‖)) :=
          mul_le_mul habs (hb2 q hq) (abs_nonneg _) he2t
      _ = (Real.exp (2 * t) - 1) / (1 - ‖q‖) := by ring
  have hψ_bd := radial_growth_of_dir_bound h1R he2t hψ hψ0 hψ_b1 hψ_b2 hp
  exact ⟨hb1 p hp, hb2 p hp, hθ_bd, hψ_bd⟩

/-! ### Step 3: Exact Polar 1D FTC Green Identities & Finite-t Bound -/

lemma hasDerivAt_polarPt_r (r α : ℝ) :
    HasDerivAt (fun s => polarPt s α) (Real.cos α • vx + Real.sin α • vy) r := by
  simpa [polarPt] using (hasDerivAt_id r).smul_const (Real.cos α • vx + Real.sin α • vy)

lemma hasDerivAt_polarPt_α (r α : ℝ) :
    HasDerivAt (fun β => polarPt r β) (r • ((-Real.sin α) • vx + Real.cos α • vy)) α := by
  have h1 : HasDerivAt (fun β => Real.cos β • vx) ((-Real.sin α) • vx) α :=
    (Real.hasDerivAt_cos α).smul_const vx
  have h2 : HasDerivAt (fun β => Real.sin β • vy) (Real.cos α • vy) α :=
    (Real.hasDerivAt_sin α).smul_const vy
  exact (h1.add h2).const_smul r

lemma hasDerivAt_comp_polar_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {F : R2 → E} (hF : ContDiffOn ℝ Cinf F (ball (0 : R2) R))
    {r α : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    HasDerivAt (fun s => F (polarPt s α))
      (Real.cos α • dx F (polarPt r α) + Real.sin α • dy F (polarPt r α)) r := by
  have hmem : polarPt r α ∈ ball (0 : R2) R := polarPt_mem_ball hr0 hrR
  have hdiff : DifferentiableAt ℝ F (polarPt r α) :=
    (hF.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp [Cinf])
  have h := hdiff.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPt_r r α)
  have heq : fderiv ℝ F (polarPt r α) (Real.cos α • vx + Real.sin α • vy) =
      Real.cos α • dx F (polarPt r α) + Real.sin α • dy F (polarPt r α) := by
    simp [dx, dy]
  rw [heq] at h
  exact h

lemma hasDerivAt_comp_polar_α {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {F : R2 → E} (hF : ContDiffOn ℝ Cinf F (ball (0 : R2) R))
    {r α : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    HasDerivAt (fun β => F (polarPt r β))
      ((-r * Real.sin α) • dx F (polarPt r α) + (r * Real.cos α) • dy F (polarPt r α)) α := by
  have hmem : polarPt r α ∈ ball (0 : R2) R := polarPt_mem_ball hr0 hrR
  have hdiff : DifferentiableAt ℝ F (polarPt r α) :=
    (hF.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp [Cinf])
  have h := hdiff.hasFDerivAt.comp_hasDerivAt α (hasDerivAt_polarPt_α r α)
  have heq : fderiv ℝ F (polarPt r α) (r • ((-Real.sin α) • vx + Real.cos α • vy)) =
      (-r * Real.sin α) • dx F (polarPt r α) + (r * Real.cos α) • dy F (polarPt r α) := by
    simp [dx, dy, smul_add, smul_smul, mul_neg, neg_mul]
  rw [heq] at h
  exact h

lemma polarPt_periodic (r α : ℝ) : polarPt r (α + 2 * Real.pi) = polarPt r α := by
  simp [polarPt, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polarPt_two_pi (r : ℝ) : polarPt r (2 * Real.pi) = polarPt r 0 := by
  simpa using polarPt_periodic r 0

lemma intervalIntegral_swap_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ r in a..b, ∫ α in c..d, F r α) = ∫ α in c..d, ∫ r in a..b, F r α := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hint_Icc : IntegrableOn (Function.uncurry F) (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
      hF.integrableOn_compact hcomp
    exact hint_Icc.mono_set hsub
  exact MeasureTheory.integral_integral_swap hint

lemma continuousOn_slice_snd {X : Type*} [TopologicalSpace X] {a b c d : ℝ} {G : ℝ × ℝ → X}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d)) {r : ℝ} (hr : r ∈ Icc a b) :
    ContinuousOn (fun α => G (r, α)) (Icc c d) :=
  hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hα => ⟨hr, hα⟩)

lemma continuousOn_intervalIntegral_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b c d : ℝ} (hcd : c ≤ d) {G : ℝ × ℝ → E}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun r => ∫ α in c..d, G (r, α)) (Icc a b) := by
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hG
  rw [Metric.uniformContinuousOn_iff] at huc
  have hlen : 0 < d - c + 1 := by linarith
  obtain ⟨δ, hδ0, hδ⟩ := huc (ε / (d - c + 1)) (div_pos hε hlen)
  refine ⟨δ, hδ0, fun s hs hsr => ?_⟩
  rw [dist_eq_norm] at hsr ⊢
  have hi_s : IntervalIntegrable (fun α => G (s, α)) volume c d :=
    (continuousOn_slice_snd hG hs).intervalIntegrable_of_Icc hcd
  have hi_r : IntervalIntegrable (fun α => G (r, α)) volume c d :=
    (continuousOn_slice_snd hG hr).intervalIntegrable_of_Icc hcd
  rw [← intervalIntegral.integral_sub hi_s hi_r]
  have hbd : ∀ α ∈ Set.uIoc c d, ‖G (s, α) - G (r, α)‖ ≤ ε / (d - c + 1) := by
    intro α hα
    rw [Set.uIoc_of_le hcd] at hα
    have hα_mem : α ∈ Icc c d := ⟨hα.1.le, hα.2⟩
    have hd_prod : dist (s, α) (r, α) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rwa [dist_eq_norm]
    have := hδ (s, α) ⟨hs, hα_mem⟩ (r, α) ⟨hr, hα_mem⟩ hd_prod
    rw [dist_eq_norm] at this
    exact this.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (d - c + 1)) hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hcd)] at hle
  calc ‖∫ α in c..d, (G (s, α) - G (r, α))‖ ≤ (ε / (d - c + 1)) * (d - c) := hle
    _ < (ε / (d - c + 1)) * (d - c + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen)
    _ = ε := div_mul_cancel₀ ε hlen.ne'

lemma polar_green_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    {A B Ar Bα : ℝ → ℝ → E}
    (hAr : ∀ r ∈ Icc a b, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => A s α) (Ar r α) r)
    (hBα : ∀ r ∈ Icc a b, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => B r β) (Bα r α) α)
    (hBper : ∀ r ∈ Icc a b, B r (2 * Real.pi) = B r 0)
    (hAr_cont : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hBα_cont : ContinuousOn (fun p : ℝ × ℝ => Bα p.1 p.2) (Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :
    (∫ r in a..b, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (A b α - A a α) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hinner : ∀ r ∈ Icc a b,
      (∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) = ∫ α in (0 : ℝ)..(2 * Real.pi), Ar r α := by
    intro r hr
    have hAr_int : IntervalIntegrable (fun α => Ar r α) volume 0 (2 * Real.pi) :=
      (hAr_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun α hα => ⟨hr, hα⟩)).intervalIntegrable_of_Icc h2pi
    have hBα_int : IntervalIntegrable (fun α => Bα r α) volume 0 (2 * Real.pi) :=
      (hBα_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun α hα => ⟨hr, hα⟩)).intervalIntegrable_of_Icc h2pi
    rw [intervalIntegral.integral_add hAr_int hBα_int]
    have hB0 : (∫ α in (0 : ℝ)..(2 * Real.pi), Bα r α) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun α hα => hBα r hr α (by rwa [Set.uIcc_of_le h2pi] at hα)) hBα_int,
        hBper r hr, sub_self]
    rw [hB0, add_zero]
  have hEq1 : (∫ r in a..b, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
      ∫ r in a..b, ∫ α in (0 : ℝ)..(2 * Real.pi), Ar r α := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact hinner r hr
  rw [hEq1, intervalIntegral_swap_continuous hab h2pi hAr_cont]
  apply intervalIntegral.integral_congr
  intro α hα
  rw [Set.uIcc_of_le h2pi] at hα
  have hAr_int : IntervalIntegrable (fun r => Ar r α) volume a b :=
    (hAr_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, hα⟩)).intervalIntegrable_of_Icc hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hAr r (by rwa [Set.uIcc_of_le hab] at hr) α hα) hAr_int

-- Elementary radial log integrals on [0, 1 - δ]: strictly bounded by 3/4 and 7/4!
lemma integral_r_log_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ r in (0 : ℝ)..(1 - δ), r * Real.log (1 / (1 - r))) ≤ 3 / 4 := by
  let P : ℝ → ℝ := fun r => ((1 - r) - (1 - r) ^ 2 / 2) * Real.log (1 - r) - (1 - r) + (1 - r) ^ 2 / 4
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (1 - δ),
      HasDerivAt P (r * Real.log (1 / (1 - r))) r := by
    intro r hr
    rw [Set.uIcc_of_le (by linarith)] at hr
    have hu : 0 < 1 - r := by linarith [hr.2]
    have h1mr : HasDerivAt (fun s => 1 - s) (-1 : ℝ) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
      have hval : (0 : ℝ) - 1 = -1 := by ring
      rw [hval] at h; exact h
    have h1mr2 : HasDerivAt (fun s => (1 - s) ^ 2) (-2 * (1 - r)) r := by
      have h := h1mr.pow 2
      have hval : ((2 : ℕ) : ℝ) * (1 - r) ^ (2 - 1) * (-1) = -2 * (1 - r) := by push_cast; ring
      rw [hval] at h; exact h
    have hcoeff : HasDerivAt (fun s => (1 - s) - (1 - s) ^ 2 / 2) (-r) r := by
      have h := h1mr.sub (h1mr2.div_const 2)
      have hval : -1 - -2 * (1 - r) / 2 = -r := by ring
      rw [hval] at h; exact h
    have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - r)) r := h1mr.log hu.ne'
    have hprod := hcoeff.mul hlog
    have hrest := h1mr.neg.add (h1mr2.div_const 4)
    have htot := hprod.add hrest
    have hEqP : P = fun s => ((1 - s) - (1 - s) ^ 2 / 2) * Real.log (1 - s) + (-(1 - s) + (1 - s) ^ 2 / 4) := by
      ext s; simp only [P]; ring
    rw [hEqP]
    have hval : -r * Real.log (1 - r) + ((1 - r) - (1 - r) ^ 2 / 2) * (-1 / (1 - r)) +
        (-(-1) + -2 * (1 - r) / 4) = r * Real.log (1 / (1 - r)) := by
      rw [one_div, Real.log_inv]
      field_simp [hu.ne']
      ring
    rw [hval] at htot
    exact htot
  have hcont : ContinuousOn (fun r => r * Real.log (1 / (1 - r))) (Icc (0 : ℝ) (1 - δ)) := by
    apply continuousOn_id.mul
    apply ContinuousOn.log
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun r hr => by linarith [hr.2])
    · intro r hr
      exact ne_of_gt (div_pos one_pos (by linarith [hr.2]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by linarith))]
  have hP0 : P 0 = -(3 / 4 : ℝ) := by simp [P]; ring
  have hPδ : P (1 - δ) ≤ 0 := by
    have hsimp : P (1 - δ) = (δ - δ ^ 2 / 2) * Real.log δ - δ + δ ^ 2 / 4 := by
      simp only [P, sub_sub_cancel]
    rw [hsimp]
    have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1.le
    have hcoef_pos : 0 ≤ δ - δ ^ 2 / 2 := by nlinarith
    have h1 : (δ - δ ^ 2 / 2) * Real.log δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoef_pos hlog_neg
    nlinarith
  linarith

lemma integral_r_log_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ r in (0 : ℝ)..(1 - δ), r * (Real.log (1 / (1 - r))) ^ 2) ≤ 7 / 4 := by
  let Q : ℝ → ℝ := fun r =>
    -((1 - r) - (1 - r) ^ 2 / 2) * (Real.log (1 - r)) ^ 2 -
      (-2 * (1 - r) + (1 - r) ^ 2 / 2) * Real.log (1 - r) -
      (2 * (1 - r) - (1 - r) ^ 2 / 4)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (1 - δ),
      HasDerivAt Q (r * (Real.log (1 / (1 - r))) ^ 2) r := by
    intro r hr
    rw [Set.uIcc_of_le (by linarith)] at hr
    have hu : 0 < 1 - r := by linarith [hr.2]
    have h1mr : HasDerivAt (fun s => 1 - s) (-1 : ℝ) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
      have hval : (0 : ℝ) - 1 = -1 := by ring
      rw [hval] at h; exact h
    have h1mr2 : HasDerivAt (fun s => (1 - s) ^ 2) (-2 * (1 - r)) r := by
      have h := h1mr.pow 2
      have hval : ((2 : ℕ) : ℝ) * (1 - r) ^ (2 - 1) * (-1) = -2 * (1 - r) := by push_cast; ring
      rw [hval] at h; exact h
    have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - r)) r := h1mr.log hu.ne'
    have hlog2 : HasDerivAt (fun s => (Real.log (1 - s)) ^ 2) (2 * Real.log (1 - r) * (-1 / (1 - r))) r := by
      have h := hlog.pow 2
      have hval : ((2 : ℕ) : ℝ) * Real.log (1 - r) ^ (2 - 1) * (-1 / (1 - r)) =
          2 * Real.log (1 - r) * (-1 / (1 - r)) := by push_cast; ring
      rw [hval] at h; exact h
    have hc1 : HasDerivAt (fun s => -((1 - s) - (1 - s) ^ 2 / 2)) r r := by
      have h := (h1mr.sub (h1mr2.div_const 2)).neg
      have hval : -(-1 - -2 * (1 - r) / 2) = r := by ring
      rw [hval] at h; exact h
    have hc2 : HasDerivAt (fun s => -(-2 * (1 - s) + (1 - s) ^ 2 / 2)) (-1 - r) r := by
      have h := ((h1mr.const_mul (-2)).add (h1mr2.div_const 2)).neg
      have hval : -(-2 * (-1) + -2 * (1 - r) / 2) = -1 - r := by ring
      rw [hval] at h; exact h
    have hc3 : HasDerivAt (fun s => -(2 * (1 - s) - (1 - s) ^ 2 / 4)) (2 - (1 - r) / 2) r := by
      have h := ((h1mr.const_mul 2).sub (h1mr2.div_const 4)).neg
      have hval : -(2 * (-1) - -2 * (1 - r) / 4) = 2 - (1 - r) / 2 := by ring
      rw [hval] at h; exact h
    have htot := ((hc1.mul hlog2).add (hc2.mul hlog)).add hc3
    have hEqQ : Q = fun s =>
        (-((1 - s) - (1 - s) ^ 2 / 2) * (Real.log (1 - s)) ^ 2 +
          -(-2 * (1 - s) + (1 - s) ^ 2 / 2) * Real.log (1 - s)) +
        -(2 * (1 - s) - (1 - s) ^ 2 / 4) := by
      ext s; simp only [Q]; ring
    rw [hEqQ]
    have hval : (r * (Real.log (1 - r)) ^ 2 + -((1 - r) - (1 - r) ^ 2 / 2) * (2 * Real.log (1 - r) * (-1 / (1 - r))) +
        ((-1 - r) * Real.log (1 - r) + -(-2 * (1 - r) + (1 - r) ^ 2 / 2) * (-1 / (1 - r)))) +
        (2 - (1 - r) / 2) = r * (Real.log (1 / (1 - r))) ^ 2 := by
      rw [one_div, Real.log_inv, neg_sq]
      field_simp [hu.ne']
      ring
    rw [hval] at htot
    exact htot
  have hcont : ContinuousOn (fun r => r * (Real.log (1 / (1 - r))) ^ 2) (Icc (0 : ℝ) (1 - δ)) := by
    apply continuousOn_id.mul
    apply ContinuousOn.pow
    apply ContinuousOn.log
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun r hr => by linarith [hr.2])
    · intro r hr
      exact ne_of_gt (div_pos one_pos (by linarith [hr.2]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by linarith))]
  have hQ0 : Q 0 = -(7 / 4 : ℝ) := by simp [Q]; ring
  have hQδ : Q (1 - δ) ≤ 0 := by
    have hsimp : Q (1 - δ) = -(δ - δ ^ 2 / 2) * (Real.log δ) ^ 2 -
        (-2 * δ + δ ^ 2 / 2) * Real.log δ - (2 * δ - δ ^ 2 / 4) := by
      simp only [Q, sub_sub_cancel]
    rw [hsimp]
    have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1.le
    have h1 : 0 ≤ (δ - δ ^ 2 / 2) * (Real.log δ) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have h2 : 0 ≤ (-2 * δ + δ ^ 2 / 2) * Real.log δ :=
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hlog_neg
    have h3 : 0 ≤ 2 * δ - δ ^ 2 / 4 := by nlinarith
    linarith
  linarith

-- Helper: continuous function on [0, 1] bounded on [0, 1-δ] by B for all δ ∈ (0, 1/2) has integral ≤ B
lemma integral_0_1_le_of_prefix_le {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1)) {B : ℝ}
    (hB : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → (∫ r in (0 : ℝ)..(1 - δ), F r) ≤ B) :
    (∫ r in (0 : ℝ)..1, F r) ≤ B := by
  have hint : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable_of_Icc (by norm_num)
  have hcont_int : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, F r) (Icc (0 : ℝ) 1) := by
    have hint_on : IntegrableOn F (Set.uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hF.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint_on
    rwa [Set.uIcc_of_le zero_le_one] at h
  have htend : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 3 : ℝ)) atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
        have hEq : (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) = ((fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ∘ fun n : ℕ => n + 2) := by
          ext n; simp only [Function.comp_apply]; push_cast; ring
        rw [hEq]; exact hcomp
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards with n
      have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      have hle : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
      exact ⟨by linarith, by linarith [div_pos one_pos hpos]⟩
  have hlim := (hcont_int 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp htend
  refine le_of_tendsto hlim ?_
  filter_upwards with n
  have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have hδ0 : 0 < (1 : ℝ) / (n + 3 : ℝ) := div_pos one_pos hpos
  have hδ1 : (1 : ℝ) / (n + 3 : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
  exact hB (1 / (n + 3 : ℝ)) hδ0 hδ1

-- Elementary bounds for t ∈ (0, 1/4]
lemma elem_bounds_small_t {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    Real.exp (2 * t) - 1 ≤ 3 * t ∧
    Real.cosh t ≤ 2 ∧
    Real.cosh t - 1 ≤ t ^ 2 ∧
    t ≤ Real.sinh t := by
  have h1 : Real.exp (2 * t) - 1 ≤ 3 * t := by
    have h2t : 2 * t ≤ 1 / 2 := by linarith
    have hquad := Real.exp_bound (x := 2 * t) (n := 2) (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
    -- Simpler: exp(2t) ≤ 1 / (1 - 2t) = 1 + 2t/(1 - 2t) ≤ 1 + 4t... wait 4t vs 3t:
    -- exp(2t) = 1 / exp(-2t) and exp(-2t) ≥ 1 - 2t + (2t)^2/2 - (2t)^3/6?
    -- Even easier: exp(u) ≤ 1 + u + u^2 for u ∈ [0, 1] (since (1 + u + u^2) - exp(u) has deriv 1 + 2u - exp(u), etc., or Real.add_one_le_exp)!
    -- Actually Real.exp_bound with n = 3 gives |exp(x) - (1 + x + x^2/2)| ≤ |x|^3 * ((3+1)/(3! * 3)) = (4/18) |x|^3!
    have hb := Real.exp_bound (x := 2 * t) (n := 3) (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    rw [abs_of_pos (by linarith : 0 < 2 * t), abs_le] at hb
    have hnum : (2 * t) ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * 3)) = (16 / 9 : ℝ) * t ^ 3 := by
      norm_num [Nat.factorial]; ring
    rw [hnum] at hb
    nlinarith [sq_nonneg t]
  have h4 : t ≤ Real.sinh t := by
    have hpos := Real.add_one_le_exp t
    have hneg := Real.add_one_le_exp (-t)
    -- Even better: sinh t = (exp t - exp (-t))/2; use exp t ≥ 1 + t + t^2/2 and exp(-t) ≤ 1 - t + t^2/2?
    -- Actually exp(t) - exp(-t) - 2t has deriv exp(t) + exp(-t) - 2 = (exp(t/2) - exp(-t/2))^2 ≥ 0!
    have hmono : MonotoneOn (fun s => Real.sinh s - s) (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact (Real.continuous_sinh.sub continuous_id).continuousOn
      · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn).mono interior_subset
      · intro s _
        have hd : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)
        rw [hd.deriv]
        have : 1 ≤ Real.cosh s := Real.one_le_cosh s
        linarith
    have hle := hmono (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0.le
    simp only [Real.sinh_zero, sub_zero] at hle
    linarith
  have h3 : Real.cosh t - 1 ≤ t ^ 2 := by
    have hb1 := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_pos ht0]; linarith) (by norm_num)
    have hb2 := Real.exp_bound (x := -t) (n := 3) (by rw [abs_neg, abs_of_pos ht0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb1 hb2
    rw [abs_of_pos ht0, abs_le] at hb1
    rw [abs_neg, abs_of_pos ht0, abs_le] at hb2
    have hnum : t ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * 3)) = (2 / 9 : ℝ) * t ^ 3 := by
      norm_num [Nat.factorial]; ring
    rw [hnum] at hb1 hb2
    rw [Real.cosh_eq]
    nlinarith [sq_nonneg t]
  have h2 : Real.cosh t ≤ 2 := by nlinarith
  exact ⟨h1, h2, h3, h4⟩

lemma hasDerivAt_cexp_const_mul (c : ℂ) (α : ℝ) :
    HasDerivAt (fun β : ℝ => Complex.exp (c * (β : ℂ))) (c * Complex.exp (c * (α : ℂ))) α := by
  have h0 : HasDerivAt (fun β : ℝ => (β : ℂ)) (1 : ℂ) α := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun β : ℝ => c * (β : ℂ)) c α := by
    have h := h0.const_mul c
    have hval : c * (1 : ℂ) = c := mul_one c
    rw [hval] at h; exact h
  have h2 := h1.cexp
  have hval : Complex.exp (c * (α : ℂ)) * c = c * Complex.exp (c * (α : ℂ)) := mul_comm _ _
  rw [hval] at h2; exact h2

lemma hasDerivAt_ofReal_pow_C (n : ℕ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ n) ((n : ℂ) * (r : ℂ) ^ (n - 1)) r := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
  have h := h0.pow n
  have hval : ((n : ℕ) : ℂ) * (r : ℂ) ^ (n - 1) * (1 : ℂ) = (n : ℂ) * (r : ℂ) ^ (n - 1) := mul_one _
  rw [hval] at h; exact h

private lemma step3_green_identities {R : ℝ} (h1R : 1 < R) {f' : R2 → R2}
    (hf' : ContDiffOn ℝ Cinf f' (ball (0 : R2) R)) :
    let g : R2 → ℂ := fun p => fC f' p - toC_clm p
    let gz : R2 → ℂ := fun p => fz f' p - 1
    let gzb : R2 → ℂ := fun p => fzbar f' p
    let h : ℝ → ℝ := fun α => (Complex.exp (-Complex.I * α) * g (polarPt 1 α)).re
    (∫ α in (0 : ℝ)..(2 * Real.pi), h α) =
      2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re ∧
    2 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)) -
        2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ) := by
  intro g gz gzb h
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hg_sm : ContDiffOn ℝ Cinf g (ball (0 : R2) R) :=
    (toC_clm.contDiff.comp_contDiffOn hf').sub toC_clm.contDiff.contDiffOn
  have hg_dx : ∀ p ∈ ball (0 : R2) R, dx g p = dx (fC f') p - 1 := by
    intro p hp
    have hd1 : DifferentiableAt ℝ (fC f') p :=
      (toC_clm.contDiff.comp_contDiffOn hf').contDiffAt (isOpen_ball.mem_nhds hp) |>.differentiableAt (by simp [Cinf])
    have hfd : HasFDerivAt g (fderiv ℝ (fC f') p - toC_clm) p :=
      hd1.hasFDerivAt.sub toC_clm.hasFDerivAt
    rw [dx, hfd.fderiv]
    have h1 : toC_clm vx = 1 := by apply Complex.ext <;> simp [vx]
    simp [dx, h1]
  have hg_dy : ∀ p ∈ ball (0 : R2) R, dy g p = dy (fC f') p - Complex.I := by
    intro p hp
    have hd1 : DifferentiableAt ℝ (fC f') p :=
      (toC_clm.contDiff.comp_contDiffOn hf').contDiffAt (isOpen_ball.mem_nhds hp) |>.differentiableAt (by simp [Cinf])
    have hfd : HasFDerivAt g (fderiv ℝ (fC f') p - toC_clm) p :=
      hd1.hasFDerivAt.sub toC_clm.hasFDerivAt
    rw [dy, hfd.fderiv]
    have h1 : toC_clm vy = Complex.I := by apply Complex.ext <;> simp [vy]
    simp [dy, h1]
  let gr : ℝ → ℝ → ℂ := fun r α =>
    (Real.cos α : ℂ) * dx g (polarPt r α) + (Real.sin α : ℂ) * dy g (polarPt r α)
  let gα : ℝ → ℝ → ℂ := fun r α =>
    ((-r * Real.sin α : ℝ) : ℂ) * dx g (polarPt r α) + ((r * Real.cos α : ℝ) : ℂ) * dy g (polarPt r α)
  have hgr_deriv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun s => g (polarPt s α)) (gr r α) r := by
    intro r hr α
    have h := hasDerivAt_comp_polar_r hg_sm hr.1 (by linarith [hr.2]) (α := α)
    have hval : Real.cos α • dx g (polarPt r α) + Real.sin α • dy g (polarPt r α) = gr r α := by
      simp [gr, Complex.real_smul]
    rw [hval] at h; exact h
  have hgα_deriv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun β => g (polarPt r β)) (gα r α) α := by
    intro r hr α
    have h := hasDerivAt_comp_polar_α hg_sm hr.1 (by linarith [hr.2]) (α := α)
    have hval : (-r * Real.sin α) • dx g (polarPt r α) + (r * Real.cos α) • dy g (polarPt r α) = gα r α := by
      simp [gα, Complex.real_smul]
    rw [hval] at h; exact h
  have hgz_polar : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α,
      2 * (r : ℂ) * gz (polarPt r α) =
        (r : ℂ) * Complex.exp (-Complex.I * α) * gr r α -
          Complex.I * Complex.exp (-Complex.I * α) * gα r α := by
    intro r hr α
    have hmem : polarPt r α ∈ ball (0 : R2) R := polarPt_mem_ball hr.1 (by linarith [hr.2])
    have hexp : Complex.exp (-Complex.I * α) = (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
      have : -Complex.I * (α : ℂ) = (-α : ℝ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
    have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have h1 : (r : ℂ) * Complex.exp (-Complex.I * α) * gr r α -
        Complex.I * Complex.exp (-Complex.I * α) * gα r α =
        (r : ℂ) * (dx g (polarPt r α) - Complex.I * dy g (polarPt r α)) := by
      simp only [gr, gα, hexp, Complex.ofReal_mul, Complex.ofReal_neg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        (r : ℂ) * (dx g (polarPt r α) - Complex.I * dy g (polarPt r α)) * hcs +
        (r : ℂ) * (-(Real.sin α : ℂ) ^ 2 * dx g (polarPt r α) +
          (Real.cos α : ℂ) * (Real.sin α : ℂ) * dy g (polarPt r α)) * hI2
    rw [h1, hg_dx _ hmem, hg_dy _ hmem]
    simp only [gz, fz]
    linear_combination -(r : ℂ) * Complex.I_sq
  have hgzb_polar : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α,
      2 * (r : ℂ) * gzb (polarPt r α) =
        (r : ℂ) * Complex.exp (Complex.I * α) * gr r α +
          Complex.I * Complex.exp (Complex.I * α) * gα r α := by
    intro r hr α
    have hmem : polarPt r α ∈ ball (0 : R2) R := polarPt_mem_ball hr.1 (by linarith [hr.2])
    have hexp : Complex.exp (Complex.I * α) = (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
    have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have h1 : (r : ℂ) * Complex.exp (Complex.I * α) * gr r α +
        Complex.I * Complex.exp (Complex.I * α) * gα r α =
        (r : ℂ) * (dx g (polarPt r α) + Complex.I * dy g (polarPt r α)) := by
      simp only [gr, gα, hexp, Complex.ofReal_mul, Complex.ofReal_neg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        (r : ℂ) * (dx g (polarPt r α) + Complex.I * dy g (polarPt r α)) * hcs +
        (r : ℂ) * (-(Real.sin α : ℂ) ^ 2 * dx g (polarPt r α) +
          (Real.cos α : ℂ) * (Real.sin α : ℂ) * dy g (polarPt r α)) * hI2
    rw [h1, hg_dx _ hmem, hg_dy _ hmem]
    simp only [gzb, fzbar]
    linear_combination (r : ℂ) * Complex.I_sq
  -- Continuity of g, gr, gα on [0,1] × [0, 2π]
  have hpol_cont : ContinuousOn (fun p : ℝ × ℝ => polarPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn
    unfold polarPt
    fun_prop
  have hpol_maps : MapsTo (fun p : ℝ × ℝ => polarPt p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : R2) R) :=
    fun p hp => polarPt_mem_ball hp.1.1 (by linarith [hp.1.2])
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g (polarPt p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hg_sm.continuousOn.comp hpol_cont hpol_maps
  have hdx_g_cont : ContinuousOn (fun p : ℝ × ℝ => dx g (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hg_sm)).continuousOn.comp
      hpol_cont hpol_maps
  have hdy_g_cont : ContinuousOn (fun p : ℝ × ℝ => dy g (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hg_sm)).continuousOn.comp
      hpol_cont hpol_maps
  have hgr_cont : ContinuousOn (fun p : ℝ × ℝ => gr p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => (Real.cos p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => (Real.sin p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn
    exact (hc1.mul hdx_g_cont).add (hc2.mul hdy_g_cont)
  have hgα_cont : ContinuousOn (fun p : ℝ × ℝ => gα p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => ((-p.1 * Real.sin p.2 : ℝ) : ℂ))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp ((continuous_fst.neg).mul (Real.continuous_sin.comp continuous_snd))).continuousOn
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => ((p.1 * Real.cos p.2 : ℝ) : ℂ))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).continuousOn
    exact (hc1.mul hdx_g_cont).add (hc2.mul hdy_g_cont)
  have hexp_n : ∀ k : ℤ, ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((k : ℂ) * Complex.I * p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := fun k =>
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
  have hexp_per : ∀ k : ℤ, Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    intro k
    have : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I k
  -- Identity (A): 2 ∫∫ r gz = ∫_0^{2π} e^{-iα} g(1, α)
  have hidA : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * α) * g (polarPt 1 α) := by
    let A : ℝ → ℝ → ℂ := fun r α => (r : ℂ) * Complex.exp (-Complex.I * α) * g (polarPt r α)
    let B : ℝ → ℝ → ℂ := fun r α => (-Complex.I) * Complex.exp (-Complex.I * α) * g (polarPt r α)
    let Ar : ℝ → ℝ → ℂ := fun r α =>
      Complex.exp (-Complex.I * α) * g (polarPt r α) + (r : ℂ) * Complex.exp (-Complex.I * α) * gr r α
    let Bα : ℝ → ℝ → ℂ := fun r α =>
      -Complex.exp (-Complex.I * α) * g (polarPt r α) + (-Complex.I) * Complex.exp (-Complex.I * α) * gα r α
    have hAr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => A s α) (Ar r α) r := by
      intro r hr α _
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.exp (-Complex.I * α)) (Complex.exp (-Complex.I * α)) r := by
        have h := h0.mul_const (Complex.exp (-Complex.I * α))
        have hval : (1 : ℂ) * Complex.exp (-Complex.I * α) = Complex.exp (-Complex.I * α) := one_mul _
        rw [hval] at h; exact h
      exact h1.mul (hgr_deriv r hr α)
    have hBα : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => B r β) (Bα r α) α := by
      intro r hr α _
      have h1 : HasDerivAt (fun β : ℝ => (-Complex.I) * Complex.exp (-Complex.I * β))
          (-Complex.exp (-Complex.I * α)) α := by
        have h := (hasDerivAt_cexp_const_mul (-Complex.I) α).const_mul (-Complex.I)
        have hval : (-Complex.I) * ((-Complex.I) * Complex.exp (-Complex.I * α)) =
            -Complex.exp (-Complex.I * α) := by
          linear_combination Complex.exp (-Complex.I * α) * Complex.I_sq
        rw [hval] at h; exact h
      exact h1.mul (hgα_deriv r hr α)
    have hBper : ∀ r ∈ Icc (0 : ℝ) 1, B r (2 * Real.pi) = B r 0 := by
      intro r _
      simp only [B, polarPt_two_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h1 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        simpa using hexp_per (-1)
      rw [h1]
    have hAr_c : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        simpa [neg_mul] using hexp_n (-1)
      exact (he'.mul hg_cont).add (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul he').mul hgr_cont)
    have hBα_c : ContinuousOn (fun p : ℝ × ℝ => Bα p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        simpa [neg_mul] using hexp_n (-1)
      exact ((he'.neg).mul hg_cont).add ((continuousOn_const.mul he').mul hgα_cont)
    have hftc := polar_green_ftc (by norm_num : (0 : ℝ) ≤ 1) hAr hBα hBper hAr_c hBα_c
    have hLHS : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α) := by
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      rw [hgz_polar r hr α]; simp only [Ar, Bα]; ring
    rw [← hLHS, hftc]
    simp [A]
  -- Identity (B): 2 ∫∫ r gzb = ∫_0^{2π} e^{iα} g(1, α)
  have hidB : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gzb (polarPt r α)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * α) * g (polarPt 1 α) := by
    let A : ℝ → ℝ → ℂ := fun r α => (r : ℂ) * Complex.exp (Complex.I * α) * g (polarPt r α)
    let B : ℝ → ℝ → ℂ := fun r α => Complex.I * Complex.exp (Complex.I * α) * g (polarPt r α)
    let Ar : ℝ → ℝ → ℂ := fun r α =>
      Complex.exp (Complex.I * α) * g (polarPt r α) + (r : ℂ) * Complex.exp (Complex.I * α) * gr r α
    let Bα : ℝ → ℝ → ℂ := fun r α =>
      -Complex.exp (Complex.I * α) * g (polarPt r α) + Complex.I * Complex.exp (Complex.I * α) * gα r α
    have hAr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => A s α) (Ar r α) r := by
      intro r hr α _
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.exp (Complex.I * α)) (Complex.exp (Complex.I * α)) r := by
        have h := h0.mul_const (Complex.exp (Complex.I * α))
        have hval : (1 : ℂ) * Complex.exp (Complex.I * α) = Complex.exp (Complex.I * α) := one_mul _
        rw [hval] at h; exact h
      exact h1.mul (hgr_deriv r hr α)
    have hBα : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => B r β) (Bα r α) α := by
      intro r hr α _
      have h1 : HasDerivAt (fun β : ℝ => Complex.I * Complex.exp (Complex.I * β))
          (-Complex.exp (Complex.I * α)) α := by
        have h := (hasDerivAt_cexp_const_mul Complex.I α).const_mul Complex.I
        have hval : Complex.I * (Complex.I * Complex.exp (Complex.I * α)) =
            -Complex.exp (Complex.I * α) := by
          linear_combination Complex.exp (Complex.I * α) * Complex.I_sq
        rw [hval] at h; exact h
      exact h1.mul (hgα_deriv r hr α)
    have hBper : ∀ r ∈ Icc (0 : ℝ) 1, B r (2 * Real.pi) = B r 0 := by
      intro r _
      simp only [B, polarPt_two_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        simpa using hexp_per 1
      rw [h1]
    have hAr_c : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 1
      exact (he'.mul hg_cont).add (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul he').mul hgr_cont)
    have hBα_c : ContinuousOn (fun p : ℝ × ℝ => Bα p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 1
      exact ((he'.neg).mul hg_cont).add ((continuousOn_const.mul he').mul hgα_cont)
    have hftc := polar_green_ftc (by norm_num : (0 : ℝ) ≤ 1) hAr hBα hBper hAr_c hBα_c
    have hLHS : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gzb (polarPt r α) := by
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      rw [hgzb_polar r hr α]; simp only [Ar, Bα]; ring
    rw [← hLHS, hftc]
    simp [A]
  -- Identity (C): 2 ∫∫ r^3 e^{2iα} star(gz) = ∫_0^{2π} e^{3iα} star(g(1, α))
  have hidC : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α))) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (3 * Complex.I * α) * star (g (polarPt 1 α)) := by
    let A : ℝ → ℝ → ℂ := fun r α => (r : ℂ) ^ 3 * Complex.exp (3 * Complex.I * α) * star (g (polarPt r α))
    let B : ℝ → ℝ → ℂ := fun r α => Complex.I * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) * star (g (polarPt r α))
    let Ar : ℝ → ℝ → ℂ := fun r α =>
      3 * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) * star (g (polarPt r α)) +
        (r : ℂ) ^ 3 * Complex.exp (3 * Complex.I * α) * star (gr r α)
    let Bα : ℝ → ℝ → ℂ := fun r α =>
      -3 * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) * star (g (polarPt r α)) +
        Complex.I * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) * star (gα r α)
    have hgr_star : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun s => star (g (polarPt s α))) (star (gr r α)) r := by
      intro r hr α
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hgr_deriv r hr α))
    have hgα_star : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun β => star (g (polarPt r β))) (star (gα r α)) α := by
      intro r hr α
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt α (hgα_deriv r hr α))
    have hAr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => A s α) (Ar r α) r := by
      intro r hr α _
      have hp : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3) (3 * (r : ℂ) ^ 2) r := by
        have h := hasDerivAt_ofReal_pow_C 3 r
        have hval : ((3 : ℕ) : ℂ) * (r : ℂ) ^ (3 - 1) = 3 * (r : ℂ) ^ 2 := by push_cast; ring
        rw [hval] at h; exact h
      exact (hp.mul_const (Complex.exp (3 * Complex.I * α))).mul (hgr_star r hr α)
    have hBα : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => B r β) (Bα r α) α := by
      intro r hr α _
      have h1 : HasDerivAt (fun β : ℝ => Complex.I * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * β))
          (-3 * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α)) α := by
        have h := (hasDerivAt_cexp_const_mul (3 * Complex.I) α).const_mul (Complex.I * (r : ℂ) ^ 2)
        have hval : (Complex.I * (r : ℂ) ^ 2) * ((3 * Complex.I) * Complex.exp (3 * Complex.I * α)) =
            -3 * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) := by
          linear_combination 3 * (r : ℂ) ^ 2 * Complex.exp (3 * Complex.I * α) * Complex.I_sq
        rw [hval] at h; exact h
      exact h1.mul (hgα_star r hr α)
    have hBper : ∀ r ∈ Icc (0 : ℝ) 1, B r (2 * Real.pi) = B r 0 := by
      intro r _
      simp only [B, polarPt_two_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h1 : Complex.exp (3 * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        simpa using hexp_per 3
      rw [h1]
    have hAr_c : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (3 * Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 3
      have hr_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      have hgs := Complex.conjCLE.continuous.comp_continuousOn hg_cont
      have hgrs := Complex.conjCLE.continuous.comp_continuousOn hgr_cont
      exact (((continuousOn_const.mul (hr_c.pow 2)).mul he').mul hgs).add (((hr_c.pow 3).mul he').mul hgrs)
    have hBα_c : ContinuousOn (fun p : ℝ × ℝ => Bα p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (3 * Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 3
      have hr_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      have hgs := Complex.conjCLE.continuous.comp_continuousOn hg_cont
      have hgαs := Complex.conjCLE.continuous.comp_continuousOn hgα_cont
      exact (((continuousOn_const.mul (hr_c.pow 2)).mul he').mul hgs).add
        (((continuousOn_const.mul (hr_c.pow 2)).mul he').mul hgαs)
    have hftc := polar_green_ftc (by norm_num : (0 : ℝ) ≤ 1) hAr hBα hBper hAr_c hBα_c
    have hLHS : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α)) := by
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      have hst := congrArg star (hgz_polar r hr α)
      have hst_exp : star (Complex.exp (-Complex.I * (α : ℂ))) = Complex.exp (Complex.I * (α : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      have hst_2 : star (2 : ℂ) = 2 := by simp
      have hst_r : star (r : ℂ) = (r : ℂ) := by simp
      have hst_I : star Complex.I = -Complex.I := by simp
      simp only [star_mul', star_sub, hst_2, hst_r, hst_I, hst_exp] at hst
      have he3 : Complex.exp (3 * Complex.I * (α : ℂ)) =
          Complex.exp (2 * Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Ar r α + Bα r α
          = (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * α) *
              ((r : ℂ) * Complex.exp (Complex.I * α) * star (gr r α) +
                Complex.I * Complex.exp (Complex.I * α) * star (gα r α)) := by
            simp only [Ar, Bα, he3]; ring
        _ = (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * α) * (2 * (r : ℂ) * star (gz (polarPt r α))) := by
            have hst' : (r : ℂ) * Complex.exp (Complex.I * α) * star (gr r α) +
                Complex.I * Complex.exp (Complex.I * α) * star (gα r α) =
                2 * (r : ℂ) * star (gz (polarPt r α)) := by
              linear_combination -hst
            rw [hst']
        _ = 2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α)) := by ring
    rw [← hLHS, hftc]
    simp [A]
  -- Identity (D): ∫∫ (2(1-2r^2) r gzb + 2 r^3 e^{2iα} gz) = 0
  have hidD : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (2 * (1 - 2 * (r : ℂ) ^ 2) * (r : ℂ) * gzb (polarPt r α) +
          2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * gz (polarPt r α))) = 0 := by
    let A : ℝ → ℝ → ℂ := fun r α => ((r : ℂ) - (r : ℂ) ^ 3) * Complex.exp (Complex.I * α) * g (polarPt r α)
    let B : ℝ → ℝ → ℂ := fun r α => Complex.I * (1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) * g (polarPt r α)
    let Ar : ℝ → ℝ → ℂ := fun r α =>
      (1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) * g (polarPt r α) +
        ((r : ℂ) - (r : ℂ) ^ 3) * Complex.exp (Complex.I * α) * gr r α
    let Bα : ℝ → ℝ → ℂ := fun r α =>
      -(1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) * g (polarPt r α) +
        Complex.I * (1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) * gα r α
    have hAr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => A s α) (Ar r α) r := by
      intro r hr α _
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have hp3 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3) (3 * (r : ℂ) ^ 2) r := by
        have h := hasDerivAt_ofReal_pow_C 3 r
        have hval : ((3 : ℕ) : ℂ) * (r : ℂ) ^ (3 - 1) = 3 * (r : ℂ) ^ 2 := by push_cast; ring
        rw [hval] at h; exact h
      exact ((h0.sub hp3).mul_const (Complex.exp (Complex.I * α))).mul (hgr_deriv r hr α)
    have hBα : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => B r β) (Bα r α) α := by
      intro r hr α _
      have h1 : HasDerivAt (fun β : ℝ => Complex.I * (1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * β))
          (-(1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α)) α := by
        have h := (hasDerivAt_cexp_const_mul Complex.I α).const_mul (Complex.I * (1 - 3 * (r : ℂ) ^ 2))
        have hval : (Complex.I * (1 - 3 * (r : ℂ) ^ 2)) * (Complex.I * Complex.exp (Complex.I * α)) =
            -(1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) := by
          linear_combination (1 - 3 * (r : ℂ) ^ 2) * Complex.exp (Complex.I * α) * Complex.I_sq
        rw [hval] at h; exact h
      exact h1.mul (hgα_deriv r hr α)
    have hBper : ∀ r ∈ Icc (0 : ℝ) 1, B r (2 * Real.pi) = B r 0 := by
      intro r _
      simp only [B, polarPt_two_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        simpa using hexp_per 1
      rw [h1]
    have hAr_c : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 1
      have hr_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      exact (((continuousOn_const.sub (continuousOn_const.mul (hr_c.pow 2))).mul he').mul hg_cont).add
        (((hr_c.sub (hr_c.pow 3)).mul he').mul hgr_cont)
    have hBα_c : ContinuousOn (fun p : ℝ × ℝ => Bα p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have he' : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (Complex.I * p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by simpa using hexp_n 1
      have hr_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      have h13 : ContinuousOn (fun p : ℝ × ℝ => (1 : ℂ) - 3 * (p.1 : ℂ) ^ 2)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        continuousOn_const.sub (continuousOn_const.mul (hr_c.pow 2))
      exact (((h13.neg).mul he').mul hg_cont).add (((continuousOn_const.mul h13).mul he').mul hgα_cont)
    have hftc := polar_green_ftc (by norm_num : (0 : ℝ) ≤ 1) hAr hBα hBper hAr_c hBα_c
    have hLHS : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (Ar r α + Bα r α)) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (2 * (1 - 2 * (r : ℂ) ^ 2) * (r : ℂ) * gzb (polarPt r α) +
            2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * gz (polarPt r α)) := by
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      have he2 : Complex.exp (2 * Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hzb := hgzb_polar r hr α
      have hz := hgz_polar r hr α
      calc Ar r α + Bα r α
          = (1 - 2 * (r : ℂ) ^ 2) * ((r : ℂ) * Complex.exp (Complex.I * α) * gr r α +
              Complex.I * Complex.exp (Complex.I * α) * gα r α) +
            (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * α) *
              ((r : ℂ) * Complex.exp (-Complex.I * α) * gr r α -
                Complex.I * Complex.exp (-Complex.I * α) * gα r α) := by
            simp only [Ar, Bα]
            linear_combination ((r : ℂ) ^ 3 * gr r α - Complex.I * (r : ℂ) ^ 2 * gα r α) * (he2.symm)
        _ = (1 - 2 * (r : ℂ) ^ 2) * (2 * (r : ℂ) * gzb (polarPt r α)) +
            (r : ℂ) ^ 2 * Complex.exp (2 * Complex.I * α) * (2 * (r : ℂ) * gz (polarPt r α)) := by
            rw [← hzb, ← hz]
        _ = _ := by ring
    rw [← hLHS, hftc]
    simp [A]
  have hgz_cont : ContinuousOn (fun p : ℝ × ℝ => gz (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => fz f' (polarPt p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have hfz_sm : ContDiffOn ℝ Cinf (fz f') (ball (0 : R2) R) := by
        have hfC := toC_clm.contDiff.comp_contDiffOn hf'
        have hfd := contDiffOn_fderiv_ball hfC
        exact contDiffOn_const.mul
          (((ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn hfd).sub
            (contDiffOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn hfd)))
      exact hfz_sm.continuousOn.comp hpol_cont hpol_maps
    exact h1.sub continuousOn_const
  have hgzb_cont : ContinuousOn (fun p : ℝ × ℝ => gzb (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hfzb_sm : ContDiffOn ℝ Cinf (fzbar f') (ball (0 : R2) R) := by
      have hfC := toC_clm.contDiff.comp_contDiffOn hf'
      have hfd := contDiffOn_fderiv_ball hfC
      exact contDiffOn_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn hfd).add
          (contDiffOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn hfd)))
    exact hfzb_sm.continuousOn.comp hpol_cont hpol_maps
  -- Identity 1 (real part of hidA): ∫_0^{2π} h(α) = 2 ∫∫ r Re(gz)
  have hid1 : (∫ α in (0 : ℝ)..(2 * Real.pi), h α) =
      2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re := by
    have hre := congrArg Complex.re hidA
    have hR1 : (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * α) * g (polarPt 1 α)).re =
        ∫ α in (0 : ℝ)..(2 * Real.pi), h α := by
      have hc : ContinuousOn (fun α : ℝ => Complex.exp (-Complex.I * (α : ℂ)) * g (polarPt 1 α)) (Icc 0 (2 * Real.pi)) := by
        have h1 : ContinuousOn (fun α : ℝ => Complex.exp (-Complex.I * (α : ℂ))) (Icc 0 (2 * Real.pi)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        have h2 : ContinuousOn (fun α : ℝ => g (polarPt 1 α)) (Icc 0 (2 * Real.pi)) :=
          continuousOn_slice_snd hg_cont (right_mem_Icc.mpr zero_le_one)
        exact h1.mul h2
      simpa [h] using (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc h2pi)).symm
    have hL1 : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α)).re =
        2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re := by
      have h_int_r : ∀ r ∈ Icc (0 : ℝ) 1,
          (∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α)).re =
            2 * ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re := by
        intro r hr
        have hc : ContinuousOn (fun α : ℝ => 2 * (r : ℂ) * gz (polarPt r α)) (Icc 0 (2 * Real.pi)) :=
          continuousOn_const.mul (continuousOn_slice_snd hgz_cont hr)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc h2pi)]
        have hpt : (fun α : ℝ => Complex.reCLM (2 * (r : ℂ) * gz (polarPt r α))) =
            fun α => 2 * (r * (gz (polarPt r α)).re) := by
          ext α; simp [mul_assoc]
        rw [hpt, intervalIntegral.integral_const_mul]
      have h_outer_c : ContinuousOn (fun r : ℝ => ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α)) (Icc 0 1) := by
        have hbig : ContinuousOn (fun p : ℝ × ℝ => 2 * (p.1 : ℂ) * gz (polarPt p.1 p.2))
            (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
          (continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul hgz_cont
        exact continuousOn_intervalIntegral_prod h2pi hbig
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (h_outer_c.intervalIntegrable_of_Icc zero_le_one)]
      have hcongr : (∫ r in (0 : ℝ)..1, Complex.reCLM (∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gz (polarPt r α))) =
          ∫ r in (0 : ℝ)..1, 2 * ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re := by
        apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
        exact h_int_r r hr
      rw [hcongr, intervalIntegral.integral_const_mul]
    linarith
  -- Identity 2: 2 ∫∫ (1-r^2) r gzb = ∫ e^{2iα} h α - 2 ∫∫ r^3 e^{2iα} Re(gz)
  have hid2 : 2 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)) -
        2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ) := by
    have h2h : ∀ α : ℝ, 2 * (Complex.exp (2 * Complex.I * α) * (h α : ℂ)) =
        Complex.exp (Complex.I * α) * g (polarPt 1 α) + Complex.exp (3 * Complex.I * α) * star (g (polarPt 1 α)) := by
      intro α
      have hre : 2 * ((h α : ℝ) : ℂ) =
          Complex.exp (-Complex.I * α) * g (polarPt 1 α) +
            star (Complex.exp (-Complex.I * α) * g (polarPt 1 α)) := by
        simp only [h, Complex.star_def, Complex.add_conj]
        push_cast; ring
      have hst_exp : star (Complex.exp (-Complex.I * (α : ℂ))) = Complex.exp (Complex.I * (α : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      have he1 : Complex.exp (2 * Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have he3 : Complex.exp (2 * Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) =
          Complex.exp (3 * Complex.I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      calc 2 * (Complex.exp (2 * Complex.I * α) * (h α : ℂ))
          = Complex.exp (2 * Complex.I * α) * (2 * ((h α : ℝ) : ℂ)) := by ring
        _ = Complex.exp (2 * Complex.I * α) *
              (Complex.exp (-Complex.I * α) * g (polarPt 1 α) +
                Complex.exp (Complex.I * α) * star (g (polarPt 1 α))) := by
            rw [hre, star_mul', hst_exp]
        _ = _ := by
            rw [mul_add, ← mul_assoc, he1, ← mul_assoc, he3]
    have h_int_h : 2 * (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)) =
        (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * α) * g (polarPt 1 α)) +
          ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (3 * Complex.I * α) * star (g (polarPt 1 α)) := by
      have hc1 : ContinuousOn (fun α : ℝ => Complex.exp (Complex.I * α) * g (polarPt 1 α)) (Icc 0 (2 * Real.pi)) :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
          (continuousOn_slice_snd hg_cont (right_mem_Icc.mpr zero_le_one))
      have hc2 : ContinuousOn (fun α : ℝ => Complex.exp (3 * Complex.I * α) * star (g (polarPt 1 α))) (Icc 0 (2 * Real.pi)) :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
          (Complex.conjCLE.continuous.comp_continuousOn
            (continuousOn_slice_snd hg_cont (right_mem_Icc.mpr zero_le_one)))
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc h2pi)
        (hc2.intervalIntegrable_of_Icc h2pi)]
      apply intervalIntegral.integral_congr; intro α _; exact h2h α
    have hcomb : ∀ (G1 G2 : ℝ × ℝ → ℂ),
        ContinuousOn G1 (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
        ContinuousOn G2 (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), G1 (r, α)) +
          (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), G2 (r, α)) =
          ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (G1 (r, α) + G2 (r, α)) := by
      intro G1 G2 h1 h2
      have ho1 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), G1 (r, α)) volume 0 1 :=
        (continuousOn_intervalIntegral_prod h2pi h1).intervalIntegrable_of_Icc zero_le_one
      have ho2 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), G2 (r, α)) volume 0 1 :=
        (continuousOn_intervalIntegral_prod h2pi h2).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_add ho1 ho2]
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
      have hi1 : IntervalIntegrable (fun α => G1 (r, α)) volume 0 (2 * Real.pi) :=
        (continuousOn_slice_snd h1 hr).intervalIntegrable_of_Icc h2pi
      have hi2 : IntervalIntegrable (fun α => G2 (r, α)) volume 0 (2 * Real.pi) :=
        (continuousOn_slice_snd h2 hr).intervalIntegrable_of_Icc h2pi
      exact (intervalIntegral.integral_add hi1 hi2).symm
    have hr_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have he2_c : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (2 * Complex.I * p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := by
      simpa using hexp_n 2
    have hI_gzb : ContinuousOn (fun p : ℝ × ℝ => 2 * (p.1 : ℂ) * gzb (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (continuousOn_const.mul hr_c).mul hgzb_cont
    have hI_stgz : ContinuousOn (fun p : ℝ × ℝ => 2 * (p.1 : ℂ) ^ 3 * Complex.exp (2 * Complex.I * p.2) * star (gz (polarPt p.1 p.2)))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((continuousOn_const.mul (hr_c.pow 3)).mul he2_c).mul (Complex.conjCLE.continuous.comp_continuousOn hgz_cont)
    have hI_D : ContinuousOn (fun p : ℝ × ℝ =>
        2 * (1 - 2 * (p.1 : ℂ) ^ 2) * (p.1 : ℂ) * gzb (polarPt p.1 p.2) +
          2 * (p.1 : ℂ) ^ 3 * Complex.exp (2 * Complex.I * p.2) * gz (polarPt p.1 p.2))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (hr_c.pow 2)))).mul hr_c).mul hgzb_cont).add
        (((continuousOn_const.mul (hr_c.pow 3)).mul he2_c).mul hgz_cont)
    have hI_regz : ContinuousOn (fun p : ℝ × ℝ =>
        4 * (p.1 : ℂ) ^ 3 * Complex.exp (2 * Complex.I * p.2) * ((gz (polarPt p.1 p.2)).re : ℂ))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((continuousOn_const.mul (hr_c.pow 3)).mul he2_c).mul
        ((Complex.ofRealCLM.comp Complex.reCLM).continuous.comp_continuousOn hgz_cont)
    have hsum1 : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), 2 * (r : ℂ) * gzb (polarPt r α)) +
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α))) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (2 * (r : ℂ) * gzb (polarPt r α) +
            2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α))) :=
      hcomb _ _ hI_gzb hI_stgz
    have hI_12 : ContinuousOn (fun p : ℝ × ℝ =>
        2 * (p.1 : ℂ) * gzb (polarPt p.1 p.2) +
          2 * (p.1 : ℂ) ^ 3 * Complex.exp (2 * Complex.I * p.2) * star (gz (polarPt p.1 p.2)))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      hI_gzb.add hI_stgz
    have hsum2 := hcomb _ _ hI_12 hI_D
    have hRHS_eq : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((2 * (r : ℂ) * gzb (polarPt r α) + 2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α))) +
          (2 * (1 - 2 * (r : ℂ) ^ 2) * (r : ℂ) * gzb (polarPt r α) +
            2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * gz (polarPt r α)))) =
        4 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)) +
        4 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)) := by
      have hI_1mr2 : ContinuousOn (fun p : ℝ × ℝ => 4 * ((1 - p.1 ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) * gzb (polarPt p.1 p.2))
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn).mul hr_c).mul hgzb_cont
      have hsplit := hcomb _ _ hI_1mr2 hI_regz
      have hpt : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((2 * (r : ℂ) * gzb (polarPt r α) + 2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * star (gz (polarPt r α))) +
            (2 * (1 - 2 * (r : ℂ) ^ 2) * (r : ℂ) * gzb (polarPt r α) +
              2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * gz (polarPt r α)))) =
          ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
            (4 * ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α) +
              4 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)) := by
        apply intervalIntegral.integral_congr; intro r _; apply intervalIntegral.integral_congr; intro α _
        have hre2 : gz (polarPt r α) + star (gz (polarPt r α)) = 2 * ((gz (polarPt r α)).re : ℂ) := by
          simp [Complex.star_def, Complex.add_conj]
        push_cast
        linear_combination 2 * (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * hre2
      rw [hpt, ← hsplit]
      congr 1
      · simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      · simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    have hchain : 2 * (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)) =
        4 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)) +
        4 * (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)) := by
      rw [h_int_h, ← hidB, ← hidC, hsum1]
      have := hsum2
      rw [hidD, add_zero] at this
      rw [this, hRHS_eq]
    linear_combination (1 / 2 : ℂ) * hchain.symm
  exact ⟨hid1, hid2⟩

private lemma step3_psi_integrals {R t : ℝ} (h1R : 1 < R) (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    {ψ : R2 → ℝ} (hψ : ContDiffOn ℝ Cinf ψ (ball (0 : R2) R))
    (hψ_bd : ∀ p ∈ ball (0 : R2) 1, |ψ p| ≤ (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖))) :
    (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|) ≤
      (9 / 2 : ℝ) * Real.sqrt 2 * Real.pi * t ∧
    (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) ≤
      63 * Real.pi * t ^ 2 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have ⟨he2t_le, _, _, _⟩ := elem_bounds_small_t ht0 ht1
  have hpol_cont : ContinuousOn (fun p : ℝ × ℝ => polarPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn; unfold polarPt; fun_prop
  have hpol_maps : MapsTo (fun p : ℝ × ℝ => polarPt p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : R2) R) :=
    fun p hp => polarPt_mem_ball hp.1.1 (by linarith [hp.1.2])
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ => ψ (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hψ.continuousOn.comp hpol_cont hpol_maps
  have hint_abs_ψ : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|) ≤
      (9 / 2 : ℝ) * Real.sqrt 2 * Real.pi * t := by
    have hcontF : ContinuousOn (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|) (Icc 0 1) := by
      have hbig : ContinuousOn (fun p : ℝ × ℝ => p.1 * |ψ (polarPt p.1 p.2)|) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
        continuous_fst.continuousOn.mul (continuous_abs.comp_continuousOn hψ_cont)
      exact continuousOn_intervalIntegral_prod h2pi hbig
    refine integral_0_1_le_of_prefix_le hcontF fun δ hδ0 hδ1 => ?_
    have hpt : ∀ r ∈ Icc (0 : ℝ) (1 - δ),
        (∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|) ≤
          (6 * Real.sqrt 2 * Real.pi * t) * (r * Real.log (1 / (1 - r))) := by
      intro r hr
      have hr1 : r < 1 := by linarith [hr.2]
      have h1 : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
          r * |ψ (polarPt r α)| ≤ (3 * t * Real.sqrt 2) * (r * Real.log (1 / (1 - r))) := by
        intro α _
        have hmem : polarPt r α ∈ ball (0 : R2) 1 := polarPt_mem_ball hr.1 hr1
        have hbd := hψ_bd (polarPt r α) hmem
        rw [norm_polarPt, abs_of_nonneg hr.1] at hbd
        have hlog0 : 0 ≤ Real.log (1 / (1 - r)) :=
          Real.log_nonneg (one_le_div (by linarith) |>.mpr (by linarith [hr.1]))
        have h3 : (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - r)) ≤
            3 * t * Real.sqrt 2 * Real.log (1 / (1 - r)) := by
          gcongr
        calc r * |ψ (polarPt r α)| ≤ r * (3 * t * Real.sqrt 2 * Real.log (1 / (1 - r))) :=
              mul_le_mul_of_nonneg_left (hbd.trans h3) hr.1
          _ = (3 * t * Real.sqrt 2) * (r * Real.log (1 / (1 - r))) := by ring
      have hc_α : ContinuousOn (fun α => r * |ψ (polarPt r α)|) (Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul (continuous_abs.comp_continuousOn
          (hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun α hα => ⟨⟨hr.1, hr1.le⟩, hα⟩)))
      calc (∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|)
          ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (3 * t * Real.sqrt 2) * (r * Real.log (1 / (1 - r))) :=
            intervalIntegral.integral_mono_on h2pi (hc_α.intervalIntegrable_of_Icc h2pi)
              intervalIntegrable_const h1
        _ = (6 * Real.sqrt 2 * Real.pi * t) * (r * Real.log (1 / (1 - r))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlog_c : ContinuousOn (fun r => r * Real.log (1 / (1 - r))) (Icc 0 (1 - δ)) :=
      continuousOn_id.mul (ContinuousOn.log
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun r hr => by linarith [hr.2]))
        (fun r hr => ne_of_gt (div_pos one_pos (by linarith [hr.2]))))
    calc (∫ r in (0 : ℝ)..(1 - δ), ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)|)
        ≤ ∫ r in (0 : ℝ)..(1 - δ), (6 * Real.sqrt 2 * Real.pi * t) * (r * Real.log (1 / (1 - r))) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hcontF.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
            ((continuousOn_const.mul hlog_c).intervalIntegrable_of_Icc (by linarith)) hpt
      _ = (6 * Real.sqrt 2 * Real.pi * t) * ∫ r in (0 : ℝ)..(1 - δ), r * Real.log (1 / (1 - r)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (6 * Real.sqrt 2 * Real.pi * t) * (3 / 4) :=
          mul_le_mul_of_nonneg_left (integral_r_log_le hδ0 (by linarith)) (by positivity)
      _ = (9 / 2 : ℝ) * Real.sqrt 2 * Real.pi * t := by ring
  have hint_sq_ψ : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) ≤
      63 * Real.pi * t ^ 2 := by
    have hcontF : ContinuousOn (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) (Icc 0 1) := by
      have hbig : ContinuousOn (fun p : ℝ × ℝ => p.1 * ψ (polarPt p.1 p.2) ^ 2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
        continuous_fst.continuousOn.mul (hψ_cont.pow 2)
      exact continuousOn_intervalIntegral_prod h2pi hbig
    refine integral_0_1_le_of_prefix_le hcontF fun δ hδ0 hδ1 => ?_
    have hpt : ∀ r ∈ Icc (0 : ℝ) (1 - δ),
        (∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) ≤
          (36 * Real.pi * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) := by
      intro r hr
      have hr1 : r < 1 := by linarith [hr.2]
      have h1 : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
          r * ψ (polarPt r α) ^ 2 ≤ (18 * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) := by
        intro α _
        have hmem : polarPt r α ∈ ball (0 : R2) 1 := polarPt_mem_ball hr.1 hr1
        have hbd := hψ_bd (polarPt r α) hmem
        rw [norm_polarPt, abs_of_nonneg hr.1] at hbd
        have hlog0 : 0 ≤ Real.log (1 / (1 - r)) :=
          Real.log_nonneg (one_le_div (by linarith) |>.mpr (by linarith [hr.1]))
        have h3 : |ψ (polarPt r α)| ≤ 3 * t * Real.sqrt 2 * Real.log (1 / (1 - r)) := by
          calc |ψ (polarPt r α)| ≤ (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - r)) := hbd
            _ ≤ 3 * t * Real.sqrt 2 * Real.log (1 / (1 - r)) := by gcongr
        have hsq : ψ (polarPt r α) ^ 2 ≤ 18 * t ^ 2 * (Real.log (1 / (1 - r))) ^ 2 := by
          have hsq' : |ψ (polarPt r α)| ^ 2 ≤ (3 * t * Real.sqrt 2 * Real.log (1 / (1 - r))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs] at hsq'
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          calc ψ (polarPt r α) ^ 2 ≤ (3 * t * Real.sqrt 2 * Real.log (1 / (1 - r))) ^ 2 := hsq'
            _ = 9 * t ^ 2 * (Real.sqrt 2 ^ 2) * (Real.log (1 / (1 - r))) ^ 2 := by ring
            _ = 18 * t ^ 2 * (Real.log (1 / (1 - r))) ^ 2 := by rw [hsq2]; ring
        calc r * ψ (polarPt r α) ^ 2 ≤ r * (18 * t ^ 2 * (Real.log (1 / (1 - r))) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hr.1
          _ = (18 * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) := by ring
      have hc_α : ContinuousOn (fun α => r * ψ (polarPt r α) ^ 2) (Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul ((hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun α hα => ⟨⟨hr.1, hr1.le⟩, hα⟩)).pow 2)
      calc (∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2)
          ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (18 * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) :=
            intervalIntegral.integral_mono_on h2pi (hc_α.intervalIntegrable_of_Icc h2pi)
              intervalIntegrable_const h1
        _ = (36 * Real.pi * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlog2_c : ContinuousOn (fun r => r * (Real.log (1 / (1 - r))) ^ 2) (Icc 0 (1 - δ)) :=
      continuousOn_id.mul ((ContinuousOn.log
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun r hr => by dsimp; linarith [hr.2]))
        (fun r hr => ne_of_gt (div_pos one_pos (by dsimp; linarith [hr.2])))).pow 2)
    calc (∫ r in (0 : ℝ)..(1 - δ), ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2)
        ≤ ∫ r in (0 : ℝ)..(1 - δ), (36 * Real.pi * t ^ 2) * (r * (Real.log (1 / (1 - r))) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hcontF.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
            ((continuousOn_const.mul hlog2_c).intervalIntegrable_of_Icc (by linarith)) hpt
      _ = (36 * Real.pi * t ^ 2) * ∫ r in (0 : ℝ)..(1 - δ), r * (Real.log (1 / (1 - r))) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (36 * Real.pi * t ^ 2) * (7 / 4) :=
          mul_le_mul_of_nonneg_left (integral_r_log_sq_le hδ0 (by linarith)) (by positivity)
      _ = 63 * Real.pi * t ^ 2 := by ring
  exact ⟨hint_abs_ψ, hint_sq_ψ⟩

lemma step3_finite_t_moment_bound {R t : ℝ} (h1R : 1 < R) (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    {f' : R2 → R2} {ψ θ : R2 → ℝ}
    (hf' : ContDiffOn ℝ Cinf f' (ball (0 : R2) R))
    (hmap : Set.MapsTo f' closedDisk closedDisk)
    (hψ : ContDiffOn ℝ Cinf ψ (ball (0 : R2) R))
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hfz : ∀ p ∈ closedDisk, fz f' p = (Real.cosh t : ℂ) * Complex.exp (Complex.I * ψ p))
    (hfzb : ∀ p ∈ closedDisk, fzbar f' p = (Real.sinh t : ℂ) * Complex.exp (Complex.I * (ψ p + 2 * θ p)))
    (hψ_bd : ∀ p ∈ ball (0 : R2) 1, |ψ p| ≤ (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖))) :
    ‖(2 / (Real.pi : ℂ)) * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))‖ ≤
      268 * t := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let g : R2 → ℂ := fun p => fC f' p - toC_clm p
  let gz : R2 → ℂ := fun p => fz f' p - 1
  let gzb : R2 → ℂ := fun p => fzbar f' p
  let h : ℝ → ℝ := fun α => (Complex.exp (-Complex.I * α) * g (polarPt 1 α)).re
  have ⟨hid1, hid2⟩ := step3_green_identities h1R hf'
  have ⟨hint_abs_ψ, hint_sq_ψ⟩ := step3_psi_integrals h1R ht0 ht1 hψ hψ_bd
  have hpol_cont : ContinuousOn (fun p : ℝ × ℝ => polarPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn; unfold polarPt; fun_prop
  have hpol_maps : MapsTo (fun p : ℝ × ℝ => polarPt p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : R2) R) :=
    fun p hp => polarPt_mem_ball hp.1.1 (by linarith [hp.1.2])
  have hg_sm : ContDiffOn ℝ Cinf g (ball (0 : R2) R) :=
    (toC_clm.contDiff.comp_contDiffOn hf').sub toC_clm.contDiff.contDiffOn
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g (polarPt p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hg_sm.continuousOn.comp hpol_cont hpol_maps
  have hgz_cont : ContinuousOn (fun p : ℝ × ℝ => gz (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hfz_sm : ContDiffOn ℝ Cinf (fz f') (ball (0 : R2) R) := by
      have hfC := toC_clm.contDiff.comp_contDiffOn hf'
      have hfd := contDiffOn_fderiv_ball hfC
      exact contDiffOn_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ vx).contDiff.comp_contDiffOn hfd).sub
          (contDiffOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ vy).contDiff.comp_contDiffOn hfd)))
    exact (hfz_sm.continuousOn.comp hpol_cont hpol_maps).sub continuousOn_const
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ => ψ (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hψ.continuousOn.comp hpol_cont hpol_maps
  have hθ_cont : ContinuousOn (fun p : ℝ × ℝ => θ (polarPt p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hθ.continuousOn.comp hpol_cont hpol_maps
  have hexp_n : ∀ k : ℤ, ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((k : ℂ) * Complex.I * p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := fun k =>
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
  have hh_nonpos : ∀ α : ℝ, h α ≤ 0 := by
    intro α
    have hmem : polarPt 1 α ∈ closedDisk := polarPt_mem_closedDisk zero_le_one le_rfl
    have hf_norm : ‖fC f' (polarPt 1 α)‖ ≤ 1 := by
      rw [fC, norm_toC]
      simpa [closedDisk, OMA.S_mse_3531282.closedDisk] using hmap hmem
    have h1 : (Complex.exp (-Complex.I * α) * fC f' (polarPt 1 α)).re ≤ 1 := by
      calc (Complex.exp (-Complex.I * α) * fC f' (polarPt 1 α)).re
          ≤ ‖Complex.exp (-Complex.I * α) * fC f' (polarPt 1 α)‖ := Complex.re_le_norm _
        _ = ‖Complex.exp (-Complex.I * α)‖ * ‖fC f' (polarPt 1 α)‖ := norm_mul _ _
        _ = 1 * ‖fC f' (polarPt 1 α)‖ := by
            have : -Complex.I * (α : ℂ) = Complex.I * ((-α : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_exp_I_mul_ofReal]
        _ ≤ 1 := by linarith
    have h2 : Complex.exp (-Complex.I * α) * toC_clm (polarPt 1 α) = 1 := by
      rw [toC_polarPt, Complex.ofReal_one, one_mul, ← Complex.exp_add]
      have : -Complex.I * (α : ℂ) + Complex.I * (α : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have h3 : h α = (Complex.exp (-Complex.I * α) * fC f' (polarPt 1 α)).re - 1 := by
      simp only [h, g, mul_sub, h2, Complex.sub_re, Complex.one_re]
    linarith
  have ⟨he2t_le, hch_le2, hch_sub, ht_le_sh⟩ := elem_bounds_small_t ht0 ht1
  -- Pointwise bounds on Re(gz) = cosh t * cos ψ - 1:
  have hregz_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α,
      (gz (polarPt r α)).re = Real.cosh t * Real.cos (ψ (polarPt r α)) - 1 := by
    intro r hr α
    have hmem : polarPt r α ∈ closedDisk := polarPt_mem_closedDisk hr.1 hr.2
    simp only [gz, hfz _ hmem, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hcos_lower : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x
    have h : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at this
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have hneg_regz : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, -(gz (polarPt r α)).re ≤ ψ (polarPt r α) ^ 2 := by
    intro r hr α
    rw [hregz_eq r hr α]
    have hc1 := hcos_lower (ψ (polarPt r α))
    have hch1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    nlinarith [sq_nonneg (ψ (polarPt r α))]
  have habs_regz : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, |(gz (polarPt r α)).re| ≤ t ^ 2 + ψ (polarPt r α) ^ 2 := by
    intro r hr α
    rw [hregz_eq r hr α, abs_le]
    have hc1 := hcos_lower (ψ (polarPt r α))
    have hc_le : Real.cos (ψ (polarPt r α)) ≤ 1 := Real.cos_le_one _
    have hch1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    constructor
    · nlinarith [sq_nonneg (ψ (polarPt r α)), sq_nonneg t]
    · nlinarith [sq_nonneg (ψ (polarPt r α))]
  -- Bound the two terms on the RHS of hid2!
  have hterm1 : ‖∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)‖ ≤
      126 * Real.pi * t ^ 2 := by
    have hh_cont : ContinuousOn h (Icc 0 (2 * Real.pi)) :=
      Complex.reCLM.continuous.comp_continuousOn
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
          (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun α hα => ⟨right_mem_Icc.mpr zero_le_one, hα⟩)))
    have h_int_neg_h : (∫ α in (0 : ℝ)..(2 * Real.pi), -h α) ≤ 126 * Real.pi * t ^ 2 := by
      rw [intervalIntegral.integral_neg, hid1]
      have hregz_c : ContinuousOn (fun p : ℝ × ℝ => p.1 * (-(gz (polarPt p.1 p.2)).re))
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
        continuous_fst.continuousOn.mul ((Complex.reCLM.continuous.comp_continuousOn hgz_cont).neg)
      have hψ2_c : ContinuousOn (fun p : ℝ × ℝ => p.1 * ψ (polarPt p.1 p.2) ^ 2)
          (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
        continuous_fst.continuousOn.mul (hψ_cont.pow 2)
      have hle : -(∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re) ≤
          ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        have hEq : (∫ r in (0 : ℝ)..1, -(∫ α in (0 : ℝ)..(2 * Real.pi), r * (gz (polarPt r α)).re)) =
            ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * (-(gz (polarPt r α)).re) := by
          apply intervalIntegral.integral_congr; intro r _; dsimp only
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_congr; intro α _; dsimp only; ring
        rw [hEq]
        apply intervalIntegral.integral_mono_on zero_le_one
          ((continuousOn_intervalIntegral_prod h2pi hregz_c).intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_intervalIntegral_prod h2pi hψ2_c).intervalIntegrable_of_Icc zero_le_one)
        intro r hr
        apply intervalIntegral.integral_mono_on h2pi
          ((continuousOn_slice_snd hregz_c hr).intervalIntegrable_of_Icc h2pi)
          ((continuousOn_slice_snd hψ2_c hr).intervalIntegrable_of_Icc h2pi)
        intro α _
        exact mul_le_mul_of_nonneg_left (hneg_regz r hr α) hr.1
      linarith
    calc ‖∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ)‖
        ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ‖Complex.exp (2 * Complex.I * α) * (h α : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm h2pi
      _ = ∫ α in (0 : ℝ)..(2 * Real.pi), (-h α) := by
          apply intervalIntegral.integral_congr; intro α _; dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hh_nonpos α)]
          have h1 : ‖Complex.exp (2 * Complex.I * (α : ℂ))‖ = 1 := by
            have : 2 * Complex.I * (α : ℂ) = Complex.I * ((2 * α : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_exp_I_mul_ofReal]
          rw [h1, one_mul]
      _ ≤ 126 * Real.pi * t ^ 2 := h_int_neg_h
  have hterm2 : ‖2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖ ≤
      128 * Real.pi * t ^ 2 := by
    have hnorm_in : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖∫ α in (0 : ℝ)..(2 * Real.pi),
            (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖ ≤
          ∫ α in (0 : ℝ)..(2 * Real.pi), (r * t ^ 2 + r * ψ (polarPt r α) ^ 2) := by
      intro r hr
      have hc1 : ContinuousOn (fun α : ℝ => ‖(r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * (α : ℂ)) * ((gz (polarPt r α)).re : ℂ)‖)
          (Icc 0 (2 * Real.pi)) := by
        apply continuous_norm.comp_continuousOn
        have h1 : ContinuousOn (fun α : ℝ => Complex.exp (2 * Complex.I * (α : ℂ))) (Icc 0 (2 * Real.pi)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        have h2 : ContinuousOn (fun α : ℝ => ((gz (polarPt r α)).re : ℂ)) (Icc 0 (2 * Real.pi)) :=
          (Complex.ofRealCLM.comp Complex.reCLM).continuous.comp_continuousOn
            (continuousOn_slice_snd hgz_cont hr)
        exact (continuousOn_const.mul h1).mul h2
      have hc2 : ContinuousOn (fun α : ℝ => r * t ^ 2 + r * ψ (polarPt r α) ^ 2) (Icc 0 (2 * Real.pi)) :=
        continuousOn_const.add (continuousOn_const.mul
          ((continuousOn_slice_snd hψ_cont hr).pow 2))
      calc ‖∫ α in (0 : ℝ)..(2 * Real.pi), (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖
          ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ‖(r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm h2pi
        _ ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (r * t ^ 2 + r * ψ (polarPt r α) ^ 2) := by
            apply intervalIntegral.integral_mono_on h2pi (hc1.intervalIntegrable_of_Icc h2pi)
              (hc2.intervalIntegrable_of_Icc h2pi)
            intro α _
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1]
            have h1 : ‖Complex.exp (2 * Complex.I * (α : ℂ))‖ = 1 := by
              have : 2 * Complex.I * (α : ℂ) = Complex.I * ((2 * α : ℝ) : ℂ) := by push_cast; ring
              rw [this, Complex.norm_exp_I_mul_ofReal]
            rw [h1, mul_one]
            have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
            have hr3 : r ^ 3 ≤ r := by nlinarith [hr.1]
            calc r ^ 3 * |(gz (polarPt r α)).re| ≤ r * |(gz (polarPt r α)).re| :=
                  mul_le_mul_of_nonneg_right hr3 (abs_nonneg _)
              _ ≤ r * (t ^ 2 + ψ (polarPt r α) ^ 2) := mul_le_mul_of_nonneg_left (habs_regz r hr α) hr.1
              _ = r * t ^ 2 + r * ψ (polarPt r α) ^ 2 := by ring
    have hbig1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ 3 * Complex.exp (2 * Complex.I * p.2) * ((gz (polarPt p.1 p.2)).re : ℂ))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.pow 3).mul (by simpa using hexp_n 2)).mul
        ((Complex.ofRealCLM.comp Complex.reCLM).continuous.comp_continuousOn hgz_cont)
    have hbig2 : ContinuousOn (fun p : ℝ × ℝ => p.1 * t ^ 2 + p.1 * ψ (polarPt p.1 p.2) ^ 2)
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (continuous_fst.continuousOn.mul continuousOn_const).add (continuous_fst.continuousOn.mul (hψ_cont.pow 2))
    have hint_t2 : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * t ^ 2) = Real.pi * t ^ 2 := by
      have h1 : ∀ r : ℝ, (∫ _ in (0 : ℝ)..(2 * Real.pi), r * t ^ 2) = 2 * Real.pi * t ^ 2 * r := by
        intro r; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have h1' : (∫ r in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(2 * Real.pi), r * t ^ 2) =
          ∫ r in (0 : ℝ)..1, 2 * Real.pi * t ^ 2 * r := by
        apply intervalIntegral.integral_congr; intro r _; exact h1 r
      rw [h1', intervalIntegral.integral_const_mul, integral_id]
      ring
    have hsplit_r : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (r * t ^ 2 + r * ψ (polarPt r α) ^ 2)) =
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * t ^ 2) +
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) := by
      have ho1 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), r * t ^ 2) volume 0 1 :=
        (continuousOn_intervalIntegral_prod h2pi
          (continuous_fst.continuousOn.mul continuousOn_const : ContinuousOn (fun p : ℝ × ℝ => p.1 * t ^ 2)
            (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)))).intervalIntegrable_of_Icc zero_le_one
      have ho2 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2) volume 0 1 :=
        (continuousOn_intervalIntegral_prod h2pi
          (continuous_fst.continuousOn.mul (hψ_cont.pow 2))).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_add ho1 ho2]
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr; dsimp only
      exact intervalIntegral.integral_add intervalIntegrable_const
        ((continuousOn_const.mul ((continuousOn_slice_snd hψ_cont hr).pow 2)).intervalIntegrable_of_Icc h2pi)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hle : ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖ ≤
        64 * Real.pi * t ^ 2 := by
      calc _ ≤ ∫ r in (0 : ℝ)..1, ‖∫ α in (0 : ℝ)..(2 * Real.pi),
              (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (r * t ^ 2 + r * ψ (polarPt r α) ^ 2) :=
            intervalIntegral.integral_mono_on zero_le_one
              ((continuous_norm.comp_continuousOn (continuousOn_intervalIntegral_prod h2pi hbig1)).intervalIntegrable_of_Icc zero_le_one)
              ((continuousOn_intervalIntegral_prod h2pi hbig2).intervalIntegrable_of_Icc zero_le_one)
              hnorm_in
        _ = Real.pi * t ^ 2 + ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * ψ (polarPt r α) ^ 2 := by
            rw [hsplit_r, hint_t2]
        _ ≤ 64 * Real.pi * t ^ 2 := by linarith [hint_sq_ψ]
    linarith
  -- From hid2, hterm1, hterm2: ‖∫∫ (1-r^2) r gzb‖ ≤ 127 π t^2!
  have hgzb_norm : ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)‖ ≤ 127 * Real.pi * t ^ 2 := by
    have h1 := norm_sub_le
      (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (2 * Complex.I * α) * (h α : ℂ))
      (2 * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (r : ℂ) ^ 3 * Complex.exp (2 * Complex.I * α) * ((gz (polarPt r α)).re : ℂ))
    rw [← hid2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    linarith
  -- Replace gzb = sinh t * exp(I*(ψ + 2θ)) and drop exp(I*ψ) using ‖exp(I*ψ) - 1‖ ≤ |ψ|!
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
  have he_psi_theta : ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α)))‖ ≤
      127 * Real.pi * t := by
    have hEq : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * gzb (polarPt r α)) =
        (Real.sinh t : ℂ) * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr; dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      have hmem : polarPt r α ∈ closedDisk := polarPt_mem_closedDisk hr.1 hr.2
      simp only [gzb, hfzb _ hmem]; ring
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos] at hgzb_norm
    nlinarith [norm_nonneg (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α))))]
  have hexp_diff : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
    intro x
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s :=
      fun s _ => hasDerivAt_cexp_const_mul Complex.I s
    have hcont : ContinuousOn (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) (Set.uIcc 0 x) :=
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
    rw [← hftc]
    have hnb : ∀ s ∈ Set.uIoc (0 : ℝ) x, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := by
      intro s _; rw [norm_mul, Complex.norm_I, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) hnb
    simpa [sub_zero] using hbd
  have hdiff_int : ‖(∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))) -
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α))))‖ ≤
      (9 / 2 : ℝ) * Real.sqrt 2 * Real.pi * t := by
    have hbigA : ContinuousOn (fun p : ℝ × ℝ =>
        ((1 - p.1 ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt p.1 p.2) : ℂ)))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn.mul
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont)))
    have hbigB : ContinuousOn (fun p : ℝ × ℝ =>
        ((1 - p.1 ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.exp (Complex.I * (ψ (polarPt p.1 p.2) + 2 * θ (polarPt p.1 p.2))))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn.mul
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp_continuousOn hψ_cont).add
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont)))))
    have hsub_eq : (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))) -
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α)))) =
        ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) *
            (1 - Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ))) := by
      rw [← intervalIntegral.integral_sub
        ((continuousOn_intervalIntegral_prod h2pi hbigA).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_intervalIntegral_prod h2pi hbigB).intervalIntegrable_of_Icc zero_le_one)]
      apply intervalIntegral.integral_congr; intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr; dsimp only
      rw [← intervalIntegral.integral_sub
        ((continuousOn_slice_snd hbigA hr).intervalIntegrable_of_Icc h2pi)
        ((continuousOn_slice_snd hbigB hr).intervalIntegrable_of_Icc h2pi)]
      apply intervalIntegral.integral_congr; intro α _; dsimp only
      have hex : Complex.exp (Complex.I * ((ψ (polarPt r α) : ℂ) + 2 * (θ (polarPt r α) : ℂ))) =
          Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) * Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hex]; ring
    rw [hsub_eq]
    have hbigD : ContinuousOn (fun p : ℝ × ℝ =>
        ((1 - p.1 ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt p.1 p.2) : ℂ)) *
          (1 - Complex.exp (Complex.I * (ψ (polarPt p.1 p.2) : ℂ))))
        (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      hbigA.mul (continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont))))
    have hbigR : ContinuousOn (fun p : ℝ × ℝ => p.1 * |ψ (polarPt p.1 p.2)|) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      continuous_fst.continuousOn.mul (continuous_abs.comp_continuousOn hψ_cont)
    calc ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) *
              (1 - Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)))‖
        ≤ ∫ r in (0 : ℝ)..1, ‖∫ α in (0 : ℝ)..(2 * Real.pi),
            ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) *
              (1 - Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)| := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((continuous_norm.comp_continuousOn (continuousOn_intervalIntegral_prod h2pi hbigD)).intervalIntegrable_of_Icc zero_le_one)
            ((continuousOn_intervalIntegral_prod h2pi hbigR).intervalIntegrable_of_Icc zero_le_one)
          intro r hr
          calc ‖∫ α in (0 : ℝ)..(2 * Real.pi),
                  ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) *
                    (1 - Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)))‖
              ≤ ∫ α in (0 : ℝ)..(2 * Real.pi),
                  ‖((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ)) *
                    (1 - Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)))‖ :=
                intervalIntegral.norm_integral_le_integral_norm h2pi
            _ ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), r * |ψ (polarPt r α)| := by
                apply intervalIntegral.integral_mono_on h2pi
                  ((continuous_norm.comp_continuousOn (continuousOn_slice_snd hbigD hr)).intervalIntegrable_of_Icc h2pi)
                  ((continuousOn_slice_snd hbigR hr).intervalIntegrable_of_Icc h2pi)
                intro α _; simp only [Function.comp_apply]
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hr.1, hr.2]),
                  abs_of_nonneg hr.1]
                have h1 : ‖Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))‖ = 1 := by
                  have : 2 * Complex.I * (θ (polarPt r α) : ℂ) = Complex.I * ((2 * θ (polarPt r α) : ℝ) : ℂ) := by push_cast; ring
                  rw [this, Complex.norm_exp_I_mul_ofReal]
                rw [h1, mul_one, norm_sub_rev]
                have h1mr2 : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1]
                calc (1 - r ^ 2) * r * ‖Complex.exp (Complex.I * (ψ (polarPt r α) : ℂ)) - 1‖
                    ≤ (1 - r ^ 2) * r * |ψ (polarPt r α)| :=
                      mul_le_mul_of_nonneg_left (hexp_diff _) (by nlinarith [hr.1, hr.2])
                  _ ≤ 1 * r * |ψ (polarPt r α)| :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1mr2 hr.1) (abs_nonneg _)
                  _ = r * |ψ (polarPt r α)| := by ring
      _ ≤ (9 / 2 : ℝ) * Real.sqrt 2 * Real.pi * t := hint_abs_ψ
  -- Combine via triangle inequality and multiply by 2/π!
  have htri : ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))‖ ≤
      (127 + (9 / 2 : ℝ) * Real.sqrt 2) * Real.pi * t := by
    have h1 := norm_add_le
      ((∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))) -
        (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α)))))
      (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ (polarPt r α) + 2 * θ (polarPt r α))))
    rw [sub_add_cancel] at h1
    linarith
  have hsq2 : Real.sqrt 2 ≤ 13 / 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpi_pos]
  calc (2 / Real.pi) * ‖∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))‖
      ≤ (2 / Real.pi) * ((127 + (9 / 2 : ℝ) * Real.sqrt 2) * Real.pi * t) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (254 + 9 * Real.sqrt 2) * t := by field_simp [hpi_pos.ne']; ring
    _ ≤ 268 * t := by nlinarith

/-! ### Step 4: Polar Divergence Upper Bound on Weighted Dirichlet Energy -/


noncomputable def FEps (s : ℝ) : ℝ :=
  (17 / 40 : ℝ) * s * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
    (3 / 25) * s - (51 / 100) * s ^ 3 + (13 / 50) * s ^ 5

noncomputable def FEps' (s : ℝ) : ℝ :=
  (17 / 40 : ℝ) * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
    (17 / 20) * s ^ 2 / (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
    (3 / 25) - (153 / 100) * s ^ 2 + (13 / 10) * s ^ 4

lemma hasDerivAt_FEps (s : ℝ) : HasDerivAt FEps (FEps' s) s := by
  have hden : 0 < s ^ 2 + (1 / 1000 : ℝ) ^ 2 := by positivity
  have hid : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id' s
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2 + (1 / 1000 : ℝ) ^ 2) (2 * s) s := by
    have h := (hid.pow 2).add_const ((1 / 1000 : ℝ) ^ 2)
    have hval : ((2 : ℕ) : ℝ) * s ^ (2 - 1) * 1 = 2 * s := by push_cast; ring
    rw [hval] at h; exact h
  have hlog : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + (1 / 1000 : ℝ) ^ 2))
      (2 * s / (s ^ 2 + (1 / 1000 : ℝ) ^ 2)) s := hsq.log hden.ne'
  have h1 : HasDerivAt (fun u : ℝ => (17 / 40 : ℝ) * u * Real.log (u ^ 2 + (1 / 1000 : ℝ) ^ 2))
      ((17 / 40 : ℝ) * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
        (17 / 40 : ℝ) * s * (2 * s / (s ^ 2 + (1 / 1000 : ℝ) ^ 2))) s := by
    have ha : HasDerivAt (fun u : ℝ => (17 / 40 : ℝ) * u) (17 / 40 : ℝ) s := by
      have h := hid.const_mul (17 / 40 : ℝ)
      have hval : (17 / 40 : ℝ) * 1 = 17 / 40 := mul_one _
      rw [hval] at h; exact h
    exact ha.mul hlog
  have h2 : HasDerivAt (fun u : ℝ => (3 / 25 : ℝ) * u) (3 / 25 : ℝ) s := by
    have h := hid.const_mul (3 / 25 : ℝ)
    have hval : (3 / 25 : ℝ) * 1 = 3 / 25 := mul_one _
    rw [hval] at h; exact h
  have h3 : HasDerivAt (fun u : ℝ => (51 / 100 : ℝ) * u ^ 3) ((153 / 100 : ℝ) * s ^ 2) s := by
    have h := (hid.pow 3).const_mul (51 / 100 : ℝ)
    have hval : (51 / 100 : ℝ) * (((3 : ℕ) : ℝ) * s ^ (3 - 1) * 1) = (153 / 100 : ℝ) * s ^ 2 := by push_cast; ring
    rw [hval] at h; exact h
  have h4 : HasDerivAt (fun u : ℝ => (13 / 50 : ℝ) * u ^ 5) ((13 / 10 : ℝ) * s ^ 4) s := by
    have h := (hid.pow 5).const_mul (13 / 50 : ℝ)
    have hval : (13 / 50 : ℝ) * (((5 : ℕ) : ℝ) * s ^ (5 - 1) * 1) = (13 / 10 : ℝ) * s ^ 4 := by push_cast; ring
    rw [hval] at h; exact h
  have htot := ((h1.add h2).sub h3).add h4
  have hval : (17 / 40 : ℝ) * Real.log (s ^ 2 + (1 / 1000 : ℝ) ^ 2) +
      (17 / 40 : ℝ) * s * (2 * s / (s ^ 2 + (1 / 1000 : ℝ) ^ 2)) +
      (3 / 25 : ℝ) - (153 / 100 : ℝ) * s ^ 2 + (13 / 10 : ℝ) * s ^ 4 = FEps' s := by
    simp only [FEps']; ring
  rw [hval] at htot
  exact htot

lemma continuous_FEps : Continuous FEps :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_FEps s).continuousAt

lemma continuous_FEps' : Continuous FEps' := by
  unfold FEps'
  have hden : ∀ s : ℝ, s ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := fun s => by positivity
  fun_prop (disch := assumption)

lemma FEps_g_identity (s : ℝ) : s ^ 2 - (s ^ 2 * FEps' s - s * FEps s) = gEps s := by
  have hden : s ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [FEps, FEps', gEps]
  field_simp [hden]
  ring

lemma FEps_h_identity (s : ℝ) : 2 * FEps s + s * FEps' s = hEps s := by
  have hden : s ^ 2 + (1 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [FEps, FEps', hEps]
  field_simp [hden]
  ring

lemma integral_0_1_le_of_suffix_le {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1)) {B C : ℝ}
    (hBC : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → (∫ r in δ..1, F r) ≤ B + C * δ) :
    (∫ r in (0 : ℝ)..1, F r) ≤ B := by
  have hint_on : IntegrableOn F (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.integrableOn_Icc
  have hcont_int : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, F r) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint_on
    rwa [Set.uIcc_of_le zero_le_one] at h
  have h0_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      have hEq : (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) =
          ((fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ∘ fun n : ℕ => n + 2) := by
        ext n; simp only [Function.comp_apply]; push_cast; ring
      rw [hEq]; exact hcomp
    · filter_upwards with n
      have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      exact ⟨(div_pos one_pos hpos).le, (div_le_one hpos).mpr (by linarith)⟩
  have hlim_int : Tendsto (fun n : ℕ => ∫ r in (0 : ℝ)..(1 / (n + 3 : ℝ)), F r) atTop (𝓝 0) := by
    have h := (hcont_int 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h0_tend
    rw [intervalIntegral.integral_same] at h
    exact h
  have hlim_rhs : Tendsto (fun n : ℕ => B + C * (1 / (n + 3 : ℝ))) atTop (𝓝 B) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin h0_tend
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ r in (1 / (n + 3 : ℝ))..1, F r) atTop (𝓝 (∫ r in (0 : ℝ)..1, F r)) := by
    have hsub := tendsto_const_nhds (x := ∫ r in (0 : ℝ)..1, F r) |>.sub hlim_int
    rw [sub_zero] at hsub
    refine hsub.congr fun n => ?_
    have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hd0 : (0 : ℝ) ≤ 1 / (n + 3 : ℝ) := (div_pos one_pos hpos).le
    have hd1 : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hi1 : IntervalIntegrable F volume 0 (1 / (n + 3 : ℝ)) :=
      (hF.mono (Icc_subset_Icc_right hd1)).intervalIntegrable_of_Icc hd0
    have hi2 : IntervalIntegrable F volume (1 / (n + 3 : ℝ)) 1 :=
      (hF.mono (Icc_subset_Icc_left hd0)).intervalIntegrable_of_Icc hd1
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards with n
  have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have hδ0 : 0 < (1 : ℝ) / (n + 3 : ℝ) := div_pos one_pos hpos
  have hδ1 : (1 : ℝ) / (n + 3 : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
  exact hBC (1 / (n + 3 : ℝ)) hδ0 hδ1

private lemma step4_polar_div_identity {r α θv θr θα u1 u1r u1α u2 u2r u2α : ℝ} :
    let φ := α - θv
    let s1 := (1 - r) * u1
    let s2 := (1 - r) * u2
    let P := (1 - r) ^ 2 * FEps s1
    let Q := (1 - r) ^ 2 * FEps s2
    let Pr := -(1 - r) * hEps s1 + (1 - r) ^ 3 * FEps' s1 * u1r
    let Pα := (1 - r) ^ 3 * FEps' s1 * u1α
    let Qr := -(1 - r) * hEps s2 + (1 - r) ^ 3 * FEps' s2 * u2r
    let Qα := (1 - r) ^ 3 * FEps' s2 * u2α
    let Ar := (P * Real.sin φ - Q * Real.cos φ) +
      r * (Pr * Real.sin φ - Qr * Real.cos φ) +
      r * (P * Real.cos φ + Q * Real.sin φ) * (-θr)
    let Bα := (Pα * Real.cos φ + Qα * Real.sin φ) +
      (-P * Real.sin φ + Q * Real.cos φ) * (1 - θα)
    Ar + Bα =
      (1 - r) ^ 3 * FEps' s1 * (r * Real.sin φ * u1r + Real.cos φ * u1α) +
      (1 - r) ^ 3 * FEps' s2 * (-r * Real.cos φ * u2r + Real.sin φ * u2α) +
      P * (-r * Real.cos φ * θr + Real.sin φ * θα) -
      Q * (r * Real.sin φ * θr + Real.cos φ * θα) +
      r * (1 - r) * (-Real.sin φ * hEps s1 + Real.cos φ * hEps s2) := by
  intro φ s1 s2 P Q Pr Qr Pα Qα Ar Bα
  simp only [Ar, Bα, Pr, Pα, Qr, Qα, P, Q]
  ring

private lemma polar_frame_comb_dir2 (θ : R2 → ℝ) (h : R2 → ℝ) (r α : ℝ) :
    let p := polarPt r α
    let φ := α - θ p
    let hr := Real.cos α * dx h p + Real.sin α * dy h p
    let hα := (-r * Real.sin α) * dx h p + (r * Real.cos α) * dy h p
    r * Real.sin φ * hr + Real.cos φ * hα = r * dir2 θ h p := by
  intro p φ hr hα
  rw [dir2_eq]
  simp only [hr, hα, φ, Real.sin_sub, Real.cos_sub]
  have hcs := Real.cos_sq_add_sin_sq α
  linear_combination r * (-Real.sin (θ p) * dx h p + Real.cos (θ p) * dy h p) * hcs

private lemma polar_frame_comb_dir1 (θ : R2 → ℝ) (h : R2 → ℝ) (r α : ℝ) :
    let p := polarPt r α
    let φ := α - θ p
    let hr := Real.cos α * dx h p + Real.sin α * dy h p
    let hα := (-r * Real.sin α) * dx h p + (r * Real.cos α) * dy h p;
    -r * Real.cos φ * hr + Real.sin φ * hα = -r * dir1 θ h p := by
  intro p φ hr hα
  rw [dir1_eq]
  simp only [hr, hα, φ, Real.sin_sub, Real.cos_sub]
  have hcs := Real.cos_sq_add_sin_sq α
  linear_combination -r * (Real.cos (θ p) * dx h p + Real.sin (θ p) * dy h p) * hcs

private noncomputable def s4_φ (θ : R2 → ℝ) (r α : ℝ) : ℝ := α - θ (polarPt r α)
private noncomputable def s4_s1 (θ : R2 → ℝ) (r α : ℝ) : ℝ := (1 - r) * dir1 θ θ (polarPt r α)
private noncomputable def s4_s2 (θ : R2 → ℝ) (r α : ℝ) : ℝ := (1 - r) * dir2 θ θ (polarPt r α)
private noncomputable def s4_P (θ : R2 → ℝ) (r α : ℝ) : ℝ := (1 - r) ^ 2 * FEps (s4_s1 θ r α)
private noncomputable def s4_Q (θ : R2 → ℝ) (r α : ℝ) : ℝ := (1 - r) ^ 2 * FEps (s4_s2 θ r α)
private noncomputable def s4_A (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  r * (s4_P θ r α * Real.sin (s4_φ θ r α) - s4_Q θ r α * Real.cos (s4_φ θ r α))
private noncomputable def s4_B (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  s4_P θ r α * Real.cos (s4_φ θ r α) + s4_Q θ r α * Real.sin (s4_φ θ r α)
private noncomputable def s4_hr (h : R2 → ℝ) (r α : ℝ) : ℝ :=
  Real.cos α * dx h (polarPt r α) + Real.sin α * dy h (polarPt r α)
private noncomputable def s4_hα (h : R2 → ℝ) (r α : ℝ) : ℝ :=
  (-r * Real.sin α) * dx h (polarPt r α) + (r * Real.cos α) * dy h (polarPt r α)
private noncomputable def s4_Pr (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  -(1 - r) * hEps (s4_s1 θ r α) + (1 - r) ^ 3 * FEps' (s4_s1 θ r α) * s4_hr (dir1 θ θ) r α
private noncomputable def s4_Pα (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  (1 - r) ^ 3 * FEps' (s4_s1 θ r α) * s4_hα (dir1 θ θ) r α
private noncomputable def s4_Qr (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  -(1 - r) * hEps (s4_s2 θ r α) + (1 - r) ^ 3 * FEps' (s4_s2 θ r α) * s4_hr (dir2 θ θ) r α
private noncomputable def s4_Qα (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  (1 - r) ^ 3 * FEps' (s4_s2 θ r α) * s4_hα (dir2 θ θ) r α
private noncomputable def s4_Ar (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  (s4_P θ r α * Real.sin (s4_φ θ r α) - s4_Q θ r α * Real.cos (s4_φ θ r α)) +
    r * (s4_Pr θ r α * Real.sin (s4_φ θ r α) - s4_Qr θ r α * Real.cos (s4_φ θ r α)) +
    r * (s4_P θ r α * Real.cos (s4_φ θ r α) + s4_Q θ r α * Real.sin (s4_φ θ r α)) * (-s4_hr θ r α)
private noncomputable def s4_Bα (θ : R2 → ℝ) (r α : ℝ) : ℝ :=
  (s4_Pα θ r α * Real.cos (s4_φ θ r α) + s4_Qα θ r α * Real.sin (s4_φ θ r α)) +
    (-s4_P θ r α * Real.sin (s4_φ θ r α) + s4_Q θ r α * Real.cos (s4_φ θ r α)) * (1 - s4_hα θ r α)

private lemma contOn_polar_smooth {R : ℝ} (h1R : 1 < R) {h : R2 → ℝ}
    (hh : ContDiffOn ℝ Cinf h (ball (0 : R2) R)) :
    ContinuousOn (fun p : ℝ × ℝ => h (polarPt p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∧
    ContinuousOn (fun p : ℝ × ℝ => dx h (polarPt p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∧
    ContinuousOn (fun p : ℝ × ℝ => dy h (polarPt p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have hpol_c : ContinuousOn (fun p : ℝ × ℝ => polarPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn; unfold polarPt; fun_prop
  have hpol_m : MapsTo (fun p : ℝ × ℝ => polarPt p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : R2) R) :=
    fun p hp => polarPt_mem_ball hp.1.1 (by linarith [hp.1.2])
  refine ⟨hh.continuousOn.comp hpol_c hpol_m, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ vx).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hh)).continuousOn.comp
      hpol_c hpol_m
  · exact ((ContinuousLinearMap.apply ℝ ℝ vy).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hh)).continuousOn.comp
      hpol_c hpol_m

private lemma step4_green_ftc {R : ℝ} (h1R : 1 < R) {θ : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ContinuousOn (fun p : ℝ × ℝ => s4_Ar θ p.1 p.2 + s4_Bα θ p.1 p.2) (Icc δ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∧
    ContinuousOn (fun p : ℝ × ℝ => s4_A θ p.1 p.2) (Icc δ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∧
    (∫ r in δ..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (s4_Ar θ r α + s4_Bα θ r α)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (s4_A θ 1 α - s4_A θ δ α) := by
  have hu1_sm : ContDiffOn ℝ Cinf (dir1 θ θ) (ball (0 : R2) R) := contDiffOn_dir1 hθ hθ
  have hu2_sm : ContDiffOn ℝ Cinf (dir2 θ θ) (ball (0 : R2) R) := contDiffOn_dir2 hθ hθ
  have ⟨hθ_c, hdx_θ_c, hdy_θ_c⟩ := contOn_polar_smooth h1R hθ
  have ⟨hu1_c, hdx_u1_c, hdy_u1_c⟩ := contOn_polar_smooth h1R hu1_sm
  have ⟨hu2_c, hdx_u2_c, hdy_u2_c⟩ := contOn_polar_smooth h1R hu2_sm
  have hhr_d : ∀ {h : R2 → ℝ}, ContDiffOn ℝ Cinf h (ball (0 : R2) R) →
      ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun s => h (polarPt s α)) (s4_hr h r α) r := fun {h} hh r hr α => by
    have hd := hasDerivAt_comp_polar_r hh (r := r) (by linarith [hr.1]) (by linarith [hr.2]) (α := α)
    have hval : Real.cos α • dx h (polarPt r α) + Real.sin α • dy h (polarPt r α) = s4_hr h r α := by
      simp [s4_hr, smul_eq_mul]
    rw [hval] at hd; exact hd
  have hhα_d : ∀ {h : R2 → ℝ}, ContDiffOn ℝ Cinf h (ball (0 : R2) R) →
      ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun β => h (polarPt r β)) (s4_hα h r α) α := fun {h} hh r hr α => by
    have hd := hasDerivAt_comp_polar_α hh (r := r) (by linarith [hr.1]) (by linarith [hr.2]) (α := α)
    have hval : (-r * Real.sin α) • dx h (polarPt r α) + (r * Real.cos α) • dy h (polarPt r α) = s4_hα h r α := by
      simp [s4_hα, smul_eq_mul]
    rw [hval] at hd; exact hd
  have h1mr_d : ∀ r : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) r := fun r => by
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
    have hval : (0 : ℝ) - 1 = -1 := by ring
    rw [hval] at h; exact h
  have h1mr2_d : ∀ r : ℝ, HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - r)) r := fun r => by
    have h := (h1mr_d r).pow 2
    have hval : ((2 : ℕ) : ℝ) * (1 - r) ^ (2 - 1) * (-1) = -2 * (1 - r) := by push_cast; ring
    rw [hval] at h; exact h
  have hPr_d : ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun s => s4_P θ s α) (s4_Pr θ r α) r := fun r hr α => by
    have hs1_d : HasDerivAt (fun s => s4_s1 θ s α) (-dir1 θ θ (polarPt r α) + (1 - r) * s4_hr (dir1 θ θ) r α) r := by
      have h := (h1mr_d r).mul (hhr_d hu1_sm r hr α)
      have hval : -1 * dir1 θ θ (polarPt r α) + (1 - r) * s4_hr (dir1 θ θ) r α =
          -dir1 θ θ (polarPt r α) + (1 - r) * s4_hr (dir1 θ θ) r α := by ring
      rw [hval] at h; exact h
    have h := (h1mr2_d r).mul ((hasDerivAt_FEps (s4_s1 θ r α)).comp r hs1_d)
    simp only [Function.comp_apply] at h
    have hval : -2 * (1 - r) * FEps (s4_s1 θ r α) +
        (1 - r) ^ 2 * (FEps' (s4_s1 θ r α) * (-dir1 θ θ (polarPt r α) + (1 - r) * s4_hr (dir1 θ θ) r α)) =
        s4_Pr θ r α := by
      have hh := FEps_h_identity (s4_s1 θ r α)
      simp only [s4_Pr, s4_s1] at hh ⊢
      linear_combination -(1 - r) * hh
    rw [hval] at h; exact h
  have hQr_d : ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun s => s4_Q θ s α) (s4_Qr θ r α) r := fun r hr α => by
    have hs2_d : HasDerivAt (fun s => s4_s2 θ s α) (-dir2 θ θ (polarPt r α) + (1 - r) * s4_hr (dir2 θ θ) r α) r := by
      have h := (h1mr_d r).mul (hhr_d hu2_sm r hr α)
      have hval : -1 * dir2 θ θ (polarPt r α) + (1 - r) * s4_hr (dir2 θ θ) r α =
          -dir2 θ θ (polarPt r α) + (1 - r) * s4_hr (dir2 θ θ) r α := by ring
      rw [hval] at h; exact h
    have h := (h1mr2_d r).mul ((hasDerivAt_FEps (s4_s2 θ r α)).comp r hs2_d)
    simp only [Function.comp_apply] at h
    have hval : -2 * (1 - r) * FEps (s4_s2 θ r α) +
        (1 - r) ^ 2 * (FEps' (s4_s2 θ r α) * (-dir2 θ θ (polarPt r α) + (1 - r) * s4_hr (dir2 θ θ) r α)) =
        s4_Qr θ r α := by
      have hh := FEps_h_identity (s4_s2 θ r α)
      simp only [s4_Qr, s4_s2] at hh ⊢
      linear_combination -(1 - r) * hh
    rw [hval] at h; exact h
  have hPα_d : ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun β => s4_P θ r β) (s4_Pα θ r α) α := fun r hr α => by
    have hs1_d : HasDerivAt (fun β => s4_s1 θ r β) ((1 - r) * s4_hα (dir1 θ θ) r α) α := (hhα_d hu1_sm r hr α).const_mul (1 - r)
    have h := ((hasDerivAt_FEps (s4_s1 θ r α)).comp α hs1_d).const_mul ((1 - r) ^ 2)
    have hval : (1 - r) ^ 2 * (FEps' (s4_s1 θ r α) * ((1 - r) * s4_hα (dir1 θ θ) r α)) = s4_Pα θ r α := by
      simp only [s4_Pα]; ring
    rw [hval] at h; exact h
  have hQα_d : ∀ r ∈ Icc δ 1, ∀ α, HasDerivAt (fun β => s4_Q θ r β) (s4_Qα θ r α) α := fun r hr α => by
    have hs2_d : HasDerivAt (fun β => s4_s2 θ r β) ((1 - r) * s4_hα (dir2 θ θ) r α) α := (hhα_d hu2_sm r hr α).const_mul (1 - r)
    have h := ((hasDerivAt_FEps (s4_s2 θ r α)).comp α hs2_d).const_mul ((1 - r) ^ 2)
    have hval : (1 - r) ^ 2 * (FEps' (s4_s2 θ r α) * ((1 - r) * s4_hα (dir2 θ θ) r α)) = s4_Qα θ r α := by
      simp only [s4_Qα]; ring
    rw [hval] at h; exact h
  have hAr_d : ∀ r ∈ Icc δ 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s => s4_A θ s α) (s4_Ar θ r α) r := by
    intro r hr α _
    have hφ_d : HasDerivAt (fun s => s4_φ θ s α) (-s4_hr θ r α) r := by
      have h := (hasDerivAt_const r α).sub (hhr_d hθ r hr α)
      have hval : 0 - s4_hr θ r α = -s4_hr θ r α := zero_sub _
      rw [hval] at h; exact h
    have hsin_d := (Real.hasDerivAt_sin (s4_φ θ r α)).comp r hφ_d
    have hcos_d := (Real.hasDerivAt_cos (s4_φ θ r α)).comp r hφ_d
    have h := (hasDerivAt_id' r).mul (((hPr_d r hr α).mul hsin_d).sub ((hQr_d r hr α).mul hcos_d))
    simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply] at h
    have hval : 1 * (s4_P θ r α * Real.sin (s4_φ θ r α) - s4_Q θ r α * Real.cos (s4_φ θ r α)) +
        r * ((s4_Pr θ r α * Real.sin (s4_φ θ r α) + s4_P θ r α * (Real.cos (s4_φ θ r α) * -s4_hr θ r α)) -
          (s4_Qr θ r α * Real.cos (s4_φ θ r α) + s4_Q θ r α * (-Real.sin (s4_φ θ r α) * -s4_hr θ r α))) =
        s4_Ar θ r α := by
      simp only [s4_Ar]; ring
    rw [hval] at h; exact h
  have hBα_d : ∀ r ∈ Icc δ 1, ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun β => s4_B θ r β) (s4_Bα θ r α) α := by
    intro r hr α _
    have hφ_d : HasDerivAt (fun β => s4_φ θ r β) (1 - s4_hα θ r α) α := (hasDerivAt_id' α).sub (hhα_d hθ r hr α)
    have hsin_d := (Real.hasDerivAt_sin (s4_φ θ r α)).comp α hφ_d
    have hcos_d := (Real.hasDerivAt_cos (s4_φ θ r α)).comp α hφ_d
    have h := ((hPα_d r hr α).mul hcos_d).add ((hQα_d r hr α).mul hsin_d)
    simp only [Function.comp_apply] at h
    have hval : (s4_Pα θ r α * Real.cos (s4_φ θ r α) + s4_P θ r α * (-Real.sin (s4_φ θ r α) * (1 - s4_hα θ r α))) +
        (s4_Qα θ r α * Real.sin (s4_φ θ r α) + s4_Q θ r α * (Real.cos (s4_φ θ r α) * (1 - s4_hα θ r α))) =
        s4_Bα θ r α := by
      simp only [s4_Bα]; ring
    rw [hval] at h; exact h
  have hBper : ∀ r ∈ Icc δ 1, s4_B θ r (2 * Real.pi) = s4_B θ r 0 := by
    intro r _
    have hφ2 : s4_φ θ r (2 * Real.pi) = s4_φ θ r 0 + 2 * Real.pi := by
      simp only [s4_φ, polarPt_two_pi]; ring
    simp only [s4_B, s4_P, s4_Q, s4_s1, s4_s2, polarPt_two_pi, hφ2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsub : Icc δ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
    Set.prod_mono (Icc_subset_Icc_left hδ0.le) Subset.rfl
  have hφ_c : ContinuousOn (fun p : ℝ × ℝ => s4_φ θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    continuous_snd.continuousOn.sub (hθ_c.mono hsub)
  have hs1_c : ContinuousOn (fun p : ℝ × ℝ => s4_s1 θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuousOn_const.sub continuous_fst.continuousOn).mul (hu1_c.mono hsub)
  have hs2_c : ContinuousOn (fun p : ℝ × ℝ => s4_s2 θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuousOn_const.sub continuous_fst.continuousOn).mul (hu2_c.mono hsub)
  have hP_c : ContinuousOn (fun p : ℝ × ℝ => s4_P θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((continuousOn_const.sub continuous_fst.continuousOn).pow 2).mul (continuous_FEps.comp_continuousOn hs1_c)
  have hQ_c : ContinuousOn (fun p : ℝ × ℝ => s4_Q θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((continuousOn_const.sub continuous_fst.continuousOn).pow 2).mul (continuous_FEps.comp_continuousOn hs2_c)
  have hhEps_c : Continuous hEps := by
    have : hEps = fun s => 2 * FEps s + s * FEps' s := by ext s; exact (FEps_h_identity s).symm
    rw [this]; exact (continuous_const.mul continuous_FEps).add (continuous_id.mul continuous_FEps')
  have mk_hr : ∀ {h : R2 → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => dx h (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
      ContinuousOn (fun p : ℝ × ℝ => dy h (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
      ContinuousOn (fun p : ℝ × ℝ => s4_hr h p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) := fun hdx hdy =>
    ((Real.continuous_cos.comp continuous_snd).continuousOn.mul (hdx.mono hsub)).add
      ((Real.continuous_sin.comp continuous_snd).continuousOn.mul (hdy.mono hsub))
  have mk_hα : ∀ {h : R2 → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => dx h (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
      ContinuousOn (fun p : ℝ × ℝ => dy h (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) →
      ContinuousOn (fun p : ℝ × ℝ => s4_hα h p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) := fun hdx hdy =>
    (((continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd)).continuousOn).mul (hdx.mono hsub)).add
      (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).continuousOn).mul (hdy.mono hsub))
  have hPr_c : ContinuousOn (fun p : ℝ × ℝ => s4_Pr θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).neg).mul (hhEps_c.comp_continuousOn hs1_c)).add
      ((((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul (continuous_FEps'.comp_continuousOn hs1_c)).mul
        (mk_hr hdx_u1_c hdy_u1_c))
  have hQr_c : ContinuousOn (fun p : ℝ × ℝ => s4_Qr θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).neg).mul (hhEps_c.comp_continuousOn hs2_c)).add
      ((((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul (continuous_FEps'.comp_continuousOn hs2_c)).mul
        (mk_hr hdx_u2_c hdy_u2_c))
  have hPα_c : ContinuousOn (fun p : ℝ × ℝ => s4_Pα θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul (continuous_FEps'.comp_continuousOn hs1_c)).mul
      (mk_hα hdx_u1_c hdy_u1_c)
  have hQα_c : ContinuousOn (fun p : ℝ × ℝ => s4_Qα θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul (continuous_FEps'.comp_continuousOn hs2_c)).mul
      (mk_hα hdx_u2_c hdy_u2_c)
  have hAr_c : ContinuousOn (fun p : ℝ × ℝ => s4_Ar θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((hP_c.mul (Real.continuous_sin.comp_continuousOn hφ_c)).sub (hQ_c.mul (Real.continuous_cos.comp_continuousOn hφ_c))).add
      (continuous_fst.continuousOn.mul ((hPr_c.mul (Real.continuous_sin.comp_continuousOn hφ_c)).sub
        (hQr_c.mul (Real.continuous_cos.comp_continuousOn hφ_c))))).add
      ((continuous_fst.continuousOn.mul ((hP_c.mul (Real.continuous_cos.comp_continuousOn hφ_c)).add
        (hQ_c.mul (Real.continuous_sin.comp_continuousOn hφ_c)))).mul (mk_hr hdx_θ_c hdy_θ_c).neg)
  have hBα_c : ContinuousOn (fun p : ℝ × ℝ => s4_Bα θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((hPα_c.mul (Real.continuous_cos.comp_continuousOn hφ_c)).add (hQα_c.mul (Real.continuous_sin.comp_continuousOn hφ_c))).add
      (((hP_c.neg.mul (Real.continuous_sin.comp_continuousOn hφ_c)).add
        (hQ_c.mul (Real.continuous_cos.comp_continuousOn hφ_c))).mul (continuousOn_const.sub (mk_hα hdx_θ_c hdy_θ_c)))
  have hA_c : ContinuousOn (fun p : ℝ × ℝ => s4_A θ p.1 p.2) (Icc δ 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    continuous_fst.continuousOn.mul
      ((hP_c.mul (Real.continuous_sin.comp_continuousOn hφ_c)).sub (hQ_c.mul (Real.continuous_cos.comp_continuousOn hφ_c)))
  exact ⟨hAr_c.add hBα_c, hA_c, polar_green_ftc (by linarith : δ ≤ 1) hAr_d hBα_d hBper hAr_c hBα_c⟩

private lemma step4_pointwise_le {θ : R2 → ℝ}
    (hric1 : ∀ p ∈ ball (0 : R2) 1, dir2 θ (dir1 θ θ) p = (dir1 θ θ p) ^ 2)
    (hric2 : ∀ p ∈ ball (0 : R2) 1, dir1 θ (dir2 θ θ) p = -(dir2 θ θ p) ^ 2)
    (hb1 : ∀ p ∈ ball (0 : R2) 1, |dir1 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hb2 : ∀ p ∈ ball (0 : R2) 1, |dir2 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hpt_bd : ∀ s1 s2 : ℝ, s1 ∈ Icc (-1 : ℝ) 1 → s2 ∈ Icc (-1 : ℝ) 1 →
      gEps s1 + gEps s2 + Real.sqrt (hEps s1 ^ 2 + hEps s2 ^ 2) ≤ 959 / 1000)
    {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) - (s4_Ar θ r α + s4_Bα θ r α) ≤
      (959 / 1000 : ℝ) * (r * (1 - r)) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · have hdiv0 : s4_Ar θ 1 α + s4_Bα θ 1 α = 0 := by
      simp only [s4_Ar, s4_Bα, s4_P, s4_Q, s4_Pr, s4_Qr, s4_Pα, s4_Qα, sub_self,
        zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), zero_mul, neg_zero, add_zero, mul_zero]
    rw [hdiv0]; norm_num
  · have hmem : polarPt r α ∈ ball (0 : R2) 1 := polarPt_mem_ball hr0 hr1'
    have hdiv_eq : s4_Ar θ r α + s4_Bα θ r α =
        r * (1 - r) * ((s4_s1 θ r α ^ 2 * FEps' (s4_s1 θ r α) - s4_s1 θ r α * FEps (s4_s1 θ r α)) +
          (s4_s2 θ r α ^ 2 * FEps' (s4_s2 θ r α) - s4_s2 θ r α * FEps (s4_s2 θ r α)) -
          Real.sin (s4_φ θ r α) * hEps (s4_s1 θ r α) + Real.cos (s4_φ θ r α) * hEps (s4_s2 θ r α)) := by
      have hid := step4_polar_div_identity (r := r) (α := α) (θv := θ (polarPt r α))
        (θr := s4_hr θ r α) (θα := s4_hα θ r α) (u1 := dir1 θ θ (polarPt r α))
        (u1r := s4_hr (dir1 θ θ) r α) (u1α := s4_hα (dir1 θ θ) r α)
        (u2 := dir2 θ θ (polarPt r α)) (u2r := s4_hr (dir2 θ θ) r α) (u2α := s4_hα (dir2 θ θ) r α)
      have hc1 := polar_frame_comb_dir2 θ (dir1 θ θ) r α
      have hc2 := polar_frame_comb_dir1 θ (dir2 θ θ) r α
      have hc3 := polar_frame_comb_dir1 θ θ r α
      have hc4 := polar_frame_comb_dir2 θ θ r α
      have hric1' : dir2 θ (dir1 θ θ) (polarPt r α) = dir1 θ θ (polarPt r α) ^ 2 := hric1 _ hmem
      have hric2' : dir1 θ (dir2 θ θ) (polarPt r α) = -(dir2 θ θ (polarPt r α) ^ 2) := hric2 _ hmem
      dsimp only at hid hc1 hc2 hc3 hc4
      change s4_Ar θ r α + s4_Bα θ r α = _
      simp only [s4_Ar, s4_Bα, s4_P, s4_Q, s4_Pr, s4_Qr, s4_Pα, s4_Qα, s4_φ, s4_s1, s4_s2, s4_hr, s4_hα] at hid ⊢
      rw [hid, hc1, hc2, hc3, hc4, hric1', hric2']
      ring
    have hgrad_eq : (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) =
        r * (1 - r) * (s4_s1 θ r α ^ 2 + s4_s2 θ r α ^ 2) := by
      rw [dx_dy_sq_eq_dir1_dir2_sq θ θ (polarPt r α)]
      simp only [s4_s1, s4_s2]; ring
    have hdiff_eq : (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) - (s4_Ar θ r α + s4_Bα θ r α) =
        r * (1 - r) * (gEps (s4_s1 θ r α) + gEps (s4_s2 θ r α) +
          (Real.sin (s4_φ θ r α) * hEps (s4_s1 θ r α) - Real.cos (s4_φ θ r α) * hEps (s4_s2 θ r α))) := by
      rw [hgrad_eq, hdiv_eq, ← FEps_g_identity (s4_s1 θ r α), ← FEps_g_identity (s4_s2 θ r α)]
      ring
    have hcs : Real.sin (s4_φ θ r α) * hEps (s4_s1 θ r α) - Real.cos (s4_φ θ r α) * hEps (s4_s2 θ r α) ≤
        Real.sqrt (hEps (s4_s1 θ r α) ^ 2 + hEps (s4_s2 θ r α) ^ 2) := by
      have hsq : (Real.sin (s4_φ θ r α) * hEps (s4_s1 θ r α) - Real.cos (s4_φ θ r α) * hEps (s4_s2 θ r α)) ^ 2 ≤
          hEps (s4_s1 θ r α) ^ 2 + hEps (s4_s2 θ r α) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq (s4_φ θ r α)
        nlinarith [sq_nonneg (Real.cos (s4_φ θ r α) * hEps (s4_s1 θ r α) + Real.sin (s4_φ θ r α) * hEps (s4_s2 θ r α))]
      exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
    have h1 := hb1 (polarPt r α) hmem
    have h2 := hb2 (polarPt r α) hmem
    rw [norm_polarPt, abs_of_nonneg hr0] at h1 h2
    have h1mr : 0 < 1 - r := by linarith
    have hs1_m : s4_s1 θ r α ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, s4_s1, abs_mul, abs_of_pos h1mr]
      exact (mul_le_mul_of_nonneg_left h1 h1mr.le).trans_eq (mul_one_div_cancel h1mr.ne')
    have hs2_m : s4_s2 θ r α ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, s4_s2, abs_mul, abs_of_pos h1mr]
      exact (mul_le_mul_of_nonneg_left h2 h1mr.le).trans_eq (mul_one_div_cancel h1mr.ne')
    have hbd := hpt_bd (s4_s1 θ r α) (s4_s2 θ r α) hs1_m hs2_m
    have hr1mr : 0 ≤ r * (1 - r) := mul_nonneg hr0 h1mr.le
    rw [hdiff_eq]
    calc r * (1 - r) * (gEps (s4_s1 θ r α) + gEps (s4_s2 θ r α) +
            (Real.sin (s4_φ θ r α) * hEps (s4_s1 θ r α) - Real.cos (s4_φ θ r α) * hEps (s4_s2 θ r α)))
        ≤ r * (1 - r) * (gEps (s4_s1 θ r α) + gEps (s4_s2 θ r α) +
            Real.sqrt (hEps (s4_s1 θ r α) ^ 2 + hEps (s4_s2 θ r α) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hr1mr
      _ ≤ r * (1 - r) * (959 / 1000) := mul_le_mul_of_nonneg_left hbd hr1mr
      _ = (959 / 1000) * (r * (1 - r)) := by ring

private lemma step4_boundary_le {θ : R2 → ℝ} {δ MF : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hMF0 : 0 ≤ MF) (hMF : ∀ s ∈ Icc (-1 : ℝ) 1, |FEps s| ≤ MF)
    (hb1 : ∀ p ∈ ball (0 : R2) 1, |dir1 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hb2 : ∀ p ∈ ball (0 : R2) 1, |dir2 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hA_c : ContinuousOn (fun p : ℝ × ℝ => s4_A θ p.1 p.2) (Icc δ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), (s4_A θ 1 α - s4_A θ δ α)) ≤ 4 * Real.pi * MF * δ := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hA1 : ∀ α : ℝ, s4_A θ 1 α = 0 := fun α => by
    simp only [s4_A, s4_P, s4_Q, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, mul_zero]
  have hAδ_c : ContinuousOn (fun α : ℝ => -s4_A θ δ α) (Icc 0 (2 * Real.pi)) :=
    (continuousOn_slice_snd hA_c (left_mem_Icc.mpr (by linarith))).neg
  have hEqA : (∫ α in (0 : ℝ)..(2 * Real.pi), (s4_A θ 1 α - s4_A θ δ α)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (-s4_A θ δ α) := by
    apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [hA1 α, zero_sub]
  rw [hEqA]
  calc (∫ α in (0 : ℝ)..(2 * Real.pi), (-s4_A θ δ α))
      ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (2 * MF * δ) := by
        apply intervalIntegral.integral_mono_on h2pi (hAδ_c.intervalIntegrable_of_Icc h2pi) intervalIntegrable_const
        intro α _
        have hmem : polarPt δ α ∈ ball (0 : R2) 1 := polarPt_mem_ball hδ0.le (by linarith)
        have h1 := hb1 (polarPt δ α) hmem
        have h2 := hb2 (polarPt δ α) hmem
        rw [norm_polarPt, abs_of_pos hδ0] at h1 h2
        have h1mδ : 0 < 1 - δ := by linarith
        have hs1_m : s4_s1 θ δ α ∈ Icc (-1 : ℝ) 1 := by
          rw [mem_Icc, ← abs_le, s4_s1, abs_mul, abs_of_pos h1mδ]
          exact (mul_le_mul_of_nonneg_left h1 h1mδ.le).trans_eq (mul_one_div_cancel h1mδ.ne')
        have hs2_m : s4_s2 θ δ α ∈ Icc (-1 : ℝ) 1 := by
          rw [mem_Icc, ← abs_le, s4_s2, abs_mul, abs_of_pos h1mδ]
          exact (mul_le_mul_of_nonneg_left h2 h1mδ.le).trans_eq (mul_one_div_cancel h1mδ.ne')
        have hF1 : |FEps (s4_s1 θ δ α)| ≤ MF := hMF _ hs1_m
        have hF2 : |FEps (s4_s2 θ δ α)| ≤ MF := hMF _ hs2_m
        have h1mδ2 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
        have hP_bd : |s4_P θ δ α| ≤ MF := by
          rw [s4_P, abs_mul, abs_of_nonneg (sq_nonneg _)]; nlinarith
        have hQ_bd : |s4_Q θ δ α| ≤ MF := by
          rw [s4_Q, abs_mul, abs_of_nonneg (sq_nonneg _)]; nlinarith
        have hsin : |Real.sin (s4_φ θ δ α)| ≤ 1 := Real.abs_sin_le_one _
        have hcos : |Real.cos (s4_φ θ δ α)| ≤ 1 := Real.abs_cos_le_one _
        have htri : |s4_P θ δ α * Real.sin (s4_φ θ δ α) - s4_Q θ δ α * Real.cos (s4_φ θ δ α)| ≤
            |s4_P θ δ α| * |Real.sin (s4_φ θ δ α)| + |s4_Q θ δ α| * |Real.cos (s4_φ θ δ α)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        have hsum : |s4_P θ δ α * Real.sin (s4_φ θ δ α) - s4_Q θ δ α * Real.cos (s4_φ θ δ α)| ≤ 2 * MF := by
          nlinarith [abs_nonneg (Real.sin (s4_φ θ δ α)), abs_nonneg (Real.cos (s4_φ θ δ α)),
            abs_nonneg (s4_P θ δ α), abs_nonneg (s4_Q θ δ α)]
        have hA_bd : |s4_A θ δ α| ≤ 2 * MF * δ := by
          rw [s4_A, abs_mul, abs_of_pos hδ0]; nlinarith
        exact (neg_le_abs _).trans hA_bd
    _ = 4 * Real.pi * MF * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma step4_energy_upper_bound {R : ℝ} (h1R : 1 < R) {θ : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hric1 : ∀ p ∈ ball (0 : R2) 1, dir2 θ (dir1 θ θ) p = (dir1 θ θ p) ^ 2)
    (hric2 : ∀ p ∈ ball (0 : R2) 1, dir1 θ (dir2 θ θ) p = -(dir2 θ θ p) ^ 2)
    (hb1 : ∀ p ∈ ball (0 : R2) 1, |dir1 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hb2 : ∀ p ∈ ball (0 : R2) 1, |dir2 θ θ p| ≤ 1 / (1 - ‖p‖))
    (hpt_bd : ∀ s1 s2 : ℝ, s1 ∈ Icc (-1 : ℝ) 1 → s2 ∈ Icc (-1 : ℝ) 1 →
      gEps s1 + gEps s2 + Real.sqrt (hEps s1 ^ 2 + hEps s2 ^ 2) ≤ 959 / 1000) :
    (∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)) ≤
      (Real.pi / 3) * (959 / 1000) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have ⟨_, hdx_θ_c, hdy_θ_c⟩ := contOn_polar_smooth h1R hθ
  obtain ⟨MF0, hMF0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_FEps.continuousOn : ContinuousOn FEps (Icc (-1 : ℝ) 1))
  let MF : ℝ := max MF0 0
  have hMF : ∀ s ∈ Icc (-1 : ℝ) 1, |FEps s| ≤ MF := fun s hs =>
    (by simpa [Real.norm_eq_abs] using hMF0 s hs : |FEps s| ≤ MF0).trans (le_max_left _ _)
  have hE_big_c : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) ^ 3 * p.1 * (dx θ (polarPt p.1 p.2) ^ 2 + dy θ (polarPt p.1 p.2) ^ 2))
      (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul continuous_fst.continuousOn).mul
      ((hdx_θ_c.pow 2).add (hdy_θ_c.pow 2))
  have hE_cont : ContinuousOn (fun r : ℝ => ∫ α in (0 : ℝ)..(2 * Real.pi),
      (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)) (Icc 0 1) :=
    continuousOn_intervalIntegral_prod h2pi hE_big_c
  refine integral_0_1_le_of_suffix_le hE_cont (C := 4 * Real.pi * MF) fun δ hδ0 hδ1 => ?_
  have ⟨hArBα_c, hA_c, hftc⟩ := step4_green_ftc h1R hθ hδ0 hδ1
  have hE_sub_c := hE_big_c.mono (Set.prod_mono (Icc_subset_Icc_left hδ0.le) Subset.rfl)
  have ho1 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi),
      (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)) volume δ 1 :=
    (continuousOn_intervalIntegral_prod h2pi hE_sub_c).intervalIntegrable_of_Icc (by linarith)
  have ho2 : IntervalIntegrable (fun r => ∫ α in (0 : ℝ)..(2 * Real.pi), (s4_Ar θ r α + s4_Bα θ r α)) volume δ 1 :=
    (continuousOn_intervalIntegral_prod h2pi hArBα_c).intervalIntegrable_of_Icc (by linarith)
  have hrhs_c : ContinuousOn (fun r : ℝ => (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r))) (Icc δ 1) := by
    fun_prop
  have hrhs_le : (∫ r in δ..1, (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r))) ≤
      (Real.pi / 3) * (959 / 1000) := by
    have h01 : (∫ r in (0 : ℝ)..1, (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r))) =
        (Real.pi / 3) * (959 / 1000) := by
      rw [intervalIntegral.integral_const_mul]
      have hpoly : (∫ r in (0 : ℝ)..1, r * (1 - r)) = 1 / 6 := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3) (r * (1 - r)) r := by
          intro r _
          have h := (((hasDerivAt_id' r).pow 2).div_const 2).sub (((hasDerivAt_id' r).pow 3).div_const 3)
          have hval : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1 / 2 - ((3 : ℕ) : ℝ) * r ^ (3 - 1) * 1 / 3 =
              r * (1 - r) := by push_cast; ring
          rw [hval] at h; exact h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun r : ℝ => r * (1 - r)).intervalIntegrable 0 1)]
        norm_num
      rw [hpoly]; ring
    have h0δ : 0 ≤ ∫ r in (0 : ℝ)..δ, (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r)) :=
      intervalIntegral.integral_nonneg hδ0.le fun r hr => by
        have : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (by linarith [hr.2])
        positivity
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := δ) (c := 1)
      ((by fun_prop : Continuous fun r : ℝ => (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r))).intervalIntegrable (μ := volume) 0 δ)
      ((by fun_prop : Continuous fun r : ℝ => (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r))).intervalIntegrable (μ := volume) δ 1)
    linarith
  have hint_diff : (∫ r in δ..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)) -
      (∫ r in δ..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (s4_Ar θ r α + s4_Bα θ r α)) ≤
      (Real.pi / 3) * (959 / 1000) := by
    rw [← intervalIntegral.integral_sub ho1 ho2]
    refine (intervalIntegral.integral_mono_on (by linarith) (ho1.sub ho2) (hrhs_c.intervalIntegrable_of_Icc (by linarith)) ?_).trans hrhs_le
    intro r hr
    have hi1 : IntervalIntegrable (fun α => (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)) volume 0 (2 * Real.pi) :=
      (continuousOn_slice_snd hE_sub_c hr).intervalIntegrable_of_Icc h2pi
    have hi2 : IntervalIntegrable (fun α => s4_Ar θ r α + s4_Bα θ r α) volume 0 (2 * Real.pi) :=
      (continuousOn_slice_snd hArBα_c hr).intervalIntegrable_of_Icc h2pi
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc (∫ α in (0 : ℝ)..(2 * Real.pi),
            ((1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) - (s4_Ar θ r α + s4_Bα θ r α)))
        ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), (959 / 1000 : ℝ) * (r * (1 - r)) :=
          intervalIntegral.integral_mono_on h2pi (hi1.sub hi2) intervalIntegrable_const
            (fun α _ => step4_pointwise_le hric1 hric2 hb1 hb2 hpt_bd (by linarith [hr.1]) hr.2)
      _ = (959 / 1000 : ℝ) * (2 * Real.pi) * (r * (1 - r)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbd_δ : (∫ r in δ..1, ∫ α in (0 : ℝ)..(2 * Real.pi), (s4_Ar θ r α + s4_Bα θ r α)) ≤ 4 * Real.pi * MF * δ := by
    rw [hftc]
    exact step4_boundary_le hδ0 hδ1 (le_max_right _ _) hMF hb1 hb2 hA_c
  linarith

/-! ### Step 5: Wirtinger + Direct L^2 Square-Completion + 4D Calibration Lower Bound -/


private lemma hasDerivAt_poly_helpers (r : ℝ) :
    HasDerivAt gFn (gDerivFn r) r ∧
    HasDerivAt hFn (hDerivFn r) r ∧
    HasDerivAt betaFn (betaDerivFn r) r ∧
    HasDerivAt gamFn (gamDerivFn r) r := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id' r
  have h1mr : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub hid
    have hval : (0 : ℝ) - 1 = -1 := by ring
    rw [hval] at h; exact h
  have h1mr2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - r)) r := by
    have h := h1mr.pow 2
    have hval : ((2 : ℕ) : ℝ) * (1 - r) ^ (2 - 1) * (-1) = -2 * (1 - r) := by push_cast; ring
    rw [hval] at h; exact h
  have h1mr3 : HasDerivAt (fun s : ℝ => (1 - s) ^ 3) (-3 * (1 - r) ^ 2) r := by
    have h := h1mr.pow 3
    have hval : ((3 : ℕ) : ℝ) * (1 - r) ^ (3 - 1) * (-1) = -3 * (1 - r) ^ 2 := by push_cast; ring
    rw [hval] at h; exact h
  have hr2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    have h := hid.pow 2
    have hval : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1 = 2 * r := by push_cast; ring
    rw [hval] at h; exact h
  have hr3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
    have h := hid.pow 3
    have hval : ((3 : ℕ) : ℝ) * r ^ (3 - 1) * 1 = 3 * r ^ 2 := by push_cast; ring
    rw [hval] at h; exact h
  have hq : HasDerivAt qFn ((114 / 100 : ℝ) - 2 * (89 / 100) * r + 3 * (473 / 100) * r ^ 2) r := by
    have h := (((hasDerivAt_const r (1 : ℝ)).add (hid.const_mul (114 / 100 : ℝ))).sub
      (hr2.const_mul (89 / 100 : ℝ))).add (hr3.const_mul (473 / 100 : ℝ))
    have hval : 0 + (114 / 100 : ℝ) * 1 - (89 / 100) * (2 * r) + (473 / 100) * (3 * r ^ 2) =
        (114 / 100 : ℝ) - 2 * (89 / 100) * r + 3 * (473 / 100) * r ^ 2 := by ring
    rw [hval] at h; exact h
  have hs : HasDerivAt sFn (-(56 / 100 : ℝ) - 2 * (36 / 100) * r) r := by
    have h := ((hasDerivAt_const r (-(33 / 100 : ℝ))).sub (hid.const_mul (56 / 100 : ℝ))).sub
      (hr2.const_mul (36 / 100 : ℝ))
    have hval : 0 - (56 / 100 : ℝ) * 1 - (36 / 100) * (2 * r) = -(56 / 100 : ℝ) - 2 * (36 / 100) * r := by ring
    rw [hval] at h; exact h
  have hb : HasDerivAt bFn (-(35 / 100 : ℝ) - 2 * (650 / 100) * r) r := by
    have h := ((hasDerivAt_const r (-(322 / 100 : ℝ))).sub (hid.const_mul (35 / 100 : ℝ))).sub
      (hr2.const_mul (650 / 100 : ℝ))
    have hval : 0 - (35 / 100 : ℝ) * 1 - (650 / 100) * (2 * r) = -(35 / 100 : ℝ) - 2 * (650 / 100) * r := by ring
    rw [hval] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1mr3.mul hq
  · exact h1mr3.mul hs
  · have h12r : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 * s) (-2 * (1 - r) * r + (1 - r) ^ 2) r := by
      have h := h1mr2.mul hid
      have hval : -2 * (1 - r) * r + (1 - r) ^ 2 * 1 = -2 * (1 - r) * r + (1 - r) ^ 2 := by ring
      rw [hval] at h; exact h
    exact h12r.mul hb
  · have h := (((hasDerivAt_const r (225 / 100 : ℝ)).sub (hid.const_mul (540 / 100 : ℝ))).add
      (hr2.const_mul (106 / 100 : ℝ))).sub (hr3.const_mul (69 / 100 : ℝ))
    have hval : 0 - (540 / 100 : ℝ) * 1 + (106 / 100) * (2 * r) - (69 / 100) * (3 * r ^ 2) = gamDerivFn r := by
      simp only [gamDerivFn]; ring
    rw [hval] at h; exact h

private lemma continuousOn_memLp_two {a b : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MeasureTheory.MemLp.of_bound hmeas C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

lemma wirtinger_circle {f f' : ℝ → ℂ}
    (hderiv : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' α) α)
    (hper : f (2 * Real.pi) = f 0)
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) (2 * Real.pi))) :
    ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f α‖ ^ 2) -
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), f α‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f' α‖ ^ 2 := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)) :=
    fun α hα => (hderiv α hα).continuousAt.continuousWithinAt
  have hsf := hasSum_sq_fourierCoeffOn hab (continuousOn_memLp_two hf_cont)
  have hsf' := hasSum_sq_fourierCoeffOn hab (continuousOn_memLp_two hf'_cont)
  have hc0 : fourierCoeffOn hab f 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), f α := by
    rw [fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul]
  have hcn : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeffOn hab f n‖ ^ 2 ≤ ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n hn
    have hfd := fourierCoeffOn_of_hasDerivAt hab hn
      (fun x hx => hderiv x (by rwa [Set.uIcc_of_le hab.le] at hx))
      (hf'_cont.intervalIntegrable_of_Icc hab.le)
    rw [hper, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hfd
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := hab
      exact_mod_cast this.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hsimp : fourierCoeffOn hab f n = (1 / (Complex.I * (n : ℂ))) * fourierCoeffOn hab f' n := by
      rw [hfd]
      push_cast
      field_simp [h2pi_ne, hn_ne, Complex.I_ne_zero]
    rw [hsimp, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hdiv1 : 1 / |(n : ℝ)| ≤ 1 := (div_le_one (by linarith)).mpr hn1
    have hle : 1 / |(n : ℝ)| * ‖fourierCoeffOn hab f' n‖ ≤ 1 * ‖fourierCoeffOn hab f' n‖ :=
      mul_le_mul_of_nonneg_right hdiv1 (norm_nonneg _)
    rw [one_mul] at hle
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hsplit := hsf.summable.tsum_eq_add_tsum_ite (0 : ℤ)
  have hsum_f : (∑' i : ℤ, ‖fourierCoeffOn hab f i‖ ^ 2) =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f α‖ ^ 2 := by
    simpa [sub_zero, one_div, smul_eq_mul] using hsf.tsum_eq
  have hsum_f' : (∑' i : ℤ, ‖fourierCoeffOn hab f' i‖ ^ 2) =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f' α‖ ^ 2 := by
    simpa [sub_zero, one_div, smul_eq_mul] using hsf'.tsum_eq
  have hsumm_ite : Summable (fun i : ℤ => if i = 0 then (0 : ℝ) else ‖fourierCoeffOn hab f i‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => ?_) hsf.summable
    split_ifs
    · positivity
    · exact le_rfl
  have hle_tsum : (∑' i : ℤ, if i = 0 then (0 : ℝ) else ‖fourierCoeffOn hab f i‖ ^ 2) ≤
      ∑' i : ℤ, ‖fourierCoeffOn hab f' i‖ ^ 2 := by
    apply hsumm_ite.tsum_le_tsum _ hsf'.summable
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact hcn i hi
  rw [hsum_f, hc0] at hsplit
  rw [hsum_f'] at hle_tsum
  linarith

lemma radial_L2_lower_bound {u ur : ℝ → ℂ} {Abar pbar qbar : ℝ}
    (hA : 0 < Abar)
    (hu_c : ContinuousOn u (Icc (0 : ℝ) (2 * Real.pi)))
    (hur_c : ContinuousOn ur (Icc (0 : ℝ) (2 * Real.pi)))
    (hu_norm : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), ‖u α‖ = 1)
    (horth : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), (ur α * star (u α)).re = 0) :
    let u0 : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), u α
    let u0' : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), ur α
    pbar * u0'.re + qbar * u0'.im -
        (pbar ^ 2 + qbar ^ 2 - (u0.re * pbar + u0.im * qbar) ^ 2) / (4 * Abar) ≤
      Abar * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α‖ ^ 2) := by
  intro u0 u0'
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let μ : ℝ := u0.re * pbar + u0.im * qbar
  let v : ℂ := ((pbar - μ * u0.re : ℝ) : ℂ) + Complex.I * ((qbar - μ * u0.im : ℝ) : ℂ)
  let c0 : ℂ := v + (μ : ℂ) * u0
  let w : ℝ → ℂ := fun α => c0 - (μ : ℂ) * u α
  have hw_c : ContinuousOn w (Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_const.sub (continuousOn_const.mul hu_c)
  have hnonneg : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α - ((1 / (2 * Abar) : ℝ) : ℂ) * w α‖ ^ 2 :=
    intervalIntegral.integral_nonneg h2pi fun α _ => sq_nonneg _
  have hexp_pt : ∀ α : ℝ,
      ‖ur α - ((1 / (2 * Abar) : ℝ) : ℂ) * w α‖ ^ 2 =
        ‖ur α‖ ^ 2 - (1 / Abar) * (ur α * star (w α)).re + (1 / (4 * Abar ^ 2)) * ‖w α‖ ^ 2 := by
    intro α
    have hnorm : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a * star b).re + ‖b‖ ^ 2 := by
      intro a b
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.normSq_apply]
      simp [Complex.star_def]
      ring
    rw [hnorm (ur α) (((1 / (2 * Abar) : ℝ) : ℂ) * w α), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Abar))]
    have hstar : star (((1 / (2 * Abar) : ℝ) : ℂ) * w α) = ((1 / (2 * Abar) : ℝ) : ℂ) * star (w α) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
    rw [hstar]
    have hre : (ur α * (((1 / (2 * Abar) : ℝ) : ℂ) * star (w α))).re =
        (1 / (2 * Abar)) * (ur α * star (w α)).re := by
      rw [← mul_assoc, mul_comm (ur α), mul_assoc, Complex.re_ofReal_mul]
    rw [hre]
    field_simp [hA.ne']
    ring
  -- Integrals of the three pieces:
  have h_cross : (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re =
      pbar * u0'.re + qbar * u0'.im := by
    have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), (ur α * star (w α)).re = (ur α * star c0).re := by
      intro α hα
      have hst : star (w α) = star c0 - (μ : ℂ) * star (u α) := by
        have hst_μ : star (μ : ℂ) = (μ : ℂ) := by simp
        simp only [w, star_sub, star_mul', hst_μ, mul_comm]
      rw [hst, mul_sub, Complex.sub_re]
      have h2 : (ur α * ((μ : ℂ) * star (u α))).re = 0 := by
        rw [← mul_assoc, mul_comm (ur α), mul_assoc, Complex.re_ofReal_mul, horth α hα, mul_zero]
      rw [h2, sub_zero]
    have hEq : (∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star c0).re := by
      apply intervalIntegral.integral_congr; intro α hα; rw [Set.uIcc_of_le h2pi] at hα
      exact hpt α hα
    rw [hEq]
    have hcomm : (∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star c0).re) =
        (∫ α in (0 : ℝ)..(2 * Real.pi), ur α * star c0).re :=
      Complex.reCLM.intervalIntegral_comp_comm ((hur_c.mul continuousOn_const).intervalIntegrable_of_Icc h2pi)
    have hmul := intervalIntegral.integral_mul_const (μ := volume) (star c0) (f := ur) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [hcomm, hmul]
    have h1 : (1 / (2 * Real.pi)) * ((∫ α in (0 : ℝ)..(2 * Real.pi), ur α) * star c0).re =
        (u0' * star c0).re := by
      have : u0' * star c0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((∫ α in (0 : ℝ)..(2 * Real.pi), ur α) * star c0) := by
        simp only [u0']; ring
      rw [this, Complex.re_ofReal_mul]
    rw [h1]
    have hc0_re : c0.re = pbar := by simp [c0, v]
    have hc0_im : c0.im = qbar := by simp [c0, v]
    simp [Complex.mul_re, hc0_re, hc0_im]; ring
  have h_wsq : (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2 =
      pbar ^ 2 + qbar ^ 2 - μ ^ 2 := by
    have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖w α‖ ^ 2 = ‖v‖ ^ 2 - 2 * μ * (v * star (u α - u0)).re + μ ^ 2 * ‖u α - u0‖ ^ 2 := by
      intro α _
      have hwv : w α = v - (μ : ℂ) * (u α - u0) := by simp only [w, c0]; ring
      rw [hwv, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.normSq_apply]
      simp [Complex.star_def]; ring
    have hpt2 : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖u α - u0‖ ^ 2 = 1 - 2 * (u α * star u0).re + ‖u0‖ ^ 2 := by
      intro α hα
      have hu1 := hu_norm α hα
      have hns : Complex.normSq (u α) = 1 := by rw [← Complex.sq_norm, hu1]; norm_num
      rw [Complex.normSq_apply] at hns
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith
    have h_mean_u0 : (∫ α in (0 : ℝ)..(2 * Real.pi), (u α * star u0).re) = 2 * Real.pi * ‖u0‖ ^ 2 := by
      have hcomm : (∫ α in (0 : ℝ)..(2 * Real.pi), (u α * star u0).re) =
          (∫ α in (0 : ℝ)..(2 * Real.pi), u α * star u0).re :=
        Complex.reCLM.intervalIntegral_comp_comm ((hu_c.mul continuousOn_const).intervalIntegrable_of_Icc h2pi)
      rw [hcomm, intervalIntegral.integral_mul_const]
      have hu_eq : (∫ α in (0 : ℝ)..(2 * Real.pi), u α) = ((2 * Real.pi : ℝ) : ℂ) * u0 := by
        simp only [u0]; rw [← mul_assoc]
        have : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel h2pi_pos.ne', Complex.ofReal_one]
        rw [this, one_mul]
      rw [hu_eq, mul_assoc, Complex.re_ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re]
    have h_mean_v : (∫ α in (0 : ℝ)..(2 * Real.pi), (v * star (u α - u0)).re) = 0 := by
      have hcon : ContinuousOn (fun α : ℝ => v * star (u α - u0)) (Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn (hu_c.sub continuousOn_const))
      have hcomm : (∫ α in (0 : ℝ)..(2 * Real.pi), (v * star (u α - u0)).re) =
          (∫ α in (0 : ℝ)..(2 * Real.pi), v * star (u α - u0)).re :=
        Complex.reCLM.intervalIntegral_comp_comm (hcon.intervalIntegrable_of_Icc h2pi)
      rw [hcomm, intervalIntegral.integral_const_mul]
      have hconj : (∫ α in (0 : ℝ)..(2 * Real.pi), star (u α - u0)) =
          star (∫ α in (0 : ℝ)..(2 * Real.pi), (u α - u0)) :=
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
          ((hu_c.sub continuousOn_const).intervalIntegrable_of_Icc h2pi)
      have hzero : (∫ α in (0 : ℝ)..(2 * Real.pi), (u α - u0)) = 0 := by
        rw [intervalIntegral.integral_sub (hu_c.intervalIntegrable_of_Icc h2pi) intervalIntegrable_const,
          intervalIntegral.integral_const, Complex.real_smul]
        simp only [u0, sub_zero]
        have : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel h2pi_pos.ne', Complex.ofReal_one]
        rw [← mul_assoc, this, one_mul, sub_self]
      rw [hconj, hzero, star_zero, mul_zero, Complex.zero_re]
    have hint_w : (∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2) =
        2 * Real.pi * (‖v‖ ^ 2 + μ ^ 2 * (1 - ‖u0‖ ^ 2)) := by
      have h1 : (∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2) =
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((‖v‖ ^ 2 + μ ^ 2 * (1 + ‖u0‖ ^ 2)) - 2 * μ * (v * star (u α - u0)).re -
              2 * μ ^ 2 * (u α * star u0).re) := by
        apply intervalIntegral.integral_congr; intro α hα; rw [Set.uIcc_of_le h2pi] at hα
        dsimp only
        rw [hpt α hα, hpt2 α hα]; ring
      rw [h1]
      have hcA : IntervalIntegrable (fun α : ℝ => 2 * μ * (v * star (u α - u0)).re) volume 0 (2 * Real.pi) :=
        (continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn (hu_c.sub continuousOn_const))))).intervalIntegrable_of_Icc h2pi
      have hcB : IntervalIntegrable (fun α : ℝ => 2 * μ ^ 2 * (u α * star u0).re) volume 0 (2 * Real.pi) :=
        (continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn
          (hu_c.mul continuousOn_const))).intervalIntegrable_of_Icc h2pi
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hcA) hcB,
        intervalIntegral.integral_sub intervalIntegrable_const hcA,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, h_mean_v, mul_zero,
        intervalIntegral.integral_const_mul, h_mean_u0]
      ring
    rw [hint_w]
    have hvsq : ‖v‖ ^ 2 = (pbar - μ * u0.re) ^ 2 + (qbar - μ * u0.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [v]; ring
    have hu0sq : ‖u0‖ ^ 2 = u0.re ^ 2 + u0.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hvsq, hu0sq]
    field_simp [h2pi_pos.ne']
    simp only [μ]; ring
  -- Combine into the final inequality!
  have hsplit : (∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α - ((1 / (2 * Abar) : ℝ) : ℂ) * w α‖ ^ 2) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α‖ ^ 2) -
        (1 / Abar) * (∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re) +
        (1 / (4 * Abar ^ 2)) * (∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2) := by
    have hEq : (∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α - ((1 / (2 * Abar) : ℝ) : ℂ) * w α‖ ^ 2) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          (‖ur α‖ ^ 2 - (1 / Abar) * (ur α * star (w α)).re + (1 / (4 * Abar ^ 2)) * ‖w α‖ ^ 2) := by
      apply intervalIntegral.integral_congr; intro α _; exact hexp_pt α
    rw [hEq]
    have hi1 : IntervalIntegrable (fun α => ‖ur α‖ ^ 2) volume 0 (2 * Real.pi) :=
      ((continuous_norm.comp_continuousOn hur_c).pow 2).intervalIntegrable_of_Icc h2pi
    have hi2 : IntervalIntegrable (fun α => (1 / Abar) * (ur α * star (w α)).re) volume 0 (2 * Real.pi) :=
      (continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn
        (hur_c.mul (Complex.conjCLE.continuous.comp_continuousOn hw_c)))).intervalIntegrable_of_Icc h2pi
    have hi3 : IntervalIntegrable (fun α => (1 / (4 * Abar ^ 2)) * ‖w α‖ ^ 2) volume 0 (2 * Real.pi) :=
      (continuousOn_const.mul ((continuous_norm.comp_continuousOn hw_c).pow 2)).intervalIntegrable_of_Icc h2pi
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hnonneg
  have hscaled : 0 ≤ (Abar / (2 * Real.pi)) *
      ((∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α‖ ^ 2) -
        (1 / Abar) * (∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re) +
        (1 / (4 * Abar ^ 2)) * (∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2)) :=
    mul_nonneg (by positivity) hnonneg
  have halg : (Abar / (2 * Real.pi)) *
      ((∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α‖ ^ 2) -
        (1 / Abar) * (∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re) +
        (1 / (4 * Abar ^ 2)) * (∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2)) =
      Abar * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur α‖ ^ 2) -
        ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), (ur α * star (w α)).re) +
        (1 / (4 * Abar)) * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖w α‖ ^ 2) := by
    field_simp [hA.ne', h2pi_pos.ne']
  rw [halg, h_cross, h_wsq] at hscaled
  simp only [μ, one_div_mul_eq_div] at hscaled ⊢
  linarith

private lemma psi_algebraic_identity {r x y Z x' y' : ℝ} (hr0 : r ≠ 0) (hr1 : 1 - r ≠ 0) :
    let pbar := -gFn r
    let qbar := 2 * hFn r * y + betaFn r * Z
    let Vbar' := -gDerivFn r * x - gFn r * x' + hDerivFn r * y ^ 2 + 2 * hFn r * y * y' +
      betaDerivFn r * y * Z + betaFn r * y' * Z + betaFn r * y * (y * wFn r) +
      gamDerivFn r * Z ^ 2 + 2 * gamFn r * Z * (y * wFn r)
    (1 - r) ^ 3 / (2 * r) * (1 - x ^ 2 - y ^ 2) +
      (pbar * x' + qbar * y' - (pbar ^ 2 + qbar ^ 2 - (x * pbar + y * qbar) ^ 2) / (2 * (1 - r) ^ 3 * r)) +
      tlam * wFn r * x - Vbar' = PsiFn r x y Z := by
  intro pbar qbar Vbar'
  simp only [PsiFn, a0Fn, a1Fn, PFn, CZFn, pbar, qbar, Vbar', gFn, hFn, betaFn]
  field_simp [hr0, hr1]
  ring

private lemma integral_0_1_ge_of_inner_ge {F1 F2 : ℝ → ℝ}
    (hF1 : ContinuousOn F1 (Icc (0 : ℝ) 1))
    (hF2 : IntervalIntegrable F2 volume 0 1)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc (0 : ℝ) 1))
    (hge : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      (∫ r in δ..(1 - δ), F2 r) + (V (1 - δ) - V δ) ≤ ∫ r in δ..(1 - δ), F1 r) :
    (∫ r in (0 : ℝ)..1, F2 r) + (V 1 - V 0) ≤ ∫ r in (0 : ℝ)..1, F1 r := by
  have hint1 : IntegrableOn F1 (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]; exact hF1.integrableOn_Icc
  have hint2 : IntegrableOn F2 (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hF2
  have hc1 : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, F1 r) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint1
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hc2 : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, F2 r) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint2
    rwa [Set.uIcc_of_le zero_le_one] at h
  have h0_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 5 : ℝ)) atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
      have hEq : (fun n : ℕ => (1 : ℝ) / (n + 5 : ℝ)) =
          ((fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ∘ fun n : ℕ => n + 4) := by
        ext n; simp only [Function.comp_apply]; push_cast; ring
      rw [hEq]; exact hcomp
    · filter_upwards with n
      have hpos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
      exact ⟨(div_pos one_pos hpos).le, (div_le_one hpos).mpr (by linarith)⟩
  have h1_tend : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 5 : ℝ)) atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using tendsto_const_nhds.sub (tendsto_nhds_of_tendsto_nhdsWithin h0_tend)
    · filter_upwards with n
      have hpos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
      exact ⟨by linarith [(div_le_one hpos).mpr (by linarith : (1 : ℝ) ≤ n + 5)],
        by linarith [div_pos one_pos hpos]⟩
  have hsplit_int : ∀ (G : ℝ → ℝ), IntervalIntegrable G volume 0 1 →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        (∫ r in δ..(1 - δ), G r) = (∫ r in (0 : ℝ)..(1 - δ), G r) - ∫ r in (0 : ℝ)..δ, G r := by
    intro G hG δ hδ0 hδ1
    have h1 : IntervalIntegrable G volume 0 δ := hG.mono_set (by rw [Set.uIcc_of_le hδ0.le, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by linarith))
    have h2 : IntervalIntegrable G volume δ (1 - δ) := hG.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hδ0.le (by linarith))
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hlim1 : Tendsto (fun n : ℕ => ∫ r in (1 / (n + 5 : ℝ))..(1 - 1 / (n + 5 : ℝ)), F1 r)
      atTop (𝓝 (∫ r in (0 : ℝ)..1, F1 r)) := by
    have ha := (hc1 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1_tend
    have hb := (hc1 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h0_tend
    have hsub := ha.sub hb
    simp only [intervalIntegral.integral_same, sub_zero] at hsub
    refine hsub.congr fun n => ?_
    have hpos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
    have hδ0 : 0 < (1 : ℝ) / (n + 5 : ℝ) := div_pos one_pos hpos
    have hδ1 : (1 : ℝ) / (n + 5 : ℝ) < 1 / 4 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
    exact (hsplit_int F1 (hF1.intervalIntegrable_of_Icc zero_le_one) _ hδ0 hδ1).symm
  have hlim2 : Tendsto (fun n : ℕ => (∫ r in (1 / (n + 5 : ℝ))..(1 - 1 / (n + 5 : ℝ)), F2 r) +
        (V (1 - 1 / (n + 5 : ℝ)) - V (1 / (n + 5 : ℝ))))
      atTop (𝓝 ((∫ r in (0 : ℝ)..1, F2 r) + (V 1 - V 0))) := by
    have ha := (hc2 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1_tend
    have hb := (hc2 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h0_tend
    have hsub := ha.sub hb
    simp only [intervalIntegral.integral_same, sub_zero] at hsub
    have hF2_lim : Tendsto (fun n : ℕ => ∫ r in (1 / (n + 5 : ℝ))..(1 - 1 / (n + 5 : ℝ)), F2 r)
        atTop (𝓝 (∫ r in (0 : ℝ)..1, F2 r)) := by
      refine hsub.congr fun n => ?_
      have hpos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
      have hδ0 : 0 < (1 : ℝ) / (n + 5 : ℝ) := div_pos one_pos hpos
      have hδ1 : (1 : ℝ) / (n + 5 : ℝ) < 1 / 4 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
      exact (hsplit_int F2 hF2 _ hδ0 hδ1).symm
    have hV1 := (hV 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1_tend
    have hV0 := (hV 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h0_tend
    exact hF2_lim.add (hV1.sub hV0)
  refine le_of_tendsto_of_tendsto hlim2 hlim1 ?_
  filter_upwards with n
  have hpos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
  have hδ0 : 0 < (1 : ℝ) / (n + 5 : ℝ) := div_pos one_pos hpos
  have hδ1 : (1 : ℝ) / (n + 5 : ℝ) < 1 / 4 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
  exact hge _ hδ0 hδ1

lemma step5_calibration_lower_bound {R : ℝ} (h1R : 1 < R) {θ : R2 → ℝ}
    (hθ : ContDiffOn ℝ Cinf θ (ball (0 : R2) R))
    (hθ0 : θ 0 = 0)
    (hθ_bd : ∀ p ∈ ball (0 : R2) 1, |θ p| ≤ Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)))
    {phiFn : ℝ → ℝ}
    (hphi_int : IntervalIntegrable phiFn volume 0 1)
    (hphi_le : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x y Z : ℝ, LFn r ≤ x → x ^ 2 + y ^ 2 ≤ 1 → phiFn r ≤ PsiFn r x y Z) :
    let I_C : ℂ := (2 / (Real.pi : ℂ)) * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))
    Real.pi * (1 + (∫ r in (0 : ℝ)..1, phiFn r) - tlam * |I_C.re| - (278 / 100) * I_C.im ^ 2) ≤
      ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
        (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) := by
  intro I_C
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpol_cont : ContinuousOn (fun p : ℝ × ℝ => polarPt p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn; unfold polarPt; fun_prop
  have hpol_maps : MapsTo (fun p : ℝ × ℝ => polarPt p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : R2) R) :=
    fun p hp => polarPt_mem_ball hp.1.1 (by linarith [hp.1.2])
  have hθ_c : ContinuousOn (fun p : ℝ × ℝ => θ (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    hθ.continuousOn.comp hpol_cont hpol_maps
  have hdx_θ_c : ContinuousOn (fun p : ℝ × ℝ => dx θ (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((ContinuousLinearMap.apply ℝ ℝ vx).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hθ)).continuousOn.comp
      hpol_cont hpol_maps
  have hdy_θ_c : ContinuousOn (fun p : ℝ × ℝ => dy θ (polarPt p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((ContinuousLinearMap.apply ℝ ℝ vy).contDiff.comp_contDiffOn (contDiffOn_fderiv_ball hθ)).continuousOn.comp
      hpol_cont hpol_maps
  let u : ℝ → ℝ → ℂ := fun r α => Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))
  let θr : ℝ → ℝ → ℝ := fun r α => Real.cos α * dx θ (polarPt r α) + Real.sin α * dy θ (polarPt r α)
  let θα : ℝ → ℝ → ℝ := fun r α => (-r * Real.sin α) * dx θ (polarPt r α) + (r * Real.cos α) * dy θ (polarPt r α)
  let ur : ℝ → ℝ → ℂ := fun r α => 2 * Complex.I * (θr r α : ℂ) * u r α
  let uα : ℝ → ℝ → ℂ := fun r α => 2 * Complex.I * (θα r α : ℂ) * u r α
  have hu_c : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_c))
  have hθr_c : ContinuousOn (fun p : ℝ × ℝ => θr p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hdx_θ_c).add
      ((Real.continuous_sin.comp continuous_snd).continuousOn.mul hdy_θ_c)
  have hθα_c : ContinuousOn (fun p : ℝ × ℝ => θα p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd)).continuousOn).mul hdx_θ_c).add
      (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).continuousOn).mul hdy_θ_c)
  have hur_c : ContinuousOn (fun p : ℝ × ℝ => ur p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθr_c)).mul hu_c
  have huα_c : ContinuousOn (fun p : ℝ × ℝ => uα p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθα_c)).mul hu_c
  have hu_norm : ∀ r α, ‖u r α‖ = 1 := fun r α => by
    have : 2 * Complex.I * (θ (polarPt r α) : ℂ) = Complex.I * ((2 * θ (polarPt r α) : ℝ) : ℂ) := by push_cast; ring
    simp only [u, this, Complex.norm_exp_I_mul_ofReal]
  have hur_d : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun s => u s α) (ur r α) r := by
    intro r hr α
    have hθd := hasDerivAt_comp_polar_r hθ hr.1 (by linarith [hr.2]) (α := α)
    have hθd' : HasDerivAt (fun s => θ (polarPt s α)) (θr r α) r := by
      have hval : Real.cos α • dx θ (polarPt r α) + Real.sin α • dy θ (polarPt r α) = θr r α := by simp [θr, smul_eq_mul]
      rw [hval] at hθd; exact hθd
    have hC : HasDerivAt (fun s => 2 * Complex.I * (θ (polarPt s α) : ℂ)) (2 * Complex.I * (θr r α : ℂ)) r := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hθd').const_mul (2 * Complex.I)
      exact h
    have he := hC.cexp
    have hval : u r α * (2 * Complex.I * (θr r α : ℂ)) = ur r α := by simp only [ur]; ring
    rw [hval] at he; exact he
  have huα_d : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α, HasDerivAt (fun β => u r β) (uα r α) α := by
    intro r hr α
    have hθd := hasDerivAt_comp_polar_α hθ hr.1 (by linarith [hr.2]) (α := α)
    have hθd' : HasDerivAt (fun β => θ (polarPt r β)) (θα r α) α := by
      have hval : (-r * Real.sin α) • dx θ (polarPt r α) + (r * Real.cos α) • dy θ (polarPt r α) = θα r α := by simp [θα, smul_eq_mul]
      rw [hval] at hθd; exact hθd
    have hC : HasDerivAt (fun β => 2 * Complex.I * (θ (polarPt r β) : ℂ)) (2 * Complex.I * (θα r α : ℂ)) α :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α hθd').const_mul (2 * Complex.I)
    have he := hC.cexp
    have hval : u r α * (2 * Complex.I * (θα r α : ℂ)) = uα r α := by simp only [uα]; ring
    rw [hval] at he; exact he
  -- Circle mean u0(r) = x(r) + i y(r), its derivative u0'(r), and Z(r)
  let u0 : ℝ → ℂ := fun r => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), u r α
  let u0' : ℝ → ℂ := fun r => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), ur r α
  let x : ℝ → ℝ := fun r => (u0 r).re
  let y : ℝ → ℝ := fun r => (u0 r).im
  let Z : ℝ → ℝ := fun r => ∫ τ in (0 : ℝ)..r, y τ * wFn τ
  have hu0_c : ContinuousOn u0 (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_intervalIntegral_prod h2pi hu_c)
  have hu0'_c : ContinuousOn u0' (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_intervalIntegral_prod h2pi hur_c)
  have hx_c : ContinuousOn x (Icc 0 1) := Complex.reCLM.continuous.comp_continuousOn hu0_c
  have hy_c : ContinuousOn y (Icc 0 1) := Complex.imCLM.continuous.comp_continuousOn hu0_c
  have hw_c : Continuous wFn := by unfold wFn; fun_prop
  have hZ_c : ContinuousOn Z (Icc 0 1) := by
    have hint : IntegrableOn (fun τ => y τ * wFn τ) (Set.uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (hy_c.mul hw_c.continuousOn).integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint
    rwa [Set.uIcc_of_le zero_le_one] at h
  -- Differentiate u0 via Fubini + 1D FTC (zero dominated convergence!):
  have hu0_eq_int : ∀ r ∈ Icc (0 : ℝ) 1, u0 r = u0 0 + ∫ s in (0 : ℝ)..r, u0' s := by
    intro r hr
    have hsub : u0 r - u0 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), (u r α - u 0 α) := by
      simp only [u0]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        ((continuousOn_slice_snd hu_c hr).intervalIntegrable_of_Icc h2pi)
        ((continuousOn_slice_snd hu_c (left_mem_Icc.mpr zero_le_one)).intervalIntegrable_of_Icc h2pi)]
    have hftc_r : (∫ α in (0 : ℝ)..(2 * Real.pi), (u r α - u 0 α)) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..r, ur s α := by
      apply intervalIntegral.integral_congr; intro α hα; rw [Set.uIcc_of_le h2pi] at hα
      have hint_s : IntervalIntegrable (fun s => ur s α) volume 0 r :=
        ((hur_c.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨hs.1, hs.2.trans hr.2⟩, hα⟩)).intervalIntegrable_of_Icc hr.1)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hur_d s (by rw [Set.uIcc_of_le hr.1] at hs; exact ⟨hs.1, hs.2.trans hr.2⟩) α) hint_s).symm
    have hswap := intervalIntegral_swap_continuous hr.1 h2pi
      (hur_c.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
    rw [hftc_r, ← hswap, ← intervalIntegral.integral_const_mul] at hsub
    have : u0 r = u0 0 + (u0 r - u0 0) := by ring
    rw [this, hsub]
  have hu0_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u0 (u0' r) r := by
    intro r hr
    have hint : IntervalIntegrable u0' volume 0 r :=
      (hu0'_c.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hca : ContinuousAt u0' r := hu0'_c.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hmeas := (hu0'_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo r hr
    have hprim := (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add (u0 0)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
    exact hu0_eq_int s hs
  have hZ_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (y r * wFn r) r := by
    intro r hr
    have hint : IntervalIntegrable (fun τ => y τ * wFn τ) volume 0 r :=
      ((hy_c.mul hw_c.continuousOn).mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hca : ContinuousAt (fun τ => y τ * wFn τ) r :=
      (hy_c.mul hw_c.continuousOn).continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hmeas := ((hy_c.mul hw_c.continuousOn).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo r hr
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  -- Boundary values of u0, x, y, Z and link to I_C!
  have hu0_0 : u0 0 = 1 := by
    have h1 : ∀ α : ℝ, u 0 α = 1 := fun α => by
      simp only [u, polarPt, zero_smul, hθ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    simp only [u0]
    have hEq : (∫ α in (0 : ℝ)..(2 * Real.pi), u 0 α) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℂ) := by
      apply intervalIntegral.integral_congr; intro α _; exact h1 α
    rw [hEq, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ← Complex.ofReal_mul,
      one_div_mul_cancel h2pi_pos.ne', Complex.ofReal_one]
  have hIC_eq : I_C = ∫ r in (0 : ℝ)..1, ((wFn r : ℝ) : ℂ) * u0 r := by
    simp only [I_C, u0, wFn]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro r _; dsimp only
    rw [← mul_assoc]
    have hc : (2 / (Real.pi : ℂ)) * (((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ)) =
        ((4 * (1 - r ^ 2) * r : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi_pos.ne']; ring
    have hpull : (∫ α in (0 : ℝ)..(2 * Real.pi), ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * u r α) =
        (((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ)) * ∫ α in (0 : ℝ)..(2 * Real.pi), u r α := by
      rw [← intervalIntegral.integral_const_mul]
    rw [hpull, ← mul_assoc, hc, mul_assoc]
  have hint_wu : IntervalIntegrable (fun r => ((wFn r : ℝ) : ℂ) * u0 r) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hw_c).continuousOn.mul hu0_c).intervalIntegrable_of_Icc zero_le_one
  have hIx_eq : I_C.re = ∫ r in (0 : ℝ)..1, x r * wFn r := by
    rw [hIC_eq, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_wu]
    apply intervalIntegral.integral_congr; intro r _; simp [x, mul_comm]
  have hZ1_eq : Z 1 = I_C.im := by
    rw [hIC_eq, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_wu]
    apply intervalIntegral.integral_congr; intro r _; simp [y, mul_comm]
  -- Pointwise bounds x^2 + y^2 ≤ 1 and LFn r ≤ x r for r ∈ (0, 1)
  have hxy_le : ∀ r ∈ Ioo (0 : ℝ) 1, x r ^ 2 + y r ^ 2 ≤ 1 := by
    intro r hr
    have hnorm : ‖u0 r‖ ≤ 1 := by
      simp only [u0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos h2pi_pos)]
      have hnb : ∀ α ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖u r α‖ ≤ 1 := fun α _ => (hu_norm r α).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) hnb
      rw [sub_zero, abs_of_pos h2pi_pos, one_mul] at hle
      calc (1 / (2 * Real.pi)) * ‖∫ α in (0 : ℝ)..(2 * Real.pi), u r α‖
          ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := one_div_mul_cancel h2pi_pos.ne'
    have hsq : ‖u0 r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u0 r)]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simpa [x, y, sq] using hsq
  have hLFn_le : ∀ r ∈ Ioo (0 : ℝ) 1, LFn r ≤ x r := by
    intro r hr
    have hpt : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), LFn r ≤ (u r α).re := by
      intro α _
      have hu_re : (u r α).re = Real.cos (2 * θ (polarPt r α)) := by
        have : 2 * Complex.I * (θ (polarPt r α) : ℂ) = ((2 * θ (polarPt r α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        simp only [u, this, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
          Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
        ring
      rw [hu_re]
      by_cases hpi : Real.pi ≤ 2 * Real.sqrt 2 * Real.log (1 / (1 - r))
      · simp only [LFn, min_eq_left hpi, Real.cos_pi]
        exact Real.neg_one_le_cos _
      · push Not at hpi
        simp only [LFn, min_eq_right hpi.le]
        have hmem : polarPt r α ∈ ball (0 : R2) 1 := polarPt_mem_ball hr.1.le hr.2
        have hbd := hθ_bd (polarPt r α) hmem
        rw [norm_polarPt, abs_of_pos hr.1] at hbd
        have h2bd : |2 * θ (polarPt r α)| ≤ 2 * Real.sqrt 2 * Real.log (1 / (1 - r)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        rw [← Real.cos_abs (2 * θ (polarPt r α))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi.le h2bd
    have hx_eq : x r = (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), (u r α).re := by
      simp only [x, u0, Complex.re_ofReal_mul]
      congr 1
      exact (Complex.reCLM.intervalIntegral_comp_comm
        ((continuousOn_slice_snd hu_c ⟨hr.1.le, hr.2.le⟩).intervalIntegrable_of_Icc h2pi)).symm
    rw [hx_eq]
    have hint_re : IntervalIntegrable (fun α => (u r α).re) volume 0 (2 * Real.pi) :=
      (Complex.reCLM.continuous.comp_continuousOn (continuousOn_slice_snd hu_c ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable_of_Icc h2pi
    have hle := intervalIntegral.integral_mono_on h2pi intervalIntegrable_const hint_re hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    calc LFn r = (1 / (2 * Real.pi)) * (2 * Real.pi * LFn r) := by field_simp [h2pi_pos.ne']
      _ ≤ (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), (u r α).re :=
        mul_le_mul_of_nonneg_left hle (by positivity)
  -- Calibration potential Vbar(r) and integrand F1(r) = E_slice(r)/π + tlam * x(r) * wFn(r)
  let Vbar : ℝ → ℝ := fun r => -gFn r * x r + hFn r * y r ^ 2 + betaFn r * y r * Z r + gamFn r * Z r ^ 2
  let E_slice : ℝ → ℝ := fun r => ∫ α in (0 : ℝ)..(2 * Real.pi),
    (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2)
  let F1 : ℝ → ℝ := fun r => (1 / Real.pi) * E_slice r + tlam * x r * wFn r
  have hE_big_c : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) ^ 3 * p.1 * (dx θ (polarPt p.1 p.2) ^ 2 + dy θ (polarPt p.1 p.2) ^ 2))
      (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).pow 3).mul continuous_fst.continuousOn).mul
      ((hdx_θ_c.pow 2).add (hdy_θ_c.pow 2))
  have hE_c : ContinuousOn E_slice (Icc 0 1) := continuousOn_intervalIntegral_prod h2pi hE_big_c
  have hF1_c : ContinuousOn F1 (Icc 0 1) :=
    (continuousOn_const.mul hE_c).add ((continuousOn_const.mul hx_c).mul hw_c.continuousOn)
  have hVbar_c : ContinuousOn Vbar (Icc 0 1) := by
    have hg_c : Continuous gFn := by unfold gFn qFn; fun_prop
    have hh_c : Continuous hFn := by unfold hFn sFn; fun_prop
    have hb_c : Continuous betaFn := by unfold betaFn bFn; fun_prop
    have hgam_c : Continuous gamFn := by unfold gamFn; fun_prop
    exact ((((hg_c.neg.continuousOn).mul hx_c).add (hh_c.continuousOn.mul (hy_c.pow 2))).add
      ((hb_c.continuousOn.mul hy_c).mul hZ_c)).add (hgam_c.continuousOn.mul (hZ_c.pow 2))
  -- Apply integral_0_1_ge_of_inner_ge on [δ, 1 - δ]!
  have hmain_ge : (∫ r in (0 : ℝ)..1, phiFn r) + (Vbar 1 - Vbar 0) ≤ ∫ r in (0 : ℝ)..1, F1 r := by
    refine integral_0_1_ge_of_inner_ge hF1_c hphi_int hVbar_c fun δ hδ0 hδ1 => ?_
    let Vbar' : ℝ → ℝ := fun r =>
      -gDerivFn r * x r - gFn r * (u0' r).re + hDerivFn r * y r ^ 2 + 2 * hFn r * y r * (u0' r).im +
        betaDerivFn r * y r * Z r + betaFn r * (u0' r).im * Z r + betaFn r * y r * (y r * wFn r) +
        gamDerivFn r * Z r ^ 2 + 2 * gamFn r * Z r * (y r * wFn r)
    have hVbar_d : ∀ r ∈ Set.uIcc δ (1 - δ), HasDerivAt Vbar (Vbar' r) r := by
      intro r hr
      rw [Set.uIcc_of_le (by linarith)] at hr
      have hrIoo : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have ⟨hg_d, hh_d, hb_d, hgam_d⟩ := hasDerivAt_poly_helpers r
      have hx_d : HasDerivAt x (u0' r).re r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu0_d r hrIoo)
      have hy_d : HasDerivAt y (u0' r).im r := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hu0_d r hrIoo)
      have hZd := hZ_d r hrIoo
      have h1 := hg_d.neg.mul hx_d
      have hy2 : HasDerivAt (fun s => y s ^ 2) (2 * y r * (u0' r).im) r := by
        have h := hy_d.pow 2
        have hval : ((2 : ℕ) : ℝ) * y r ^ (2 - 1) * (u0' r).im = 2 * y r * (u0' r).im := by push_cast; ring
        rw [hval] at h; exact h
      have hZ2 : HasDerivAt (fun s => Z s ^ 2) (2 * Z r * (y r * wFn r)) r := by
        have h := hZd.pow 2
        have hval : ((2 : ℕ) : ℝ) * Z r ^ (2 - 1) * (y r * wFn r) = 2 * Z r * (y r * wFn r) := by push_cast; ring
        rw [hval] at h; exact h
      have htot := ((h1.add (hh_d.mul hy2)).add ((hb_d.mul hy_d).mul hZd)).add (hgam_d.mul hZ2)
      have hval : -gDerivFn r * x r + -gFn r * (u0' r).re +
          (hDerivFn r * y r ^ 2 + hFn r * (2 * y r * (u0' r).im)) +
          ((betaDerivFn r * y r + betaFn r * (u0' r).im) * Z r + betaFn r * y r * (y r * wFn r)) +
          (gamDerivFn r * Z r ^ 2 + gamFn r * (2 * Z r * (y r * wFn r))) = Vbar' r := by
        simp only [Vbar']; ring
      simp only [Pi.neg_apply, Pi.mul_apply] at htot
      rw [hval] at htot; exact htot
    have hVbar'_c : ContinuousOn Vbar' (Icc δ (1 - δ)) := by
      have hsub : Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hδ0.le (by linarith)
      have hxr_c := (Complex.reCLM.continuous.comp_continuousOn hu0'_c).mono hsub
      have hyr_c := (Complex.imCLM.continuous.comp_continuousOn hu0'_c).mono hsub
      have hx_s := hx_c.mono hsub
      have hy_s := hy_c.mono hsub
      have hZ_s := hZ_c.mono hsub
      have hg_c : Continuous gFn := by unfold gFn qFn; fun_prop
      have hgd_c : Continuous gDerivFn := by unfold gDerivFn qFn; fun_prop
      have hh_c : Continuous hFn := by unfold hFn sFn; fun_prop
      have hhd_c : Continuous hDerivFn := by unfold hDerivFn sFn; fun_prop
      have hb_c : Continuous betaFn := by unfold betaFn bFn; fun_prop
      have hbd_c : Continuous betaDerivFn := by unfold betaDerivFn bFn; fun_prop
      have hgam_c : Continuous gamFn := by unfold gamFn; fun_prop
      have hgamd_c : Continuous gamDerivFn := by unfold gamDerivFn; fun_prop
      exact ((((((((hgd_c.neg.continuousOn.mul hx_s).sub (hg_c.continuousOn.mul hxr_c)).add
        (hhd_c.continuousOn.mul (hy_s.pow 2))).add (((continuousOn_const.mul hh_c.continuousOn).mul hy_s).mul hyr_c)).add
        ((hbd_c.continuousOn.mul hy_s).mul hZ_s)).add ((hb_c.continuousOn.mul hyr_c).mul hZ_s)).add
        ((hb_c.continuousOn.mul hy_s).mul (hy_s.mul hw_c.continuousOn))).add
        (hgamd_c.continuousOn.mul (hZ_s.pow 2))).add
        (((continuousOn_const.mul hgam_c.continuousOn).mul hZ_s).mul (hy_s.mul hw_c.continuousOn))
    have hV_ftc : (∫ r in δ..(1 - δ), Vbar' r) = Vbar (1 - δ) - Vbar δ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hVbar_d (hVbar'_c.intervalIntegrable_of_Icc (by linarith))
    have hphi_sub : IntervalIntegrable phiFn volume δ (1 - δ) :=
      hphi_int.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hδ0.le (by linarith))
    have hF1_sub : IntervalIntegrable F1 volume δ (1 - δ) :=
      (hF1_c.mono (Icc_subset_Icc hδ0.le (by linarith))).intervalIntegrable_of_Icc (by linarith)
    rw [← hV_ftc, ← intervalIntegral.integral_add hphi_sub (hVbar'_c.intervalIntegrable_of_Icc (by linarith))]
    apply intervalIntegral.integral_mono_on (by linarith) (hphi_sub.add (hVbar'_c.intervalIntegrable_of_Icc (by linarith))) hF1_sub
    intro r hr
    have hrIoo : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hr0 : (0 : ℝ) < r := hrIoo.1
    have h1mr : (0 : ℝ) < 1 - r := by linarith [hrIoo.2]
    have hE_split : (1 / Real.pi) * E_slice r =
        ((1 / 2 : ℝ) * (1 - r) ^ 3 * r) * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖ur r α‖ ^ 2) +
        ((1 - r) ^ 3 / (2 * r)) * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖uα r α‖ ^ 2) := by
      have hpt : ∀ α : ℝ,
          (1 - r) ^ 3 * r * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) =
            ((1 - r) ^ 3 * r / 4) * ‖ur r α‖ ^ 2 + ((1 - r) ^ 3 / (4 * r)) * ‖uα r α‖ ^ 2 := by
        intro α
        have hur_n : ‖ur r α‖ ^ 2 = 4 * θr r α ^ 2 := by
          simp only [ur, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs, hu_norm r α, mul_one, mul_pow, sq_abs]
          norm_num
        have huα_n : ‖uα r α‖ ^ 2 = 4 * θα r α ^ 2 := by
          simp only [uα, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs, hu_norm r α, mul_one, mul_pow, sq_abs]
          norm_num
        rw [hur_n, huα_n]
        have hcs := Real.cos_sq_add_sin_sq α
        have hgrad : θr r α ^ 2 + θα r α ^ 2 / r ^ 2 = dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2 := by
          have h1 : θr r α ^ 2 + θα r α ^ 2 / r ^ 2 =
              (Real.cos α ^ 2 + Real.sin α ^ 2) * (dx θ (polarPt r α) ^ 2 + dy θ (polarPt r α) ^ 2) := by
            simp only [θr, θα]
            field_simp [hr0.ne']
            ring
          rw [h1, hcs, one_mul]
        rw [← hgrad]
        field_simp [hr0.ne']
      have hi1 : IntervalIntegrable (fun α => ((1 - r) ^ 3 * r / 4) * ‖ur r α‖ ^ 2) volume 0 (2 * Real.pi) :=
        (continuousOn_const.mul ((continuous_norm.comp_continuousOn (continuousOn_slice_snd hur_c ⟨hr0.le, hrIoo.2.le⟩)).pow 2)).intervalIntegrable_of_Icc h2pi
      have hi2 : IntervalIntegrable (fun α => ((1 - r) ^ 3 / (4 * r)) * ‖uα r α‖ ^ 2) volume 0 (2 * Real.pi) :=
        (continuousOn_const.mul ((continuous_norm.comp_continuousOn (continuousOn_slice_snd huα_c ⟨hr0.le, hrIoo.2.le⟩)).pow 2)).intervalIntegrable_of_Icc h2pi
      have hEq : E_slice r = (∫ α in (0 : ℝ)..(2 * Real.pi), ((1 - r) ^ 3 * r / 4) * ‖ur r α‖ ^ 2) +
          ∫ α in (0 : ℝ)..(2 * Real.pi), ((1 - r) ^ 3 / (4 * r)) * ‖uα r α‖ ^ 2 := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        apply intervalIntegral.integral_congr; intro α _; exact hpt α
      rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      field_simp [hpi_pos.ne', hr0.ne']
      ring
    -- Apply Wirtinger to α ↦ u r α!
    have hwirt : 1 - x r ^ 2 - y r ^ 2 ≤ (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖uα r α‖ ^ 2 := by
      have hw := wirtinger_circle
        (fun α _ => huα_d r ⟨hr0.le, hrIoo.2.le⟩ α)
        (by simp [u, polarPt_two_pi])
        (continuousOn_slice_snd huα_c ⟨hr0.le, hrIoo.2.le⟩)
      have h1 : (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u r α‖ ^ 2 = 1 := by
        have hEq : (∫ α in (0 : ℝ)..(2 * Real.pi), ‖u r α‖ ^ 2) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
          apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [hu_norm r α]; norm_num
        rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, one_div_mul_cancel h2pi_pos.ne']
      have h2 : ‖u0 r‖ ^ 2 = x r ^ 2 + y r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [x, y, sq]
      rw [h1] at hw
      change 1 - ‖u0 r‖ ^ 2 ≤ _ at hw
      rw [h2] at hw
      linarith
    -- Apply radial_L2_lower_bound!
    have hrad := radial_L2_lower_bound
      (Abar := (1 / 2 : ℝ) * (1 - r) ^ 3 * r)
      (pbar := -gFn r) (qbar := 2 * hFn r * y r + betaFn r * Z r)
      (by positivity)
      (continuousOn_slice_snd hu_c ⟨hr0.le, hrIoo.2.le⟩)
      (continuousOn_slice_snd hur_c ⟨hr0.le, hrIoo.2.le⟩)
      (fun α _ => hu_norm r α)
      (fun α _ => by
        have hst : u r α * star (u r α) = 1 := by
          rw [Complex.star_def, Complex.mul_conj', hu_norm r α]; norm_num
        have : ur r α * star (u r α) = 2 * Complex.I * (θr r α : ℂ) := by
          simp only [ur]; rw [mul_assoc, hst, mul_one]
        rw [this]; simp)
    have hpsi_eq := psi_algebraic_identity (r := r) (x := x r) (y := y r) (Z := Z r)
      (x' := (u0' r).re) (y' := (u0' r).im) hr0.ne' h1mr.ne'
    have hphi_pt := hphi_le r hrIoo (x r) (y r) (Z r) (hLFn_le r hrIoo) (hxy_le r hrIoo)
    have h4A : 4 * ((1 / 2 : ℝ) * (1 - r) ^ 3 * r) = 2 * (1 - r) ^ 3 * r := by ring
    rw [h4A] at hrad
    have hang_mul : ((1 - r) ^ 3 / (2 * r)) * (1 - x r ^ 2 - y r ^ 2) ≤
        ((1 - r) ^ 3 / (2 * r)) * ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖uα r α‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hwirt (by positivity)
    dsimp only [F1]
    rw [hE_split]
    dsimp only at hpsi_eq hrad
    change phiFn r + Vbar' r ≤ _
    have htlam_comm : tlam * x r * wFn r = tlam * wFn r * x r := by ring
    linarith
  -- Unpack Vbar 1, Vbar 0, and ∫ F1!
  have hV0 : Vbar 0 = -1 := by
    have hx0 : x 0 = 1 := by simp [x, hu0_0]
    have hy0 : y 0 = 0 := by simp [y, hu0_0]
    have hZ0 : Z 0 = 0 := by simp [Z]
    simp only [Vbar, gFn, qFn, hFn, betaFn, hx0, hy0, hZ0]
    norm_num
  have hV1 : Vbar 1 = -(278 / 100 : ℝ) * I_C.im ^ 2 := by
    rw [← hZ1_eq]
    simp only [Vbar, gFn, hFn, betaFn, gamFn]
    norm_num
  have hF1_int : (∫ r in (0 : ℝ)..1, F1 r) =
      (1 / Real.pi) * (∫ r in (0 : ℝ)..1, E_slice r) + tlam * I_C.re := by
    have hi1 : IntervalIntegrable (fun r => (1 / Real.pi) * E_slice r) volume 0 1 :=
      (continuousOn_const.mul hE_c).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun r => tlam * x r * wFn r) volume 0 1 :=
      ((continuousOn_const.mul hx_c).mul hw_c.continuousOn).intervalIntegrable_of_Icc zero_le_one
    change (∫ r in (0 : ℝ)..1, ((1 / Real.pi) * E_slice r + tlam * x r * wFn r)) = _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hIx_eq]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro r _; dsimp only; ring
  rw [hV0, hV1, hF1_int] at hmain_ge
  have hIx_abs : I_C.re ≤ |I_C.re| := le_abs_self _
  have htlam_pos : (0 : ℝ) ≤ tlam := by norm_num [tlam]
  have hdiv : 1 + (∫ r in (0 : ℝ)..1, phiFn r) - tlam * |I_C.re| - (278 / 100) * I_C.im ^ 2 ≤
      (1 / Real.pi) * (∫ r in (0 : ℝ)..1, E_slice r) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hdiv hpi_pos.le
  have hpi_cancel : Real.pi * ((1 / Real.pi) * (∫ r in (0 : ℝ)..1, E_slice r)) = ∫ r in (0 : ℝ)..1, E_slice r := by
    field_simp [hpi_pos.ne']
  rw [hpi_cancel] at hmul
  exact hmul

/-! ### Final Assembly: Disproof from the Two Numeric Certificates -/

theorem disproof_from_certs
    (hstep4 : ∀ s1 s2 : ℝ, s1 ∈ Icc (-1 : ℝ) 1 → s2 ∈ Icc (-1 : ℝ) 1 →
      gEps s1 + gEps s2 + Real.sqrt (hEps s1 ^ 2 + hEps s2 ^ 2) ≤ 959 / 1000)
    (phiFn : ℝ → ℝ)
    (hphi_int : IntervalIntegrable phiFn volume 0 1)
    (hphi_int_ge : -(675 / 1000 : ℝ) ≤ ∫ r in (0 : ℝ)..1, phiFn r)
    (hphi_le : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x y Z : ℝ, LFn r ≤ x → x ^ 2 + y ^ 2 ≤ 1 → phiFn r ≤ PsiFn r x y Z) :
    ¬ (type_of% @OMA.S_mse_3531282.main) := by
  intro hmain
  let σ₁ : ℝ := 100000 / 100001
  let σ₂ : ℝ := 100001 / 100000
  have hσ₁ : 0 < σ₁ := by norm_num [σ₁]
  have hσ₁₂ : σ₁ < σ₂ := by norm_num [σ₁, σ₂]
  have hprod : σ₁ * σ₂ = 1 := by norm_num [σ₁, σ₂]
  obtain ⟨U, f, hU, hDU, hf, hmap, hM⟩ := hmain σ₁ σ₂ hσ₁ hσ₁₂ hprod
  let t : ℝ := Real.log σ₂
  have ht0 : 0 < t := Real.log_pos (by norm_num [σ₂])
  have ht_le : t ≤ 1 / 100000 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < σ₂)
    have hsub : σ₂ - 1 = 1 / 100000 := by norm_num [σ₂]
    exact h.trans_eq hsub
  have ht1 : t ≤ 1 / 4 := by linarith
  have hexp_t : Real.exp t = σ₂ := Real.exp_log (by norm_num [σ₂])
  have hexp_nt : Real.exp (-t) = σ₁ := by
    rw [Real.exp_neg, hexp_t]; norm_num [σ₁, σ₂]
  have hM' : ∀ p ∈ closedDisk,
      let M := OMA.S_mse_3531282.matrixOfCLM (fderiv ℝ f p)
      M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) = Real.exp (-t) ^ 2 + Real.exp t ^ 2 := by
    intro p hp
    rw [hexp_t, hexp_nt]
    exact hM p hp
  obtain ⟨R, f', ψ, θ, h1R, hf', hmap', hψ, hθ, hψ0, hθ0, hfz, hfzb⟩ :=
    normalized_polar_decomp ht0 hU hDU hf hmap hM'
  have hric1 : ∀ p ∈ ball (0 : R2) 1, dir2 θ (dir1 θ θ) p = (dir1 θ θ p) ^ 2 :=
    fun p hp => (riccati_equations h1R ht0 hf' hψ hθ hfz hfzb hp).1
  have hric2 : ∀ p ∈ ball (0 : R2) 1, dir1 θ (dir2 θ θ) p = -(dir2 θ θ p) ^ 2 :=
    fun p hp => (riccati_equations h1R ht0 hf' hψ hθ hfz hfzb hp).2
  have hb1 : ∀ p ∈ ball (0 : R2) 1, |dir1 θ θ p| ≤ 1 / (1 - ‖p‖) :=
    fun p hp => (step2_all_bounds h1R ht0 hf' hψ hθ hψ0 hθ0 hfz hfzb hp).1
  have hb2 : ∀ p ∈ ball (0 : R2) 1, |dir2 θ θ p| ≤ 1 / (1 - ‖p‖) :=
    fun p hp => (step2_all_bounds h1R ht0 hf' hψ hθ hψ0 hθ0 hfz hfzb hp).2.1
  have hθ_bd : ∀ p ∈ ball (0 : R2) 1, |θ p| ≤ Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) :=
    fun p hp => (step2_all_bounds h1R ht0 hf' hψ hθ hψ0 hθ0 hfz hfzb hp).2.2.1
  have hψ_bd : ∀ p ∈ ball (0 : R2) 1, |ψ p| ≤ (Real.exp (2 * t) - 1) * Real.sqrt 2 * Real.log (1 / (1 - ‖p‖)) :=
    fun p hp => (step2_all_bounds h1R ht0 hf' hψ hθ hψ0 hθ0 hfz hfzb hp).2.2.2
  have hstep3 := step3_finite_t_moment_bound h1R ht0 ht1 hf' hmap' hψ hθ hfz hfzb hψ_bd
  have hUB := step4_energy_upper_bound h1R hθ hric1 hric2 hb1 hb2 hstep4
  have hLB := step5_calibration_lower_bound h1R hθ hθ0 hθ_bd hphi_int hphi_le
  set I_C : ℂ := (2 / (Real.pi : ℂ)) * ∫ r in (0 : ℝ)..1, ∫ α in (0 : ℝ)..(2 * Real.pi),
    ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * Complex.exp (2 * Complex.I * (θ (polarPt r α) : ℂ))
  have hIC_le : ‖I_C‖ ≤ 268 / 100000 := by linarith
  have hre_le : |I_C.re| ≤ 268 / 100000 := (Complex.abs_re_le_norm I_C).trans hIC_le
  have him_le : |I_C.im| ≤ 268 / 100000 := (Complex.abs_im_le_norm I_C).trans hIC_le
  have him_sq : I_C.im ^ 2 ≤ (268 / 100000 : ℝ) ^ 2 := by
    rw [← sq_abs I_C.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcomb : Real.pi * (1 + (∫ r in (0 : ℝ)..1, phiFn r) - tlam * |I_C.re| - (278 / 100) * I_C.im ^ 2) ≤
      Real.pi * (959 / 3000) := by linarith
  have hcancel : 1 + (∫ r in (0 : ℝ)..1, phiFn r) - tlam * |I_C.re| - (278 / 100) * I_C.im ^ 2 ≤ 959 / 3000 :=
    le_of_mul_le_mul_left hcomb hpi_pos
  have hnum : (959 / 3000 : ℝ) < 1 - 675 / 1000 - tlam * (268 / 100000) - (278 / 100) * (268 / 100000) ^ 2 := by
    norm_num [tlam]
  have htlam_pos : (0 : ℝ) ≤ tlam := by norm_num [tlam]
  nlinarith

end MSE3531282Analytic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3531282.main) :=
  MSE3531282Analytic.disproof_from_certs
    MSE3531282Cert.step4_pointwise_bound
    MSE3531282Cert.phiFn
    MSE3531282Cert.phiFn_intervalIntegrable
    MSE3531282Cert.phiFn_integral_ge
    MSE3531282Cert.step5_calibration_bound
