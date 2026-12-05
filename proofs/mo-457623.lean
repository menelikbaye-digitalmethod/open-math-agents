import OMAStatements.S_mo_457623

/-!
# Kronecker sequences and the three-gap theorem for return times (ThreeGap)

QMC toolkit (ROADMAP #8, Kronecker part; built 11-30, ray-tracing round 4). For an irrational `α` and an
interval `[0, ε]`, `0 < ε < 1`, of the circle, the indices `n` with `{nα} ≤ ε` ("returns") are spaced by at
most three distinct gaps `a`, `b`, `a + b` (Slater's theorem): `a` is the first `k ≥ 1` with `{kα} ≤ ε`,
`b` the first `k ≥ 1` with `{kα} ≥ 1 − ε` (`returnTime_mem`, `spacing_mem`, `spacings_subset`). Hence the
spacings are bounded and so is their empirical variance (`variance_le`).
-/

namespace ThreeGap

/-- `n` is a return to `[0, ε]`: `{nα} ≤ ε`. -/
def IsNear (α ε : ℝ) (n : ℕ) : Prop := Int.fract ((n : ℝ) * α) ≤ ε

/-- `g` is a spacing: `g = n' − n` for consecutive returns `1 ≤ n < n'`. -/
def IsSpacing (α ε : ℝ) (g : ℕ) : Prop :=
  ∃ n n' : ℕ, 1 ≤ n ∧ n < n' ∧ IsNear α ε n ∧ IsNear α ε n' ∧
    (∀ m, n < m → m < n' → ¬ IsNear α ε m) ∧ g = n' - n

/-- The first `k ≥ 1` with `{kα} ≤ ε` (`0` if there is none). -/
noncomputable def ra (α ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ Int.fract ((k : ℝ) * α) ≤ ε then Nat.find h else 0

/-- The first `k ≥ 1` with `{kα} ≥ 1 − ε` (`0` if there is none). -/
noncomputable def rb (α ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ 1 - ε ≤ Int.fract ((k : ℝ) * α) then Nat.find h else 0

/-- K1: Kronecker/Dirichlet: some `k ≥ 1` has `{kα} ≤ ε`. -/
theorem exists_fract_le {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ Int.fract ((k : ℝ) * α) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) 1)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnε : 1 / ε < (n : ℝ) + 1 := by
    have := lt_of_le_of_lt (le_max_left _ _) hn
    linarith
  have hbε : 1 / ((n : ℝ) + 1) < ε :=
    (one_div_lt (by positivity) hε).2 hnε
  have hb1 : 1 / ((n : ℝ) + 1) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
    linarith
  obtain ⟨k, hk, _, hbound⟩ := Real.exists_nat_abs_mul_sub_round_le α hn0
  let j : ℤ := round ((k : ℝ) * α)
  let d : ℝ := (k : ℝ) * α - j
  have hdε : |d| < ε := lt_of_le_of_lt hbound hbε
  have hd1 : |d| < 1 := lt_of_le_of_lt hbound hb1
  by_cases hd : 0 ≤ d
  · refine ⟨k, hk, ?_⟩
    have hfract : Int.fract ((k : ℝ) * α) = d := by
      rw [← Int.fract_sub_intCast ((k : ℝ) * α) j]
      exact Int.fract_eq_self.mpr ⟨hd, by simpa [abs_of_nonneg hd] using hd1⟩
    rw [hfract]
    exact le_of_lt (by simpa [abs_of_nonneg hd] using hdε)
  · have hdneg : d < 0 := lt_of_not_ge hd
    let t : ℝ := -d
    have ht : 0 < t := neg_pos.mpr hdneg
    have htε : t < ε := by simpa [t, abs_of_neg hdneg] using hdε
    have ht1 : t < 1 := by simpa [t, abs_of_neg hdneg] using hd1
    let m : ℕ := ⌊1 / t⌋₊
    have hm : 1 ≤ m := by
      apply Nat.le_floor
      exact (le_div_iff₀ ht).2 (by simpa using ht1.le)
    have hmt : (m : ℝ) * t ≤ 1 := by
      have hf := Nat.floor_le (le_of_lt (one_div_pos.mpr ht))
      exact (le_div_iff₀ ht).1 hf
    have hmt' : 1 < ((m : ℝ) + 1) * t := by
      exact (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one (1 / t))
    have hr0 : 0 ≤ 1 - (m : ℝ) * t := by linarith
    have hrt : 1 - (m : ℝ) * t < t := by nlinarith
    have heq : ((m * k : ℕ) : ℝ) * α =
        (1 - (m : ℝ) * t) + ((m : ℤ) * j - 1 : ℤ) := by
      dsimp [t, d]
      push_cast
      ring
    refine ⟨m * k, by nlinarith, ?_⟩
    rw [heq, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨hr0, lt_trans hrt ht1⟩]
    exact le_of_lt (lt_trans hrt htε)

/-- K2: some `k ≥ 1` has `{kα} ≥ 1 − ε`. -/
theorem exists_fract_ge {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 - ε ≤ Int.fract ((k : ℝ) * α) := by
  obtain ⟨k, hk, hle⟩ := exists_fract_le hα.neg hε
  have hn : Int.fract ((k : ℝ) * α) ≠ 0 := by
    intro hz
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hz
    exact (hα.natCast_mul (show k ≠ 0 by omega)).ne_int z hz.symm
  refine ⟨k, hk, ?_⟩
  rw [mul_neg, Int.fract_neg hn] at hle
  linarith

/-- K3: the defining properties of `a = ra α ε`. -/
theorem ra_spec {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    1 ≤ ra α ε ∧ Int.fract ((ra α ε : ℝ) * α) ≤ ε ∧
      ∀ k : ℕ, 1 ≤ k → k < ra α ε → ε < Int.fract ((k : ℝ) * α) := by
  classical
  have h := exists_fract_le hα hε
  simp only [ra, dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro k hk hka
  exact lt_of_not_ge (fun hle => Nat.find_min h hka ⟨hk, hle⟩)

/-- K4: the defining properties of `b = rb α ε`. -/
theorem rb_spec {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    1 ≤ rb α ε ∧ 1 - ε ≤ Int.fract ((rb α ε : ℝ) * α) ∧
      ∀ k : ℕ, 1 ≤ k → k < rb α ε → Int.fract ((k : ℝ) * α) < 1 - ε := by
  classical
  have h := exists_fract_ge hα hε
  unfold rb
  rw [dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro k hk hkb
  apply lt_of_not_ge
  intro hge
  exact Nat.find_min h hkb ⟨hk, hge⟩

/-- K5: `{kα}` never vanishes for `k ≥ 1` (irrationality). -/
theorem fract_pos {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    0 < Int.fract ((k : ℝ) * α) := by
  exact Int.fract_pos.mpr ((hα.natCast_mul (Nat.ne_of_gt hk)).ne_int _)

/-- K6: after `b`, a value in `(1 − v, 1)` forces `k ≥ a + b` (`v = 1 − {bα}`). -/
theorem late_of_gt_b {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hk : rb α ε < k) (hv : Int.fract ((rb α ε : ℝ) * α) < Int.fract ((k : ℝ) * α)) :
    ra α ε + rb α ε ≤ k := by
  have hdiff : Int.fract (((k - rb α ε : ℕ) : ℝ) * α) =
      Int.fract ((k : ℝ) * α) - Int.fract ((rb α ε : ℝ) * α) := by
    rw [Nat.cast_sub (Nat.le_of_lt hk), sub_mul]
    apply Int.fract_eq_iff.mpr
    refine ⟨sub_nonneg.mpr hv.le, ?_, ?_⟩
    · have htop := Int.fract_lt_one ((k : ℝ) * α)
      have hbase := Int.fract_nonneg ((rb α ε : ℝ) * α)
      linarith
    · refine ⟨Int.floor ((k : ℝ) * α) - Int.floor ((rb α ε : ℝ) * α), ?_⟩
      rw [Int.cast_sub]
      unfold Int.fract
      ring
  have hnear : Int.fract (((k - rb α ε : ℕ) : ℝ) * α) ≤ ε := by
    rw [hdiff]
    have hb := (rb_spec hα hε).2.1
    have htop := Int.fract_lt_one ((k : ℝ) * α)
    linarith
  have ha : ra α ε ≤ k - rb α ε := by
    by_contra h
    have hsmall : k - rb α ε < ra α ε := by omega
    have hpos : 1 ≤ k - rb α ε := by omega
    have hfar := (ra_spec hα hε).2.2 (k - rb α ε) hpos hsmall
    linarith
  omega

/-- K7: after `a`, a value in `[0, u)` forces `k ≥ a + b` (`u = {aα}`). -/
theorem late_of_gt_a {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hk : ra α ε < k) (hu : Int.fract ((k : ℝ) * α) < Int.fract ((ra α ε : ℝ) * α)) :
    ra α ε + rb α ε ≤ k := by
  have hd : 1 ≤ k - ra α ε := by omega
  have hf : Int.fract (((k - ra α ε : ℕ) : ℝ) * α) =
      Int.fract ((k : ℝ) * α) - Int.fract ((ra α ε : ℝ) * α) + 1 := by
    apply Int.fract_eq_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · have hzero := Int.fract_nonneg ((k : ℝ) * α)
      have hone := Int.fract_lt_one ((ra α ε : ℝ) * α)
      linarith
    · linarith
    · refine ⟨⌊(k : ℝ) * α⌋ - ⌊(ra α ε : ℝ) * α⌋ - 1, ?_⟩
      rw [Nat.cast_sub (Nat.le_of_lt hk)]
      simp only [Int.cast_sub, Int.cast_one, Int.fract]
      ring
  have hbound : 1 - ε ≤ Int.fract (((k - ra α ε : ℕ) : ℝ) * α) := by
    rw [hf]
    have ha := (ra_spec hα hε).2.1
    have hzero := Int.fract_nonneg ((k : ℝ) * α)
    linarith
  have hb : rb α ε ≤ k - ra α ε := by
    by_contra h
    have hsmall := (rb_spec hα hε).2.2 (k - ra α ε) hd (by omega)
    linarith
  omega

namespace CodexW28489

lemma shift_fract (x y : ℝ) :
    Int.fract (x + y) = Int.fract (x + Int.fract y) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨Int.floor y, ?_⟩
  have h := Int.self_sub_fract y
  linarith

lemma return_iff {ε x : ℝ} (hε1 : ε < 1) (hx0 : 0 ≤ x) (hxε : x ≤ ε)
    (y : ℝ) :
    Int.fract (x + y) ≤ ε ↔ Int.fract y ≤ ε - x ∨ 1 - x ≤ Int.fract y := by
  rw [CodexW28489.shift_fract]
  have ht0 := Int.fract_nonneg y
  have ht1 := Int.fract_lt_one y
  by_cases h : x + Int.fract y < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
    constructor
    · intro hr
      exact Or.inl (by linarith)
    · rintro (hr | hr) <;> linarith
  · have hf : Int.fract (x + Int.fract y) = x + Int.fract y - 1 := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, 1, ?_⟩
      norm_num
    rw [hf]
    constructor
    · intro hr
      exact Or.inr (by linarith)
    · intro hr
      linarith

lemma sum_fract (x y z : ℝ)
    (h0 : 0 ≤ x + Int.fract y + Int.fract z - 1)
    (h1 : x + Int.fract y + Int.fract z - 1 < 1) :
    Int.fract (x + y + z) = x + Int.fract y + Int.fract z - 1 := by
  apply Int.fract_eq_iff.mpr
  refine ⟨h0, h1, Int.floor y + Int.floor z + 1, ?_⟩
  simp only [Int.cast_add, Int.cast_one]
  have hy := Int.self_sub_fract y
  have hz := Int.self_sub_fract z
  linarith

end CodexW28489

/-- K8: **Slater's three-gap theorem for return times.** From any `x ∈ [0, ε]` the first return to `[0, ε]`
under rotation by `α` happens after `a`, `b` or `a + b` steps. -/
theorem returnTime_mem {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hxε : x ≤ ε) :
    ∃ T ∈ ({ra α ε, rb α ε, ra α ε + rb α ε} : Set ℕ),
      Int.fract (x + (T : ℝ) * α) ≤ ε ∧
        ∀ k : ℕ, 1 ≤ k → k < T → ε < Int.fract (x + (k : ℝ) * α) := by
  classical
  let a := ra α ε
  let b := rb α ε
  let u := Int.fract ((a : ℝ) * α)
  let w := Int.fract ((b : ℝ) * α)
  let R : ℕ → Prop := fun k => Int.fract (x + (k : ℝ) * α) ≤ ε
  obtain ⟨ha, hu, hamin⟩ := ra_spec hα hε
  obtain ⟨hb, hw, hbmin⟩ := rb_spec hα hε
  change 1 ≤ a at ha
  change u ≤ ε at hu
  change 1 ≤ b at hb
  change 1 - ε ≤ w at hw
  have hr (k : ℕ) : R k ↔
      Int.fract ((k : ℝ) * α) ≤ ε - x ∨ 1 - x ≤ Int.fract ((k : ℝ) * α) :=
    CodexW28489.return_iff hε1 hx0 hxε _
  have hab : ¬ R a → ¬ R b → R (a + b) := by
    intro hna hnb
    have hau : ε < x + u := by
      by_contra hn
      apply hna
      apply (hr a).mpr
      exact Or.inl (by change u ≤ ε - x; linarith)
    have hbw : x + w < 1 := by
      by_contra hn
      apply hnb
      apply (hr b).mpr
      exact Or.inr (by change 1 - x ≤ w; linarith)
    have h0 : 0 ≤ x + u + w - 1 := by linarith
    have h1 : x + u + w - 1 < 1 := by linarith
    have hf : Int.fract (x + ((a + b : ℕ) : ℝ) * α) = x + u + w - 1 := by
      rw [Nat.cast_add, add_mul, ← add_assoc]
      exact CodexW28489.sum_fract _ _ _ h0 h1
    change Int.fract (x + ((a + b : ℕ) : ℝ) * α) ≤ ε
    rw [hf]
    linarith
  have hex : ∃ k : ℕ, 1 ≤ k ∧ R k := by
    by_cases hra : R a
    · exact ⟨a, ha, hra⟩
    by_cases hrb : R b
    · exact ⟨b, hb, hrb⟩
    exact ⟨a + b, by omega, hab hra hrb⟩
  let T := Nat.find hex
  have hT1 : 1 ≤ T := (Nat.find_spec hex).1
  have hTR : R T := (Nat.find_spec hex).2
  have hmin (k : ℕ) (hk : 1 ≤ k) (hR : R k) : T ≤ k :=
    Nat.find_min' hex ⟨hk, hR⟩
  refine ⟨T, ?_, hTR, ?_⟩
  · change T ∈ ({a, b, a + b} : Set ℕ)
    by_cases hTa : T = a
    · simp [hTa]
    by_cases hTb : T = b
    · simp [hTb]
    have hbound : a + b ≤ T := by
      rcases (hr T).mp hTR with hlow | hhigh
      · have haT : a < T := by
          have ha_le : a ≤ T := by
            by_contra hn
            have hbad := hamin T hT1 (by change T < a; omega)
            linarith
          omega
        by_cases hsmall : Int.fract ((T : ℝ) * α) < u
        · exact late_of_gt_a hα hε hε1 haT hsmall
        · have hra : R a := (hr a).mpr (Or.inl (by change u ≤ ε - x; linarith))
          have := hmin a ha hra
          omega
      · have hbT : b < T := by
          have hb_le : b ≤ T := by
            by_contra hn
            have hbad := hbmin T hT1 (by change T < b; omega)
            linarith
          omega
        by_cases hlarge : w < Int.fract ((T : ℝ) * α)
        · exact late_of_gt_b hα hε hε1 hbT hlarge
        · have hrb : R b := (hr b).mpr (Or.inr (by change 1 - x ≤ w; linarith))
          have := hmin b hb hrb
          omega
    have hna : ¬ R a := by
      intro hra
      have := hmin a ha hra
      omega
    have hnb : ¬ R b := by
      intro hrb
      have := hmin b hb hrb
      omega
    have hsum := hmin (a + b) (by omega) (hab hna hnb)
    have heq : T = a + b := by omega
    simp [heq]
  · intro k hk hkT
    by_contra hn
    have hR : R k := le_of_not_gt hn
    have := hmin k hk hR
    omega

/-- K9: every spacing between consecutive returns is `a`, `b` or `a + b`. -/
theorem spacing_mem {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) {g : ℕ}
    (hg : IsSpacing α ε g) : g ∈ ({ra α ε, rb α ε, ra α ε + rb α ε} : Set ℕ) := by
  rcases hg with ⟨n, n', hn, hnn', hnear, hnear', hconsec, hg⟩
  rcases returnTime_mem hα hε hε1 (Int.fract_nonneg ((n : ℝ) * α)) hnear with
    ⟨T, hT, hreturn, hfirst⟩
  have ha : 1 ≤ ra α ε := (ra_spec hα hε).1
  have hb : 1 ≤ rb α ε := (rb_spec hα hε).1
  have hTpos : 1 ≤ T := by
    have ht : T = ra α ε ∨ T = rb α ε ∨ T = ra α ε + rb α ε := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hT
    rcases ht with ht | ht | ht <;> omega
  have hshift (k : ℕ) :
      Int.fract (Int.fract ((n : ℝ) * α) + (k : ℝ) * α) =
        Int.fract (((n + k : ℕ) : ℝ) * α) := by
    have he : Int.fract ((n : ℝ) * α) + (k : ℝ) * α =
        ((n : ℝ) + (k : ℝ)) * α - (⌊(n : ℝ) * α⌋ : ℝ) := by
      rw [Int.fract]
      ring
    rw [he, Int.fract_sub_intCast, Nat.cast_add]
  have hnext : IsNear α ε (n + T) := by
    change Int.fract (((n + T : ℕ) : ℝ) * α) ≤ ε
    rw [← hshift]
    exact hreturn
  have hle : n' ≤ n + T := by
    by_contra h
    exact hconsec (n + T) (by omega) (by omega) hnext
  have hge : n + T ≤ n' := by
    by_contra h
    have hbad := hfirst (n' - n) (by omega) (by omega)
    rw [hshift, Nat.add_sub_of_le (by omega)] at hbad
    exact (not_lt_of_ge hnear') hbad
  have heq : g = T := by omega
  simpa only [heq] using hT

/-- K10: at most three spacings occur. -/
theorem spacings_encard_le {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    {g | IsSpacing α ε g}.encard ≤ 3 := by
  calc
    {g | IsSpacing α ε g}.encard ≤
        ({ra α ε, rb α ε, ra α ε + rb α ε} : Set ℕ).encard :=
      Set.encard_le_encard fun _ hg => spacing_mem hα hε hε1 hg
    _ ≤ ({rb α ε, ra α ε + rb α ε} : Set ℕ).encard + 1 :=
      Set.encard_insert_le _ _
    _ ≤ (({ra α ε + rb α ε} : Set ℕ).encard + 1) + 1 :=
      add_le_add (Set.encard_insert_le _ _) le_rfl
    _ = 3 := by simp only [Set.encard_singleton]; rfl

/-- The spacings between consecutive returns in `1..N`, in order. -/
noncomputable def spacings (α ε : ℝ) (N : ℕ) : List ℕ := by
  classical
  exact
    let l := ((Finset.Icc 1 N).filter (IsNear α ε)).sort (· ≤ ·)
    List.zipWith (fun m n => n - m) l l.tail

/-- The empirical variance `mean(d²) − mean(d)²` of a list (0 for the empty list). -/
noncomputable def variance (l : List ℕ) : ℝ :=
  (l.map fun d => ((d : ℝ)) ^ 2).sum / l.length - ((l.map fun d => (d : ℝ)).sum / l.length) ^ 2

namespace CodexW12223

theorem adjacent (l : List ℕ) (hl : l.Pairwise (· < ·)) {g : ℕ}
    (hg : g ∈ List.zipWith (fun m n => n - m) l l.tail) :
    ∃ a ∈ l, ∃ b ∈ l, a < b ∧
      (∀ m ∈ l, a < m → m < b → False) ∧ g = b - a := by
  induction l with
  | nil => simp at hg
  | cons a l ih =>
    cases l with
    | nil => simp at hg
    | cons b t =>
      have ha := (List.pairwise_cons.mp hl).1
      have ht := (List.pairwise_cons.mp hl).2
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at hg
      rcases hg with hg | hg
      · refine ⟨a, by simp, b, by simp, ha b (by simp), ?_, hg⟩
        intro m hm ham hmb
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · omega
        · omega
        · have hbm := (List.pairwise_cons.mp ht).1 m hm
          omega
      · obtain ⟨x, hx, y, hy, hxy, hgap, heq⟩ := ih ht hg
        refine ⟨x, by simp [hx], y, by simp [hy], hxy, ?_, heq⟩
        intro m hm hxm hmy
        rcases List.mem_cons.mp hm with rfl | hm
        · have hax := ha x hx
          omega
        · exact hgap m hm hxm hmy

end CodexW12223

/-- K11: every entry of `spacings α ε N` is a spacing. -/
theorem mem_spacings {α ε : ℝ} {N g : ℕ} (hg : g ∈ spacings α ε N) : IsSpacing α ε g := by
  classical
  let s := (Finset.Icc 1 N).filter (IsNear α ε)
  let l := s.sort (· ≤ ·)
  have hl : l.Pairwise (· < ·) := s.sortedLT_sort.pairwise
  have hg' : g ∈ List.zipWith (fun m n => n - m) l l.tail := hg
  obtain ⟨a, ha, b, hb, hab, hgap, heq⟩ := CodexW12223.adjacent l hl hg'
  have hmem (m : ℕ) : m ∈ l ↔ 1 ≤ m ∧ m ≤ N ∧ IsNear α ε m := by
    simp only [l, s, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have ha' := (hmem a).mp ha
  have hb' := (hmem b).mp hb
  refine ⟨a, b, ha'.1, hab, ha'.2.2, hb'.2.2, ?_, heq⟩
  intro m ham hmb hm
  apply hgap m ((hmem m).mpr ⟨by omega, by omega, hm⟩) ham hmb

/-- K12: a list with entries at most `M` has variance at most `M²`. -/
theorem variance_le_sq {l : List ℕ} {M : ℕ} (hl : ∀ d ∈ l, d ≤ M) : variance l ≤ (M : ℝ) ^ 2 := by
  have hsum : ∀ k : List ℕ, (∀ d ∈ k, d ≤ M) →
      (k.map fun d => (d : ℝ) ^ 2).sum ≤ (k.length : ℝ) * (M : ℝ) ^ 2 := by
    intro k
    induction k with
    | nil => simp
    | cons d k ih =>
      intro hk
      have hd : (d : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hk d (by simp)
      have hd2 : (d : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
      have ht := ih (fun a ha => hk a (by simp [ha]))
      simp at ht ⊢
      nlinarith
  by_cases he : l = []
  · subst l
    simpa [variance] using sq_nonneg (M : ℝ)
  · have hp : 0 < (l.length : ℝ) := by
      exact_mod_cast List.length_pos_iff.mpr he
    unfold variance
    calc
      _ ≤ (l.map fun d => (d : ℝ) ^ 2).sum / l.length :=
        sub_le_self _ (sq_nonneg _)
      _ ≤ (M : ℝ) ^ 2 := (div_le_iff₀ hp).2 (by simpa [mul_comm] using hsum l hl)

/-- K13: the variance of the spacings stays bounded. -/
theorem variance_le {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    variance (spacings α ε N) ≤ ((ra α ε + rb α ε : ℕ) : ℝ) ^ 2 := by
  apply variance_le_sq
  intro d hd
  have h := spacing_mem hα hε hε1 (mem_spacings hd)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> omega

end ThreeGap

namespace ThreeGap

open Filter Topology

/-! ### Equidistribution of `n α − c` on intervals (Weyl, by blocks of a good denominator) -/

/-- `cnt α c s t N`: the number of `1 ≤ n ≤ N` with `s ≤ {n α − c} ≤ t`. -/
noncomputable def cnt (α c s t : ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n : ℕ =>
    s ≤ Int.fract ((n : ℝ) * α - c) ∧ Int.fract ((n : ℝ) * α - c) ≤ t)).card

/-- E0: good rational approximations `|q α − p| < 1/q`, `gcd(p, q) = 1`, with arbitrarily large `q`. -/
theorem exists_good_den {α : ℝ} (hα : Irrational α) (Q : ℕ) :
    ∃ q : ℕ, Q < q ∧ ∃ p : ℤ, Nat.Coprime p.natAbs q ∧ |(q : ℝ) * α - p| < 1 / q := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt ((|α| + 1) * (Q : ℝ))
  let s : Finset ℚ :=
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).product (Finset.range (Q + 1))).image
      (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)
  obtain ⟨r, hr, hrs⟩ :=
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα).exists_notMem_finset s
  change |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 at hr
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hnum : (r.num : ℝ) = (r : ℝ) * r.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (ne_of_gt hd)]
  have hlarge : Q < r.den := by
    by_contra hn
    have hden : r.den ≤ Q := by omega
    have hden' : (r.den : ℝ) ≤ Q := by exact_mod_cast hden
    have herr : |α - (r : ℝ)| < 1 := by
      apply lt_of_lt_of_le hr
      apply (div_le_one (sq_pos_of_pos hd)).mpr
      nlinarith
    have hrabs : |(r : ℝ)| ≤ |α| + 1 := by
      have ht := abs_add_le (r - α : ℝ) α
      rw [sub_add_cancel, abs_sub_comm] at ht
      linarith
    have hnabs : |(r.num : ℝ)| ≤ (M : ℝ) := by
      rw [hnum, abs_mul, abs_of_pos hd]
      calc
        |(r : ℝ)| * (r.den : ℝ) ≤ (|α| + 1) * r.den :=
          mul_le_mul_of_nonneg_right hrabs hd.le
        _ ≤ (|α| + 1) * Q :=
          mul_le_mul_of_nonneg_left hden' (by positivity)
        _ ≤ M := hM.le
    have hnlo : -(M : ℤ) ≤ r.num := by
      exact_mod_cast (abs_le.mp hnabs).1
    have hnhi : r.num ≤ (M : ℤ) := by
      exact_mod_cast (abs_le.mp hnabs).2
    apply hrs
    apply Finset.mem_image.mpr
    refine ⟨(r.num, r.den), ?_, Rat.num_div_den r⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩, Finset.mem_range.mpr (by omega)⟩
  refine ⟨r.den, hlarge, r.num, r.reduced, ?_⟩
  calc
    |(r.den : ℝ) * α - r.num| = (r.den : ℝ) * |α - (r : ℝ)| := by
      rw [hnum, mul_comm (r : ℝ) (r.den : ℝ), ← mul_sub, abs_mul, abs_of_pos hd]
    _ < (r.den : ℝ) * (1 / (r.den : ℝ) ^ 2) := mul_lt_mul_of_pos_left hr hd
    _ = 1 / (r.den : ℝ) := by
      field_simp


/-- E1: of the `q` equally spaced points `{z + k/q}`, at least `q (B − A) − 2` lie in `[A, B] ⊆ [0, 1]`. -/
theorem card_spaced_ge {q : ℕ} (hq : 0 < q) (z A B : ℝ) (hA : 0 ≤ A) (hB : B ≤ 1) :
    (q : ℝ) * (B - A) - 2 ≤ (((Finset.range q).filter (fun k : ℕ =>
      A ≤ Int.fract (z + (k : ℝ) / q) ∧ Int.fract (z + (k : ℝ) / q) ≤ B)).card : ℝ) := by
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqr
  let lo : ℤ := ⌈(q : ℝ) * (A - z)⌉
  let hi : ℤ := ⌈(q : ℝ) * (B - z)⌉
  let s : Finset ℤ := Finset.Ico lo hi
  let f : ℤ → ℕ := fun j => (j % (q : ℤ)).toNat
  have hfcast (j : ℤ) : (f j : ℝ) = ((j % (q : ℤ) : ℤ) : ℝ) := by
    dsimp [f]
    exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg j (ne_of_gt hqi)))
  have hfbound (j : ℤ) : f j < q := by
    have hmod := Int.emod_lt_of_pos j hqi
    have hnon := Int.emod_nonneg j (ne_of_gt hqi)
    dsimp [f]
    omega
  have hbounds (j : ℤ) (hj : j ∈ s) :
      A ≤ z + (j : ℝ) / q ∧ z + (j : ℝ) / q < B := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hl : (q : ℝ) * (A - z) ≤ j := Int.ceil_le.mp hlo
    have hh : (j : ℝ) < (q : ℝ) * (B - z) := Int.lt_ceil.mp hhi
    constructor
    · have := (le_div_iff₀ hqr).mpr (show (A - z) * q ≤ (j : ℝ) by nlinarith [hl])
      linarith
    · have := (div_lt_iff₀ hqr).mpr (show (j : ℝ) < (B - z) * q by nlinarith [hh])
      linarith
  have hfract (j : ℤ) (hj : j ∈ s) :
      Int.fract (z + (f j : ℝ) / q) = z + (j : ℝ) / q := by
    have hb := hbounds j hj
    have he : z + (f j : ℝ) / q =
        (z + (j : ℝ) / q) - ((j / (q : ℤ) : ℤ) : ℝ) := by
      rw [hfcast]
      have hd := Int.emod_add_mul_ediv j (q : ℤ)
      have hdr : ((j % (q : ℤ) : ℤ) : ℝ) +
          (q : ℝ) * ((j / (q : ℤ) : ℤ) : ℝ) = (j : ℝ) := by
        exact_mod_cast hd
      field_simp
      nlinarith [hdr]
    rw [he, Int.fract_sub_intCast]
    exact Int.fract_eq_self.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hc : s.card ≤ ((Finset.range q).filter (fun k : ℕ =>
      A ≤ Int.fract (z + (k : ℝ) / q) ∧ Int.fract (z + (k : ℝ) / q) ≤ B)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      change f j ∈ (Finset.range q).filter (fun k : ℕ =>
        A ≤ Int.fract (z + (k : ℝ) / q) ∧ Int.fract (z + (k : ℝ) / q) ≤ B)
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [hfract j hj]
      exact ⟨hfbound j, (hbounds j hj).1, (hbounds j hj).2.le⟩
    · intro i hi j hj he
      have he' : z + (i : ℝ) / q = z + (j : ℝ) / q := by
        rw [← hfract i hi, ← hfract j hj, he]
      have hij : (i : ℝ) = j := by
        have := (div_left_inj' hqne).mp (add_left_cancel he')
        exact this
      exact_mod_cast hij
  have hcard : (hi : ℝ) - lo ≤ (s.card : ℝ) := by
    have ht : hi - lo ≤ ((hi - lo).toNat : ℤ) := Int.self_le_toNat _
    have htr : ((hi - lo : ℤ) : ℝ) ≤ (((hi - lo).toNat : ℕ) : ℝ) := by
      exact_mod_cast ht
    simpa [s, Int.card_Ico] using htr
  have hlo : (lo : ℝ) < (q : ℝ) * (A - z) + 1 := Int.ceil_lt_add_one _
  have hhi : (q : ℝ) * (B - z) ≤ (hi : ℝ) := Int.le_ceil _
  have hcr : (s.card : ℝ) ≤ (((Finset.range q).filter (fun k : ℕ =>
      A ≤ Int.fract (z + (k : ℝ) / q) ∧ Int.fract (z + (k : ℝ) / q) ≤ B)).card : ℝ) := by
    exact_mod_cast hc
  nlinarith

/-- E1b: for `p` coprime to `q`, the points `{z + j p / q}`, `j < q`, are the points `{z + k / q}`. -/
theorem card_spaced_perm {q : ℕ} (hq : 0 < q) {p : ℤ} (hcop : Nat.Coprime p.natAbs q) (z A B : ℝ) :
    ((Finset.range q).filter (fun j : ℕ =>
      A ≤ Int.fract (z + (j : ℝ) * p / q) ∧ Int.fract (z + (j : ℝ) * p / q) ≤ B)).card =
    ((Finset.range q).filter (fun k : ℕ =>
      A ≤ Int.fract (z + (k : ℝ) / q) ∧ Int.fract (z + (k : ℝ) / q) ≤ B)).card := by
  classical
  let f : ℕ → ℕ := fun j => (((j : ℤ) * p) % (q : ℤ)).toNat
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hfcast (j : ℕ) : (f j : ℤ) = ((j : ℤ) * p) % (q : ℤ) := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqz))
  have hfmem (j : ℕ) : f j ∈ Finset.range q := by
    apply Finset.mem_range.mpr
    have hlt := Int.emod_lt_of_pos ((j : ℤ) * p) hqz
    rw [← hfcast j] at hlt
    exact_mod_cast hlt
  have hgin : Int.gcd (q : ℤ) p = 1 := by
    simpa [Int.gcd_def, Nat.gcd_comm] using hcop.gcd_eq_one
  have hinj : Set.InjOn f (Finset.range q : Set ℕ) := by
    intro j hj k hk heq
    have hm : Int.ModEq (q : ℤ) ((j : ℤ) * p) ((k : ℤ) * p) := by
      change ((j : ℤ) * p) % (q : ℤ) = ((k : ℤ) * p) % (q : ℤ)
      rw [← hfcast j, ← hfcast k, heq]
    have hc := hm.cancel_right_div_gcd hqz
    rw [hgin, Int.natCast_one, Int.ediv_one] at hc
    have hjz : (j : ℤ) < q := by exact_mod_cast Finset.mem_range.mp hj
    have hkz : (k : ℤ) < q := by exact_mod_cast Finset.mem_range.mp hk
    change (j : ℤ) % (q : ℤ) = (k : ℤ) % (q : ℤ) at hc
    rw [Int.emod_eq_of_lt (by positivity) hjz,
      Int.emod_eq_of_lt (by positivity) hkz] at hc
    exact_mod_cast hc
  have hsurj : Set.SurjOn f (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le f (fun j _ => hfmem j) hinj le_rfl
  have hfract (j : ℕ) :
      Int.fract (z + (j : ℝ) * p / q) = Int.fract (z + (f j : ℝ) / q) := by
    have hfreal : (f j : ℝ) = ((((j : ℤ) * p) % (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hfcast j
    have hd : (q : ℝ) * ((((j : ℤ) * p) / (q : ℤ) : ℤ) : ℝ) +
        ((((j : ℤ) * p) % (q : ℤ) : ℤ) : ℝ) = (j : ℝ) * p := by
      exact_mod_cast Int.mul_ediv_add_emod ((j : ℤ) * p) (q : ℤ)
    apply Int.fract_eq_fract.mpr
    refine ⟨((j : ℤ) * p) / (q : ℤ), ?_⟩
    calc
      z + (j : ℝ) * p / q - (z + (f j : ℝ) / q) =
          ((j : ℝ) * p - (f j : ℝ)) / q := by ring
      _ = ((((j : ℤ) * p) / (q : ℤ) : ℤ) : ℝ) := by
        apply (div_eq_iff hqr).2
        rw [hfreal]
        nlinarith [hd]
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj, hbounds⟩
    exact Finset.mem_filter.mpr ⟨hfmem j, by simpa only [← hfract j] using hbounds⟩
  · intro j hj k hk heq
    exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 heq
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk, hbounds⟩
    obtain ⟨j, hj, heq⟩ := hsurj hk
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, heq⟩
    simpa only [hfract j, heq] using hbounds

/-- E2: in every block of `q` consecutive indices, at least `q (t − s) − 4` of the points `{n α − c}`
lie in `[s, t] ⊆ [0, 1]`, when `|q α − p| < 1/q` with `p` coprime to `q`. -/
theorem block_ge {α : ℝ} {q : ℕ} (hq : 0 < q) {p : ℤ} (hcop : Nat.Coprime p.natAbs q)
    (hpq : |(q : ℝ) * α - p| < 1 / q) (c s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (m : ℕ) :
    (q : ℝ) * (t - s) - 4 ≤ (((Finset.range q).filter (fun j : ℕ =>
      s ≤ Int.fract (((m + j : ℕ) : ℝ) * α - c) ∧
        Int.fract (((m + j : ℕ) : ℝ) * α - c) ≤ t)).card : ℝ) := by
  classical
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqR
  let z : ℝ := (m : ℝ) * α - c
  let A : ℝ := s + 1 / q
  let B : ℝ := t - 1 / q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : B ≤ 1 := by
    dsimp [B]
    have : 0 < (1 : ℝ) / q := one_div_pos.mpr hqR
    linarith
  have hcount := card_spaced_ge hq z A B hA hB
  rw [← card_spaced_perm hq hcop z A B] at hcount
  have hsub :
      ((Finset.range q).filter (fun j : ℕ =>
        A ≤ Int.fract (z + (j : ℝ) * p / q) ∧
          Int.fract (z + (j : ℝ) * p / q) ≤ B)) ⊆
      ((Finset.range q).filter (fun j : ℕ =>
        s ≤ Int.fract (((m + j : ℕ) : ℝ) * α - c) ∧
          Int.fract (((m + j : ℕ) : ℝ) * α - c) ≤ t)) := by
    intro j hj
    obtain ⟨hjr, hjs, hjt⟩ := Finset.mem_filter.mp hj
    have hjq : (j : ℝ) < q := by exact_mod_cast Finset.mem_range.mp hjr
    let e : ℝ := (j : ℝ) * ((q : ℝ) * α - p) / q
    have he : |e| < 1 / q := by
      calc
        |e| = ((j : ℝ) / q) * |(q : ℝ) * α - p| := by
          dsimp [e]
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hqR]
          ring
        _ ≤ ((j : ℝ) / q) * (1 / q) :=
          mul_le_mul_of_nonneg_left (le_of_lt hpq)
            (div_nonneg (Nat.cast_nonneg j) (le_of_lt hqR))
        _ < 1 * (1 / q) :=
          mul_lt_mul_of_pos_right ((div_lt_one hqR).mpr hjq) (one_div_pos.mpr hqR)
        _ = 1 / q := one_mul _
    obtain ⟨he0, he1⟩ := abs_lt.mp he
    have hsplit : ((m + j : ℕ) : ℝ) * α - c = z + (j : ℝ) * p / q + e := by
      dsimp [z, e]
      rw [Nat.cast_add]
      field_simp
      <;> ring
    have hlow : 0 ≤ Int.fract (z + (j : ℝ) * p / q) + e := by
      dsimp [A] at hjs
      linarith
    have hhigh : Int.fract (z + (j : ℝ) * p / q) + e < 1 := by
      dsimp [B] at hjt
      linarith
    have hf : Int.fract (z + (j : ℝ) * p / q + e) =
        Int.fract (z + (j : ℝ) * p / q) + e := by
      apply Int.fract_eq_iff.mpr
      refine ⟨hlow, hhigh, ⌊z + (j : ℝ) * p / q⌋, ?_⟩
      rw [Int.fract]
      ring
    apply Finset.mem_filter.mpr
    refine ⟨hjr, ?_, ?_⟩
    · rw [hsplit, hf]
      dsimp [A] at hjs
      linarith
    · rw [hsplit, hf]
      dsimp [B] at hjt
      linarith
  have hcard := Finset.card_le_card hsub
  have hcardR :
      ((((Finset.range q).filter (fun j : ℕ =>
        A ≤ Int.fract (z + (j : ℝ) * p / q) ∧
          Int.fract (z + (j : ℝ) * p / q) ≤ B)).card) : ℝ) ≤
      ((((Finset.range q).filter (fun j : ℕ =>
        s ≤ Int.fract (((m + j : ℕ) : ℝ) * α - c) ∧
          Int.fract (((m + j : ℕ) : ℝ) * α - c) ≤ t)).card) : ℝ) := by
    exact_mod_cast hcard
  have heq : (q : ℝ) * (B - A) - 2 = (q : ℝ) * (t - s) - 4 := by
    dsimp [A, B]
    field_simp
    <;> ring
  rw [heq] at hcount
  exact hcount.trans hcardR

namespace CodexW47893

lemma blocks_le (P : ℕ → Prop) [DecidablePred P] (q L N : ℕ)
    (hLN : L * q ≤ N) :
    (∑ i ∈ Finset.range L,
      ((Finset.range q).filter (fun j => P (1 + i * q + j))).card) ≤
      ((Finset.Icc 1 N).filter P).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z => 1 + z.1 * q + z.2)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_filter] at hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, hz.2.2⟩
    have hi : (z.1 + 1) * q ≤ L * q := Nat.mul_le_mul_right q (by omega)
    nlinarith [hz.2.1]
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_filter] at ha hb
    have hi : a.1 = b.1 := by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · have hh : (a.1 + 1) * q ≤ b.1 * q := Nat.mul_le_mul_right q (by omega)
        nlinarith [ha.2.1, hb.2.1]
      · exact h
      · have hh : (b.1 + 1) * q ≤ a.1 * q := Nat.mul_le_mul_right q (by omega)
        nlinarith [ha.2.1, hb.2.1]
    have hj : a.2 = b.2 := by simpa [hi] using hab
    exact Sigma.ext hi (heq_of_eq hj)

end CodexW47893

/-- E3: `N (t − s) − 4 N / q − q ≤ cnt α c s t N`. -/
theorem cnt_ge {α : ℝ} {q : ℕ} (hq : 0 < q) {p : ℤ} (hcop : Nat.Coprime p.natAbs q)
    (hpq : |(q : ℝ) * α - p| < 1 / q) (c s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (N : ℕ) :
    (N : ℝ) * (t - s) - 4 * N / q - q ≤ (cnt α c s t N : ℝ) := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcnt : (0 : ℝ) ≤ cnt α c s t N := Nat.cast_nonneg _
  by_cases hst : s ≤ t
  · let L := N / q
    have hLN : L * q ≤ N := Nat.div_mul_le_self N q
    have hb : (L : ℝ) * ((q : ℝ) * (t - s) - 4) ≤ cnt α c s t N := by
      calc
        (L : ℝ) * ((q : ℝ) * (t - s) - 4) =
            ∑ i ∈ Finset.range L, ((q : ℝ) * (t - s) - 4) := by simp [mul_sub]
        _ ≤ ∑ i ∈ Finset.range L,
            (((Finset.range q).filter (fun j : ℕ =>
              s ≤ Int.fract (((1 + i * q + j : ℕ) : ℝ) * α - c) ∧
              Int.fract (((1 + i * q + j : ℕ) : ℝ) * α - c) ≤ t)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact block_ge hq hcop hpq c s t hs ht (1 + i * q)
        _ ≤ cnt α c s t N := by
          exact_mod_cast CodexW47893.blocks_le
            (fun n => s ≤ Int.fract ((n : ℝ) * α - c) ∧
              Int.fract ((n : ℝ) * α - c) ≤ t) q L N hLN
    have hLN' : (L : ℝ) * q ≤ N := by exact_mod_cast hLN
    have hL : (L : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hqR).2 hLN'
    have hr : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N hq
    have he : (L : ℝ) * q + (N % q : ℕ) = N := by
      exact_mod_cast (show L * q + N % q = N by
        simpa [L, Nat.mul_comm] using Nat.div_add_mod N q)
    have hd : 0 ≤ t - s := sub_nonneg.mpr hst
    have hd1 : t - s ≤ 1 := by linarith
    have herr : ((N % q : ℕ) : ℝ) * (t - s) ≤ (N % q : ℕ) := by
      nlinarith [(Nat.cast_nonneg (N % q) : (0 : ℝ) ≤ (N % q : ℕ))]
    have hmain : (N : ℝ) * (t - s) - q ≤ (L : ℝ) * q * (t - s) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (N % q) : (0 : ℝ) ≤ (N % q : ℕ)) hd]
    have hfour : 4 * (L : ℝ) ≤ 4 * N / q := by
      calc
        4 * (L : ℝ) ≤ 4 * ((N : ℝ) / q) := mul_le_mul_of_nonneg_left hL (by norm_num)
        _ = 4 * N / q := by ring
    nlinarith
  · have hd : t - s ≤ 0 := by linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hd
    have hdiv : (0 : ℝ) ≤ 4 * N / q := by positivity
    linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- E4: **equidistribution**: the proportion of `1 ≤ n ≤ N` with `{n α − c} ∈ [s, t]` tends to `t − s`. -/
theorem tendsto_cnt {α : ℝ} (hα : Irrational α) (c : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    Tendsto (fun N : ℕ => (cnt α c s t N : ℝ) / N) atTop (𝓝 (t - s)) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨Q, hQ⟩ := exists_nat_gt (64 / δ)
  obtain ⟨q, hQq, p, hcop, hpq⟩ := exists_good_den hα Q
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqbig : 64 / δ < (q : ℝ) :=
    lt_trans hQ (by exact_mod_cast hQq)
  have hqsmall : 4 / (q : ℝ) < δ / 16 := by
    apply (div_lt_iff₀ hqr).mpr
    have h := (div_lt_iff₀ hδ).mp hqbig
    nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * (q : ℝ) / δ)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hNbig : 8 * (q : ℝ) / δ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have hNr : (0 : ℝ) < N :=
    lt_trans (by positivity) hNbig
  have hNsmall : (q : ℝ) / N < δ / 8 := by
    apply (div_lt_iff₀ hNr).mpr
    have h := (div_lt_iff₀ hδ).mp hNbig
    nlinarith
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      b - a - 4 / (q : ℝ) - (q : ℝ) / N ≤ (cnt α c a b N : ℝ) / N := by
    apply (le_div_iff₀ hNr).mpr
    calc
      _ = (N : ℝ) * (b - a) - 4 * N / q - q := by
        field_simp
        <;> ring
      _ ≤ _ := cnt_ge hq hcop hpq c a b ha hb N
  have hlow := hbound s t hs ht
  have hleft := hbound 0 (s - δ / 8) (by norm_num) (by linarith)
  have hright := hbound (t + δ / 8) 1 (by linarith) (by norm_num)
  have hsum :
      cnt α c 0 (s - δ / 8) N + cnt α c s t N + cnt α c (t + δ / 8) 1 N ≤ N := by
    let A := (Finset.Icc 1 N).filter (fun n : ℕ =>
      0 ≤ Int.fract ((n : ℝ) * α - c) ∧ Int.fract ((n : ℝ) * α - c) ≤ s - δ / 8)
    let B := (Finset.Icc 1 N).filter (fun n : ℕ =>
      s ≤ Int.fract ((n : ℝ) * α - c) ∧ Int.fract ((n : ℝ) * α - c) ≤ t)
    let C := (Finset.Icc 1 N).filter (fun n : ℕ =>
      t + δ / 8 ≤ Int.fract ((n : ℝ) * α - c) ∧ Int.fract ((n : ℝ) * α - c) ≤ 1)
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro n hnA hnB
      have hA := (Finset.mem_filter.mp hnA).2.2
      have hB := (Finset.mem_filter.mp hnB).2.1
      linarith
    have hAC : Disjoint A C := by
      apply Finset.disjoint_left.mpr
      intro n hnA hnC
      have hA := (Finset.mem_filter.mp hnA).2.2
      have hC := (Finset.mem_filter.mp hnC).2.1
      linarith
    have hBC : Disjoint B C := by
      apply Finset.disjoint_left.mpr
      intro n hnB hnC
      have hB := (Finset.mem_filter.mp hnB).2.2
      have hC := (Finset.mem_filter.mp hnC).2.1
      linarith
    change A.card + B.card + C.card ≤ N
    calc
      _ = ((A ∪ B) ∪ C).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
          Finset.card_union_of_disjoint hAB]
      _ ≤ (Finset.Icc 1 N).card := by
        apply Finset.card_le_card
        intro n hn
        rcases Finset.mem_union.mp hn with hn | hn
        · rcases Finset.mem_union.mp hn with hn | hn
          · exact (Finset.mem_filter.mp hn).1
          · exact (Finset.mem_filter.mp hn).1
        · exact (Finset.mem_filter.mp hn).1
      _ = N := by simp
  have hsumr :
      (cnt α c 0 (s - δ / 8) N : ℝ) + (cnt α c s t N : ℝ) +
        (cnt α c (t + δ / 8) 1 N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hsum
  have hsumd := div_le_div_of_nonneg_right hsumr hNr.le
  rw [add_div, add_div, div_self (ne_of_gt hNr)] at hsumd
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### The first-return time as a function of the starting point -/

/-- `u = {a α}`. -/
noncomputable def uu (α ε : ℝ) : ℝ := Int.fract ((ra α ε : ℝ) * α)

/-- `w = {b α}`. -/
noncomputable def ww (α ε : ℝ) : ℝ := Int.fract ((rb α ε : ℝ) * α)

/-- R1: the inequalities between `u`, `w` and `ε` behind the three-gap structure. -/
theorem uw_facts {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    uu α ε ≤ ε ∧ 1 - ε ≤ ww α ε ∧ ww α ε < 1 ∧ uu α ε ≤ ww α ε ∧ ε < uu α ε + 1 - ww α ε ∧
      (ra α ε < rb α ε → uu α ε < 1 - ε) ∧ (rb α ε < ra α ε → ε < ww α ε) := by
  let a := ra α ε
  let b := rb α ε
  let u := Int.fract ((a : ℝ) * α)
  let w := Int.fract ((b : ℝ) * α)
  change u ≤ ε ∧ 1 - ε ≤ w ∧ w < 1 ∧ u ≤ w ∧ ε < u + 1 - w ∧
    (a < b → u < 1 - ε) ∧ (b < a → ε < w)
  obtain ⟨ha, hu, hamin⟩ := ra_spec hα hε
  obtain ⟨hb, hw, hbmin⟩ := rb_spec hα hε
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  change u ≤ ε at hu
  change 1 - ε ≤ w at hw
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hw1 : w < 1 := Int.fract_lt_one _
  have hab : a < b → u < 1 - ε := fun h => hbmin a ha h
  have hba : b < a → ε < w := fun h => hamin b hb h
  have huw : u ≤ w := by
    rcases lt_trichotomy a b with h | h | h
    · have := hab h
      linarith
    · have he : u = w := by simp only [u, w, h]
      exact he.le
    · have := hba h
      linarith
  refine ⟨hu, hw, hw1, huw, ?_, hab, hba⟩
  rcases lt_trichotomy a b with h | h | h
  · have hd : Int.fract (((b - a : ℕ) : ℝ) * α) = w - u := by
      rw [Nat.cast_sub h.le, sub_mul]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋, ?_⟩
      simp only [Int.cast_sub, u, w, Int.fract]
      ring
    have hmin := hbmin (b - a) (by omega) (by change b - a < b; omega)
    rw [hd] at hmin
    linarith
  · have he : u = w := by simp only [u, w, h]
    linarith
  · have hstrict : u < w := lt_of_le_of_lt hu (hba h)
    have hd : Int.fract (((a - b : ℕ) : ℝ) * α) = u - w + 1 := by
      rw [Nat.cast_sub h.le, sub_mul]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith,
        ⌊(a : ℝ) * α⌋ - ⌊(b : ℝ) * α⌋ - 1, ?_⟩
      simp only [Int.cast_sub, Int.cast_one, u, w, Int.fract]
      ring
    have hmin := hamin (a - b) (by omega) (by change a - b < a; omega)
    rw [hd] at hmin
    linarith

/-- The first-return time from `x ∈ [0, ε]`: `a` on `[0, ε − u]`, `b` on `[1 − w, ε]`, `a + b` between. -/
noncomputable def ret (α ε x : ℝ) : ℕ :=
  if x ≤ ε - uu α ε then ra α ε else if 1 - ww α ε ≤ x then rb α ε else ra α ε + rb α ε

/-- R2: `ret α ε x` is the first return time to `[0, ε]` from `x ∈ [0, ε]`. -/
theorem ret_spec {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hxε : x ≤ ε) :
    1 ≤ ret α ε x ∧ Int.fract (x + (ret α ε x : ℝ) * α) ≤ ε ∧
      ∀ k : ℕ, 1 ≤ k → k < ret α ε x → ε < Int.fract (x + (k : ℝ) * α) := by
  obtain ⟨T, hT, hreturn, hfirst⟩ := returnTime_mem hα hε hε1 hx0 hxε
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  have ha := (ra_spec hα hε).1
  have hb := (rb_spec hα hε).1
  obtain ⟨hu, hw, hw1, huw, hgap, hab, hba⟩ := uw_facts hα hε hε1
  have hra : Int.fract (x + (ra α ε : ℝ) * α) ≤ ε ↔
      uu α ε ≤ ε - x ∨ 1 - x ≤ uu α ε :=
    CodexW28489.return_iff hε1 hx0 hxε _
  have hrb : Int.fract (x + (rb α ε : ℝ) * α) ≤ ε ↔
      ww α ε ≤ ε - x ∨ 1 - x ≤ ww α ε :=
    CodexW28489.return_iff hε1 hx0 hxε _
  have hmin (k : ℕ) (hk : 1 ≤ k)
      (hr : Int.fract (x + (k : ℝ) * α) ≤ ε) : T ≤ k := by
    by_contra hn
    have := hfirst k hk (by omega)
    linarith
  have hpos : 1 ≤ T := by
    rcases hT with hT | hT | hT <;> omega
  have heq : T = ret α ε x := by
    unfold ret
    by_cases hx : x ≤ ε - uu α ε
    · rw [if_pos hx]
      have hle : T ≤ ra α ε :=
        hmin _ ha (hra.mpr (Or.inl (by linarith)))
      rcases hT with hTa | hTb | hTab
      · exact hTa
      · by_contra hn
        have hlt : rb α ε < ra α ε := by omega
        have hwε := hba hlt
        have hr := hrb.mp (by simpa only [hTb] using hreturn)
        rcases hr with hr | hr <;> linarith
      · omega
    · rw [if_neg hx]
      by_cases hxw : 1 - ww α ε ≤ x
      · rw [if_pos hxw]
        have hle : T ≤ rb α ε :=
          hmin _ hb (hrb.mpr (Or.inr (by linarith)))
        rcases hT with hTa | hTb | hTab
        · by_contra hn
          have hlt : ra α ε < rb α ε := by omega
          have huε := hab hlt
          have hr := hra.mp (by simpa only [hTa] using hreturn)
          rcases hr with hr | hr <;> linarith
        · exact hTb
        · omega
      · rw [if_neg hxw]
        rcases hT with hTa | hTb | hTab
        · have hr := hra.mp (by simpa only [hTa] using hreturn)
          rcases hr with hr | hr <;> linarith
        · have hr := hrb.mp (by simpa only [hTb] using hreturn)
          rcases hr with hr | hr <;> linarith
        · exact hTab
  rw [← heq]
  exact ⟨hpos, hreturn, hfirst⟩

end ThreeGap


namespace Sol457623

open OMA.S_mo_457623 Filter Topology
open ThreeGap hiding variance spacings

/-- S0: the orbit shifts: `{(n + k) α − c} = {{n α − c} + k α}`. -/
theorem fract_shift (α c : ℝ) (n k : ℕ) :
    Int.fract (((n + k : ℕ) : ℝ) * α - c) = Int.fract (Int.fract ((n : ℝ) * α - c) + (k : ℝ) * α) := by
  rw [Nat.cast_add, add_mul]
  apply Int.fract_eq_fract.mpr
  refine ⟨Int.floor ((n : ℝ) * α - c), ?_⟩
  have h := Int.self_sub_fract ((n : ℝ) * α - c)
  linarith

namespace CodexW78463

lemma gaps_map (l : List ℕ) (f : ℕ → ℕ) (hl : l.Pairwise (· < ·))
    (hstep : ∀ m ∈ l, ∀ n ∈ l, m < n →
      (∀ k ∈ l, m < k → k < n → False) → n - m = f m) :
    List.zipWith (fun m n => n - m) l l.tail = l.dropLast.map f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have ha := (List.pairwise_cons.mp hl).1
      have ht := (List.pairwise_cons.mp hl).2
      have hab : b - a = f a := by
        apply hstep a (by simp) b (by simp) (ha b (by simp))
        intro k hk hak hkb
        simp only [List.mem_cons] at hk
        rcases hk with rfl | rfl | hk
        · omega
        · omega
        · have hbk := (List.pairwise_cons.mp ht).1 k hk
          omega
      have htail := ih ht (by
        intro m hm n hn hmn hgap
        apply hstep m (by simp [hm]) n (by simp [hn]) hmn
        intro k hk hmk hkn
        rcases List.mem_cons.mp hk with rfl | hk
        · have ham := ha m hm
          omega
        · exact hgap k hk hmk hkn)
      simpa only [List.tail_cons, List.zipWith_cons_cons, List.dropLast_cons_cons,
        List.map_cons, hab] using congrArg (List.cons (f a)) htail

end CodexW78463

/-- S1: the spacings are the first-return times of the hits, except the last hit. -/
theorem spacings_eq {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    spacings α c ε N =
      (hits α c ε N).dropLast.map (fun n : ℕ => ret α ε (Int.fract ((n : ℝ) * α - c))) := by
  classical
  let l := hits α c ε N
  have hl : l.Pairwise (· < ·) := by
    exact ((Finset.Icc 1 N).filter
      (fun n : ℕ => Int.fract ((n : ℝ) * α - c) ≤ ε)).sortedLT_sort.pairwise
  have hmem (m : ℕ) : m ∈ l ↔
      1 ≤ m ∧ m ≤ N ∧ Int.fract ((m : ℝ) * α - c) ≤ ε := by
    simp only [l, hits, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
    tauto
  apply CodexW78463.gaps_map l _ hl
  intro m hm n hn hmn hgap
  have hm' := (hmem m).mp hm
  have hn' := (hmem n).mp hn
  let T := ret α ε (Int.fract ((m : ℝ) * α - c))
  obtain ⟨hTpos, hreturn, hfirst⟩ :=
    ret_spec hα hε hε1 (Int.fract_nonneg ((m : ℝ) * α - c)) hm'.2.2
  change 1 ≤ T at hTpos
  have hnext : Int.fract (((m + T : ℕ) : ℝ) * α - c) ≤ ε := by
    rw [fract_shift]
    exact hreturn
  have hge : m + T ≤ n := by
    by_contra h
    have hbad := hfirst (n - m) (by omega) (by change n - m < T; omega)
    rw [← fract_shift, Nat.add_sub_of_le (by omega)] at hbad
    exact (not_lt_of_ge hn'.2.2) hbad
  have hle : n ≤ m + T := by
    by_contra h
    apply hgap (m + T) ((hmem (m + T)).mpr ⟨by omega, by omega, hnext⟩)
      (by omega) (by omega)
  change n - m = T
  omega

/-- S2: the number of hits is `cnt α c 0 ε N`, and there is one spacing fewer. -/
theorem length_hits (α c ε : ℝ) (N : ℕ) :
    (hits α c ε N).length = cnt α c 0 ε N ∧ (spacings α c ε N).length = cnt α c 0 ε N - 1 := by
  classical
  have h : (hits α c ε N).length = cnt α c 0 ε N := by
    simp [hits, cnt, Int.fract_nonneg]
  refine ⟨h, ?_⟩
  simp only [spacings, List.length_zipWith, List.length_tail, h]
  exact min_eq_right (Nat.sub_le _ _)

namespace CodexW85355

lemma sum_two_tests (s : Finset ℕ) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (A B C : ℝ)
    (hd : ∀ i ∈ s, ¬ (p i ∧ q i)) :
    (∑ i ∈ s, if p i then A else if q i then B else C) =
      A * (s.filter p).card + B * (s.filter q).card +
        C * ((s.card : ℝ) - (s.filter p).card - (s.filter q).card) := by
  classical
  calc
    _ = ∑ i ∈ s, ((if p i then A - C else 0) +
        (if q i then B - C else 0) + C) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : p i
      · have hq : ¬ q i := fun hq => hd i hi ⟨hp, hq⟩
        simp only [if_pos hp, if_neg hq]
        ring
      · by_cases hq : q i <;> simp only [hp, hq, if_true, if_false] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul]
      ring

end CodexW85355

/-- S3: a sum over the hits of a function of the return time, in terms of three counts. -/
theorem sum_hits_ret {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) (N : ℕ)
    (h : ℕ → ℝ) :
    ((hits α c ε N).map (fun n : ℕ => h (ret α ε (Int.fract ((n : ℝ) * α - c))))).sum =
      h (ra α ε) * cnt α c 0 (ε - uu α ε) N + h (rb α ε) * cnt α c (1 - ww α ε) ε N +
        h (ra α ε + rb α ε) *
          ((cnt α c 0 ε N : ℝ) - cnt α c 0 (ε - uu α ε) N - cnt α c (1 - ww α ε) ε N) := by
  classical
  let S := (Finset.Icc 1 N).filter
    (fun n : ℕ => Int.fract ((n : ℝ) * α - c) ≤ ε)
  let p := fun n : ℕ => Int.fract ((n : ℝ) * α - c) ≤ ε - uu α ε
  let q := fun n : ℕ => 1 - ww α ε ≤ Int.fract ((n : ℝ) * α - c)
  have hu : 0 ≤ uu α ε := Int.fract_nonneg _
  have hsep : ε - uu α ε < 1 - ww α ε := by
    have hf := (uw_facts hα hε hε1).2.2.2.2.1
    linarith
  have hd : ∀ n ∈ S, ¬ (p n ∧ q n) := by
    intro n hn hpq
    dsimp [p, q] at hpq
    linarith [hpq.1, hpq.2]
  have hc : S.card = cnt α c 0 ε N := by
    simp [S, cnt, Int.fract_nonneg]
  have hca : (S.filter p).card = cnt α c 0 (ε - uu α ε) N := by
    unfold cnt
    congr 1
    ext n
    simp only [S, p, Finset.mem_filter]
    have hz := Int.fract_nonneg ((n : ℝ) * α - c)
    constructor
    · rintro ⟨⟨hn, he⟩, ha⟩
      exact ⟨hn, hz, ha⟩
    · rintro ⟨hn, hz, ha⟩
      exact ⟨⟨hn, by linarith⟩, ha⟩
  have hcb : (S.filter q).card = cnt α c (1 - ww α ε) ε N := by
    unfold cnt
    congr 1
    ext n
    simp only [S, q, Finset.mem_filter]
    tauto
  have hl : ((hits α c ε N).map
      (fun n : ℕ => h (ret α ε (Int.fract ((n : ℝ) * α - c))))).sum =
      ∑ n ∈ S, h (ret α ε (Int.fract ((n : ℝ) * α - c))) := by
    change ((S.sort (· ≤ ·)).map _).sum = _
    rw [((Finset.sort_perm_toList S (· ≤ ·)).map _).sum_eq]
    exact Finset.sum_map_toList _ _
  rw [hl]
  have hs := CodexW85355.sum_two_tests S p q
    (h (ra α ε)) (h (rb α ε)) (h (ra α ε + rb α ε)) hd
  simp only [hc, hca, hcb] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro n hn
  change h (if p n then ra α ε else if q n then rb α ε else ra α ε + rb α ε) =
    if p n then h (ra α ε) else if q n then h (rb α ε) else h (ra α ε + rb α ε)
  by_cases hp : p n <;> by_cases hq : q n <;> simp only [hp, hq, if_true, if_false]

/-- S4: a sum over the spacings differs from the sum over the hits by the last hit's term only. -/
theorem sum_spacings_bounds {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) (N : ℕ)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    ((hits α c ε N).map (fun n : ℕ => h (ret α ε (Int.fract ((n : ℝ) * α - c))))).sum -
        (h (ra α ε) + h (rb α ε) + h (ra α ε + rb α ε)) ≤
      ((spacings α c ε N).map (fun g => h g)).sum ∧
    ((spacings α c ε N).map (fun g => h g)).sum ≤
      ((hits α c ε N).map (fun n : ℕ => h (ret α ε (Int.fract ((n : ℝ) * α - c))))).sum := by
  classical
  rw [spacings_eq hα hε hε1 N]
  simp only [List.map_map, Function.comp_def]
  let l := hits α c ε N
  let f : ℕ → ℝ := fun n => h (ret α ε (Int.fract ((n : ℝ) * α - c)))
  change (l.map f).sum - (h (ra α ε) + h (rb α ε) + h (ra α ε + rb α ε)) ≤
      (l.dropLast.map f).sum ∧ (l.dropLast.map f).sum ≤ (l.map f).sum
  have ha := hh (ra α ε)
  have hb := hh (rb α ε)
  have hab := hh (ra α ε + rb α ε)
  by_cases hl : l = []
  · simp only [hl, List.dropLast_nil, List.map_nil, List.sum_nil]
    constructor <;> linarith
  · have hs : (l.map f).sum = (l.dropLast.map f).sum + f (l.getLast hl) := by
      have he := congrArg (fun t : List ℕ => (t.map f).sum)
        (List.dropLast_append_getLast hl)
      simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero] using he.symm
    have hzero : 0 ≤ f (l.getLast hl) := hh _
    have hbound : f (l.getLast hl) ≤
        h (ra α ε) + h (rb α ε) + h (ra α ε + rb α ε) := by
      dsimp [f]
      unfold ret
      split_ifs <;> linarith
    constructor <;> linarith

/-- S5: the sum of the spacings is at most `N` (it telescopes to `last − first`). -/
theorem sum_spacings_le (α c ε : ℝ) (N : ℕ) :
    ((spacings α c ε N).map (fun g => (g : ℝ))).sum ≤ N := by
  classical
  have bound : ∀ (l : List ℕ) (a : ℕ),
      (a :: l).Pairwise (· < ·) → (∀ n ∈ a :: l, n ≤ N) →
      ((List.zipWith (fun m n => (n - m : ℕ)) (a :: l) l).map
        (fun g : ℕ => (g : ℝ))).sum + (a : ℝ) ≤ N := by
    intro l
    induction l with
    | nil =>
        intro a hs hb
        simpa using (show (a : ℝ) ≤ N by exact_mod_cast hb a (by simp))
    | cons b l ih =>
        intro a hs hb
        have hab : a ≤ b := le_of_lt ((List.pairwise_cons.mp hs).1 b (by simp))
        have ht := ih b (List.pairwise_cons.mp hs).2
          (fun n hn => hb n (List.mem_cons_of_mem a hn))
        simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
        rw [Nat.cast_sub hab]
        linarith
  let s := (Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α - c) ≤ ε)
  have hs : (hits α c ε N).Pairwise (· < ·) := s.sortedLT_sort.pairwise
  have hb : ∀ n ∈ hits α c ε N, n ≤ N := by
    intro n hn
    simp only [hits, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.2
  unfold spacings
  cases hl : hits α c ε N with
  | nil => simp
  | cons a l =>
      rw [hl] at hs hb
      have ht := bound l a hs hb
      simp only [List.tail_cons]
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      simpa [← List.map_eq_flatMap] using (le_trans (le_add_of_nonneg_right ha) ht)

/-- S6: normalised sums over the spacings converge. -/
theorem tendsto_sum {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    Tendsto (fun N : ℕ => ((spacings α c ε N).map (fun g => h g)).sum / N) atTop
      (𝓝 (h (ra α ε) * (ε - uu α ε) + h (rb α ε) * (ε - (1 - ww α ε)) +
        h (ra α ε + rb α ε) * (uu α ε + 1 - ww α ε - ε))) := by
  have hu0 : 0 ≤ uu α ε := Int.fract_nonneg _
  obtain ⟨hu, hw, hw1, _⟩ := uw_facts hα hε hε1
  have hA : Tendsto (fun N : ℕ => (cnt α c 0 (ε - uu α ε) N : ℝ) / N)
      atTop (𝓝 (ε - uu α ε)) := by
    simpa only [sub_zero] using
      tendsto_cnt hα c (s := 0) (t := ε - uu α ε) (by rfl)
        (by linarith) (by linarith)
  have hB := tendsto_cnt hα c (s := 1 - ww α ε) (t := ε)
    (by linarith) (by linarith) hε1.le
  have hC : Tendsto (fun N : ℕ => (cnt α c 0 ε N : ℝ) / N)
      atTop (𝓝 ε) := by
    simpa only [sub_zero] using tendsto_cnt hα c (s := 0) (t := ε)
      (by rfl) hε.le hε1.le
  let H : ℕ → ℝ := fun N =>
    ((hits α c ε N).map (fun n : ℕ => h (ret α ε (Int.fract ((n : ℝ) * α - c))))).sum
  let K := h (ra α ε) + h (rb α ε) + h (ra α ε + rb α ε)
  let L := h (ra α ε) * (ε - uu α ε) + h (rb α ε) * (ε - (1 - ww α ε)) +
    h (ra α ε + rb α ε) * (uu α ε + 1 - ww α ε - ε)
  have hH : Tendsto (fun N : ℕ => H N / N) atTop (𝓝 L) := by
    have hlim := ((hA.const_mul (h (ra α ε))).add
      (hB.const_mul (h (rb α ε)))).add
      (((hC.sub hA).sub hB).const_mul (h (ra α ε + rb α ε)))
    convert hlim using 1
    · funext N
      dsimp [H]
      rw [sum_hits_ret hα hε hε1 N h]
      ring
    · congr 1
      dsimp [L]
      ring
  have hlow : Tendsto (fun N : ℕ => (H N - K) / N) atTop (𝓝 L) := by
    simpa only [sub_zero, sub_div] using
      hH.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hH
  · intro N
    exact div_le_div_of_nonneg_right
      (sum_spacings_bounds hα hε hε1 N h hh).1 (Nat.cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right
      (sum_spacings_bounds hα hε hε1 N h hh).2 (Nat.cast_nonneg N)

/-- S7: the number of spacings divided by `N` tends to `ε`. -/
theorem tendsto_len {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun N : ℕ => ((spacings α c ε N).length : ℝ) / N) atTop (𝓝 ε) := by
  have hlen (l : List ℕ) : (l.map (fun _ => (1 : ℝ))).sum = (l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.cast_add, Nat.cast_one, add_comm]
  have he : (ε - uu α ε) + (ε - (1 - ww α ε)) +
      (uu α ε + 1 - ww α ε - ε) = ε := by ring
  simpa only [hlen, one_mul, he] using
    (tendsto_sum (c := c) hα hε hε1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one))

/-- `Q`: the limit of `(1/N) Σ g²`. -/
noncomputable def Qv (α ε : ℝ) : ℝ :=
  ((ra α ε : ℕ) : ℝ) ^ 2 * (ε - uu α ε) + ((rb α ε : ℕ) : ℝ) ^ 2 * (ε - (1 - ww α ε)) +
    ((ra α ε + rb α ε : ℕ) : ℝ) ^ 2 * (uu α ε + 1 - ww α ε - ε)

/-- `P`: the limit of `(1/N) Σ g`. -/
noncomputable def Pv (α ε : ℝ) : ℝ :=
  ((ra α ε : ℕ) : ℝ) * (ε - uu α ε) + ((rb α ε : ℕ) : ℝ) * (ε - (1 - ww α ε)) +
    ((ra α ε + rb α ε : ℕ) : ℝ) * (uu α ε + 1 - ww α ε - ε)

/-- S8: **the variance of the spacings converges**, to `Q/ε − (P/ε)²`. -/
theorem tendsto_variance {α c ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun N : ℕ => variance (spacings α c ε N)) atTop (𝓝 (Qv α ε / ε - (Pv α ε / ε) ^ 2)) := by
  have hQ : Tendsto
      (fun N : ℕ => ((spacings α c ε N).map (fun g => (g : ℝ) ^ 2)).sum / N)
      atTop (𝓝 (Qv α ε)) := by
    simpa [Qv, List.instMonad, ← List.map_eq_flatMap, List.map_map, Function.comp_def] using
      (tendsto_sum (c := c) hα hε hε1 (fun g => (g : ℝ) ^ 2) (fun g => sq_nonneg _))
  have hP : Tendsto
      (fun N : ℕ => ((spacings α c ε N).map (fun g => (g : ℝ))).sum / N)
      atTop (𝓝 (Pv α ε)) := by
    simpa [Pv, List.instMonad, ← List.map_eq_flatMap, List.map_map, Function.comp_def] using
      (tendsto_sum (c := c) hα hε hε1 (fun g => (g : ℝ)) (fun g => Nat.cast_nonneg g))
  have hK := tendsto_len (c := c) hα hε hε1
  have hV := (hQ.div hK (ne_of_gt hε)).sub ((hP.div hK (ne_of_gt hε)).pow 2)
  apply hV.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  simp only [Pi.div_apply, variance, div_div_div_cancel_right₀ hN0]

/-- S9: `0 ≤ P ≤ 1`. -/
theorem Pv_bounds {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    0 ≤ Pv α ε ∧ Pv α ε ≤ 1 := by
  constructor
  · obtain ⟨hu, hw, _, _, huw, _⟩ := uw_facts hα hε hε1
    unfold Pv
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu))
        (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  · have hlim := tendsto_sum (c := 0) hα hε hε1
      (fun g => (g : ℝ)) (fun g => Nat.cast_nonneg g)
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    apply (div_le_one hpos).mpr
    simpa [List.map_eq_flatMap] using sum_spacings_le α 0 ε N

/-- S10: for `0 < α ≤ ε`, `a = 1` and `u = α`. -/
theorem ra_uu_small {α ε : ℝ} (h0 : 0 < α) (hαε : α ≤ ε) (hε1 : ε < 1) :
    ra α ε = 1 ∧ uu α ε = α := by
  classical
  have hf : Int.fract α = α :=
    Int.fract_eq_self.mpr ⟨h0.le, lt_of_le_of_lt hαε hε1⟩
  have hone : 1 ≤ (1 : ℕ) ∧ Int.fract (((1 : ℕ) : ℝ) * α) ≤ ε := by
    simpa only [Nat.cast_one, one_mul, hf, le_refl, true_and] using hαε
  have hex : ∃ k : ℕ, 1 ≤ k ∧ Int.fract ((k : ℝ) * α) ≤ ε := ⟨1, hone⟩
  have ha : ra α ε = 1 := by
    unfold ra
    rw [dif_pos hex]
    exact le_antisymm (Nat.find_min' hex hone) (Nat.find_spec hex).1
  refine ⟨ha, ?_⟩
  simpa only [uu, ha, Nat.cast_one, one_mul] using hf

/-- S11: for `0 < α`, `b ≥ (1 − ε) / α`. -/
theorem rb_ge {α ε : ℝ} (hα : Irrational α) (h0 : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) / α ≤ (rb α ε : ℝ) := by
  apply (div_le_iff₀ h0).2
  by_cases h : (rb α ε : ℝ) * α < 1
  · have hb := (rb_spec hα hε).2.1
    rw [Int.fract_eq_self.mpr ⟨mul_nonneg (Nat.cast_nonneg _) h0.le, h⟩] at hb
    exact hb
  · linarith

/-- S12: `Q ≥ b² u`. -/
theorem Qv_ge {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) (hε1 : ε < 1) :
    ((rb α ε : ℕ) : ℝ) ^ 2 * uu α ε ≤ Qv α ε := by
  have hf := uw_facts hα hε hε1
  have hfirst : 0 ≤ (ra α ε : ℝ) ^ 2 * (ε - uu α ε) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hf.1)
  have hsq : (rb α ε : ℝ) ^ 2 ≤ ((ra α ε + rb α ε : ℕ) : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    rw [Nat.cast_add]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlast := mul_le_mul_of_nonneg_right hsq
    (sub_nonneg.mpr hf.2.2.2.2.1.le)
  unfold Qv
  nlinarith only [hfirst, hlast]

/-- S13: **the limiting variance is unbounded over irrational `α`**, for every arc. -/
theorem unbounded (c ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (M : ℝ) :
    ∃ α : ℝ, Irrational α ∧ ∃ V : ℝ, M < V ∧
      Tendsto (fun N : ℕ => variance (spacings α c ε N)) atTop (𝓝 V) := by
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMB : M < B := by
    dsimp [B]
    linarith [le_max_left M 0]
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hD : 0 < ε * (B + 1 / ε ^ 2) := by positivity
  have hgap : 0 < 1 - ε := sub_pos.mpr hε1
  have hδ : 0 < min ε ((1 - ε) ^ 2 / (ε * (B + 1 / ε ^ 2))) := by
    apply lt_min hε
    exact div_pos (sq_pos_of_pos hgap) hD
  obtain ⟨α, hα, hα0, hαδ⟩ := exists_irrational_btwn hδ
  have hαε : α ≤ ε := (lt_of_lt_of_le hαδ (min_le_left _ _)).le
  have hαbound : α < (1 - ε) ^ 2 / (ε * (B + 1 / ε ^ 2)) :=
    lt_of_lt_of_le hαδ (min_le_right _ _)
  have hu := (ra_uu_small hα0 hαε hε1).2
  have hQ := Qv_ge hα hε hε1
  rw [hu] at hQ
  have hb := rb_ge hα hα0 hε hε1
  have hba : 1 - ε ≤ (rb α ε : ℝ) * α := (div_le_iff₀ hα0).mp hb
  have hsq := pow_le_pow_left₀ hgap.le hba 2
  have hQlow : (1 - ε) ^ 2 / α ≤ Qv α ε := by
    apply (div_le_iff₀ hα0).mpr
    have hmul := mul_le_mul_of_nonneg_right hQ hα0.le
    nlinarith
  have hQnorm : (1 - ε) ^ 2 / (α * ε) ≤ Qv α ε / ε := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hQlow hε.le
  have hlarge : B + 1 / ε ^ 2 < (1 - ε) ^ 2 / (α * ε) := by
    apply (lt_div_iff₀ (mul_pos hα0 hε)).mpr
    have hsmall := (lt_div_iff₀ hD).mp hαbound
    nlinarith
  obtain ⟨hP0, hP1⟩ := Pv_bounds hα hε hε1
  have hPsq : (Pv α ε) ^ 2 ≤ 1 := by nlinarith
  have hPnorm : (Pv α ε / ε) ^ 2 ≤ 1 / ε ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hPsq hεsq.le
  refine ⟨α, hα, Qv α ε / ε - (Pv α ε / ε) ^ 2, ?_,
    tendsto_variance hα hε hε1⟩
  linarith

end Sol457623

theorem OMA.solution : type_of% @OMA.S_mo_457623.main :=
  ⟨fun _ hα _ _ hε hε1 => ⟨_, Sol457623.tendsto_variance hα hε hε1⟩,
    fun c ε hε hε1 M => Sol457623.unbounded c ε hε hε1 M⟩
