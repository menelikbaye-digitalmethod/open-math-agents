import OMAStatements.S_oeis_a340745

open Filter Set OMA.S_oeis_a340745
open scoped Topology

namespace OMA.R_oeis_a340745_R1

/-- Control the limit and the quadratic error along the inverse orbit. -/
def H1 : Prop :=
  let track := fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)
  ∃ c : ℝ, Tendsto track atTop (𝓝 c) ∧
    ∀ k, inverseOrbit k / 2 - (inverseOrbit k)^2 / 3 ≤ track k - c ∧
      track k - c ≤ inverseOrbit k / 2

/-- Rule out a threshold crossing when the rounded estimate lies in its
possible error interval. Subtracting the input from the estimate and from
the step count gives a logarithmic band with at most one candidate input. -/
def H2 : Prop :=
  ∀ c : ℝ,
    Tendsto (fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)) atTop (𝓝 c) →
    ∀ n k : ℕ, 1 < n →
      let estimate := (n : ℝ) + Real.log n + c + 1 / (2 * (n : ℝ))
      (k : ℝ) < estimate → estimate ≤ k + 1 / (3 * (n : ℝ)^2) →
      1 / (n : ℝ) < inverseOrbit k

theorem orbit_pos (k : ℕ) : 0 < inverseOrbit k := by
  induction k with
  | zero => norm_num [inverseOrbit]
  | succ k ih =>
    have h : 1 < Real.sqrt (4 * inverseOrbit k + 1) := by
      simpa only [Real.sqrt_one] using
        (Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
          (show 1 < 4 * inverseOrbit k + 1 by linarith))
    rw [inverseOrbit]
    linarith

theorem orbit_step (k : ℕ) : inverseOrbit (k + 1) + inverseOrbit (k + 1) ^ 2 = inverseOrbit k := by
  have h := Real.sq_sqrt (show 0 ≤ 4 * inverseOrbit k + 1 by linarith [orbit_pos k])
  rw [inverseOrbit]
  nlinarith

theorem orbit_antitone : Antitone inverseOrbit :=
  antitone_nat_of_succ_le fun k => by nlinarith [orbit_step k, sq_nonneg (inverseOrbit (k+1))]

theorem orbit_tends_to_zero : Tendsto inverseOrbit atTop (𝓝 0) := by
  let L := ⨅ k, inverseOrbit k
  have hb : BddBelow (range inverseOrbit) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (orbit_pos k).le⟩
  have hl : Tendsto inverseOrbit atTop (𝓝 L) := tendsto_atTop_ciInf orbit_antitone hb
  have hs := (tendsto_add_atTop_iff_nat (f := inverseOrbit) 1).2 hl
  have he : L + L ^ 2 = L := tendsto_nhds_unique
    ((hs.add (hs.pow 2)).congr fun k => orbit_step k) hl
  have hz : L = 0 := by nlinarith
  simpa only [hz] using hl

theorem reaches_iff (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ (step^[j]) y ↔ inverseOrbit j ≤ y := by
  induction j generalizing y with
  | zero => rfl
  | succ j hj =>
    rw [Function.iterate_succ_apply, hj (by unfold step; positivity), ← orbit_step j]
    have hx := orbit_pos (j+1)
    constructor
    · simp only [step]
      intro h
      by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < inverseOrbit (j+1) + y by linarith)]
    · intro h
      unfold step
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ inverseOrbit (j+1) + y by linarith)]


theorem corrected_decreases (c : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) : (1 / t - Real.log t + c + t / 2) < (1 / s - Real.log s + c + s / 2) := by
  have ht0 : 0 < t := hs.trans hst
  have hlog := Real.log_lt_log hs hst
  have he : 1 / s - 1 / t = (t-s)/(s*t) := by
    field_simp
  have hle : t-s ≤ (t-s)/(s*t) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by linarith) (mul_le_one₀ (by linarith) ht0.le ht)
  linarith

theorem corrected_bound {c : ℝ}
    (h : ∀ k : ℕ,
      let error := (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k) - c
      inverseOrbit k / 2 - (inverseOrbit k)^2 / 3 ≤ error ∧ error ≤ inverseOrbit k / 2)
    (j : ℕ) :
    let estimate := 1 / inverseOrbit j - Real.log (inverseOrbit j) + c + inverseOrbit j / 2
    (j : ℝ) ≤ estimate ∧ estimate ≤ j + (inverseOrbit j)^2 / 3 := by
  obtain ⟨hl, hu⟩ := h j
  dsimp at hl hu ⊢
  exact ⟨by linarith, by linarith⟩

theorem rounded_formula_error (h1 : H1) : ∃ c : ℝ,
    Tendsto (fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)) atTop (𝓝 c) ∧
    ∀ n : ℕ, 1 < n → ∃ k : ℕ,
      IsLeast {j : ℕ | 1 ≤ (step^[j]) (1 / (n : ℝ))} k ∧
      let estimate := (n : ℝ) + Real.log n + c + 1 / (2 * (n : ℝ))
      (k : ℤ) ≤ ⌈estimate⌉ ∧
      ((k : ℤ) < ⌈estimate⌉ → (k : ℝ) < estimate ∧ estimate ≤ k + 1 / (3 * (n : ℝ)^2)) := by
  obtain ⟨c, hc, hbound⟩ := h1
  refine ⟨c, hc, ?_⟩
  intro n hn
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let y : ℝ := 1 / (n : ℝ)
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hy1 : y < 1 := by dsimp [y]; exact (div_lt_one hn0).2 hn1
  have hex : {j : ℕ | 1 ≤ (step^[j]) y}.Nonempty := by
    obtain ⟨j, hj⟩ := (orbit_tends_to_zero.eventually (gt_mem_nhds hy0)).exists
    exact ⟨j, (reaches_iff j hy0.le).2 hj.le⟩
  let k := sInf {j : ℕ | 1 ≤ (step^[j]) y}
  have hk : IsLeast {j : ℕ | 1 ≤ (step^[j]) y} k := isLeast_csInf hex
  have hky : inverseOrbit k ≤ y := (reaches_iff k hy0.le).mp hk.1
  have hk0 : k ≠ 0 := by
    intro he
    rw [he] at hky
    exact hy1.not_ge hky
  obtain ⟨j, hkj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [hkj] at hk hky
  have hp : y < inverseOrbit j := by
    apply lt_of_not_ge
    exact fun h => Nat.not_succ_le_self j (hk.2 ((reaches_iff j hy0.le).mpr h))
  have hj1 : inverseOrbit j ≤ 1 := orbit_antitone (Nat.zero_le j)
  have hl : (j : ℝ) < (1 / y - Real.log y + c + y / 2) :=
    (corrected_bound hbound j).1.trans_lt (corrected_decreases c hy0 hp hj1)
  have hu : (1 / y - Real.log y + c + y / 2) ≤
      1 / inverseOrbit (j+1) - Real.log (inverseOrbit (j+1)) + c + inverseOrbit (j+1) / 2 := by
    rcases hky.eq_or_lt with he | hlt
    · rw [he]
    · exact (corrected_decreases c (orbit_pos _) hlt hy1.le).le
  have hfinal := hu.trans (corrected_bound hbound (j+1)).2
  have hs : (inverseOrbit (j+1))^2 ≤ y^2 := by nlinarith [orbit_pos (j+1)]
  have hupper : (1 / y - Real.log y + c + y / 2) ≤ (j+1 : ℕ) + y^2 / 3 := by linarith
  have he : (1 / y - Real.log y + c + y / 2) = (n : ℝ) + Real.log n + c + 1 / (2 * (n : ℝ)) := by
    unfold y
    rw [one_div (n : ℝ), Real.log_inv, div_inv_eq_mul]
    field_simp
    ring
  have hy_sq_eq : y^2 / 3 = 1 / (3*(n : ℝ)^2) := by dsimp [y]; field_simp
  rw [he] at hl hupper
  refine ⟨j+1, hk, ?_, ?_⟩
  · have hlt : (j : ℤ) < ⌈(n : ℝ) + Real.log n + c + 1 / (2*(n : ℝ))⌉ := Int.lt_ceil.mpr (by exact_mod_cast hl)
    omega
  · intro h
    exact ⟨Int.lt_ceil.mp h, by simpa only [hy_sq_eq] using hupper⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340745.main := by
  intro h1 h2
  obtain ⟨c, hc, h⟩ := rounded_formula_error h1
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨k, hk, hlo, herr⟩ := h n hn
  refine ⟨k, hk, eq_of_le_of_not_lt hlo ?_⟩
  intro hlt
  obtain ⟨hl, hu⟩ := herr hlt
  have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
  exact (h2 c hc n k hn hl hu).not_ge ((reaches_iff k h0).mp hk.1)

end OMA.R_oeis_a340745_R1
