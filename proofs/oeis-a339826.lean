import OMAStatements.S_oeis_a339826
import Mathlib

namespace OMA.P_oeis_a339826

open OMA.S_oeis_a339826
open Real Set Filter
open scoped Topology

private noncomputable def phase (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * goldenRatio

private noncomputable def symbol (x : ℝ) : ℤ :=
  2 - ⌊x + goldenRatio⌋ + ⌊x⌋

private theorem word_eq_symbol (j : ℕ) : word j = symbol (phase j) := by
  have h : ((j : ℝ) + 2) * goldenRatio = phase j + goldenRatio := by
    unfold phase
    ring
  unfold word symbol
  rw [h]
  rfl

private theorem phase_step (j n : ℕ) :
    phase (j + 2 * n) = phase j + (n : ℝ) * (2 * goldenRatio) := by
  unfold phase
  push_cast
  ring

private theorem symbol_add_int (x : ℝ) (z : ℤ) : symbol (x + z) = symbol x := by
  unfold symbol
  rw [add_right_comm x (z : ℝ) goldenRatio, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- A translated forward orbit of the rotation by twice the golden ratio is dense modulo one. -/
private theorem orbit_approx (b x ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ z : ℤ, |b + (n : ℝ) * (2 * goldenRatio) + z - x| < ε := by
  let α : ℝ := 2 * goldenRatio
  let C := AddCircle (1 : ℝ)
  have hα : Irrational (α / 1) := by
    rw [div_one]
    exact (irrational_natCast_mul_iff (n := 2)).2 ⟨by decide, goldenRatio_irrational⟩
  have hz : DenseRange (fun n : ℤ => n • (α : C)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hα
  have hn : DenseRange (fun n : ℕ => n • (α : C)) :=
    denseRange_zsmul_iff_nsmul.mp hz
  have hd : Dense ((fun y : ℝ => (y : C)) ⁻¹' range (fun n : ℕ => n • (α : C))) :=
    QuotientAddGroup.dense_preimage_mk.mpr hn
  obtain ⟨y, ⟨n, hn⟩, hy⟩ := hd.exists_mem_open Metric.isOpen_ball
    ⟨x - b, Metric.mem_ball_self hε⟩
  change n • (α : C) = (y : C) at hn
  have hzero : ((y - (n : ℝ) * α : ℝ) : C) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hn, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  simp only [zsmul_eq_mul, mul_one] at hz
  simp only [Metric.mem_ball, Real.dist_eq] at hy
  refine ⟨n, z, ?_⟩
  convert hy using 2
  change b + (n : ℝ) * α + (z : ℝ) - x = y - (x - b)
  linarith

private theorem floor_stable (x : ℝ) (hx : Irrational x) :
    ∀ᶠ t : ℝ in 𝓝 0, ⌊x + t⌋ = ⌊x⌋ := by
  have hlo : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx.ne_int _).symm
  have hhi := Int.lt_floor_add_one x
  refine Metric.eventually_nhds_iff_ball.mpr
    ⟨min (x - ⌊x⌋) (⌊x⌋ + 1 - x), lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), ?_⟩
  intro t ht
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff, abs_lt] at ht
  exact Int.floor_eq_iff.mpr ⟨by linarith [ht.1.1], by linarith [ht.2.2]⟩

private theorem phase_irrational (j : ℕ) : Irrational (phase j) := by
  unfold phase
  have h := (irrational_natCast_mul_iff (n := j + 1)).2
    ⟨Nat.succ_ne_zero j, goldenRatio_irrational⟩
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem symbol_stable (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, symbol (phase j + t) = symbol (phase j) := by
  have h : phase j + goldenRatio = phase (j + 1) := by
    unfold phase
    push_cast
    ring
  filter_upwards [floor_stable _ (phase_irrational j),
    floor_stable _ (phase_irrational (j + 1))] with t h₁ h₂
  unfold symbol
  rw [h₁, add_right_comm (phase j) t goldenRatio, h, h₂]

/-- A block occurs somewhere along every forward orbit with step two. -/
private theorem block_occurs (u v n : ℕ) : ∃ k : ℕ, BlockEq u (v + 2 * k) n := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n,
      symbol (phase (u + 2 * i) + t) = symbol (phase (u + 2 * i)) :=
    Filter.eventually_all.mpr fun i => symbol_stable (u + 2 * i)
  obtain ⟨ε, hε, hstable⟩ := Metric.eventually_nhds_iff_ball.mp h
  obtain ⟨k, z, hk⟩ := orbit_approx (phase v) (phase u) ε hε
  rw [← phase_step] at hk
  let t := phase (v + 2 * k) + (z : ℝ) - phase u
  have ht : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  refine ⟨k, fun i hi => ?_⟩
  rw [word_eq_symbol, word_eq_symbol]
  have hphase : phase (u + 2 * i) + t = phase (v + 2 * k + 2 * i) + (z : ℝ) := by
    dsimp [t]
    rw [phase_step u, phase_step (v + 2 * k)]
    ring
  have hs := hstable t ht ⟨i, hi⟩
  change symbol (phase (u + 2 * i) + t) = symbol (phase (u + 2 * i)) at hs
  rw [hphase, symbol_add_int] at hs
  exact hs.symm

private theorem symbol_one {x : ℝ} (h₁ : 0 < x) (h₂ : x < 2 - goldenRatio) :
    symbol x = 1 := by
  have hx : ⌊x⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h₁.le,
    by push_cast; linarith [one_lt_goldenRatio]⟩
  have hφ : ⌊x + goldenRatio⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [one_lt_goldenRatio], by push_cast; linarith⟩
  norm_num [symbol, hx, hφ]

private theorem symbol_zero {x : ℝ} (h₁ : 2 - goldenRatio < x) (h₂ : x < 1) :
    symbol x = 0 := by
  have hx : ⌊x⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [goldenRatio_lt_two], by simpa using h₂⟩
  have hφ : ⌊x + goldenRatio⌋ = (2 : ℤ) := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith, by push_cast; linarith [goldenRatio_lt_two]⟩
  norm_num [symbol, hx, hφ]

/-- A nonzero shift cannot agree with the even bisection at every position. -/
private theorem distinguishing_bit (v : ℕ) (hv : v ≠ 0) :
    ∃ i : ℕ, word (2 * i) ≠ word (v + 2 * i) := by
  let d := Int.fract ((v : ℝ) * goldenRatio)
  let c := 2 - goldenRatio
  have hdi : Irrational ((v : ℝ) * goldenRatio) :=
    irrational_natCast_mul_iff.mpr ⟨hv, goldenRatio_irrational⟩
  have hd₀ : 0 < d := Int.fract_pos.mpr (hdi.ne_int _)
  have hd₁ : d < 1 := Int.fract_lt_one _
  have hc₀ : 0 < c := sub_pos.mpr goldenRatio_lt_two
  have hc₁ : c < 1 := by dsimp [c]; linarith [one_lt_goldenRatio]
  let l := max 0 (c - d)
  let r := min c (1 - d)
  have hlr : l < r := by
    dsimp [l, r]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hc₀, by linarith⟩, by constructor <;> linarith⟩
  obtain ⟨i, z, hi⟩ := orbit_approx (phase 0) ((l + r) / 2) ((r - l) / 2)
    (by linarith)
  rw [← phase_step] at hi
  simp only [zero_add, abs_lt] at hi
  let y := phase (2 * i) + (z : ℝ)
  have hly : l < y := by dsimp [y]; linarith [hi.1]
  have hyr : y < r := by dsimp [y]; linarith [hi.2]
  have hy₀ : 0 < y := (le_max_left _ _).trans_lt hly
  have hyc : y < c := hyr.trans_le (min_le_left _ _)
  have hcy : c < y + d := by linarith [(le_max_right 0 (c - d)).trans_lt hly]
  have hy₁ : y + d < 1 := by linarith [hyr.trans_le (min_le_right c (1 - d))]
  have hy : symbol y = 1 := symbol_one hy₀ hyc
  have hyd : symbol (y + d) = 0 := symbol_zero hcy hy₁
  have hy_eq : y + d = phase (v + 2 * i) + (z - ⌊(v : ℝ) * goldenRatio⌋ : ℤ) := by
    change phase (2 * i) + (z : ℝ) +
      ((v : ℝ) * goldenRatio - (⌊(v : ℝ) * goldenRatio⌋ : ℝ)) = _
    unfold phase
    push_cast
    ring
  rw [show y = phase (2 * i) + (z : ℝ) from rfl, symbol_add_int] at hy
  rw [hy_eq, symbol_add_int] at hyd
  refine ⟨i, ?_⟩
  rw [word_eq_symbol, word_eq_symbol, hy, hyd]
  decide

private theorem match_exists (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ BlockEq 0 (2 * k - 1) n := by
  obtain ⟨k, hk⟩ := block_occurs 0 1 n
  refine ⟨k + 1, by omega, ?_⟩
  convert hk using 1
  omega

private theorem infinitely_many_positions : (range (fun n : ℕ => a (n + 1))).Infinite := by
  intro hf
  obtain ⟨K, hK⟩ := hf.bddAbove
  choose i hi using fun k : ℕ => distinguishing_bit (2 * k + 1) (by omega)
  let N := (Finset.range (K + 1)).sup i
  have hm : 1 ≤ a (N + 1) ∧ BlockEq 0 (2 * a (N + 1) - 1) (N + 1) :=
    Nat.sInf_mem (match_exists (N + 1))
  have ha := hK (show a (N + 1) ∈ range (fun n : ℕ => a (n + 1)) from ⟨N, rfl⟩)
  let k := a (N + 1) - 1
  have hk : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by dsimp [k]; omega)
  have hik : i k ≤ N := Finset.le_sup hk
  have heq := hm.2 (i k) (by omega)
  have hpos : 2 * a (N + 1) - 1 = 2 * k + 1 := by
    dsimp [k]
    omega
  rw [hpos, zero_add] at heq
  exact hi k heq

end OMA.P_oeis_a339826

theorem OMA.solution : type_of% @OMA.S_oeis_a339826.main := by
  open OMA.P_oeis_a339826 in
  refine ⟨fun n _ => match_exists n, infinitely_many_positions, ?_⟩
  intro s n K
  obtain ⟨k, hk⟩ := block_occurs (2 * s + 1) (2 * (K + 1)) n
  refine ⟨K + 1 + k, by omega, ?_⟩
  convert hk using 1
  omega
