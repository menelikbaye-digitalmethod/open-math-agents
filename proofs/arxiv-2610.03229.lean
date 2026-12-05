import OMAStatements.S_arxiv_2610_03229
-- arxiv-2610.03229: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Counterexamples of Hegarty, Ognissanti and Wedin to Mirtabatabaei–Bullo (arXiv:2610.03229)

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/JD-Jones-ASES/hk-heterogeneous-lean at commit c2d4c0b790 (modules
`HK/Defs.lean`, `HK/Basic.lean`, `HK/SBC7.lean`, `HK/SBI7.lean`, `HK/SBC6.lean`, `HK/SBI7b.lean`
and the first part of `HK/Refute.lean`), flattened into one file; the model definitions come from the
statement. The original licence follows.

MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Proof outline. Conjecture 2.2 and Conjecture 2.3 fail by the 7-agent SBC system
`x(0) = (0, 38, 69, 84, 99, 130, 168)`, `r = (18, 42, 48, 12, 48, 42, 18)` and the 7-agent SBI system of
the paper: the trajectories have closed forms `x(t) = x_∞ + c λᵗ v` with `λ < 0`, the middle agent's
neighbourhood alternates with the parity of `t`, and agents alternate sides of their limits. Theorem
6.4(iv) fails by the 6-agent SBC and the second 7-agent SBI system, whose digraphs are constant while
four agents still alternate sides of their limits.
-/

namespace HK

open OMA.S_arxiv_2610_03229
open Filter Topology

/-! ### Final value, per-step factor, equi-topology distance (Definitions 3.1, 6.1, 4.1) -/

/-- Definition 3.1: the final value at constant topology, `fvct(y) = lim_{t→∞} A(y)ᵗ y` (the limit
of the trajectory from `y` whose topology is held fixed; `limUnder` is that limit when it exists). -/
noncomputable def fvct (m : Model) {n : ℕ} (r y : Fin n → ℝ) : Fin n → ℝ :=
  limUnder atTop (fun t : ℕ => (adjMatrix m r y ^ t).mulVec y)

/-- Definition 6.1: the per-step convergence factor of agent `i` at time `t` along `x`,
`(x_i(t+1) − fvct_i(x(t))) / (x_i(t) − fvct_i(x(t)))`. -/
noncomputable def perStepFactor (m : Model) {n : ℕ} (r : Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (i : Fin n) (t : ℕ) : ℝ :=
  (x (t + 1) i - fvct m r (x t) i) / (x t i - fvct m r (x t) i)

/-- Definition 4.1(i): the equi-topology distance
`ε_i(z) = ½ · min {||z_i − z_j| − R| : j ≠ i, R ∈ {r_i, r_j}}` (for `n = 1` the set is empty and
`sInf ∅ = 0` on `ℝ`). -/
noncomputable def equiTopologyDistance {n : ℕ} (r z : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / 2) * sInf {d : ℝ | ∃ j, j ≠ i ∧ (d = |(|z i - z j|) - r i| ∨ d = |(|z i - z j|) - r j|)}

/-- `y` lies in the equi-topology neighbourhood of `z` (Definition 4.1(i)): `|y_i − z_i| < ε_i(z)`
where `ε_i(z) > 0`, and `|y_i − z_i| = ε_i(z)` where `ε_i(z) = 0`. -/
def EquiTopologyNbhd {n : ℕ} (r z y : Fin n → ℝ) : Prop :=
  ∀ i, (0 < equiTopologyDistance r z i → |y i - z i| < equiTopologyDistance r z i) ∧
    (equiTopologyDistance r z i = 0 → |y i - z i| = equiTopologyDistance r z i)

/-! ### The four systems of Hegarty–Ognissanti–Wedin (their §2–§5) -/

/-- Their §2, SBC, seven agents: the initial opinions. -/
noncomputable def sbc7_x0 : Fin 7 → ℝ := ![0, 38, 69, 84, 99, 130, 168]
/-- Their §2: the confidence bounds. -/
noncomputable def sbc7_r : Fin 7 → ℝ := ![18, 42, 48, 12, 48, 42, 18]
/-- Their §2: the limit. -/
noncomputable def sbc7_lim : Fin 7 → ℝ := ![0, 36, 72, 84, 96, 132, 168]
/-- Their §2: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
noncomputable def sbc7_v : Fin 7 → ℝ := ![0, 2, -3, 0, 3, -2, 0]

/-- Their §3: `λ = (1 − √5)/8`, the rate of the two SBI systems. -/
noncomputable def sbiRate : ℝ := (1 - Real.sqrt 5) / 8

/-- Their §3, SBI, seven agents: the initial opinions, with `φ = (1 + √5)/2`. -/
noncomputable def sbi7_x0 : Fin 7 → ℝ :=
  ![0, 15 / 2, 10 - Real.goldenRatio / 2, 11, 12 + Real.goldenRatio / 2, 29 / 2, 22]
/-- Their §3: the influence bounds. -/
noncomputable def sbi7_r : Fin 7 → ℝ := ![8, 4, 4, 8, 4, 4, 8]
/-- Their §3: the limit. -/
noncomputable def sbi7_lim : Fin 7 → ℝ := ![0, 7, 10, 11, 12, 15, 22]
/-- Their §3 and §5: the offset direction, `x(t) = x_∞ + (λᵗ/2) v` in §3 and `x_∞ + λᵗ v` in §5. -/
noncomputable def sbi_v : Fin 7 → ℝ :=
  ![0, 1, -Real.goldenRatio, 0, Real.goldenRatio, -1, 0]

/-- Their §4, SBC, six agents: the initial opinions. -/
noncomputable def sbc6_x0 : Fin 6 → ℝ := ![0, 22, 37, 103, 118, 140]
/-- Their §4: the confidence bounds. -/
noncomputable def sbc6_r : Fin 6 → ℝ := ![10, 70, 70, 70, 70, 10]
/-- Their §4: the limit. -/
noncomputable def sbc6_lim : Fin 6 → ℝ := ![0, 20, 40, 100, 120, 140]
/-- Their §4: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
noncomputable def sbc6_v : Fin 6 → ℝ := ![0, 2, -3, 3, -2, 0]

/-- Their §5, SBI, seven agents: the initial opinions. -/
noncomputable def sbi7b_x0 : Fin 7 → ℝ :=
  ![0, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
/-- Their §5: the influence bounds. -/
noncomputable def sbi7b_r : Fin 7 → ℝ := ![85, 35, 35, 75, 35, 35, 85]
/-- Their §5: the limit. -/
noncomputable def sbi7b_lim : Fin 7 → ℝ := ![0, 70, 100, 110, 120, 150, 220]

/-! ### Two smaller constant-digraph systems (this development) -/

/-- Five SBC agents: the rate `(1 − √2)/3`. -/
noncomputable def sbc5Rate : ℝ := (1 - Real.sqrt 2) / 3
/-- Five SBC agents: the initial opinions `(0, 7, 12 − √2, 19, 24)`. -/
noncomputable def sbc5_x0 : Fin 5 → ℝ := ![0, 7, 12 - Real.sqrt 2, 19, 24]
/-- Five SBC agents: the confidence bounds. -/
noncomputable def sbc5_r : Fin 5 → ℝ := ![3, 9, 9, 9, 3]
/-- Five SBC agents: the limit. -/
noncomputable def sbc5_lim : Fin 5 → ℝ := ![0, 6, 12, 18, 24]
/-- Five SBC agents: the offset direction, `x(t) = x_∞ + ((1 − √2)/3)ᵗ v`. -/
noncomputable def sbc5_v : Fin 5 → ℝ := ![0, 1, -Real.sqrt 2, 1, 0]

/-- Six SBI agents: the rate `(13 − √249)/40`. -/
noncomputable def sbi6Rate : ℝ := (13 - Real.sqrt 249) / 40
/-- Six SBI agents: the initial opinions `x_∞ + v`. -/
noncomputable def sbi6_x0 : Fin 6 → ℝ :=
  ![0, 25 + 10 / 16, 31 + (-5 - Real.sqrt 249) / 16, 44 + 8 / 16, 55 + 10 / 16, 90]
/-- Six SBI agents: the influence bounds. -/
noncomputable def sbi6_r : Fin 6 → ℝ := ![45, 18, 27, 45 / 2, 27, 54]
/-- Six SBI agents: the limit. -/
noncomputable def sbi6_lim : Fin 6 → ℝ := ![0, 25, 31, 44, 55, 90]
/-- Six SBI agents: the offset direction, `x(t) = x_∞ + ((13 − √249)/40)ᵗ v`. -/
noncomputable def sbi6_v : Fin 6 → ℝ := ![0, 10 / 16, (-5 - Real.sqrt 249) / 16, 8 / 16, 10 / 16, 0]

/-! ### The two spectator systems (their §4 and §5, against Theorem 6.4(iii)(b)) -/

/-- Their §4 with a spectator at `210` (`r = 100`) and two beacons at `280`, `300` (`r = 10`): the
initial opinions. -/
noncomputable def sbc9_x0 : Fin 9 → ℝ := ![0, 22, 37, 103, 118, 140, 210, 280, 300]
/-- Their §4 with the spectator and the beacons: the confidence bounds. -/
noncomputable def sbc9_r : Fin 9 → ℝ := ![10, 70, 70, 70, 70, 10, 100, 10, 10]
/-- Their §5 with a spectator at `60` (`r = 1`), which is index `1` when the opinions are listed
increasingly: the initial opinions. -/
noncomputable def sbi8_x0 : Fin 8 → ℝ :=
  ![0, 60, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
/-- Their §5 with the spectator: the influence bounds. -/
noncomputable def sbi8_r : Fin 8 → ℝ := ![85, 1, 35, 35, 75, 35, 35, 85]

/-! ### Five SBI agents with complex modes; the near-homogeneous SBC family (this development) -/

/-- Five SBI agents: the influence bounds. -/
noncomputable def sbi5_r : Fin 5 → ℝ := ![31, 9, 5, 15, 28]

/-- Five SBI agents: the limit. -/
noncomputable def sbi5_lim : Fin 5 → ℝ := ![0, 10, 18, 20, 42]

/-- Five SBI agents: the averaging map on the offsets of agents `1, 2, 3` under the table
`{0}, {0, 1, 3}, {0, 1, 2, 3, 4}, {0, 2, 3, 4}, {4}` (agents `0` and `4` have offset `0`). -/
noncomputable def sbi5LinearStep (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(z 0 + z 2) / 3, (z 0 + z 1 + z 2) / 5, (z 1 + z 2) / 4]

/-- Five SBI agents: the offsets of agents `1, 2, 3` after `t` steps of `sbi5LinearStep` from
`(1/3 − ρ, 1/5, 0)`. -/
noncomputable def sbi5Offset (ρ : ℝ) (t : ℕ) : Fin 3 → ℝ :=
  sbi5LinearStep^[t] ![1 / 3 - ρ, 1 / 5, 0]

/-- Five SBI agents: the offsets of agents `1, 2, 3` placed between the zero offsets of agents `0`
and `4`. -/
noncomputable def sbi5Lift (z : Fin 3 → ℝ) : Fin 5 → ℝ := ![0, z 0, z 1, z 2, 0]

/-- Five SBI agents: the initial opinions `(0, 31/3 − ρ, 91/5, 20, 42)`; the construction takes `ρ`
to be the real root of `60ρ³ − 47ρ² + 9ρ − 1`, which lies in `(57/100, 29/50)`. -/
noncomputable def sbi5_x0 (ρ : ℝ) : Fin 5 → ℝ := sbi5_lim + sbi5Lift (sbi5Offset ρ 0)

/-- The five-agent SBC family: the bounds `(6 − 3δ, 6 + 3δ, 6 + 3δ, 6 + 3δ, 6 − 3δ)`. -/
noncomputable def sbc5Family_r (δ : ℝ) : Fin 5 → ℝ :=
  ![6 - 3 * δ, 6 + 3 * δ, 6 + 3 * δ, 6 + 3 * δ, 6 - 3 * δ]

/-- The five-agent SBC family: the initial opinions `sbc5_lim + δ sbc5_v`; `δ = 1` is `sbc5_x0`. -/
noncomputable def sbc5Family_x0 (δ : ℝ) : Fin 5 → ℝ :=
  fun i => sbc5_lim i + δ * sbc5_v i

/-- One step, coordinatewise: the average of the out-neighbours' opinions. -/
theorem step_apply (m : Model) {n : ℕ} (r y : Fin n → ℝ) (i : Fin n) :
    step m r y i = (∑ j ∈ neighbors m r y i, y j) / (neighbors m r y i).card := by
  simp only [step, adjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The sign and size of `(-1/6)^t` by parity. -/
theorem pow_even {t : ℕ} (ht : Even t) : 0 < (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t ≤ 1 := by
  rw [neg_div, ht.neg_pow]
  exact ⟨pow_pos (by norm_num) t, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem pow_odd {t : ℕ} (ht : Odd t) : -1 / 6 ≤ (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t < 0 := by
  rw [neg_div, ht.neg_pow]
  have hle : (1 / 6 : ℝ) ^ t ≤ 1 / 6 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by rintro rfl; simp at ht)
  have hpos : 0 < (1 / 6 : ℝ) ^ t := pow_pos (by norm_num) t
  constructor <;> linarith

/-- `λ = (1 − φ)/4`. -/
theorem sbiRate_eq : sbiRate = (1 - Real.goldenRatio) / 4 := by
  unfold sbiRate Real.goldenRatio
  ring

/-- The sign and size of `λ^t / 2` by parity. -/
theorem sbiRate_pow_even {t : ℕ} (ht : Even t) :
    0 < sbiRate ^ t / 2 ∧ sbiRate ^ t / 2 ≤ 1 / 2 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h : sbiRate = -((Real.goldenRatio - 1) / 4) := by rw [sbiRate_eq]; ring
  rw [h, ht.neg_pow]
  have h0 : 0 < ((Real.goldenRatio - 1) / 4) ^ t := pow_pos (by linarith) t
  have h1 : ((Real.goldenRatio - 1) / 4) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> linarith

theorem sbiRate_pow_odd {t : ℕ} (ht : Odd t) :
    (1 - Real.goldenRatio) / 8 ≤ sbiRate ^ t / 2 ∧ sbiRate ^ t / 2 < 0 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h : sbiRate = -((Real.goldenRatio - 1) / 4) := by rw [sbiRate_eq]; ring
  rw [h, ht.neg_pow]
  have h0 : 0 < ((Real.goldenRatio - 1) / 4) ^ t := pow_pos (by linarith) t
  have h1 : ((Real.goldenRatio - 1) / 4) ^ t ≤ (Real.goldenRatio - 1) / 4 :=
    pow_le_of_le_one (by linarith) (by linarith) (by rintro rfl; simp at ht)
  constructor <;> linarith

theorem pow_bounds (t : ℕ) : -1 / 6 ≤ (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t ≤ 1 := by
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := pow_even ht
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := pow_odd ht
    constructor <;> linarith

theorem sbiRate_pow_bounds (t : ℕ) :
    (1 - Real.goldenRatio) / 4 ≤ sbiRate ^ t ∧ sbiRate ^ t ≤ 1 := by
  have hφ1 := Real.one_lt_goldenRatio
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
    constructor <;> linarith

theorem tendsto_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hx : ∀ t, x t = fun i => lim i + a t * v i) :
    Tendsto x atTop (𝓝 lim) := by
  rw [tendsto_pi_nhds]
  intro i
  have := (ha.mul_const (v i)).const_add (lim i)
  simpa [hx] using this

theorem not_monotone_side (l a b c : ℝ) (hab : a * b < 0) :
    ¬ ((l + a * c < l + b * c ∧ l + b * c < l) ∨ (l + a * c > l + b * c ∧ l + b * c > l)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith [sq_nonneg c, sq_nonneg (b * c)]

theorem not_pseudoStable_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hx : ∀ t, x t = fun i => lim i + a t * v i)
    (hab : ∀ t, a t * a (t + 1) < 0) (xinf : Fin n → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter x xinf τ := by
  rintro ⟨hlim, F, C, -, ⟨i, hi⟩, -, -, h⟩
  have hx' : xinf = lim := tendsto_nhds_unique hlim (tendsto_of_closed_form x lim v a ha hx)
  subst hx'
  have hc := (h τ le_rfl).2 i hi
  rw [hx, hx] at hc
  exact not_monotone_side _ _ _ _ (hab τ) hc

theorem not_fixedFrom_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ)
    (a : ℕ → ℝ) (hx : ∀ t, x t = fun i => lim i + a t * v i)
    (hab : ∀ t, a t * a (t + 1) < 0) (i : Fin n) (hv : v i ≠ 0) (τ : ℕ) :
    ¬ FixedFrom x τ := by
  intro h
  have h1 := congrFun (h (τ + 1) (Nat.le_succ τ)) i
  rw [hx, hx] at h1
  have h2 : a (τ + 1) = a τ := mul_right_cancel₀ hv (by simpa using h1)
  have h3 := hab τ
  rw [h2] at h3
  nlinarith [sq_nonneg (a τ)]

/-- `a t · a (t+1) < 0` for `a t = q^t · c` with `q < 0`, `c ≠ 0`. -/
theorem alternating (q c : ℝ) (hq : q < 0) (hc : c ≠ 0) (t : ℕ) :
    q ^ t * c * (q ^ (t + 1) * c) < 0 := by
  have h : q ^ t * c * (q ^ (t + 1) * c) = q * (q ^ t * c) ^ 2 := by ring
  rw [h]
  have : 0 < (q ^ t * c) ^ 2 := by
    have : q ^ t * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne) hc
    positivity
  nlinarith

theorem sbiRate_neg : sbiRate < 0 := by
  rw [sbiRate_eq]; linarith [Real.one_lt_goldenRatio]

theorem sbiRate_abs_lt_one : |sbiRate| < 1 := by
  rw [sbiRate_eq, abs_lt]
  constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

theorem adj_mulVec (m : Model) {n : ℕ} (r y z : Fin n → ℝ) (i : Fin n) :
    (adjMatrix m r y).mulVec z i = (∑ j ∈ neighbors m r y i, z j) / (neighbors m r y i).card := by
  simp only [adjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The SBC-7 table at an even-time offset `0 < u ≤ 1`. -/
theorem sbc7_table_even (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    neighbors .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, {3}, {2, 3, 4, 5}, {4, 5, 6}, {6}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc7_r, sbc7_lim, sbc7_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBC-7 table at an odd-time offset `-1/6 ≤ u < 0`. -/
theorem sbc7_table_odd (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u < 0) :
    neighbors .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {4, 5, 6}, {6}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc7_r, sbc7_lim, sbc7_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBC-7 step at an even-time offset. -/
theorem sbc7_step_even (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    step .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      fun i => sbc7_lim i + (-1 / 6 * u) * sbc7_v i := by
  funext i
  rw [step_apply, sbc7_table_even u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc7_lim, sbc7_v] <;> ring

/-- The SBC-7 step at an odd-time offset. -/
theorem sbc7_step_odd (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u < 0) :
    step .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      fun i => sbc7_lim i + (-1 / 6 * u) * sbc7_v i := by
  funext i
  rw [step_apply, sbc7_table_odd u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc7_lim, sbc7_v] <;> ring

/-- §2: the closed form. -/
theorem sbc7_closed_form_internal (t : ℕ) :
    traj .sbc sbc7_r sbc7_x0 t = fun i => sbc7_lim i + (-1 / 6 : ℝ) ^ t * sbc7_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbc7_x0, sbc7_lim, sbc7_v] <;> norm_num
  | succ t ih =>
    have h : traj .sbc sbc7_r sbc7_x0 (t + 1) = step .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    rw [h, ih, pow_succ]
    rcases Nat.even_or_odd t with ht | ht
    · obtain ⟨h0, h1⟩ := pow_even ht
      rw [sbc7_step_even _ h0 h1]
      funext i; ring
    · obtain ⟨h0, h1⟩ := pow_odd ht
      rw [sbc7_step_odd _ h0 h1]
      funext i; ring

/-- §2: the neighbourhood table at every `t`. -/
theorem sbc7_neighbors_internal (t : ℕ) :
    neighbors .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, if Even t then {3} else {2, 3, 4}, {2, 3, 4, 5},
        {4, 5, 6}, {6}] := by
  rw [sbc7_closed_form_internal]
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := pow_even ht
    rw [if_pos ht, sbc7_table_even _ h0 h1]
  · obtain ⟨h0, h1⟩ := pow_odd ht
    rw [if_neg (Nat.not_even_iff_odd.mpr ht), sbc7_table_odd _ h0 h1]

/-- §2: the proximity digraph is never eventually constant (`t = τ + 1` differs from `τ`). -/
theorem sbc7_digraph_not_eventually_constant_internal (τ : ℕ) :
    ∃ t, τ ≤ t ∧ proximityDigraph .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) ≠
      proximityDigraph .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 τ) := by
  refine ⟨τ + 1, Nat.le_succ τ, fun h => ?_⟩
  have h2 := congrFun (congrFun (congrArg Digraph.Adj h) 3) 2
  simp only [proximityDigraph, sbc7_neighbors_internal] at h2
  rcases Nat.even_or_odd τ with ht | ht
  · have h' : ¬ Even (τ + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [h', ht] at h2
  · have h' : Even (τ + 1) := ht.add_one
    have h'' : ¬ Even τ := Nat.not_even_iff_odd.mpr ht
    simp [h', h''] at h2

/-- §2: convergence to the limit. -/
theorem sbc7_tendsto : Tendsto (traj .sbc sbc7_r sbc7_x0) atTop (𝓝 sbc7_lim) := by
  have h0 : Tendsto (fun t : ℕ => (-1 / 6 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_neg (by norm_num)]; norm_num)
  rw [tendsto_pi_nhds]
  intro i
  have := (h0.mul_const (sbc7_v i)).const_add (sbc7_lim i)
  simpa [sbc7_closed_form_internal] using this

/-- §2: never in a fixed state. -/
theorem sbc7_not_fixedFrom (τ : ℕ) : ¬ FixedFrom (traj .sbc sbc7_r sbc7_x0) τ := by
  intro h
  have h1 := congrFun (h (τ + 1) (Nat.le_succ τ)) 1
  rw [sbc7_closed_form_internal, sbc7_closed_form_internal] at h1
  have hne : (-1 / 6 : ℝ) ^ τ ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [sbc7_lim, sbc7_v, pow_succ] at h1
  apply hne
  linarith

/-- §2: never pseudo-stable, towards any `xinf`, after any `τ`. -/
theorem sbc7_not_pseudoStableAfter (xinf : Fin 7 → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter (traj .sbc sbc7_r sbc7_x0) xinf τ := by
  rintro ⟨hlim, F, C, -, ⟨i, hi⟩, -, -, h⟩
  have hx : xinf = sbc7_lim := tendsto_nhds_unique hlim sbc7_tendsto
  subst hx
  have hc := (h τ le_rfl).2 i hi
  rw [sbc7_closed_form_internal, sbc7_closed_form_internal] at hc
  simp only [pow_succ] at hc
  fin_cases i <;> simp [sbc7_lim, sbc7_v] at hc <;> rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem sbc7_r_pos : ∀ i, 0 < sbc7_r i := by
  intro i
  fin_cases i <;> simp [sbc7_r]

/-- Either parity matrix fixes the limit. -/
theorem ref_sbc7_adj_lim (t : ℕ) :
    (adjMatrix .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t)).mulVec sbc7_lim = sbc7_lim := by
  funext i
  rw [adj_mulVec, sbc7_neighbors_internal]
  rcases Nat.even_or_odd t with ht | ht
  · rw [if_pos ht]
    fin_cases i <;> simp [Finset.sum_insert, sbc7_lim] <;> norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr ht)]
    fin_cases i <;> simp [Finset.sum_insert, sbc7_lim] <;> norm_num

/-- Either parity matrix scales the offset direction by `−1/6`. -/
theorem ref_sbc7_adj_v (t : ℕ) :
    (adjMatrix .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t)).mulVec sbc7_v = (-1 / 6 : ℝ) • sbc7_v := by
  funext i
  rw [adj_mulVec, sbc7_neighbors_internal]
  rcases Nat.even_or_odd t with ht | ht
  · rw [if_pos ht]
    fin_cases i <;> simp [Finset.sum_insert, sbc7_v] <;> norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr ht)]
    fin_cases i <;> simp [Finset.sum_insert, sbc7_v] <;> norm_num

theorem ref_sbc7_adj_pow (t k : ℕ) (c : ℝ) :
    (adjMatrix .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) ^ k).mulVec (sbc7_lim + c • sbc7_v) =
      sbc7_lim + ((-1 / 6 : ℝ) ^ k * c) • sbc7_v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      ref_sbc7_adj_lim, ref_sbc7_adj_v, smul_smul, pow_succ]
    congr 2
    ring

/-- The SBI-7 table at an even-time offset `0 < w ≤ 1/2`. -/
theorem sbi7_table_even (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 2) :
    neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {1, 2, 3, 4, 5}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hp0 : 0 < w * Real.goldenRatio := mul_pos hw0 (by linarith)
  have hp1 : w * Real.goldenRatio ≤ 1 := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7_r, sbi7_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBI-7 table at an odd-time offset `(1 − φ)/8 ≤ w < 0`. -/
theorem sbi7_table_odd (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 8 ≤ w) (hw1 : w < 0) :
    neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  have hp1 : w * Real.goldenRatio < 0 := mul_neg_of_neg_of_pos hw1 (by linarith)
  have hm := mul_le_mul_of_nonneg_right hw0 (le_of_lt (lt_trans one_pos hφ1))
  have hp0 : -1 / 8 ≤ w * Real.goldenRatio := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7_r, sbi7_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBI-7 step, given its table (either parity). -/
theorem sbi7_step_of_table (w : ℝ) (S3 : Finset (Fin 7))
    (hS : S3 = {1, 2, 3, 4, 5} ∨ S3 = {2, 3, 4})
    (htab : neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, S3, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}]) :
    step .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      fun i => sbi7_lim i + ((1 - Real.goldenRatio) / 4 * w) * sbi_v i := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [step_apply, htab]
  fin_cases i
  · simp [sbi7_lim, sbi_v]
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; linear_combination (-w / 4) * hsq
  · rcases hS with rfl | rfl <;> simp [Finset.sum_insert, sbi7_lim, sbi_v] <;> ring
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; linear_combination (w / 4) * hsq
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; ring
  · simp [sbi7_lim, sbi_v]

/-- §3: the closed form. -/
theorem sbi7_closed_form_internal (t : ℕ) :
    traj .sbi sbi7_r sbi7_x0 t = fun i => sbi7_lim i + sbiRate ^ t / 2 * sbi_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbi7_x0, sbi7_lim, sbi_v] <;> ring
  | succ t ih =>
    have h : traj .sbi sbi7_r sbi7_x0 (t + 1) = step .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    rw [h, ih]
    rcases Nat.even_or_odd t with ht | ht
    · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
      rw [sbi7_step_of_table _ _ (Or.inl rfl) (sbi7_table_even _ h0 h1)]
      funext i; rw [pow_succ, sbiRate_eq]; ring
    · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
      rw [sbi7_step_of_table _ _ (Or.inr rfl) (sbi7_table_odd _ h0 h1)]
      funext i; rw [pow_succ, sbiRate_eq]; ring

/-- §3: the neighbourhood table at every `t`. -/
theorem sbi7_neighbors_internal (t : ℕ) :
    neighbors .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, if Even t then {1, 2, 3, 4, 5} else {2, 3, 4},
        {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  rw [sbi7_closed_form_internal]
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
    rw [if_pos ht, sbi7_table_even _ h0 h1]
  · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
    rw [if_neg (Nat.not_even_iff_odd.mpr ht), sbi7_table_odd _ h0 h1]

theorem sbi7_digraph_not_eventually_constant_internal (τ : ℕ) :
    ∃ t, τ ≤ t ∧ proximityDigraph .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) ≠
      proximityDigraph .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 τ) := by
  refine ⟨τ + 1, Nat.le_succ τ, fun h => ?_⟩
  have h2 := congrFun (congrFun (congrArg Digraph.Adj h) 3) 1
  simp only [proximityDigraph, sbi7_neighbors_internal] at h2
  rcases Nat.even_or_odd τ with ht | ht
  · have h' : ¬ Even (τ + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [h', ht] at h2
  · have h' : Even (τ + 1) := ht.add_one
    have h'' : ¬ Even τ := Nat.not_even_iff_odd.mpr ht
    simp [h', h''] at h2

theorem sbi7_closed_form_internal' (t : ℕ) :
    traj .sbi sbi7_r sbi7_x0 t = fun i => sbi7_lim i + sbiRate ^ t * (1 / 2) * sbi_v i := by
  rw [sbi7_closed_form_internal]; funext i; ring

theorem sbi7_rate_tendsto :
    Tendsto (fun t : ℕ => sbiRate ^ t * (1 / 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one sbiRate_abs_lt_one).mul_const (1 / 2 : ℝ)
  simpa using h

theorem sbi7_not_fixedFrom (τ : ℕ) : ¬ FixedFrom (traj .sbi sbi7_r sbi7_x0) τ :=
  not_fixedFrom_of_closed_form _ _ sbi_v _ sbi7_closed_form_internal'
    (alternating _ _ sbiRate_neg (by norm_num)) 1 (by simp [sbi_v]) τ

theorem sbi7_not_pseudoStableAfter (xinf : Fin 7 → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter (traj .sbi sbi7_r sbi7_x0) xinf τ :=
  not_pseudoStable_of_closed_form _ _ sbi_v _
    sbi7_rate_tendsto
    sbi7_closed_form_internal' (alternating _ _ sbiRate_neg (by norm_num)) xinf τ

theorem sbi7_r_pos : ∀ i, 0 < sbi7_r i := by
  intro i
  fin_cases i <;> simp [sbi7_r]

/-- Either parity matrix fixes the limit. -/
theorem ref_sbi7_adj_lim (t : ℕ) :
    (adjMatrix .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t)).mulVec sbi7_lim = sbi7_lim := by
  funext i
  rw [adj_mulVec, sbi7_neighbors_internal]
  rcases Nat.even_or_odd t with ht | ht
  · rw [if_pos ht]
    fin_cases i <;> simp [Finset.sum_insert, sbi7_lim] <;> norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr ht)]
    fin_cases i <;> simp [Finset.sum_insert, sbi7_lim] <;> norm_num

/-- Either parity matrix scales the offset direction by `λ`. -/
theorem ref_sbi7_adj_v (t : ℕ) :
    (adjMatrix .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t)).mulVec sbi_v = sbiRate • sbi_v := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [adj_mulVec, sbi7_neighbors_internal, sbiRate_eq]
  rcases Nat.even_or_odd t with ht | ht
  · rw [if_pos ht]
    fin_cases i
    · simp [sbi_v]
    · simp [Finset.sum_insert, sbi_v]; ring
    · simp [Finset.sum_insert, sbi_v]; linear_combination (-1 / 4 : ℝ) * hsq
    · simp [Finset.sum_insert, sbi_v]
    · simp [Finset.sum_insert, sbi_v]; linear_combination (1 / 4 : ℝ) * hsq
    · simp [Finset.sum_insert, sbi_v]; ring
    · simp [sbi_v]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ht)]
    fin_cases i
    · simp [sbi_v]
    · simp [Finset.sum_insert, sbi_v]; ring
    · simp [Finset.sum_insert, sbi_v]; linear_combination (-1 / 4 : ℝ) * hsq
    · simp [Finset.sum_insert, sbi_v]
    · simp [Finset.sum_insert, sbi_v]; linear_combination (1 / 4 : ℝ) * hsq
    · simp [Finset.sum_insert, sbi_v]; ring
    · simp [sbi_v]

theorem ref_sbi7_adj_pow (t k : ℕ) (c : ℝ) :
    (adjMatrix .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) ^ k).mulVec (sbi7_lim + c • sbi_v) =
      sbi7_lim + (sbiRate ^ k * c) • sbi_v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      ref_sbi7_adj_lim, ref_sbi7_adj_v, smul_smul, pow_succ]
    congr 2
    ring

/-- The SBC-6 table for every offset `-1/6 ≤ u ≤ 1`. -/
theorem sbc6_table (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u ≤ 1) :
    neighbors .sbc sbc6_r (fun i => sbc6_lim i + u * sbc6_v i) =
      ![{0}, {0, 1, 2}, {0, 1, 2, 3}, {2, 3, 4, 5}, {3, 4, 5}, {5}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc6_r, sbc6_lim, sbc6_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

theorem sbc6_step (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u ≤ 1) :
    step .sbc sbc6_r (fun i => sbc6_lim i + u * sbc6_v i) =
      fun i => sbc6_lim i + (-1 / 6 * u) * sbc6_v i := by
  funext i
  rw [step_apply, sbc6_table u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc6_lim, sbc6_v] <;> ring

/-- §4: the closed form. -/
theorem sbc6_closed_form_internal (t : ℕ) :
    traj .sbc sbc6_r sbc6_x0 t = fun i => sbc6_lim i + (-1 / 6 : ℝ) ^ t * sbc6_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbc6_x0, sbc6_lim, sbc6_v] <;> norm_num
  | succ t ih =>
    have h : traj .sbc sbc6_r sbc6_x0 (t + 1) = step .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    obtain ⟨h0, h1⟩ := pow_bounds t
    rw [h, ih, sbc6_step _ h0 h1]
    funext i; rw [pow_succ]; ring

/-- §4: the neighbourhood table, the same at every `t`. -/
theorem sbc6_neighbors_internal (t : ℕ) :
    neighbors .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) =
      ![{0}, {0, 1, 2}, {0, 1, 2, 3}, {2, 3, 4, 5}, {3, 4, 5}, {5}] := by
  obtain ⟨h0, h1⟩ := pow_bounds t
  rw [sbc6_closed_form_internal, sbc6_table _ h0 h1]

theorem sbc6_closed_form_internal' (t : ℕ) :
    traj .sbc sbc6_r sbc6_x0 t = fun i => sbc6_lim i + (-1 / 6 : ℝ) ^ t * 1 * sbc6_v i := by
  rw [sbc6_closed_form_internal]; funext i; ring

theorem sbc6_r_pos : ∀ i, 0 < sbc6_r i := by
  intro i
  fin_cases i <;> simp [sbc6_r]

theorem sbc6_adj_lim (t : ℕ) :
    (adjMatrix .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t)).mulVec sbc6_lim = sbc6_lim := by
  funext i
  rw [adj_mulVec, sbc6_neighbors_internal]
  fin_cases i <;> simp [Finset.sum_insert, sbc6_lim] <;> norm_num

theorem sbc6_adj_v (t : ℕ) :
    (adjMatrix .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t)).mulVec sbc6_v = (-1 / 6 : ℝ) • sbc6_v := by
  funext i
  rw [adj_mulVec, sbc6_neighbors_internal]
  fin_cases i <;> simp [Finset.sum_insert, sbc6_v] <;> norm_num

theorem sbc6_adj_pow (t k : ℕ) (c : ℝ) :
    (adjMatrix .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) ^ k).mulVec (sbc6_lim + c • sbc6_v) =
      sbc6_lim + ((-1 / 6 : ℝ) ^ k * c) • sbc6_v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      sbc6_adj_lim, sbc6_adj_v, smul_smul, pow_succ]
    congr 2
    ring

theorem sbc6_fvct_internal (t : ℕ) : fvct .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) = sbc6_lim := by
  have hx : traj .sbc sbc6_r sbc6_x0 t = sbc6_lim + ((-1 / 6 : ℝ) ^ t) • sbc6_v := by
    rw [sbc6_closed_form_internal]; funext i; simp
  have hq : |(-1 / 6 : ℝ)| < 1 := by rw [abs_of_neg (by norm_num)]; norm_num
  have h1 : Tendsto (fun k : ℕ => sbc6_lim + ((-1 / 6 : ℝ) ^ k * (-1 / 6 : ℝ) ^ t) • sbc6_v)
      atTop (𝓝 sbc6_lim) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const
      ((-1 / 6 : ℝ) ^ t)).smul_const sbc6_v
    have h2 := h0.const_add sbc6_lim
    rwa [zero_mul, zero_smul, add_zero] at h2
  have hA := sbc6_adj_pow t
  unfold fvct
  set A := adjMatrix .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) with hAdef
  have hf : (fun k : ℕ => (A ^ k).mulVec (traj .sbc sbc6_r sbc6_x0 t)) =
      fun k => sbc6_lim + ((-1 / 6 : ℝ) ^ k * (-1 / 6 : ℝ) ^ t) • sbc6_v := by
    funext k; rw [hx, hA]
  rw [hf]
  exact h1.limUnder_eq

theorem sbc6_perStepFactor_internal (t : ℕ) (i : Fin 6) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 6))) :
    perStepFactor .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0) i t = -1 / 6 := by
  have hv : sbc6_v i ≠ 0 := by
    fin_cases i <;> simp_all [sbc6_v]
  have hp : (-1 / 6 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [perStepFactor, sbc6_fvct_internal, sbc6_closed_form_internal, sbc6_closed_form_internal]
  simp only [add_sub_cancel_left, pow_succ]
  field_simp

/-- The SBI-7b table for every offset `(1 − φ)/4 ≤ w ≤ 1`. -/
theorem sbi7b_table (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 4 ≤ w) (hw1 : w ≤ 1) :
    neighbors .sbi sbi7b_r (fun i => sbi7b_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  have hφ0 : 0 ≤ Real.goldenRatio := by linarith
  have hm0 := mul_le_mul_of_nonneg_right hw0 hφ0
  have hm1 := mul_le_mul_of_nonneg_right hw1 hφ0
  have hp0 : -1 / 4 ≤ w * Real.goldenRatio := by nlinarith
  have hp1 : w * Real.goldenRatio ≤ 2 := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7b_r, sbi7b_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

theorem sbi7b_step (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 4 ≤ w) (hw1 : w ≤ 1) :
    step .sbi sbi7b_r (fun i => sbi7b_lim i + w * sbi_v i) =
      fun i => sbi7b_lim i + ((1 - Real.goldenRatio) / 4 * w) * sbi_v i := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [step_apply, sbi7b_table w hw0 hw1]
  fin_cases i
  · simp [sbi7b_lim, sbi_v]
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; linear_combination (-w / 4) * hsq
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; linear_combination (w / 4) * hsq
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [sbi7b_lim, sbi_v]

/-- §5: the closed form. -/
theorem sbi7b_closed_form_internal (t : ℕ) :
    traj .sbi sbi7b_r sbi7b_x0 t = fun i => sbi7b_lim i + sbiRate ^ t * sbi_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbi7b_x0, sbi7b_lim, sbi_v] <;> ring
  | succ t ih =>
    have h : traj .sbi sbi7b_r sbi7b_x0 (t + 1) =
        step .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    obtain ⟨h0, h1⟩ := sbiRate_pow_bounds t
    rw [h, ih, sbi7b_step _ h0 h1]
    funext i; rw [pow_succ, sbiRate_eq]; ring

/-- §5: the neighbourhood table, the same at every `t`. -/
theorem sbi7b_neighbors_internal (t : ℕ) :
    neighbors .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  obtain ⟨h0, h1⟩ := sbiRate_pow_bounds t
  rw [sbi7b_closed_form_internal, sbi7b_table _ h0 h1]

theorem sbi7b_closed_form_internal' (t : ℕ) :
    traj .sbi sbi7b_r sbi7b_x0 t = fun i => sbi7b_lim i + sbiRate ^ t * 1 * sbi_v i := by
  rw [sbi7b_closed_form_internal]; funext i; ring

theorem sbi7b_r_pos : ∀ i, 0 < sbi7b_r i := by
  intro i
  fin_cases i <;> simp [sbi7b_r]

theorem sbi7b_adj_lim (t : ℕ) :
    (adjMatrix .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t)).mulVec sbi7b_lim = sbi7b_lim := by
  funext i
  rw [adj_mulVec, sbi7b_neighbors_internal]
  fin_cases i <;> simp [Finset.sum_insert, sbi7b_lim] <;> norm_num

theorem sbi7b_adj_v (t : ℕ) :
    (adjMatrix .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t)).mulVec sbi_v = sbiRate • sbi_v := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [adj_mulVec, sbi7b_neighbors_internal, sbiRate_eq]
  fin_cases i
  · simp [sbi_v]
  · simp [Finset.sum_insert, sbi_v]; ring
  · simp [Finset.sum_insert, sbi_v]; linear_combination (-1 / 4 : ℝ) * hsq
  · simp [Finset.sum_insert, sbi_v]
  · simp [Finset.sum_insert, sbi_v]; linear_combination (1 / 4 : ℝ) * hsq
  · simp [Finset.sum_insert, sbi_v]; ring
  · simp [sbi_v]

theorem sbi7b_adj_pow (t k : ℕ) (c : ℝ) :
    (adjMatrix .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) ^ k).mulVec (sbi7b_lim + c • sbi_v) =
      sbi7b_lim + (sbiRate ^ k * c) • sbi_v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      sbi7b_adj_lim, sbi7b_adj_v, smul_smul, pow_succ]
    congr 2
    ring

theorem sbi7b_fvct_internal (t : ℕ) : fvct .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) = sbi7b_lim := by
  have hx : traj .sbi sbi7b_r sbi7b_x0 t = sbi7b_lim + (sbiRate ^ t) • sbi_v := by
    rw [sbi7b_closed_form_internal]; funext i; simp
  have h1 : Tendsto (fun k : ℕ => sbi7b_lim + (sbiRate ^ k * sbiRate ^ t) • sbi_v)
      atTop (𝓝 sbi7b_lim) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one sbiRate_abs_lt_one).mul_const
      (sbiRate ^ t)).smul_const sbi_v
    have h2 := h0.const_add sbi7b_lim
    rwa [zero_mul, zero_smul, add_zero] at h2
  have hA := sbi7b_adj_pow t
  unfold fvct
  set A := adjMatrix .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) with hAdef
  have hf : (fun k : ℕ => (A ^ k).mulVec (traj .sbi sbi7b_r sbi7b_x0 t)) =
      fun k => sbi7b_lim + (sbiRate ^ k * sbiRate ^ t) • sbi_v := by
    funext k; rw [hx, hA]
  rw [hf]
  exact h1.limUnder_eq

theorem sbi7b_perStepFactor_internal (t : ℕ) (i : Fin 7) (hi : i ∈ ({1, 2, 4, 5} : Finset (Fin 7))) :
    perStepFactor .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0) i t = sbiRate := by
  have hv : sbi_v i ≠ 0 := by
    have := Real.goldenRatio_pos.ne'
    fin_cases i <;> simp_all [sbi_v]
  have hp : sbiRate ^ t ≠ 0 := pow_ne_zero _ sbiRate_neg.ne
  rw [perStepFactor, sbi7b_fvct_internal, sbi7b_closed_form_internal, sbi7b_closed_form_internal]
  simp only [add_sub_cancel_left, pow_succ]
  field_simp

/-- Conjecture 2.2 fails for SBC. -/
theorem not_conjecture22_sbc_internal : ¬ Conjecture22For .sbc := by
  intro h
  obtain ⟨τ, hτ⟩ := h 7 sbc7_r sbc7_x0 sbc7_r_pos
  obtain ⟨t, ht, hne⟩ := sbc7_digraph_not_eventually_constant_internal τ
  exact hne (hτ t ht)

/-- Conjecture 2.3 fails for SBC. -/
theorem not_conjecture23_sbc_internal : ¬ Conjecture23For .sbc := by
  intro h
  obtain ⟨τ, hf | ⟨xinf, hps⟩⟩ := h 7 sbc7_r sbc7_x0 sbc7_r_pos
  · exact sbc7_not_fixedFrom τ hf
  · exact sbc7_not_pseudoStableAfter xinf τ hps

theorem not_conjecture22_sbi_internal : ¬ Conjecture22For .sbi := by
  intro h
  obtain ⟨τ, hτ⟩ := h 7 sbi7_r sbi7_x0 sbi7_r_pos
  obtain ⟨t, ht, hne⟩ := sbi7_digraph_not_eventually_constant_internal τ
  exact hne (hτ t ht)

theorem not_conjecture23_sbi_internal : ¬ Conjecture23For .sbi := by
  intro h
  obtain ⟨τ, hf | ⟨xinf, hps⟩⟩ := h 7 sbi7_r sbi7_x0 sbi7_r_pos
  · exact sbi7_not_fixedFrom τ hf
  · exact sbi7_not_pseudoStableAfter xinf τ hps

theorem not_theorem64iv_sbc_internal : ¬ Theorem64ivFor .sbc := by
  intro h
  have hq : (-1 / 6 : ℝ) < 0 := by norm_num
  have ha : Tendsto (fun t : ℕ => (-1 / 6 : ℝ) ^ t * 1) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |(-1 / 6 : ℝ)| < 1 by rw [abs_of_neg hq]; norm_num)
  obtain ⟨t₂, -, hf | ⟨xinf, hps⟩⟩ := h 6 sbc6_r sbc6_x0 sbc6_r_pos 0
    (fun t _ => by simp only [proximityDigraph, sbc6_neighbors_internal])
  · exact not_fixedFrom_of_closed_form _ _ sbc6_v _ sbc6_closed_form_internal'
      (alternating _ _ hq one_ne_zero) 1 (by simp [sbc6_v]) t₂ hf
  · exact not_pseudoStable_of_closed_form _ _ sbc6_v _ ha sbc6_closed_form_internal'
      (alternating _ _ hq one_ne_zero) xinf t₂ hps

theorem not_theorem64iv_sbi_internal : ¬ Theorem64ivFor .sbi := by
  intro h
  have ha : Tendsto (fun t : ℕ => sbiRate ^ t * 1) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one sbiRate_abs_lt_one
  obtain ⟨t₂, -, hf | ⟨xinf, hps⟩⟩ := h 7 sbi7b_r sbi7b_x0 sbi7b_r_pos 0
    (fun t _ => by simp only [proximityDigraph, sbi7b_neighbors_internal])
  · exact not_fixedFrom_of_closed_form _ _ sbi_v _ sbi7b_closed_form_internal'
      (alternating _ _ sbiRate_neg one_ne_zero) 1 (by simp [sbi_v]) t₂ hf
  · exact not_pseudoStable_of_closed_form _ _ sbi_v _ ha sbi7b_closed_form_internal'
      (alternating _ _ sbiRate_neg one_ne_zero) xinf t₂ hps

end HK

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03229.main :=
  ⟨HK.not_conjecture22_sbc_internal, HK.not_conjecture22_sbi_internal,
    HK.not_conjecture23_sbc_internal, HK.not_conjecture23_sbi_internal,
    HK.not_theorem64iv_sbc_internal, HK.not_theorem64iv_sbi_internal⟩
