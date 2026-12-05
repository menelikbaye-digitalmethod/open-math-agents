import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1
import Mathlib

/-! The logarithmic growth exponent and leading density constant at square orders
recover the asymptotic formula at every host order by monotonicity of Turán density. -/

open scoped Classical
open Filter Topology Asymptotics SimpleGraph
namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2

/-- The Turán density decreases, while the compensating power increases. Adjacent
square orders have asymptotically identical powers, so they squeeze every host order. -/
theorem square_interpolation (D : ℕ → ℝ) (hd : AntitoneOn D (Set.Ici 2))
    (hp : ∀ n, 0 ≤ D n) {β c : ℝ} (hβ : 0 ≤ β)
    (h : Tendsto (fun k : ℕ => D (k^2) * (k:ℝ)^(2*β)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => D n * (n:ℝ)^β) atTop (𝓝 c) := by
  let w (k : ℕ) := (k:ℝ)^(2*β)
  have hw (k : ℕ) (hk : k ≠ 0) : w k ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) _).ne'
  have sq (k : ℕ) : ((k^2 : ℕ):ℝ)^β = w k := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num [w]
  have root : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with n hn using Nat.le_sqrt'.mpr hn
  have next : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  have rat : Tendsto (fun k : ℕ => w k / w (k+1)) atTop (𝓝 1) := by
    have t := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const (p := 2*β) (by norm_num : (1:ℝ) ≠ 0 ∨ 0 ≤ 2*β)
    simpa only [Real.one_rpow] using t.congr' (Eventually.of_forall (fun k => by
      change ((k:ℝ)/((k:ℝ)+1))^(2*β) = w k / w (k+1)
      simp only [w,Nat.cast_add,Nat.cast_one]
      exact Real.div_rpow (by positivity) (by positivity) _))
  have inv : Tendsto (fun k : ℕ => w (k+1) / w k) atTop (𝓝 1) := by
    simpa [inv_div] using rat.inv₀ (by norm_num)
  have low : Tendsto (fun k : ℕ => D ((k+1)^2) * w k) atTop (𝓝 c) := by
    have t := (h.comp next).mul rat
    rw [mul_one] at t
    apply t.congr'
    filter_upwards with k
    change (D ((k+1)^2) * w (k+1)) * (w k / w (k+1)) = _
    field_simp [hw _ (Nat.succ_ne_zero k)]
  have high : Tendsto (fun k : ℕ => D (k^2) * w (k+1)) atTop (𝓝 c) := by
    have t := h.mul inv
    rw [mul_one] at t
    apply t.congr'
    filter_upwards [eventually_ne_atTop 0] with k hk
    change (D (k^2) * w k) * (w (k+1) / w k) = _
    field_simp [hw _ hk]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.comp root) (high.comp root)
  all_goals
    filter_upwards [root.eventually_ge_atTop 2] with n hn
    have lo := Nat.sqrt_le' n
    have hi := (Nat.lt_succ_sqrt' n).le
    have htwo : 2 ≤ n.sqrt^2 := by nlinarith
  · change D ((n.sqrt+1)^2) * w n.sqrt ≤ D n * (n:ℝ)^β
    rw [← sq]
    exact mul_le_mul (hd (htwo.trans lo) ((htwo.trans lo).trans hi) hi)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo) hβ) (by positivity) (hp _)
  · change D n * (n:ℝ)^β ≤ D (n.sqrt^2) * w (n.sqrt+1)
    rw [← sq]
    exact mul_le_mul (hd htwo (htwo.trans lo) lo)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) hβ) (by positivity) (hp _)

/-- Existence of the logarithmic exponent on square host orders. -/
def H1 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected → (∀ v, 2 ≤ J.degree v) →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∃ α ∈ Set.Ioo (1:ℝ) 2, Tendsto (fun k : ℕ => Real.log (extremalNumber (k^2) J : ℝ) / (2 * Real.log k)) atTop (𝓝 α)

/-- At that exponent the scaled Turán density on square orders has a positive limit. -/
def H2 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected → (∀ v, 2 ≤ J.degree v) →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∀ α ∈ Set.Ioo (1:ℝ) 2, Tendsto (fun k : ℕ => Real.log (extremalNumber (k^2) J : ℝ) / (2 * Real.log k)) atTop (𝓝 α) →
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun k : ℕ => ((extremalNumber (k^2) J : ℝ) / ((k^2).choose 2 : ℝ)) * (k:ℝ)^(2*(2-α))) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1.H2 := by
  intro exponent amplitude r J bip conn deg different superlinear
  obtain ⟨α,hα,slope⟩ := exponent r J bip conn deg different superlinear
  obtain ⟨c,hc,h⟩ := amplitude r J bip conn deg different superlinear α hα slope
  refine ⟨α,c/2,hα,by positivity,?_⟩
  let density (n : ℕ) : ℝ := (extremalNumber n J : ℝ) / (n.choose 2 : ℝ)
  have dn (n : ℕ) : 0 ≤ density n := by dsimp [density]; positivity
  have interpolated := square_interpolation density
    (antitoneOn_extremalNumber_div_choose_two J) dn (sub_nonneg.mpr hα.2.le) h
  have correction : Tendsto (fun n : ℕ => 1 - 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have scaled := (interpolated.mul correction).div_const c
  rw [mul_one,div_self hc.ne'] at scaled
  apply isEquivalent_of_tendsto_one
  apply scaled.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have x : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have pos : (0:ℝ) < n := by linarith
  have diff : (n:ℝ)-1 ≠ 0 := by linarith
  have power : (n:ℝ)^(2-α) = (n:ℝ)^2 / (n:ℝ)^α := by
    rw [Real.rpow_sub pos, Real.rpow_two]
  change ((density n * (n:ℝ)^(2-α)) * (1 - 1/(n:ℝ))) / c =
    (extremalNumber n J : ℝ) / (c / 2 * (n:ℝ)^α)
  dsimp only [density]
  rw [Nat.cast_choose_two, power]
  field_simp [diff, pos.ne', hc.ne', (Real.rpow_pos_of_pos pos α).ne']

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2
