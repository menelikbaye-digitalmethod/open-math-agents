import OMAStatements.S_oeis_a339061
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace OMA.R_oeis_a339061_R1
open Real Filter Topology OMA.S_oeis_a339061

/-- Finite checks are necessary only at an odd-square coincidence.
The square uniquely determines the harmonic index to test. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 200 → ∀ k : ℕ,
  ⌊4 * exp ((n:ℝ) - eulerMascheroniConstant)^2⌋₊ = (2*k+1)^2 → harmonic k < n

/-- A sufficient large-level separation test involving the exponential alone. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∀ k : ℕ,
  ⌊4 * exp ((n:ℝ) - eulerMascheroniConstant)^2⌋₊ ≠ (2*k+1)^2

lemma corrected_limit (f : ℕ → ℝ)
    (lo : ∀ n : ℕ, 0 < n → log n ≤ f n) (hi : ∀ n : ℕ, f n ≤ log (n+1:ℝ)) :
    Tendsto (fun n : ℕ => (harmonic n:ℝ) - f n) atTop (𝓝 eulerMascheroniConstant) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_harmonic_sub_log_add_one tendsto_harmonic_sub_log
  · exact Filter.Eventually.of_forall fun n => sub_le_sub_left (hi n) _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_le_sub_left (lo n hn) _

lemma lower_envelope (k : ℕ) : (k:ℝ)+1/2 ≤ exp ((harmonic k:ℝ)-eulerMascheroniConstant) := by
  let f (n : ℕ) := log ((n:ℝ)+1/2)
  have lim := corrected_limit f
    (fun n hn => Real.log_le_log (by positivity) (by linarith))
    (fun n => Real.log_le_log (by positivity) (by linarith))
  have dec : Antitone (fun n : ℕ => (harmonic n:ℝ)-f n) := by
    apply antitone_nat_of_succ_le
    intro n
    let t : ℝ := (n:ℝ)+1/2
    have ht : 0 < t := by dsimp [t]; positivity
    have cmp := Real.le_log_one_add_of_nonneg (x:=1/t) (by positivity)
    have e : 1+1/t=(t+1)/t := by field_simp <;> ring
    rw [e,Real.log_div (by positivity) ht.ne'] at cmp
    have v : 2*(1/t)/(1/t+2) = ((n:ℝ)+1)⁻¹ := by
      dsimp [t]
      field_simp
      <;> ring
    rw [v] at cmp
    simp only [f,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ]
    dsimp [t] at cmp
    norm_num at *
    rw [show (n:ℝ)+1+1/2=(n:ℝ)+1/2+1 by ring]
    linarith
  have bound := dec.le_of_tendsto lim k
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  dsimp [f] at bound
  linarith

/-- The quadratic Taylor bound for exp(1/t) controls the logarithmic step:
(t²−t+1/2)(t²+t+1/2)=t⁴+1/4. -/
lemma log_step {t : ℝ} (ht : 0 < t) :
    log (t^2+t+1/2) - log (t^2-t+1/2) < 2/t := by
  let A := t^2-t+1/2
  let B := t^2+t+1/2
  have ha : 0 < A := by dsimp [A]; nlinarith [sq_nonneg (t-1/2)]
  have hb : 0 < B := by dsimp [B]; positivity
  have ratio : B/A < (B/t^2)^2 := by
    rw [div_lt_iff₀ ha]
    field_simp
    dsimp [A,B]
    nlinarith [hb]
  have low : B/t^2 ≤ exp (1/t) := by
    convert Real.quadratic_le_exp_of_nonneg (x:=1/t) (by positivity) using 1
    dsimp [B]; field_simp <;> ring
  change log B-log A < _
  rw [← Real.log_div hb.ne' ha.ne',Real.log_lt_iff_lt_exp (by positivity)]
  calc B/A < (B/t^2)^2 := ratio
       _ ≤ (exp (1/t))^2 := by gcongr
       _ = exp (2/t) := by rw [pow_two,← Real.exp_add]; congr 1; ring

lemma upper_envelope (k : ℕ) :
    exp ((harmonic k:ℝ)-eulerMascheroniConstant)^2 < (k:ℝ)^2+k+1/2 := by
  let G (n : ℕ) := (n:ℝ)^2+n+1/2
  let f (n : ℕ) := log (G n)/2
  have between (n : ℕ) : (n:ℝ)^2 ≤ G n ∧ G n ≤ ((n:ℝ)+1)^2 := by
    dsimp [G]; constructor <;> nlinarith
  have lim := corrected_limit f
    (fun n hn => by
      have h := Real.log_le_log (by positivity : 0 < (n:ℝ)^2) (between n).1
      rw [Real.log_pow] at h
      norm_num at h
      dsimp [f]; linarith)
    (fun n => by
      have h := Real.log_le_log (by dsimp [G]; positivity : 0 < G n) (between n).2
      rw [Real.log_pow] at h
      norm_num at h
      dsimp [f]; linarith)
  have inc : StrictMono (fun n : ℕ => (harmonic n:ℝ)-f n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := log_step (t:=(n:ℝ)+1) (by positivity)
    have ea : ((n:ℝ)+1)^2-((n:ℝ)+1)+1/2=G n := by dsimp [G]; ring
    have eb : ((n:ℝ)+1)^2+((n:ℝ)+1)+1/2=G (n+1) := by dsimp [G]; push_cast; ring
    rw [ea,eb,div_eq_mul_inv] at h
    simp only [f,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ]
    linarith
  have strict := (inc (Nat.lt_succ_self k)).trans_le (inc.monotone.ge_of_tendsto lim (k+1))
  have logbound : 2*((harmonic k:ℝ)-eulerMascheroniConstant) < log (G k) := by
    dsimp [f] at strict; linarith
  change _ < G k
  rw [pow_two,← Real.exp_add]
  apply (Real.lt_log_iff_exp_lt (by dsimp [G]; positivity)).mp
  linarith

lemma threshold_exact (finiteCheck : H1) (avoid : H2) (n : ℕ) (hn : 2 ≤ n) :
    threshold n = rounded n := by
  let x := exp ((n:ℝ)-eulerMascheroniConstant)
  let r := rounded n
  have hx : 0 < x := Real.exp_pos _
  have floorLo : (r:ℝ) ≤ x+1/2 := Nat.floor_le (by positivity)
  have floorHi : x+1/2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have reached : (n:ℚ) ≤ harmonic r := by
    have h : x < exp ((harmonic r:ℝ)-eulerMascheroniConstant) :=
      lt_of_lt_of_le (by linarith) (lower_envelope r)
    have := Real.exp_lt_exp.mp h
    exact_mod_cast (show (n:ℝ) ≤ (harmonic r:ℝ) by linarith)
  change sInf {k : ℕ | (n:ℚ) ≤ harmonic k} = r
  apply le_antisymm (Nat.sInf_le reached)
  have mem : (n:ℚ) ≤ harmonic (sInf {k : ℕ | (n:ℚ) ≤ harmonic k}) :=
    Nat.sInf_mem (s:={k : ℕ | (n:ℚ) ≤ harmonic k}) ⟨r,reached⟩
  generalize sInf {k : ℕ | (n:ℚ) ≤ harmonic k} = k at mem ⊢
  by_contra! smaller
  have hkr : (k:ℝ)+1 ≤ r := by exact_mod_cast smaller
  have lo : 2*(k:ℝ)+1 ≤ 2*x := by linarith
  have lower : (2*(k:ℝ)+1)^2 ≤ 4*x^2 := by nlinarith [sq_le_sq' (by linarith : -(2*x) ≤ 2*(k:ℝ)+1) lo]
  have mn : (n:ℝ) ≤ (harmonic k:ℝ) := by exact_mod_cast mem
  have e : x ≤ exp ((harmonic k:ℝ)-eulerMascheroniConstant) := Real.exp_le_exp.mpr (by linarith)
  have ub : x^2 ≤ exp ((harmonic k:ℝ)-eulerMascheroniConstant)^2 := by gcongr
  have upper : 4*x^2 < (2*(k:ℝ)+1)^2+1 := by nlinarith [upper_envelope k]
  have hit : ⌊4*x^2⌋₊=(2*k+1)^2 := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    push_cast
    exact ⟨lower,upper⟩
  by_cases small : n ≤ 200
  · exact (not_lt_of_ge mem) (finiteCheck n hn small k hit)
  · exact avoid n (by omega) k hit

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339061.main := by
  intro finiteCheck avoid n hn
  unfold a
  rw [threshold_exact finiteCheck avoid n (by omega),threshold_exact finiteCheck avoid (n+1) (by omega)]

end OMA.R_oeis_a339061_R1
