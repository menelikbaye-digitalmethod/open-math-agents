import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# Logarithmic decay of the sieve estimate

Credit: @Lomchat. The prime harmonic lower bound follows @ivillar (PR #14707).

The prime product contributes a power of the logarithm of the cutoff. The
factorial controls the tail of the exponential series, and the rounding error
is smaller than the main term because the cutoff has subexponential growth.
-/

open Finset Real

-- The harmonic and Euler product estimates are adapted from
-- proofs/Erdos950.erdos_950.variants.weaker_pi.R1.H2.lean.

/-- `m ↦ 1 / m` as a multiplicative map. -/
private noncomputable def sieveInvHom : ℕ →* ℝ where
  toFun m := (m : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_inv]

private theorem sieve_harm_eq (x : ℕ) : ∑ m ∈ Finset.Icc 1 x, (m : ℝ)⁻¹ = (harmonic x : ℝ) := by
  induction x with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    push_cast
    ring

private theorem sieve_euler_lower (x : ℕ) :
    Real.log ((x : ℝ) + 1) ≤
      (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))⁻¹ := by
  have hp : ∀ {p : ℕ}, p.Prime → ‖sieveInvHom p‖ < 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    simp only [sieveInvHom, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨-, hsum⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp (x + 1)
  rw [← Finset.prod_inv_distrib]
  have hprod : ∏ p ∈ (x + 1).primesBelow, (1 - sieveInvHom p)⁻¹ =
      ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := rfl
  rw [hprod] at hsum
  let s : Finset (Nat.smoothNumbers (x + 1)) :=
    (Finset.Icc 1 x).subtype (fun m => m ∈ Nat.smoothNumbers (x + 1))
  have hle := sum_le_hasSum s (fun i _ => by
    simp only [sieveInvHom, MonoidHom.coe_mk, OneHom.coe_mk]; positivity) hsum
  have hs : ∑ i ∈ s, sieveInvHom i = ∑ m ∈ Finset.Icc 1 x, (m : ℝ)⁻¹ := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
    · rfl
    · intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      rw [Nat.mem_smoothNumbers']
      intro p _ hpm
      have := Nat.le_of_dvd (by omega) hpm
      omega
  have hharm := sieve_harm_eq x
  have hlog := log_add_one_le_harmonic x
  push_cast at hlog
  linarith [hs ▸ hle, hharm]

/-- `∑_{n=2}^{x} 1 / (n (n - 1)) = 1 - 1 / x` for `x ≥ 1`. -/
private theorem sieve_telescoping (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 2 x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (x : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hc, show (m : ℝ) + 1 - 1 = m by ring]
    field_simp
    ring

private theorem sieve_mertens_lower : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    Real.log (Real.log x) - C ≤ ∑ p ∈ (range (x + 1)).filter Nat.Prime, (1 : ℝ) / p := by
  refine ⟨1, fun x hx => ?_⟩
  set S := (range (x + 1)).filter Nat.Prime with hS
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hp2 : ∀ p ∈ S, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hprime p hp).two_le
  -- the Euler product bound
  have he := sieve_euler_lower x
  rw [← Finset.prod_inv_distrib] at he
  have hfac : ∀ p ∈ S, 0 < (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp => by
    have := hp2 p hp
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    positivity
  have hlogx1 : 0 < Real.log ((x : ℝ) + 1) := Real.log_pos (by linarith)
  have hll : Real.log (Real.log ((x : ℝ) + 1)) ≤ ∑ p ∈ S, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) := by
    rw [← Real.log_prod (fun p hp => (hfac p hp).ne')]
    exact Real.log_le_log hlogx1 he
  -- each term is at most 1/p + 1/(p (p - 1))
  have hterm : ∀ p ∈ S, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      (1 : ℝ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have h2 := hp2 p hp
    have hpos : 0 < (1 - (p : ℝ)⁻¹)⁻¹ := hfac p hp
    have hl := Real.log_le_sub_one_of_pos hpos
    have e : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = (1 : ℝ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  -- the correction sum is at most 1
  have hsub : S ⊆ Finset.Icc 2 x := by
    intro p hp
    have := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_range] at this
    exact Finset.mem_Icc.mpr ⟨(hprime p hp).two_le, by omega⟩
  have hcorr : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ n ∈ Finset.Icc 2 x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n hn _
          have : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
          positivity
      _ = 1 - 1 / (x : ℝ) := sieve_telescoping x (by omega)
      _ ≤ 1 := by have : 0 < (x : ℝ) := by linarith
                  have : 0 < 1 / (x : ℝ) := by positivity
                  linarith
  -- monotonicity of log log
  have hmono : Real.log (Real.log x) ≤ Real.log (Real.log ((x : ℝ) + 1)) := by
    have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    exact Real.log_le_log hlx (Real.log_le_log (by linarith) (by linarith))
  linarith

private theorem sieve_product (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ), 3 ≤ X → ∀ E : Finset ℕ,
      (∑ q ∈ E, 1 / (q : ℚ)) ≤ H →
      ∏ q ∈ (((X + 1).primesBelow.erase 2) \ E),
          (1 - (3/4 : ℝ) * (2 / (q : ℝ) - 1 / (q : ℝ)^2)) ≤
        C * (Real.log X)^(-(3/2 : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := sieve_mertens_lower
  let A : ℝ := (3/2 : ℝ) * (B + 1/2 + H) + 3/4
  refine ⟨Real.exp A, Real.exp_pos _, ?_⟩
  intro X hX E hE
  let S := (X + 1).primesBelow
  let P := S.erase 2
  let T := P \ E
  let f (q : ℕ) : ℝ := 1 / (q : ℝ)
  have hSp : ∀ q ∈ S, q.Prime := fun _ hq => (Nat.mem_primesBelow.mp hq).2
  have hTS : T ⊆ S := (Finset.sdiff_subset).trans (Finset.erase_subset _ _)
  have hq2 : ∀ q ∈ T, (2 : ℝ) ≤ q := fun q hq => by
    exact_mod_cast (hSp q (hTS hq)).two_le
  have h2S : 2 ∈ S := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have hSsum : Real.log (Real.log X) - B ≤ ∑ q ∈ S, f q := hB X (by omega)
  have hPsum : ∑ q ∈ P, f q = (∑ q ∈ S, f q) - 1/2 := by
    have hh := Finset.sum_erase_add S f h2S
    dsimp [P]
    norm_num [f] at hh ⊢
    linarith
  have hEr : (∑ q ∈ E, f q) ≤ H := by
    have hcast : ((∑ q ∈ E, (1 : ℚ) / (q : ℚ) : ℚ) : ℝ) ≤ ((H : ℚ) : ℝ) :=
      Rat.cast_le.mpr hE
    push_cast at hcast
    exact hcast
  have hInt : (∑ q ∈ P ∩ E, f q) ≤ H := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => by dsimp [f]; positivity)).trans hEr
  have hpart : (∑ q ∈ T, f q) + (∑ q ∈ P ∩ E, f q) = ∑ q ∈ P, f q := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter P E)]
    rw [Finset.sdiff_union_inter]
  have hTsum : Real.log (Real.log X) - (B + 1/2 + H) ≤ ∑ q ∈ T, f q := by
    linarith
  have hTsub : T ⊆ Finset.Icc 2 X := by
    intro q hq
    obtain ⟨hqx, hqp⟩ := Nat.mem_primesBelow.mp (hTS hq)
    exact Finset.mem_Icc.mpr ⟨hqp.two_le, by omega⟩
  have hsqsum : (∑ q ∈ T, (1 : ℝ) / (q : ℝ)^2) ≤ 1 := by
    calc
      (∑ q ∈ T, (1 : ℝ) / (q : ℝ)^2)
          ≤ ∑ q ∈ T, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
            apply Finset.sum_le_sum
            intro q hq
            apply one_div_le_one_div_of_le
            · have hq := hq2 q hq
              exact mul_pos (by linarith) (by linarith)
            · have := hq2 q hq
              nlinarith
      _ ≤ ∑ q ∈ Finset.Icc 2 X, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hTsub fun q hq _ => by
              have : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
              exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      _ = 1 - 1 / (X : ℝ) := sieve_telescoping X (by omega)
      _ ≤ 1 := sub_le_self _ (by positivity)
  let g (q : ℕ) : ℝ := -(3/2 : ℝ) * f q + (3/4 : ℝ) * (1 / (q : ℝ)^2)
  have hg : ∀ q ∈ T, 0 ≤ 1 + g q := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by linarith [hq2 q hq]
    have hq1 : f q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (hq2 q hq)
    dsimp [g]
    have : 0 ≤ (1 : ℝ) / (q : ℝ)^2 := by positivity
    linarith
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hgsum : (∑ q ∈ T, g q) ≤ A + Real.log (Real.log X) * (-(3/2 : ℝ)) := by
    dsimp [g, A]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  change ∏ q ∈ T, (1 - (3/4 : ℝ) * (2 / (q : ℝ) - 1 / (q : ℝ)^2)) ≤ _
  calc
    _ = ∏ q ∈ T, (1 + g q) := by
      apply Finset.prod_congr rfl
      intro q hq
      dsimp [g, f]
      ring
    _ ≤ ∏ q ∈ T, Real.exp (g q) :=
      Finset.prod_le_prod hg (fun q _ => by linarith [Real.add_one_le_exp (g q)])
    _ = Real.exp (∑ q ∈ T, g q) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (A + Real.log (Real.log X) * (-(3/2 : ℝ))) := Real.exp_le_exp.mpr hgsum
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hlog]

open Finset Real

private theorem short_prime_block (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ (2^(k+1) : ℕ).primesLE \ (2^k : ℕ).primesLE, (1 : ℝ) / p) ≤ 4 / (k : ℝ) := by
  let P := (2^(k+1) : ℕ).primesLE \ (2^k : ℕ).primesLE
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (2:ℝ)^k * ((k:ℝ) * Real.log 2) := by positivity
  have hP : ∀ p ∈ P, (2 : ℕ)^k < p := by
    intro p hp
    obtain ⟨h1,h0⟩ := Finset.mem_sdiff.mp hp
    exact not_le.mp fun hp' => h0 (Nat.mem_primesLE.mpr ⟨hp', (Nat.mem_primesLE.mp h1).2⟩)
  change (∑ p ∈ P, (1:ℝ)/p) ≤ _
  calc
    _ ≤ ∑ p ∈ P, Real.log p / ((2:ℝ)^k * ((k:ℝ)*Real.log 2)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : (2:ℝ)^k ≤ (p:ℝ) := by exact_mod_cast (hP p hp).le
      have hlogp := Real.log_le_log (show 0 < (2:ℝ)^k by positivity) hp'
      rw [Real.log_pow] at hlogp
      apply (div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hp') hden).mpr
      simpa [mul_comm (p:ℝ) (Real.log p)] using (mul_le_mul hp' hlogp (by positivity) (by positivity) :
        (2:ℝ)^k * ((k:ℝ)*Real.log 2) ≤ (p:ℝ) * Real.log p)
    _ = (∑ p ∈ P, Real.log p) / ((2:ℝ)^k * ((k:ℝ)*Real.log 2)) :=
      (Finset.sum_div ..).symm
    _ ≤ Chebyshev.theta ((2^(k+1) : ℕ) : ℝ) / ((2:ℝ)^k * ((k:ℝ)*Real.log 2)) := by
      apply div_le_div_of_nonneg_right _ hden.le
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
        (Nat.mem_primesLE.mp hp).2.log_pos.le
    _ ≤ (Real.log 4 * ((2^(k+1) : ℕ) : ℝ)) / ((2:ℝ)^k * ((k:ℝ)*Real.log 2)) :=
      div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hden.le
    _ = _ := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
      rw [h4, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp
      ring

private theorem short_prime_dyadic (m : ℕ) :
    (∑ p ∈ (2^(m+1) : ℕ).primesLE, (1:ℝ)/p) ≤ 1/2 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    rw [show (2^(0+1) : ℕ).primesLE = {2} by decide]
    norm_num [harmonic]
  | succ m ih =>
    have hsub : (2^(m+1) : ℕ).primesLE ⊆ (2^(m+1+1) : ℕ).primesLE := by
      intro p hp
      obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp1.trans (Nat.pow_le_pow_right (by decide) (by omega)), hp2⟩
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => (1:ℝ)/p) hsub
    have hb := short_prime_block (m+1) (by omega)
    rw [harmonic_succ]
    push_cast at hb ⊢
    simp only [div_eq_mul_inv, one_mul] at hb
    simp only [one_div] at ih hsplit ⊢
    linarith

private theorem short_prime_sum :
    ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
      (∑ p ∈ X.primesBelow, (1:ℝ) / p) ≤ 4 * Real.log (Real.log X) + C := by
  refine ⟨1/2 + 4 * (1 - Real.log (Real.log 2)), ?_⟩
  intro X hX
  let m := Nat.log 2 X
  have hXm : X < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hmX : (2:ℕ)^m ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hm : 1 ≤ m := by
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlogm : Real.log (m:ℝ) ≤ Real.log (Real.log X) - Real.log (Real.log 2) := by
    have hcast : (2:ℝ)^m ≤ (X:ℝ) := by exact_mod_cast hmX
    have hmle := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow] at hmle
    rw [← Real.log_div hlogX.ne' hlog2.ne']
    exact Real.log_le_log hmR ((le_div_iff₀ hlog2).mpr hmle)
  have hsub : X.primesBelow ⊆ (2^(m+1) : ℕ).primesLE := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesLE.mpr ⟨(hp1.trans hXm).le, hp2⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p)
    hsub (fun _ _ _ => by positivity)
  linarith [short_prime_dyadic m, harmonic_le_one_add_log m]

private theorem sieve_sum_bound :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ E : Finset ℕ,
      let X := ⌊Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))⌋₊
      let P := (((X+1).primesBelow.erase 2) \ E)
      (∑ q ∈ P, (3/4:ℝ)*(2/(q:ℝ)-1/(q:ℝ)^2)) ≤ 10*Real.log (j+2:ℕ) := by
  obtain ⟨C, hC⟩ := short_prime_sum
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (3*C/8))
  filter_upwards [Filter.eventually_ge_atTop (max M 2)] with j hj
  intro E
  dsimp only
  let X := ⌊Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))⌋₊
  let Q := (X+1).primesBelow
  let P := Q.erase 2 \ E
  change (∑ q ∈ P, (3/4:ℝ)*(2/(q:ℝ)-1/(q:ℝ)^2)) ≤ 10*Real.log (j+2:ℕ)
  have hj2 : 2 ≤ j := (le_max_right _ _).trans hj
  have hjM : M ≤ j := (le_max_left _ _).trans hj
  have hlogj : 0 ≤ Real.log (j+2:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ j+2 by omega))
  have hconst : 3*C/8 ≤ Real.log (j+2:ℕ) := by
    have hle : Real.exp (3*C/8) ≤ ((j+2:ℕ):ℝ) :=
      hM.le.trans (by exact_mod_cast (show M ≤ j+2 by omega))
    simpa using Real.log_le_log (Real.exp_pos _) hle
  have hP : P ⊆ Q := fun q hq => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hq).1
  by_cases hX : 3 ≤ X
  · have hjR : (2:ℝ) ≤ j := by exact_mod_cast hj2
    have ht : 1 ≤ (j:ℝ) * Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg j)]
    have hLXj : Real.log (X:ℝ) ≤ j := calc
      _ ≤ Real.log (Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))) :=
        Real.log_le_log (by positivity) (Nat.floor_le (by positivity))
      _ = ((j:ℝ)*Real.log 2)^(4/5:ℝ) := Real.log_exp _
      _ ≤ ((j:ℝ)*Real.log 2)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ ≤ j := by
        rw [Real.rpow_one]
        have hlog2u : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith
    have hlogsucc : Real.log ((X+1:ℕ):ℝ) ≤ ((j+2:ℕ):ℝ) := by
      have hx : (X:ℝ) ≤ Real.exp (j:ℝ) := by
        rw [← Real.exp_log (by positivity : 0 < (X:ℝ))]
        exact Real.exp_le_exp.mpr hLXj
      have he : (1:ℝ) ≤ Real.exp (j:ℝ) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (Nat.cast_nonneg j)
      have he2 : (2:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
      have hs : ((X+1:ℕ):ℝ) ≤ Real.exp (((j+2:ℕ):ℝ)) := by
        push_cast
        rw [Real.exp_add]
        nlinarith [mul_le_mul_of_nonneg_left he2 (Real.exp_pos (j:ℝ)).le]
      simpa using Real.log_le_log (by positivity) hs
    have hlogs : Real.log (Real.log ((X+1:ℕ):ℝ)) ≤ Real.log (j+2:ℕ) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < X+1 by omega))) hlogsucc
    have hrecip := hC (X+1) (by omega)
    calc
      _ ≤ ∑ q ∈ P, (3/2:ℝ)*(1/(q:ℝ)) := by
        apply Finset.sum_le_sum
        intro q _
        have hn : 0 ≤ (1:ℝ)/(q:ℝ)^2 := by positivity
        rw [show (2:ℝ)/(q:ℝ) = 2*(1/(q:ℝ)) by ring]
        linarith
      _ ≤ ∑ q ∈ Q, (3/2:ℝ)*(1/(q:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hP (fun q _ _ => by positivity)
      _ = (3/2:ℝ)*(∑ q ∈ Q, 1/(q:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        change (∑ q ∈ Q, (1:ℝ)/q) ≤ _ at hrecip
        linarith
  · have hempty : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hne := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hq).1
      obtain ⟨hlt, hp⟩ := Nat.mem_primesBelow.mp (hP hq)
      have := hp.two_le
      omega
    rw [hempty, Finset.sum_empty]
    positivity

private theorem sieve_factorial :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 10 * Real.log (j+2:ℕ) →
      let m := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
      s^(m+1) / ((m+1).factorial : ℝ) ≤ (j:ℝ)^(-(6/5:ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with j hj
  intro s hs hsmall
  dsimp only
  let L : ℝ := Real.log (j+2:ℕ)
  let k : ℕ := 2 * ⌈1000 * L⌉₊ + 1
  change s^k / (k.factorial : ℝ) ≤ (j:ℝ)^(-(6/5:ℝ))
  change s ≤ 10 * L at hsmall
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < j := by linarith
  have hj2 : (j : ℝ) ≤ ((j+2:ℕ):ℝ) := by
    exact_mod_cast (show j ≤ j + 2 by omega)
  have hlog : Real.log (j : ℝ) ≤ L := Real.log_le_log hjpos hj2
  have hL : 0 ≤ L := (Real.log_nonneg hjR).trans hlog
  have hceil : 1000 * L ≤ (⌈1000 * L⌉₊ : ℝ) := Nat.le_ceil _
  have hk : 2000 * L ≤ (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hprod : 1000 * L ≤ (k : ℝ) * Real.log 2 := calc
    _ ≤ (k : ℝ) * (1/2 : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hpow2 : (2 : ℝ)^k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  have hfac : s^k / (k.factorial : ℝ) ≤ Real.exp (2*s) / 2^k := by
    have h := Real.pow_div_factorial_le_exp (2*s) (show 0 ≤ 2*s by positivity) k
    rw [mul_pow] at h
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).2
    calc
      _ = 2^k * s^k / (k.factorial : ℝ) := by ring
      _ ≤ _ := h
  calc
    _ ≤ Real.exp (2*s) / 2^k := hfac
    _ = Real.exp (2*s - (k : ℝ) * Real.log 2) := by rw [hpow2, Real.exp_sub]
    _ ≤ Real.exp (Real.log (j : ℝ) * (-(6/5:ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := (Real.rpow_def_of_pos hjpos _).symm

open Filter
open scoped Topology

private theorem sieve_growth :
    ∀ᶠ j : ℕ in atTop,
      let x := ⌊Real.exp (((j : ℝ) * Real.log 2) ^ (4 / 5 : ℝ))⌋₊
      let m := 2 * ⌈1000 * Real.log ((j + 2 : ℕ) : ℝ)⌉₊
      ((m + 1 : ℕ) : ℝ) * (x : ℝ) ^ (3 * m) ≤
        (2 : ℝ) ^ j * (j : ℝ) ^ (-(6 / 5 : ℝ)) := by
  let c : ℝ := (Real.log 2) ^ (4 / 5 : ℝ)
  let C : ℝ := 6003 * (1 + 3 * c) + 6 / 5
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := Real.rpow_pos_of_pos log2 _
  have hlog : ∀ᶠ j : ℕ in atTop, Real.log (j : ℝ) ≤ (j : ℝ) ^ (1 / 10 : ℝ) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).def
      (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with j hj
    simp only [one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) _)] at hj
    exact (le_abs_self _).trans hj
  have hlarge : ∀ᶠ j : ℕ in atTop, C / Real.log 2 ≤ (j : ℝ) ^ (1 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog, hlarge] with j hj hlogj hlargej
  let t := ((j : ℝ) * Real.log 2) ^ (4 / 5 : ℝ)
  let x := ⌊Real.exp t⌋₊
  let m := 2 * ⌈1000 * Real.log ((j + 2 : ℕ) : ℝ)⌉₊
  change ((m + 1 : ℕ) : ℝ) * (x : ℝ) ^ (3 * m) ≤
    (2 : ℝ) ^ j * (j : ℝ) ^ (-(6 / 5 : ℝ))
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have jpos : (0 : ℝ) < j := by linarith
  have hthird : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hpow1 : 1 ≤ (j : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow j1 (by norm_num)
  have hpow2 : 1 ≤ (j : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow j1 (by norm_num)
  have hlogplus : Real.log ((j + 2 : ℕ) : ℝ) ≤ 3 * (j : ℝ) ^ (1 / 10 : ℝ) := by
    have hle : ((j + 2 : ℕ) : ℝ) ≤ 3 * j := by push_cast; linarith
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ)) hle
    rw [Real.log_mul (by norm_num) jpos.ne'] at hh
    linarith
  have hm : ((m + 1 : ℕ) : ℝ) ≤ 6003 * (j : ℝ) ^ (1 / 10 : ℝ) := by
    have h := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 1000 * Real.log ((j + 2 : ℕ) : ℝ) by
        positivity)
    dsimp [m]
    push_cast at h hlogplus
    push_cast
    linarith
  have ht : t = (j : ℝ) ^ (4 / 5 : ℝ) * c := Real.mul_rpow jpos.le log2.le
  have hx : (x : ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le
  have hxpos : (0 : ℝ) < x := by
    have hxone : 1 ≤ x := Nat.le_floor (by
      norm_num
      exact Real.rpow_nonneg (by positivity) _)
    exact_mod_cast (show 0 < x by omega)
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlogx : Real.log (x : ℝ) ≤ t := by
    simpa using Real.log_le_log hxpos hx
  have hlogm : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hmpos]
  have hm3 : ((3 * m : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have h1t : 1 + 3 * t ≤ (1 + 3 * c) * (j : ℝ) ^ (4 / 5 : ℝ) := by
    rw [ht]
    nlinarith only [hpow2]
  have hp90 : (j : ℝ) ^ (1 / 10 : ℝ) ≤ (j : ℝ) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le j1 (by norm_num)
  have hcombine : (j : ℝ) ^ (1 / 10 : ℝ) * (j : ℝ) ^ (4 / 5 : ℝ) =
      (j : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add jpos]; norm_num
  have hbudget : C * (j : ℝ) ^ (9 / 10 : ℝ) ≤ j * Real.log 2 := by
    have hC := (div_le_iff₀ log2).mp hlargej
    calc
      C * (j : ℝ) ^ (9 / 10 : ℝ) ≤
          ((j : ℝ) ^ (1 / 10 : ℝ) * Real.log 2) * (j : ℝ) ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = j * Real.log 2 := by
        rw [mul_right_comm, ← Real.rpow_add jpos]
        norm_num
  apply (Real.log_le_log_iff (mul_pos hmpos (pow_pos hxpos _)) (by positivity)).mp
  rw [Real.log_mul hmpos.ne' (pow_ne_zero _ hxpos.ne'), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow jpos]
  have ha := mul_le_mul_of_nonneg_left hlogx (show 0 ≤ ((3 * m : ℕ) : ℝ) by positivity)
  have hb := mul_le_mul_of_nonneg_right hm3 ht0
  have hab : Real.log ((m + 1 : ℕ) : ℝ) + ((3 * m : ℕ) : ℝ) * Real.log (x : ℝ)
      ≤ ((m + 1 : ℕ) : ℝ) * (1 + 3 * t) := by linarith [ha, hb]
  have hprod :=
    mul_le_mul hm h1t (by positivity : 0 ≤ 1 + 3 * t)
      (by positivity : 0 ≤ 6003 * (j : ℝ) ^ (1 / 10 : ℝ))
  have hscale : ((6003 : ℝ) * (j : ℝ) ^ (1 / 10 : ℝ)) *
      ((1 + 3 * c) * (j : ℝ) ^ (4 / 5 : ℝ)) =
      6003 * (1 + 3 * c) * (j : ℝ) ^ (9 / 10 : ℝ) := by
    rw [← hcombine]
    ring
  rw [hscale] at hprod
  dsimp [C] at hbudget
  linarith [hlogj.trans hp90]

private theorem sieve_cut_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      let x := ⌊Real.exp (((j : ℝ) * Real.log 2) ^ (4 / 5 : ℝ))⌋₊
      3 ≤ x ∧ (Real.log (x : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
        K * (j : ℝ) ^ (-(6 / 5 : ℝ)) := by
  let c : ℝ := (Real.log 2) ^ (4 / 5 : ℝ)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := Real.rpow_pos_of_pos log2 _
  refine ⟨(c / 2) ^ (-(3 / 2 : ℝ)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  have htop : Tendsto (fun j : ℕ => ((j : ℝ) * Real.log 2) ^ (4 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const log2)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htop.eventually_ge_atTop (max (2 * Real.log 2) (Real.log 6))] with j hj hlarge
  let t := ((j : ℝ) * Real.log 2) ^ (4 / 5 : ℝ)
  let x := ⌊Real.exp t⌋₊
  change 3 ≤ x ∧ (Real.log (x : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ _
  have htwo : 2 * Real.log 2 ≤ t := (le_max_left _ _).trans hlarge
  have hexp : (6 : ℝ) ≤ Real.exp t := by
    have hs : Real.log 6 ≤ t := (le_max_right _ _).trans hlarge
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 6)] using Real.exp_le_exp.mpr hs
  have hfloor : Real.exp t < (x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : 3 ≤ x := by
    have : (3 : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hhalf : Real.exp t / 2 ≤ (x : ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp t / 2) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  have ht : t = (j : ℝ) ^ (4 / 5 : ℝ) * c :=
    Real.mul_rpow (Nat.cast_nonneg _) log2.le
  have hlow : c / 2 * (j : ℝ) ^ (4 / 5 : ℝ) ≤ Real.log (x : ℝ) := by
    linarith [ht, hlog, htwo]
  refine ⟨hx, (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity : 0 ≤ c / 2) (by positivity : 0 ≤ (j : ℝ) ^ (4 / 5 : ℝ)),
    ← Real.rpow_mul (Nat.cast_nonneg j)]
  norm_num

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1.H2 := by
  classical
  intro H
  obtain ⟨C, hC, prod_bound⟩ := sieve_product H
  obtain ⟨K, hK, cut_bound⟩ := sieve_cut_lower
  refine ⟨C*K+2, by positivity, ?_⟩
  apply Filter.eventually_atTop.mp
  filter_upwards [cut_bound, sieve_growth, sieve_factorial, sieve_sum_bound] with j hcut herr hfac hmass
  intro E _ hE
  let x := ⌊Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))⌋₊
  let m := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let P := (((x+1).primesBelow.erase 2) \ E)
  let u (q : ℕ) : ℝ := (3/4:ℝ)*(2/(q:ℝ)-1/(q:ℝ)^2)
  let D := (j:ℝ)^(-(6/5:ℝ))
  change (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) + (∑ q ∈ P, u q)^(m+1) / ((m+1).factorial:ℝ)) +
    ((m+1:ℕ):ℝ) * (x:ℝ)^(3*m) ≤ (2:ℝ)^j * ((C*K+2)*D)
  have hpos : 0 ≤ ∑ q ∈ P, u q := by
    apply Finset.sum_nonneg
    intro q hq
    have hp := Nat.prime_of_mem_primesBelow (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
    have hq0 : (0:ℝ) < q := by linarith
    dsimp [u]
    apply mul_nonneg (by norm_num)
    field_simp
    linarith
  have hp : ∏ q ∈ P, (1-u q) ≤ C * (K * D) :=
    (prod_bound x hcut.1 E hE).trans (mul_le_mul_of_nonneg_left hcut.2 hC.le)
  have hf := hfac (∑ q ∈ P, u q) hpos (hmass E)
  have hg := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp hf)
    (by positivity : (0:ℝ) ≤ 2^j)) herr
  calc
    _ ≤ (2:ℝ)^j * (C*(K*D) + D) + (2:ℝ)^j * D := hg
    _ = _ := by ring
