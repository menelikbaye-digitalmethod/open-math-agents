import OMAStatements.S_oeis_a227598

-- Credit: @minimumnz
/-!
The exact Weyl coefficient and a comparison of two explicit compact integrals
separate the combinatorial identification from the local limit calculation.
The rectangular factorial asymptotic, its transfer, and the numerical
prefactor are proved below. The desk notes give proofs of both hypotheses.
-/
namespace OMA.R_oeis_a227598_R1

open OMA.S_oeis_a227598 Filter Finset MeasureTheory
open scoped Topology
/-- Paired rectangular Weyl integrals for sorted paths and standard tableaux. -/
def H1 : Prop :=
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 7^7 * 8^(7*(n-1)) * I n true ∧
    (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
      ∏ j ∈ range 7, ((n+j).factorial:ℝ)) = 7^(7*n) * I n false

/-- Gaussian comparison for the two explicit trigonometric integrals. -/
def H2 : Prop :=
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (63/64:ℝ))^48))

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227598.main := by
  classical
  intro count gaussian
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    Real.sqrt k * (∏ j ∈ range k, (j.factorial:ℝ)) / (Real.sqrt (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [Nat.factorial_ne_zero]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [Nat.add_sub_cancel] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (Real.sqrt n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (Real.sqrt (2*Real.pi) / Real.sqrt (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/Real.exp 1 = (k:ℝ)*((n:ℝ)/Real.exp 1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/Real.exp 1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n k]
    have hex : (Real.sqrt n)^((d+1)^2-1) = (Real.sqrt n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, Real.sq_sqrt hnP.le, ← Finset.prod_pow_eq_pow_sum]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (Real.sqrt n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,Real.sqrt_mul hkP.le,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow,div_pow]
    have he : (Real.sqrt n)^k = (Real.sqrt n)^d * Real.sqrt n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  have hexact : ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 7^7 * 8^(7*(n-1)) * I n true ∧
    (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
      ∏ j ∈ range 7, ((n+j).factorial:ℝ)) = 7^(7*n) * I n false := count
  have hg : Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (63/64:ℝ))^48)) := gaussian
  let C : ℝ := (7/8:ℝ)^7 * (U 7 * (1 / (Real.sqrt (63/64:ℝ))^48))
  have hU : U 7 = Real.sqrt 7 * 24883200 / (Real.sqrt (2*Real.pi))^6 := by
    norm_num [U, Finset.prod_range_succ, Nat.factorial]
  have hC : 0 < C := by dsimp only [C]; rw [hU]; positivity
  have hr : Tendsto (fun n : ℕ => hook 7 n * (Real.sqrt n)^48 / (7:ℝ)^(7*n))
      atTop (𝓝 (U 7)) := by
    have t := scaled_hook 6
    rw [show ((6:ℕ):ℝ)+1=7 by norm_num] at t
    exact t
  have comb := (hr.mul hg).const_mul ((7/8:ℝ)^7)
  have norm : Tendsto (fun n : ℕ => (a n:ℝ) * (Real.sqrt n)^48 / (8:ℝ)^(7*n))
      atTop (𝓝 C) := by
    apply comb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ha, hh⟩ := hexact n hn
    change hook 7 n = _ at hh
    have pos : 0 < hook 7 n := by dsimp [hook]; positivity
    have hi : I n false ≠ 0 := by
      intro h
      rw [hh,h,mul_zero] at pos
      exact (lt_irrefl _ pos)
    have hpow : (8:ℝ)^(7*n) = 8^(7*(n-1))*8^7 := by
      rw [← pow_add]
      congr 1
      omega
    try dsimp only
    rw [ha, hh, hpow]
    field_simp [hi]
    <;> ring
  have rootpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (Real.sqrt x ^ q)^2 = x^q := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hx]
  have hp : (Real.sqrt Real.pi)^2=Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hconst : C = (25*Real.sqrt 7*8^44/(7^17*3^43)) / (Real.sqrt Real.pi)^6 := by
    dsimp only [C]
    rw [hU, Real.sqrt_mul (by norm_num : (0:ℝ)≤2), mul_pow]
    have small : (7/8:ℝ)^7 * (Real.sqrt 7 * 24883200 / (Real.sqrt 2)^6 * (1 / (Real.sqrt (63/64:ℝ))^48))
        = 25*Real.sqrt 7*8^44/(7^17*3^43) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, div_pow, one_pow, rootpow 2 (by norm_num) 6, rootpow (63/64:ℝ) (by norm_num) 48,
        Real.sq_sqrt (by norm_num : (0:ℝ)≤7), Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
      norm_num
    linear_combination (norm := field_simp <;> ring) (1 / (Real.sqrt Real.pi)^6) * small
  have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(Real.sqrt x)^q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have target (n : ℕ) : 25 * Real.sqrt 7 * (8 : ℝ) ^ (7 * n + 44) /
        ((7 : ℝ) ^ 17 * (3 : ℝ) ^ 43 * Real.pi ^ 3 * (n : ℝ) ^ 24) =
      C * (8:ℝ)^(7*n) / (Real.sqrt n)^48 := by
    rw [hconst, pow_add]
    have hn48 : (Real.sqrt (n:ℝ))^48=(n:ℝ)^24 := by
      rw [show 48=2*24 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpi6 : (Real.sqrt Real.pi)^6=Real.pi^3 := by
      rw [show 6=2*3 by decide,pow_mul,hp]
    rw [hn48,hpi6]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := norm.div_const C
  rw [div_self hC.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (C*(8:ℝ)^(7*n)/(Real.sqrt n)^48) := by
      try dsimp only
      field_simp [hC.ne']
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n).symm

end OMA.R_oeis_a227598_R1
