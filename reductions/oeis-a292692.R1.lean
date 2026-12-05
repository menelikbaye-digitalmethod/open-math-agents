import OMAStatements.S_oeis_a292692
-- Credit: @minimumnz
/-!
The coefficient h counts the second matching with a default cycle color
and n nonempty distinguished colors. C is the probability that adjoining
an independent uniform first matching makes the whole object connected.
The accompanying proof establishes both hypotheses, by suppression of
degree-two vertices and a span-one lattice local central limit theorem.
-/
namespace OMA.R_oeis_a292692_R1
open OMA.S_oeis_a292692 Filter
open scoped Topology

/-- The connected matching-pair interpretation and its connectivity limit. -/
def H1 : Prop :=
  let S : PowerSeries ℚ := PowerSeries.mk (fun j => (j.centralBinom : ℚ)/(2:ℚ)^j)
  let h (n : ℕ) : ℝ := ((PowerSeries.coeff (2*n) (S*(S-1)^n) : ℚ) : ℝ)
  let r : ℝ := (23-Real.sqrt 17)/64
  ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 (Real.sqrt (2*r))) ∧ ∀ n : ℕ, 0<n →
    (a n : ℝ) = C n * (4*(n:ℝ)) * ((2*n).centralBinom:ℝ)/4^(2*n) *
      (n.centralBinom:ℝ) * (n.factorial:ℝ) * h n

/-- Local central limit estimate for the unrestricted colored matching. -/
def H2 : Prop :=
  let S : PowerSeries ℚ := PowerSeries.mk (fun j => (j.centralBinom : ℚ)/(2:ℚ)^j)
  let h (n : ℕ) : ℝ := ((PowerSeries.coeff (2*n) (S*(S-1)^n) : ℚ) : ℝ)
  let s : ℝ := (Real.sqrt 17-1)/2
  let r : ℝ := (23-Real.sqrt 17)/64
  let v := r*s^3*(2*s+1)/2
  Tendsto (fun n : ℕ => h n * Real.sqrt n / ((s-1)/r^2)^n)
    atTop (𝓝 (s/Real.sqrt (2*Real.pi*v)))

theorem central_limit :
    Tendsto (fun n:ℕ => (n.centralBinom:ℝ)*Real.sqrt n/4^n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by decide : 0<2)
  have hl := (hs.comp twice).div (hs.pow 2) (by positivity)
  rw [show Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1/Real.sqrt Real.pi by
    have h : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have sp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 np
  have cn : n.centralBinom*n.factorial*n.factorial=(2*n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose,show 2*n-n=n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega))
  have cr : (n.centralBinom:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((2*n).factorial:ℝ) := by exact_mod_cast cn
  change Stirling.stirlingSeq (2*n)/(Stirling.stirlingSeq n)^2=_
  simp only [Stirling.stirlingSeq,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2*(2*(n:ℝ))=4*(n:ℝ) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show Real.sqrt 4=2 by norm_num,show 2*(n:ℝ)/Real.exp 1=2*((n:ℝ)/Real.exp 1) by ring,
    mul_pow,show (2:ℝ)^(2*n)=4^n by rw [pow_mul]; norm_num,
    show ((n:ℝ)/Real.exp 1)^(2*n)=(((n:ℝ)/Real.exp 1)^n)^2 by rw [←pow_mul]; congr 1; omega,
    ←cr]
  have hp : 0<(n:ℝ)/Real.exp 1 := by positivity
  have sf := Real.sq_sqrt np.le
  have sf2 := Real.sq_sqrt (show (0:ℝ)≤2*n by positivity)
  field_simp [sp.ne',Nat.factorial_ne_zero,ne_of_gt hp]
  <;> ring_nf at *
  <;> first | assumption | grind

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292692.main := by
  let S : PowerSeries ℚ := PowerSeries.mk (fun j => (j.centralBinom : ℚ)/(2:ℚ)^j)
  let h (n : ℕ) : ℝ := ((PowerSeries.coeff (2*n) (S*(S-1)^n) : ℚ) : ℝ)
  let s : ℝ := (Real.sqrt 17-1)/2
  let r : ℝ := (23-Real.sqrt 17)/64
  let v := r*s^3*(2*s+1)/2
  intro first saddle
  obtain ⟨C,hC,exactCount⟩ := first
  change Tendsto C atTop (𝓝 (Real.sqrt (2*r))) at hC
  change ∀ n : ℕ, 0<n → (a n : ℝ) = C n*(4*(n:ℝ))*((2*n).centralBinom:ℝ)/4^(2*n)*
    (n.centralBinom:ℝ)*(n.factorial:ℝ)*h n at exactCount
  change Tendsto (fun n : ℕ => h n*Real.sqrt n/((s-1)/r^2)^n) atTop
    (𝓝 (s/Real.sqrt (2*Real.pi*v))) at saddle
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤17)
  have hlow : 4 < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hhigh : Real.sqrt 17 < 5 := by nlinarith [Real.sqrt_nonneg 17]
  have ss : 0<s-1 := by dsimp [s]; linarith
  have sp : 0<s := by linarith
  have rp : 0<r := by dsimp [r]; linarith
  have vp : 0<v := by dsimp [v]; positivity
  have base : (51*Real.sqrt 17-107)/4 = 4*((s-1)/r^2) := by
    field_simp [ne_of_gt rp]
    dsimp [s,r]
    linear_combination (norm := ring_nf) ((51*Real.sqrt 17-2453)/4096)*sq
  let c := Real.sqrt (2*r) * (1/Real.sqrt Real.pi) * (1/Real.sqrt Real.pi) *
    (s/Real.sqrt (2*Real.pi*v)) * (4/Real.sqrt 2)
  have cp : 0<c := by dsimp [c]; positivity
  refine ⟨c,cp,?_⟩
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by decide : 0<2)
  have prod := ((((hC.mul (central_limit.comp twice)).mul central_limit).mul saddle).mul_const
    (4/Real.sqrt 2)).div_const c
  change Tendsto _ atTop (𝓝 (c/c)) at prod
  rw [div_self cp.ne'] at prod
  apply prod.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have sn : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 np
  have sf := Real.sq_sqrt np.le
  change C n * (((2*n).centralBinom:ℝ)*Real.sqrt (2*n:ℕ)/4^(2*n)) *
    ((n.centralBinom:ℝ)*Real.sqrt n/4^n) * (h n*Real.sqrt n/((s-1)/r^2)^n) *
    (4/Real.sqrt 2)/c = _
  rw [exactCount n hn,base,mul_pow]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have fp : (n.factorial:ℝ) ≠ 0 := by positivity
  have bp : 0<(s-1)/r^2 := by positivity
  field_simp [ne_of_gt bp,cp.ne',sn.ne',fp]
  <;> simp only [sf]
  <;> ring

end OMA.R_oeis_a292692_R1
