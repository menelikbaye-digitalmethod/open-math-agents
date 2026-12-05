import OMAReductions.R_oeis_a399308_R1

/-!
# A lower bound for a third Lucas–Collatz cycle
The ratios of a contraction at height at least a billion lie between two
explicit rationals. Two integer power comparisons and a pair of Farey
neighbors force a closed orbit to have at least 133613 elementary moves.
Credit @Oceanswave
-/

namespace LucasFarey
open Real
open scoped goldenRatio

private theorem ratio_low : (2:ℝ)^47323 < ((388655:ℝ)/240202)^68165 := by
  rw [div_pow,lt_div_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : 2^47323 * 240202^68165 < (388655:ℕ)^68165)

private theorem ratio_high : ((103682:ℝ)/64079)^10698 < (2:ℝ)^7427 := by
  rw [div_pow,div_lt_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (103682:ℕ)^10698 < 2^7427 * 64079^10698)

private theorem ratio_round {x y : ℕ} (hy : 10^9≤y)
    (step : ⌊φ*(y:ℝ)+1/√5⌋₊=x) :
    (388655/240202:ℝ)*y≤x ∧ (x:ℝ)≤(103682/64079:ℝ)*y := by
  have sy : (1000000000:ℝ)≤y := by exact_mod_cast hy
  have sp := Real.sqrt_nonneg 5
  have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have lo : (2236067977499789/10^15:ℝ)≤√5 := by
    nlinarith [sq_nonneg (√5-(2236067977499789/10^15:ℝ))]
  have hi : √5≤(2236067977499790/10^15:ℝ) := by
    nlinarith [sq_nonneg (√5-(2236067977499790/10^15:ℝ))]
  have off : (1:ℝ)/√5=√5/5 := by
    apply (div_eq_iff (by positivity)).mpr;nlinarith
  have b := (Nat.floor_eq_iff (show 0≤φ*(y:ℝ)+1/√5 by unfold Real.goldenRatio;positivity)).mp step
  rw [off] at b
  unfold Real.goldenRatio at b
  constructor
  · have f : (388655/240202:ℝ)+((1-(2236067977499789/10^15)/5)/10^9) ≤
        (1+(2236067977499789/10^15))/2 := by norm_num
    have g := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg y : (0:ℝ)≤y)
    nlinarith [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg y : (0:ℝ)≤y),b.2]
  · have f : (1+(2236067977499790/10^15))/2+((2236067977499790/10^15)/5)/10^9 ≤
        (103682/64079:ℝ) := by norm_num
    have g := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg y : (0:ℝ)≤y)
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg y : (0:ℝ)≤y),b.1]

/-- Every nonempty return of the scaled Lucas–Collatz map whose vertices are all
at least a billion takes at least 133613 elementary moves. -/
theorem tall_cycle {n : ℕ} (orbit : ℕ → ℕ) (positive : 0<n)
    (back : orbit n=orbit 0) (large : ∀ i≤n,10^9≤orbit i)
    (steps : ∀ i<n, orbit (i+1)=2*orbit i ∨ ⌊φ*(orbit (i+1):ℝ)+1/√5⌋₊=orbit i) :
    133613≤n := by
  let L : ℝ := 388655/240202
  let H : ℝ := 103682/64079
  have lp : 0<L := by norm_num [L]
  have hp : 0<H := by norm_num [H]
  have paths (i : ℕ) (hi : i≤n) : ∃ d b : ℕ,d+b=i ∧
      L^d*orbit i≤(2:ℝ)^b*orbit 0 ∧ (2:ℝ)^b*orbit 0≤H^d*orbit i := by
    induction i with
    | zero => exact ⟨0,0,rfl,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨d,b,eq,low,high⟩ := ih (by omega)
      rcases steps i (by omega) with times|cut
      · refine ⟨d,b+1,by omega,?_⟩
        rw [times,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
        constructor <;> linarith
      · obtain ⟨l,r⟩ := ratio_round (large _ hi) cut
        change L*orbit (i+1)≤orbit i at l
        change (orbit i:ℝ)≤H*orbit (i+1) at r
        refine ⟨d+1,b,by omega,?_⟩
        rw [pow_succ,pow_succ]
        constructor
        · linarith [mul_le_mul_of_nonneg_left l (pow_nonneg lp.le d)]
        · linarith [mul_le_mul_of_nonneg_left r (pow_nonneg hp.le d)]
  obtain ⟨d,b,total,low,high⟩ := paths n le_rfl
  rw [back] at low high
  have a0 : (0:ℝ)<orbit 0 := by exact_mod_cast (show 0<orbit 0 by have := large 0 (Nat.zero_le _);omega)
  have low := (mul_le_mul_iff_left₀ a0).mp low
  have high := (mul_le_mul_iff_left₀ a0).mp high
  have dp : d≠0 := by
    rintro rfl
    have t := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : b≠0)
    simp at high
    linarith
  have lq : 47323*d < 68165*b := by
    have l := pow_lt_pow_left₀ ratio_low (by positivity : 0≤(2:ℝ)^47323) dp
    have r := pow_le_pow_left₀ (pow_nonneg lp.le d) low 68165
    change ((2:ℝ)^47323)^d < (L^68165)^d at l
    rw [←pow_mul,←pow_mul] at l r
    rw [Nat.mul_comm 68165 d] at l
    by_contra! bad
    have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show b*68165≤47323*d by omega)
    linarith
  have uq : 10698*b < 7427*d := by
    have r := pow_lt_pow_left₀ ratio_high (by positivity : 0≤H^10698) dp
    have l := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^b) high 10698
    change (H^10698)^d < ((2:ℝ)^7427)^d at r
    rw [←pow_mul,←pow_mul] at l r
    rw [Nat.mul_comm 10698 d] at r
    by_contra! bad
    have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 7427*d≤b*10698 by omega)
    linarith
  -- 7427·68165 − 47323·10698 = 1. Each positive cross product contributes
  -- at least one copy of the corresponding denominator and numerator.
  omega

end LucasFarey

theorem OMA.solution : OMA.R_oeis_a399308_R1.H3 := by
  intro orbit n pos back large steps
  exact LucasFarey.tall_cycle orbit pos back large steps
