import OMAStatements.S_oeis_a062964

/-!
# Rational intervals for the Bailey–Crandall hexadecimal digits

After the first step the rational correction is positive and at most one.
Normalizing the recurrence gives nested intervals of width 16/(15·16^n).
The BBP limit identifies their common point. A finite rational certificate
that an upper endpoint lies below the next digit boundary then suffices.
-/

namespace OMA.R_oeis_a062964_R1
open OMA.S_oeis_a062964 Filter Topology

def H1 : Prop := Tendsto (fun n : ℕ => 16 * (x n : ℝ) / 16^n) atTop (𝓝 Real.pi)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n ≤ k ∧
  16 * (x k + 1/15) / 16^k < ((⌊16*x n⌋ : ℚ) + 1) / 16^n

lemma correction_bounds (z : ℚ) (hz : 0 ≤ z) :
    let u := 120*(z+2)^2 - 89*(z+2) + 16
    let v := 512*(z+2)^4 - 1024*(z+2)^3 + 712*(z+2)^2 - 206*(z+2) + 21
    0 ≤ u/v ∧ u/v ≤ 1 := by
  dsimp only
  have hv : 0 < 512*(z+2)^4 - 1024*(z+2)^3 + 712*(z+2)^2 - 206*(z+2) + 21 := by
    ring_nf
    positivity
  constructor
  · apply div_nonneg _ hv.le
    ring_nf
    positivity
  · apply (div_le_one hv).2
    apply sub_nonneg.mp
    ring_nf
    positivity

lemma increment_bounds (n : ℕ) (hn : 1 ≤ n) :
    16 * x n ≤ x (n+1) ∧ x (n+1) ≤ 16 * x n + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨hl,hu⟩ := correction_bounds k (Nat.cast_nonneg k)
  have e : x (k+1+1) = 16 * x (k+1) +
      (120*((k : ℚ)+2)^2 - 89*(k+2) + 16) /
      (512*((k : ℚ)+2)^4 - 1024*(k+2)^3 + 712*(k+2)^2 - 206*(k+2) + 21) := by
    conv_lhs => rw [x]
    rw [show ((k+1 : ℕ) : ℚ)+1 = k+2 by push_cast; ring]
  rw [e]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

lemma encloses_limit (lim : H1) (n : ℕ) (hn : 1 ≤ n) :
    16*(x n : ℝ)/16^n ≤ Real.pi ∧ Real.pi ≤ 16*((x n : ℝ)+1/15)/16^n := by
  let L (k : ℕ) : ℝ := 16*(x k : ℝ)/16^k
  let U (k : ℕ) : ℝ := 16*((x k : ℝ)+1/15)/16^k
  have adjacent (k : ℕ) (hk : 1 ≤ k) : L k ≤ L (k+1) ∧ U (k+1) ≤ U k := by
    obtain ⟨hl,hu⟩ := increment_bounds k hk
    have hl' : 16*(x k : ℝ) ≤ (x (k+1) : ℝ) := by exact_mod_cast hl
    have hu' : (x (k+1) : ℝ) ≤ 16*(x k : ℝ)+1 := by exact_mod_cast hu
    dsimp only [L,U]
    rw [pow_succ, mul_comm ((16:ℝ)^k) 16, ← div_div]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hl']
    · rw [← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hu']
  have increasing : MonotoneOn L (Set.Ici 1) := monotoneOn_nat_Ici_of_le_succ
    (fun k hk => (adjacent k hk).1)
  have decreasing : AntitoneOn U (Set.Ici 1) := antitoneOn_nat_Ici_of_succ_le
    (fun k hk => (adjacent k hk).2)
  change L n ≤ Real.pi ∧ Real.pi ≤ U n
  change Tendsto L atTop (𝓝 Real.pi) at lim
  constructor
  · exact ge_of_tendsto lim (eventually_atTop.2 ⟨n, fun m hm => increasing hn (hn.trans hm) hm⟩)
  · apply le_of_tendsto lim
    refine eventually_atTop.2 ⟨n, fun m hm => le_trans ?_ (decreasing hn (hn.trans hm) hm)⟩
    dsimp [L,U]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

lemma floor_digit (y : ℚ) : ⌊16*Int.fract y⌋ = ⌊16*y⌋ % 16 := by
  have lo : 0 ≤ ⌊16*Int.fract y⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by decide) (Int.fract_nonneg y))
  have hi : ⌊16*Int.fract y⌋ < 16 := by
    apply Int.floor_lt.mpr
    norm_num
    linarith [Int.fract_lt_one y]
  have e : 16*Int.fract y = 16*y - ((16*⌊y⌋ : ℤ) : ℚ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_ofNat]
    ring
  have ef : ⌊16*Int.fract y⌋ = ⌊16*y⌋ - 16*⌊y⌋ := by rw [e, Int.floor_sub_intCast]
  omega

lemma cast_boundary (n k : ℕ) :
    (16*(x k+1/15)/16^k < ((⌊16*x n⌋ : ℚ)+1)/16^n) ↔
    (16*((x k : ℝ)+1/15)/16^k < ((⌊16*x n⌋ : ℝ)+1)/16^n) := by
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

lemma certificate_iff (limit : H1) (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, n ≤ k ∧ 16*(x k+1/15)/16^k < ((⌊16*x n⌋ : ℚ)+1)/16^n) ↔
    ⌊Real.pi * 16^n⌋ = ⌊16*x n⌋ := by
  constructor
  · rintro ⟨k,hk,upper⟩
    have lo := (encloses_limit limit n hn).1
    have hi := (encloses_limit limit k (hn.trans hk)).2
    have fl : (⌊16*x n⌋ : ℝ) ≤ 16*(x n : ℝ) := by exact_mod_cast Int.floor_le (16*x n)
    apply Int.floor_eq_iff.mpr
    exact ⟨fl.trans ((div_le_iff₀ (by positivity)).mp lo),
      (lt_div_iff₀ (by positivity)).mp (lt_of_le_of_lt hi ((cast_boundary n k).mp upper))⟩
  · intro eq
    have decay := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<16)).const_div_atTop
      (16/15 : ℝ)
    have upper_limit : Tendsto (fun k : ℕ => 16*((x k : ℝ)+1/15)/16^k) atTop (𝓝 Real.pi) := by
      change Tendsto (fun k : ℕ => 16*(x k : ℝ)/16^k) atTop (𝓝 Real.pi) at limit
      convert limit.add decay using 1
      · funext k
        ring
      · simp
    have hlt : Real.pi < ((⌊16*x n⌋ : ℝ)+1)/16^n := by
      apply (lt_div_iff₀ (by positivity)).mpr
      rw [← eq]
      exact Int.lt_floor_add_one _
    obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop n).and (upper_limit.eventually_lt_const hlt)).exists
    exact ⟨k,hk,(cast_boundary n k).mpr h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062964.main := by
  intro limit cert n hn
  have eq := (certificate_iff limit n hn).mp (cert n hn)
  simpa only [a, Nat.add_sub_cancel, eq] using floor_digit (x n)

end OMA.R_oeis_a062964_R1
