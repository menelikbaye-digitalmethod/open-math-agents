import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Direct proof of the odd-`t` quotient-four exclusion. With X = m*c+1 = 2*m*t^2-m+1 one has
m^2*(a-1) = X + Y, Y = 4*m*t-(m-1)^2, so X ∣ Y^2; since (m-1)*Z = 8*m*X - Y^2 with
Z = 8*m*(m-1)*t - 8*m - (m-1)^3 and gcd(X, m-1)-free bookkeeping gives X*w = (m-1)*Z with
w ≡ -1 (mod m), forcing t < 4*(m-1); then X ≤ (a-1)^2 forces m ≤ 37, and the remaining
finite range (m < 38, t < 148) is checked by kernel `decide`. Only the hypotheses
a < c, 21 ≤ m, 3 ≤ a, 5 ≤ c, the two square equations and the divisibility are used. -/

namespace OMA.CrystalQ4Odd

def chk (m t : ℕ) : Bool :=
  !(decide (21 ≤ m) && decide ((2*t^2+4*t+1) % m = 0) && decide (3*m ≤ 2*t^2+4*t+1) &&
    decide (((2*t^2+4*t+1)/m - 1)^2 % (2*m*t^2 - m + 1) = 0))

lemma fin_all : (List.range 38).all (fun m => (List.range 148).all (fun t => chk m t)) = true := by
  decide +kernel

lemma fin_check (m t : ℕ) (hm38 : m < 38) (ht : t < 148) (hm : 21 ≤ m)
    (hd : m ∣ 2*t^2+4*t+1) (h3 : 3*m ≤ 2*t^2+4*t+1)
    (hX : (2*m*t^2 - m + 1) ∣ ((2*t^2+4*t+1)/m - 1)^2) : False := by
  have h := fin_all
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range.mpr hm38)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_range.mpr ht)
  simp only [chk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact h2 hm
  · exact h2 (Nat.mod_eq_zero_of_dvd hd)
  · exact h2 h3
  · exact h2 (Nat.mod_eq_zero_of_dvd hX)

set_option maxHeartbeats 1600000 in
/-- Integer core: the divisibility forces `T < 4(M-1)` and `M ≤ 37`. -/
theorem core_int (M T A C : ℤ) (hM21 : 21 ≤ M) (hT2 : 2 ≤ T) (hA3 : 3 ≤ A) (hAC : A + 1 ≤ C)
    (hC : C = 2*T^2 - 1) (hMA : M*A = 2*T^2 + 4*T + 1)
    (hdiv : (M*C + 1) ∣ (A-1)^2) : T < 4*(M-1) ∧ M ≤ 37 := by
  have hM0 : (0:ℤ) ≤ M := by linarith
  have hT0 : (0:ℤ) ≤ T := by linarith
  have hXeq : M*C + 1 = 2*M*T^2 - M + 1 := by rw [hC]; ring
  rw [hXeq] at hdiv
  have hXpos : 0 < 2*M*T^2 - M + 1 := by nlinarith [mul_nonneg hM0 (sq_nonneg T)]
  have hY : M^2*(A-1) = (2*M*T^2 - M + 1) + (4*M*T - (M-1)^2) := by
    linear_combination M * hMA
  have hdY : (2*M*T^2 - M + 1) ∣ (4*M*T - (M-1)^2)^2 := by
    have h1 : (4*M*T - (M-1)^2)^2 = M^4*(A-1)^2
        - (2*M*T^2 - M + 1)*(2*M^2*(A-1) - (2*M*T^2 - M + 1)) := by
      have : 4*M*T - (M-1)^2 = M^2*(A-1) - (2*M*T^2 - M + 1) := by linarith
      rw [this]; ring
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
  have hYZ : (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3)
      = 8*M*(2*M*T^2 - M + 1) - (4*M*T - (M-1)^2)^2 := by ring
  have hdZ : (2*M*T^2 - M + 1) ∣ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
    rw [hYZ]; exact dvd_sub (dvd_mul_left _ _) hdY
  obtain ⟨w, hw⟩ := hdZ
  have hw1 : w + 1 = M * ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) := by
    linear_combination (-1 : ℤ) * hw
  have hTlt : T < 4*(M-1) := by
    by_contra hcon
    have hcon' : 4*(M-1) ≤ T := not_lt.mp hcon
    have hM1pos : (0:ℤ) < M - 1 := by linarith
    rcases le_or_gt 1 ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) with h1 | h0
    · have hwge : M - 1 ≤ w := by
        have := mul_le_mul_of_nonneg_left h1 hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*(M-1) ≤ (2*M*T^2 - M + 1)*w :=
        mul_le_mul_of_nonneg_left hwge hXpos.le
      have h3 : (M-1)*(2*M*T^2 - M + 1) ≤ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
        rw [hw]; linarith
      have hZX := le_of_mul_le_mul_left h3 hM1pos
      have h4 := mul_nonneg (mul_nonneg hM0 hT0) (sub_nonneg.2 hcon')
      have h5 : (0:ℤ) < (M-1)^3 := by positivity
      nlinarith [h4, h5]
    · have hwle : w ≤ -1 := by
        have h0' : (M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w ≤ 0 := by linarith
        have := mul_le_mul_of_nonneg_left h0' hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*w ≤ (2*M*T^2 - M + 1)*(-1) :=
        mul_le_mul_of_nonneg_left hwle hXpos.le
      have hZneg : 8*M*(M-1)*T - 8*M - (M-1)^3 < 0 := by
        by_contra hz
        have hz' : 0 ≤ 8*M*(M-1)*T - 8*M - (M-1)^3 := not_lt.mp hz
        have := mul_nonneg hM1pos.le hz'
        linarith
      have h4 := mul_nonneg (mul_nonneg hM0 hM1pos.le) (sub_nonneg.2 hcon')
      have h400 : (400:ℤ) ≤ (M-1)^2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h400 (by linarith : (0:ℤ) ≤ 31*M+1)
      nlinarith [h4, h5]
  refine ⟨hTlt, ?_⟩
  by_contra hcon
  have hM38 : 38 ≤ M := by omega
  have hA1 : 0 < A - 1 := by linarith
  have hXle : 2*M*T^2 - M + 1 ≤ (A-1)^2 := Int.le_of_dvd (by positivity) hdiv
  have hN : M*(A-1) = 2*T^2+4*T+1-M := by linear_combination hMA
  have hNpos : 0 < 2*T^2+4*T+1-M := by rw [← hN]; exact mul_pos (by linarith) hA1
  have h1 : M^2 * (2*M*T^2 - M + 1) ≤ (2*T^2+4*T+1-M)^2 := by
    rw [← hN, mul_pow]
    exact mul_le_mul_of_nonneg_left hXle (sq_nonneg M)
  have h2 : (2*T^2+4*T+1-M)^2 ≤ (2*T*(T+2))^2 := by
    apply pow_le_pow_left₀ hNpos.le; nlinarith
  have h3 : (T+2)^2 ≤ (4*M-3)^2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hT2pos : 0 < T^2 := by positivity
  have h3' : (2*T*(T+2))^2 ≤ 4*T^2*(4*M-3)^2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℤ) ≤ 4*T^2)
    nlinarith [this]
  have h4 : M^3*(2*T^2-1) ≤ M^2 * (2*M*T^2 - M + 1) := by
    have h4e : M^2 * (2*M*T^2 - M + 1) - M^3*(2*T^2-1) = M^2 := by ring
    linarith [sq_nonneg M]
  have h5 : 7*T^2 ≤ 4*(2*T^2 - 1) := by nlinarith
  have hM3 : (0:ℤ) < M^3 := by positivity
  have h7 : 7*M^3*T^2 ≤ 4*(M^3*(2*T^2-1)) := by
    have := mul_le_mul_of_nonneg_left h5 hM3.le
    nlinarith [this]
  have key : 7*M^3*T^2 ≤ 16*T^2*(4*M-3)^2 := by linarith
  have h6 : 16*(4*M-3)^2 < 7*M^3 := by nlinarith [mul_le_mul_of_nonneg_right hM38 (sq_nonneg M)]
  have := mul_pos (sub_pos.2 h6) hT2pos
  nlinarith [this]

/-- Core: no solutions of the divisibility system. -/
theorem core (a c m t : ℕ) (hac : a < c) (hm : 21 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hct : c+1 = 2*t^2) (hmat : m*a+1 = 2*(t+1)^2)
    (hdiv : ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2) : False := by
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    interval_cases t <;> omega
  have hC : (c : ℤ) = 2*(t:ℤ)^2 - 1 := by
    have : ((c+1 : ℕ) : ℤ) = ((2*t^2 : ℕ) : ℤ) := by rw [hct]
    push_cast at this; linarith
  have hMA : (m : ℤ)*(a : ℤ) = 2*(t:ℤ)^2 + 4*(t:ℤ) + 1 := by
    have : ((m*a+1 : ℕ) : ℤ) = ((2*(t+1)^2 : ℕ) : ℤ) := by rw [hmat]
    push_cast at this; linarith
  obtain ⟨hT, hM⟩ := core_int (m:ℤ) (t:ℤ) (a:ℤ) (c:ℤ) (by exact_mod_cast hm)
    (by exact_mod_cast ht2) (by exact_mod_cast ha) (by exact_mod_cast hac) hC hMA hdiv
  have hm38 : m < 38 := by omega
  have ht148 : t < 148 := by omega
  have hnat : m * a = 2*t^2+4*t+1 := by nlinarith
  have hdvd : m ∣ 2*t^2+4*t+1 := ⟨a, hnat.symm⟩
  have hadiv : (2*t^2+4*t+1)/m = a := by rw [← hnat]; exact Nat.mul_div_cancel_left a (by omega)
  have h3m : 3*m ≤ 2*t^2+4*t+1 := by rw [← hnat]; nlinarith
  apply fin_check m t hm38 ht148 hm hdvd h3m
  rw [hadiv]
  have hle : m ≤ 2*m*t^2 := by nlinarith [Nat.pos_of_ne_zero (by omega : t ≠ 0)]
  have hcast : ((2*m*t^2 - m + 1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ) + 1 := by
    rw [hC]; push_cast [Nat.cast_sub hle]; ring
  have hcast2 : (((a-1)^2 : ℕ) : ℤ) = ((a:ℤ)-1)^2 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
  exact Int.natCast_dvd_natCast.mp (by rw [hcast, hcast2]; exact hdiv)

end OMA.CrystalQ4Odd

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a c m p t hac hm _ _ _ ha hc _ _ hct hmat _ _ hdiv _ _ _
  exact OMA.CrystalQ4Odd.core a c m t hac hm ha hc hct hmat hdiv
