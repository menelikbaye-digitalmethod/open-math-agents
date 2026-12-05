import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

/-!
Moving to an interval with excessive local density lowers the dyadic inverse-density
index by one. After at most j such moves the remaining set satisfies the uniform
interval bound. The total logarithmic length loss is at most (j+1)² log 2.
-/

open Finset Real

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1

/-- Quantitative progression forcing only for sets uniform at a dyadic density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, ∀ i n : ℕ, ((i : ℝ)+2)^D ≤ log (n : ℝ) →
    ∀ B : Finset ℕ, B ⊆ range n → n ≤ 2^i * B.card →
    (∀ t M : ℕ, n ≤ 2 * 2^i * M → 2^i * (B ∩ Icc t (t+M)).card ≤ 2*M) →
    ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val*d ∈ B

/-- A set of density at least two to the power minus j has a translated uniform
subinterval at a higher dyadic density, losing at most a quadratic number of binary digits. -/
def H2 : Prop :=
  ∀ j N : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ range N → N ≤ 2^j*A.card →
    ∃ i n u : ℕ, ∃ B : Finset ℕ, i ≤ j ∧ 0 < n ∧ B ⊆ range n ∧
      (∀ b ∈ B, u+b ∈ A) ∧ n ≤ 2^i * B.card ∧ N ≤ 2^((j+1)^2)*n ∧
      ∀ t M : ℕ, n ≤ 2 * 2^i * M → 2^i * (B ∩ Icc t (t+M)).card ≤ 2*M

/-- Absorb the loss of binary digits into the polynomial logarithmic budget. -/
theorem log_budget {r N n i j D : ℕ} (hr : 2 ≤ r) (hN : 0 < N) (hn : 0 < n)
    (hj : j = Nat.log 2 r + 1) (hi : i ≤ j) (hsize : N ≤ 2^((j+1)^2)*n)
    (h : ((3:ℝ)^D + 9)*(2 + log (r : ℝ))^(D+2) ≤ log (N : ℝ)) :
    ((i : ℝ)+2)^D ≤ log (n : ℝ) := by
  let x := 2 + log (r : ℝ)
  have hlr : 0 ≤ log (r : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hl : (Nat.log 2 r : ℝ)*log 2 ≤ log (r : ℝ) := by
    have hp : (2:ℝ)^(Nat.log 2 r) ≤ r := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : r ≠ 0)
    simpa only [Real.log_pow] using log_le_log (by positivity) hp
  have hl2 : (1/2:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hu2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hjb : (j : ℝ)+2 ≤ 3*x := by
    rw [hj, Nat.cast_add, Nat.cast_one]
    dsimp [x]
    have := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 r) : 0 ≤ (Nat.log 2 r : ℝ))
    linarith
  have hib : (i : ℝ)+2 ≤ 3*x := by
    have hh : (i : ℝ) ≤ j := by exact_mod_cast hi
    linarith
  have hwin : log (N : ℝ) ≤ ((j : ℝ)+1)^2 * log 2 + log (n : ℝ) := by
    have hs : (N : ℝ) ≤ (2 : ℝ)^((j+1)^2)*(n : ℝ) := by exact_mod_cast hsize
    have hlog := log_le_log (by exact_mod_cast hN) hs
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa only [log_mul (by positivity : (2 : ℝ)^((j+1)^2) ≠ 0) hn0,
      Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hlog
  have hloss : ((j : ℝ)+1)^2 * log 2 ≤ 9*x^(D+2) := calc
    _ ≤ ((j : ℝ)+1)^2 * 1 := by gcongr
    _ ≤ (3*x)^2 := by rw [mul_one]; gcongr; linarith
    _ = 9*x^2 := by ring
    _ ≤ 9*x^(D+2) := by gcongr; omega
  have hcost : ((i : ℝ)+2)^D ≤ 3^D*x^(D+2) := calc
    _ ≤ (3*x)^D := by gcongr
    _ = 3^D*x^D := mul_pow _ _ _
    _ ≤ 3^D*x^(D+2) := by gcongr; omega
  change ((3:ℝ)^D+9)*x^(D+2) ≤ log (N : ℝ) at h
  linarith only [h, hwin, hloss, hcost]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H2 := by
  intro force select k hk
  obtain ⟨D,hD⟩ := force k hk
  have hnn : 0 ≤ (3:ℝ)^D := by positivity
  refine ⟨(3:ℝ)^D+9,D+2,by linarith,by omega,?_⟩
  intro N r hr hscale A hA hdens _
  have hlogr : 0 ≤ log (r : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hN : 0 < N := by
    by_contra! hz
    have hzero : N = 0 := by omega
    rw [hzero,Nat.cast_zero,log_zero] at hscale
    have hpos : 0 < ((3:ℝ)^D+9)*(2+log (r:ℝ))^(D+2) := by positivity
    linarith
  let j := Nat.log 2 r + 1
  have hrj : r ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  obtain ⟨i,n,u,B,hi,hn,hB,htrans,hden,hwin,hunif⟩ :=
    select j N hN A hA (hdens.trans (Nat.mul_le_mul_right _ hrj))
  have budget := log_budget hr hN hn (j := j) rfl hi hwin hscale
  obtain ⟨a,d,hd,hap⟩ := hD i n budget B hB hden hunif
  have mem (z : Fin k) : u+a+z.val*d ∈ A := by
    simpa only [Nat.add_assoc] using htrans _ (hap z)
  exact ⟨u+a,d,hd,mem_range.mp (hA (mem ⟨k-1,by omega⟩)),mem⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1

