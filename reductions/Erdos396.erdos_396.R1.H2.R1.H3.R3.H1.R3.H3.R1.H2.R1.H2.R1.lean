import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1

/-! Two ordinary descending witnesses at a prescribed distance give a factorial
square at the lower endpoint. A positive upper density of such pairs therefore
supplies all the one-copy moving tests of the parent. The comparison of one
factorial square with the self-dividing run follows kaleidoKurt's Aligned727,
building on GlobalARB and mattdorman. The parent's one-copy formulation is
kaleidoKurt's reduction 61614. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1_H2_R1
open Finset
open scoped Classical

private theorem factorial_iff_square_window (a k : ℕ) :
    (a+k).factorial ^ 2 ∣ (2*a).factorial ↔ ((a+k).descFactorial k)^2 ∣ a.centralBinom := by
  have hw : a.factorial * (a+k).descFactorial k = (a+k).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : k ≤ a+k))
  have hc : a.factorial^2 * a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial a a)
  rw [← hw, ← hc, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]

private theorem subwindow {a b L K : ℕ} (hab : a≤b) (hend : b+L≤a+K)
    (h : (a+K).factorial^2 ∣ (2*a).factorial) : (b+L).factorial^2 ∣ (2*b).factorial :=
  ((pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hend) 2).trans h).trans
    (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left 2 hab))

/-- Width one at u yields the self-dividing index u+1. -/
private theorem one_implies_governor (u : ℕ) (h : (u+1).factorial^2 ∣ (2*u).factorial) :
    u+1 ∣ (u+1).centralBinom := by
  have hs : (u+1)^2 ∣ u.centralBinom := by simpa using (factorial_iff_square_window u 1).mp h
  have hm : u.centralBinom ∣ (u+1)*(u+1).centralBinom := by
    rw [Nat.succ_mul_centralBinom_succ]; exact dvd_mul_left _ _
  rw [pow_two] at hs
  exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos u)).mp (hs.trans hm)

private theorem square_implies_governor_run {a K : ℕ} (h : (a+K).factorial^2 ∣ (2*a).factorial)
    (j : ℕ) (hj : j<K) : a+j+1 ∣ (a+j+1).centralBinom :=
  one_implies_governor (a+j) (subwindow (by omega) (by omega) h)


/-- Individual descending witnesses of width four times their separation
give the factorial square of that separation at the lower endpoint. -/
def H1 : Prop := ∀ m d : ℕ, m.descFactorial (4*d) ∣ m.centralBinom →
  (m+d).descFactorial (4*d) ∣ (m+d).centralBinom →
  (m+d).factorial^2 ∣ (2*m).factorial

/-- At each requested width, the two ordinary witnesses at the prescribed
separation occur with positive upper density. -/
def H2 : Prop := ∀ d : ℕ, 19 ≤ d → ∃ e : ℕ, 0 < e ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ e *
  ((range N).filter (fun m => m.descFactorial (4*d) ∣ m.centralBinom ∧
    (m+d).descFactorial (4*d) ∣ (m+d).centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1.H2 := by
  intro transfer pairs k hk _
  obtain ⟨e,he,hcount⟩ := pairs (k+2) (by omega)
  refine ⟨e,he,fun R M => ?_⟩
  obtain ⟨N,hN,hpairs⟩ := hcount M
  refine ⟨R,le_rfl,N,hN,hpairs.trans (Nat.mul_le_mul_left e (card_le_card ?_))⟩
  intro a ha
  obtain ⟨haN,hl,hu⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨haN,fun i hi p _ hdiv _ =>
    hdiv.trans (square_implies_governor_run (transfer a (k+2) hl hu) i (mem_range.mp hi))⟩
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1_H2_R1
