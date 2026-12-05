import OMAStatements.S_oeis_a057811

namespace ParityWindows
open Filter OMA.S_oeis_a057811
open scoped Classical
noncomputable section

/-- The prime indices at the two ends of an interval determine its parity contribution. -/
theorem local_count (lo hi flag : ℕ) (ordered : lo ≤ hi)
    (lastEven : lo < hi → Even hi → 1 ≤ flag) :
    hi/2-lo/2 + (if 3≤hi-lo then 1 else 0) ≤ flag + (hi-lo).choose 2 := by
  by_cases many : 3 ≤ hi-lo
  · have h := Nat.mul_le_mul_left (hi-lo) (show 2 ≤ hi-lo-1 by omega)
    rw [if_pos many,Nat.choose_two_right]
    omega
  · rw [if_neg many,add_zero]
    obtain z | o | t : hi-lo=0 ∨ hi-lo=1 ∨ hi-lo=2 := by omega
    · omega
    · rw [o]
      by_cases parity : Even hi
      · have h := lastEven (by omega) parity
        omega
      · rw [Nat.even_iff] at parity
        omega
    · rw [t]
      have h : (2:ℕ).choose 2=1 := by decide
      omega

/-- Summing the interval inequality, with any fixed window width. -/
theorem count_bound (X w : ℕ) (lo hi : ℕ → ℕ)
    (low : ∀ m, lo m = Nat.count Nat.Prime (m+1-w))
    (high : ∀ m, hi m = Nat.primeCounting m) :
    (∑ m ∈ Finset.range X, (hi m/2 - lo m/2)) +
    (∑ m ∈ Finset.range X, if 3 ≤ hi m-lo m then 1 else 0) ≤
    Nat.count P X + ∑ m ∈ Finset.range X, (hi m-lo m).choose 2 := by
  have one (m : ℕ) : hi m/2-lo m/2 + (if 3 ≤ hi m-lo m then 1 else 0) ≤
      (if P m then 1 else 0) + (hi m-lo m).choose 2 := by
    apply local_count
    · rw [low,high]
      exact Nat.count_monotone Nat.Prime (Nat.sub_le _ _)
    · intro positive even
      have h : 0 < m := by
        by_contra! zero
        have zm : m=0 := by omega
        have h0 : hi m = 0 := by rw [high,zm]; exact Nat.primeCounting_zero
        omega
      rw [high] at even
      simp [show P m from ⟨h,even⟩]
  rw [Nat.count_eq_card_filter_range,Finset.card_filter]
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.range X) (fun m _ => one m)

end
end ParityWindows

namespace OMA.R_oeis_a057811_R1
open Filter ParityWindows OMA.S_oeis_a057811
open scoped Classical
noncomputable section

/-- Prime number theorem for the mean number of even-index primes in a window. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
  (1/32-ε)*(X : ℝ) ≤ ((∑ m ∈ Finset.range X, (Nat.primeCounting m / 2 - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊) / 2)) : ℕ)

/-- Integrated upper-bound sieve for pairs of primes at distance below the window length. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
  (((∑ m ∈ Finset.range X, (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)).choose 2) : ℕ) : ℝ) ≤ (1/64+ε)*X

/-- A positive proportion of the windows contain at least three primes. -/
def H3 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, δ*X ≤ ((∑ m ∈ Finset.range X, if 3 ≤ (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) then 1 else 0 : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a057811.main := by
  intro mean sieve dense
  obtain ⟨δ,hδ,windows⟩ := dense
  have density : ∀ᶠ X : ℕ in atTop, X ≤ 64*Nat.count P X := by
    filter_upwards [mean (δ/2) (by linarith),sieve (δ/2) (by linarith),windows] with X hm hs hw
    have hc : (((∑ m ∈ Finset.range X, (Nat.primeCounting m / 2 - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊) / 2)) : ℕ) : ℝ)+((∑ m ∈ Finset.range X, if 3 ≤ (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) then 1 else 0 : ℕ) : ℝ) ≤ (Nat.count P X : ℝ)+((∑ m ∈ Finset.range X, (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)).choose 2) : ℕ) := by
      exact_mod_cast count_bound X (⌊Real.log (X : ℝ) / 16⌋₊) (fun m => Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) Nat.primeCounting (fun _ => rfl) (fun _ => rfl)
    have h : (X : ℝ) ≤ 64*(Nat.count P X : ℝ) := by nlinarith only [hm,hs,hw,hc]
    exact_mod_cast h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 density
  let f : ℕ → ℝ := fun n => if n≤N then (a n : ℝ)+1 else 0
  refine ⟨f,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop N] with n hn
    simp [f,not_le.mpr hn]
  · intro n pos
    by_cases low : n≤N
    · simp only [f,if_pos low]
      linarith [show (0:ℝ) ≤ n by positivity]
    · have c := hN (64*n) (by omega)
      have h : a n < 64*n := Nat.nth_lt_of_lt_count (p:=P) (by omega)
      simp only [f,if_neg low,add_zero]
      exact_mod_cast h

end
end OMA.R_oeis_a057811_R1
