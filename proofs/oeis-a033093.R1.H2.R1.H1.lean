import OMAReductions.R_oeis_a033093_R1_H2_R1

open OMA.S_oeis_a033093

private theorem binary_ones {l : List ℕ} (h : ∀ d ∈ l, d = 1) :
    Nat.ofDigits 2 l = 2 ^ l.length - 1 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd : d = 1 := h d (by simp)
    have ht : ∀ x ∈ l, x = 1 := fun x hx => h x (by simp [hx])
    have hp : 0 < (2 : ℕ) ^ l.length := by positivity
    rw [Nat.ofDigits_cons, hd, ih ht, List.length_cons, pow_succ]
    omega

private theorem two_base_zeros {b n : ℕ} (hb : 2 ≤ b) (hbn : b < n)
    (hz : 0 ∈ Nat.digits b n) : 2 ≤ a n := by
  let count (d : ℕ) := ((Nat.digits d n).filter (· = 0)).length
  have hs : ({b, n} : Finset ℕ) ⊆ Finset.Icc 2 (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
    omega
  have hsum : count b + count n ≤ a n := by
    simpa [Finset.sum_pair (ne_of_lt hbn), a, count] using
      (Finset.sum_le_sum_of_subset (f := count) hs)
  have hb0 : 1 ≤ count b := by
    have hm : 0 ∈ (Nat.digits b n).filter (· = 0) := by simp [hz]
    cases hf : (Nat.digits b n).filter (· = 0) with
    | nil => simp [hf] at hm
    | cons d l => simp [count, hf]
  have hn0 : 1 ≤ count n :=
    OMA.R_oeis_a033093_R1.zero_digit (by omega) (by omega) (dvd_refl n)
  omega

theorem OMA.solution : OMA.R_oeis_a033093_R1_H2_R1.H1 := by
  intro p hp hm hp2 _ _
  have htwo : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hz : 0 ∈ Nat.digits 2 p := by
    by_contra h0
    have hall : ∀ d ∈ Nat.digits 2 p, d = 1 := by
      intro d hd
      have hlt := Nat.digits_lt_base (by decide : 1 < 2) hd
      have hne : d ≠ 0 := fun he => h0 (he ▸ hd)
      omega
    have he := binary_ones hall
    rw [Nat.ofDigits_digits] at he
    exact hm _ he
  have hge := two_base_zeros (b := 2) (by decide) htwo hz
  omega

