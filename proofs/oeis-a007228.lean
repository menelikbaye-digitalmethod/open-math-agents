import OMAStatements.S_oeis_a007228
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-! Use the two low binary digits together in Lucas's theorem. -/
private lemma quarters (n k : ℕ) : (4*n).choose k % 2 =
    if k%4 = 0 then n.choose (k/4) % 2 else 0 := by
  have h := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2) (n := 4*n) (k := k) 2
  norm_num [Finset.prod_range_succ] at h
  rw [show 4*n%2 = 0 by omega, show 4*n/2%2 = 0 by omega, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have q := Int.natCast_modEq_iff.mp h
  change _ % 2 = _ % 2 at q
  have cz (j : ℕ) : (0 : ℕ).choose j = if j = 0 then 1 else 0 := by cases j <;> simp
  rw [cz, cz] at q
  split_ifs at q ⊢ <;> simp_all <;> omega

open OMA.S_oeis_a007228 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007228.main := by
  have even_central (n : ℕ) (hn : 0 < n) : (4*n).choose n % 2 = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [quarters]
      split_ifs with e
      · have h := ih (n/4) (by omega) (by omega)
        rwa [show 4*(n/4)=n by omega] at h
      · rfl
  intro n hn
  let c := (4*n).choose n
  let d := (4*n).choose (n+1)
  have h : d*(n+1) = c*(3*n) := by
    simpa [c, d, show 4*n-n = 3*n by omega] using Nat.choose_succ_right_eq (4*n) n
  have eq : a n + d = 3*c := by
    have hsum : 3*c + d*(n+1) = (3*c)*(n+1) := by rw [h]; ring
    have hd := congrArg (fun x : ℕ => x/(n+1)) hsum
    simpa only [a, c, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.mul_div_cancel _ (Nat.succ_pos n)] using hd
  have parity : a n % 2 = d % 2 := by
    have he : c % 2 = 0 := even_central n hn
    omega
  rw [parity, show d = (4*n).choose (n+1) from rfl, quarters]
  by_cases e : (n+1)%4=0
  · obtain ⟨m, rfl⟩ : ∃ m, n=4*m+3 := ⟨n/4, by omega⟩
    have adjacent : (4*m+3).choose (m+1) = 3*(4*m+3).choose m := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < m+1 by omega)
      rw [Nat.choose_succ_right_eq, show 4*m+3-m = 3*(m+1) by omega]
      ring
    simp only [if_pos e, show (4*m+3+1)/4=m+1 by omega, adjacent,
      show ∀ j : ℕ, 4*m+3=4*j+3 ↔ j=m from fun _ => by omega, exists_eq_left]
    omega
  · simp only [if_neg e, zero_ne_one, false_iff, not_exists]
    omega
