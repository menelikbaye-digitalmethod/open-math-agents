import OMAReductions.R_oeis_a136958_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a136958_R1_H3_R1

open OMA.S_oeis_a136958

private theorem uses_div_ten {n : ℕ} (h : UsesDigits0478 n) : UsesDigits0478 (n / 10) := by
  intro d hd
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hd
  · apply h d
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    exact List.mem_cons_of_mem _ hd

private theorem uses_div_pow (j n : ℕ) (h : UsesDigits0478 n) :
    UsesDigits0478 (n / 10 ^ j) := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih (n / 10) (uses_div_ten h)

private theorem allowed_digit (n j : ℕ) (h : UsesDigits0478 n) :
    n / 10 ^ j % 10 ∈ ([0, 4, 7, 8] : List ℕ) := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · have hd := h (n % 10) (by
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
        exact List.mem_cons_self)
      simpa using hd
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih (n / 10) (uses_div_ten h)

private theorem extend_residue (k m : ℕ) :
    k % (m * 10) = k % m + m * (k / m % 10) := by
  have hmod : k % (m * 10) % m = k % m := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  simpa only [hmod, Nat.mod_mul_right_div_self] using
    (Nat.mod_add_div (k % (m * 10)) m).symm

private theorem square_digit_residue (k m : ℕ) :
    (k % (m * 10)) ^ 2 / m % 10 = k ^ 2 / m % 10 := by
  calc
    _ = ((k % (m * 10)) ^ 2 % (m * 10)) / m := (Nat.mod_mul_right_div_self _ _ _).symm
    _ = (k ^ 2 % (m * 10)) / m := by rw [← Nat.pow_mod]
    _ = _ := Nat.mod_mul_right_div_self _ _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem bounded_and_suffix {k : ℕ} (hk : IsTerm k) (hend : k % 100 = 48) :
    10 ^ 18 ≤ k ∧ (k % 10000 = 448 ∨ k % 10000 = 4448 ∨ k % 10000 = 8448) := by
  let digits : List ℕ := [0, 4, 7, 8]
  let allowed (d : ℕ) : Bool := digits.contains d
  let candidates (t : ℕ) : List ℕ := Nat.rec [48] (fun j previous =>
    let place := 10 ^ (j + 2)
    previous.flatMap fun r => digits.filterMap fun d =>
      let z := r + place * d
      if allowed (z ^ 2 / place % 10) then some z else none) t
  have hm (t : ℕ) : k % 10 ^ (t + 2) ∈ candidates t := by
    induction t with
    | zero => simpa [candidates] using hend
    | succ j ih =>
      change k % (10 ^ (j + 2) * 10) ∈
        (candidates j).flatMap (fun r => digits.filterMap fun d =>
          let z := r + 10 ^ (j + 2) * d
          if allowed (z ^ 2 / 10 ^ (j + 2) % 10) then some z else none)
      apply List.mem_flatMap.mpr
      refine ⟨_, ih, List.mem_filterMap.mpr ⟨k / 10 ^ (j + 2) % 10, allowed_digit k _ hk.1, ?_⟩⟩
      rw [← extend_residue k (10 ^ (j + 2))]
      dsimp only
      rw [square_digit_residue]
      have hallowed : allowed (k ^ 2 / 10 ^ (j + 2) % 10) = true :=
        List.contains_iff_mem.mpr (allowed_digit (k ^ 2) _ hk.2)
      simp [hallowed]
  let checkDigits (count n : ℕ) : Bool :=
    Nat.rec (fun _ : ℕ => true) (fun _ rest x => allowed (x % 10) && rest (x / 10)) count n
  have check_of_uses (count n : ℕ) (h : UsesDigits0478 n) : checkDigits count n = true := by
    induction count generalizing n with
    | zero => rfl
    | succ i ih =>
      change (allowed (n % 10) && checkDigits i (n / 10)) = true
      have hlast : allowed (n % 10) = true :=
        List.contains_iff_mem.mpr (by simpa only [pow_zero, Nat.div_one] using allowed_digit n 0 h)
      rw [hlast, ih (n / 10) (uses_div_ten h)]
      rfl
  constructor
  · by_contra! hlt
    have hl : k ∈ candidates 16 := (Nat.mod_eq_of_lt hlt) ▸ hm 16
    have check : (candidates 16).all (fun n => !checkDigits 18 (n ^ 2 / 10 ^ 18)) = true := by
      decide +kernel
    have hd := check_of_uses 18 (k ^ 2 / 10 ^ 18) (uses_div_pow 18 (k ^ 2) hk.2)
    have bad : (!checkDigits 18 (k ^ 2 / 10 ^ 18)) = true := List.all_eq_true.mp check k hl
    rw [hd] at bad
    cases bad
  · have hsmall : candidates 2 = [448, 4448, 8448] := by decide +kernel
    simpa [hsmall] using hm 2

/-- The remaining large candidates ending in 0448. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 18 ≤ k → k % 10000 = 448 → ¬ IsTerm k

/-- The remaining large candidates ending in 4448. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 18 ≤ k → k % 10000 = 4448 → ¬ IsTerm k

/-- The remaining large candidates ending in 8448. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 18 ≤ k → k % 10000 = 8448 → ¬ IsTerm k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a136958_R1.H3 := by
  intro h1 h2 h3 k hk hend
  obtain ⟨hlarge, hs | hs | hs⟩ := bounded_and_suffix hk hend
  · exact h1 k hlarge hs hk
  · exact h2 k hlarge hs hk
  · exact h3 k hlarge hs hk

end OMA.R_oeis_a136958_R1_H3_R1
