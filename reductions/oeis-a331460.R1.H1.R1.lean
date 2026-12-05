import OMAReductions.R_oeis_a331460_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A bounded trace certifies a complete residue class: agreement of the branches at the
two endpoints forces the iterate to be affine on the entire arithmetic progression.
-/

namespace OMA.R_oeis_a331460_R1_H1_R1
open OMA.S_oeis_a331460

private theorem affine_step (x d q : ℕ) (hd : 7 ∣ d) :
    f (x + d * q) = f x + (if x % 7 = 0 then d / 7 else (7 + 1) * d) * q := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_assoc]
  have hm : (x + 7 * (c * q)) % 7 = x % 7 := by omega
  have hdiv : (x + 7 * (c * q)) / 7 = x / 7 + c * q := by omega
  have hc : 7 * c / 7 = c := by omega
  unfold f
  rw [hm]
  split
  · rw [hdiv, hc]
  · have he : (x + 7 * (c * q) + 6) / 7 = (x + 6) / 7 + c * q := by omega
    rw [he]
    ring

private theorem affine_trace (r M k : ℕ)
    (h : ∀ j < k, (f^[j] r) % 7 = (f^[j] (r + M)) % 7) :
    f^[k] r ≤ f^[k] (r + M) ∧
      ∀ q : ℕ, f^[k] (r + M * q) =
        f^[k] r + (f^[k] (r + M) - f^[k] r) * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hle, haff⟩ := ih (fun j hj => h j (by omega))
    have hmod := h k (by omega)
    let u := f^[k] r
    let v := f^[k] (r + M)
    change u ≤ v at hle
    change u % 7 = v % 7 at hmod
    let d := v - u
    let c := if u % 7 = 0 then d / 7 else (7 + 1) * d
    have hd : 7 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr (by dsimp [d]; omega)
    have hv : f v = f u + c := by
      have e : v = u + d * 1 := by dsimp [d]; omega
      calc
        f v = f (u + d * 1) := congrArg f e
        _ = f u + c := by rw [affine_step u d 1 hd, Nat.mul_one]
    have hsub : f v - f u = c := by omega
    constructor
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change f u ≤ f v
      omega
    · intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', haff]
      change f (u + d * q) = f u + (f v - f u) * q
      rw [hsub]
      exact affine_step u d q hd

private theorem step_pos (k : ℕ) (hk : 0 < k) : 0 < f k := by
  unfold f
  split <;> omega

private theorem iterate_pos (k n : ℕ) (hn : 0 < n) : 0 < f^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos _ ih

/-- The lower half of the residue classes still requiring a proof. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → Even n →
    n % 33614 < 16807 →
    (¬ ∃ k ≤ 9,
      (∀ j < k, (f^[j] (n % 33614)) % 7 = (f^[j] (n % 33614 + 33614)) % 7) ∧
      f^[k] (n % 33614) < n % 33614 ∧
      f^[k] (n % 33614 + 33614) ≤ f^[k] (n % 33614) + 33614 ∧
      (f^[k] (n % 33614)) % 2 = 0 ∧ (f^[k] (n % 33614 + 33614)) % 2 = 0) →
    ∃ k : ℕ, f^[k] n = 1

/-- The upper half of the residue classes still requiring a proof. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → Even n →
    16807 ≤ n % 33614 →
    (¬ ∃ k ≤ 9,
      (∀ j < k, (f^[j] (n % 33614)) % 7 = (f^[j] (n % 33614 + 33614)) % 7) ∧
      f^[k] (n % 33614) < n % 33614 ∧
      f^[k] (n % 33614 + 33614) ≤ f^[k] (n % 33614) + 33614 ∧
      (f^[k] (n % 33614)) % 2 = 0 ∧ (f^[k] (n % 33614 + 33614)) % 2 = 0) →
    ∃ k : ℕ, f^[k] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a331460_R1.H1 := by
  intro hlo hhi
  have aux : ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, f^[k] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn he
      by_cases hs : n ≤ 1000
      · exact OMA.R_oeis_a331460_R1.small n hn hs
      by_cases h : ∃ k ≤ 9,
          (∀ j < k, (f^[j] (n % 33614)) % 7 = (f^[j] (n % 33614 + 33614)) % 7) ∧
          f^[k] (n % 33614) < n % 33614 ∧
          f^[k] (n % 33614 + 33614) ≤ f^[k] (n % 33614) + 33614 ∧
          (f^[k] (n % 33614)) % 2 = 0 ∧ (f^[k] (n % 33614 + 33614)) % 2 = 0
      · obtain ⟨k, -, htrace, hs, ht, he0, he1⟩ := h
        obtain ⟨hle, hform⟩ := affine_trace (n % 33614) 33614 k htrace
        have hn_eq : n = n % 33614 + 33614 * (n / 33614) := by omega
        have hcoeff : f^[k] (n % 33614 + 33614) - f^[k] (n % 33614) ≤ 33614 := by omega
        have hq := hform (n / 33614)
        rw [← hn_eq] at hq
        have hlt : f^[k] n < n := by
          calc
            f^[k] n = f^[k] (n % 33614) + (f^[k] (n % 33614 + 33614) - f^[k] (n % 33614)) * (n / 33614) := hq
            _ < n % 33614 + 33614 * (n / 33614) :=
              Nat.add_lt_add_of_lt_of_le hs (Nat.mul_le_mul_right _ hcoeff)
            _ = n := hn_eq.symm
        have hd : Even (f^[k] (n % 33614 + 33614) - f^[k] (n % 33614)) :=
          Nat.even_iff.mpr (by omega)
        have hE : Even (f^[k] n) := by
          rw [hq]
          exact (Nat.even_iff.mpr he0).add (hd.mul_right _)
        obtain ⟨j, hj⟩ := ih _ hlt (iterate_pos k n hn) hE
        exact ⟨j+k, by rw [Function.iterate_add_apply, hj]⟩
      · by_cases hr : n % 33614 < 16807
        · exact hlo n (by omega) he hr h
        · exact hhi n (by omega) he (by omega) h
  intro n hn _ he
  exact aux n hn he

end OMA.R_oeis_a331460_R1_H1_R1

