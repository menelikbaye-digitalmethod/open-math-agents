import OMAReductions.R_oeis_a329263_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A bounded trace certifies a complete residue class: agreement of the branches at the
two endpoints forces the iterate to be affine on the entire arithmetic progression.
-/

namespace OMA.R_oeis_a329263_R1_H1_R1
open OMA.S_oeis_a329263

private theorem affine_step (x d q : ℕ) (hd : 8 ∣ d) :
    f (x + d * q) = f x + (if x % 8 = 0 then d / 8 else (8 + 1) * d) * q := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_assoc]
  have hm : (x + 8 * (c * q)) % 8 = x % 8 := by omega
  have hdiv : (x + 8 * (c * q)) / 8 = x / 8 + c * q := by omega
  have hc : 8 * c / 8 = c := by omega
  unfold f
  rw [hm]
  split
  · rw [hdiv, hc]
  · rw [hdiv]
    ring

private theorem affine_trace (r M k : ℕ)
    (h : ∀ j < k, (f^[j] r) % 8 = (f^[j] (r + M)) % 8) :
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
    change u % 8 = v % 8 at hmod
    let d := v - u
    let c := if u % 8 = 0 then d / 8 else (8 + 1) * d
    have hd : 8 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr (by dsimp [d]; omega)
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

/-- The lower half of the residue classes still requiring a proof. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 512 ∈ ([1, 2, 9, 10, 17, 25, 26, 33, 34, 41, 50, 57, 58, 65, 66, 73, 74, 82, 89, 90, 97, 98, 105, 114, 121, 122, 129, 130, 137, 145, 146, 153, 154, 161, 162, 169, 178, 185, 186, 193, 194, 202, 209, 210, 217, 218, 225, 226, 242, 249, 250, 257, 265, 266, 273, 274, 281, 282, 289, 297, 306, 313, 314, 322, 329, 330, 337, 338, 345, 346, 354, 361, 370, 377, 385, 386, 393, 394, 401, 402, 409, 417, 418, 425, 434, 442, 449, 450, 457, 458, 465, 466, 474, 481, 482, 489, 505, 506] : List ℕ)) →
    n % 32768 < 16384 →
    (¬ ∃ k ≤ 9,
      (∀ j < k, (f^[j] (n % 32768)) % 8 = (f^[j] (n % 32768 + 32768)) % 8) ∧
      f^[k] (n % 32768) < n % 32768 ∧
      f^[k] (n % 32768 + 32768) ≤ f^[k] (n % 32768) + 32768) →
    ∃ k : ℕ, f^[k] n < n

/-- The upper half of the residue classes still requiring a proof. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 512 ∈ ([1, 2, 9, 10, 17, 25, 26, 33, 34, 41, 50, 57, 58, 65, 66, 73, 74, 82, 89, 90, 97, 98, 105, 114, 121, 122, 129, 130, 137, 145, 146, 153, 154, 161, 162, 169, 178, 185, 186, 193, 194, 202, 209, 210, 217, 218, 225, 226, 242, 249, 250, 257, 265, 266, 273, 274, 281, 282, 289, 297, 306, 313, 314, 322, 329, 330, 337, 338, 345, 346, 354, 361, 370, 377, 385, 386, 393, 394, 401, 402, 409, 417, 418, 425, 434, 442, 449, 450, 457, 458, 465, 466, 474, 481, 482, 489, 505, 506] : List ℕ)) →
    16384 ≤ n % 32768 →
    (¬ ∃ k ≤ 9,
      (∀ j < k, (f^[j] (n % 32768)) % 8 = (f^[j] (n % 32768 + 32768)) % 8) ∧
      f^[k] (n % 32768) < n % 32768 ∧
      f^[k] (n % 32768 + 32768) ≤ f^[k] (n % 32768) + 32768) →
    ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a329263_R1.H1 := by
  intro hlo hhi n hn hm
  by_cases h : ∃ k ≤ 9,
      (∀ j < k, (f^[j] (n % 32768)) % 8 = (f^[j] (n % 32768 + 32768)) % 8) ∧
      f^[k] (n % 32768) < n % 32768 ∧
      f^[k] (n % 32768 + 32768) ≤ f^[k] (n % 32768) + 32768
  · obtain ⟨k, -, htrace, hs, ht⟩ := h
    obtain ⟨hle, hform⟩ := affine_trace (n % 32768) 32768 k htrace
    have hn_eq : n = n % 32768 + 32768 * (n / 32768) := by omega
    have hcoeff : f^[k] (n % 32768 + 32768) - f^[k] (n % 32768) ≤ 32768 := by omega
    refine ⟨k, ?_⟩
    have hq := hform (n / 32768)
    rw [← hn_eq] at hq
    calc
      f^[k] n = f^[k] (n % 32768) + (f^[k] (n % 32768 + 32768) - f^[k] (n % 32768)) * (n / 32768) := hq
      _ < n % 32768 + 32768 * (n / 32768) :=
        Nat.add_lt_add_of_lt_of_le hs (Nat.mul_le_mul_right _ hcoeff)
      _ = n := hn_eq.symm
  · by_cases hr : n % 32768 < 16384
    · exact hlo n hn hm hr h
    · exact hhi n hn hm (by omega) h

end OMA.R_oeis_a329263_R1_H1_R1

