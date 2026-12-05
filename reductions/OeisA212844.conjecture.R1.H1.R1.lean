import OMAReductions.R_OeisA212844_conjecture_R1
import Mathlib.Tactic.Tauto

/-!
Split the odd-remainder descent into the small exceptional values and the large residual values.
The signed-remainder family and the witness for 141 are proved directly.
-/

-- uses note #66655
-- uses note #484302

namespace OMA.R_OeisA212844_conjecture_R1_H1_R1

open OeisA212844

private theorem negate_residue {n x : ℕ} (hx : 0 < x) (hxn : x < n) :
    (n - 1) * x % n = n - x := by
  cases x with
  | zero => omega
  | succ k =>
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_mod, Nat.mod_eq_of_lt (by omega : k < n)]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_mul_of_pos_left _ (by omega))

private theorem signed_remainder {n t s r : ℕ} (hn : n = 2 ^ t + 1)
    (he : n + 2 = (2 * s + 1) * t + r) (hr : 2 ^ r < n) :
    2 ^ (n + 2) % n = n - 2 ^ r := by
  have htpos : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have hrpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have ht : 2 ^ t = n - 1 := by omega
  have hn1 : 1 < n := by omega
  have hsquare : 2 ^ (t + t) % n = 1 := by
    rw [Nat.pow_add, ht, negate_residue (by omega) (by omega)]
    omega
  have hcycles : (2 ^ (t + t)) ^ s % n = 1 := by
    rw [Nat.pow_mod, hsquare, Nat.one_pow, Nat.mod_eq_of_lt hn1]
  have hexp : n + 2 = (t + t) * s + (t + r) := by
    rw [he, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm t s,
      Nat.mul_assoc, Nat.two_mul]
    omega
  rw [hexp, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, hcycles, Nat.one_mul,
    Nat.mod_mod, Nat.pow_add, ht, negate_residue hrpos hr]

private theorem power_growth (j : ℕ) : j + 1 ≤ 16 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

private theorem power_residue (w : ℕ) : ∃ s : ℕ, 16 ^ (w + 1) = 10 * s + 6 := by
  induction w with
  | zero => exact ⟨1, by decide⟩
  | succ w ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨16 * s + 9, by rw [pow_succ, hs]; omega⟩

theorem exponent_split (j : ℕ) :
    let u := 16 ^ (j + 1)
    ∃ s : ℕ, 2 ^ (5 * u) + 3 = (2 * s + 1) * (5 * u) + (u + 3) := by
  let u := 16 ^ (j + 1)
  let w := 20 * 16 ^ j - (j + 1) - 1
  have hg := power_growth j
  have hw : 5 * u = 4 * (j + 1) + 4 * (w + 1) := by
    dsimp [u, w]
    rw [pow_succ]
    omega
  obtain ⟨s, hs⟩ := power_residue w
  refine ⟨s, ?_⟩
  change 2 ^ (5 * u) + 3 = (2 * s + 1) * (5 * u) + (u + 3)
  calc
    _ = u * 16 ^ (w + 1) + 3 := by
      rw [hw, pow_add, pow_mul, pow_mul]
      rfl
    _ = _ := by rw [hs]; ring

/-- The 16-power family has actual odd-remainder witnesses. -/
theorem five_family_occurs (j : ℕ) :
    let u := 16 ^ (j + 1)
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ (5 * u) + 1 - 2 ^ (u + 3) := by
  let u := 16 ^ (j + 1)
  let n := 2 ^ (5 * u) + 1
  have hu : 16 ≤ u := by
    dsimp [u]
    rw [pow_succ]
    have hp : 0 < (16 : ℕ) ^ j := Nat.pow_pos (by decide)
    omega
  have hlt : 2 ^ (u + 3) < n := Nat.lt_succ_of_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : u + 3 ≤ 5 * u))
  obtain ⟨s, hs⟩ := exponent_split j
  have he : n + 2 = (2 * s + 1) * (5 * u) + (u + 3) := by
    dsimp only [n]
    exact hs
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  exact signed_remainder rfl he hlt

private theorem witness_of_binary_check (f : ℕ → ℕ → ℕ → ℕ)
    (sound : ∀ l n e : ℕ, e < 2 ^ l → f l n e ≡ 2 ^ e [MOD n])
    (l n k : ℕ) (hn : 1 ≤ n) (hl : n + 2 < 2 ^ l) (hk : k < n)
    (hcalc : f l n (n + 2) = k) :
    ∃ m : ℕ, 1 ≤ m ∧ a m = k := by
  have hmod := sound l n (n + 2) hl
  rw [hcalc] at hmod
  exact ⟨n, hn, Nat.mod_eq_of_modEq hmod.symm hk⟩

/-- A binary modular certificate verifies the witness from note 484302. -/
private theorem hit_141 : ∃ n : ℕ, 1 ≤ n ∧ a n = 141 := by
  let f : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun n _ => 1 % n) (fun _ prev n e =>
    if e = 0 then 1 % n else
      let t := prev n (e / 2)
      t * t * (if e % 2 = 1 then 2 else 1) % n)
  have sound (l n e : ℕ) (hl : e < 2 ^ l) : f l n e ≡ 2 ^ e [MOD n] := by
    induction l generalizing e with
    | zero =>
      obtain rfl : e = 0 := by simpa using hl
      change 1 % n ≡ 2 ^ 0 [MOD n]
      simpa only [pow_zero] using Nat.mod_modEq 1 n
    | succ l ih =>
      by_cases he : e = 0
      · subst e
        simp [f, Nat.mod_modEq]
      have hh : e / 2 < 2 ^ l := by rw [pow_succ] at hl; omega
      have hr := ih (e / 2) hh
      change (if e = 0 then 1 % n else _ % n) ≡ _ [MOD n]
      rw [if_neg he]
      apply (Nat.mod_modEq ..).trans
      change f l n (e / 2) * f l n (e / 2) * (if e % 2 = 1 then 2 else 1) ≡ 2 ^ e [MOD n]
      by_cases ho : e % 2 = 1
      · have heq : e = (e / 2 + e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        rw [if_pos ho]
        exact (hr.mul hr).mul_right 2
      · have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        rw [if_neg ho, mul_one]
        exact hr.mul hr
  exact witness_of_binary_check f sound 34 14875569649 141
    (by decide) (by decide) (by decide) (by decide +kernel)

/-- The five small odd residues still awaiting witnesses. -/
def H1 : Prop := ∀ h : ℕ, h ∈ [69, 91, 157, 175, 195] →
  (¬ h + 4 ∣ 2 ^ (h + 4) + 1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ a m = 2 ^ v * h) →
  ∃ n : ℕ, 1 ≤ n ∧ a n = h

/-- Large odd residues outside the signed-remainder family. -/
def H2 : Prop := ∀ h : ℕ, Odd h → 300 < h →
  (∀ j : ℕ, h ≠ 2 ^ (5 * 16 ^ (j + 1)) + 1 - 2 ^ (16 ^ (j + 1) + 3)) →
  (¬ h + 4 ∣ 2 ^ (h + 4) + 1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ a m = 2 ^ v * h) →
  ∃ n : ℕ, 1 ≤ n ∧ a n = h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1.H1 := by
  intro hsmall hlarge h ho hr hcert hv
  rcases hr with hb | hlist
  · by_cases hfam : ∃ j : ℕ, h = 2 ^ (5 * 16 ^ (j + 1)) + 1 - 2 ^ (16 ^ (j + 1) + 3)
    · obtain ⟨j, rfl⟩ := hfam
      exact five_family_occurs j
    · exact hlarge h ho hb (fun j hj => hfam ⟨j, hj⟩) hcert hv
  · by_cases he : h = 141
    · subst h
      exact hit_141
    have hn : h ≠ 114 := by
      intro eq
      subst h
      exact (by decide : ¬ Odd 114) ho
    have hkeep : h ∈ [69, 91, 157, 175, 195] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist ⊢
      tauto
    exact hsmall h hkeep hcert hv

end OMA.R_OeisA212844_conjecture_R1_H1_R1
