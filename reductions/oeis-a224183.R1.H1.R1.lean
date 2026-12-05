import OMAReductions.R_oeis_a224183_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Lemmas
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! A parity trace at two representatives proves descent throughout a residue class. -/
namespace OMA.R_oeis_a224183_R1_H1_R1
open OMA.S_oeis_a224183

private theorem affine_step (x d q : ℤ) (hd : d % 2 = 0) :
    collatz (x + d * q) = collatz x + (if x % 2 = 0 then d / 2 else 3 * d) * q := by
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, d = 2 * c := ⟨d / 2, by omega⟩
  rw [mul_assoc]
  have hm : (x + 2 * (c * q)) % 2 = x % 2 := by omega
  unfold collatz
  simp only [Int.even_iff, hm]
  split
  · have h1 : (x + 2 * (c * q)) / 2 = x / 2 + c * q := by omega
    have h2 : 2 * c / 2 = c := by omega
    rw [h1, h2]
  · ring

private theorem affine_trace (r d : ℤ) (k : ℕ)
    (h : ∀ j < k, (collatz^[j] r) % 2 = (collatz^[j] (r + d)) % 2) :
    ∀ q : ℤ, collatz^[k] (r + d * q) =
      collatz^[k] r + (collatz^[k] (r + d) - collatz^[k] r) * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro q
    have hprev := ih (fun j hj => h j (by omega)) q
    have hmod := h k (by omega)
    let u := collatz^[k] r
    let v := collatz^[k] (r + d)
    change u % 2 = v % 2 at hmod
    let delta := v - u
    let c := if u % 2 = 0 then delta / 2 else 3 * delta
    have hd : delta % 2 = 0 := by dsimp [delta]; omega
    have hv : collatz v = collatz u + c := by
      have e : v = u + delta * 1 := by dsimp [delta]; omega
      calc
        collatz v = collatz (u + delta * 1) := congrArg collatz e
        _ = collatz u + c := by rw [affine_step u delta 1 hd, mul_one]
    have hd' : collatz v - collatz u = c := by rw [hv]; omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
    change collatz (u + delta * q) = collatz u + (collatz v - collatz u) * q
    rw [hd']
    exact affine_step u delta q hd

private theorem descent (n : ℤ) (hn : n ≤ -18)
    (h : ∃ k ≤ 24,
      (∀ j < k, (collatz^[j] (-(n.natAbs % 16384 : ℤ))) % 2 =
        (collatz^[j] (-(n.natAbs % 16384 : ℤ) - 16384)) % 2) ∧
      -(n.natAbs % 16384 : ℤ) < collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0 ∧
      -16384 ≤ collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0) : ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs := by
  obtain ⟨k, -, hp, hlu, huu, hlc, huc⟩ := h
  let r : ℤ := -(n.natAbs % 16384 : ℤ)
  let q : ℤ := n.natAbs / 16384
  let u := collatz^[k] r
  let v := collatz^[k] (r - 16384)
  change r < u at hlu
  change u ≤ 0 at huu
  change -16384 ≤ v - u at hlc
  change v - u ≤ 0 at huc
  have hnat := Nat.mod_add_div n.natAbs 16384
  have hsum : ((n.natAbs % 16384 : ℕ) : ℤ) + 16384 * q = (n.natAbs : ℤ) := by
    dsimp [q]
    exact_mod_cast hnat
  have hneg := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
  have hform : n = r + (-16384 : ℤ) * q := by dsimp [r]; omega
  have htr : ∀ j < k, (collatz^[j] r) % 2 = (collatz^[j] (r + (-16384))) % 2 := by
    intro j hj
    simpa [r, sub_eq_add_neg] using hp j hj
  have he := affine_trace r (-16384) k htr q
  rw [← hform] at he
  have heq : collatz^[k] n = u + (v - u) * q := by simpa [u, v, sub_eq_add_neg] using he
  have hq : 0 ≤ q := by dsimp [q]; omega
  have hl := mul_le_mul_of_nonneg_right hlc hq
  have hu := mul_nonpos_of_nonpos_of_nonneg huc hq
  have h0 : collatz^[k] n ≤ 0 := by omega
  have hfinal := Int.ofNat_natAbs_of_nonpos h0
  exact ⟨k, by omega⟩

/-- The lower half of the classes that lack a uniform short descent. -/
def H1 : Prop := ∀ n : ℤ, n ≤ -18 → n % 8 = 3 → n.natAbs % 16384 < 8192 →
    (¬ ∃ k ≤ 24,
      (∀ j < k, (collatz^[j] (-(n.natAbs % 16384 : ℤ))) % 2 =
        (collatz^[j] (-(n.natAbs % 16384 : ℤ) - 16384)) % 2) ∧
      -(n.natAbs % 16384 : ℤ) < collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0 ∧
      -16384 ≤ collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0) → ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs

/-- The upper half of the classes that lack a uniform short descent. -/
def H2 : Prop := ∀ n : ℤ, n ≤ -18 → n % 8 = 3 → 8192 ≤ n.natAbs % 16384 →
    (¬ ∃ k ≤ 24,
      (∀ j < k, (collatz^[j] (-(n.natAbs % 16384 : ℤ))) % 2 =
        (collatz^[j] (-(n.natAbs % 16384 : ℤ) - 16384)) % 2) ∧
      -(n.natAbs % 16384 : ℤ) < collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0 ∧
      -16384 ≤ collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0) → ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a224183_R1.H1 := by
  intro h1 h2 n hn hm
  by_cases hc : ∃ k ≤ 24,
      (∀ j < k, (collatz^[j] (-(n.natAbs % 16384 : ℤ))) % 2 =
        (collatz^[j] (-(n.natAbs % 16384 : ℤ) - 16384)) % 2) ∧
      -(n.natAbs % 16384 : ℤ) < collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0 ∧
      -16384 ≤ collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ∧
      collatz^[k] (-(n.natAbs % 16384 : ℤ) - 16384)
        - collatz^[k] (-(n.natAbs % 16384 : ℤ)) ≤ 0
  · exact descent n hn hc
  · by_cases hr : n.natAbs % 16384 < 8192
    · exact h1 n hn hm hr hc
    · exact h2 n hn hm (by omega) hc

end OMA.R_oeis_a224183_R1_H1_R1
