import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1

-- Reduction opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H1

/-!
# General Terras parity-vector affine-sieve elimination

Eliminates all integers `n > 1` with finite Terras coefficient stopping time (at any modulus `2^m`)
from the remaining mod-`2^18` residue classes of `opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H1`:

* `H1` (Terras 1976): for any modulus `2^m` and `n > 1`, if the accelerated Collatz map
  `T(v) = v/2` (even), `(3v+1)/2` (odd) satisfies `T^[m](n % 2^m) < n % 2^m` and
  `3^(# odd steps in first m iterates of n % 2^m) ≤ 2^m`, then `∃ k, f^[k] n < n`.
* `H2`: finite stopping time for integers in the two surviving mod-`2^18` bitmasks that escape
  every mod-`2^m` Terras parity-vector contraction.
-/

namespace OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Function OMA.S_opg_strange_series

/-- Terras parity-vector affine-descent theorem at arbitrary modulus `2^m`: if `n % 2^m` drops
after `m` accelerated steps with parity-vector slope `3 ^ (# odd steps) ≤ 2 ^ m`, then `n` has a
finite Collatz stopping time. -/
def H1 : Prop :=
  ∀ (T : ℕ → ℕ), (∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) →
    ∀ m n : ℕ, 1 < n →
      T^[m] (n % 2 ^ m) < n % 2 ^ m →
      3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card ≤ 2 ^ m →
      ∃ k : ℕ, f^[k] n < n

/-- Remaining mod-`2^18` subprogressions in classes `47` and `207 (mod 1024)` restricted to
integers escaping every mod-`2^m` Terras parity-vector contraction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    ((n % 1024 = 47 ∧ (0x41416111002171114141611120317111410120112031711100416111201141 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 207 ∧ (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c : ℕ).testBit ((n % 262144) / 1024) = true)) →
    (∀ m : ℕ,
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      ¬ (T^[m] (n % 2 ^ m) < n % 2 ^ m ∧
        3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card ≤ 2 ^ m)) →
    ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 →
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hterras hrem n hn hclass
  let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  by_cases h : ∃ m : ℕ, T^[m] (n % 2 ^ m) < n % 2 ^ m ∧
      3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card ≤ 2 ^ m
  · obtain ⟨m, hdrop, hslope⟩ := h
    exact hterras T (fun _ => rfl) m n hn hdrop hslope
  · exact hrem n hn hclass fun m hm => h ⟨m, hm⟩

end OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1
