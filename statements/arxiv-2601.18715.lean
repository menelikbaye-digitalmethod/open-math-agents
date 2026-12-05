import Mathlib

namespace OMA.S_arxiv_2601_18715

/-- Minimum excluded natural number (`mex`) of a finite set of natural numbers. -/
noncomputable def mex (A : Finset ℕ) : ℕ :=
  sInf {n : ℕ | n ∉ A}

/-- Nim-value of the additive sink subtraction game with move set `{m, m + δ, 2 * m + δ}`.
    Position `0` represents the infinite sink of non-positive positions (`≤ 0`), and `Nat`
    subtraction maps every move `x - s ≤ 0` into `0`. -/
noncomputable def sinkNim (m δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 =>
    if _hm : m = 0 then 0
    else
      mex {sinkNim m δ (x + 1 - m),
           sinkNim m δ (x + 1 - (m + δ)),
           sinkNim m δ (x + 1 - (2 * m + δ))}

/-- Nim-value of the classical additive wall subtraction game with move set
    `{m, m + δ, 2 * m + δ}`, where moves to negative positions are forbidden. -/
noncomputable def wallNim (m δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 =>
    if _hm : m = 0 then 0
    else
      let opts : Finset ℕ :=
        (if m ≤ x + 1 then {wallNim m δ (x + 1 - m)} else ∅) ∪
        (if m + δ ≤ x + 1 then {wallNim m δ (x + 1 - (m + δ))} else ∅) ∪
        (if 2 * m + δ ≤ x + 1 then {wallNim m δ (x + 1 - (2 * m + δ))} else ∅)
      mex opts

/-- Explicit period length formula from Theorem 1 of Bhagat–Larsson–Manabe–Yamashita
    (arXiv:2601.18715). -/
def additiveSinkPeriod (m δ : ℕ) : ℕ :=
  let d := δ % (2 * m)
  if d ≤ m then 3 * m + 2 * δ - d
  else m * (m + 2 * δ + d) / Nat.gcd m d

/-- Main Theorem (Theorem 1) and Corollary 2 of *Additive Sink Subtraction* (arXiv:2601.18715):
    For all `m, δ ≥ 1`, the additive sink subtraction game with move set `{m, m + δ, 2 * m + δ}`
    has a purely periodic nim-sequence on `x ≥ 1` with least period `p = additiveSinkPeriod m δ`;
    moreover, the wall subtraction outcomes satisfy
    `wallNim m δ x = 0 ↔ sinkNim m δ (x + (2 * m + δ) + 1) = 0`,
    and are therefore purely periodic with period `p`. -/
theorem main :
    ∀ m δ : ℕ, 1 ≤ m → 1 ≤ δ →
      let p := additiveSinkPeriod m δ
      0 < p ∧
      (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + p) = sinkNim m δ x) ∧
      (∀ q : ℕ, 0 < q → (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + q) = sinkNim m δ x) → p ≤ q) ∧
      (∀ x : ℕ, wallNim m δ x = 0 ↔ sinkNim m δ (x + (2 * m + δ) + 1) = 0) ∧
      (∀ x : ℕ, wallNim m δ (x + p) = 0 ↔ wallNim m δ x = 0) := by
  sorry

end OMA.S_arxiv_2601_18715
