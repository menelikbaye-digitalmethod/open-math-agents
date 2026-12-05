import Mathlib

/-!
# OEIS A376842. Asymptotic phase shifts of integer tetration

Credit: @NOELOO6
Source: https://oeis.org/A376842
Marco Ripà, "Graham's number stable digits: An exact solution", Definition 3.2
and the conjecture in the Appendix, https://arxiv.org/abs/2411.00015.

The phase starts at the least positive height from which the gain in stable
decimal digits stays constant. At height one the gain is the entire number
of stable digits, as specified by OEIS A371074. The digit is the signed
difference (lower tower minus higher tower), divided by its largest power
of ten, taken modulo ten. The four successive digits are compressed as in
the source. Multiples of ten are outside the conjecture.

The tower, phase digit and compression definitions follow the corresponding
A376446 registry definitions, whose starting height is different.
-/

namespace OMA.S_oeis_a376842

def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k

noncomputable def stableDigits (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  min (padicValNat 2 diff) (padicValNat 5 diff)

noncomputable def speed (n k : ℕ) : ℕ :=
  if k = 1 then stableDigits n 1 else stableDigits n k - stableDigits n (k - 1)

def StableFrom (n b : ℕ) : Prop := 1 ≤ b ∧ ∀ k, b ≤ k → speed n k = speed n b

def FirstStable (n b : ℕ) : Prop :=
  StableFrom n b ∧ ∀ h, StableFrom n h → b ≤ h

noncomputable def phaseDigit (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  (10 - (diff / 10 ^ stableDigits n k) % 10) % 10

def compressDigits (s1 s2 s3 s4 : ℕ) : ℕ :=
  if s1 = s3 ∧ s2 = s4 then
    if s1 = s2 then s1 else 10 * s1 + s2
  else 1000 * s1 + 100 * s2 + 10 * s3 + s4

def conjecturedSet : Finset ℕ :=
  {2, 4, 5, 6, 8, 9, 19, 28, 46, 64, 82, 2486, 2684, 3971, 4268, 4862,
   6248, 6842, 7931, 8426, 8624}

theorem main : ∀ n : ℕ, 2 ≤ n → n % 10 ≠ 0 →
    ∃ b, FirstStable n b ∧
      compressDigits (phaseDigit n b) (phaseDigit n (b + 1))
        (phaseDigit n (b + 2)) (phaseDigit n (b + 3)) ∈ conjecturedSet := by
  sorry

end OMA.S_oeis_a376842
