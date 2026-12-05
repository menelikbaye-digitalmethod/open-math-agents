import Mathlib

/-!
# OEIS A011946

Number of Barlow packings with group `P6_3/mmc(S)` that repeat after `4n` layers.
Equivalently (`_Paul D. Hanna_`, Dec 21 2016), `a(n) = n * A000048(n)`, where `A000048(n)` is the
number of `n`-bead binary necklaces of primitive period `n` when turning over is not allowed but the
two colors can be interchanged.

OEIS offset: `1,2`.
First terms (`n = 1, 2, 3, ...`):
`1, 2, 3, 8, 15, 30, 63, 128, 252, 510, 1023, 2040, 4095, 8190, 16365, 32768, 65535, ...`

Conjectures in OEIS A011946:
1. Conjecture (R. J. Mathar, Sep 14 2011): Mobius transform of `A127804`, where `A127804` (offset 0)
   is defined by `A127804(2k) = 2^(2k)` and `A127804(2k + 1) = 2^(2k + 1) + A127804(k)`.
   Explicitly, for all `n ≥ 1`,
   `A011946(n) = ∑_{d ∣ n} μ(d) * A127804(n / d - 1)`.
2. Conjecture (R. J. Mathar, Apr 15 2024): `a(n) = A045683(2n)` for all `n ≥ 1`, where `A045683(m)`
   is the number of `2m`-bead balanced binary necklaces of fundamental period `2m` which are
   equivalent (under rotation) to their reverse, complement, and reversed complement.
-/

namespace OMA.S_oeis_a011946

/-- Rotate a circular binary word of length `L` by `k` positions. -/
def rotWord {L : ℕ} (k : ZMod L) (w : ZMod L → Bool) : ZMod L → Bool :=
  fun i => w (i + k)

/-- Complement (swap the two colors of) a circular binary word of length `L`. -/
def compWord {L : ℕ} (w : ZMod L → Bool) : ZMod L → Bool :=
  fun i => !w i

/-- Reverse a circular binary word of length `L`. -/
def revWord {L : ℕ} (w : ZMod L → Bool) : ZMod L → Bool :=
  fun i => w (-i)

/-- A circular binary word of length `L` has primitive (fundamental) period `L` if no nontrivial
rotation fixes it. -/
def HasPrimitivePeriod (L : ℕ) (w : ZMod L → Bool) : Prop :=
  ∀ k : ZMod L, rotWord k w = w → k = 0

/-- Equivalence of circular binary words under rotation alone (necklaces). -/
def rotEquiv (L : ℕ) (w₁ w₂ : ZMod L → Bool) : Prop :=
  ∃ k : ZMod L, rotWord k w₁ = w₂

/-- Equivalence of circular binary words under rotation and color swap. -/
def rotCompEquiv (L : ℕ) (w₁ w₂ : ZMod L → Bool) : Prop :=
  ∃ (k : ZMod L) (b : Bool), (if b then compWord (rotWord k w₁) else rotWord k w₁) = w₂

/-- `rotSetoid L` is the setoid of `L`-bead binary necklaces (words modulo rotation). -/
def rotSetoid (L : ℕ) : Setoid (ZMod L → Bool) where
  r := rotEquiv L
  iseqv :=
    { refl := fun w => ⟨0, by funext i; simp [rotWord]⟩
      symm := fun ⟨k, hk⟩ => ⟨-k, by funext i; rw [← hk]; simp [rotWord]⟩
      trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ⟨k₂ + k₁, by
        funext i; rw [← hk₂, ← hk₁]; simp [rotWord, add_assoc]⟩ }

/-- `rotCompSetoid L` is the setoid of `L`-bead binary necklaces up to color interchange. -/
def rotCompSetoid (L : ℕ) : Setoid (ZMod L → Bool) where
  r := rotCompEquiv L
  iseqv :=
    { refl := fun w => ⟨0, false, by funext i; simp [rotWord]⟩
      symm := fun ⟨k, b, h⟩ => ⟨-k, b, by
        funext i
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · rw [← h]; simp [rotWord]
        · rw [← h]; simp [compWord, rotWord]⟩
      trans := fun ⟨k₁, b₁, h₁⟩ ⟨k₂, b₂, h₂⟩ => ⟨k₂ + k₁, xor b₁ b₂, by
        funext i
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
          Bool.xor_true] at h₁ h₂ ⊢
        · rw [← h₂, ← h₁]; simp [rotWord, add_assoc]
        · rw [← h₂, ← h₁]; simp [compWord, rotWord, add_assoc]
        · rw [← h₂, ← h₁]; simp [compWord, rotWord, add_assoc]
        · rw [← h₂, ← h₁]; simp [compWord, rotWord, add_assoc]⟩ }

/-- `A000048 n`: number of `n`-bead 2-color necklaces of primitive period `n` up to rotation and
color interchange (for `n ≥ 1`). -/
noncomputable def A000048 (n : ℕ) : ℕ :=
  Nat.card {q : Quotient (rotCompSetoid n) // ∃ w : ZMod n → Bool, ⟦w⟧ = q ∧ HasPrimitivePeriod n w}

/-- `A011946 n`: `n * A000048 n` (the number of Barlow packings with group `P6_3/mmc(S)` repeating
after `4n` layers). -/
noncomputable def A011946 (n : ℕ) : ℕ :=
  n * A000048 n

/-- `A127804` (offset 0): `a(2k) = 2^(2k)`, `a(2k + 1) = 2^(2k + 1) + a(k)`. -/
def A127804 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 0 then 2 ^ (n + 1)
    else 2 ^ (n + 1) + A127804 ((n + 1) / 2)

/-- A `2m`-bead binary word is balanced if exactly `m` beads have color `true`. -/
def IsBalanced (m : ℕ) (w : ZMod (2 * m) → Bool) : Prop :=
  Nat.card {i : ZMod (2 * m) // w i = true} = m

/-- `A045683 m`: number of `2m`-bead balanced binary necklaces of fundamental period `2m` which are
equivalent (under rotation) to their reverse, complement, and reversed complement. -/
noncomputable def A045683 (m : ℕ) : ℕ :=
  Nat.card
    {q : Quotient (rotSetoid (2 * m)) //
      ∃ w : ZMod (2 * m) → Bool,
        ⟦w⟧ = q ∧
        IsBalanced m w ∧
        HasPrimitivePeriod (2 * m) w ∧
        rotEquiv (2 * m) w (revWord w) ∧
        rotEquiv (2 * m) w (compWord w) ∧
        rotEquiv (2 * m) w (revWord (compWord w))}

/-- Both OEIS A011946 conjectures (R. J. Mathar):
1. `A011946` is the Mobius transform of `A127804` (shifted to 1-based indexing).
2. `A011946(n) = A045683(2n)` for all `n ≥ 1`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (A011946 n : ℤ) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (A127804 (n / d - 1) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → A011946 n = A045683 (2 * n)) := by
  sorry

end OMA.S_oeis_a011946
