import Mathlib

/-!
# Exact membership of a binary vector in a real affine span

Source: https://mathoverflow.net/questions/134092
Credit: @strickvl

Choose the first generator as affine origin b, and let a contain the
remaining r generators. A real affine combination is b + sum c j (a j - b).
Flip coordinates whose origin bit is one. Group coordinates by the resulting
r-bit row profile. The right-hand side must be constant on each profile.
Only the profiles present in the input require equations, at most 2^r.
The equivalence works also if generators repeat or are dependent.
-/

namespace OMA.S_mo_134092

def bit (v : Bool) : ℝ := if v then 1 else 0

def flip (b x : Bool) : Bool := b != x

def profile {D r : ℕ} (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (i : Fin D) : Fin r → Bool := fun j => flip (b i) (a j i)

def affineMember {D r : ℕ} (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (y : Fin D → Bool) : Prop :=
  ∃ c : Fin r → ℝ, ∀ i, bit (y i) = bit (b i) +
    ∑ j, c j * (bit (a j i) - bit (b i))

def profileTest {D r : ℕ} (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (y : Fin D → Bool) : Prop :=
  ∃ (t : (Fin r → Bool) → Bool) (c : Fin r → ℝ),
    (∀ i, t (profile b a i) = flip (b i) (y i)) ∧
    ∀ p ∈ Set.range (profile b a), bit (t p) = ∑ j, c j * bit (p j)

theorem main : ∀ D r : ℕ, ∀ (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (y : Fin D → Bool), affineMember b a y ↔ profileTest b a y := by
  sorry

end OMA.S_mo_134092
