import Mathlib

/-!
# A032247: DHK[ 6 ] (bracelet, identity, unlabeled, 6 parts) transform of 1,1,1,1,...

Source: https://oeis.org/A032247
Credit: @CydeWeys

Here a(n) is the number of aperiodic bracelets with k = 6 black beads and n - 6 white beads
that have no reflection symmetry. We formalize the conjecture / formula of Petros Hadjicostas
using Herbert Kociemba's generating function gf(k, x) from A008804 and A032246:
  gf(k, x) = (x^k / 2) * ((1 / k) * Sum_{d | k} phi(d) / (1 - x^d)^(k / d)
              - (1 + x) / (1 - x^2)^(k / 2 + 1))
and Sum_{n >= 1} a(n) * x^n = gf(6, x) - gf(3, x^2).
-/

namespace OMA.S_oeis_a032247

def dihedralActZMod (n : ℕ) : DihedralGroup n → ZMod n → ZMod n
  | DihedralGroup.r i, x => x - i
  | DihedralGroup.sr i, x => i - x

instance instMulActionZMod (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul := dihedralActZMod n
  one_smul x := by
    change dihedralActZMod n (DihedralGroup.r 0) x = x
    simp [dihedralActZMod]
  mul_smul g₁ g₂ x := by
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        change dihedralActZMod n (DihedralGroup.r (i + j)) x =
          dihedralActZMod n (DihedralGroup.r i) (dihedralActZMod n (DihedralGroup.r j) x)
        simp [dihedralActZMod]; ring
      | sr j =>
        change dihedralActZMod n (DihedralGroup.sr (j - i)) x =
          dihedralActZMod n (DihedralGroup.r i) (dihedralActZMod n (DihedralGroup.sr j) x)
        simp [dihedralActZMod]; ring
    | sr i =>
      cases g₂ with
      | r j =>
        change dihedralActZMod n (DihedralGroup.sr (i + j)) x =
          dihedralActZMod n (DihedralGroup.sr i) (dihedralActZMod n (DihedralGroup.r j) x)
        simp [dihedralActZMod]; ring
      | sr j =>
        change dihedralActZMod n (DihedralGroup.r (j - i)) x =
          dihedralActZMod n (DihedralGroup.sr i) (dihedralActZMod n (DihedralGroup.sr j) x)
        simp [dihedralActZMod]; ring

def BlackSubset (n k : ℕ) : Type := {S : Finset (ZMod n) // S.card = k}

instance instMulActionBlackSubset (n k : ℕ) :
    MulAction (DihedralGroup n) (BlackSubset n k) where
  smul g S := ⟨S.1.image (fun x => g • x), by
    rw [Finset.card_image_of_injective]
    · exact S.2
    · intro x y hxy
      simpa using congrArg (fun z => g⁻¹ • z) hxy⟩
  one_smul S := by
    apply Subtype.ext
    ext x
    change x ∈ S.1.image (fun y => (1 : DihedralGroup n) • y) ↔ x ∈ S.1
    simp
  mul_smul g₁ g₂ S := by
    apply Subtype.ext
    ext x
    change x ∈ S.1.image (fun y => (g₁ * g₂) • y) ↔
      x ∈ (S.1.image (fun y => g₂ • y)).image (fun z => g₁ • z)
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₂ • y, ⟨y, hy, rfl⟩, (mul_smul g₁ g₂ y).symm⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, mul_smul g₁ g₂ y⟩

def IsAperiodicOrbit {n k : ℕ}
    (q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))) : Prop :=
  ∀ S : BlackSubset n k, ⟦S⟧ = q → ∀ i : ZMod n, i ≠ 0 → DihedralGroup.r i • S ≠ S

def HasNoReflection {n k : ℕ}
    (q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))) : Prop :=
  ∀ S : BlackSubset n k, ⟦S⟧ = q → ∀ i : ZMod n, DihedralGroup.sr i • S ≠ S

noncomputable def a (n : ℕ) : ℕ :=
  if hn : n = 0 then 0 else
    haveI : NeZero n := ⟨hn⟩
    Nat.card {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)) //
      IsAperiodicOrbit q ∧ HasNoReflection q}

noncomputable def gf (k : ℕ) (x : PowerSeries ℚ) : PowerSeries ℚ :=
  x ^ k * PowerSeries.C (1 / 2 : ℚ) *
    (PowerSeries.C (1 / (k : ℚ)) *
        ∑ d ∈ Nat.divisors k, PowerSeries.C (Nat.totient d : ℚ) * ((1 - x ^ d) ^ (k / d))⁻¹ -
      (1 + x) * ((1 - x ^ 2) ^ (k / 2 + 1))⁻¹)

theorem main : ∀ n : ℕ,
    (a n : ℚ) = (gf 6 PowerSeries.X - gf 3 (PowerSeries.X ^ 2)).coeff n := by
  sorry

end OMA.S_oeis_a032247
