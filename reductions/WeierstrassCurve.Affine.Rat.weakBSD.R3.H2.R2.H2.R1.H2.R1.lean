import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
import Mathlib

/-! A primitive triangle gives infinitely many rational affine points. The even and
odd Coates–Wiles theorems then force the central L-value to vanish. The first
hypothesis connects that central value to the explicit Gaussian certificate.
The even hypothesis is the statement from the shared Tunnell reduction, PR 1578.
The odd extension and complete modular proof are in commit
d33ffd935af6e5d4413d3bfcfd140a7c22b4ff0a on the minimumnz research branch. -/

open scoped BigOperators
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
  let cusp := fun (r : ℚ) ↦
    (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0
  ∀ n : ℕ, Squarefree n → symbol n ≠ 0 →
    (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) ∧
      ∃ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) ∧ L 1 ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 2 →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
    ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0

def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) → 2 < n →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
    ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0

def H4 : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ r s w : ℤ, 0 < s → s < r → Odd (r-s) →
    r*s*(r-s)*(r+s) = (n : ℤ)*w^2 →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro normalize evenCW oddCW points n hn outside r s w hs hr _ hpar he
  by_contra nonzero
  obtain ⟨classes,L,hL,hv⟩ := normalize n hn nonzero
  have inf := points n hn.ne_zero r s w hs hr hpar he
  have hn1 : n ≠ 1 := by rintro rfl; simp at outside
  rcases classes with h | h | h
  · exact hv (oddCW n hn (Or.inl h) (by omega) inf L hL)
  · exact hv (evenCW n hn h inf L hL)
  · exact hv (oddCW n hn (Or.inr h) (by omega) inf L hL)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
