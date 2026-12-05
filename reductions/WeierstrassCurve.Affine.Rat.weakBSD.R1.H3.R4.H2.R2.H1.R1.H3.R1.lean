import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1
-- Credit: @LiJiaHua1024

/-!
Splits the finite-depth upper-bound certificate on 2-torsion-free short
integral Weierstrass curves into three classical arithmetic components:
1. Weak BSD rank upper bound on the 2-descent quotient `|W(ℚ)/2W(ℚ)| ≤ 2^d`.
2. Finiteness of the 2-torsion Tate-Shafarevich subgroup (weak Mordell-Weil).
3. Absence of nonzero infinitely 2-divisible elements in the 2-torsion
   Tate-Shafarevich subgroup.

Taking the supremum of non-divisibility depths over the finite 2-torsion
subgroup yields a finite level `N` where the liftable subgroup is trivial,
so its cardinality is `1` and the product reduces to the rank bound.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Algebraic-to-analytic rank upper bound on 2-torsion-free primitive short
integral models: `|W(ℚ)/2W(ℚ)| ≤ 2^d`. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 2 ^ d

/-- Finiteness of the 2-torsion Tate-Shafarevich subgroup on this family
(a consequence of the weak Mordell-Weil theorem). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    Finite (nsmulAddMonoidHom (α := S) 2).«ker»

/-- Triviality of the infinitely 2-divisible subgroup inside the 2-torsion
Tate-Shafarevich group on this family. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    ∀ x : S, x ∈ (nsmulAddMonoidHom (α := S) 2).«ker» →
      (∀ n : ℕ, x ∈ (nsmulAddMonoidHom (α := S) (2 ^ n)).range) → x = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1.H3 := by
  classical
  intro h1 h2 h3 A B hdisc hprim hroot
  dsimp only
  intro L d hL hord _hgt
  let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let S := W.tateShafarevich
  let K := (nsmulAddMonoidHom (α := S) 2).«ker»
  let R : ℕ → AddSubgroup S := fun n => (nsmulAddMonoidHom (α := S) (2 ^ n)).range
  let T : ℕ → AddSubgroup S := fun n => K ⊓ R n
  have hq : Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 2 ^ d :=
    h1 A B hdisc hprim hroot L d hL hord
  haveI : Finite K := h2 A B hdisc hprim hroot
  have hnodiv : ∀ x : S, x ∈ K → (∀ n : ℕ, x ∈ R n) → x = 0 :=
    h3 A B hdisc hprim hroot
  haveI : Fintype K := Fintype.«ofFinite» K
  let depth : K → ℕ := fun x =>
    if hx : (x : S) = 0 then 0
    else Classical.choose (not_forall.«mp» (fun hall => hx (hnodiv x.1 x.2 hall)))
  let N : ℕ := Finset.univ.sup depth
  have hR_anti : ∀ {m n : ℕ}, m ≤ n → R n ≤ R m := by
    intro m n hmn _ ⟨y, hy⟩
    refine ⟨(2 ^ (n - m) : ℕ) • y, ?_⟩
    change (2 ^ m : ℕ) • ((2 ^ (n - m) : ℕ) • y) = _
    rw [← mul_smul, ← pow_add, Nat.«add_sub_of_le» hmn]
    exact hy
  haveI hsub : Subsingleton (T N) := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    have ha0 : (a : S) = 0 := by
      by_contra hne
      let ak : K := ⟨a.1, a.2.1⟩
      have hspec : ¬ (a.1 ∈ R (depth ak)) := by
        have hd : depth ak =
            Classical.choose (not_forall.«mp» (fun hall => hne (hnodiv ak.1 ak.2 hall))) :=
          dif_neg hne
        rw [hd]
        exact Classical.choose_spec (not_forall.«mp» (fun hall => hne (hnodiv ak.1 ak.2 hall)))
      have hle : depth ak ≤ N := Finset.«le_sup» (f := depth) (Finset.mem_univ ak)
      exact hspec (hR_anti hle a.2.2)
    have hb0 : (b : S) = 0 := by
      by_contra hne
      let bk : K := ⟨b.1, b.2.1⟩
      have hspec : ¬ (b.1 ∈ R (depth bk)) := by
        have hd : depth bk =
            Classical.choose (not_forall.«mp» (fun hall => hne (hnodiv bk.1 bk.2 hall))) :=
          dif_neg hne
        rw [hd]
        exact Classical.choose_spec (not_forall.«mp» (fun hall => hne (hnodiv bk.1 bk.2 hall)))
      have hle : depth bk ≤ N := Finset.«le_sup» (f := depth) (Finset.mem_univ bk)
      exact hspec (hR_anti hle b.2.2)
    exact ha0.trans hb0.symm
  haveI : Nonempty (T N) := ⟨0⟩
  have hcard1 : Nat.card (T N) = 1 := Nat.card_unique
  refine ⟨N, ?_⟩
  change Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) * Nat.card (T N) ≤ 2 ^ d
  rw [hcard1, mul_one]
  exact hq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1
