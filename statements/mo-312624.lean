import Mathlib
/-! # Comparison of two ℓ-adic Galois representations
https://mathoverflow.net/questions/312624

A sufficient condition: on a subgroup the representations are integrally conjugate,
and its image spans the full matrix algebra integrally.
-/
namespace OMA.S_mo_312624
abbrev G := Field.absoluteGaloisGroup ℚ
abbrev Mat (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) (PadicInt p)
abbrev GLine (p n : ℕ) [Fact p.Prime] := (Mat p n)ˣ
abbrev Rep (p n : ℕ) [Fact p.Prime] := G →* GLine p n
noncomputable def irr {p n : ℕ} [Fact p.Prime] (r : Rep p n) : Prop :=
  ∀ V : Submodule (Padic p) (Fin n → Padic p),
    (∀ g v, v ∈ V → (((r g : Mat p n).map (fun x => (x : Padic p))).mulVec v) ∈ V) → V = ⊥ ∨ V = ⊤
def cong {p : ℕ} [Fact p.Prime] (k : ℕ) (x y : PadicInt p) : Prop :=
  (p : PadicInt p)^k ∣ x-y
def traces {p n : ℕ} [Fact p.Prime] (r s : Rep p n) (k : ℕ) : Prop :=
  ∀ g, cong k (r g : Mat p n).trace (s g : Mat p n).trace
noncomputable def conjM {p n : ℕ} [Fact p.Prime] (u : GLine p n) (x : GLine p n) : Mat p n := ↑(u*x*u⁻¹)
def equivAt {p n : ℕ} [Fact p.Prime] (r s : Rep p n) (k : ℕ) : Prop :=
  ∃ u : GLine p n, ∀ g i j, cong k ((r g : Mat p n) i j) (conjM u (s g) i j)
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ r s : Rep p n,
    (∀ i j, Continuous (fun g => (r g : Mat p n) i j)) →
    (∀ i j, Continuous (fun g => (s g : Mat p n) i j)) → irr r → irr s →
    (¬ ∃ u : GLine p n, ∀ g, (r g : Mat p n) = conjM u (s g)) →
    (∃ (H : Subgroup G) (u : GLine p n), (∀ h ∈ H, (r h : Mat p n) = conjM u (s h)) ∧
      Submodule.span (PadicInt p) ((fun g => (r g : Mat p n)) '' (H : Set G)) = ⊤) →
    ∀ a b, IsGreatest {k | traces r s k} a → IsGreatest {k | equivAt r s k} b → b = a := by sorry
end OMA.S_mo_312624
