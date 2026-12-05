import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Embedding a Frobenius group into a bigger Frobenius group (Question 1)

Source: https://mathoverflow.net/questions/495690

Formalization of Question 1 of MathOverflow 495690:
Let `p, q` be distinct primes with `p > 2`, `G` a Frobenius group with Frobenius kernel
`K ∈ Syl_q(G)` and cyclic Frobenius complement `P` of order `p`. Let `V := A / B` be a
chief factor of `G` in `K` of dimension `d := dim_{F_q}(V)`. Let
`π = {r ∈ π(q^d - 1) | r ≥ p}` and let `C` be a Hall `π`-subgroup of `(End_{F_q[P]}(V))ˣ`
(cyclic). Can `G` be embedded in a Frobenius group `G_hat` with kernel `K_hat` (isomorphic
image of `K`) and complement isomorphic to `C`?
-/

namespace OMA.S_mo_495690

/-- A finite group `G` is a Frobenius group with Frobenius kernel `K` and Frobenius
complement `P`. -/
def IsFrobeniusGroupWith (G : Type) [Group G] [Fintype G]
    (K P : Subgroup G) : Prop :=
  K.Normal ∧ 1 < Nat.card K ∧ 1 < Nat.card P ∧
  Disjoint K P ∧ K ⊔ P = ⊤ ∧
  ∀ g : G, g ∉ P → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1

/-- `A / B` is a chief factor of `G` contained in `K`. -/
def IsChiefFactorIn (G : Type) [Group G] (K A B : Subgroup G) : Prop :=
  B ≤ A ∧ A ≤ K ∧ A.Normal ∧ B.Normal ∧ B < A ∧
  ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A

/-- `ρ : P →* (Module.End (ZMod q) V)ˣ` is the `F_q[P]`-representation on `V ≃* A / B`
induced by conjugation of `P` on `A / B`. -/
def IsChiefFactorRep {G : Type} [Group G] (P A B : Subgroup G) [B.Normal]
    (q : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod q) V]
    (ρ : P →* (Module.End (ZMod q) V)ˣ)
    (e : Multiplicative V ≃* (A ⧸ B.subgroupOf A)) : Prop :=
  ∀ (x : P) (v : V) (a : A),
    QuotientGroup.mk a = e (Multiplicative.ofAdd v) →
    ∀ hx : x.1 * a.1 * x.1⁻¹ ∈ A,
      QuotientGroup.mk ⟨x.1 * a.1 * x.1⁻¹, hx⟩ =
        e (Multiplicative.ofAdd ((ρ x).1 v))

/-- The prime set `π = {r prime | r ∣ (q^d - 1) ∧ p ≤ r}`. -/
def IsPiPrime (p q d r : ℕ) : Prop :=
  r.Prime ∧ r ∣ (q ^ d - 1) ∧ p ≤ r

/-- `C` is a Hall `π`-subgroup of `U`. -/
def IsHallPiSubgroup {U : Type*} [Group U]
    (π : ℕ → Prop) (C : Subgroup U) : Prop :=
  (∀ r : ℕ, r.Prime → r ∣ Nat.card C → π r) ∧
  (∀ r : ℕ, r.Prime → r ∣ C.index → ¬ π r)

/-- Question 1 of MathOverflow 495690: every such Frobenius group `G` embeds into a Frobenius
group `G_hat` with kernel `K_hat = ι(K)` and complement isomorphic to `C`. -/
theorem main :
    ∀ (p q : ℕ), p.Prime → q.Prime → [Fact q.Prime] → p ≠ q → 2 < p →
    ∀ (G : Type) [Group G] [Fintype G] (K P : Subgroup G),
      IsFrobeniusGroupWith G K P →
      (∃ S : Sylow q G, (S : Subgroup G) = K) →
      IsCyclic P → Nat.card P = p →
      ∀ (A B : Subgroup G) [B.Normal], IsChiefFactorIn G K A B →
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod q) V] [Finite V]
        (ρ : P →* (Module.End (ZMod q) V)ˣ)
        (e : Multiplicative V ≃* (A ⧸ B.subgroupOf A)),
        IsChiefFactorRep P A B q V ρ e →
        ∀ (C : Subgroup (Subgroup.centralizer (Set.range ρ))),
          IsHallPiSubgroup (IsPiPrime p q (Module.finrank (ZMod q) V)) C →
          IsCyclic C →
          ∃ (G_hat : Type) (_ : Group G_hat) (_ : Fintype G_hat)
            (K_hat C_hat : Subgroup G_hat) (ι : G →* G_hat),
            Function.Injective ι ∧
            IsFrobeniusGroupWith G_hat K_hat C_hat ∧
            Subgroup.map ι K = K_hat ∧
            Nonempty (C_hat ≃* C) := by
  sorry

end OMA.S_mo_495690
