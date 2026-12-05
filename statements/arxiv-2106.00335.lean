import Mathlib

/-!
# Chasing maximal pro-p Galois groups via 1-cyclotomicity

Source: https://arxiv.org/abs/2106.00335
Credit: @myonlinecode1988

C. Quadrelli, Chasing maximal pro-p Galois groups via 1-cyclotomicity (arXiv v8, 2024;
Mediterr. J. Math. 2024), Conjecture 1.5:

  Let (G, θ) be an oriented pro-p group, such that Im(θ) ⊆ 1 + 4ℤ₂ if p = 2.
  If (G, θ) is 1-cyclotomic, then the pro-p group G satisfies the 3-Massey vanishing property;
  if moreover G is finitely generated, then G satisfies the strong n-Massey vanishing property
  for every n ≥ 3.

The abstract states the second part without the finite generation hypothesis, but the paper
itself (right after Conjecture 1.5) records that this unrestricted version fails: by
Merkurjev–Scavia there are 1-cyclotomic oriented pro-2 groups with Im(θ) ⊆ 1 + 4ℤ₂ which are
not finitely generated and do not satisfy the strong 4-Massey vanishing property. The first
clause (3-Massey vanishing) was proved by Merkurjev–Scavia. We formalize the remaining open
clause: every finitely generated 1-cyclotomic oriented pro-p group (with torsion-free
orientation) satisfies the strong n-Massey vanishing property for every n ≥ 3.

Conventions (all cohomology is continuous cohomology of the profinite group with coefficients
in a finite discrete module):
* An orientation is a continuous homomorphism θ : G → 1 + pℤ_p ⊆ ℤ_pˣ; it is torsion-free if
  p is odd, or p = 2 and Im(θ) ⊆ 1 + 4ℤ₂.
* Since θ ≡ 1 mod p, G acts trivially on ℤ/p, so H¹(H, ℤ/p) = continuous homomorphisms
  H → ℤ/p and the coboundaries vanish. Hence surjectivity of
  H¹(H, ℤ_p(θ)/p^k) → H¹(H, ℤ/p) (reduction mod p) means: every continuous homomorphism
  χ : H → ℤ/p is the reduction mod p of a continuous 1-cocycle c : H → ℤ/p^k for the twisted
  action, c(ab) = c(a) + θ(a) c(b) (the cocycle convention of §2.5 of the paper).
* (G, θ) is Kummerian if this holds for every k ≥ 1; it is 1-cyclotomic if (H, θ|_H) is
  Kummerian for every (closed) subgroup H of G (§2.3; by Remark 2.3 this is equivalent to
  asking it for the open subgroups only).
* The cup product of α, β ∈ H¹(G, ℤ/p) is the class of the 2-cocycle (g, h) ↦ α(g) β(h); it
  vanishes iff that cocycle is the coboundary (g, h) ↦ f(g) + f(h) - f(gh) of a continuous
  1-cochain f : G → ℤ/p.
* By Dwyer's theorem, in the form of Proposition 6.2(ii) of the paper, the n-fold Massey
  product ⟨α₁, …, αₙ⟩ contains 0 iff there is a continuous homomorphism ρ from G to the group
  of unipotent upper-triangular (n+1)×(n+1) matrices over ℤ/p with ρ_{h,h+1} = α_h for
  h = 1, …, n. We use this as the meaning of 0 ∈ ⟨α₁, …, αₙ⟩ (matrix indices are 0-based in
  Lean, so the superdiagonal entry ρ_{h,h+1} is entry (h-1, h)).
* G satisfies the strong n-Massey vanishing property if for all α₁, …, αₙ ∈ H¹(G, ℤ/p) with
  α₁ ⌣ α₂ = α₂ ⌣ α₃ = ⋯ = α_{n-1} ⌣ αₙ = 0 one has 0 ∈ ⟨α₁, …, αₙ⟩ (§6.1).
-/

namespace OMA.S_arxiv_2106_00335

universe u

/-- The profinite group `G` is a pro-`p` group: every continuous finite quotient `G ⧸ N`
(`N` an open normal subgroup) is a `p`-group. -/
def IsProP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)

/-- `G` is finitely generated as a pro-`p` group (topologically finitely generated). -/
def IsTopologicallyFG (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤

/-- `θ` is a torsion-free orientation of `G`: a continuous homomorphism `G → 1 + pℤ_p`, with
image in `1 + 4ℤ₂` when `p = 2`. -/
def IsTorsionFreeOrientation (p : ℕ) [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (θ : G →* ℤ_[p]ˣ) : Prop :=
  Continuous θ ∧ (∀ g : G, (p : ℤ_[p]) ∣ (θ g : ℤ_[p]) - 1) ∧
    (p = 2 → ∀ g : G, (4 : ℤ_[p]) ∣ (θ g : ℤ_[p]) - 1)

/-- `(H, θ|_H)` is Kummerian: for every `k ≥ 1` the reduction map
`H¹(H, ℤ_p(θ)/p^k) → H¹(H, ℤ/p)` is surjective, i.e. every continuous homomorphism
`χ : H → ℤ/p` is the reduction mod `p` of a continuous twisted 1-cocycle
`c : H → ℤ/p^k`, `c(ab) = c(a) + θ(a) c(b)`. -/
def IsKummerianOn (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (θ : G →* ℤ_[p]ˣ) (H : Subgroup G) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ χ : H → ZMod p, Continuous χ → (∀ a b : H, χ (a * b) = χ a + χ b) →
    ∃ c : H → ZMod (p ^ k), Continuous c ∧
      (∀ a b : H, c (a * b) = c a + PadicInt.toZModPow k (θ a : ℤ_[p]) * c b) ∧
      ∀ a : H, ((c a).val : ZMod p) = χ a

/-- `(G, θ)` is 1-cyclotomic: `(H, θ|_H)` is Kummerian for every closed subgroup `H`. -/
def IsOneCyclotomic (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (θ : G →* ℤ_[p]ˣ) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → IsKummerianOn p θ H

/-- `χ` is an element of `H¹(G, ℤ/p)`: a continuous homomorphism `G → ℤ/p`. -/
def IsCharacter (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G] (χ : G → ZMod p) : Prop :=
  Continuous χ ∧ ∀ g h : G, χ (g * h) = χ g + χ h

/-- The cup product `α ⌣ β ∈ H²(G, ℤ/p)` vanishes: the 2-cocycle `(g, h) ↦ α(g) β(h)` is the
coboundary of a continuous 1-cochain `f`. -/
def CupProductVanishes (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G]
    (α β : G → ZMod p) : Prop :=
  ∃ f : G → ZMod p, Continuous f ∧ ∀ g h : G, α g * β h = f g + f h - f (g * h)

/-- The `n`-fold Massey product `⟨α₁, …, αₙ⟩` contains `0` (Dwyer, Proposition 6.2(ii) of the
paper): there is a continuous homomorphism `ρ` from `G` to the unipotent upper-triangular
`(n+1)×(n+1)` matrices over `ℤ/p` whose superdiagonal entries are `α₁, …, αₙ`. -/
def MasseyProductVanishes (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (α : Fin n → G → ZMod p) : Prop :=
  ∃ ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p),
    (∀ i j : Fin (n + 1), Continuous fun g => ρ g i j) ∧
    (∀ (g : G) (i j : Fin (n + 1)), j < i → ρ g i j = 0) ∧
    (∀ (g : G) (i : Fin (n + 1)), ρ g i i = 1) ∧
    ∀ (h : Fin n) (g : G), ρ g h.castSucc h.succ = α h g

/-- The strong `n`-Massey vanishing property: whenever `α₁, …, αₙ ∈ H¹(G, ℤ/p)` satisfy
`α_i ⌣ α_{i+1} = 0` for all consecutive indices, the Massey product `⟨α₁, …, αₙ⟩`
contains `0`. -/
def StrongMasseyVanishing (p : ℕ) (n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ α : Fin n → G → ZMod p, (∀ i, IsCharacter p (α i)) →
    (∀ i j : Fin n, j.val = i.val + 1 → CupProductVanishes p (α i) (α j)) →
    MasseyProductVanishes p n α

/-- Quadrelli, Conjecture 1.5 (second clause): if `(G, θ)` is a 1-cyclotomic oriented pro-`p`
group with `Im(θ) ⊆ 1 + 4ℤ₂` when `p = 2`, and `G` is finitely generated, then `G` satisfies the
strong `n`-Massey vanishing property for every `n ≥ 3`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      IsProP p G → ∀ θ : G →* ℤ_[p]ˣ, IsTorsionFreeOrientation p θ →
        IsOneCyclotomic p θ → IsTopologicallyFG G →
          ∀ n : ℕ, 3 ≤ n → StrongMasseyVanishing p n G := by
  sorry

end OMA.S_arxiv_2106_00335
