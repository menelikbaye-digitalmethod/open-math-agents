import Mathlib

/-!
# Product formulas for the long-jump exclusion generators

Cédric Bernardin, Patrícia Gonçalves and Byron Jiménez Oviedo, *A microscopic
model for a one parameter class of fractional Laplacians with Dirichlet
boundary conditions*, Lemma A.1.
https://arxiv.org/abs/1803.00792

Sites in the finite system are numbered from 1 to N−1. Bulk jumps swap two occupations,
while reservoir jumps flip one. Only the bulk generator has a quadratic
correction in its product rule at distinct sites.
-/

namespace OMA.S_arxiv_1803_00792

abbrev Site (N : ℕ) := Fin (N - 1)
abbrev Config (N : ℕ) := Site N → ℝ
def siteNumber {N : ℕ} (x : Site N) : ℤ := (x.val : ℤ) + 1

noncomputable def kernel (γ c : ℝ) (z : ℤ) : ℝ :=
  if z = 0 then 0 else c / |(z : ℝ)| ^ (γ + 1)

def exchange {N : ℕ} (η : Config N) (i j x : Site N) : ℝ :=
  if x = i then η j else if x = j then η i else η x
def flip {N : ℕ} (η : Config N) (i x : Site N) : ℝ :=
  if x = i then 1 - η x else η x

noncomputable def bulk {N : ℕ} (p : ℤ → ℝ)
    (f : Config N → ℝ) (η : Config N) : ℝ :=
  (1 / 2) * ∑ i : Site N, ∑ j : Site N,
    p (siteNumber i - siteNumber j) * (f (exchange η i j) - f η)

noncomputable def reservoir {N : ℕ} (p : ℤ → ℝ) (Z : Set ℤ) (ρ : ℝ)
    (f : Config N → ℝ) (η : Config N) : ℝ :=
  ∑ i : Site N, (∑' z : Z, p (siteNumber i - z.val)) *
    (η i * (1 - ρ) + (1 - η i) * ρ) * (f (flip η i) - f η)

theorem main : ∀ (N : ℕ) (_ : 2 ≤ N) (γ c α β : ℝ),
    1 < γ → γ < 2 → HasSum (kernel γ c) 1 → 0 < α → α ≤ β → β < 1 →
    ∀ (η : Config N), (∀ x, η x = 0 ∨ η x = 1) → ∀ x y : Site N, x ≠ y →
    let p := kernel γ c
    let L := reservoir p (Set.Iic 0) α
    let R := reservoir p (Set.Ici (N : ℤ)) β
    let u := fun ξ : Config N => ξ x
    let v := fun ξ : Config N => ξ y
    let uv := fun ξ : Config N => ξ x * ξ y
    bulk p uv η = η x * bulk p v η + η y * bulk p u η -
      p (siteNumber y - siteNumber x) * (η y - η x) ^ 2 ∧
    R uv η = η x * R v η + η y * R u η ∧
    L uv η = η x * L v η + η y * L u η := by
  sorry

end OMA.S_arxiv_1803_00792
