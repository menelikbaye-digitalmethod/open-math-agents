import Mathlib

/-!
# The dihedral subgroups K^(n) and K^(2n) of PB₃ coincide for odd n (Proposition 3.4)

Source: arXiv:2405.11725, Ivan Bortnovskyi, Vasily A. Dolgushev, Borys Holikov, Vadym Pashkovskyi,
"Accessing non-abelian quotients of the Grothendieck-Teichmueller group via elementary tools",
Proposition 3.4.

This file formalizes a PROVEN result of the paper (Proposition 3.4), not the catalogue's open
conjecture. The catalogue sentence is: "Finally, we conjecture that the natural homomorphism from
$G_Q$ to the finite group $GTSh(K, K)$ is surjective for every object $K$ of the dihedral poset."

Setting of the paper (verbatim).
* "x12 := σ1², x23 := σ2², c := (σ1σ2σ1)² [...] It is known [19, Section 1.3] that ⟨x12, x23⟩ is
  isomorphic to the free group F2 on two generators, and PB3 ≅ ⟨x12, x23⟩ × ⟨c⟩. In this paper,
  we tacitly identify F2 with the subgroup ⟨x12, x23⟩ ≤ PB3".
* "Let n ∈ Z≥3 and Dn := ⟨ r, s | r^n, s², srs⁻¹r ⟩. We start with the group homomorphism
  ψn : PB3 → Dn³ defined by the formulas: ψn(x12) := (r, s, s), ψn(x23) := (rs, r, rs),
  ψn(c) := (1, 1, 1). We set K^(n) := ker(ψn)".

Proposition 3.4 (verbatim). "For every odd integer n ≥ 3, we have K^(n) = K^(2n)."

Translation choices:
* `PB3` is modelled, as in the paper, by `⟨x12, x23⟩ × ⟨c⟩ ≅ F2 × ℤ`, i.e. the group
  `FreeGroup (Fin 2) × Multiplicative ℤ`, with `x12 = of 0`, `x23 = of 1` and `c` the generator
  `ofAdd 1` of the second factor.
* `Dn` is Mathlib's `DihedralGroup n` with `r = r 1` and `s = sr 0` (these satisfy `r^n = 1`,
  `s² = 1`, `s r s⁻¹ r = 1` and generate it). `ψn` is the homomorphism determined by the paper's
  formulas: on the free factor it is `FreeGroup.lift` of `x12 ↦ (r, s, s)`, `x23 ↦ (rs, r, rs)`,
  and it is trivial on `⟨c⟩`.
* `K^(n) = K^(2n)` is stated as equality of the two kernels (as subgroups of `PB3`).
-/

namespace OMA.S_arxiv_2405_11725

/-- The paper's `ψn` on the free factor `⟨x12, x23⟩ = F2`. -/
def ψF (n : ℕ) : FreeGroup (Fin 2) →* DihedralGroup n × DihedralGroup n × DihedralGroup n :=
  FreeGroup.lift fun i =>
    if i = 0 then (DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 0)
    else (DihedralGroup.r 1 * DihedralGroup.sr 0, DihedralGroup.r 1,
      DihedralGroup.r 1 * DihedralGroup.sr 0)

/-- The paper's `ψn : PB3 = ⟨x12, x23⟩ × ⟨c⟩ → Dn³` (trivial on `⟨c⟩`). -/
def ψ (n : ℕ) :
    FreeGroup (Fin 2) × Multiplicative ℤ →* DihedralGroup n × DihedralGroup n × DihedralGroup n :=
  (ψF n).comp (MonoidHom.fst _ _)

/-- Proposition 3.4 of arXiv:2405.11725. -/
theorem main : ∀ n : ℕ, 3 ≤ n → Odd n → (ψ n).ker = (ψ (2 * n)).ker := by
  sorry

end OMA.S_arxiv_2405_11725
