import Mathlib

/-!
# Rationality of a torsion point from two of its multiples

Source: https://arxiv.org/abs/2311.07740 (Abbey Bourdon, Sachi Hashimoto, Timo Keller,
Zev Klagsbrun, David Lowry-Duda, Travis Morrison, *Towards a classification of isolated
j-invariants*, Lemma lem:LCM, stated just before Lemma lem:compositum_res_fields in the
section on the proof of Theorem Thm:PrimPts)

> Let $n_1,n_2 \in \Z^+$ and $n = \lcm(n_1,n_2)$. For $g=\gcd(n_1,n_2)$, we define
> $n_1' := n_1/g$ and $n_2' := n_2/g$.
> Suppose $E/F$ is an elliptic curve, and $P \in E(\overline{F})$ is a point of order $n$.
> If $n_2'P\in E(F)$ and $n_1'P \in E(F)$, then $P \in E(F)$.

What is stated: exactly the lemma, for an arbitrary field `F` and an elliptic curve given by a
Weierstrass equation over `F`.

Conventions: `n₁ n₂ : ℕ` with `0 < n₁`, `0 < n₂` (positive integers); `Nat.lcm`, `Nat.gcd`;
`n₁ / Nat.gcd n₁ n₂` is exact division. An elliptic curve `E/F` is a `WeierstrassCurve F` with
`[E.IsElliptic]` (nonzero discriminant). `F̄` is `AlgebraicClosure F`. `E(F̄)` is the group of
nonsingular points `(E.baseChange (AlgebraicClosure F)).toAffine.Point` (point at infinity
included, Mathlib's group law). `E(F)` is the group of `F`-points `(E.toAffine.baseChange F).Point`
(the base change along the identity of `F`), viewed inside `E(F̄)` through the injective group
homomorphism `WeierstrassCurve.Affine.Point.baseChange F (AlgebraicClosure F)`; a point of `E(F̄)`
lies in `E(F)` when it is in the range of that map. The order of `P` is `addOrderOf P`. The
`DecidableEq` binders are only needed by Mathlib to define the group law and are harmless.
-/

namespace OMA.S_arxiv_2311_07740

theorem main : ∀ (F : Type) [Field F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (E : WeierstrassCurve F) [E.IsElliptic] (n₁ n₂ : ℕ),
    0 < n₁ → 0 < n₂ →
    ∀ P : (E.baseChange (AlgebraicClosure F)).toAffine.Point,
      addOrderOf P = Nat.lcm n₁ n₂ →
      (n₂ / Nat.gcd n₁ n₂) • P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) →
      (n₁ / Nat.gcd n₁ n₂) • P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) →
      P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) := by
  sorry

end OMA.S_arxiv_2311_07740
