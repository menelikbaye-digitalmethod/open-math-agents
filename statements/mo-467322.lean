import Mathlib

/-!
# Conjugation on the first congruence subgroup of SL₂ over p-adic integers

Source: https://mathoverflow.net/questions/467322 (stupid boy, 2024-03-19; CC BY-SA).
Credit: @Toolbloxindex

The parameters are an odd prime $p$, a finite extension $L$ of $\mathbb{Q}_p$,
and a non-solvable closed subgroup $G$ of the first congruence subgroup of
$\mathrm{SL}_2(\mathcal{O}_L)$.
Is there a non-abelian $p'$-group $H$ of ${\rm GL}_{2}(\mathcal{O})$
such that $\bigcap_{h\in H} hGh^{-1}$ is an open subgroup of $G$?

Conventions: The prime is a natural number, $\mathbb{Q}_p$ is Mathlib's `Padic p`,
and finite extensions are fields with a `Padic p`-algebra structure and `Module.Finite`.
Both $\mathcal{O}$ and $\mathcal{O}_L$ denote the integral closure of `PadicInt p` in
$L$, along its inclusion through `Padic p`. Its Jacobson radical is its unique maximal
ideal $\mathfrak{m}_L$. The ring of integers has the $\mathfrak{m}_L$-adic topology,
and the matrix space has the product topology on its entries. Mathlib's special and
general linear groups use the row and column index type `Fin 2`. The first
congruence subgroup is the kernel of reduction modulo $\mathfrak{m}_L$ on the special
linear group. It has the subspace topology from that group and $G$ has its
subspace topology from the kernel. Solvability and commutativity use the abstract
group predicates `Group.IsSolvable` and `IsMulCommutative`. A $p'$-group is a finite
subgroup whose natural-number cardinality is coprime to $p$. Conjugation uses the
standard embedding of the special linear group into the general linear group, and
openness is taken in $G$ via pullback along this embedding.

Not stated here: The separate affirmative remarks for open $G$ and for
$L=\mathbb{Q}_p$, the assertion about characteristic open subgroups, the assertion
that $G$ is pro-$p$, and the cited lifting fact about the Frattini quotient.
-/

namespace OMA.S_mo_467322

/-- The ring of integers of a finite extension of the field of p-adic numbers,
as a subring of that extension. -/
noncomputable def ringOfIntegers (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (Padic p) L] : Subring L :=
  letI : Algebra (PadicInt p) L :=
    ((algebraMap (Padic p) L).comp PadicInt.Coe.ringHom).toAlgebra
  (integralClosure (PadicInt p) L).toSubring

/-- The kernel of entrywise reduction on the two-dimensional special linear group. -/
def firstCongruence {R : Type*} [CommRing R] (m : Ideal R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m)).ker

/-- The intersection of the conjugates of `K` by all elements of `H`. -/
def conjugateIntersection {A : Type*} [Group A] (K H : Subgroup A) : Subgroup A :=
  ⨅ h : H, K.map (MulAut.conj (h : A)).toMonoidHom

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], (Odd p →
      ∀ (L : Type*) [Field L] [Algebra (Padic p) L] [Module.Finite (Padic p) L],
        let R := ↥(ringOfIntegers p L)
        let m : Ideal R := Ring.jacobson R
        letI : TopologicalSpace R := m.adicTopology
        let K := firstCongruence m
        ∀ G : Subgroup K,
          (IsClosed (G : Set K) → (¬ Group.IsSolvable G) →
            let embed : K →* Matrix.GeneralLinearGroup (Fin 2) R :=
              Matrix.SpecialLinearGroup.toGL.comp K.subtype
            ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) R),
              Finite H ∧ Nat.Coprime (Nat.card H) p ∧ (¬ IsMulCommutative H) ∧
                IsOpen (↑((conjugateIntersection (G.map embed) H).comap
                  (embed.comp G.subtype)) : Set G))) := by
  sorry

end OMA.S_mo_467322
