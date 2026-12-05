import Mathlib

/-!
# Admissibility of Ulm's invariants: countable finite invariants and the omega-th invariant

Source: https://mathoverflow.net/questions/459918
Credit: @xor2k

The question (MathOverflow 459918, 'Admissibility of Ulm's invariants') sets up:
  Let $G$ be a reduced abelian $p$-group. We set $G_0=G$. Let $\alpha$ be an ordinal.
  Inductively, if $\alpha=\beta+1$ is a successor ordinal, we define $G_{\alpha}=pG_{\beta}.$
  If $\alpha$ is a limit ordinal, we define $G_{\alpha}=\bigcap_{\beta<\alpha}G_{\beta}.$
  Let $P$ be the set of all elements $x\in G$ satisfying $px=0$. Then the $\alpha$-th Ulm
  invariant is defined as $f(\alpha,G)=\dim(P\cap G_{\alpha})/(P\cap G_{\alpha+1}).$
and then poses (as Exercise 44 of Kaplansky's book 'Infinite Abelian Group', which the asker
cannot solve 'for arbitrary abelian $p$-groups'):
  If for every finite $n$, its Ulm invariant satisfies $f(n)\leqslant\aleph_0$, then
  $f(\omega)\leqslant\aleph_0$.

What is stated: the positive claim exactly as written in the post, for every prime p and every
reduced abelian p-group G: if f(n, G) <= aleph_0 for all finite n, then f(omega, G) <= aleph_0.

Reading choices:
* An abelian p-group is an additive commutative group in which every element is killed by a
  power of the prime p. Reduced means that the only divisible subgroup is the trivial one
  (divisible: every element of the subgroup is n times an element of the subgroup, for every
  positive integer n).
* Only the subgroups G_alpha that occur in the claim are defined: G_n = p^n G for finite n
  (this is what the recursion of the post gives), G_omega = the intersection of all p^n G, and
  G_(omega+1) = p G_omega.
* P is the kernel of multiplication by p. The Ulm invariant is the dimension over Z/p of the
  quotient group L = (P cap G_alpha)/(P cap G_(alpha+1)), a cardinal (`Module.rank` over
  `ZMod p`). To have the vector space structure without a proof inside the statement file, the
  rank is taken of Mathlib's `ModN L p`, which is L / pL with its `ZMod p`-module structure;
  L is killed by p, so pL = 0 and L / pL is L itself.
* The group lives in `Type` (universe 0); a counterexample of size continuum exists there.
* The inequality is taken as written in the post (aleph_0). The post gives no bound other than
  aleph_0, and the asker's own argument (Fuchs' admissibility condition) aims at aleph_0. The
  book was not available for comparison; if the book's exercise states a weaker bound, the
  claim formalized here is the one of the post, not the one of the book.

Disclosure: the dump of the page contains no answer. The dump ends in April 2024; later
answers were not available.
-/

namespace OMA.S_mo_459918

open Cardinal

variable (p : ℕ) (G : Type) [AddCommGroup G]

/-- `G_n = p^n G` for finite `n`. -/
def powSub (n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom (α := G) (p ^ n)).range

/-- `G_omega`, the intersection of all `p^n G`. -/
def omegaSub : AddSubgroup G := ⨅ n : ℕ, powSub p G n

/-- `G_(omega+1) = p G_omega`. -/
def omegaSuccSub : AddSubgroup G := (omegaSub p G).map (nsmulAddMonoidHom (α := G) p)

/-- `P`, the elements killed by `p`. -/
def socle : AddSubgroup G := (nsmulAddMonoidHom (α := G) p).ker

/-- The quotient group `(P ∩ H)/(P ∩ K)`. -/
abbrev Layer (H K : AddSubgroup G) : Type :=
  ↥(socle p G ⊓ H) ⧸ (socle p G ⊓ K).addSubgroupOf (socle p G ⊓ H)

/-- The dimension over `Z/p` of `(P ∩ H)/(P ∩ K)`. The group `L = (P ∩ H)/(P ∩ K)` is killed
by `p`, so `L / pL = L`; Mathlib's `ModN L p = L / pL` carries the `ZMod p`-module structure. -/
noncomputable def layerDim (H K : AddSubgroup G) : Cardinal :=
  Module.rank (ZMod p) (ModN (Layer p G H K) p)

/-- The `n`-th Ulm invariant `f(n, G)` for finite `n`. -/
noncomputable def ulmFin (n : ℕ) : Cardinal := layerDim p G (powSub p G n) (powSub p G (n + 1))

/-- The Ulm invariant `f(omega, G)`. -/
noncomputable def ulmOmega : Cardinal := layerDim p G (omegaSub p G) (omegaSuccSub p G)

/-- `G` is a `p`-group. -/
def IsPrimary : Prop := ∀ x : G, ∃ k : ℕ, p ^ k • x = 0

/-- `G` is reduced: no divisible subgroup other than the trivial one. -/
def IsReduced : Prop :=
  ∀ D : AddSubgroup G, (∀ n : ℕ, 0 < n → ∀ x ∈ D, ∃ y ∈ D, n • y = x) → D = ⊥

/-- The claim of the post: countable finite Ulm invariants force a countable omega-th one. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G],
    IsPrimary p G → IsReduced G →
    (∀ n : ℕ, ulmFin p G n ≤ ℵ₀) → ulmOmega p G ≤ ℵ₀ := by
  sorry

end OMA.S_mo_459918
