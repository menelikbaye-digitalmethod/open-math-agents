import Mathlib

/-!
# Idempotents of a character

Source: https://mathoverflow.net/questions/314303
Credit: @xor2k

The question (MathOverflow 314303, tag nt.number-theory; text from the April 2024 dump) reads:
  Let $K$ be a number field and $\Delta = Gal (K/\mathbb{Q})$ and
  $\chi: \Delta \rightarrow \mathbb{Z}_p^*$ be a non-trivial Dirichlet character,
  $e_{\chi} = (1/\mid \Delta \mid) \sum_{\sigma \in \Delta} \chi (\sigma) \sigma$ be the
  corresponding idempotent.
  I am trying to understand why the following statement is true:
  Let $p$ be a prime such that $p \not \mid [K:\mathbb{Q}]$. Since
  $K \subseteq \mathbb{Q}(\zeta_p) \cap \mathbb{R}$, we have that $\sum_{\chi} e_{\chi} = 1$,
  where $\chi$ runs over all $p$-adic Dirichlet characters of $\Delta$.
  PS it's on page 15 of the paper of Thaine on Ideal Class Groups of real abelian number
  fields in Annals of Math, 128.

What is stated: the claim the question asks to understand, namely that the sum over all
p-adic characters chi of Delta of the idempotents e_chi is 1 in the group ring Z_p[Delta].

Reading choices:
* Delta. Since K lies in Q(zeta_p), Delta = Gal(K/Q) is a quotient of
  Gal(Q(zeta_p)/Q), which is cyclic of order p - 1. So Delta is a finite cyclic group whose
  order d divides p - 1 (then p does not divide d = [K:Q], as assumed). Conversely every
  finite cyclic group of order dividing p - 1 arises this way (as Gal(K/Q) for a subfield K of
  Q(zeta_p); K real is not used by the claim, which only depends on Delta as a group). The
  Galois-theoretic setup is therefore replaced by an arbitrary finite cyclic (commutative)
  group `G` with `Nat.card G ∣ p - 1`; the case of real K is included.
* Characters. A p-adic Dirichlet character of Delta is a group homomorphism
  `G →* ℤ_[p]ˣ`, as in the post (chi : Delta -> Z_p^*). The sum runs over all of them,
  including the trivial one. The formal claim includes that there are only finitely many of
  them, so the sum (a `finsum`) is a genuine finite sum.
* e_chi is exactly the post's formula: (1/|Delta|) times the sum of chi(sigma) sigma (chi, not
  chi inverse), as an element of the group ring `MonoidAlgebra ℤ_[p] G`, where sigma is
  `MonoidAlgebra.single σ 1` and 1/|Delta| is `Ring.inverse` of |Delta| in `ℤ_[p]` (the true
  inverse, since |Delta| divides p - 1 and so is a p-adic unit).

Numerical check: for p < 40 and every d dividing p - 1 with p^6 < 10^6, the d-th roots of unity
mod p^6 are exactly d in number and (1/d) times the sum of z^k over them is 1 for k = 0 and 0
for 0 < k < d (this is the coefficient of sigma = g^k in the sum of the e_chi).

Disclosure: answer 314306 on the source page (score 1, not accepted) already gives this
argument (character orthogonality). The dump ends in April 2024; later answers were not
available.
-/

namespace OMA.S_mo_314303

/-- The idempotent `e_chi = (1/|G|) * sum over sigma in G of chi(sigma) sigma` in `ℤ_[p][G]`. -/
noncomputable def e (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Fintype G]
    (χ : G →* ℤ_[p]ˣ) : MonoidAlgebra ℤ_[p] G :=
  Ring.inverse (Nat.card G : ℤ_[p]) • ∑ σ : G, MonoidAlgebra.single σ (χ σ : ℤ_[p])

/-- For a finite cyclic group `G` of order dividing `p - 1`, there are finitely many
characters `G →* ℤ_[p]ˣ` and the sum of all `e_chi` is `1` in `ℤ_[p][G]`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] [IsCyclic G],
      Nat.card G ∣ p - 1 →
        Finite (G →* ℤ_[p]ˣ) ∧ ∑ᶠ χ : G →* ℤ_[p]ˣ, e p G χ = 1 := by
  sorry

end OMA.S_mo_314303
