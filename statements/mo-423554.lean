import Mathlib

/-!
# Let $R$ be a non-catenary, and $f: R \to S$ be a finite monomorphism. Can $S$ be catenary?

Source: https://mathoverflow.net/questions/423554

Let $R$ be a commutative ring with identity. Then $R$ is *catenary* if for each pair of prime
ideals $p \subsetneq q$, all maximal chains of prime ideals
$p = p_0 \subsetneq p_1 \subsetneq \dots \subsetneq p_n = q$ have the same length.

The question asks:
> Let $R$ be a non-catenary domain and $f : R \to S$ be a finite monomorphism (as $R$-algebra).
> Can $S$ be catenary?

Answer formalized here: yes. There exist commutative integral domains $R$ and $S$ with an
$R$-algebra structure on $S$ whose structure map `algebraMap R S : R →+* S` is injective and
makes $S$ a finitely generated $R$-module (`Module.Finite R S`), such that $R$ is not catenary
and $S$ is catenary.

Encoding notes:
* A saturated (maximal) chain of prime ideals from `p` to `q` is a nonempty list `l : List (Ideal A)`
  of prime ideals that is strictly increasing (`l[i] < l[i+1]`) with no prime ideal strictly
  between consecutive terms (`∀ q, q.IsPrime → l[i] < q → ¬ q < l[i+1]`).
* A commutative ring `A` is catenary (`IsCatenary A`) if any two saturated prime chains with the
  same first and last elements have the same length. (When `p = q`, strict monotonicity forces
  length 1 for every saturated chain from `p` to `p`, so including `p = q` is equivalent to
  quantifying over `p < q`.)
* A finite monomorphism of integral domains $f : R \to S$ (as an $R$-algebra) is encoded as
  `Algebra R S` with `Function.Injective (algebraMap R S)` and `Module.Finite R S`.
-/

namespace OMA.S_mo_423554

/-- A saturated (maximal) chain of prime ideals in a commutative ring `A`: a nonempty strictly
increasing list of prime ideals with no prime ideal strictly between consecutive terms. -/
def IsSaturatedPrimeChain {A : Type} [CommRing A] (l : List (Ideal A)) : Prop :=
  l ≠ [] ∧
  (∀ p ∈ l, p.IsPrime) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length), l[i] < l[i + 1]) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length) (q : Ideal A),
    q.IsPrime → l[i] < q → ¬ q < l[i + 1])

/-- A commutative ring `A` is catenary if for every pair of prime ideals `p` and `q`, all
saturated (maximal) chains of prime ideals from `p` to `q` have the same length. -/
def IsCatenary (A : Type) [CommRing A] : Prop :=
  ∀ (c₁ c₂ : List (Ideal A)),
    IsSaturatedPrimeChain c₁ → IsSaturatedPrimeChain c₂ →
    c₁.head? = c₂.head? → c₁.getLast? = c₂.getLast? →
    c₁.length = c₂.length

/-- **MathOverflow #423554**: There exists a finite injective `R`-algebra homomorphism `R → S`
between integral domains with `R` non-catenary and `S` catenary. -/
theorem main :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S)
      (_ : IsDomain R) (_ : IsDomain S) (_ : Algebra R S),
      Function.Injective (algebraMap R S) ∧
      Module.Finite R S ∧
      ¬ IsCatenary R ∧
      IsCatenary S := by
  sorry

end OMA.S_mo_423554
