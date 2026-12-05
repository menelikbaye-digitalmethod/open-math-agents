import Mathlib

/-!
Source: https://mathoverflow.net/questions/446586
Credit: @joaonevess

Let $(X,d_X)$ be a countable metric space such that $X\cap\mathbb Z=\{0\}$.

Problem. Is there a metric $d$ on the union $Y=X\cup\mathbb Z$ such that

* $d(x,y)=d_X(x,y)$ for all $x,y\in X$;
* $d(n,m)=|n-m|$ for all $n,m\in\mathbb Z$;
* $d(x,y)\notin d_X[X^2]\cup\mathbb N$ for any points $x\in X\setminus\mathbb Z$
  and $y\in\mathbb Z\setminus X$;
* for any distinct pairs $(x,y),(x',y')\in (X\setminus\mathbb Z)\times
  (\mathbb Z\setminus X)$ we have $d(x,y)\ne d(x',y')$?

The first answer gives an affirmative solution using extension of floppy graph metrics.
The second answer gives the Baire category argument used here. We supply the density step
by shortening a single cross distance in the metric obtained by identifying the origins,
then interpolating between distance functions.

The shared origin is the point o of X. The union is X together with the nonzero integers
as a disjoint summand, and embedInt sends the integer zero to o. The metric on X is its
given MetricSpace structure, and the integer distance is the real absolute difference.
The forbidden distances are the image of the distance function on X × X and the natural
numbers embedded in the reals. Zero is already in the first image, so either convention
for whether zero is natural gives the same forbidden set. The final injectivity condition
uses ordered cross pairs with their X coordinate first, just as in the question.
-/

universe u

namespace OMA.S_mo_446586

def embedInt {X : Type u} (o : X) (n : ℤ) : X ⊕ {m : ℤ // m ≠ 0} :=
  if h : n = 0 then Sum.inl o else Sum.inr ⟨n, h⟩

theorem main :
    ∀ (X : Type u) [MetricSpace X] [Countable X] (o : X),
      ∃ d : MetricSpace (X ⊕ {n : ℤ // n ≠ 0}),
        (∀ x y : X, @dist _ d.toDist (Sum.inl x) (Sum.inl y) = dist x y) ∧
        (∀ n m : ℤ, @dist _ d.toDist (embedInt o n) (embedInt o m) =
          |(n : ℝ) - (m : ℝ)|) ∧
        (∀ (x : X) (n : {n : ℤ // n ≠ 0}), x ≠ o →
          @dist _ d.toDist (Sum.inl x) (Sum.inr n) ∉
            Set.range (fun p : X × X => dist p.1 p.2) ∪
            Set.range (fun k : ℕ => (k : ℝ))) ∧
        Function.Injective (fun p : {x : X // x ≠ o} × {n : ℤ // n ≠ 0} =>
          @dist _ d.toDist (Sum.inl p.1.val) (Sum.inr p.2)) := by
  sorry

end OMA.S_mo_446586

