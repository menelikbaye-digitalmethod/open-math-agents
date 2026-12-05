/-
Problem ID: oeis-a007126
OEIS A007126: Number of connected rooted strength 1 Eulerian graphs with n nodes.
https://oeis.org/A007126

OEIS Formula / Conjecture (Vladeta Jovovic, Mar 15 2009):
- It is not difficult to prove that
  a(n) = A000088(n-1) - Sum_{k=1..n-1} a(k)*A002854(n-k), n > 1, with a(1) = 1,
  which is equivalent to the conjecture that the Euler transform of A158007(n) gives
  A007126(n+1) (see A158007).
- O.g.f.: x*G(x)/(1+H(x)), where G(x) = 1+x+2*x^2+4*x^3+11*x^4+34*x^5+... = o.g.f for A000088
  and H(x) = x+x^2+2*x^3+3*x^4+7*x^5+16*x^6+... = o.g.f for A002854.
-/

import Mathlib

namespace OMA.S_oeis_a007126

open Classical in
/-- A simple graph on `Fin n` is Eulerian (strength-1 Euler graph, as in OEIS A002854)
if every vertex has even degree. -/
def IsEulerian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, Even (G.degree v)

/-- Graph isomorphism setoid on `SimpleGraph (Fin n)`. -/
def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    ⟨fun _G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Setoid of Eulerian simple graphs on `Fin n` up to graph isomorphism. -/
def eulerIsoSetoid (n : ℕ) : Setoid { G : SimpleGraph (Fin n) // IsEulerian G } where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    ⟨fun _G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Setoid of connected non-Eulerian simple graphs on `Fin n` up to graph isomorphism. -/
def connNonEulerIsoSetoid (n : ℕ) :
    Setoid { G : SimpleGraph (Fin n) // G.Connected ∧ ¬ IsEulerian G } where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    ⟨fun _G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Setoid of connected rooted Eulerian simple graphs on `Fin n` up to root-preserving
graph isomorphism. -/
def connRootedEulerIsoSetoid (n : ℕ) :
    Setoid { p : SimpleGraph (Fin n) × Fin n // p.1.Connected ∧ IsEulerian p.1 } where
  r p q := ∃ e : p.1.1 ≃g q.1.1, e p.1.2 = q.1.2
  iseqv :=
    ⟨fun p => ⟨SimpleGraph.Iso.refl, rfl⟩,
     fun ⟨e, he⟩ => ⟨e.symm, by rw [← he, e.symm_apply_apply]⟩,
     fun ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨e1.trans e2, by simp [h1, h2]⟩⟩

/-- OEIS A000088(n): number of simple graphs on `n` unlabeled nodes. -/
noncomputable def A000088 (n : ℕ) : ℕ :=
  Nat.card (Quotient (graphIsoSetoid n))

/-- OEIS A002854(n): number of unlabeled Eulerian simple graphs on `n` nodes
(equal to `1` for `n = 0`). -/
noncomputable def A002854 (n : ℕ) : ℕ :=
  Nat.card (Quotient (eulerIsoSetoid n))

/-- OEIS A158007(n): number of connected non-Eulerian simple graphs on `n` unlabeled nodes. -/
noncomputable def A158007 (n : ℕ) : ℕ :=
  Nat.card (Quotient (connNonEulerIsoSetoid n))

/-- OEIS A007126(n): number of connected rooted Eulerian simple graphs on `n` unlabeled nodes. -/
noncomputable def A007126 (n : ℕ) : ℕ :=
  Nat.card (Quotient (connRootedEulerIsoSetoid n))

/-- O.g.f. `G(x) = ∑_{n ≥ 0} A000088(n) x^n`. -/
noncomputable def gfA000088 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (A000088 n : ℤ)

/-- O.g.f. `H(x) = ∑_{n ≥ 1} A002854(n) x^n`. -/
noncomputable def gfA002854 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (A002854 n : ℤ)

/-- O.g.f. `A(x) = ∑_{n ≥ 1} A007126(n) x^n`. -/
noncomputable def gfA007126 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (A007126 n : ℤ)

/-- Shifted o.g.f. `∑_{n ≥ 0} A007126(n + 1) x^n`. -/
noncomputable def gfA007126Shift : PowerSeries ℤ :=
  PowerSeries.mk fun n => (A007126 (n + 1) : ℤ)

/-- Vladeta Jovovic's theorem and Euler-transform conjecture for OEIS A007126:
1. `A007126(1) = 1` and for `n ≥ 2`,
   `A007126(n) = A000088(n - 1) - ∑_{k=1}^{n-1} A007126(k) * A002854(n - k)`.
2. O.g.f. identity: `(1 + H(x)) * A(x) = x * G(x)`.
3. Euler transform of `A158007` gives `A007126(n + 1)`:
   for every `N` and `n ≤ N`, the `x^n` coefficient of
   `(∏_{k=1}^N (1 - x^k)^(A158007 k)) * (∑_{m ≥ 0} A007126(m + 1) x^m)` equals `δ_{n, 0}`,
   i.e., `∑_{m ≥ 0} A007126(m + 1) x^m = ∏_{k ≥ 1} (1 - x^k)^(-A158007(k))`. -/
theorem main :
    A007126 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      (A007126 n : ℤ) =
        (A000088 (n - 1) : ℤ) -
          ∑ k ∈ Finset.Ico 1 n, (A007126 k : ℤ) * (A002854 (n - k) : ℤ)) ∧
    ((1 + gfA002854) * gfA007126 = PowerSeries.X * gfA000088) ∧
    (∀ N n : ℕ, n ≤ N →
      PowerSeries.coeff n
        ((∏ k ∈ Finset.Icc 1 N,
            ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ A158007 k)) *
          gfA007126Shift) =
      PowerSeries.coeff n (1 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a007126
