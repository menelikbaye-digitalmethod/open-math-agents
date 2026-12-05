import Mathlib

/-!
# A question on finite pointed magmas

Source: https://mathoverflow.net/questions/488758
Credit: @koolkao

## The problem (as the source states it)

Let $F$ be the free magma on one generator (the initial pointed magma), and for a pointed magma
$(M, \cdot, x)$ and $t \in F$ write $t(x)$ for the value of the term $t$ at $x$.

So ultimately, the question comes down to this: for any finite pointed magma $(M, \cdot, x)$ and
$m \in M$ such that $\{t \in F : t(x) = m\}$ is infinite, is there a finite pointed magma
$(N, \cdot, y)$ and $n_1, n_2 \in N$, $n_1 \neq n_2$, such that both
$\{t \in F : t(x) = m \land t(y) = n_1\}$ and $\{t \in F : t(x) = m \land t(y) = n_2\}$ are
infinite?

## Formalization notes

* The asker's real interest is whether $\hat{F} \setminus F$ (profinite completion of $F$ minus
  $F$) has isolated points; the asker reduces that question to the one quoted above, with the
  words: So ultimately, the question comes down to this. We formalize that final question.
* $F$ is Mathlib's `FreeMagma Unit` (the free magma on one generator). A pointed magma is a type
  with a `Mul` instance (no laws assumed) and a chosen element. The value $t(x)$ is
  `FreeMagma.lift (fun _ => x) t`, the image of `t` under the unique multiplicative map
  `FreeMagma Unit →ₙ* M` sending the generator to `x`; the helper `eval x t` abbreviates it.
* Finite means `Finite` (the carrier type is finite). The magma `M` ranges over `Type`
  (universe 0); every finite magma is isomorphic to one in `Type`, so nothing is lost.
* The source asks yes/no. The answer is yes (the thread has no answer; this is our own pumping
  argument), so `main` states the claim itself.
-/

namespace OMA.S_mo_488758

/-- The value `t(x)` of a term `t` of the free magma on one generator at the point `x`. -/
def eval {M : Type} [Mul M] (x : M) (t : FreeMagma Unit) : M :=
  FreeMagma.lift (fun _ => x) t

theorem main : ∀ (M : Type) [Finite M] [Mul M] (x m : M),
    {t : FreeMagma Unit | eval x t = m}.Infinite →
    ∃ (N : Type) (_ : Finite N) (_ : Mul N) (y n₁ n₂ : N), n₁ ≠ n₂ ∧
      {t : FreeMagma Unit | eval x t = m ∧ eval y t = n₁}.Infinite ∧
      {t : FreeMagma Unit | eval x t = m ∧ eval y t = n₂}.Infinite := by
  sorry

end OMA.S_mo_488758
