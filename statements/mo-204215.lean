import Mathlib

/-!
# Antisymmetrization of the Hochschild cocycle

Let $A$ be a commutative unital complex algebra and let $\varphi$ be an $(n+1)$-cochain on $A$.
The Hochschild coboundary $b\varphi$ is defined by
$$(b\varphi)(a_0, \dots, a_{n+1})
  := \sum_{j=0}^{n} (-1)^j \varphi(a_0, \dots, a_j a_{j+1}, \dots, a_{n+1})
     + (-1)^{n+1} \varphi(a_{n+1} a_0, a_1, \dots, a_n),$$
and the antisymmetrization operator $A_n$ is defined by
$$(A_n \varphi)(a_0, \dots, a_n)
  := \frac{1}{n!} \sum_{\sigma \in S_n} \operatorname{sgn}(\sigma)\,
     \varphi(a_0, a_{\sigma(1)}, \dots, a_{\sigma(n)}).$$

The question asks why $b\varphi = 0 \implies b(A_n \varphi) = 0$ and how the terms of
$b(A_n \varphi)$ explicitly group as a linear combination of evaluations of $b\varphi$ on
permutations of $(a_1, \dots, a_{n+1})$.

Formalized here:
1. $b^2 = 0$ for any semigroup $A$ and abelian group $M$.
2. The exact denominator-free grouping identity over any commutative ring $A$ and abelian group $M$:
   $$b(\widetilde{A}_n \varphi)(a) = \sum_{\tau \in S_{n+1}} \operatorname{sgn}(\tau)
     \operatorname{asc}(\tau^{-1})\, (b\varphi)(a_0, a_{\tau(1)}, \dots, a_{\tau(n+1)}),$$
   where $\operatorname{asc}(\tau^{-1}) = |\{r \in \mathrm{Fin}\, n \mid \tau^{-1}(r) < \tau^{-1}(r+1)\}|$.
3. The normalized $1/n!$ version over any commutative unital complex algebra $A$.
4. The cocycle preservation corollary ($b\varphi = 0 \implies b(A_n\varphi) = 0$) and the
   vanishing identity $A_{n+1}(b\varphi) = 0$.

Source: https://mathoverflow.net/questions/204215
-/

namespace OMA.S_mo_204215

/-- The `j`-th interior/initial Hochschild face map `(a₀, …, aⱼaⱼ₊₁, …, aₙ₊₁)` for `j : Fin (n + 1)`. -/
def face {A : Type*} [Mul A] {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → A) :
    Fin (n + 1) → A :=
  fun i =>
    if i < j then a i.castSucc
    else if i = j then a i.castSucc * a i.succ
    else a i.succ

/-- The wrap-around Hochschild face map `(aₙ₊₁ a₀, a₁, …, aₙ)`. -/
def lastFace {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) : Fin (n + 1) → A :=
  Fin.cons (a (Fin.last (n + 1)) * a 0) (fun i : Fin n => a i.succ.castSucc)

/-- The Hochschild coboundary operator `b`. -/
def hochschildCoboundary {A M : Type*} [Mul A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) : M :=
  (∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • φ (face j a)) +
    ((-1 : ℤ) ^ (n + 1)) • φ (lastFace a)

/-- Permute the last `n` arguments `(a₁, …, aₙ)` by `σ : Equiv.Perm (Fin n)`, keeping `a₀` fixed. -/
def permTail {A : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin (n + 1) → A) :
    Fin (n + 1) → A :=
  Fin.cons (a 0) (fun i => a (σ i).succ)

/-- Unnormalized antisymmetrization `∑ σ ∈ Sₙ, sgn(σ) • φ(a₀, a_{σ(1)}, …, a_{σ(n)})`. -/
def unnormAntisym {A M : Type*} [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 1) → A) : M :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • φ (permTail σ a)

/-- Normalized antisymmetrization `Aₙ φ` for complex-valued cochains. -/
noncomputable def antisym {A : Type*} {n : ℕ}
    (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 1) → A) : ℂ :=
  ((n.factorial : ℂ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ (permTail σ a)

/-- Number of ascents of `τ⁻¹`, i.e., consecutive pairs `(r, r + 1)` appearing in order in `τ`. -/
def invAsc {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter (fun r : Fin n => τ.symm r.castSucc < τ.symm r.succ)).card

theorem main :
    (∀ (A M : Type) [Semigroup A] [AddCommGroup M] (n : ℕ)
      (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 3) → A),
      hochschildCoboundary (hochschildCoboundary φ) a = 0) ∧
    (∀ (A M : Type) [CommRing A] [AddCommGroup M] (n : ℕ)
      (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A),
      hochschildCoboundary (unnormAntisym φ) a =
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
            hochschildCoboundary φ (permTail τ a)) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ)
      (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A),
      hochschildCoboundary (antisym φ) a =
        ((n.factorial : ℂ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * (invAsc τ : ℂ) *
              hochschildCoboundary φ (permTail τ a)) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ)
      (φ : (Fin (n + 1) → A) → ℂ),
      ((∀ a, hochschildCoboundary φ a = 0) →
        ∀ a, hochschildCoboundary (antisym φ) a = 0) ∧
      (∀ a, antisym (hochschildCoboundary φ) a = 0)) := by
  sorry

end OMA.S_mo_204215
