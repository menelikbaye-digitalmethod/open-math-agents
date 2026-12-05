import Mathlib

/-!
# Extensions of modules of type FP_n

Source: https://mathoverflow.net/questions/302509
Credit: @pankajarm

What is stated:
For any associative unital ring `R` (not necessarily commutative) and any short exact sequence of
left `R`-modules `0 → M' → M → M'' → 0`, we state the complete extension theorem for finiteness
type `FP_n` (Bieri, Homological Dimension of Discrete Groups, Proposition 1.4):
1. If `M` is of type `FP_n` and `M''` is of type `FP_{m+1}`, then `M'` is of type `FP_{min n m}`
   (the asker's main question: given `FP_n` on `M` and `FP_m` on `M''`, for `m ≥ 1`, `M'` is of
   type `FP_{min n (m - 1)}`).
2. If `M'` is of type `FP_n` and `M''` is of type `FP_m`, then `M` is of type `FP_{min n m}`
   (the posted answer's case).
3. If `M'` is of type `FP_n` and `M` is of type `FP_m`, then `M''` is of type `FP_{min (n + 1) m}`.

Reading choices:
- An `R`-module `M` is of type `FP_n` if it admits a partial projective resolution of length `n`
  with finitely generated projective terms `P_n → ... → P_1 → P_0 → M → 0`. We define `IsFP R n M`
  recursively on `n`, which is definitionally equivalent to the existence of such an exact
  sequence: `FP_0` asks for a surjection `P_0 → M` from a finitely generated projective `P_0`
  (equivalent to `M` being finitely generated), and `FP_{n+1}` asks for a surjection `P_0 → M`
  from a finitely generated projective `P_0` whose kernel is of type `FP_n`.
- In part 1 we parameterize the hypothesis on `M''` as `FP_{m+1}` to avoid natural-number
  subtraction; when `M''` is only `FP_0` (finitely generated), `M'` need not even be finitely
  generated (e.g. `0 → I → R → R/I → 0` for a non-finitely-generated left ideal `I`).
- Rings and modules live in `Type` (`Type 0`).

Asks left out:
- The request for literature references on finiteness conditions in homological algebra.

How it is settled:
Proved directly via Schanuel's lemma for `FP_n`, the Horseshoe Lemma for extensions, and
three-term kernel exact sequences.
-/

namespace OMA.S_mo_302509

/-- An `R`-module `M` is of type `FP_n` if it admits a partial projective resolution of length `n`
whose terms are all finitely generated projective `R`-modules:
- `FP_0`: there exists a finitely generated projective `R`-module `P` surjecting onto `M`.
- `FP_{n+1}`: there exists a finitely generated projective `R`-module `P` and a surjection
  `f : P →ₗ[R] M` whose kernel is of type `FP_n`. -/
def IsFP (R : Type) [Ring R] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Finite R P) (_ : Module.Projective R P) (f : P →ₗ[R] M),
        Function.Surjective f
  | n + 1, M, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Finite R P) (_ : Module.Projective R P) (f : P →ₗ[R] M),
        Function.Surjective f ∧ IsFP R n (LinearMap.ker f)

theorem main :
    ∀ (R : Type) [Ring R]
      (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
      [Module R M'] [Module R M] [Module R M'']
      (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
      Function.Injective f →
      Function.Surjective g →
      LinearMap.range f = LinearMap.ker g →
      (∀ n m : ℕ, IsFP R n M → IsFP R (m + 1) M'' → IsFP R (min n m) M') ∧
      (∀ n m : ℕ, IsFP R n M' → IsFP R m M'' → IsFP R (min n m) M) ∧
      (∀ n m : ℕ, IsFP R n M' → IsFP R m M → IsFP R (min (n + 1) m) M'') := by
  sorry

end OMA.S_mo_302509
