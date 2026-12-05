import Mathlib

/-!
# Universality of the Simplex Category

Source: https://mathoverflow.net/questions/209644 (Matematleta, 2015-06-18)
Credit: @CydeWeys

The question asks:
  Let B be a strict monoidal category, and <c, mu', eta'> a monoid in B. Consider the
  (augmented) simplex category <Delta, +, 0> and define F : Delta -> B by F(n) = c^n on
  objects and on arrows f : m -> n (with fiber sizes m_i = #{j | f(j) = i}) by
  F(f) = tensor_{i=0}^{n-1} (mu')^{m_i}. Prove that F is a functor (i.e. F(g o f) = F(g) o F(f)
  and F(id) = id).

What is stated: the affirmative answer for every monoidal category `B` (not necessarily strict)
and every monoid object `c : B` (`CategoryTheory.MonObj c`).

Formalisation choices:
* Objects of the augmented simplex category `<Delta, +, 0>` are natural numbers `n : ℕ`
  and morphisms `m ⟶ n` are monotone maps `f : Fin m →o Fin n`.
* `tensorPow c n` is the left-associated `n`-fold tensor power `c^{⊗ n}` (`tensorPow c 0 = 𝟙_ B`,
  `tensorPow c (n + 1) = tensorPow c n ⊗ c`), with canonical concatenation isomorphisms
  `tensorPowAdd c a b : tensorPow c a ⊗ tensorPow c b ≅ tensorPow c (a + b)`.
* `iterMul c k : tensorPow c k ⟶ c` is the `k`-fold monoid multiplication (`0 ↦ η[c]`,
  `k + 1 ↦ (iterMul c k ▷ c) ≫ μ[c]`), and `iterMulBlock c m` is its blockwise tensor product.
* `F_map c f : tensorPow c m ⟶ tensorPow c n` acts on `f : Fin m →o Fin n` via
  `iterMulBlock c (fiberSize f)`.
* `theorem main` states both functor laws: `F_map c OrderHom.id = 𝟙 (tensorPow c n)` and
  `F_map c (g.comp f) = F_map c f ≫ F_map c g`.
-/

namespace OMA.S_mo_209644

open CategoryTheory MonoidalCategory

/-- Left-associated `n`-fold tensor power `c^{⊗ n}` in a monoidal category `B`. -/
noncomputable def tensorPow {B : Type*} [Category B] [MonoidalCategory B] (c : B) : ℕ → B
  | 0 => 𝟙_ B
  | n + 1 => tensorPow c n ⊗ c

/-- Canonical associativity isomorphism `c^{⊗ a} ⊗ c^{⊗ b} ≅ c^{⊗ (a + b)}`. -/
noncomputable def tensorPowAdd {B : Type*} [Category B] [MonoidalCategory B] (c : B) (a : ℕ) :
    ∀ b : ℕ, tensorPow c a ⊗ tensorPow c b ≅ tensorPow c (a + b)
  | 0 => ρ_ (tensorPow c a)
  | b + 1 => (α_ (tensorPow c a) (tensorPow c b) c).symm ≪≫ whiskerRightIso (tensorPowAdd c a b) c

/-- The `k`-fold multiplication `c^{⊗ k} ⟶ c` of a monoid object `c`. -/
noncomputable def iterMul {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c] :
    ∀ k : ℕ, tensorPow c k ⟶ c
  | 0 => MonObj.one
  | k + 1 => (iterMul c k ▷ c) ≫ MonObj.mul

/-- Blockwise tensor product `⨂_{i=0}^{n-1} μ^{m_i} : c^{⊗ ∑ i, m i} ⟶ c^{⊗ n}`. -/
noncomputable def iterMulBlock {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c] :
    ∀ {n : ℕ} (m : Fin n → ℕ), tensorPow c (∑ i : Fin n, m i) ⟶ tensorPow c n
  | 0, _ => eqToHom (by simp)
  | n + 1, m =>
    eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
      (tensorPowAdd c (∑ i : Fin n, m i.castSucc) (m (Fin.last n))).inv ≫
      (iterMulBlock c (fun i => m i.castSucc) ⊗ₘ iterMul c (m (Fin.last n)))

/-- The cardinality of the `i`-th fiber `{j : Fin m | f j = i}`. -/
def fiberSize {m n : ℕ} (f : Fin m →o Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m => f j = i).card

/-- Action of the canonical functor `Δ → B` on monotone maps `f : Fin m →o Fin n`. -/
noncomputable def F_map {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c]
    {m n : ℕ} (f : Fin m →o Fin n) : tensorPow c m ⟶ tensorPow c n :=
  have hsum : ∑ i : Fin n, fiberSize f i = m := by
    simpa [fiberSize] using
      (Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)).symm
  eqToHom (congrArg (tensorPow c) hsum.symm) ≫ iterMulBlock c (fiberSize f)

/-- For every monoidal category `B` and monoid object `c : B`, `F_map c` preserves identities
and composition, defining a functor from the augmented simplex category to `B`. -/
theorem main :
    ∀ {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c],
      (∀ n : ℕ, F_map c (OrderHom.id : Fin n →o Fin n) = 𝟙 (tensorPow c n)) ∧
      (∀ {m n k : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k),
        F_map c (g.comp f) = F_map c f ≫ F_map c g) := by
  sorry

end OMA.S_mo_209644
