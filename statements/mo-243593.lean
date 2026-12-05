import Mathlib

/-!
# Inner automorphisms acts as identity on Hochschild homology (the main question: $u_*$ is the identity)

Source: https://mathoverflow.net/questions/243593
Credit: @isaiahadams7

The post asks:
'Let $A$ be a unital algebra and $u \in A$ be an invertible element. Let us consider
$u_n(a_0 \otimes a_1 \otimes ... \otimes a_n):=ua_0u^{-1} \otimes ua_1u^{-1} \otimes ... \otimes ua_nu^{-1}$.
Then $(u_n)_n$ is a chain map and it induces an arrow $u_*$ in Hochschild homology. Why $u_*$ is identity?'

`main` states that for every unital algebra `A` over a commutative ring `k`, every unit `u` of `A` and every
degree `n`, the map `u_n` sends each Hochschild `n`-cycle `x` to a cycle that differs from `x` by a Hochschild
boundary, which says exactly that `u_*` is the identity on `HH_n(A) = ker b / im b`. NOT covered: the request to
explain the dots in the formula for the homotopy `h_i`, and the question added in the LATER EDIT (whether an
algebra map inducing the identity on Hochschild homology also induces the identity on Hochschild cohomology).

Reading choices:
* 'unital algebra' is an associative unital algebra `A` over an arbitrary commutative ring `k` (`CommRing k`,
  `Ring A`, `Algebra k A`); tensor products are over `k`. The post names no ground ring; the book it cites works
  over the complex numbers, which is a special case.
* Hochschild homology is the homology of the standard Hochschild complex `C_n = A^{⊗(n+1)}`, modelled as
  `PiTensorProduct` over `Fin (n + 1)`, with differential `b = ∑_{i=0}^{n+1} (-1)^i d_i : C_{n+1} → C_n`, where
  `d_i (a_0 ⊗ ... ⊗ a_{n+1}) = a_0 ⊗ ... ⊗ a_i a_{i+1} ⊗ ... ⊗ a_{n+1}` for `i ≤ n` and
  `d_{n+1} (a_0 ⊗ ... ⊗ a_{n+1}) = a_{n+1} a_0 ⊗ a_1 ⊗ ... ⊗ a_n` (Loday, Cyclic Homology, 1.1.1). The differential
  out of `C_0` is zero, so every element of `C_0` is a cycle.
* The Hochschild homology groups are not built as objects. `u_* = id on HH_n` is stated in the equivalent
  elementwise form: for every cycle `x` of degree `n` there is `y` of degree `n + 1` with `b y = u_n x - x`.
  Degree `0` (no cycle condition) and degree `n + 1` (cycle condition `b x = 0`) are the two conjuncts.
* The faces `d_i` are defined by their formula on pure tensors through the universal property
  `PiTensorProduct.lift`; the tactic blocks inside `faceMultilinear` only check that the formula is multilinear.
* The answer is read as yes, it is the identity: `main` is the claim that `u_*` is the identity in every degree.

Disclosure: there are no answers on the page as of the dump. The post itself quotes the homotopy
`h = ∑ (-1)^i h_i` from Khalkhali (Lemma 3.5.1), and the comments (darij grinberg, Mamuka Jibladze) confirm the
formula and point to Loday, Cyclic Homology, 4.1.2; the LATER EDIT of the post says this settles the claim.
-/

open scoped TensorProduct
open PiTensorProduct

universe u v

namespace OMA.S_mo_243593

/-- The Hochschild chain module `C_n(A) = A^{⊗(n+1)}` over `k`, as a tensor power indexed by `Fin (n + 1)`. -/
abbrev HC (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) : Type (max u v) :=
  ⨂[k] _ : Fin (n + 1), A

/-- The `i`-th Hochschild face on tuples: `(a_0, ..., a_{n+1})` goes to
`(a_0, ..., a_i * a_{i+1}, ..., a_{n+1})` when `i ≤ n`, and to `(a_{n+1} * a_0, a_1, ..., a_n)` when `i = n + 1`. -/
def faceFun {A : Type v} [Ring A] (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → A) : Fin (n + 1) → A :=
  fun j =>
    if (i : ℕ) = n + 1 then (if (j : ℕ) = 0 then a (Fin.last (n + 1)) * a 0 else a j.castSucc)
    else if (j : ℕ) < i then a j.castSucc
    else if (j : ℕ) = i then a j.castSucc * a j.succ
    else a j.succ

/-- The multilinear map `(a_0, ..., a_{n+1}) ↦ ⨂ (faceFun n i a)`. The two tactic blocks only verify that
this formula is multilinear. -/
def faceMultilinear (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) (i : Fin (n + 2)) :
    MultilinearMap k (fun _ : Fin (n + 2) => A) (HC k A n) :=
  have key : ∀ (a : Fin (n + 2) → A) (l : Fin (n + 2)), ∃ (j0 : Fin (n + 1)) (c d : A), ∀ z : A,
      faceFun n i (Function.update a l z) = Function.update (faceFun n i a) j0 (c * z * d) := by
    intro a l
    have hl := l.isLt
    have hi := i.isLt
    have tac : ∀ (j0 : Fin (n + 1)) (c d : A),
        ((i : ℕ) = n + 1 ∧ (l : ℕ) = n + 1 ∧ (j0 : ℕ) = 0 ∧ c = 1 ∧ d = a 0) ∨
        ((i : ℕ) = n + 1 ∧ (l : ℕ) = 0 ∧ (j0 : ℕ) = 0 ∧ c = a (Fin.last (n + 1)) ∧ d = 1) ∨
        ((i : ℕ) = n + 1 ∧ (l : ℕ) ≠ n + 1 ∧ (l : ℕ) ≠ 0 ∧ (j0 : ℕ) = l ∧ c = 1 ∧ d = 1) ∨
        ((i : ℕ) ≠ n + 1 ∧ (l : ℕ) < i ∧ (j0 : ℕ) = l ∧ c = 1 ∧ d = 1) ∨
        ((i : ℕ) ≠ n + 1 ∧ (l : ℕ) = i ∧ (j0 : ℕ) = l ∧ c = 1 ∧ d = a j0.succ) ∨
        ((i : ℕ) ≠ n + 1 ∧ (l : ℕ) = i + 1 ∧ (j0 : ℕ) = i ∧ c = a j0.castSucc ∧ d = 1) ∨
        ((i : ℕ) ≠ n + 1 ∧ (l : ℕ) > i + 1 ∧ (j0 : ℕ) + 1 = l ∧ c = 1 ∧ d = 1) →
        ∀ z : A, faceFun n i (Function.update a l z) =
          Function.update (faceFun n i a) j0 (c * z * d) := by
      intro j0 c d h z
      funext j
      have hj := j.isLt
      have hj0 := j0.isLt
      simp only [faceFun, Function.update_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero,
        Fin.val_castSucc, Fin.val_succ]
      rcases h with ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, h4, rfl, rfl⟩ |
        ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ |
        ⟨h1, h2, h3, rfl, rfl⟩ <;>
      simp only [one_mul, mul_one] <;>
      split_ifs <;>
      first
        | rfl
        | omega
        | (congr 2; apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    by_cases h1 : (i : ℕ) = n + 1
    · by_cases h2 : (l : ℕ) = n + 1
      · exact ⟨0, 1, a 0, tac _ _ _ (by simp [h1, h2])⟩
      · by_cases h3 : (l : ℕ) = 0
        · exact ⟨0, a (Fin.last (n + 1)), 1, tac _ _ _ (by simp [h1, h3])⟩
        · exact ⟨⟨l, by omega⟩, 1, 1, tac _ _ _ (by simp [h1, h2, h3])⟩
    · rcases lt_trichotomy (l : ℕ) i with h | h | h
      · exact ⟨⟨l, by omega⟩, 1, 1, tac _ _ _ (by simp [h1, h])⟩
      · exact ⟨⟨l, by omega⟩, 1, a (Fin.succ ⟨l, by omega⟩), tac _ _ _ (by simp [h1, h])⟩
      · by_cases h4 : (l : ℕ) = i + 1
        · exact ⟨⟨i, by omega⟩, a (Fin.castSucc ⟨i, by omega⟩), 1, tac _ _ _ (by simp [h1, h4])⟩
        · exact ⟨⟨l - 1, by omega⟩, 1, 1, tac _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨h1, by omega, by simp only []; omega, rfl, rfl⟩))))))⟩
  MultilinearMap.mk' (fun a => tprod k (faceFun n i a))
    (fun a l x y => by
      obtain ⟨j0, c, d, h⟩ := key a l
      simp only [h, mul_add, add_mul, MultilinearMap.map_update_add])
    (fun a l r x => by
      obtain ⟨j0, c, d, h⟩ := key a l
      simp only [h, mul_smul_comm, smul_mul_assoc, MultilinearMap.map_update_smul])

/-- The `i`-th Hochschild face map `d_i : C_{n+1}(A) → C_n(A)`, the `k`-linear map determined by
`d_i (a_0 ⊗ ... ⊗ a_{n+1}) = ⨂ (faceFun n i a)`. -/
def face (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) (i : Fin (n + 2)) :
    HC k A (n + 1) →ₗ[k] HC k A n :=
  PiTensorProduct.lift (faceMultilinear k A n i)

/-- The Hochschild boundary `b = ∑_{i=0}^{n+1} (-1)^i d_i : C_{n+1}(A) → C_n(A)`. -/
def bdry (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :
    HC k A (n + 1) →ₗ[k] HC k A n :=
  ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • face k A n i

/-- The map `u_n : C_n(A) → C_n(A)` of the post,
`a_0 ⊗ ... ⊗ a_n ↦ u a_0 u⁻¹ ⊗ ... ⊗ u a_n u⁻¹`, for a unit `u` of `A`. -/
def conjMap (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A] (u : Aˣ) (n : ℕ) :
    HC k A n →ₗ[k] HC k A n :=
  PiTensorProduct.map (fun _ : Fin (n + 1) =>
    (LinearMap.mulLeft k (u : A)).comp (LinearMap.mulRight k ((u⁻¹ : Aˣ) : A)))

/-- For a unital algebra `A` over a commutative ring `k` and a unit `u` of `A`, conjugation by `u` acts as the
identity on Hochschild homology: every element `x` of `C_0(A)` satisfies `u_0 x - x = b y` for some `y`, and for
every `n` every Hochschild cycle `x` in `C_{n+1}(A)` satisfies `u_{n+1} x - x = b y` for some `y` in `C_{n+2}(A)`. -/
theorem main : ∀ (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] (u : Aˣ),
    (∀ x : HC k A 0, ∃ y : HC k A 1, bdry k A 0 y = conjMap k u 0 x - x) ∧
    ∀ (n : ℕ) (x : HC k A (n + 1)), bdry k A n x = 0 →
      ∃ y : HC k A (n + 2), bdry k A (n + 1) y = conjMap k u (n + 1) x - x := by
  sorry

end OMA.S_mo_243593
