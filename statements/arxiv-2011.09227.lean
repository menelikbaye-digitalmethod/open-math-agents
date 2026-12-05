import Mathlib

/-!
# Simple reflections of the root system J_{k,n} in coordinates

Source: https://arxiv.org/abs/2011.09227 (Karin Baur, Dusko Bogdanic, Ana Garcia Elsener,
Jian-Rong Li, Rigid indecomposable modules in Grassmannian cluster categories, Lemma 2.12
(label lem:action of Weyl group on root system), Section 2.4)

Setting of the paper (Section 2.4): n ≥ 4 and 1 ≤ k ≤ n/2. On ℝ^n with standard basis
e_1, …, e_n,

> (x,y) = ∑_{i=1}^n x_i y_i + (2−k)/k^2 (∑_{i=1}^n x_i)(∑_{i=1}^n y_i).
> Define α_i = −e_i + e_{i+1} for i ∈ [n−1] and β = e_1 + e_2 + ⋯ + e_k. [...] It will also be
> convenient to use α_n for β [...]. For any root α of J_{k,n} and v ∈ ℝ^n,
> s_α(v) = v − 2 (v,α)/(α,α) α. [...] we write s_i = s_{α_i} with i ∈ [n−1] and s_β = s_{α_n}.
>
> Lemma 2.12. For i ∈ [n−1], x = (x_1,…,x_n) = ∑_{i=1}^n x_i e_i ∈ ℤ^n, we have that s_i(x) is
> obtained from x by interchanging x_i and x_{i+1}, and
> s_n(x) = (x_1+r, …, x_k+r, x_{k+1}, …, x_n), where r = x_{k+1} + … + x_n − 2 (1/k) ∑_{i=1}^n x_i.

What is stated: Lemma 2.12, both parts, for all n ≥ 4, 1 ≤ k ≤ n/2 and x ∈ ℤ^n.

Conventions: indices are 0-based, `Fin n` = {0, …, n−1}, so the paper's coordinate x_i is
`x ⟨i − 1, _⟩`; ℤ^n is `Fin n → ℤ`, viewed in ℝ^n coordinatewise. `ip k x y` is the inner
product (x,y) above, `refl k α v` is s_α(v) (with Lean's division, but (α,α) = 2 ≠ 0 for the
simple roots used here). For the paper's i ∈ [n−1], α_i = e_{i+1} − e_i is `alpha a b` with
a = i − 1 and b = a + 1 (0-based indices of e_i, e_{i+1}); interchanging x_i and x_{i+1} is
precomposition with `Equiv.swap a b`. β = e_1 + ⋯ + e_k is `beta k` (the 0-based coordinates
j < k equal 1), and x_{k+1} + … + x_n is the sum over the 0-based indices j ≥ k.
-/

namespace OMA.S_arxiv_2011_09227

/-- The inner product `(x, y)` on `ℝ^n` attached to the root system `J_{k,n}`. -/
noncomputable def ip (k : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i + (2 - (k : ℝ)) / (k : ℝ) ^ 2 * (∑ i, x i) * (∑ i, y i)

/-- The reflection `s_α(v) = v − 2 (v,α)/(α,α) α`. -/
noncomputable def refl (k : ℕ) {n : ℕ} (α v : Fin n → ℝ) : Fin n → ℝ :=
  fun j => v j - 2 * ip k v α / ip k α α * α j

/-- The vector `e_b − e_a` (for `b = a + 1` this is the simple root `α_{a+1}` of the paper). -/
noncomputable def alpha {n : ℕ} (a b : Fin n) : Fin n → ℝ :=
  fun j => (if j = b then 1 else 0) - (if j = a then 1 else 0)

/-- The simple root `β = e_1 + ⋯ + e_k`. -/
noncomputable def beta (k : ℕ) {n : ℕ} : Fin n → ℝ :=
  fun j => if j.val < k then 1 else 0

theorem main : ∀ k n : ℕ, 4 ≤ n → 1 ≤ k → 2 * k ≤ n → ∀ x : Fin n → ℤ,
    (∀ a b : Fin n, b.val = a.val + 1 →
      refl k (alpha a b) (fun j => (x j : ℝ)) = fun j => (x (Equiv.swap a b j) : ℝ)) ∧
    refl k (beta k) (fun j => (x j : ℝ)) =
      fun j => if j.val < k then
        (x j : ℝ) + ((∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ))
          - 2 * (1 / (k : ℝ)) * ∑ i, (x i : ℝ))
      else (x j : ℝ) := by
  sorry

end OMA.S_arxiv_2011_09227
