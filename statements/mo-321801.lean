import Mathlib

/-!
# Reversible varieties (`k + 1`-ary quasigroups and `0`-`1` matrices with `A^k = J_n`)

Source: https://mathoverflow.net/questions/321801
Problem by Joseph Van Name on MathOverflow (CC BY-SA 4.0) and the characterization in MO #403588.

A variety of algebras is **reversible** if each `n`-ary fundamental operation `op` sits as the
first component of an invertible tuple map `G : (Fin m → X) ≃ (Fin r → X)` (`n ≤ m`, `0 < r`).
Generalizing quasigroups, a `k + 1`-ary quasigroup on `X` (`k ≥ 1`) consists of operations
`S, T : Fin k → X → (Fin k → X) → X` and `Gamma : Fin k → (Fin k → X) → (Fin k → X) → X`
such that `f_i(u) = (S_r(i, u))_r` and `g_i(u) = (T_r(i, u))_r` are mutual inverses for every
`i : X`, and the induced binary operations `w · v = (f_{w_0} ∘ ⋯ ∘ f_{w_{k-1}})(v)` and
`(v / u)_r = Gamma_r(v, u)` satisfy `(v / u) · u = v` and `(w · u) / u = w`.

We formalize the five core results:
1. **Reversibility:** Every fundamental operation `S_r`, `T_r`, `Gamma_r` of a `k + 1`-ary
   quasigroup is reversible (and `(X^k, ·, \, /)` satisfies all quasigroup identities).
2. **Regularity of `0`-`1` roots of `J_n`:** If `k ≥ 1`, `n ≥ 1`, and `A : Matrix (Fin n) (Fin n) ℕ`
   is a `0`-`1` matrix with `A^k = J_n` (all ones), then there exists `m ≥ 1` such that every row
   sum and every column sum of `A` equals `m`, and `n = m^k`.
3. **Forward correspondence:** Every finite `k + 1`-ary quasigroup on `Fin m` (`k ≥ 1`, `m ≥ 1`)
   yields a `0`-`1` matrix `A` indexed by `Fin k → Fin m` (the sum of the permutation matrices of
   `f_0, ..., f_{m-1}`) satisfying `A^k = J`.
4. **Converse correspondence (via Hall's marriage theorem):** Every `n × n` `0`-`1` matrix `A`
   with `A^k = J_n` (`k ≥ 1`, `n ≥ 1`) arises as the associated matrix (up to a bijection
   `(Fin k → Fin m) ≃ Fin n`) of a `k + 1`-ary quasigroup on `Fin m` with `n = m^k`.
5. **Existence for all `k ≥ 1, m ≥ 1`:** Explicit shift-register `k + 1`-ary quasigroups on
   `Fin m` (and hence `m^k × m^k` `0`-`1` matrices `A` with `A^k = J_{m^k}`) exist for all
   `k ≥ 1` and `m ≥ 1`.
-/

namespace OMA.S_mo_321801

/-- Fold a list of unary operations from right to left:
`applyList f [a_0, ..., a_{t-1}] v = f a_0 (⋯ (f a_{t-1} v) ⋯)`. -/
def applyList {X Y : Type} (f : X → Y → Y) : List X → Y → Y
  | [], v => v
  | a :: l, v => f a (applyList f l v)

/-- A `k + 1`-ary quasigroup on a type `X` (a reversible variety generalizing quasigroups). -/
structure KQuasigroup (X : Type) (k : ℕ) where
  S : Fin k → X → (Fin k → X) → X
  T : Fin k → X → (Fin k → X) → X
  Gamma : Fin k → (Fin k → X) → (Fin k → X) → X
  fg_inv : ∀ (i : X) (u : Fin k → X), (fun r => S r i (fun s => T s i u)) = u
  gf_inv : ∀ (i : X) (u : Fin k → X), (fun r => T r i (fun s => S s i u)) = u
  rdiv_mul : ∀ (v u : Fin k → X),
    applyList (fun i x r => S r i x) (List.ofFn (fun r => Gamma r v u)) u = v
  mul_rdiv : ∀ (w u : Fin k → X),
    (fun r => Gamma r (applyList (fun i x r => S r i x) (List.ofFn w) u) u) = w

/-- The forward tuple map `f_i(u) = (S_r(i, u))_r` of a `k + 1`-ary quasigroup. -/
def KQuasigroup.fOp {X : Type} {k : ℕ} (Q : KQuasigroup X k) (i : X) (u : Fin k → X) :
    Fin k → X :=
  fun r => Q.S r i u

/-- The inverse tuple map `g_i(u) = (T_r(i, u))_r` of a `k + 1`-ary quasigroup. -/
def KQuasigroup.gOp {X : Type} {k : ℕ} (Q : KQuasigroup X k) (i : X) (u : Fin k → X) :
    Fin k → X :=
  fun r => Q.T r i u

/-- The induced quasigroup multiplication `w · v = (f_{w_0} ∘ ⋯ ∘ f_{w_{k-1}})(v)`. -/
def KQuasigroup.mul {X : Type} {k : ℕ} (Q : KQuasigroup X k) (w v : Fin k → X) :
    Fin k → X :=
  applyList Q.fOp (List.ofFn w) v

/-- The induced left division `w \ v = (g_{w_{k-1}} ∘ ⋯ ∘ g_{w_0})(v)`. -/
def KQuasigroup.ldiv {X : Type} {k : ℕ} (Q : KQuasigroup X k) (w v : Fin k → X) :
    Fin k → X :=
  applyList Q.gOp (List.ofFn w).reverse v

/-- The induced right division `(v / u)_r = Gamma_r(v, u)`. -/
def KQuasigroup.rdiv {X : Type} {k : ℕ} (Q : KQuasigroup X k) (v u : Fin k → X) :
    Fin k → X :=
  fun r => Q.Gamma r v u

/-- An `n`-ary operation `op : (Fin n → X) → X` is reversible if it sits as coordinate `0`
of a bijection `G : (Fin m → X) ≃ (Fin r → X)` with `n ≤ m` and `0 < r`. -/
def IsReversibleOp {X : Type} {n : ℕ} (op : (Fin n → X) → X) : Prop :=
  ∃ (m r : ℕ) (hnm : n ≤ m) (hr : 0 < r) (G : (Fin m → X) ≃ (Fin r → X)),
    ∀ x : Fin m → X, G x ⟨0, hr⟩ = op (fun j => x ⟨j.1, lt_of_lt_of_le j.2 hnm⟩)

/-- The all-ones matrix `J` on an index type `ι`. -/
def allOnesMat (ι : Type) : Matrix ι ι ℕ :=
  Matrix.of (fun _ _ => 1)

/-- The associated matrix of a `k + 1`-ary quasigroup on `Fin m`:
`A_{u, v} = |{i : Fin m | f_i(v) = u}|`. -/
def assocMat {m k : ℕ} (Q : KQuasigroup (Fin m) k) :
    Matrix (Fin k → Fin m) (Fin k → Fin m) ℕ :=
  Matrix.of (fun u v => (Finset.univ.filter (fun i : Fin m => Q.fOp i v = u)).card)

theorem main :
    (∀ (X : Type) (k : ℕ) (Q : KQuasigroup X k), 1 ≤ k →
      (∀ u v, Q.mul u (Q.ldiv u v) = v) ∧
      (∀ u v, Q.ldiv u (Q.mul u v) = v) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.S r (x 0) (fun j => x j.succ))) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.T r (x 0) (fun j => x j.succ))) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (2 * k) → X =>
        Q.Gamma r (fun j => x ⟨j.1, by omega⟩) (fun j => x ⟨k + j.1, by omega⟩)))) ∧
    (∀ (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      1 ≤ k → 1 ≤ n →
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      A ^ k = allOnesMat (Fin n) →
      ∃ m : ℕ, 1 ≤ m ∧
        (∀ i, ∑ j, A i j = m) ∧
        (∀ j, ∑ i, A i j = m) ∧
        n = m ^ k) ∧
    (∀ (k m : ℕ) (Q : KQuasigroup (Fin m) k),
      1 ≤ k → 1 ≤ m →
      (∀ u v, assocMat Q u v = 0 ∨ assocMat Q u v = 1) ∧
      assocMat Q ^ k = allOnesMat (Fin k → Fin m)) ∧
    (∀ (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      1 ≤ k → 1 ≤ n →
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      A ^ k = allOnesMat (Fin n) →
      ∃ (m : ℕ) (_ : 1 ≤ m) (e : (Fin k → Fin m) ≃ Fin n) (Q : KQuasigroup (Fin m) k),
        n = m ^ k ∧ ∀ u v, assocMat Q u v = A (e u) (e v)) ∧
    (∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
      Nonempty (KQuasigroup (Fin m) k) ∧
      ∃ A : Matrix (Fin (m ^ k)) (Fin (m ^ k)) ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A ^ k = allOnesMat (Fin (m ^ k))) := by
  sorry

end OMA.S_mo_321801
