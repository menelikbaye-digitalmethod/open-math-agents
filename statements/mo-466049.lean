import Mathlib

namespace OMA.S_mo_466049

open scoped BigOperators

/-- A module over the Boolean incidence algebra, in its equivalent diagram form.
The idempotent for a subset selects its vertex space. The interval basis
elements give the maps for inclusions. -/
structure CubeModule (n : ℕ) (k : Type) [Field k] where
  dim : Finset (Fin n) → ℕ
  arrow : (U V : Finset (Fin n)) → Matrix (Fin (dim V)) (Fin (dim U)) k
  arrow_id : ∀ U, arrow U U = 1
  arrow_comp : ∀ {U V W}, U ⊆ V → V ⊆ W → arrow V W * arrow U V = arrow U W

def CubeModule.Indecomposable {n : ℕ} {k : Type} [Field k] (M : CubeModule n k) : Prop :=
  (∃ U, 0 < M.dim U) ∧
    ∀ (e : (U : Finset (Fin n)) → Matrix (Fin (M.dim U)) (Fin (M.dim U)) k),
      (∀ U V, U ⊆ V → e V * M.arrow U V = M.arrow U V * e U) →
      (∀ U, e U * e U = e U) →
      (∀ U, e U = 0) ∨ (∀ U, e U = 1)

abbrev Cochain (n : ℕ) (k : Type) := Finset (Fin n) → ℕ → k

def ToDegree {n : ℕ} (T : Finset (Fin n)) (r : ℕ) (U : Finset (Fin n)) : Prop :=
  U ⊆ T ∧ (T \ U).card = r

def FromDegree {n : ℕ} (B : Finset (Fin n)) (r : ℕ) (U : Finset (Fin n)) : Prop :=
  B ⊆ U ∧ (U \ B).card = r

/-- Differential obtained by applying Hom(M, −) to the cubical injective
resolution of the simple at T. Only coordinates in the specified degree count. -/
def toDifferential {n : ℕ} {k : Type} [Field k] (M : CubeModule n k)
    (T : Finset (Fin n)) (b : Cochain n k) (U : Finset (Fin n)) (i : Fin (M.dim U)) : k :=
  ∑ a ∈ T \ U, (-1 : k) ^ (((T \ U).filter (· < a)).card) *
    ∑ j : Fin (M.dim (insert a U)), M.arrow U (insert a U) j i * b (insert a U) j.val

/-- Differential obtained by applying Hom(−, M) to the cubical projective
resolution of the simple at B. -/
def fromDifferential {n : ℕ} {k : Type} [Field k] (M : CubeModule n k)
    (B : Finset (Fin n)) (b : Cochain n k) (U : Finset (Fin n)) (i : Fin (M.dim U)) : k :=
  ∑ a ∈ U \ B, (-1 : k) ^ (((U \ B).filter (· < a)).card) *
    ∑ j : Fin (M.dim (U.erase a)), M.arrow (U.erase a) U i j * b (U.erase a) j.val

/-- Nonvanishing of Ext^r(M, S_T), with S_T the simple concentrated at T. -/
def ExtToSimple {n : ℕ} {k : Type} [Field k] (M : CubeModule n k)
    (T : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ z : Cochain n k,
    (∀ U, ToDegree T (r + 1) U → ∀ i, toDifferential M T z U i = 0) ∧
    ¬ ∃ b : Cochain n k, ∀ U, ToDegree T r U → ∀ i : Fin (M.dim U),
      z U i.val = if r = 0 then 0 else toDifferential M T b U i

/-- Nonvanishing of Ext^r(S_B, M), with S_B the simple concentrated at B. -/
def ExtFromSimple {n : ℕ} {k : Type} [Field k] (M : CubeModule n k)
    (B : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ z : Cochain n k,
    (∀ U, FromDegree B (r + 1) U → ∀ i, fromDifferential M B z U i = 0) ∧
    ¬ ∃ b : Cochain n k, ∀ U, FromDegree B r U → ∀ i : Fin (M.dim U),
      z U i.val = if r = 0 then 0 else fromDifferential M B b U i

/-- Testing Ext against the simple modules detects both homological dimensions
for a finite dimensional algebra. This is the proposed bound pd M + id M ≤ n. -/
theorem main :
    ∀ (n : ℕ) (k : Type) [Field k] (M : CubeModule n k), M.Indecomposable →
      ∀ T B r s, ExtToSimple M T r → ExtFromSimple M B s → r + s ≤ n := by sorry

end OMA.S_mo_466049
