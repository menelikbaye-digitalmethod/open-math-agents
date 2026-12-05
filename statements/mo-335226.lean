import Mathlib

/-!
# Smith normal form of conjugacy class actions

Source: https://mathoverflow.net/questions/335226
Credit: @thechendev-tech

Let `ℚ[S_n]` be the group algebra over `ℚ` of the symmetric group `S_n`. For each partition `μ`
of `n`, let `K_μ` denote the sum of all permutations of cycle type `μ` in `ℚ[S_n]`; the sums
`{K_μ}` form a `ℚ`-basis of the center `Z_n` of `ℚ[S_n]`. Left multiplication by `K_{(n)}`
(the sum of all `n`-cycles) acts on `Z_n` with an integer matrix `M` in the basis `{K_μ}`.

Richard Stanley posed two specific conjectures for the nonzero diagonal entries of the Smith
normal form of `M` over `ℤ`:
(a) If `n = p` is an odd prime, the nonzero SNF terms are `k!` for `k` even and `2 * k!` for `k`
    odd, for `0 ≤ k ≤ p - 1`.
(b) If `n = 2p` is twice an odd prime, the nonzero SNF terms are `k!` for `0 ≤ k ≤ 2p - 1`,
    except that `p!` is omitted and `(p - 1)!` appears twice.

Both conjectures are stated below as a conjunction. Note that the basis `{K_μ}` is linearly
independent over `ℚ`, so the action matrix `M` satisfying `IsActionMatrix` is unique.
-/

namespace OMA.S_mo_335226

/-- The conjugacy class of permutations in `S_n` with cycle-length partition `μ`. -/
def conjClass {n : ℕ} (μ : Nat.Partition n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => σ.partition.parts = μ.parts

/-- The sum `K_μ` of all elements in the conjugacy class `μ`, inside `ℚ[S_n]`. -/
noncomputable def classSum {n : ℕ} (μ : Nat.Partition n) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ σ ∈ conjClass μ, MonoidAlgebra.single σ 1

/-- `M` is the integer matrix of left multiplication by `K_lam` on the center of `ℚ[S_n]`
with respect to the conjugacy-class basis `{K_μ : μ ⊢ n}`. -/
def IsActionMatrix {n : ℕ} (lam : Nat.Partition n)
    (M : Matrix (Nat.Partition n) (Nat.Partition n) ℤ) : Prop :=
  ∀ μ : Nat.Partition n,
    classSum lam * classSum μ = ∑ ν : Nat.Partition n, (M ν μ : ℚ) • classSum ν

/-- `M` has Smith normal form over `ℤ` with nonzero invariant factors `d`:
`d` is a divisibility chain of positive integers, and there exist unimodular integer matrices
`U, V` such that `U * M * V` is diagonal with nonnegative integer entries whose nonzero
entries (with multiplicity) are `d`. -/
def HasSmithNormalForm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (d : List ℕ) : Prop :=
  (∀ x ∈ d, 0 < x) ∧
  d.Pairwise (· ∣ ·) ∧
  ∃ (U V : Matrix α α ℤ) (diag : α → ℕ),
    IsUnit U.det ∧ IsUnit V.det ∧
    U * M * V = Matrix.diagonal (fun a => (diag a : ℤ)) ∧
    (Finset.univ.val.map diag).filter (· ≠ 0) = (d : Multiset ℕ)

/-- Conjectured nonzero SNF entries for `n = p` an odd prime: `k!` for `k` even and
`2 * k!` for `k` odd (`0 ≤ k ≤ p - 1`). -/
def snfPrime (p : ℕ) : List ℕ :=
  (List.range p).map fun k => if Even k then k.factorial else 2 * k.factorial

/-- Conjectured nonzero SNF entries for `n = 2p` with `p` an odd prime: `k!` for
`0 ≤ k ≤ 2p - 1`, except `p!` is omitted and `(p - 1)!` appears twice. -/
def snfTwicePrime (p : ℕ) : List ℕ :=
  (List.range (2 * p)).map fun k => if k = p then (p - 1).factorial else k.factorial

theorem main :
    (∀ p : ℕ, p.Prime → Odd p →
      ∃ M : Matrix (Nat.Partition p) (Nat.Partition p) ℤ,
        IsActionMatrix (Nat.Partition.indiscrete p) M ∧
        HasSmithNormalForm M (snfPrime p)) ∧
    (∀ p : ℕ, p.Prime → Odd p →
      ∃ M : Matrix (Nat.Partition (2 * p)) (Nat.Partition (2 * p)) ℤ,
        IsActionMatrix (Nat.Partition.indiscrete (2 * p)) M ∧
        HasSmithNormalForm M (snfTwicePrime p)) := by
  sorry

end OMA.S_mo_335226
