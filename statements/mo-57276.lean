import Mathlib

open scoped BigOperators

namespace OMA.S_mo_57276

/-- Convolution on the symmetric group `S_m`: `(g ⋆ h)(π) = ∑_ρ g(ρ) h(ρ⁻¹ π)`. -/
def conv {m : ℕ} (g h : Equiv.Perm (Fin m) → ℂ) : Equiv.Perm (Fin m) → ℂ :=
  fun π => ∑ ρ : Equiv.Perm (Fin m), g ρ * h (ρ⁻¹ * π)

/-- The Fourier transform of `f : S_m → ℂ` at a matrix representation `r` of `S_m`:
`f̂(r) = ∑_π f(π) r(π)`. -/
def fourier {m d : ℕ} (r : Equiv.Perm (Fin m) →* Matrix (Fin d) (Fin d) ℂ)
    (f : Equiv.Perm (Fin m) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ π : Equiv.Perm (Fin m), f π • r π

/-- `S_n` sitting inside `S_{n+1}` as the stabiliser of the point `0`. -/
def emb {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

/-- Left coset representatives of `S_n` in `S_{n+1}`: the transpositions `(0 p)`. -/
def rep {n : ℕ} (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap 0 p

/-- The `j`-th descendant of `h : S_{n+1} → ℂ`, i.e. its restriction to the coset `(0 j) S_n`,
viewed as a function on `S_n`; its `S_n`-Fourier transforms are the `n + 1` independent
`S_n`-transforms that Clausen's FFT combines into the transform of `h`. -/
def slice {n : ℕ} (h : Equiv.Perm (Fin (n + 1)) → ℂ) (j : Fin (n + 1)) :
    Equiv.Perm (Fin n) → ℂ :=
  fun τ => h (rep j * emb τ)

/-- The two-sided restriction of `g : S_{n+1} → ℂ` to `(0 k) S_n (0 j)⁻¹`, viewed as a
function on `S_n`. -/
def biSlice {n : ℕ} (g : Equiv.Perm (Fin (n + 1)) → ℂ) (k j : Fin (n + 1)) :
    Equiv.Perm (Fin n) → ℂ :=
  fun τ => g (rep k * emb τ * (rep j)⁻¹)

/-- How convolution on `S_{n+1}` descends to `S_n`.
(1) Every permutation lies in exactly one coset `(0 p) S_n`, so a function on `S_{n+1}` is the
same as its `n + 1` descendants on `S_n`.
(2) The `k`-th descendant of `g ⋆ h` is a sum of `n + 1` convolutions on `S_n`:
`(g ⋆ h)_k = ∑_j g_{k j} ⋆ h_j`, where `h_j` are the descendants of `h` and `g_{k j}` are the
two-sided restrictions of `g` (left multiplication by `g` is an `(n+1) × (n+1)` matrix over
the group algebra of `S_n`).
(3) In Fourier space, at every representation `r` of `S_n`:
`FT((g ⋆ h)_k)(r) = ∑_j FT(g_{k j})(r) · FT(h_j)(r)`. -/
theorem main :
    (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))),
      ∃! pt : Fin (n + 1) × Equiv.Perm (Fin n), rep pt.1 * emb pt.2 = π) ∧
    (∀ (n : ℕ) (g h : Equiv.Perm (Fin (n + 1)) → ℂ) (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      slice (conv g h) k τ = ∑ j : Fin (n + 1), conv (biSlice g k j) (slice h j) τ) ∧
    (∀ (n d : ℕ) (r : Equiv.Perm (Fin n) →* Matrix (Fin d) (Fin d) ℂ)
      (g h : Equiv.Perm (Fin (n + 1)) → ℂ) (k : Fin (n + 1)),
      fourier r (slice (conv g h) k) =
        ∑ j : Fin (n + 1), fourier r (biSlice g k j) * fourier r (slice h j)) := by
  sorry

end OMA.S_mo_57276
