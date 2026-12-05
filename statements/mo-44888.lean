import Mathlib

/-!
# Finding globally minimal row subsets of an integer matrix which generate the full row span

Source: https://mathoverflow.net/questions/44888
Credit: @marcusbuffett

Encode Set Cover using one column. Make k + 1 layers of the universe,
with one candidate row for each full layer. The original sets act in
all layers. Encode a row as the product of the primes for the points
it misses. A selection generates the full integer row lattice exactly
when its gcd is one. A selection of at most k rows leaves a layer
without its candidate row, so the original rows must cover that layer.
The construction uses polynomially many primes and products.
-/

namespace OMA.S_mo_44888

abbrev Rows (I : Type*) (k : ℕ) := I ⊕ Fin (k + 1)

def covers {U I : Type*} [DecidableEq U] {k : ℕ} (sets : I → Finset U)
    (i : Rows I k) (x : U × Fin (k + 1)) : Bool :=
  match i with
  | .inl s => decide (x.1 ∈ sets s)
  | .inr j => decide (j = x.2)

def row {U I : Type*} [Fintype U] [DecidableEq U] {k : ℕ} (sets : I → Finset U)
    (p : U × Fin (k + 1) ↪ ℕ) (i : Rows I k) : ℕ :=
  ∏ x ∈ Finset.univ.filter (fun x => covers sets i x = false), p x

def fallback (I : Type*) (k : ℕ) : Finset (Rows I k) :=
  Finset.univ.map Function.Embedding.inr

theorem main : ∀ (U I : Type*) [Fintype U] [Nonempty U] [DecidableEq U]
    (sets : I → Finset U) (k : ℕ) (p : U × Fin (k + 1) ↪ ℕ),
    (∀ x, (p x).Prime) →
    let a := row sets p
    (fallback I k).card = k + 1 ∧ (fallback I k).gcd a = 1 ∧
    ((∃ S : Finset (Rows I k), S.card ≤ k ∧ S.gcd a = 1) ↔
      ∃ T : Finset I, T.card ≤ k ∧ ∀ x : U, ∃ i ∈ T, x ∈ sets i) := by
  sorry

end OMA.S_mo_44888
