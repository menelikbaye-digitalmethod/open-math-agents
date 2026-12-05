import Mathlib

/-!
# Quadratic binary optimization for weighted sensor placement

Speziali et al., equations (11)–(16). A subset is the support of a binary
assignment. Edge weights include the edge-coverage multiplier, and vertex
costs may incorporate accessibility and demand as in (17). The theorem
characterizes all global minimizers for both the exact and capped budgets.

In the one-hot encoding, the set D lists the allowed sensor counts. The text
before (14) includes zero, whereas the displayed sums begin at one. Taking
D to be either interval implements the corresponding convention. Binary bits
can also be written as (1 + spin)/2 for spins in {-1,1}.

Source: https://arxiv.org/abs/2108.04075
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2108_04075

variable {V : Type} [Fintype V] [DecidableEq V]

def bit (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

def loss (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (S : Finset V) :=
  (∑ e ∈ E.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S), w e) + ∑ i ∈ S, c i

def quadratic (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (S : Finset V) :=
  (∑ e ∈ E, w e * (1-bit S e.1) * (1-bit S e.2)) + ∑ i, c i * bit S i

def fixed (s : ℕ) (S : Finset V) : ℤ := ((S.card : ℤ)-s)^2

def oneHot (D : Finset ℕ) (S : Finset V) (Y : Finset D) : ℤ :=
  (1-(Y.card : ℤ))^2 + ((∑ k ∈ Y, ((k.val : ℕ) : ℤ))-(S.card : ℤ))^2

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (w : V × V → ℝ) (c : V → ℝ), (∀ e ∈ E, 0 ≤ w e) → (∀ i, 0 ≤ c i) →
    ∀ (S₀ : Finset V) (B : ℝ), loss E w c S₀ < B →
    (∀ S : Finset V, quadratic E w c S = loss E w c S) ∧
    (∀ (s : ℕ), S₀.card = s → ∀ S : Finset V,
      (∀ T, quadratic E w c S + B * fixed s S ≤ quadratic E w c T + B * fixed s T) ↔
      S.card = s ∧ ∀ T : Finset V, T.card = s → loss E w c S ≤ loss E w c T) ∧
    (∀ D : Finset ℕ, S₀.card ∈ D → ∀ (S : Finset V) (Y : Finset D),
      (∀ T Z, quadratic E w c S + B * oneHot D S Y ≤ quadratic E w c T + B * oneHot D T Z) ↔
      (∃ k : D, Y = {k} ∧ k.val = S.card) ∧
      ∀ T : Finset V, T.card ∈ D → loss E w c S ≤ loss E w c T) := by sorry

end OMA.S_arxiv_2108_04075
