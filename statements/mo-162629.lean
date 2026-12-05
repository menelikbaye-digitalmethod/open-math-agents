import Mathlib
/-! # Decomposition of a representation of SU(N) into representations of SU(N-1)
https://mathoverflow.net/questions/162629

We use the Gelfand–Tsetlin character model: a basis vector is a whole
interlacing triangular pattern. Its diagonal weight has coordinates the
successive row-sum increments. On the special unitary torus only adjacent
differences of the diagonal weight matter. Thus a weight-preserving bijection
of pattern bases gives a character identity, hence an irrep decomposition.
-/
namespace OMA.S_mo_162629
abbrev Row (d : ℕ) := Fin d → ℤ
def Pat : (d : ℕ) → Row d → Type
| 0, _ => Unit
| d+1, a => Σ b : {b : Row d // ∀ i, a i.succ ≤ b i ∧ b i ≤ a i.castSucc}, Pat d b.val

def diag : {d : ℕ} → {a : Row d} → Pat d a → Row d
| 0, _, _ => Fin.elim0
| d+1, a, p => Fin.lastCases ((∑ i, a i) - ∑ i, p.1.val i) (diag p.2)
def gaps {d : ℕ} (a : Row (d+1)) : Row d := fun i => a i.castSucc - a i.succ
/-- Dynkin labels of the top row are n. The summand indexed by k has
Dynkin labels k_j + (n_{j+1}-k_{j+1}); endpoint fundamental weights vanish.
Restriction to the upper-left block forgets the final diagonal coordinate. -/
theorem main : ∀ (d : ℕ) (a : Row (d+2)) (n : Fin (d+1) → ℕ) (h : ∀ i, gaps a i = n i),
  let K := (i : Fin (d+1)) → Fin (n i + 1)
  Fintype.card K = ∏ i, (n i + 1) ∧
  ∃ b : K → Row (d+1), (∀ k i, gaps (b k) i = (k i.castSucc).val + ((n i.succ : ℤ) - (k i.succ).val)) ∧
    ∃ e : Pat (d+2) a ≃ Σ k : K, Pat (d+1) (b k), ∀ p,
      gaps (fun i => diag p i.castSucc) = gaps (diag (e p).2) := by sorry
end OMA.S_mo_162629
