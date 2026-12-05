import Mathlib

/-!
# Off-diagonal online size Ramsey numbers for paths

Source: https://arxiv.org/abs/2310.09377
-/

namespace OMA.S_arxiv_2310_09377

/-- The simple graph on `ℕ` induced by a finite edge set `E : Finset (Sym2 ℕ)`. -/
def edgeFinsetToGraph (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `HasPath G k` holds if `G` contains a subgraph isomorphic to the path `P_k` on `k`
vertices. -/
def HasPath (G : SimpleGraph ℕ) (k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, Function.Injective f ∧
    ∀ i : ℕ, (h : i + 1 < k) → G.Adj (f ⟨i, Nat.lt_of_succ_lt h⟩) (f ⟨i + 1, h⟩)

/-- `BuilderWinsIn k n R B t` asserts that in the online `(P_k, P_n)`-Ramsey game on `K_ℕ`
starting from red edge set `R` and blue edge set `B`, Builder has a winning strategy finishing
within at most `t` additional rounds regardless of Painter's colourings. -/
def BuilderWinsIn (k n : ℕ) : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → ℕ → Prop
  | R, B, 0 => HasPath (edgeFinsetToGraph R) k ∨ HasPath (edgeFinsetToGraph B) n
  | R, B, t + 1 =>
    HasPath (edgeFinsetToGraph R) k ∨ HasPath (edgeFinsetToGraph B) n ∨
      ∃ e : Sym2 ℕ, ¬ e.IsDiag ∧ e ∉ R ∧ e ∉ B ∧
        BuilderWinsIn k n (insert e R) B t ∧
        BuilderWinsIn k n R (insert e B) t

/-- The online size Ramsey number `r̃(P_k, P_n)` on `K_ℕ`: the minimum number of rounds in which
Builder can force a red copy of `P_k` or a blue copy of `P_n` under optimal play by both
players. -/
noncomputable def onlineSizeRamseyPath (k n : ℕ) : ℕ :=
  sInf {t : ℕ | BuilderWinsIn k n ∅ ∅ t}

theorem main :
    ∀ n : ℕ, 4 ≤ n → onlineSizeRamseyPath 4 n = Nat.ceil ((7 * (n : ℚ)) / 5) - 1 := by
  sorry

end OMA.S_arxiv_2310_09377
