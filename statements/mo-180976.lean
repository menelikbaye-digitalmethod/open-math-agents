import Mathlib
/-! # Weighted graph similarity
https://mathoverflow.net/questions/180976

Label the deleted vertex `none`. The edge from `none` to `some v` has variable
weight `t`; all remaining edges have weights encoded by `w` (offset by one).
-/
namespace OMA.S_mo_180976
open BigOperators
abbrev V (k : ℕ) := Option (Fin k)
def d {k : ℕ} (v : Fin k) : Sym2 (V k) := s(none, some v)
abbrev Other {k : ℕ} (G : SimpleGraph (V k)) (v : Fin k) := {e : Sym2 (V k) // e ∈ G.edgeSet ∧ e ≠ d v}

def weight {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj] (v : Fin k)
    (w : Other G v → Fin N) (e : Sym2 (V k)) : ℤ :=
  if h : e ∈ G.edgeSet ∧ e ≠ d v then (w ⟨e,h⟩).val + (1 : ℤ) else 0

def minor {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj] (v : Fin k)
    (w : Other G v → Fin N) (t : ℤ) : Matrix (Fin k) (Fin k) ℤ := fun i j =>
  if i = j then (∑ a : V k, weight G v w s(some i,a)) + if i = v then t else 0
  else -weight G v w s(some i,some j)

def hits (N : ℕ) (b a x : ℤ) : ℕ :=
  if a = 0 then (if x = b then N else 0) else
  if a ∣ x-b ∧ 1 ≤ (x-b)/a ∧ (x-b)/a ≤ N then 1 else 0

def freq {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj] (v : Fin k) (x : ℤ) : ℕ :=
  ∑ w : Other G v → Fin N, let b := (minor G v w 0).det; hits N b ((minor G v w 1).det-b) x

def values {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj] (v : Fin k) : Finset ℤ :=
  Finset.univ.biUnion fun w : Other G v → Fin N => let b := (minor G v w 0).det;
    Finset.univ.image fun u : Fin N => b + ((u.val : ℤ)+1)*((minor G v w 1).det-b)

theorem main : ∀ (k N : ℕ) (_ : 2 ≤ k) (_ : 0 < N) (G : SimpleGraph (V k)) [DecidableRel G.Adj],
    G.Connected → (∀ z : V k, (G.induce {y | y ≠ z}).Connected) → ∀ v : Fin k, G.Adj none (some v) →
    (∀ x, x ∈ values (N:=N) G v ↔ ∃ (w : Other G v → Fin N) (u : Fin N), (minor G v w (u.val+1)).det = x) ∧
    (∀ x, freq (N:=N) G v x = (Finset.univ.filter fun p : (Other G v → Fin N) × Fin N => (minor G v p.1 (p.2.val+1)).det = x).card) ∧
    ∑ x ∈ values (N:=N) G v, freq (N:=N) G v x = N ^ G.edgeFinset.card := by sorry
end OMA.S_mo_180976
