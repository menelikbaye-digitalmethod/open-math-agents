import Mathlib

/-!
# A polynomial-time construction increasing a bipartite matching count by one

Source: https://mathoverflow.net/questions/403860
Credit: @romechenko

A graph is encoded by its two part sizes followed by the adjacency matrix.
The machine receives this encoding alone. A perfect matching is a
bijection between the parts whose assigned pairs are edges.
-/

namespace OMA.S_mo_403860

def encode {l r : ℕ} (A : Fin l → Fin r → Bool) : List Bool :=
  List.replicate l true ++ [false] ++ List.replicate r true ++ [false] ++
    (List.ofFn fun i : Fin l => List.ofFn (A i)).flatten

noncomputable def matchings {l r : ℕ} (A : Fin l → Fin r → Bool) : ℕ :=
  Nat.card {e : Fin l ≃ Fin r // ∀ i, A i (e i) = true}

theorem main :
    ∃ transform : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id transform) ∧
      ∀ (l r : ℕ) (A : Fin l → Fin r → Bool),
        ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
          transform (encode A) = encode B ∧ matchings B = matchings A + 1 := by
  sorry

end OMA.S_mo_403860
