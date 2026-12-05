import Mathlib

/-! # Reflection groups in O(n+1,n) arising `in nature'?
https://mathoverflow.net/questions/72096

The proposed free Coxeter conclusion from signature and large positive
integral pairings alone is tested here in signature (3,2), beyond the
low-rank case singled out in the question. -/
namespace OMA.S_mo_72096

abbrev Root := Fin 5

def HasSignature (G : Matrix Root Root ℤ) : Prop :=
  ∃ P : Matrix Root Root ℝ, ∃ d : Root → ℝ,
    P.det ≠ 0 ∧ P.transpose * G.map (Int.cast : ℤ → ℝ) * P = Matrix.diagonal d ∧
    ∀ i, if i.val < 3 then 0 < d i else d i < 0

def reflection (G : Matrix Root Root ℤ) (i : Root) : Matrix Root Root ℤ :=
  Matrix.of fun j k => (if j = k then 1 else 0) - (if j = i then G i k else 0)

theorem main : ¬ ∃ bound : ℤ, ∀ G : Matrix Root Root ℤ,
    G.IsSymm → (∀ i, G i i = 2) → (∀ i j, i ≠ j → 0 < G i j ∧ bound ≤ G i j) →
    HasSignature G → ∀ w : List Root, w ≠ [] → w.IsChain (· ≠ ·) →
    (w.map (reflection G)).prod ≠ 1 := by sorry

end OMA.S_mo_72096
