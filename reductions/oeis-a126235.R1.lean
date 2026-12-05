import OMAStatements.S_oeis_a126235

/-!
# OEIS A126235: an integer core with `Nat.log 2`

The statement gives the shortest codeword length of a Huffman tree on `n` equal weights as
`⌊log₂ (2(n+1)/3)⌋` for the real binary logarithm. `H2` is the integer core: the length equals
`Nat.log 2 ((2(n+1)) / 3)` with natural division. `H1` is the bridge: for `r ≥ 1`,
`⌊logb 2 r⌋ = Int.log 2 r = Nat.log 2 ⌊r⌋₊`, and `⌊2(n+1)/3⌋₊ = (2(n+1)) / 3`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a126235_R1

open OMA.S_oeis_a126235
open OMA.S_oeis_a126235.CodeTree

/-- Integer core: every Huffman tree has shortest codeword length `Nat.log 2 ((2 (n+1)) / 3)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ T : CodeTree, IsHuffmanTree n T) ∧
    ∀ T : CodeTree, IsHuffmanTree n T →
      T.minCodewordLength = Nat.log 2 (2 * (n + 1) / 3)

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    (∃ T : CodeTree, IsHuffmanTree n T) ∧
    ∀ T : CodeTree, IsHuffmanTree n T →
      T.minCodewordLength = Nat.log 2 (2 * (n + 1) / 3)) →
  ∀ n : ℕ, 2 ≤ n →
    (∃ T : CodeTree, IsHuffmanTree n T) ∧
    ∀ T : CodeTree, IsHuffmanTree n T →
      ((T.minCodewordLength : ℕ) : ℤ) = ⌊Real.logb 2 (2 * (n + 1) / 3)⌋

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126235.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a126235_R1
