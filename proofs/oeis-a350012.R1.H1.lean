import OMAReductions.R_oeis_a350012_R1

/- Entry i gives a witness for i+1. Each entry stores x, y, z, w in 2, 4, 5, 2 bits. -/
private def witnessBlocks : Array ℕ := #[
  0x4c0243028a1488802414288140444a4100980c844420141880c04402010088040,
  0x44c28142a80584c828103981c988820541a81c84c4a0503881c04c424342980d0,
  0x544a8501ba25054420741b81595402070498158904a83448a24844ca830488240,
  0x9802c143ba2d090c2c103b80e1548ca345980e054820184a82c8d0028545882c0,
  0x5c02c5069a2d8988249469834954ca4904b834854c2c346883404d02c300c82d1,
  0x4d4289478a3c85c828907883c0814ce146a82615c4a8383c82605c42c542ac350,
  0x5ccb0307a8aa55cc30146b83d154930101da3d0d102c741d82e04d4ac70798358,
  0x898305489a170554b05089844955446b488a4484582c3888844099030345c8268,
  0x64830701ea3e0a0ca0d41e81f1644a0d08a81f06446a946c84516402c587b8450,
  0x64c2cb48ba4d05582cb08b83d2d114e949984c9918ac7898a4c8648b0749884c0]

private def witness (i : ℕ) : ℕ :=
  (witnessBlocks[i / 20]! >>> (13 * (i % 20))) % 8192

private def witnessX (code : ℕ) : ℕ := code % 4
private def witnessY (code : ℕ) : ℕ := code / 4 % 16
private def witnessZ (code : ℕ) : ℕ := code / 64 % 32
private def witnessW (code : ℕ) : ℕ := code / 2048

private def represented (code : ℕ) : ℕ :=
  8 * witnessX code ^ 4 + 2 * witnessY code ^ 2 + witnessZ code ^ 2 + 4 ^ witnessW code

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem witness_table : ∀ b : Fin 10, ∀ j : Fin 20,
    let i := 20 * b.val + j.val
    represented (witness i) = 2 * (i + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a350012_R1.H1 := by
  intro n hbound hpos
  let i := n - 1
  let b : Fin 10 := ⟨i / 20, by dsimp [i]; omega⟩
  let j : Fin 20 := ⟨i % 20, Nat.mod_lt _ (by decide)⟩
  have hi : 20 * b.val + j.val = i := by
    dsimp [b, j]
    omega
  have hn : i + 1 = n := by
    dsimp [i]
    omega
  have hw := witness_table b j
  dsimp only at hw
  rw [hi, hn] at hw
  let code := witness i
  exact ⟨witnessX code, witnessY code, witnessZ code, witnessW code, hw⟩
