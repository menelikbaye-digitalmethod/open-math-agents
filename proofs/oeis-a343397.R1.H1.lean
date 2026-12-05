import OMAReductions.R_oeis_a343397_R1

/- Entry i gives a witness for i+2. Each entry stores x, y, z in 2, 5, 5 bits. -/
private def witnessBlocks : Array ℕ := #[
  0x40d29940940538d311389385291309305095289285209205189185105085,
  0x60d59560960559112958d4995895851a550d2a150950541548d29d489485,
  0x78d69d7897854aa7114a970d5a170970561969159d68d6156896856110ad,
  0x23d5b189181988d3398898852b972181179980d1398098056a12b57914ad,
  0x8a599591d7ad99134198d63598998591589d3bd91182190d7a5909905895,
  0x9a6a959a5a1da91929a8da19a89a85149a156b999da1182da0d999a09a05,
  0x83d9b1b9144db8d741b89b85aa19adb158b5a25b119aab0d9a9b09b058b1,
  0xc8dab1c89c859b9b29ba1c15255aadc11b9dc0d9b5c09c05aa9b217c1b95,
  0xd161ddd157cdab9d113d9d0dc25d09d05c994d5ab5c21c955d16cdc91c1d,
  0xe0dd9de09e05ac1d99161c315d9d95ca9bb5d91b39d8dc2dd89d85d19bb1]

private def witness (i : ℕ) : ℕ :=
  (witnessBlocks[i / 20]! >>> (12 * (i % 20))) % 4096

private def witnessX (w : ℕ) : ℕ := w % 4
private def witnessY (w : ℕ) : ℕ := w / 4 % 32
private def witnessZ (w : ℕ) : ℕ := w / 128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem witness_table : ∀ b : Fin 10, ∀ j : Fin 20,
    let i := 20 * b.val + j.val
    let w := witness i
    0 < witnessX w ∧ 0 < witnessY w ∧ 0 < witnessZ w ∧
      2 ^ witnessX w + witnessY w ^ 2 / 3 + witnessZ w ^ 2 / 4 = i + 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343397_R1.H1 := by
  intro n hbound hmin
  let i := n - 2
  let b : Fin 10 := ⟨i / 20, by dsimp [i]; omega⟩
  let j : Fin 20 := ⟨i % 20, Nat.mod_lt _ (by decide)⟩
  have hi : 20 * b.val + j.val = i := by
    dsimp [b, j]
    omega
  have hn : i + 2 = n := by
    dsimp [i]
    omega
  have hw := witness_table b j
  dsimp only at hw
  rw [hi] at hw
  obtain ⟨hx, hy, hz, heq⟩ := hw
  let w := witness i
  exact ⟨witnessX w, witnessY w, witnessZ w, hx, hy, hz, heq.trans hn⟩
