import OMAReductions.R_oeis_a308623_R1

/- Entry i gives a witness for i+1. Each entry stores a, b, c in 4, 5, 3 bits.
   Every witness has d = 0. -/
private def witnessBlocks : Array ℕ := #[
  0x252052251051050242042033041040032231031030221021020011010000,
  0x82074081080273073455272072055071070063254054062261061060044,
  0x2a20a20860a10a0493691293093276076092291091090275075083474282,
  0xc10c02b40b44b32970970b32a50a50b22b10b10b00a40874952a30a3095,
  0xc62d30d34c52d20d20c50d10d00992c40c40b64a72c30c30a72c20c22c1,
  0xd74e44c82e40e40c82d60d60e30aa2e20e22e10e10e04d42b80b80d40a9,
  0x1023011011000f52e70e70bb2f40f44f32d80d80f38aa2f20f22f10f10f0,
  0x1133061061123111111103051050e92f70f73041042cb0cb3031030f6302,
  0x7213231232fa0fa1223211211202dc0dc1155072f90f91071145132ea0ea,
  0x1271193331335263321321261311301187243251254dd2ec0ec0dd124523]

private def witness (i : ℕ) : ℕ :=
  (witnessBlocks[i / 20]! >>> (12 * (i % 20))) % 4096

private def witnessA (code : ℕ) : ℕ := code % 16
private def witnessB (code : ℕ) : ℕ := code / 16 % 32
private def witnessC (code : ℕ) : ℕ := code / 512

private def represented (code : ℕ) : ℕ :=
  witnessA code * (witnessA code + 1) / 2 +
    witnessB code * (witnessB code + 1) / 2 + 2 ^ witnessC code

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem witness_table : ∀ b : Fin 10, ∀ j : Fin 20,
    let i := 20 * b.val + j.val
    represented (witness i) = i + 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a308623_R1.H1 := by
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
  refine ⟨witnessA code, witnessB code, witnessC code, 0, ?_⟩
  simpa only [represented, mul_zero, pow_zero, mul_one] using hw.symm
