import OMAStatements.S_oeis_a061062

-- Complete refutation (counterexample p = 20879) of OEIS A061062 via chunked modular verification
-- Author: Paul Roulleau (@Solfanbtc) via Antigravity NEON-SWARM FACTORY v3

open OMA.S_oeis_a061062

private def stepMod (m : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (k, f, s) =>
    let k' := k + 1
    let f' := (f * k') % m
    let s' := (s + f' * f') % m
    (k', f', s')

private def iterPow {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => f x
  | d + 1, x => iterPow f d (iterPow f d x)

private def ModInv (m : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  st.2.1 = st.1.factorial % m ∧
    st.2.2 = (∑ j ∈ Finset.range (st.1 + 1), j.factorial ^ 2) % m

private lemma stepMod_inv (m : ℕ) {st : ℕ × ℕ × ℕ} (h : ModInv m st) :
    ModInv m (stepMod m st) := by
  rcases st with ⟨k, f, s⟩
  obtain ⟨hf, hs⟩ := h
  dsimp only [ModInv, stepMod] at hf hs ⊢
  have hfac : f * (k + 1) % m = (k + 1).factorial % m := by
    rw [hf, Nat.factorial_succ, mul_comm (k + 1), Nat.mod_mul_mod]
  refine ⟨hfac, ?_⟩
  rw [Finset.sum_range_succ, sq, hs, hfac]
  simp [Nat.add_mod, Nat.mul_mod]

private lemma iterPow_inv (m : ℕ) (d : ℕ) :
    ∀ st, ModInv m st → ModInv m (iterPow (stepMod m) d st) := by
  induction d with
  | zero => intro st h; exact stepMod_inv m h
  | succ d ih => intro st h; exact ih _ (ih st h)

private lemma chunk_step {d : ℕ} {a b : ℕ × ℕ × ℕ}
    (ha : ModInv 20879 a) (heq : iterPow (stepMod 20879) d a = b) : ModInv 20879 b := by
  rw [← heq]
  exact iterPow_inv 20879 d a ha

private lemma inv_0 : ModInv 20879 (0, 1, 1) := by unfold ModInv; simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma inv_blk_41 : ModInv 20879 (20878, 20878, 0) := by
  have h1 : ModInv 20879 (1024, 9046, 13568) := chunk_step (d := 10) inv_0 (by decide +kernel)
  have h2 : ModInv 20879 (2048, 17526, 16933) := chunk_step (d := 10) h1 (by decide +kernel)
  have h3 : ModInv 20879 (3072, 5563, 20553) := chunk_step (d := 10) h2 (by decide +kernel)
  have h4 : ModInv 20879 (4096, 8127, 18976) := chunk_step (d := 10) h3 (by decide +kernel)
  have h5 : ModInv 20879 (5120, 4252, 763) := chunk_step (d := 10) h4 (by decide +kernel)
  have h6 : ModInv 20879 (6144, 15667, 20276) := chunk_step (d := 10) h5 (by decide +kernel)
  have h7 : ModInv 20879 (7168, 2341, 6864) := chunk_step (d := 10) h6 (by decide +kernel)
  have h8 : ModInv 20879 (8192, 1196, 1460) := chunk_step (d := 10) h7 (by decide +kernel)
  have h9 : ModInv 20879 (9216, 3999, 7252) := chunk_step (d := 10) h8 (by decide +kernel)
  have h10 : ModInv 20879 (10240, 8924, 7855) := chunk_step (d := 10) h9 (by decide +kernel)
  have h11 : ModInv 20879 (11264, 6454, 1893) := chunk_step (d := 10) h10 (by decide +kernel)
  have h12 : ModInv 20879 (12288, 9905, 8101) := chunk_step (d := 10) h11 (by decide +kernel)
  have h13 : ModInv 20879 (13312, 9572, 17792) := chunk_step (d := 10) h12 (by decide +kernel)
  have h14 : ModInv 20879 (14336, 5736, 15084) := chunk_step (d := 10) h13 (by decide +kernel)
  have h15 : ModInv 20879 (15360, 15369, 3998) := chunk_step (d := 10) h14 (by decide +kernel)
  have h16 : ModInv 20879 (16384, 64, 14317) := chunk_step (d := 10) h15 (by decide +kernel)
  have h17 : ModInv 20879 (17408, 14668, 2371) := chunk_step (d := 10) h16 (by decide +kernel)
  have h18 : ModInv 20879 (18432, 980, 18743) := chunk_step (d := 10) h17 (by decide +kernel)
  have h19 : ModInv 20879 (19456, 2147, 14623) := chunk_step (d := 10) h18 (by decide +kernel)
  have h20 : ModInv 20879 (20480, 10295, 20046) := chunk_step (d := 10) h19 (by decide +kernel)
  have h21 : ModInv 20879 (20736, 9365, 1064) := chunk_step (d := 8) h20 (by decide +kernel)
  have h22 : ModInv 20879 (20864, 17184, 16906) := chunk_step (d := 7) h21 (by decide +kernel)
  have h23 : ModInv 20879 (20872, 20850, 424) := chunk_step (d := 3) h22 (by decide +kernel)
  have h24 : ModInv 20879 (20876, 10439, 20877) := chunk_step (d := 2) h23 (by decide +kernel)
  have h25 : ModInv 20879 (20878, 20878, 0) := chunk_step (d := 1) h24 (by decide +kernel)
  exact h25

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061062.main) := by
  intro hmain
  have hp : Nat.Prime 20879 := by norm_num
  have hnot := hmain 20879 hp (by decide)
  have hdvd : 20879 ∣ a 20878 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [a] using inv_blk_41.2.symm
  exact hnot hdvd
