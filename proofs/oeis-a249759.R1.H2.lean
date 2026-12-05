import OMAReductions.R_oeis_a249759_R1

open OMA.S_oeis_a249759 OMA.R_oeis_a249759_R1

private theorem inf_image_ordered (f : ℕ → ℕ) (hf : Monotone f) (hzero : f 0 = 0) (s : Set ℕ) :
    sInf (f '' s) = f (sInf s) := by
  by_cases h : s.Nonempty
  · apply le_antisymm
    · exact Nat.sInf_le ⟨_, Nat.sInf_mem h, rfl⟩
    · have hm := Nat.sInf_mem (h.image f)
      obtain ⟨x, hx, he⟩ := hm
      rw [← he]
      exact hf (Nat.sInf_le hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Nat.sInf_empty, hzero]

private theorem nth_image_ordered (f : ℕ → ℕ) (hf : StrictMono f) (hzero : f 0 = 0)
    (s : Set ℕ) (n : ℕ) :
    Nat.nth (· ∈ f '' s) n = f (Nat.nth (· ∈ s) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.nth_eq_sInf (· ∈ f '' s), Nat.nth_eq_sInf (· ∈ s)]
    have he : {y | y ∈ f '' s ∧ ∀ k < n, Nat.nth (· ∈ f '' s) k < y} =
        f '' {x | x ∈ s ∧ ∀ k < n, Nat.nth (· ∈ s) k < x} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        intro k hk
        exact hf.lt_iff_lt.mp (by simpa only [ih k hk] using hy k hk)
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        intro k hk
        rw [ih k hk]
        exact hf (hlt k hk)
    rw [he, inf_image_ordered f hf.monotone hzero]

theorem OMA.solution : OMA.R_oeis_a249759_R1.H2 := by
  intro n
  let f : ℕ → ℕ := fun p => max p (2 * p - 3)
  have hf : StrictMono f := by
    intro x y hxy
    change max x (2 * x - 3) < max y (2 * y - 3)
    omega
  have hf0 : f 0 = 0 := rfl
  have hsigma : ∀ p ∈ S, ArithmeticFunction.sigma 1 (p - 1) = f p := by
    intro p hp
    obtain ⟨e, he, rfl, _⟩ := S_struct p hp
    have hlarge : 2 ≤ (2 : ℕ) ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [Nat.add_sub_cancel, sig2, pow_succ]
    dsimp [f]
    omega
  have himage : A249761 = f '' S := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, he⟩
      have hS : p ∈ S := ⟨hp, he.symm ▸ hq⟩
      exact ⟨p, hS, (hsigma p hS).symm.trans he⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, hp.1, hsigma p hp⟩
      rw [← hsigma p hp]
      exact hp.2
  rw [himage, nth_image_ordered f hf hf0]
  by_cases hzero : Nat.nth (· ∈ S) n = 0
  · simp [hzero, f]
  · obtain ⟨e, he, hval, _⟩ := S_struct _ (Nat.nth_mem_of_ne_zero hzero)
    have hlarge : 2 ≤ (2 : ℕ) ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [hval]
    dsimp [f]
    omega

