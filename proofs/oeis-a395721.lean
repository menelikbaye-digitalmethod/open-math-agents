import OMAStatements.S_oeis_a395721

-- Adapted from the current proof by @sergevzhukov-pixel (PR #16426;
-- commit 117799d2e147c891c8f582569a167e0bf007bfd4).
-- The registry credits the first accepted solution to @3e3dev (PR #43704).
-- Retains the original parity argument: an odd m cannot contain the radicals
-- of two positive consecutive integers, because one of them is even.
open OMA.S_oeis_a395721 UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a395721.main := by
  intro n _ hn
  have h (x : ℕ) (hx : x ≠ 0) (hd : radical x ∣ squarefreeTerm n) : ¬ 2 ∣ x :=
    fun ht => hn.not_two_dvd_nat
      (((dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible hx).mpr ht).trans hd)
  have he : candidates (squarefreeTerm n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hp, hd, hs⟩ := (Finset.mem_filter.mp hk).2
    have := h k (by omega) hd
    have := h (k + 1) (by omega) hs
    omega
  simp [a, he]
