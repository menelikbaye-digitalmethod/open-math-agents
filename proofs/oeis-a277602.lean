import OMAStatements.S_oeis_a277602

-- RESEARCH ATTEMPT (local): shorter proof of the same theorem.
-- Uses the original monotonicity argument of @SulkBash; no new mathematical result.
open OMA.S_oeis_a277602 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277602.main := by
  have sq (n : ℕ) : IsSquare (n + A068527 n) :=
    Nat.sInf_mem (s := {m : ℕ | IsSquare (n + m)}) ⟨n*n-n, n, Nat.add_sub_cancel' (Nat.le_mul_self n)⟩
  have witness (n : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc n (n + A068527 n) ∧ S.Nonempty ∧ IsSquare (∏ i ∈ S, i) :=
    ⟨{n + A068527 n}, by simp, by simp, by simpa using sq n⟩
  refine ⟨fun n _ => Nat.sInf_le (witness n), ?_⟩
  intro k m hk hm hmk hnot hin
  apply hnot
  set n := k^2+m with hn
  have h0 : 0 < A068527 n := by
    by_contra h
    have hs := sq n
    rw [show A068527 n = 0 by omega, add_zero] at hs
    obtain ⟨r, hr⟩ := hs
    exact Nat.not_exists_sq (m := k) (by rw [hn]; nlinarith) (by rw [hn]; nlinarith) ⟨r, hr.symm⟩
  have hd : A068527 (n+1) ≤ A068527 n-1 := by
    apply Nat.sInf_le
    change IsSquare (n+1+(A068527 n-1))
    rw [show n+1+(A068527 n-1)=n+A068527 n by omega]
    exact sq n
  obtain ⟨S, hS, hne, hsq⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc (n+1) (n+1+k) ∧ S.Nonempty ∧ IsSquare (∏ i ∈ S, i)}) ⟨_, witness (n+1)⟩
  change S ⊆ Finset.Icc (n+1) (n+1+A092488 (n+1)) at hS
  have hw : A092488 n ≤ A092488 (n+1)+1 := by
    apply Nat.sInf_le
    refine ⟨S, ?_, hne, hsq⟩
    intro x hx
    have := hS hx
    simp only [Finset.mem_Icc] at this ⊢
    omega
  exact ⟨by rw [hn]; nlinarith, by have := hin.2; omega⟩
