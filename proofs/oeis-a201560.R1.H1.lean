import OMAReductions.R_oeis_a201560_R1
open OMA.S_oeis_a201560

theorem OMA.solution : OMA.R_oeis_a201560_R1.H1 := by
  intro x hx hsq
  intro ha0
  have hdvd : x ∣ ∑ m ∈ Finset.Ico 1 x, m ^ (x - 1) + 1 := Nat.dvd_of_mod_eq_zero ha0
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hp2⟩ := hsq
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ := hp2
  -- x = p * (p * m)
  have hxpm : x = (p * m) * p := by rw [hm]; ring
  set f : ℕ → ZMod p := fun k => (k : ZMod p) ^ (x - 1) with hf
  have hper : ∀ n : ℕ, ∑ k ∈ Finset.range (n * p), f k = (n : ZMod p) * ∑ j ∈ Finset.range p, f j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * p = n * p + p by ring, Finset.sum_range_add, ih]
      have : ∀ j ∈ Finset.range p, f (n * p + j) = f j := by
        intro j _
        simp only [hf]
        push_cast
        simp
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hsum0 : ∑ k ∈ Finset.range x, f k = 0 := by
    rw [hxpm, hper]
    push_cast
    simp
  have hG : (((∑ m ∈ Finset.Ico 1 x, m ^ (x - 1) + 1 : ℕ)) : ZMod p) = 1 := by
    push_cast
    have hsplit : ∑ k ∈ Finset.range x, f k = f 0 + ∑ k ∈ Finset.Ico 1 x, f k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hf0 : f 0 = 0 := by
      simp only [hf]; push_cast; exact zero_pow (by omega)
    rw [hf0, zero_add] at hsplit
    have : ∑ k ∈ Finset.Ico 1 x, ((k : ZMod p)) ^ (x - 1) = 0 := by
      rw [← hsum0, hsplit]
    rw [this, zero_add]
  have hpx : p ∣ x := ⟨p * m, by rw [hm]; ring⟩
  have hpG : p ∣ ∑ m ∈ Finset.Ico 1 x, m ^ (x - 1) + 1 := hpx.trans hdvd
  have : (((∑ m ∈ Finset.Ico 1 x, m ^ (x - 1) + 1 : ℕ)) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpG
  rw [hG] at this
  exact one_ne_zero this
