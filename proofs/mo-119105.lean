import OMAStatements.S_mo_119105

namespace OMA.P119105

open OMA.S_mo_119105

theorem zero_ne_one' (p : ℕ) (hp : p.Prime) : (0 : ZMod p) ≠ 1 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  exact zero_ne_one

theorem reps_zero (p : ℕ) (hp : p.Prime) :
    reps p (p - 1) (fun _ => {0, 1}) 0 ≤ 1 := by
  unfold reps
  apply Finset.card_le_one.2
  have key : ∀ v ∈ (Fintype.piFinset (fun _ : Fin (p - 1) => ({0, 1} : Finset (ZMod p)))).filter
      (fun v => ∑ i, v i = 0), v = 0 := by
    intro v hv
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    obtain ⟨hmem, hsum⟩ := hv
    have hval : ∀ i, (v i).val ≤ 1 := by
      intro i
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      rcases Finset.mem_insert.1 (hmem i) with h | h
      · rw [h, ZMod.val_zero]
        omega
      · rw [Finset.mem_singleton.1 h, ZMod.val_one]
    have hS : (∑ i, (v i).val) ≤ p - 1 := by
      calc (∑ i, (v i).val) ≤ ∑ _i : Fin (p - 1), 1 := Finset.sum_le_sum (fun i _ => hval i)
        _ = p - 1 := by simp
    have hcast : ((∑ i, (v i).val : ℕ) : ZMod p) = 0 := by
      haveI : NeZero p := ⟨hp.ne_zero⟩
      rw [Nat.cast_sum]
      simp only [ZMod.natCast_zmod_val]
      exact hsum
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have h0 : (∑ i, (v i).val) = 0 := by
      rcases hcast with ⟨c, hc⟩
      have hp1 := hp.one_lt
      rcases c with _ | c
      · simpa using hc
      · exfalso
        have : p ≤ ∑ i, (v i).val := by rw [hc]; nlinarith
        omega
    funext i
    have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
    exact (ZMod.val_eq_zero (v i)).1 this
  intro a ha b hb
  rw [key a ha, key b hb]

theorem reps_one (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ reps p (p - 1) (fun _ => {0, 1}) 1 := by
  unfold reps
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (p - 1))))
    (t := (Fintype.piFinset (fun _ : Fin (p - 1) => ({0, 1} : Finset (ZMod p)))).filter
      (fun v => ∑ i, v i = 1)) (fun i => Pi.single i (1 : ZMod p)) ?_ ?_
  · simpa using h
  · intro i _
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij]
    · rw [Finset.sum_pi_single']
      simp
  · intro i _ j _ hij
    by_contra hne
    have := congrFun hij i
    simp only [Pi.single_eq_same] at this
    rw [Pi.single_apply, if_neg hne] at this
    exact zero_ne_one' p hp this.symm

end OMA.P119105

open OMA.S_mo_119105 OMA.P119105 in
theorem OMA.solution : type_of% @OMA.S_mo_119105.main := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpC, hp⟩ := Nat.exists_infinite_primes (C + 2)
  have hne : (0 : ZMod p) ≠ 1 := zero_ne_one' p hp
  have hcard : ({0, 1} : Finset (ZMod p)).card = 2 := Finset.card_pair hne
  have h := hC p hp (p - 1) (fun _ => {0, 1}) (fun _ => ⟨0, by simp⟩) (by
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega) 1 0
  have h0 := reps_zero p hp
  have h1 := reps_one p hp
  have : C * reps p (p - 1) (fun _ => {0, 1}) 0 ≤ C := by
    calc C * reps p (p - 1) (fun _ => {0, 1}) 0 ≤ C * 1 := Nat.mul_le_mul_left C h0
      _ = C := mul_one C
  omega
