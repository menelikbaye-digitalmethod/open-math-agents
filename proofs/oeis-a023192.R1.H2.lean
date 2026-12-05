import OMAReductions.R_oeis_a023192_R1

/- Dirichlet (Nat.forall_exists_prime_gt_and_modEq): primes p ≡ 1 (mod 3) give p+1 even and 3 ∣ p+2; primes q ≡ 2 (mod 3) give k = q-2 with 3 ∣ k and k+1 even. -/

theorem OMA.solution : OMA.R_oeis_a023192_R1.H2 := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 5) (q := 3) (a := 1)
      (by norm_num) (by norm_num)
    have h3 : p % 3 = 1 := hmod
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p, ⟨hp, ?_, ?_⟩, by omega⟩
    · intro h
      have := h.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · intro h
      have := h.eq_one_or_self_of_dvd 3 (by omega)
      omega
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨q, hqn, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 7) (q := 3) (a := 2)
      (by norm_num) (by norm_num)
    have h3 : q % 3 = 2 := hmod
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨q - 2, ⟨?_, ?_, ?_⟩, by omega⟩
    · intro h
      have := h.eq_one_or_self_of_dvd 3 (by omega)
      omega
    · intro h
      have := h.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · rwa [show q - 2 + 2 = q by omega]
