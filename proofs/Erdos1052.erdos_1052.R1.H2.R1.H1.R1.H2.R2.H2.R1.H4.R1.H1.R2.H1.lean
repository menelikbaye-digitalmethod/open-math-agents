import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H1_R2

/-! The exponent class 92 modulo 184 forces two distinct simple prime factors
whose successors are both multiples of 11. -/

namespace OMA.Quarter23

lemma prime_of_factors {p : ℕ} (a : ZMod p) (factors : List ℕ)
    (hf : p - 1 = factors.prod) (ha : a ^ (p - 1) = 1)
    (hc : ∀ r ∈ factors, Nat.Prime r ∧ a ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p a ha
  intro q hq hdiv
  rw [hf] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨hrp, hpow⟩ := hc r hr
  exact (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr ▸ hpow

lemma prime_factor : Nat.Prime 2931542417 := by
  apply prime_of_factors (3 : ZMod 2931542417) [2, 2, 2, 2, 11, 1913, 8707]
  · decide
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals refine ⟨by norm_num, ?_⟩
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply prime_of_factors (17 : ZMod 291280009243618888211558641)
    [2, 2, 2, 2, 3, 5, 23, 89, 353, 397, 683, 2113, 2931542417]
  · decide
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨by first | exact prime_factor | norm_num, ?_⟩
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

end OMA.Quarter23

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H1_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ ha _ _ _ hcore _
  exfalso
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 17 → n.factorization r = 1 := by
    intro r hr hr2 hr17
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hge : 2 ≤ n.factorization r := by omega
    exact hr17 ((hs r).mp ⟨hp, hr2, (Nat.pow_dvd_pow r hge).trans (Nat.ordProj_dvd n r)⟩)
  have h17 : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hs 17).mpr rfl).2.2
  obtain ⟨hP, hE⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by decide, h17, hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at hE
  obtain ⟨_, hroot, huniq, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 17) (by decide : Nat.Prime 17)) hE
  let p : ℕ := 291280009243618888211558641
  have hd : p ∣ 1 + 2 ^ padicValNat 2 n :=
    (by decide : p ∣ 1 + 2 ^ 92).trans (one_add_pow_dvd_of_odd_mul (e0 := 92) ha)
  rw [add_comm 1] at hd
  have hp := hroot p Quarter23.prime_291280009243618888211558641
    (by decide) (by decide) hd
  have h43 : 43 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, hcore.1, hn.2.ne'⟩⟩, by decide⟩
  exact (by decide : p ≠ 43) (huniq 11 (by decide) (by decide) (by decide)
    p hp 43 h43 (by decide) (by decide))
