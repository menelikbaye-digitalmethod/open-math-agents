import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

/-! The residue class 409 modulo 818 forces a prime divisor of the unitary divisor sum.
Its successor supplies 29, so the distinct primes 19 and 29 both supply 5.
The factorizations for the Lucas certificates were obtained from FactorDB.
The list form of Mathlib's Lucas criterion is adapted from reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1. -/

namespace Prime409

-- Lucas certificate using the criterion from Mathlib and a supplied factorization.
theorem lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hne : ∀ x ∈ fs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
  subst hqx
  exact hne x hx



theorem pr_76097821 : Nat.Prime 76097821 :=
  lucas_cert 76097821 2 [(2, 2), (3, 1), (5, 1), (613, 1), (2069, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_95327 : Nat.Prime 95327 :=
  lucas_cert 95327 5 [(2, 1), (7, 1), (11, 1), (619, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_2216611 : Nat.Prime 2216611 :=
  lucas_cert 2216611 2 [(2, 1), (3, 2), (5, 1), (11, 1), (2239, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_4643593 : Nat.Prime 4643593 :=
  lucas_cert 4643593 5 [(2, 3), (3, 1), (191, 1), (1013, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_2215559895519021440219 : Nat.Prime 2215559895519021440219 :=
  lucas_cert 2215559895519021440219 2 [(2, 1), (1129, 1), (95327, 1), (2216611, 1), (4643593, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact pr_95327
      · exact pr_2216611
      · exact pr_4643593
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_15693914088789197333748406063 : Nat.Prime 15693914088789197333748406063 :=
  lucas_cert 15693914088789197333748406063 3 [(2, 1), (3, 1), (983, 1), (1201, 1), (2215559895519021440219, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pr_2215559895519021440219
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_62775656355156789334993624253 : Nat.Prime 62775656355156789334993624253 :=
  lucas_cert 62775656355156789334993624253 2 [(2, 2), (15693914088789197333748406063, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact pr_15693914088789197333748406063
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

theorem pr_18791937710720575305760721588966789412396307 : Nat.Prime 18791937710720575305760721588966789412396307 :=
  lucas_cert 18791937710720575305760721588966789412396307 3 [(2, 1), (3, 1), (7, 1), (229, 1), (409, 1), (76097821, 1), (62775656355156789334993624253, 1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pr_76097821
      · exact pr_62775656355156789334993624253
    )
    (by norm_num; reduce_mod_char)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

end Prime409


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ _ residue _ _ _ _ _ _ _ small
  exfalso
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hpos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hpow =>
      hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr hpow⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩) (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3 : ∀ r : ℕ, r.Prime → r ∣ 3 ^ 11 → r ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨shift, root, unique, _⟩ := facts hP h3 E
  have lift : 2 ^ 409 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    let k := padicValNat 2 n / 818
    have hdecomp : padicValNat 2 n = 409 * (2*k + 1) := by dsimp [k]; omega
    rw [hdecomp, pow_mul]
    have ho : Odd (2*k+1) := ⟨k, rfl⟩
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2^409) 1
  let q : ℕ := 18791937710720575305760721588966789412396307
  have qdiv : q ∣ 2 ^ 409 + 1 := by decide +kernel
  have hq : q ∈ P := root q Prime409.pr_18791937710720575305760721588966789412396307 (by decide) (by decide) (qdiv.trans lift)
  have h29 : 29 ∈ P := shift 29 (by norm_num) (by decide) (by decide) q hq (by decide)
  have h19n := small 19 (by decide)
  have h19prime : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19n, hn0⟩
  have h19 : 19 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h19prime⟩, by decide⟩
  have impossible := unique 5 (by norm_num) (by decide) (by decide) 19 h19 29 h29 (by decide) (by decide)
  exact (by decide : 19 ≠ 29) impossible
