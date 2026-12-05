import OMAStatements.S_oeis_a346212

namespace KempnerGap

open OMA.S_oeis_a346212

private theorem eq_of_prime_factor {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hf : m ∣ p.factorial) : K m = p := by
  change sInf {k : ℕ | m ∣ k.factorial} = p
  exact le_antisymm (Nat.sInf_le hf)
    (hp.dvd_factorial.mp (hd.trans (Nat.sInf_mem (s := {k : ℕ | m ∣ k.factorial}) ⟨p, hf⟩)))

/-- The Kempner value of a squarefree integer is its largest prime factor. -/
private theorem squarefree_value {m : ℕ} (hm : 2 < m) (hs : Squarefree m) :
    K m % 2 = 1 ∧ K m ∣ m ∧ 2 < K m := by
  have hn : m.primeFactors.Nonempty := by
    by_contra! h
    have hbad := Nat.primeFactors_eq_empty.mp h
    omega
  let p := m.primeFactors.max' hn
  have hmem : p ∈ m.primeFactors := m.primeFactors.max'_mem hn
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
  have hmax (q : ℕ) (hq : q ∈ m.primeFactors) : q ≤ p := m.primeFactors.le_max' q hq
  have hnfac : m ∣ p.factorial := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply (Nat.prod_primeFactors_dvd_iff (Nat.factorial_ne_zero p)).mpr
    intro q hq
    have hprime := (Nat.mem_primeFactors.mp hq).1
    exact hprime.mem_primeFactors (hprime.dvd_factorial.mpr (hmax q hq)) (Nat.factorial_ne_zero p)
  rw [eq_of_prime_factor hp hd hnfac]
  have htwo : p ≠ 2 := by
    intro he
    have hsmall : m ∣ 2 := by
      rw [← Nat.prod_primeFactors_of_squarefree hs]
      apply (Nat.prod_primeFactors_dvd_iff (by decide : (2 : ℕ) ≠ 0)).mpr
      intro q hq
      have hprime := (Nat.mem_primeFactors.mp hq).1
      have hq2 := hmax q hq
      have hqge := hprime.two_le
      have heq : q = 2 := by omega
      subst q
      exact Nat.prime_two.mem_primeFactors_self
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) hsmall)
  exact ⟨hp.eq_two_or_odd.resolve_left htwo, hd, lt_of_le_of_ne hp.two_le (Ne.symm htwo)⟩

theorem solution : type_of% @OMA.S_oeis_a346212.main := by
  constructor
  · intro m hm hs ht
    obtain ⟨ho, hdiv, hgt⟩ := squarefree_value hm hs
    obtain ⟨ho', hdiv', _⟩ := squarefree_value (by omega : 2 < m + 1) ht
    have hne : K (m + 1) ≠ K m := by
      intro he
      rw [he] at hdiv'
      have h1 : K m ∣ 1 := by simpa using Nat.dvd_sub hdiv' hdiv
      have he' := Nat.dvd_one.mp h1
      omega
    rcases le_total (K m : ℤ) (K (m + 1)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
  · refine ⟨5, by decide, Nat.prime_five.squarefree,
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 3)).2
        ⟨Nat.squarefree_two, Nat.prime_three.squarefree⟩, ?_⟩
    have h5 : K 5 = 5 := eq_of_prime_factor (by decide) (by decide) (by decide)
    have h6 : K 6 = 3 := eq_of_prime_factor (by decide) (by decide) (by decide)
    change |(K 6 : ℤ) - K 5| = 2
    norm_num [h5, h6]

end KempnerGap

theorem OMA.solution : type_of% @OMA.S_oeis_a346212.main := KempnerGap.solution
