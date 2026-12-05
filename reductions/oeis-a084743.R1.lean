import OMAStatements.S_oeis_a084743

/-!
# Reduction of A084743
After the finite range and the exponents 1 and 2, it is enough to look at
exponents of opposite parity to the base and coprime to it.
No finite set of primes obstructs every exponent of a given base.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a084743_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ¬ (n + 1).Prime → ¬ (n ^ 2 + 2).Prime →
    ∃ k : ℕ, 3 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k + k).Prime

theorem prime_witness_conditions {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hp : (n ^ k + k).Prime) : Odd (n + k) ∧ n.Coprime k := by
  have hk0 : k ≠ 0 := by omega
  have hpow : n ≤ n ^ k := le_self_pow₀ (by omega) hk0
  have hodd := hp.odd_of_ne_two (by omega)
  constructor
  · rw [Nat.odd_add] at hodd ⊢
    simpa only [← Nat.not_even_iff_odd, Nat.even_pow' hk0] using hodd
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hdk : n.gcd k ∣ k := Nat.gcd_dvd_right n k
    have hdn : n.gcd k ∣ n ^ k := (Nat.gcd_dvd_left n k).trans (dvd_pow_self n hk0)
    rcases hp.eq_one_or_self_of_dvd _ (dvd_add hdn hdk) with h | h
    · exact h
    · have hle : n.gcd k ≤ k := Nat.le_of_dvd (by omega) hdk
      omega

theorem exists_exponent_avoiding_prime_set (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : ∃ k : ℕ, 1 ≤ k ∧ ∀ p ∈ s, ¬ p ∣ n ^ k + k := by
  let t := s.filter (fun p => ¬ p ∣ n)
  let k := ∏ q ∈ t, q
  have hk : 0 < k := Finset.prod_pos fun q hq => (hs q (Finset.mem_filter.mp hq).1).pos
  refine ⟨k, hk, ?_⟩
  intro p hp hsum
  have hprime := hs p hp
  by_cases hpn : p ∣ n
  · have hp_pow : p ∣ n ^ k := hpn.trans (dvd_pow_self n hk.ne')
    have hpk : p ∣ k := (Nat.dvd_add_iff_right hp_pow).mpr hsum
    obtain ⟨q, hqt, hpq⟩ := (hprime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpk
    have hqs := Finset.mem_filter.mp hqt
    rcases (hs q hqs.1).eq_one_or_self_of_dvd p hpq with heq | heq
    · exact hprime.ne_one heq
    · exact hqs.2 (heq ▸ hpn)
  · have hpt : p ∈ t := Finset.mem_filter.mpr ⟨hp, hpn⟩
    have hpk : p ∣ k := Finset.dvd_prod_of_mem (fun q : ℕ => q) hpt
    have hp_pow : p ∣ n ^ k := (Nat.dvd_add_iff_left hpk).mpr hsum
    exact hpn (hprime.prime.dvd_of_dvd_pow hp_pow)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084743.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 4
  · exact h1 n hn hsmall
  by_cases hfirst : (n + 1).Prime
  · exact ⟨1, by decide, by simpa only [pow_one] using hfirst⟩
  by_cases hsecond : (n ^ 2 + 2).Prime
  · exact ⟨2, by decide, hsecond⟩
  obtain ⟨k, hk, _, _, hp⟩ := h2 n (by omega) hfirst hsecond
  exact ⟨k, by omega, hp⟩

end OMA.R_oeis_a084743_R1
