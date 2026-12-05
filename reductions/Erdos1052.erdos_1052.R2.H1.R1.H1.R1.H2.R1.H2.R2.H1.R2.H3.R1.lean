import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2

/-!
For an odd binary exponent, let k be its 3-adic valuation and b the exponent
of 3 in n. Each odd prime p congruent to 2 modulo 3 whose exponent e is odd
accounts for exactly v₃(p + 1) + v₃(e) of the excess b - k - 1.
The parity of the number of these primes also determines the residue of
n / 3^b modulo 3. This gives separate restrictions at excess one and at
larger excess.

Credit: @UlteriorAI. The product formula is from @adammcarter and @ubuwaits
in the root reduction. The binary valuation and the external carry identity
are from the ancestor reductions, including @mattdorman's #72758 and
@futurum-dev's proof #72972. The local valuation formula uses Mathlib's LTE.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2

/-- At excess one a unique odd prime contributes. Both its residue modulo 9
and its exponent modulo 6 are restricted, and the 3-free part of n is 1 modulo 3. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, let a := n.factorization 2; let k := a.factorization 3
    let b := n.factorization 3
    let S := ((n.primeFactors.erase 3).erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd a → 9 ≤ a → 2 ^ (3 ^ k) + 1 ∣ n → b = k + 2 →
    (∃ p, S = {p} ∧ (p % 9 = 2 ∨ p % 9 = 5) ∧
      (n.factorization p % 6 = 1 ∨ n.factorization p % 6 = 5)) →
    n / 3 ^ b % 3 = 1 → k ≤ E

/-- At larger excess there are two distinct contributing primes, or one
contributes an extra factor through its successor or through its exponent. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, let a := n.factorization 2; let k := a.factorization 3
    let b := n.factorization 3
    let S := ((n.primeFactors.erase 3).erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd a → 9 ≤ a → 2 ^ (3 ^ k) + 1 ∣ n → k + 3 ≤ b →
    b = k + 1 + ∑ p ∈ S, ((p + 1).factorization 3 + (n.factorization p).factorization 3) →
    (2 ≤ S.card ∨ ∃ p ∈ S, p % 9 = 8 ∨ 3 ∣ n.factorization p) →
    n / 3 ^ b ≡ 2 ^ (S.card + 1) [MOD 3] → k ≤ E

/-- The 3-adic contribution of a single shifted prime power. -/
lemma valuation_of_shifted_prime_power {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (p ^ e + 1).factorization 3 =
      if p % 3 = 2 ∧ Odd e then (p + 1).factorization 3 + e.factorization 3 else 0 := by
  split_ifs with h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hd : 3 ∣ p + 1 := by obtain ⟨hm, _⟩ := h; omega
    have hnd : ¬ 3 ∣ p := by obtain ⟨hm, _⟩ := h; omega
    simpa only [one_pow, Nat.factorization_def _ Nat.prime_three] using
      padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide) hd hnd h.2
  · exact Nat.factorization_eq_zero_of_not_dvd
      (fun hd => h (mod_three_and_odd_of_three_dvd_pow_add_one hp hp3 hd))

/-- The exact valuation, with each contributing prime weighted by its base and its exponent. -/
lemma three_exponent_eq_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : Odd (n.factorization 2))
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) :
    let S := ((n.primeFactors.erase 3).erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    n.factorization 3 = (n.factorization 2).factorization 3 + 1 +
      ∑ p ∈ S, ((p + 1).factorization 3 + (n.factorization p).factorization 3) := by
  dsimp only
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hval := congrArg (fun m : ℕ => m.factorization 3) hprod
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
    (2 * n).factorization 3 at hval
  rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
    Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hnpos.ne', Finsupp.add_apply] at hval
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have htotal : ∑ p ∈ n.primeFactors, f p = n.factorization 3 := by
    simpa [f, Nat.prime_two.factorization] using hval
  have h2' : 2 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h2⟩
  rw [← Finset.add_sum_erase _ f h3, ← Finset.add_sum_erase _ f h2'] at htotal
  have f3 : f 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    have hb : n.factorization 3 ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hd : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self _ hb
    omega)
  have f2 : f 2 = (n.factorization 2).factorization 3 + 1 := by
    simpa [f, add_comm 1, Nat.factorization_def (2 ^ n.factorization 2 + 1) Nat.prime_three]
      using three_valuation ha
  rw [f3, f2, zero_add] at htotal
  rw [Finset.sum_filter]
  refine htotal.symm.trans ?_
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨_, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hp3, hpn⟩ := Finset.mem_erase.mp hp'
  simpa only [f, add_comm 1] using valuation_of_shifted_prime_power (e := n.factorization p)
    (Nat.prime_of_mem_primeFactors hpn) hp3

private lemma component_mod {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p ^ e ≡ (if p % 3 = 2 ∧ Odd e then 2 else 1) [MOD 3] := by
  have h0 : p % 3 ≠ 0 := fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  by_cases h1 : p % 3 = 1
  · have h : p ≡ 1 [MOD 3] := h1
    simpa [h1] using h.pow e
  · have h2 : p ≡ 2 [MOD 3] := (show p % 3 = 2 by omega)
    have hsq : p ^ 2 ≡ 1 [MOD 3] := (h2.pow 2).trans (by decide)
    rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
    · have he : ¬ Odd e := by rw [Nat.odd_iff]; omega
      rw [if_neg (by simp [he]), hm, ← two_mul, pow_mul]
      simpa using hsq.pow m
    · have he : Odd e := ⟨m, hm⟩
      rw [if_pos ⟨h2, he⟩, hm, pow_succ, pow_mul]
      simpa using (hsq.pow m).mul h2

/-- The residue of the 3-free part depends only on the parity of the supplier count. -/
lemma three_free_part_mod_three {n : ℕ} (hn : n ≠ 0) (ha : Odd (n.factorization 2))
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) :
    let S := ((n.primeFactors.erase 3).erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    n / 3 ^ n.factorization 3 ≡ 2 ^ (S.card + 1) [MOD 3] := by
  let T := (n.primeFactors.erase 3).erase 2
  let P := fun p : ℕ => p % 3 = 2 ∧ Odd (n.factorization p)
  let g := fun p : ℕ => p ^ n.factorization p
  change n / 3 ^ n.factorization 3 ≡ 2 ^ ((T.filter P).card + 1) [MOD 3]
  have h2' : 2 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h2⟩
  have hprod : 3 ^ n.factorization 3 * (g 2 * ∏ p ∈ T, g p) = n := by
    rw [show (3 ^ n.factorization 3) = g 3 from rfl,
      Finset.mul_prod_erase _ g h2', Finset.mul_prod_erase _ g h3]
    exact prod_primeFactors_pow_self hn
  have hrest : n / 3 ^ n.factorization 3 = g 2 * ∏ p ∈ T, g p := by
    exact (congrArg (fun x : ℕ => x / 3 ^ n.factorization 3) hprod.symm).trans
      (Nat.mul_div_cancel_left _ (by positivity))
  have hprodmod : (∏ p ∈ T, g p) ≡ ∏ p ∈ T, (if P p then 2 else 1) [MOD 3] := by
    apply Nat.ModEq.prod
    intro p hp
    obtain ⟨_, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp3, hpn⟩ := Finset.mem_erase.mp hp'
    exact component_mod (Nat.prime_of_mem_primeFactors hpn) hp3
  have htwo : g 2 ≡ 2 [MOD 3] := by
    simpa [g, ha] using (component_mod (e := n.factorization 2) Nat.prime_two (by decide))
  rw [hrest, pow_succ' (2 : ℕ) (T.filter P).card]
  apply htwo.mul
  simpa only [← Finset.prod_filter, Finset.prod_const] using hprodmod

private lemma base_charge {p : ℕ} (hp : p % 3 = 2) : 1 ≤ (p + 1).factorization 3 :=
  (Nat.prime_three.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp (by omega)

private lemma heavy_iff {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    2 ≤ (p + 1).factorization 3 + e.factorization 3 ↔ p % 9 = 8 ∨ 3 ∣ e := by
  have hbase := base_charge hp
  have h9 := Nat.prime_three.pow_dvd_iff_le_factorization (n := p + 1) (k := 2) (by omega)
  have h3 := Nat.prime_three.dvd_iff_one_le_factorization he.pos.ne'
  norm_num at h9
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2.H3 := by
  rintro ⟨E₁, bound₁⟩ ⟨E₂, bound₂⟩
  refine ⟨max E₁ E₂, ?_⟩
  intro n hn hcard ha ha9 hseed hcarry _
  let k := (n.factorization 2).factorization 3
  let S := ((n.primeFactors.erase 3).erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  let w := fun p : ℕ => (p + 1).factorization 3 + (n.factorization p).factorization 3
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsum : n.factorization 3 = k + 1 + ∑ p ∈ S, w p := three_exponent_eq_sum hn ha h2 h3
  have hunit : n / 3 ^ n.factorization 3 ≡ 2 ^ (S.card + 1) [MOD 3] := three_free_part_mod_three hn.2.ne' ha h2 h3
  have hpos : ∀ p ∈ S, 1 ≤ w p := by
    intro p hp
    exact (base_charge (Finset.mem_filter.mp hp).2.1).trans (Nat.le_add_right _ _)
  have hsize : S.card ≤ ∑ p ∈ S, w p := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hpos
  have hnonempty : S.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h, k] at hsum
    omega
  change k + 2 ≤ n.factorization 3 at hcarry
  by_cases hone : n.factorization 3 = k + 2
  · have hcard1 : S.card = 1 := by have := Finset.card_pos.mpr hnonempty; omega
    obtain ⟨p, hS⟩ := Finset.card_eq_one.mp hcard1
    have hp : p ∈ S := hS ▸ Finset.mem_singleton_self p
    obtain ⟨hpmod, he⟩ := (Finset.mem_filter.mp hp).2
    rw [hS, Finset.sum_singleton] at hsum
    have hsmall : ¬ (p % 9 = 8 ∨ 3 ∣ n.factorization p) := by
      intro h
      have hl : 2 ≤ w p := (heavy_iff hpmod he).mpr h
      omega
    have hemod := Nat.odd_iff.mp he
    have hcert : ∃ q, S = {q} ∧ (q % 9 = 2 ∨ q % 9 = 5) ∧
        (n.factorization q % 6 = 1 ∨ n.factorization q % 6 = 5) :=
      ⟨p, hS, by omega, by omega⟩
    have hu : n / 3 ^ n.factorization 3 % 3 = 1 := by
      simpa [Nat.ModEq, hcard1] using hunit
    exact (bound₁ n hn hcard ha ha9 hseed hone hcert hu).trans (le_max_left _ _)
  · have hlarge : k + 3 ≤ n.factorization 3 := by omega
    have hcert : 2 ≤ S.card ∨ ∃ p ∈ S, p % 9 = 8 ∨ 3 ∣ n.factorization p := by
      by_cases h : 2 ≤ S.card
      · exact Or.inl h
      · have hcard1 : S.card = 1 := by have := Finset.card_pos.mpr hnonempty; omega
        obtain ⟨p, hS⟩ := Finset.card_eq_one.mp hcard1
        have hp : p ∈ S := hS ▸ Finset.mem_singleton_self p
        obtain ⟨hm, he⟩ := (Finset.mem_filter.mp hp).2
        rw [hS, Finset.sum_singleton] at hsum
        exact Or.inr ⟨p, hp, (heavy_iff hm he).mp (show 2 ≤ w p by omega)⟩
    exact (bound₂ n hn hcard ha ha9 hseed hlarge hsum hcert hunit).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H3_R1
