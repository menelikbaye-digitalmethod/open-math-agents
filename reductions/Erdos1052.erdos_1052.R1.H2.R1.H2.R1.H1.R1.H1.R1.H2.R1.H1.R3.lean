import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Split the thin 8191 branch by a repeated prime divisor of the seed.
The first task is to bound the smallest available witness prime uniformly.
For each fixed witness, the second task bounds only the odd multiplier
of half its multiplicative order. The kernel size is bounded explicitly,
and six residue classes are excluded before either bound is combined.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- The order calculation follows the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.
private lemma half_order_of_dvd_two_pow_add_one {a z : ℕ} (ha : 0 < a) (hz : z.Prime)
    (hz2 : z ≠ 2) (hdvd : z ∣ 2 ^ a + 1) :
    let d := orderOf (2 : ZMod z) / 2
    0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ a ∧ Odd (a / d) := by
  let : Fact z.Prime := ⟨hz⟩
  let k := orderOf (2 : ZMod z)
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h
    have hzd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzd).resolve_left hz.ne_one)
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    apply h2ne
    linear_combination -h
  have hpow : (2 : ZMod z) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hdbl : k ∣ 2 * a := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 a, pow_mul, hpow]
    norm_num)
  have hndvd : ¬ k ∣ a := fun h => hneg1 (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hdbl (by omega)
  have hkeven : Even k := by
    by_contra hnot
    have hcop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hnot)
    exact hndvd (hcop.dvd_of_dvd_mul_left hdbl)
  let d := k / 2
  have hkd : k = 2 * d := by obtain ⟨u, hu⟩ := hkeven; dsimp [d]; omega
  have hdpos : 0 < d := by omega
  have hda : d ∣ a := by
    rw [hkd] at hdbl
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdbl
  have hqodd : Odd (a / d) := by
    by_contra hnot
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
    have haeq : a = k * t := by
      have hmul := Nat.mul_div_cancel' hda
      rw [ht] at hmul
      rw [hkd, ← hmul]
      ring
    exact hndvd ⟨t, haeq⟩
  exact ⟨hdpos, hkeven, hda, hqodd⟩

-- The same pointwise estimate appears as kernel_size in the 19423 descendant.
private theorem thinKernel_point_bound {S : Finset ℕ}
    (hl : ∀ x ∈ S, S.card + 3 ≤ x)
    (hp : ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2101 * S.card + 6299 ≤ 4 * z := by
  let w : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 2 - S.card)
  have hd (x : ℕ) (hx : x ∈ S) : 0 < (x : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ (x : ℚ) := by exact_mod_cast hl x hx
    linarith
  have hcard : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have ho (x : ℕ) (hx : x ∈ S) : 1 ≤ w x := by
    apply (le_div_iff₀ (hd x hx)).mpr
    linarith
  have hs : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have hu := Finset.prod_le_prod_of_subset_of_one_le (f := w) hs
    (fun x hx => zero_le_one.trans (ho x (hs hx))) (fun x hx _ => ho x hx)
  rw [Finset.prod_singleton] at hu
  have h := (div_le_iff₀ (hd z hz)).mp (hu.trans hp)
  have h' : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast h'


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem repeated_prime_lower_bound {S : Finset ℕ}
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    {p : ℕ} (hp : p.Prime) (hmem : p ∈ S) : 25000 ≤ p := by
  have h1 : (1 : ℚ) + 5 / p ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) :=
    by
      have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hmem
      have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1:ℚ) + 5 / z) hsub
        (fun z _ => by positivity)
        (fun z _ _ => le_add_of_nonneg_right (by positivity))
      simpa using h
  have hb := h1.trans hthin
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hk : (5 : ℚ) / p ≤ 1 / 5000 := by linarith
  have hmul := (div_le_iff₀ hpq).mp hk
  exact_mod_cast (show (25000 : ℚ) ≤ p by linarith)

theorem propagate {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hf := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hm
  rw [prod_eq_two_mul hn] at hf
  rcases hq.dvd_mul.mp (hd.trans hf) with h | h
  · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).elim
  · exact h

theorem obstruction {n p q d : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (ha : 1 ≤ padicValNat 2 n) (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 25000)
    (hq : q.Prime) (hq2 : q ≠ 2) (hnq : ¬ q ∣ n)
    (hbase : p ∣ 1 + 2 ^ d) (hqsucc : q ∣ 1 + p) :
    padicValNat 2 n % (2 * d) ≠ d := by
  intro hmod
  let a := padicValNat 2 n
  have he : a = d * (2 * (a / (2*d)) + 1) := by
    have hh := Nat.div_add_mod a (2*d)
    change a % (2*d) = d at hmod
    rw [hmod] at hh
    linarith only [hh]
  have hd : 1 + 2 ^ d ∣ 1 + 2 ^ a := by
    have hh := Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 (n := 2*(a/(2*d))+1) ⟨_, rfl⟩
    rw [one_pow, ← pow_mul, ← he] at hh
    simpa only [add_comm] using hh
  have h2eq : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have hpn := propagate hn Nat.prime_two (dvd_of_one_le_padicValNat ha) hp hp2
    (by rw [h2eq]; exact hbase.trans hd)
  have he1 : n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
    by_contra hne
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact (not_le.mpr hsmall) (repeated_prime_lower_bound hthin hp ((hS p).mpr ⟨hp, hp2, hsq⟩))
  exact hnq (propagate hn hp hpn hq hq2 (by rw [he1, pow_one]; exact hqsucc))

set_option maxRecDepth 4096 in
theorem six_exclusions {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (ha : 1 ≤ padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) :
    ∀ d ∈ ([3328, 3520, 3664, 1328, 1152, 2432] : List ℕ),
      padicValNat 2 n % (2*d) ≠ d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h | h | h <;> subst d
  · apply obstruction (p := 13313) (q := 317) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 317 (by norm_num) hqn (by decide)
      omega
    · rw [show (3328 : ℕ) = 16 * 208 by decide, pow_mul]
      decide
    · decide
  · apply obstruction (p := 14081) (q := 2347) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 2347 (by norm_num) hqn (by decide)
      omega
    · rw [show (3520 : ℕ) = 16 * 220 by decide, pow_mul]
      decide
    · decide
  · apply obstruction (p := 14657) (q := 349) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 349 (by norm_num) hqn (by decide)
      omega
    · rw [show (3664 : ℕ) = 16 * 229 by decide, pow_mul]
      decide
    · decide
  · apply obstruction (p := 15937) (q := 13) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 13 (by norm_num) hqn (by decide)
      omega
    · rw [show (1328 : ℕ) = 16 * 83 by decide, pow_mul]
      decide
    · decide
  · apply obstruction (p := 18433) (q := 13) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 13 (by norm_num) hqn (by decide)
      omega
    · rw [show (1152 : ℕ) = 16 * 72 by decide, pow_mul]
      decide
    · decide
  · apply obstruction (p := 19457) (q := 23) hn hS hthin ha (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    · intro hqn
      have := hsmall 23 (by norm_num) hqn (by decide)
      omega
    · rw [show (2432 : ℕ) = 16 * 152 by decide, pow_mul]
      decide
    · decide


def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    8191 ∣ n →
    ∃ p ∈ S, p ≤ C ∧ p % 3 = 2 ∧ p ∣ 2 ^ padicValNat 2 n + 1

def H2 : Prop := ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    8191 ∣ n →
    p ∈ S → p % 3 = 2 → Even (n.factorization p) →
    p ∣ 2 ^ padicValNat 2 n + 1 →
    2101 * S.card + 6299 ≤ 4 * p →
    (∀ d ∈ ([3328, 3520, 3664, 1328, 1152, 2432] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let h := orderOf (2 : ZMod p) / 2
    0 < h → h ∣ padicValNat 2 n → Odd (padicValNat 2 n / h) →
    padicValNat 2 n / h ≤ B

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨C, hwitness⟩ hlocal
  let B (p : ℕ) : ℕ := Classical.choose (hlocal p)
  have hB (p : ℕ) := Classical.choose_spec (hlocal p)
  let weight (p : ℕ) := (orderOf (2 : ZMod p) / 2) * B p
  refine ⟨∑ p ∈ Finset.range (C + 1), weight p, ?_⟩
  intro n hn hsq S hS hfloor hprod h4 h3 h5 h7 h19 hsuper h16 h64 h31 hsmall
      h223 h607 h3967 h48 hthin h8191
  obtain ⟨p, hpS, hpC, hp3, hpseed⟩ :=
    hwitness n hn hsq S hS hfloor hprod h4 h3 h5 h7 h19 hsuper h16 h64 h31 hsmall
      h223 h607 h3967 h48 hthin h8191
  obtain ⟨hp, hp2, _⟩ := (hS p).mp hpS
  have heven := (hsuper S (fun _ hz => hz)
    (fun z hz => ⟨((hS z).mp hz).1, hfloor z hz⟩) hprod).2 p hpS hp3
  obtain ⟨hpos, _, hdiv, hodd⟩ :=
    half_order_of_dvd_two_pow_add_one (lt_of_lt_of_le (by decide : 0 < 48) h48) hp hp2 hpseed
  have hcard := thinKernel_point_bound (fun x hx => (hfloor x hx).2) hprod hpS
  have hexcl := six_exclusions hn hS hthin ((by decide : 1 ≤ 48).trans h48) hsmall
  have hquot := hB p n hn hsq S hS hfloor hprod h4 h3 h5 h7 h19 hsuper h16 h64 h31
    hsmall h223 h607 h3967 h48 hthin h8191 hpS hp3 heven hpseed hcard hexcl hpos hdiv hodd
  have hweight : padicValNat 2 n ≤ weight p := by
    calc
      _ = (orderOf (2 : ZMod p) / 2) * (padicValNat 2 n / (orderOf (2 : ZMod p) / 2)) :=
        (Nat.mul_div_cancel' hdiv).symm
      _ ≤ weight p := Nat.mul_le_mul_left _ hquot
  exact hweight.trans (Finset.single_le_sum (f := weight)
    (fun x _ => Nat.zero_le (weight x)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hpC)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3
