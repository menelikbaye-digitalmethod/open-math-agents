import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1

/-!
The exponent-eleven balance forces a squarefree odd prime to occur twice
for the indicated Fermat levels. Strip the fixed prime factors from the
remaining balance. The two bounds concern the Fermat level and the odd
part of the exponent at each surviving level.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

private theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem prime_of_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ factors, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by simpa only [binPow_eq] using hpow) ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hx
  have hqr := (Nat.prime_dvd_prime_iff_eq hq (hprimes (r, e) hr)).mp
    (hq.dvd_of_dvd_pow hqx)
  subst q
  simpa only [binPow_eq] using hproper (r, e) hr

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine prime_of_certificate 3853149761 6 [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_611065913 : Nat.Prime 611065913 := by
  refine prime_of_certificate 611065913 3 [(2, 3), (1013, 1), (75403, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    norm_num

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine prime_of_certificate 1238926361552897 3 [(2, 11), (157, 1), (3853149761, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    first | exact prime_3853149761 | norm_num

private theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine prime_of_certificate 206487726925483 2 [(2, 1), (3, 2), (18773, 1), (611065913, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact prime_611065913 | norm_num

private theorem prime_6487031809 : Nat.Prime 6487031809 := by
  refine prime_of_certificate 6487031809 7 [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine prime_of_certificate 2710954639361 3 [(2, 16), (5, 1), (11, 1), (752107, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_7658063953 : Nat.Prime 7658063953 := by
  refine prime_of_certificate 7658063953 10 [(2, 4), (3, 1), (7, 1), (11, 1), (61, 1), (33967, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_1214251009 : Nat.Prime 1214251009 := by
  refine prime_of_certificate 1214251009 7 [(2, 21), (3, 1), (193, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    norm_num

private theorem prime_825753601 : Nat.Prime 825753601 := by
  refine prime_of_certificate 825753601 23 [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem fermat_factor_dvd {k m q : ℕ} (hm : Odd m)
    (h : npowBinRec (2 ^ k) (2 : ZMod q) + 1 = 0) :
    q ∣ 2 ^ (2 ^ k * m) + 1 := by
  have hF : q ∣ 2 ^ (2 ^ k) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, binPow_eq] using h
  have hd := hm.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
  rw [one_pow, ← pow_mul] at hd
  exact hF.trans hd

set_option maxHeartbeats 4000000 in
private theorem surviving_levels {k m : ℕ} {P : Finset ℕ} (hk : 8 ≤ k) (hm : Odd m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ (2 ^ k * m) + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
      2 ^ (2 ^ k * m + 1) * 3 ^ 11 * (∏ p ∈ P, p)) :
    k = 14 ∨ 17 ≤ k := by
  obtain ⟨step, seed, duplicate, _, _, square, fixed, conflict⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have forced := E1052Strip.forced_fixed step fixed
  have h83 : 83 ∈ P := forced (by decide)
  have h67 : 67 ∈ P := forced (by decide)
  have seed_mem (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
      (cert : npowBinRec (2 ^ k) (2 : ZMod q) + 1 = 0) : q ∈ P :=
    seed q hq h2 (by simpa) (fermat_factor_dvd hm cert)
  have child (p q : ℕ) (hp : p ∈ P) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
      (hd : q ∣ p + 1) : q ∈ P :=
    step q hq h2 (by simpa) p hp hd
  by_contra! h
  obtain ⟨h14, h17⟩ := h
  interval_cases k
  · -- F₈ forces 149, whose successor is divisible by 25.
    have p₁ := seed_mem 1238926361552897 prime_1238926361552897
      (by decide) (by decide) (by decide)
    have p₂ := child _ 206487726925483 p₁ prime_206487726925483
      (by decide) (by decide) (by decide)
    have p₃ := child _ 11621 p₂ (by norm_num) (by decide) (by decide) (by decide)
    have p₄ := child _ 149 p₃ (by norm_num) (by decide) (by decide) (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) 149 p₄ (by decide)
  · -- F₉ forces a second source of 7.
    have p₁ := seed_mem 2424833 (by norm_num) (by decide) (by decide) (by decide)
    have p₂ := child _ 1259 p₁ (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 1259 ≠ 83)
      (duplicate 7 (by norm_num) (by decide) (by decide) 1259 p₂ 83 h83
        (by decide) (by decide))
  · -- F₁₀ also supplies 7 through a factor's successor.
    have p₁ := seed_mem 6487031809 prime_6487031809 (by decide) (by decide) (by decide)
    exact (by decide : 6487031809 ≠ 83)
      (duplicate 7 (by norm_num) (by decide) (by decide) 6487031809 p₁ 83 h83
        (by decide) (by decide))
  · -- A factor of F₁₁ has successor divisible by 25.
    have p₁ := seed_mem 974849 (by norm_num) (by decide) (by decide) (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) 974849 p₁ (by decide)
  · -- F₁₂ forces both 114689 and 239, which have successors divisible by 5.
    have p₁ := seed_mem 114689 (by norm_num) (by decide) (by decide) (by decide)
    have p₂ := child _ 3823 p₁ (by norm_num) (by decide) (by decide) (by decide)
    have p₃ := child _ 239 p₂ (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 114689 ≠ 239)
      (duplicate 5 (by norm_num) (by decide) (by decide) 114689 p₁ 239 p₃
        (by decide) (by decide))
  · -- F₁₃ supplies 67, which is already supplied by 3^11 + 1.
    have p₁ := seed_mem 2710954639361 prime_2710954639361 (by decide) (by decide) (by decide)
    have p₂ := child _ 7658063953 p₁ prime_7658063953
      (by decide) (by decide) (by decide)
    exact conflict 67 (by norm_num) (by decide) (by decide) (by decide) 7658063953 p₂ (by decide)
  · exact h14 rfl
  · -- F₁₅ forces a second source of 17.
    have p₁ := seed_mem 1214251009 prime_1214251009 (by decide) (by decide) (by decide)
    exact (by decide : 1214251009 ≠ 67)
      (duplicate 17 (by norm_num) (by decide) (by decide) 1214251009 p₁ 67 h67
        (by decide) (by decide))
  · -- F₁₆ also supplies 67.
    have p₁ := seed_mem 825753601 prime_825753601 (by decide) (by decide) (by decide)
    have p₂ := child _ 3653777 p₁ (by norm_num) (by decide) (by decide) (by decide)
    exact conflict 67 (by norm_num) (by decide) (by decide) (by decide) 3653777 p₂ (by decide)

/-- Remove the six primes forced by 3^11 and the given factor 5. -/
private theorem strip_five {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) (h5P : 5 ∈ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p)) :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
        2 ^ a * 10935 * (∏ q ∈ Q, q) := by
  obtain ⟨step, _, _, _, _, _, fixed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  let S : Finset ℕ := {7, 17, 67, 83, 331, 661}
  let Q := (P \ S).erase 5
  have strip := E1052Strip.strip_eleven (E1052Strip.forced_fixed step fixed) E
  change (2 ^ a + 1) * 8192 * (∏ q ∈ P \ S, (q + 1)) =
      2 ^ (a + 1) * 6561 * (∏ q ∈ P \ S, q) at strip
  have h5 : 5 ∈ P \ S := mem_sdiff.mpr ⟨h5P, by decide⟩
  refine ⟨Q, ?_, ?_⟩
  · intro q hq
    obtain ⟨hnot5, hq⟩ := mem_erase.mp hq
    obtain ⟨hqP, hqS⟩ := mem_sdiff.mp hq
    have hnot3 : q ≠ 3 := fun e => h3P (e ▸ hqP)
    refine ⟨(hP q hqP).1, ?_⟩
    simp only [mem_insert, not_or]
    exact ⟨(hP q hqP).2, hnot3, hnot5, by simpa only [S, mem_insert, not_or] using hqS⟩
  · rw [← mul_prod_erase _ (fun q => q + 1) h5, ← mul_prod_erase _ (fun q => q) h5,
        pow_succ] at strip
    change (2 ^ a + 1) * 8192 * (6 * (∏ q ∈ Q, (q + 1))) =
      2 ^ a * 2 * 6561 * (5 * (∏ q ∈ Q, q)) at strip
    nlinarith only [strip]

/-- A uniform bound on the surviving Fermat levels. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (k m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    k ≤ K

/-- A bound on the odd part at each fixed surviving Fermat level. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    m ≤ B

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ hB
  choose B hB using hB
  refine ⟨(range (K + 1)).sup (fun k => 2 ^ k * B k), ?_⟩
  intro n hperfect hunique he _ _ _ hfive hlarge _ _ hmod
  let a := padicValNat 2 n
  have ha0 : a ≠ 0 := by
    change 1000 ^ 6 < a at hlarge
    omega
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk : 8 ≤ k := by
    have hd : 2 ^ 8 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hm0 : m ≠ 0 := by
      obtain ⟨j, hj⟩ := hm
      omega
    have hm2 : ¬ 2 ∣ m := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm)
    have hk_eq : a.factorization 2 = k := by
      rw [hkm, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm2,
        add_zero]
    rw [← hk_eq]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hd
  have hn0 := hperfect.2.ne'
  have hsingle : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hcap : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hunique p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  have h5P : 5 ∈ P := by
    simp [P, Nat.mem_primeFactors, show Nat.Prime 5 by norm_num, hfive, hn0]
  obtain ⟨hP, E⟩ := kernel_balance_one hperfect h3pf (by decide) hsingle
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  change (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p) at E
  obtain ⟨Q, hQ, balance⟩ := strip_five hP h3P h5P E
  rw [hkm] at E balance
  have hlevel := surviving_levels hk hm hP E
  have hkK := hK k m Q hlevel hm hQ balance
  have hmB := hB k m Q hlevel hm hQ balance
  change a ≤ _
  rw [hkm]
  exact (Nat.mul_le_mul_left (2 ^ k) hmB).trans
    (le_sup (f := fun j => 2 ^ j * B j) (mem_range.mpr (Nat.lt_succ_of_le hkK)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
