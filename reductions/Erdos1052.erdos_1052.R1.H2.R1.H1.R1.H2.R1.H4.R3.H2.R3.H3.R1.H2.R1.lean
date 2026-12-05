import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2
-- Credit: @Nutcasey

/-!
# The supplier chain above 79 with repeated 17

The simple successors of 5 and 79 spend the only copies of 3 and 5.
Descendants of witnesses in the shifted 17 power exclude the phases
`e ≡ d (mod 2*d)` for `d = 4, 8, 16, 32, 64, 128`. A witness from the
binary seed excludes `17 ∣ a/4`. Thus `256 ∣ e`, and the binary seed
supplies exactly one copy of 17.

The forced small factors give `12 ≤ a`. A rational telescoping
bound using the supply of 3 through 5 and 79 forces 7 to divide n.
This adapts jack-uf's no-seven argument for the sibling 19 case, using
a separate bound for leaves whose successors contain 17.

Neither power component supplies 79, 157 or 313. Their least possible
simple suppliers split the bound into three cases. When 157 is absent,
79 needs a supplier at least 631. When 157 is present and 313 is absent,
157 needs a supplier at least 5023. When both are present, 313 needs
a supplier at least 2503.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow master_gen
    one_add_le_B mersenne_bound fiber_bound zleaf_bound two_pow_of_no_odd_prime
    two_pow_mul_pow_of_odd_primes_eq B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

private def ordinary (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({17} : Finset ℕ))

private theorem ordinary_of_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hd : p ∣ n) : p ∈ ordinary n :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩⟩,
    fun h => hp17 (mem_singleton.mp h)⟩

private theorem base_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) :
    2 ≤ n.factorization 17 ∧
    (∀ p ∈ ordinary n, p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + 17 ^ n.factorization 17) *
      (∏ p ∈ ordinary n, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 17 ^ n.factorization 17 * ∏ p ∈ ordinary n, p := by
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  refine ⟨(show Nat.Prime 17 by norm_num).pow_dvd_iff_le_factorization hn.2.ne'
    |>.mp ((hrep 17).mpr rfl).2.2, ?_⟩
  exact kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨by norm_num,h17,hn.2.ne'⟩)
    (by decide) hs

private theorem binary17_exact {a : ℕ} (ha : a % 8 = 4) (h17 : ¬17 ∣ a / 4) :
    (2 ^ a + 1).factorization 17 = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have ha' : a = 4 * (a / 4) := by omega
  have hodd : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  have hLTE := padicValNat.pow_add_pow (p := 17) (x := 16) (y := 1)
    (by decide) (by decide) (by decide) hodd
  rw [Nat.factorization_def _ (show Nat.Prime 17 by norm_num)]
  have hs : 16 ^ (a / 4) = 2 ^ a := by
    calc
      _ = (2 ^ 4) ^ (a / 4) := rfl
      _ = 2 ^ (4 * (a / 4)) := (pow_mul 2 4 (a / 4)).symm
      _ = 2 ^ a := congrArg (fun k : ℕ => 2 ^ k) ha'.symm
  rw [hs, one_pow, padicValNat.eq_zero_of_not_dvd h17] at hLTE
  exact hLTE.trans (by simp)

private theorem source17_ledger {a e : ℕ} {P : Finset ℕ}
    (h17 : 17 ∉ P) (hP : ∀ p ∈ P, p.Prime) (he : 0 < e)
    (hbinary : (2 ^ a + 1).factorization 17 = 1)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p) :
    e = 1 + ∑ p ∈ P, (p + 1).factorization 17 := by
  have h17p : Nat.Prime 17 := by norm_num
  have hcore : (1 + 17 ^ e).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hp : 17 ∣ 17 ^ e := dvd_pow_self _ he.ne'
    omega
  have hprod : (∏ p ∈ P, p).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q,hq,hd⟩ := h17p.prime.dvd_finsetProd_iff _ |>.mp h
    exact h17 ((Nat.prime_dvd_prime_iff_eq h17p (hP q hq)).mp hd ▸ hq)
  have hp0 : (∏ p ∈ P, p) ≠ 0 := (prod_pos fun p hp => (hP p hp).pos).ne'
  have hq0 : (∏ p ∈ P, (p + 1)) ≠ 0 := (prod_pos fun p _ => by omega).ne'
  have htwo : (2 ^ (a + 1)).factorization 17 = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide : 17 ≠ 2)]
  have hseventeen : (17 ^ e).factorization 17 = e := by
    rw [h17p.factorization_pow, Finsupp.single_eq_same]
  have hv := congrArg (fun x : ℕ => x.factorization 17) E
  rw [Nat.factorization_mul (by positivity) hq0, Nat.factorization_mul (by positivity) hp0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply, hbinary, hcore, hprod, htwo, hseventeen,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hv
  omega



private theorem numericSeed {b d q : ℕ} (h : (b : ZMod q) ^ d + 1 = 0) :
    q ∣ 1 + b ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  simpa only [add_comm] using h

private theorem lower_phase_sieve {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (he : 4 ∣ e) (h5 : 5 ∈ P) (h79 : 79 ∈ P) :
    e % 256 = 0 ∧ ¬17 ∣ a / 4 := by
  obtain ⟨hnext, hbin, hunique, _, _, hsq, hcore, _⟩ :=
    facts hP (prime_dvd_prime_pow (show Nat.Prime 17 by norm_num)) E
  have no3 {q : ℕ} (hne : q ≠ 5) (hd : 3 ∣ q + 1) : q ∉ P := fun hq =>
    hne (hunique 3 (by norm_num) (by decide) (by decide) q hq 5 h5 hd (by decide))
  have no5 {q : ℕ} (hne : q ≠ 79) (hd : 5 ∣ q + 1) : q ∉ P := fun hq =>
    hne (hunique 5 (by norm_num) (by decide) (by decide) q hq 79 h79 hd (by decide))
  have noSquare {q r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17)
      (hd : r * r ∣ q + 1) : q ∉ P := fun hq =>
    hsq r hr hr2 (fun h => hr17 (mem_singleton.mp h)) q hq hd
  have noPredecessor {q r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17)
      (hd : r ∣ q + 1) (hout : r ∉ P) : q ∉ P := fun hq =>
    hout (hnext r hr hr2 (fun h => hr17 (mem_singleton.mp h)) q hq hd)
  have banRepeated {d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
      (ht : q ∣ 1 + 17 ^ d) (hout : q ∉ P) (hp : e % (2 * d) = d) : False :=
    hout (hcore q hq hq2 (fun h => hq17 (mem_singleton.mp h))
      (ht.trans (one_add_pow_dvd_of_odd_mul (z := 17) hp)))
  have phase4 : e % (2 * 4) ≠ 4 := banRepeated (q := 41761) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char))
    (noPredecessor (r := 19) (by norm_num) (by decide) (by decide) (by decide)
      (no5 (by decide) (by decide)))
  have phase8 : e % (2 * 8) ≠ 8 := banRepeated (q := 18913) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char))
    (noSquare (r := 7) (by norm_num) (by decide) (by decide) (by decide))
  have phase16 : e % (2 * 16) ≠ 16 := banRepeated (q := 257) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char)) (no3 (by decide) (by decide))
  have phase32 : e % (2 * 32) ≠ 32 := banRepeated (q := 1409) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char)) (no3 (by decide) (by decide))
  have phase64 : e % (2 * 64) ≠ 64 := banRepeated (q := 769) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char)) (no5 (by decide) (by decide))
  have phase128 : e % (2 * 128) ≠ 128 := banRepeated (q := 3329) (by norm_num) (by decide) (by decide)
    (numericSeed (by reduce_mod_char)) (no3 (by decide) (by decide))
  refine ⟨by omega, ?_⟩
  intro h
  have hphase : a % (2 * 68) = 68 := by omega
  have hd : 354689 ∣ 1 + 2 ^ 68 := numericSeed (by reduce_mod_char)
  have hdiv := hd.trans (one_add_pow_dvd_of_odd_mul (z := 2) hphase)
  exact no3 (q := 354689) (by decide) (by decide)
    (hbin 354689 (by norm_num) (by decide) (by decide) (by simpa only [add_comm] using hdiv))

private theorem no_seed_of_odd_period {q b d m t : ℕ} (hq : q.Prime) (hq' : 2 < q)
    (hd : d ∣ m) (ht : Odd t) (hp : (b : ZMod q) ^ (d * t) = 1) :
    ¬q ∣ 1 + b ^ m := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hq'⟩
  obtain ⟨u,rfl⟩ := hd
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hz
  have hneg : (b : ZMod q) ^ (d * u) = -1 := by
    apply add_eq_zero_iff_eq_neg.mp
    rwa [add_comm]
  have hpow : ((b : ZMod q) ^ (d * u)) ^ t = 1 := by
    rw [← pow_mul, show (d * u) * t = (d * t) * u by ring, pow_mul, hp, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpow
  exact ZMod.neg_one_ne_one hpow

private theorem ordinary_supplier {a e q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hm : q ∈ P)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h2 : ¬q ∣ 1 + 2 ^ a) (h17 : ¬q ∣ 1 + 17 ^ e) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hz : q ∣ ((2 ^ a + 1) * (1 + 17 ^ e)) * (∏ p ∈ P, (p + 1)) := by
    rw [E]
    exact (dvd_prod_of_mem (fun p : ℕ => p) hm).mul_left _
  rcases hq.prime.dvd_mul.mp hz with hleft | hright
  · rcases hq.prime.dvd_mul.mp hleft with h | h
    · exact False.elim (h2 (by simpa only [add_comm] using h))
    · exact False.elim (h17 h)
  · exact (hq.prime.dvd_finsetProd_iff _).mp hright

private theorem supply_without_other_small {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (h79 : 79 ∈ P) :
    (∀ p ∈ P, p ≠ 5 → ¬3 ∣ p + 1) ∧ (∀ p ∈ P, p ≠ 79 → ¬5 ∣ p + 1) := by
  obtain ⟨_, _, hunique, _, _, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (show Nat.Prime 17 by norm_num)) E
  exact ⟨fun p hp hp5 hd =>
    hp5 (hunique 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hd (by decide)),
    fun p hp hp79 hd =>
    hp79 (hunique 5 (by norm_num) (by decide) (by decide) p hp 79 h79 hd (by decide))⟩

private theorem supplier79_floor {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) :
    p = 157 ∨ 631 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hd
  have hkl : k ≤ 7 := by omega
  have hp' : p = 79 * k - 1 := by omega
  rw [hp'] at hp h
  interval_cases k <;> (try norm_num at hp) <;> norm_num at h

private theorem supplier157_floor {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1)
    (h3 : ¬3 ∣ p + 1) : p = 313 ∨ 5023 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hd
  have hkl : k ≤ 31 := by omega
  have hp' : p = 157 * k - 1 := by omega
  rw [hp'] at hp h h3
  interval_cases k <;> (try norm_num at hp) <;> (try norm_num at h) <;> norm_num at h3

private theorem supplier313_floor {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (h3 : ¬3 ∣ p + 1) : 2503 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hd
  have hkl : k ≤ 7 := by omega
  have hp' : p = 313 * k - 1 := by omega
  rw [hp'] at hp h h3
  interval_cases k <;> (try norm_num at hp) <;> (try norm_num at h) <;> norm_num at h3

private theorem supply79_chain {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (he : e % 256 = 0) (h5 : 5 ∈ P) (h79 : 79 ∈ P) :
    (157 ∈ P ∧ 313 ∈ P ∧ ∃ r ∈ P, 2503 ≤ r ∧ 313 ∣ r + 1) ∨
    (157 ∈ P ∧ 313 ∉ P ∧ ∃ r ∈ P, 5023 ≤ r ∧ 157 ∣ r + 1) ∨
    (157 ∉ P ∧ ∃ r ∈ P, 631 ≤ r ∧ 79 ∣ r + 1) := by
  have ha4 : 4 ∣ a := by omega
  have he8 : 8 ∣ e := by omega
  have hno3 := (supply_without_other_small hP E h5 h79).1
  have run79 : ∃ p ∈ P, 79 ∣ p + 1 :=
    ordinary_supplier (by norm_num) h79 E
      (no_seed_of_odd_period (t := 39) (by norm_num) (by decide) ha4
        (by decide) (by reduce_mod_char))
      (no_seed_of_odd_period (t := 13) (by norm_num) (by decide) he8
        (by decide) (by reduce_mod_char))
  by_cases h157 : 157 ∈ P
  · have run157 : ∃ p ∈ P, 157 ∣ p + 1 :=
      ordinary_supplier (by norm_num) h157 E
        (no_seed_of_odd_period (t := 13) (by norm_num) (by decide) ha4
          (by decide) (by reduce_mod_char))
        (no_seed_of_odd_period (t := 39) (by norm_num) (by decide) he8
          (by decide) (by reduce_mod_char))
    by_cases h313 : 313 ∈ P
    · obtain ⟨r,hr,hd⟩ : ∃ p ∈ P, 313 ∣ p + 1 :=
        ordinary_supplier (by norm_num) h313 E
          (no_seed_of_odd_period (t := 39) (by norm_num) (by decide) ha4
            (by decide) (by reduce_mod_char))
          (no_seed_of_odd_period (t := 39) (by norm_num) (by decide) he8
            (by decide) (by reduce_mod_char))
      have hr5 : r ≠ 5 := by intro h; subst r; norm_num at hd
      exact Or.inl ⟨h157,h313,r,hr,supplier313_floor (hP r hr).1 hd (hno3 r hr hr5),hd⟩
    · obtain ⟨r,hr,hd⟩ := run157
      have hr5 : r ≠ 5 := by intro h; subst r; norm_num at hd
      have hlarge := (supplier157_floor (hP r hr).1 hd (hno3 r hr hr5)).resolve_left
        (fun h => h313 (h ▸ hr))
      exact Or.inr (Or.inl ⟨h157,h313,r,hr,hlarge,hd⟩)
  · obtain ⟨r,hr,hd⟩ := run79
    have hlarge := (supplier79_floor (hP r hr).1 hd).resolve_left (fun h => h157 (h ▸ hr))
    exact Or.inr (Or.inr ⟨h157,r,hr,hlarge,hd⟩)

private theorem binary_at_least_twelve {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (h5 : 5 ∈ P) (h79 : 79 ∈ P) : 12 ≤ a := by
  by_contra! h
  have h4 : a = 4 := by omega
  have hnext := (facts hP (prime_dvd_prime_pow (show Nat.Prime 17 by norm_num)) E).1
  have h3 : 3 ∈ P := hnext 3 (by norm_num) (by decide) (by decide) 5 h5 (by decide)
  have hsubset : ({3,5,79} : Finset ℕ) ⊆ P :=
    insert_subset h3 (insert_subset h5 (singleton_subset_iff.mpr h79))
  have hd : 2 ^ 7 ∣ ∏ p ∈ P, (p + 1) :=
    (by decide : 2 ^ 7 ∣ ∏ p ∈ ({3,5,79} : Finset ℕ), (p + 1)).trans
      (prod_dvd_prod_of_subset _ _ _ hsubset)
  have hd' := hd.mul_left ((2 ^ a + 1) * (1 + 17 ^ e))
  rw [E, mul_assoc, h4] at hd'
  have hodd : Odd (17 ^ e * ∏ p ∈ P, p) :=
    ((by decide : Odd 17).pow).mul (prod_induction id Odd (fun _ _ => Odd.mul) odd_one
      (fun p hp => (hP p hp).1.odd_of_ne_two (hP p hp).2))
  have hcop : (2 ^ 7).Coprime (17 ^ e * ∏ p ∈ P, p) :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  exact (by decide : ¬2 ^ 7 ∣ 2 ^ (4 + 1)) (hcop.dvd_of_dvd_mul_right hd')

private theorem seventeen_leaf_bound {L : Finset ℕ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hL : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17)
    (hd : ∀ q ∈ L, 17 ∣ q + 1) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (34 / 32 : ℚ) * (289 / 286) := by
  let B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let high := L.filter (fun q => 17 ^ 2 ∣ q + 1)
  let low := L.filter (fun q => ¬17 ^ 2 ∣ q + 1)
  have hp17 : Nat.Prime 17 := by norm_num
  have h17pow (k : ℕ) : ¬17 ∣ 2 ^ k := fun h =>
    (by decide : 17 ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp17 Nat.prime_two).mp (hp17.dvd_of_dvd_pow h))
  have hform (q : ℕ) (hq : q ∈ L) : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (by omega) (hL q hq)
    refine ⟨k,j,?_,?_,h⟩
    · by_contra! hk
      have hk0 : k = 0 := by omega
      subst k
      rw [pow_zero, one_mul] at h
      have heven := ((hP q hq).1.odd_of_ne_two (hP q hq).2).add_odd odd_one |>.two_dvd
      exact ((by decide : Odd 17).pow (n := j)).not_two_dvd_nat (h ▸ heven)
    · by_contra! hj
      have hj0 : j = 0 := by omega
      subst j
      rw [pow_zero, mul_one] at h
      exact h17pow k (h ▸ hd q hq)
  have hlo : ∏ q ∈ low, B q ≤ (34 / 32 : ℚ) := by
    have h := fiber_bound (u := 34) (by norm_num) low (fun q hq => by
      obtain ⟨hql, hnd⟩ := mem_filter.mp hq
      obtain ⟨k,j,hk,hj,hform⟩ := hform q hql
      have hj1 : j = 1 := by
        by_contra he
        exact hnd (hform ▸ Dvd.dvd.mul_left (pow_dvd_pow 17 (by omega)) (2 ^ k))
      rw [hj1, pow_one] at hform
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have hk1 : k = 1 := by omega
        subst k
        have heq : q = 33 := by omega
        have hpr := (hP q hql).1
        rw [heq] at hpr
        norm_num at hpr
      refine ⟨k - 1, by omega, ?_⟩
      rw [show 34 = 2 ^ 1 * 17 by decide, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), hform])
    norm_num [B] at h ⊢
    exact h
  have hhi : ∏ q ∈ high, B q ≤ (289 / 286 : ℚ) := by
    have h := zleaf_bound (z := 17) (by norm_num) 2 (by norm_num) high (fun q hq => by
      obtain ⟨hql, hqdiv⟩ := mem_filter.mp hq
      obtain ⟨k,j,hk,hj,hform⟩ := hform q hql
      refine ⟨k,j,hk,?_,hform⟩
      by_contra! hlt
      have hj1 : j = 1 := by omega
      subst j
      rw [hform, pow_one, pow_two] at hqdiv
      exact h17pow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hqdiv))
    norm_num [B] at h ⊢
    exact h
  change ∏ q ∈ L, B q ≤ _
  rw [← prod_filter_mul_prod_filter_not L (fun q => 17 ^ 2 ∣ q + 1) B, mul_comm]
  exact mul_le_mul hlo hhi (prod_nonneg fun q hq =>
    B_nonneg (hP q (mem_filter.mp hq).1).1.one_lt.le) (by norm_num)

private theorem seven_forced {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 12 ≤ a) (he : 4 ≤ e) (h5 : 5 ∈ P) (h79 : 79 ∈ P) : 7 ∈ P := by
  by_contra h7
  let β (q : ℕ) : ℚ :=
    if q = 3 then (4 / 3) * ((6 / 5) * (80 / 78))
    else if q = 5 then (6 / 5) * (80 / 78)
    else if q = 7 then 1
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    by_cases hq3 : q = 3
    · subst q; norm_num [β]
    by_cases hq5 : q = 5
    · subst q; norm_num [β]
    by_cases hq7 : q = 7
    · subst q; exact (h7 hq).elim
    simp only [β, if_neg hq3, if_neg hq5, if_neg hq7]
    exact ⟨one_add_le_B (hP q hq).1.two_le, le_rfl⟩
  obtain ⟨no3,no5⟩ := supply_without_other_small hP E h5 h79
  have hβstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    by_cases h3 : c = 3
    · subst c
      have : p = 5 := by by_contra hh; exact no3 p hp hh hd
      subst p
      norm_num [β]
    by_cases h5' : c = 5
    · subst c
      have : p = 79 := by by_contra hh; exact no5 p hp hh hd
      subst p
      norm_num [β]
    by_cases h7' : c = 7
    · subst c; exact (h7 hc).elim
    exact (hne (by simp [β,h3,h5',h7'])).elim
  obtain ⟨L,hLP,hL,hbound⟩ :=
    master_gen hP (prime_dvd_prime_pow (show Nat.Prime 17 by norm_num)) (by positivity) E β hβ hβstep
  have hL' x (hx : x ∈ L) q (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ x + 1) : q = 17 :=
    mem_singleton.mp (hL x hx q hq hq2 hd)
  have hpos x (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (hβ x (hLP hx)).1
  let M := L.filter (fun q => ¬17 ∣ q + 1)
  let Z := L.filter (fun q => 17 ∣ q + 1)
  have hM : ∏ q ∈ M, β q ≤ (134217728 / 75442185 : ℚ) := by
    have hm := mersenne_bound β M
      (fun q hq => (hP q (hLP (mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
        (mem_filter.mp hq).2 (hL' q (mem_filter.mp hq).1 c hc hc2 hd ▸ hd)))
      (fun q hq => ⟨hpos q (mem_filter.mp hq).1, (hβ q (hLP (mem_filter.mp hq).1)).2⟩)
      (by norm_num [β])
    norm_num [β] at hm ⊢
    exact hm
  have hZ : ∏ q ∈ Z, β q ≤ (4913 / 4576 : ℚ) := by
    have hz := seventeen_leaf_bound (L := Z)
      (fun q hq => hP q (hLP (mem_filter.mp hq).1))
      (fun q hq => hL' q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2)
    refine (prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (fun q hq => (hβ q (hLP (mem_filter.mp hq).1)).2)).trans ?_
    norm_num at hz ⊢
    exact hz
  have hprod : ∏ q ∈ L, β q ≤ (134217728 / 75442185 : ℚ) * (4913 / 4576) := by
    rw [← prod_filter_mul_prod_filter_not L (fun q => 17 ∣ q + 1) β, mul_comm]
    exact mul_le_mul hM hZ (prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le) (by norm_num)
  have h2m : 1 + 1 / (2 : ℚ) ^ a ≤ (4097 / 4096 : ℚ) := by
    have h := one_div_le_one_div_of_le
      (by positivity : 0 < (2 : ℚ) ^ 12) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)
    norm_num at h ⊢
    linarith
  have h17e : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) ≤ (83522 / 83521 : ℚ) := by
    have hpow : (17 ^ 4 : ℕ) ≤ 17 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hpowq : (83521 : ℚ) ≤ ((17 ^ e : ℕ) : ℚ) := by
      exact_mod_cast (show (83521 : ℕ) ≤ 17 ^ e from hpow)
    have hpos4 : (0 : ℚ) < ((17 ^ 4 : ℕ) : ℚ) := by norm_num
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos4 hpowq) (by norm_num), Nat.cast_add, Nat.cast_one]
    linarith only [hpowq]
  have hp := mul_le_mul
    (mul_le_mul h2m h17e (by positivity) (by norm_num)) hprod
    (prod_nonneg fun q hq => (hpos q hq).le) (by norm_num)
  linarith

/-- The two least simple suppliers are present and 313 needs a larger one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    let a := n.factorization 2
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 17)
    5 ∣ n → 79 ∣ n → 7 ∣ n → a % 8 = 4 → 12 ≤ a →
    e % 256 = 0 → 256 ≤ e → ¬17 ∣ a / 4 →
    e = 1 + (∑ p ∈ P, (p + 1).factorization 17) →
    157 ∈ P → 313 ∈ P → (∃ r ∈ P, 2503 ≤ r ∧ 313 ∣ r + 1) →
    padicValNat 2 n ≤ A

/-- The least supplier of 79 is present, and 157 needs a supplier beyond 313. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    let a := n.factorization 2
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 17)
    5 ∣ n → 79 ∣ n → 7 ∣ n → a % 8 = 4 → 12 ≤ a →
    e % 256 = 0 → 256 ≤ e → ¬17 ∣ a / 4 →
    e = 1 + (∑ p ∈ P, (p + 1).factorization 17) →
    157 ∈ P → 313 ∉ P → (∃ r ∈ P, 5023 ≤ r ∧ 157 ∣ r + 1) →
    padicValNat 2 n ≤ A

/-- The supplier of 79 is beyond 157. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    let a := n.factorization 2
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 17)
    5 ∣ n → 79 ∣ n → 7 ∣ n → a % 8 = 4 → 12 ≤ a →
    e % 256 = 0 → 256 ≤ e → ¬17 ∣ a / 4 →
    e = 1 + (∑ p ∈ P, (p + 1).factorization 17) →
    157 ∉ P → (∃ r ∈ P, 631 ≤ r ∧ 79 ∣ r + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), fun n hn hrep hd5 h4 _ _ hphase hd79 => ?_⟩
  let a := n.factorization 2
  let e := n.factorization 17
  let P := ordinary n
  have ha : a % 8 = 4 := by simpa only [a, Nat.factorization_def _ Nat.prime_two] using hphase
  obtain ⟨he, hP, E⟩ := base_balance hn hrep
  have h5 : 5 ∈ P := ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide) hd5
  have h79 : 79 ∈ P := ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide) hd79
  obtain ⟨h256, hno17⟩ := lower_phase_sieve hP E ha h4 h5 h79
  have he' : 256 ≤ e := by change 2 ≤ e at he; omega
  have h12 := binary_at_least_twelve hP E ha h5 h79
  have h7 := seven_forced hP E h12 (by change 256 ≤ e at he'; omega) h5 h79
  have hd7 : 7 ∣ n := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h7).1)
  have h17 : 17 ∉ P := fun h => (mem_filter.mp h).2 (by simp)
  have ledger := source17_ledger h17 (fun p hp => (hP p hp).1)
    (by change 256 ≤ e at he'; omega) (binary17_exact ha hno17) E
  have hsame : ordinary n = (n.primeFactors.erase 2).filter (fun p => p ≠ 17) := by
    ext p
    simp [ordinary]
  change e = 1 + (∑ p ∈ ordinary n, (p + 1).factorization 17) at ledger
  have chain := supply79_chain hP E ha h256 h5 h79
  rw [hsame] at ledger chain
  rcases chain with ⟨h157,h313,hbig⟩ | ⟨h157,h313,hbig⟩ | ⟨h157,hbig⟩
  · exact (hA n hn hrep hd5 hd79 hd7 ha h12 h256 he' hno17 ledger h157 h313 hbig).trans
      (le_max_left _ _)
  · exact (hB n hn hrep hd5 hd79 hd7 ha h12 h256 he' hno17 ledger h157 h313 hbig).trans
      (le_max_of_le_right (le_max_left _ _))
  · exact (hC n hn hrep hd5 hd79 hd7 ha h12 h256 he' hno17 ledger h157 hbig).trans
      (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R1
