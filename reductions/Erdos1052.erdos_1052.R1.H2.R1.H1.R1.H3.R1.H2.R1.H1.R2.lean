import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Remove two prime-power cases when the repeated odd support is small.
If its cardinality is at most four, 13^k dividing the odd binary exponent
implies 13^k <= 2197. With at most three repeated odd primes, an attained
power of 97 has exponent zero. The remaining hypotheses retain the other
prime powers for small support and all prime powers for larger support.

Credit: @rodolfoquint for the marked-level count and the concrete 13 and 97
certificates, @Arokip for the seed and repetition lemmas and the first-layer
alternative, and @Denyven for the merged exact-order lemma. @7fff-zip
assembled this reduction and checked the adapted source independently.
-/

-- uses note #235012
-- uses note #234233
-- uses note #226287
-- uses note #226317
-- uses note #220998

namespace DenyvenLayerOrder

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd dvd_two_mul_of_src cop2 dvd_of_dvd_two_mul fact2_eq fact_pos)

lemma odd_seed_residues {r a : ℕ} (hr : r.Prime) (ha : Odd a) (hd : r ∣ 2^a+1) :
    r % 8 = 1 ∨ r % 8 = 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have ha0 : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    omega
  have hz : (2 : ZMod r)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).2 hd
  have he := eq_neg_of_add_eq_zero_left hz
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).1
  refine ⟨2^((a+1)/2), ?_⟩
  have hsum : (a+1)/2 + (a+1)/2 = a+1 := by obtain ⟨k, hk⟩ := ha; omega
  rw [← pow_add, hsum, pow_succ, he]
  ring

lemma layer_prime {n p r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hd : p ^ (t+1) ∣ padicValNat 2 n)
    (hrQ : r ∈ ((2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)).primeFactors) :
    r ≠ 3 ∧ r ∈ (2^padicValNat 2 n+1).primeFactors ∧ r ∈ n.primeFactors ∧
      orderOf (-2 : ZMod r) = p ^ (t+1) := by
  have hpo := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ t)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := z) hpo
  have hnum : 2 ^ (p ^ (t+1)) + 1 = (z+1)*Q := by
    rw [pow_succ, pow_mul, add_comm]
    exact he
  have hprime := Nat.prime_of_mem_primeFactors hrQ
  have hrdiv := Nat.dvd_of_mem_primeFactors hrQ
  change r ∣ (2 ^ (p ^ (t+1)) + 1)/(z+1) at hrdiv
  rw [hnum, Nat.mul_div_cancel_left Q (Nat.succ_pos z)] at hrdiv
  have hlarge : r ∣ 2 ^ (p ^ (t+1)) + 1 := hnum ▸ dvd_mul_of_dvd_right hrdiv (z+1)
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hmod : Q ≡ p [MOD z+1] := hcon
    have hrp : r ∣ p := ((hmod.of_dvd hz).dvd_iff dvd_rfl).mp hrdiv
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hprime hp).1 hrp
    let _ : Fact r.Prime := ⟨hprime⟩
    have hzmod := (ZMod.natCast_eq_zero_iff _ r).2 hz
    change ((2 ^ (r ^ t) + 1 : ℕ) : ZMod r) = 0 at hzmod
    push_cast at hzmod
    rw [ZMod.pow_card_pow] at hzmod
    have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by norm_num at hzmod ⊢; exact hzmod)
    have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).1 hr3
    omega
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (hpo.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  have hr3 : r ≠ 3 := fun e => hsmall (e ▸ hthree)
  have hroot : r ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨v, hv⟩ := hd
    have hvodd := (Nat.odd_mul.mp (hv ▸ ha)).2
    have hx := hvodd.nat_add_dvd_pow_add_pow (2 ^ (p ^ (t+1))) 1
    rw [one_pow, ← pow_mul, ← hv] at hx
    exact hlarge.trans hx
  have h8 := odd_seed_residues hprime ha hroot
  have hr2 : r ≠ 2 := by omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hprime hr2)
    (dvd_two_mul_of_src hn htwo (by rwa [fact2_eq, add_comm]))
  refine ⟨hr3, Nat.mem_primeFactors.mpr ⟨hprime,hroot,by positivity⟩,
    Nat.mem_primeFactors.mpr ⟨hprime,hrn,hn.2.ne'⟩, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · rw [(hpo.pow : Odd (p ^ t)).neg_pow]
    intro hh
    apply hsmall
    apply (ZMod.natCast_eq_zero_iff _ r).1
    change ((2 ^ (p ^ t) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -hh
  · rw [(hpo.pow : Odd (p ^ (t+1))).neg_pow]
    have hz := (ZMod.natCast_eq_zero_iff _ r).2 hlarge
    push_cast at hz
    linear_combination -hz

end DenyvenLayerOrder


/- # Counting repeated odd primes from coprime seed divisors

The seed-membership, simple-factorization, and mod-three lemmas below are
@Arokip's checked code from desk note #226287. The prime-divisor lemma
`exists_prime_mod3` is from the registered ancestor reduction. Pairwise
coprime divisors of the seed that are five modulo six supply distinct
repeated primes. A cofactor may certify one witness without being factored.
-/

namespace Erdos1052HigherLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq fact_pos
   le_fact_of_sq two_src)

variable {n : ℕ} {S : Finset ℕ}

theorem seed_mem {d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : d ∣ padicValNat 2 n) (hroot : r ∣ 2 ^ d + 1) : r ∈ n.primeFactors := by
  obtain ⟨t, ht⟩ := hd
  have htodd := (Nat.odd_mul.mp (ht ▸ ha)).2
  have hpow := htodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  rw [one_pow, ← pow_mul, ← ht] at hpow
  have htwo := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hsrc : r ∣ 1 + 2 ^ n.factorization 2 := by
    simpa [fact2_eq, add_comm] using hroot.trans hpow
  exact Nat.mem_primeFactors.mpr
    ⟨hr, dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn htwo hsrc), hn.2.ne'⟩

theorem simple_factorization {r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hrn : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hrs : r ∉ S) : n.factorization r = 1 := by
  have hpos := fact_pos hrn
  have hr := Nat.prime_of_mem_primeFactors hrn
  by_contra hne
  exact hrs ((hS r).2 ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)

theorem repeated_of_mod_three {r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hrn : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r % 3 = 2) : r ∈ S := by
  by_contra hrs
  exact (branch_odd hn hS h3 (Nat.odd_iff.mp ha)).2.1 r hrn hr2
    (simple_factorization hn hS hrn hr2 hrs) hr3

end Erdos1052HigherLayers

namespace Erdos1052HigherLayers

theorem card_le_of_seed_blocks {n d m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : d ∣ padicValNat 2 n) (blocks : Fin m → ℕ)
    (hres : ∀ i, blocks i % 6 = 5) (hseed : ∀ i, blocks i ∣ 2 ^ d + 1)
    (hcop : ∀ i j, i ≠ j → (blocks i).Coprime (blocks j)) :
    m ≤ S.card := by
  classical
  have witnesses (i : Fin m) : ∃ r, r.Prime ∧ r ∣ blocks i ∧ r % 3 = 2 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ (by have := hres i; omega)
  choose r hp hdiv hmod using witnesses
  have mem (i : Fin m) : r i ∈ S := by
    have hne : r i ≠ 2 := by
      intro eq
      have htwo : 2 ∣ blocks i := eq ▸ hdiv i
      have := hres i
      omega
    exact repeated_of_mod_three hn hS h3 ha
      (seed_mem hn ha (hp i) hne hd ((hdiv i).trans (hseed i))) hne (hmod i)
  let pick (i : Fin m) : ↥S := ⟨r i, mem i⟩
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    have same : r i = r j := congrArg Subtype.val eq
    have one := Nat.eq_one_of_dvd_coprimes (hcop i j ne) (hdiv i) (same ▸ hdiv j)
    exact (hp i).ne_one one
  simpa using Fintype.card_le_of_injective pick inj

theorem four_repeated_of_97 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 97 ∣ padicValNat 2 n) : 4 ≤ S.card := by
  apply card_le_of_seed_blocks hn hS h3 ha hd
    (![971,1553,31817,1100876018364883721] : Fin 4 → ℕ)
  all_goals decide +kernel

end Erdos1052HigherLayers

/- # Distinct repeated prime divisors from marked prime-power levels

A level is marked if its cyclotomic quotient contains a prime congruent to
two modulo three to odd multiplicity. Such a level supplies two distinct
repeated prime divisors. Distinct levels give disjoint pairs because the
multiplicative order of -2 identifies the level, by @Denyven's PR #45717.
The physical seed and repetition lemmas are from @Arokip's note #226287.
-/

namespace Erdos1052HigherLayers


theorem level_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (t : ℕ) :
    (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) p t % 3 = 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ t)
  obtain ⟨Q,he,hcon⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := z) ho
  have heq : (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) p t = Q := by
    dsimp only
    rw [pow_succ,pow_mul,add_comm ((2 ^ (p ^ t)) ^ p) 1,he,Nat.mul_div_cancel_left Q (Nat.succ_pos z)]
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (ho.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  change Q ≡ p [MOD z+1] at hcon
  rw [heq]
  have reduced : Q % 3 = p % 3 := hcon.of_dvd hthree
  exact reduced.trans hp3

theorem second_prime_of_odd_valuation {N r : ℕ} (hN : N % 3 = 1)
    (hp : r.Prime) (hr : r % 3 = 2) (ho : Odd (N.factorization r)) :
    ∃ s ∈ N.primeFactors, s ≠ r ∧ s % 3 = 2 := by
  have hN0 : N ≠ 0 := by omega
  let v := N.factorization r
  let Q := N / r ^ v
  have he : r ^ v * Q = N := Nat.ordProj_mul_ordCompl_eq_self N r
  have hsq : r^2 ≡ 1 [MOD 3] := by
    change r^2 % 3 = 1
    rw [pow_two,Nat.mul_mod,hr]
  have hpow : r^v % 3 = 2 := by
    obtain ⟨k,hk⟩ := ho
    change r ^ N.factorization r % 3 = 2
    rw [hk,pow_add,pow_mul,pow_one,Nat.mul_mod,hr]
    have h := hsq.pow k
    have ht : (r^2)^k % 3 = 1 := by simpa [Nat.ModEq] using h
    rw [ht]
  have hQ : Q % 3 = 2 := by
    have hh : (r^v * Q) % 3 = 1 := he ▸ hN
    rw [Nat.mul_mod,hpow] at hh
    omega
  obtain ⟨s,hs,hdiv,hres⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 Q hQ
  refine ⟨s,Nat.mem_primeFactors.mpr ⟨hs,hdiv.trans (Nat.ordCompl_dvd N r),hN0⟩,?_,hres⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl hp hN0 hdiv

/-- Each marked attained level accounts for two distinct members of the set of
repeated odd primes. No bound on the exponents of those primes is required. -/
theorem two_per_distinct_marked_order_avoiding {n m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (p t : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hp3 : ∀ i, p i % 3 = 1)
    (hinj : Function.Injective (fun i => p i ^ (t i + 1)))
    (hatt : ∀ i, p i ^ (t i + 1) ∣ padicValNat 2 n)
    (hmark : ∀ i, ∃ r ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) (p i) (t i)).primeFactors,
      r % 3 = 2 ∧ Odd (((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) (p i) (t i)).factorization r)) :
    ∀ (T : Finset ℕ), (∀ i x, x ∈ T → x % 3 = 2 →
      orderOf (-2 : ZMod x) ≠ p i ^ (t i + 1)) → 2 * m ≤ (S \ T).card := by
  intro T havoid
  classical
  choose r hr hmod hodd using hmark
  have other (i : Fin m) := second_prime_of_odd_valuation (level_mod_three (hp i) (hp3 i) (t i))
    (Nat.prime_of_mem_primeFactors (hr i)) (hmod i) (hodd i)
  choose s hs hne hsmod using other
  let val (v : Bool × Fin m) : ℕ := if v.1 then s v.2 else r v.2
  have facts (v : Bool × Fin m) : val v ∈ S ∧ orderOf (-2 : ZMod (val v)) = p v.2 ^ (t v.2 + 1) := by
    have hmem : val v ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) (p v.2) (t v.2)).primeFactors := by
      dsimp [val]; split <;> first | apply hs | apply hr
    have hres : val v % 3 = 2 := by
      dsimp [val]; split <;> first | apply hsmod | apply hmod
    obtain ⟨_,hroot,hprime,horder⟩ := DenyvenLayerOrder.layer_prime hn ha (hp v.2) (hp3 v.2) (hatt v.2) hmem
    have h2 : val v ≠ 2 := by
      obtain h | h := DenyvenLayerOrder.odd_seed_residues (Nat.prime_of_mem_primeFactors hroot) ha
        (Nat.dvd_of_mem_primeFactors hroot) <;> omega
    exact ⟨repeated_of_mod_three hn hS h3 ha hprime h2 hres,horder⟩
  have valmod (v : Bool × Fin m) : val v % 3 = 2 := by
    dsimp [val]; split <;> first | apply hsmod | apply hmod
  let pick (v : Bool × Fin m) : ↥(S \ T) := ⟨val v,Finset.mem_sdiff.mpr ⟨(facts v).1,
    fun h => havoid v.2 (val v) h (valmod v) (facts v).2⟩⟩
  have inject : Function.Injective pick := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have eq : val (b,i) = val (c,j) := congrArg Subtype.val h
    have hexp : p i ^ (t i + 1) = p j ^ (t j + 1) := by
      rw [← (facts (b,i)).2,← (facts (c,j)).2,eq]
    have hij := hinj hexp
    subst j
    cases b <;> cases c
    · rfl
    · exact ((hne i) (show r i = s i from eq).symm).elim
    · exact ((hne i) (show s i = r i from eq)).elim
    · rfl
  simpa using Fintype.card_le_of_injective pick inject

theorem two_per_marked_level_avoiding {n p m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hp : p.Prime) (hp3 : p % 3 = 1)
    (t : Fin m → ℕ) (hinj : Function.Injective t)
    (hatt : ∀ i, p ^ (t i + 1) ∣ padicValNat 2 n)
    (hmark : ∀ i, ∃ r ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) p (t i)).primeFactors,
      r % 3 = 2 ∧ Odd (((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) p (t i)).factorization r)) :
    ∀ (T : Finset ℕ), (∀ i x, x ∈ T → x % 3 = 2 →
      orderOf (-2 : ZMod x) ≠ p ^ (t i + 1)) → 2 * m ≤ (S \ T).card := by
  apply two_per_distinct_marked_order_avoiding hn hS h3 ha (fun _ => p) t
    (fun _ => hp) (fun _ => hp3) _ hatt hmark
  intro i j h
  exact hinj (Nat.succ.inj (Nat.pow_right_injective hp.two_le h))


end Erdos1052HigherLayers


/-
# Five repeated odd primes when the odd binary exponent is divisible by 13^4

@Arokip's desk note #226317 supplies the two concrete seed primes 35153 and
2342003 and the alternative 2731 or 683. The new strengthening verifies odd
valuation in their respective exact levels, uses the two-per-marked-level
count from MarkedSeedLevels, and keeps the first-level alternative disjoint.
The level order theorem is @Denyven's PR #45717, credited in the dependency.
No uniform bound on the binary exponent is asserted.
-/

namespace Erdos1052HigherLayers

private theorem valuation_one_of_dvd_not_square {N r : ℕ} (hN : N ≠ 0)
    (hr : r.Prime) (hd : r ∣ N) (hsq : ¬ r^2 ∣ N) : N.factorization r = 1 := by
  have hpos := hr.factorization_pos_of_dvd hN hd
  have hlt : N.factorization r < 2 := by
    by_contra! h
    exact hsq ((hr.pow_dvd_iff_le_factorization hN).mpr h)
  omega

private theorem mark_13_2 : ∃ r ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 2).primeFactors,
    r % 3 = 2 ∧ Odd (((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 2).factorization r) := by
  have hN : (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 2 ≠ 0 := by
    have h := level_mod_three (by norm_num : Nat.Prime 13) (by decide) 2
    omega
  have hp : Nat.Prime 35153 := by norm_num
  have hd : 35153 ∣ (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 2 := by decide +kernel
  have hsq : ¬ 35153^2 ∣ (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 2 := by decide +kernel
  refine ⟨35153, Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩, by decide, ?_⟩
  rw [valuation_one_of_dvd_not_square hN hp hd hsq]
  decide

private theorem mark_13_3 : ∃ r ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 3).primeFactors,
    r % 3 = 2 ∧ Odd (((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 3).factorization r) := by
  have hN : (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 3 ≠ 0 := by
    have h := level_mod_three (by norm_num : Nat.Prime 13) (by decide) 3
    omega
  have hp : Nat.Prime 2342003 := by norm_num
  have hd : 2342003 ∣ (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 3 := by decide +kernel
  have hsq : ¬ 2342003^2 ∣ (fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 3 := by decide +kernel
  refine ⟨2342003, Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩, by decide, ?_⟩
  rw [valuation_one_of_dvd_not_square hN hp hd hsq]
  decide

/-- The first-level alternative from @Arokip's note #226317. -/
private theorem first_13_alternative {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 13 ∣ padicValNat 2 n) : 2731 ∈ S ∨ 683 ∈ S := by
  have ht : 2731 ∈ n.primeFactors := seed_mem hn ha (by norm_num) (by decide) hd
    (by norm_num)
  by_cases hts : 2731 ∈ S
  · exact Or.inl hts
  have hsimple := simple_factorization hn hS ht (by decide) hts
  have hsrc : 683 ∣ 1 + 2731 ^ n.factorization 2731 := by rw [hsimple]; norm_num
  have hdiv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2
      (by norm_num : Nat.Prime 683) (by decide))
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn ht hsrc)
  have hu := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 683),hdiv,hn.2.ne'⟩
  exact Or.inr (repeated_of_mod_three hn hS h3 ha hu (by decide) (by decide))

/-- The order of -2 modulo 683 cannot be a positive power of 13. -/
private theorem order_683_ne_13_power (j : ℕ) (hj : 0 < j) :
    orderOf (-2 : ZMod 683) ≠ 13^j := by
  have hpow : (-2 : ZMod 683)^682 = 1 := by decide +kernel
  have hd := orderOf_dvd_of_pow_eq_one hpow
  intro heq
  rw [heq] at hd
  have h13 : 13 ∣ 682 := (dvd_pow_self 13 (by omega : j ≠ 0)).trans hd
  norm_num at h13

/-- A concrete strengthening of the three-prime certificate in note #226317. -/
theorem five_repeated_of_13_pow_four {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 13^4 ∣ padicValNat 2 n) : 5 ≤ S.card := by
  classical
  let t : Fin 2 → ℕ := fun i => i.val + 2
  have hinj : Function.Injective t := by
    intro i j h
    apply Fin.ext
    dsimp [t] at h
    omega
  have hatt : ∀ i, 13^(t i+1) ∣ padicValNat 2 n := by
    intro i
    apply (pow_dvd_pow 13 ?_).trans hd
    have hi := i.isLt
    dsimp [t]
    omega
  have hmark : ∀ i, ∃ r ∈ ((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 (t i)).primeFactors,
      r % 3 = 2 ∧ Odd (((fun (p t : ℕ) => (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)) 13 (t i)).factorization r) := by
    intro i
    fin_cases i
    · exact mark_13_2
    · exact mark_13_3
  have hd1 : 13 ∣ padicValNat 2 n := (dvd_pow_self 13 (by decide : 4 ≠ 0)).trans hd
  obtain ⟨x, hx, hxalt⟩ : ∃ x ∈ S, x = 2731 ∨ x = 683 := by
    rcases first_13_alternative hn hS h3 ha hd1 with h | h
    · exact ⟨2731,h,Or.inl rfl⟩
    · exact ⟨683,h,Or.inr rfl⟩
  have hb := two_per_marked_level_avoiding hn hS h3 ha (by norm_num : Nat.Prime 13)
    (by decide) t hinj hatt hmark {x} (by
      intro i y hy hy3
      have hyx : y = x := Finset.mem_singleton.mp hy
      subst y
      rcases hxalt with rfl | rfl
      · norm_num at hy3
      · exact order_683_ne_13_power (t i+1) (by omega))
  have hs := Finset.card_sdiff_add_card_inter S {x}
  have hi : (S ∩ {x}).card = 1 := by simp [hx]
  rw [hi] at hs
  norm_num at hb
  omega

end Erdos1052HigherLayers
namespace Erdos1052HigherLayers

theorem thirteen_power_bound {n k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hcard : S.card ≤ 4) (hd : 13 ^ k ∣ padicValNat 2 n) : 13 ^ k ≤ 2197 := by
  have hk : k ≤ 3 := by
    by_contra! h
    have := five_repeated_of_13_pow_four hn hS h3 ha
      ((pow_dvd_pow 13 (by omega : 4 ≤ k)).trans hd)
    omega
  calc 13 ^ k ≤ 13 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
    _ = 2197 := by norm_num

theorem ninety_seven_power_zero {n k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hcard : S.card ≤ 3) (hd : 97 ^ k ∣ padicValNat 2 n) : k = 0 := by
  by_contra hk
  have := four_repeated_of_97 hn hS h3 ha ((dvd_pow_self 97 hk).trans hd)
  omega

end Erdos1052HigherLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    S.card ≤ 4 →
    ∀ p k : ℕ, p.Prime → p % 3 = 1 → p ≠ 13 → (S.card ≤ 3 → p ≠ 97) → p ^ k ∣ padicValNat 2 n → p ^ k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    5 ≤ S.card →
    ∀ p k : ℕ, p.Prime → p % 3 = 1 → p ^ k ∣ padicValNat 2 n → p ^ k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 2197 (max A B), ?_⟩
  intro n hn S hS hcard hnot h3 ha p k hp hp3 hd
  by_cases hlarge : 5 ≤ S.card
  · have h := hB n hn S hS hcard hnot h3 ha hlarge p k hp hp3 hd
    omega
  have hsmall : S.card ≤ 4 := by omega
  by_cases hp13 : p = 13
  · subst p
    have h := Erdos1052HigherLayers.thirteen_power_bound hn hS h3
      (Nat.odd_iff.mpr ha) hsmall hd
    omega
  by_cases h97 : p = 97 ∧ S.card ≤ 3
  · obtain ⟨rfl, hs3⟩ := h97
    have hk := Erdos1052HigherLayers.ninety_seven_power_zero hn hS h3
      (Nat.odd_iff.mpr ha) hs3 hd
    subst k
    norm_num
  have hother : S.card ≤ 3 → p ≠ 97 := fun hs3 heq => h97 ⟨heq, hs3⟩
  have h := hA n hn S hS hcard hnot h3 ha hsmall p k hp hp3 hp13 hother hd
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R2
