import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For a = 16t in the two-prime kernel, 65537 occurs exactly once in the binary
seed. Every other prime factor of the seed exceeds the range of the second
repeated prime, occurs simply in n, and is 1 modulo 96.

The order calculation and the residue-two cofactor obstruction adapt the
published sibling proof by @etgbrown (namespace S52H2). The divisor-support
argument and the shifted-prime obstruction are from @lettucrisp's sibling reduction (commit 50cab2be90ad).
The new residue-one sieve uses the gap below 2100 at the indices 3, 5, 7,
31, 41 and 83. The factors at indices 41 and 83 are from the Cunningham
Project, base 2+, exponents 656 and 1328. @rodolfoquint previously used
both factors on the 991/1783 branch. The computation of the valuation of
65537 uses the odd-exponent LTE argument also formalized by @Katsurado.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt

-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- If a prime `q` divides `2 ^ a + 1` with `a % 32 = 16`, then the order of `2` modulo `q`
is `32 * g` for an odd `g` dividing `a`, and `q` already divides the layer `2 ^ (16 * g) + 1`. -/
lemma layer_of_dvd {q a : ℕ} (hq : q.Prime) (ha : a % 32 = 16) (hd : q ∣ 2 ^ a + 1) :
    ∃ g : ℕ, Odd g ∧ g ∣ a ∧ 32 * g ∣ q - 1 ∧ q ∣ 2 ^ (16 * g) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have h1 : (2 : ZMod q) ^ a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
    push_cast at h
    linear_combination h
  have hne : (1 : ZMod q) ≠ -1 := by
    intro h
    apply h2ne
    linear_combination h
  obtain ⟨m, hm, hmo⟩ : ∃ m, a = 16 * m ∧ m % 2 = 1 := ⟨a / 16, by omega, by omega⟩
  have h2a : orderOf (2 : ZMod q) ∣ 32 * m := by
    apply orderOf_dvd_of_pow_eq_one
    have h : 32 * m = a * 2 := by omega
    rw [h, pow_mul, h1]
    norm_num
  have hna : ¬ orderOf (2 : ZMod q) ∣ a := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h1] at h'
    exact hne h'.symm
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at h2a
    have := Nat.eq_zero_of_zero_dvd h2a
    omega
  obtain ⟨k, t, ht, hkt⟩ := Nat.exists_eq_two_pow_mul_odd ho0
  have hc2t : Nat.Coprime 2 t :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun he => Nat.not_even_iff_odd.mpr ht (even_iff_two_dvd.mpr he))
  have hc2m : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => by omega)
  have hc32 : Nat.Coprime t 32 := by
    simpa only [show (32 : ℕ) = 2 ^ 5 by decide] using (hc2t.pow_left 5).symm
  have htm : t ∣ m := by
    have h : t ∣ 32 * m := (Dvd.intro_left _ hkt.symm).trans h2a
    exact hc32.dvd_of_dvd_mul_left h
  have hk5 : k ≤ 5 := by
    by_contra hk
    have h6 : 2 ^ 6 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    have h : 2 ^ k ∣ 32 * m := (Dvd.intro _ hkt.symm).trans h2a
    have h' : 2 ^ 6 ∣ 32 := ((hc2m.pow_left 6).dvd_of_dvd_mul_right (h6.trans h))
    omega
  have hk5' : 5 ≤ k := by
    by_contra hk
    have h4 : 2 ^ k ∣ 2 ^ 4 := pow_dvd_pow 2 (by omega)
    have h : 2 ^ k * t ∣ 2 ^ 4 * m := Nat.mul_dvd_mul h4 htm
    apply hna
    rw [hkt, hm]
    exact h
  have hk : k = 5 := le_antisymm hk5 hk5'
  subst hk
  have ho : orderOf (2 : ZMod q) = 32 * t := by rw [hkt]; norm_num
  have htpos : 0 < t := ht.pos
  refine ⟨t, ht, htm.trans (Dvd.intro_left 16 hm.symm), ?_, ?_⟩
  · rw [← ho]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  · have hx : ((2 : ZMod q) ^ (16 * t)) * ((2 : ZMod q) ^ (16 * t)) = 1 := by
      rw [← pow_add]
      have h : 16 * t + 16 * t = orderOf (2 : ZMod q) := by rw [ho]; ring
      rw [h]
      exact pow_orderOf_eq_one _
    rcases mul_self_eq_one_iff.mp hx with h | h
    · exfalso
      have h' := orderOf_dvd_of_pow_eq_one h
      rw [ho] at h'
      have := Nat.le_of_dvd (by omega) h'
      omega
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [h]
      ring
/-- If `a % 32 = 16` and an odd `d` divides `a`, then `2 ^ (16 * d) + 1` divides `2 ^ a + 1`. -/
lemma cyclotomic_dvd_of_odd_dvd {a d : ℕ} (hres : a % 32 = 16) (hd_odd : Odd d) (hd : d ∣ a) :
    2 ^ (16 * d) + 1 ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := ⟨a / 16, by omega⟩
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr he))
  have hcop16 : Nat.Coprime 16 d := by
    simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using hcop2.pow_left 4
  obtain ⟨m, hm⟩ := hcop16.mul_dvd_of_dvd_of_dvd h16 hd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hE | hO
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp hE
      have h32 : 32 ∣ a := ⟨d * l, by rw [hm, hl]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd h32
      omega
    · exact hO
  have hEq : (2 ^ (16 * d)) ^ m = 2 ^ a := by
    rw [← pow_mul, ← hm]
  have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 hm_odd
  rw [hEq, one_pow] at hs
  exact hs
/-- Every divisor of the seed congruent to 2 modulo 3 contains a repeated odd prime of that class. -/
lemma seed_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z) (hr : padicValNat 2 n % 32 = 16) (h5 : 5 ∣ n)
    {D : ℕ} (hd : D ∣ 2 ^ padicValNat 2 n + 1) (hm : D % 3 = 2) :
    ∃ p ∈ S, p ∣ D ∧ p % 3 = 2 := by
  obtain ⟨p, pr, pd, pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D hm
  have seed := pd.trans hd
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, mem⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hs h2
  obtain ⟨_, fromSeed, uniqueParent, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun h => (not_le.mpr hx) (hz x h)
  have five := (mem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have ne2 : p ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 (show padicValNat 2 n ≠ 0 by omega)
    omega
  have ne5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨k,hk⟩ : 4 ∣ padicValNat 2 n := ⟨padicValNat 2 n / 4, by omega⟩
    rw [hk, pow_mul] at seed
    have he : (2 ^ 4 : ℕ) ^ k % 5 = 1 := by
      rw [Nat.pow_mod]; simp
    omega
  refine ⟨p, ?_, pd, pm⟩
  by_contra outside
  exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
    p (fromSeed p pr ne2 outside seed) 5 five (by omega) (by decide))

/-- Outside the six forbidden index divisors, a small divisor of a binary
layer forces a divisor of that layer which is two modulo three and avoids
both the Fermat prime and the proposed divisor. Here q = 32 g k + 1. -/
private theorem layer_table :
    ∀ i : Fin 632, ∀ k : Fin (1263 / (2 * i.val + 1) + 1),
      let g := 2 * i.val + 1
      let q := 32 * g * k.val + 1
      let L := 2 ^ (16 * g) + 1
      let D := L / (65537 * q)
      2 ≤ q → q < 40422 → ¬ 3 ∣ g → ¬ 5 ∣ g → ¬ 7 ∣ g → ¬ 31 ∣ g →
        ¬ 41 ∣ g → ¬ 83 ∣ g → q ∣ L →
        65537 * q ∣ L ∧ D % 3 = 2 ∧ ¬ 65537 ∣ D ∧ ¬ q ∣ D := by
  decide +kernel

private theorem small_seed_obstruction {q a : ℕ} (hp : q.Prime) (hq : q < 40422)
    (ha : a % 32 = 16) (hd : q ∣ 2 ^ a + 1)
    (h3 : ¬ 3 ∣ a) (h5 : ¬ 5 ∣ a) (h7 : ¬ 7 ∣ a) (h31 : ¬ 31 ∣ a)
    (h41 : ¬ 41 ∣ a) (h83 : ¬ 83 ∣ a) :
    ∃ D : ℕ, D ∣ 2 ^ a + 1 ∧ D % 3 = 2 ∧ ¬ 65537 ∣ D ∧ ¬ q ∣ D := by
  obtain ⟨g, odd, ga, gq, qL⟩ := layer_of_dvd hp ha hd
  have liftLayer := cyclotomic_dvd_of_odd_dvd ha odd ga
  have gle := Nat.le_of_dvd (show 0 < q - 1 by have := hp.two_le; omega) gq
  obtain ⟨i, rfl⟩ := odd
  obtain ⟨k, hk⟩ := gq
  have expr : 32 * (2*i+1) * k + 1 = q := by have := hp.two_le; omega
  have bound : k * (2*i+1) ≤ 1263 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2*i+1) k] at expr
    omega
  have hklt : k < 1263 / (2*i+1) + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr bound)
  have tab := layer_table ⟨i, by omega⟩ ⟨k, hklt⟩
  dsimp only at tab
  rw [expr] at tab
  obtain ⟨fac, rest⟩ := tab hp.two_le hq
    (fun h => h3 (h.trans ga)) (fun h => h5 (h.trans ga)) (fun h => h7 (h.trans ga))
    (fun h => h31 (h.trans ga)) (fun h => h41 (h.trans ga)) (fun h => h83 (h.trans ga)) qL
  exact ⟨_, (Nat.div_dvd_of_dvd fac).trans liftLayer, rest⟩

private theorem prime_47402561 : Nat.Prime 47402561 := by
  apply lucas_primality 47402561 (11 : ZMod 47402561)
  · reduce_mod_char
  · intro r hr hd
    rw [show 47402561 - 1 = 2 ^ 6 * 5 * 41 * 3613 by norm_num] at hd
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with h | h | h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hv : (11 : ZMod 47402561) ^ ((47402561 - 1) / 2) = (47402560 : ZMod 47402561) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
      subst r
      have hv : (11 : ZMod 47402561) ^ ((47402561 - 1) / 5) = (39423176 : ZMod 47402561) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
      subst r
      have hv : (11 : ZMod 47402561) ^ ((47402561 - 1) / 41) = (46102999 : ZMod 47402561) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613)).mp h
      subst r
      have hv : (11 : ZMod 47402561) ^ ((47402561 - 1) / 3613) = (16055373 : ZMod 47402561) := by reduce_mod_char
      rw [hv]
      decide +kernel

private theorem prime_339430154689 : Nat.Prime 339430154689 := by
  apply lucas_primality 339430154689 (7 : ZMod 339430154689)
  · reduce_mod_char
  · intro r hr hd
    rw [show 339430154689 - 1 = 2 ^ 6 * 3 ^ 2 * 83 * 461 * 15401 by norm_num] at hd
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with h | h | h | h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hv : (7 : ZMod 339430154689) ^ ((339430154689 - 1) / 2) = (339430154688 : ZMod 339430154689) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hv : (7 : ZMod 339430154689) ^ ((339430154689 - 1) / 3) = (38411072879 : ZMod 339430154689) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 83)).mp h
      subst r
      have hv : (7 : ZMod 339430154689) ^ ((339430154689 - 1) / 83) = (260401567245 : ZMod 339430154689) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 461)).mp h
      subst r
      have hv : (7 : ZMod 339430154689) ^ ((339430154689 - 1) / 461) = (323676083815 : ZMod 339430154689) := by reduce_mod_char
      rw [hv]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 15401)).mp h
      subst r
      have hv : (7 : ZMod 339430154689) ^ ((339430154689 - 1) / 15401) = (197582225281 : ZMod 339430154689) := by reduce_mod_char
      rw [hv]
      decide +kernel


/-- Six odd divisors of a are impossible. A simple prime p of n supplies
every odd divisor of p+1. In the four shifted witnesses, p exceeds both
possible repeated bases. -/
theorem forbidden_indices {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 32 = 16)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpair : S = {65537, q}) (hq : q < 40422)
    (hgap : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) :
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 5 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧
    ¬ 31 ∣ padicValNat 2 n ∧ ¬ 41 ∣ padicValNat 2 n ∧ ¬ 83 ∣ padicValNat 2 n := by
  have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.seed_dvd hn (by omega)
  have fromLayer (d p : ℕ) (odd : Odd d) (hd : d ∣ padicValNat 2 n)
      (hit : p ∣ 2 ^ (16*d) + 1) : p ∣ n :=
    hit.trans ((cyclotomic_dvd_of_odd_dvd ha odd hd).trans seed)
  have small (p : ℕ) (prime : p.Prime) (lo : p < 2100)
      (out : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)) :
      ¬ p ∣ n := fun h => out (hgap p prime h lo)
  have shift (p r : ℕ) (pr : p.Prime) (hi : 65537 < p) (pn : p ∣ n)
      (cop : r.Coprime 2) (succ : r ∣ 1 + p) : r ∣ n := by
    have one : n.factorization p = 1 := by
      have pos := pr.factorization_pos_of_dvd hn.2.ne' pn
      by_contra ne
      have sq := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (show 2 ≤ n.factorization p by omega)
      have mem := (hs p).mpr ⟨pr, by omega, sq⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at mem
      omega
    have mem := Nat.mem_primeFactors.mpr ⟨pr, pn, hn.2.ne'⟩
    have comp := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) mem
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, one, pow_one] at comp
    exact cop.dvd_of_dvd_mul_left (succ.trans comp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    have pn := fromLayer 3 193 (by decide) hd (by decide +kernel)
    exact small 193 (by norm_num) (by decide) (by decide) pn
  · intro hd
    have pn := fromLayer 5 414721 (by decide) hd (by decide +kernel)
    have hit := shift 414721 11 (by norm_num) (by decide) pn (by decide) (by decide)
    exact small 11 (by norm_num) (by decide) (by decide) hit
  · intro hd
    have pn := fromLayer 7 449 (by decide) hd (by decide +kernel)
    exact small 449 (by norm_num) (by decide) (by decide) pn
  · intro hd
    have pn := fromLayer 31 251969 (by decide) hd (by decide +kernel)
    have hit := shift 251969 37 (by norm_num) (by decide) pn (by decide) (by decide)
    exact small 37 (by norm_num) (by decide) (by decide) hit
  · intro hd
    have pn := fromLayer 41 47402561 (by decide) hd (by decide +kernel)
    have hit := shift 47402561 17 prime_47402561 (by decide) pn (by decide) (by decide)
    exact small 17 (by norm_num) (by decide) (by decide) hit
  · intro hd
    have pn := fromLayer 83 339430154689 (by decide) hd (by decide +kernel)
    have hit := shift 339430154689 11 prime_339430154689 (by decide) pn (by decide) (by decide)
    exact small 11 (by norm_num) (by decide) (by decide) hit


/-- The binary seed contains no prime below 40422. In particular it never
contains the range-bounded second repeated prime of n. -/
theorem seed_gap {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpair : S = {65537, q}) (hq : q < 40422) (h5 : 5 ∣ n)
    (floor : ∀ z ∈ S, 128 ≤ z)
    (hgap : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) :
    (¬ q ∣ 2 ^ padicValNat 2 n + 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → 40422 ≤ p := by
  obtain ⟨n3,n5,n7,n31,n41,n83⟩ := forbidden_indices hn ha hs hpair hq hgap
  have support {D : ℕ} (hd : D ∣ 2 ^ padicValNat 2 n + 1) (hm : D % 3 = 2) :
      65537 ∣ D ∨ q ∣ D := by
    obtain ⟨p, mem, dp, _⟩ := seed_support hn hs floor ha h5 hd hm
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact Or.inl dp
    · exact Or.inr dp
  have qmem : q ∈ S := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have qp := ((hs q).mp qmem).1
  have absent : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hd
    obtain ⟨D, dL, neg, noF, noQ⟩ := small_seed_obstruction qp hq ha hd n3 n5 n7 n31 n41 n83
    exact noQ ((support dL neg).resolve_left noF)
  refine ⟨absent, ?_⟩
  intro p pp pd
  by_contra below
  obtain ⟨D, dL, neg, noF, _⟩ := small_seed_obstruction pp (by omega) ha pd n3 n5 n7 n31 n41 n83
  exact absent (((support dL neg).resolve_left noF).trans dL)

/-- The Fermat prime contributes one copy to the seed, by odd-exponent LTE. -/
private theorem fermat_valuation {a : ℕ} (ha : a % 32 = 16) (avoid : ¬ 65537 ∣ a / 16) :
    (2 ^ a + 1).factorization 65537 = 1 := by
  have hp : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨hp⟩
  have odd : Odd (a / 16) := ⟨a / 32, by omega⟩
  have hlte := padicValNat.pow_add_pow (p := 65537) (x := (2 : ℕ) ^ 16) (y := 1)
    (by decide : Odd 65537) (by decide) (by decide) odd
  rw [one_pow, show (2 : ℕ) ^ 16 + 1 = 65537 by decide, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd avoid, add_zero, ← pow_mul] at hlte
  rwa [Nat.factorization_def _ hp, ← show 16 * (a / 16) = a by omega]

/-- After removing 65537, the seed is a unitary divisor of n composed of
distinct simple primes, each 1 modulo 96 and outside the partner interval. -/
theorem seed_structure {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpair : S = {65537, q}) (hq : q < 40422) (h5 : 5 ∣ n) (floor : ∀ z ∈ S, 128 ≤ z)
    (hgap : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (pure : ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 16 → p ∣ 2 ^ padicValNat 2 n + 1 →
      p = 65537 ∨ p = q) (avoid : ¬ 65537 ∣ padicValNat 2 n / 16) :
    let a := padicValNat 2 n
    let B := 2 ^ a + 1
    let C := B / 65537
    ¬ q ∣ B ∧ Squarefree B ∧ (a/16).Coprime B ∧ B.factorization 65537 = 1 ∧
      C.Coprime (n / C) ∧ ∀ p : ℕ, p.Prime → p ∣ C →
        40422 ≤ p ∧ p % 96 = 1 ∧ n.factorization p = 1 := by
  let a := padicValNat 2 n
  let B := 2 ^ a + 1
  let C := B / 65537
  change ¬ q ∣ B ∧ Squarefree B ∧ (a/16).Coprime B ∧ B.factorization 65537 = 1 ∧
    C.Coprime (n / C) ∧ ∀ p : ℕ, p.Prime → p ∣ C →
      40422 ≤ p ∧ p % 96 = 1 ∧ n.factorization p = 1
  obtain ⟨absent, lower⟩ := seed_gap hn ha hs hpair hq h5 floor hgap
  have valF : B.factorization 65537 = 1 := fermat_valuation ha avoid
  have fp : Nat.Prime 65537 := by norm_num
  have bpos : B ≠ 0 := Nat.succ_ne_zero _
  have fB : 65537 ∣ B := by
    simpa only [pow_one] using (fp.pow_dvd_iff_le_factorization (k := 1) bpos).mpr valF.ge
  have Bn : B ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.seed_dvd hn (by omega)
  have fg : 65537 * C = B := Nat.mul_div_cancel' fB
  have CB : C ∣ B := Nat.div_dvd_of_dvd fB
  have Cn := CB.trans Bn
  have noF2 : ¬ 65537 ^ 2 ∣ B := by
    intro d
    have le := (fp.pow_dvd_iff_le_factorization bpos).mp d
    omega
  have noFC : ¬ 65537 ∣ C := by
    intro d
    apply noF2
    rw [pow_two, ← fg]
    exact Nat.mul_dvd_mul_left 65537 d
  have simple {p : ℕ} (pp : p.Prime) (pd : p ∣ B) (notF : p ≠ 65537) :
      n.factorization p = 1 := by
    have lo := lower p pp pd
    have pn := pd.trans Bn
    have pos := pp.factorization_pos_of_dvd hn.2.ne' pn
    by_contra ne
    have sq := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (show 2 ≤ n.factorization p by omega)
    have mem := (hs p).mpr ⟨pp, by omega, sq⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at mem
    omega
  have square : Squarefree B := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p pp sq => ?_
    by_cases eq : p = 65537
    · subst p
      exact noF2 (by simpa only [pow_two] using sq)
    · have pd : p ∣ B := (dvd_mul_right p p).trans sq
      have e := simple pp pd eq
      have d : p ^ 2 ∣ n := (by simpa only [pow_two] using sq : p ^ 2 ∣ B).trans Bn
      have le := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp d
      omega
  have cop : (a/16).Coprime B := by
    refine Nat.coprime_of_dvd fun p pp pt pb => ?_
    rcases pure p pp pt pb with rfl | rfl
    · exact avoid pt
    · exact absent pb
  have simpleC {p : ℕ} (pp : p.Prime) (pd : p ∣ C) : n.factorization p = 1 :=
    simple pp (pd.trans CB) (fun e => noFC (e ▸ pd))
  have unitary : C.Coprime (n / C) := by
    refine Nat.coprime_of_dvd fun p pp pd pm => ?_
    have sq := Nat.mul_dvd_mul pd pm
    rw [Nat.mul_div_cancel' Cn, ← pow_two] at sq
    have lo := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one := simpleC pp pd
    omega
  refine ⟨absent, square, cop, valF, unitary, ?_⟩
  intro p pp pd
  have pb := pd.trans CB
  have lo := lower p pp pb
  have pos3 : p % 3 ≠ 0 := by
    intro eq
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
      (Nat.dvd_of_mod_eq_zero eq)
    omega
  have neg3 : p % 3 ≠ 2 := by
    intro neg
    obtain ⟨z, mem, zp, _⟩ := seed_support hn hs floor ha h5 pb neg
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact noFC (zp.trans pd)
    · exact absent (zp.trans pb)
  obtain ⟨g, _, _, go, _⟩ := layer_of_dvd pp ha pb
  have ord : 32 ∣ p - 1 := (dvd_mul_right 32 g).trans go
  exact ⟨lo, by omega, simpleC pp pd⟩

/-- If the cofactor is prime, the odd part of the exponent is prime as well.
A proper nontrivial divisor of the index gives a proper nontrivial divisor
after canceling the common Fermat prime. -/
private theorem prime_index {a : ℕ} (ha : a % 32 = 16) (hl : 48 ≤ a)
    (hc : ((2 ^ a + 1) / 65537).Prime) : (a / 16).Prime := by
  let t := a / 16
  change t.Prime
  have tlo : 3 ≤ t := by dsimp [t]; omega
  have ta : 16 * t = a := by dsimp [t]; omega
  have t2 : ¬ 2 ∣ t := by dsimp [t]; omega
  by_contra np
  let d := t.minFac
  have dlt : d < t := (Nat.not_prime_iff_minFac_lt (by omega)).mp np
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have dt : d ∣ t := Nat.minFac_dvd t
  have dodd : Odd d := dp.odd_of_ne_two (fun h => t2 (h ▸ dt))
  have da : d ∣ a := dt.trans (ta ▸ dvd_mul_left t 16)
  let L := 2 ^ (16 * d) + 1
  let B := 2 ^ a + 1
  have LB : L ∣ B := cyclotomic_dvd_of_odd_dvd ha dodd da
  have FL : 65537 ∣ L := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 16 : ℕ) 1 dodd
    simpa only [one_pow, ← pow_mul, show (2 : ℕ)^16+1 = 65537 by decide] using h
  have FB := FL.trans LB
  have leftEq := Nat.mul_div_cancel' FL
  have rightEq := Nat.mul_div_cancel' FB
  have div : L / 65537 ∣ B / 65537 := Nat.div_dvd_div FL LB
  have p1 : (2 : ℕ)^16 < 2^(16*d) :=
    pow_lt_pow_right₀ (by decide) (by have := dp.two_le; omega)
  have p2 : (2 : ℕ)^(16*d) < 2^a :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have lo : 65537 < L := by dsimp [L]; norm_num1 at p1; omega
  have hi : L < B := by dsimp [L, B]; omega
  have choice := hc.eq_one_or_self_of_dvd _ div
  change L / 65537 = 1 ∨ L / 65537 = B / 65537 at choice
  omega

/-- A prime cofactor of the seed, at a prime odd index. -/
def H1 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let B := 2 ^ a + 1
    let C := B / 65537
    let S : Finset ℕ := {65537, q.val}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ B ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) →
    48 ≤ a → 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 32 = 16 → 2735 ≤ q.val → 128 ∣ n.factorization 65537 →
    (¬ q.val ∣ B ∧ Squarefree B ∧ (a/16).Coprime B ∧ B.factorization 65537 = 1 ∧
      C.Coprime (n / C) ∧ ∀ p : ℕ, p.Prime → p ∣ C →
        40422 ≤ p ∧ p % 96 = 1 ∧ n.factorization p = 1) →
    C.Prime → (a/16).Prime → a ≤ A

/-- A composite cofactor of the seed, squarefree and unitary in n. -/
def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let B := 2 ^ a + 1
    let C := B / 65537
    let S : Finset ℕ := {65537, q.val}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ B ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) →
    48 ≤ a → 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 32 = 16 → 2735 ≤ q.val → 128 ∣ n.factorization 65537 →
    (¬ q.val ∣ B ∧ Squarefree B ∧ (a/16).Coprime B ∧ B.factorization 65537 = 1 ∧
      C.Coprime (n / C) ∧ ∀ p : ℕ, p.Prime → p ∣ C →
        40422 ≤ p ∧ p % 96 = 1 ∧ n.factorization p = 1) →
    ¬ C.Prime → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro primeCase compositeCase q
  obtain ⟨A, first⟩ := primeCase q
  obtain ⟨D, second⟩ := compositeCase q
  refine ⟨max A D, ?_⟩
  intro n hn hsq S hs floor ratio _ d3 d5 d7 d19 allN _ _ d31 gap d223 d607 low thick _ ha
    _ qlo pair he pure avoid _
  subst S
  have facts := seed_structure hn ha hs rfl q.isLt d5 (fun z hz => (floor z hz).1) gap pure avoid
  by_cases prime : ((2 ^ padicValNat 2 n + 1) / 65537).Prime
  · exact (first n hn hsq hs floor ratio d3 d5 d7 d19 d31 d223 d607 allN gap low thick ha
      qlo he facts prime (prime_index ha low prime)).trans (le_max_left _ _)
  · exact (second n hn hsq hs floor ratio d3 d5 d7 d19 d31 d223 d607 allN gap low thick ha
      qlo he facts prime).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
