import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Finite reduction for the unitary-perfect core problem. In section 10,
@ubuwaits proved that the core 19²·181² is impossible using Lean lemmas and
finite Python computations. This independent Lean verification proves the
soundness of the search and its Mersenne tail bound and checks its finite cases. -/


/- The fixed square core 19²·181² in R2.H2. The three source and
multiplicity lemmas are taken from @adammcarter's accepted R1.H2.R1.H1.R1.
Small exponent witnesses are the trial-division paths in c19fixed/verify.py. -/

namespace Core19181

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

private theorem odd_product (T : Finset ℕ) (ho : ∀ p ∈ T, Odd p) :
    Odd (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp]
    exact (ho p (Finset.mem_insert_self p T)).mul
      (ih (fun q hq => ho q (Finset.mem_insert_of_mem hq)))


/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (19^2*181^2 : ℕ).primeFactors, (1+q^(19^2*181^2 : ℕ).factorization q)) = ((1+19^2)*(1+181^2) : ℕ) := by
  change (∏ q ∈ (19^2*181^2 : ℕ).primeFactors, (1+q^(19^2*181^2 : ℕ).factorization q)) =
    (1+19^2)*(1+181^2)
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have h19 : (19:ℕ)^2 ≠ 0 := by decide
  have h181 : (181:ℕ)^2 ≠ 0 := by decide
  have hs : (19^2*181^2 : ℕ).primeFactors = ({19,181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h19 h181, Nat.primeFactors_prime_pow (by decide) p19,
      Nat.primeFactors_prime_pow (by decide) p181, Finset.singleton_union]
  have hf : (19^2*181^2 : ℕ).factorization =
      Finsupp.single 19 2 + Finsupp.single 181 2 := by
    rw [Nat.factorization_mul h19 h181,p19.factorization_pow,p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19:ℕ)≠181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19:ℕ) ≠ 181), if_neg (by decide : (181:ℕ) ≠ 19), add_zero,zero_add]


private theorem core_support (p : ℕ) (hp : p.Prime) (hd : p ∣ (19^2*181^2 : ℕ)) : p ∈ ({19,181} : Finset ℕ) := by
  rcases hp.dvd_mul.mp hd with hh | hh
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hh)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hh))))

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2^a+1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4*(a/4)+2 by omega, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow] <;> decide

/- The two core components force 16381 and then 8191. They and their
successors consume sixteen powers of two, independently of the seed exponent. -/
theorem min_exponent {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) : 15 ≤ a := by
  obtain ⟨shift, _, _, _, _, _, seed, _⟩ := facts hp core_support E
  have h16 := seed 16381 (by norm_num) (by decide) (by decide) (by decide)
  have h8 := shift 8191 (by norm_num) (by decide) (by decide) 16381 h16 (by decide)
  have hF : ({8191,16381} : Finset ℕ) ⊆ S := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact h8
    · exact h16
  have hd : (∏ p ∈ ({8191,16381} : Finset ℕ), (p+1)) ∣ ∏ p ∈ S, (p+1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hF
  have h16pow : 2^16 ∣ ((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ ({8191,16381} : Finset ℕ), (p+1)) := by decide
  have hi := (h16pow.trans (mul_dvd_mul_left ((1+19^2)*(1+181^2) : ℕ) hd)).mul_left (2^a+1)
  have he : (2^16 : ℕ) ∣ 2^(a+1)*((19^2*181^2 : ℕ)*∏ p ∈ S,p) := by
    rw [← Nat.mul_assoc, ← E, Nat.mul_assoc]
    exact hi
  have hodd := (show Odd (19^2*181^2 : ℕ) from Nat.odd_iff.mpr (by decide)).mul
    (odd_product S (fun p h => (hp p h).1.odd_of_ne_two (hp p h).2))
  have hpow : 2^16 ∣ (2:ℕ)^(a+1) :=
    (hodd.coprime_two_left.pow_left 16).dvd_of_dvd_mul_right he
  have hsize := Nat.le_of_dvd (Nat.two_pow_pos _) hpow
  by_contra! ha
  have hu : (2:ℕ)^(a+1) ≤ 32768 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a+1 ≤ 15 by omega)
  have hbad : (65536 : ℕ) ≤ 32768 := hsize.trans hu
  omega

-- The Lucas certificate for the a=58 witness is @adammcarter’s prime_107367629
-- from R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1. Its modular inequality helper
-- is from R1.H2.R1.H1.R1.
private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

set_option maxHeartbeats 4000000 in
private theorem prime_107367629 : Nat.Prime 107367629 := by
  refine lucas_primality 107367629 (3 : ZMod 107367629) ?_ (fun q hq hd => ?_)
  · rw [show 107367629 - 1 = 107367628 from by norm_num]
    reduce_mod_char
  · have e : 107367629 - 1 = [2 ^ 2, 29 ^ 1, 113 ^ 1, 8191 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 2 = 53683814 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 53683814 = ((107367628 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 29 = 3702332 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 3702332 = ((105270605 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 113 = 950156 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 950156 = ((85379517 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 8191 = 13108 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 13108 = ((97781882 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
/- All the small exponents in the 2 modulo 4 branch are excluded from the
actual balance. The remaining search may use a single binary prefactor. -/
theorem large_exponent {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) (ha : a%4 = 2) : 64 ≤ a := by
  have hlow := min_exponent hp E
  obtain ⟨shift, seed, uniq, noShift, _, _, _, _⟩ := facts hp core_support E
  have hf := seed_five ha
  have h5 := seed 5 (by decide) (by decide) (by decide) hf
  have fromSeed (p : ℕ) (hpr : p.Prime) (h2 : p ≠ 2) (hout : p ∉ ({19,181} : Finset ℕ))
      (hd : p ∣ 2^a+1) : p ∈ S := seed p hpr h2 hout hd
  have bad5 (p : ℕ) (h : p ∈ S) (hd : 5 ∣ p+1) : False :=
    noShift 5 (by decide) (by decide) (by decide) hf p h hd
  have bad3 (p : ℕ) (h : p ∈ S) (hn : p ≠ 5) (hd : 3 ∣ p+1) : False :=
    hn (uniq 3 (by decide) (by decide) (by decide) p h 5 h5 hd (by decide))
  by_contra! hlt
  have hcases : a = 18 ∨ a = 22 ∨ a = 26 ∨ a = 30 ∨ a = 34 ∨ a = 38 ∨
      a = 42 ∨ a = 46 ∨ a = 50 ∨ a = 54 ∨ a = 58 ∨ a = 62 := by omega
  rcases hcases with ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha'
  · have h := fromSeed 109 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 397 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    have h := shift 199 (by decide) (by decide) (by decide) 397 h (by decide)
    exact bad5 199 h (by decide)
  · have h := fromSeed 53 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 53 h (by decide) (by decide)
  · have h := fromSeed 41 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 137 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 137 h (by decide) (by decide)
  · have h := fromSeed 229 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 229 h (by decide)
  · have h := fromSeed 29 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 29 h (by decide) (by decide)
  · have h := fromSeed 1013 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 1013 h (by decide) (by decide)
  · have h := fromSeed 41 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 109 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 107367629 prime_107367629 (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 107367629 h (by decide) (by decide)
  · have h := fromSeed 8681 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 8681 h (by decide) (by decide)

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/- Direct interface for the R2.H2 arithmetic test. -/
theorem test_bound {a : ℕ} {S : Finset ℕ} (ha : a%4 = 2)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(19^2*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(19^2*181^2 : ℕ)).primeFactors, (1+q^(2^a*(19^2*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(19^2*181^2 : ℕ))) * ∏ p ∈ S,p) : 64 ≤ a := by
  have ha0 : 0 < a := by omega
  have h2 : 2 ∣ 2^a*(19^2*181^2 : ℕ) := (dvd_pow_self 2 ha0.ne').mul_right (19^2*181^2 : ℕ)
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  rw [sigma_power_two_times ha0 (Nat.odd_iff.mpr (by decide)) (by decide), core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  apply large_exponent hps _ ha
  change (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S,p)
  rw [pow_succ (2:ℕ) a]
  calc (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S, p) := E
    _ = _ := by ac_rfl

/- An actual unitary perfect number with this odd powerful core and residue
of its two-adic exponent lies in the large-exponent range. -/
theorem unitary_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (19^2*181^2 : ℕ)) (ha : padicValNat 2 n % 4 = 2) :
    64 ≤ padicValNat 2 n := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  rw [Nat.factorization_def n Nat.prime_two] at hp E
  exact test_bound ha hp E

-- Rational normalization already used in the fixed-core mass calculation.
private theorem balance_ratio {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : ((2^a+1)*U) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (1 + 1/(2 : ℚ)^a) * ((U : ℚ)/c) * (∏ p ∈ S, (1+1/(p : ℚ))) = 2 := by
  have h : ((2 : ℚ)^a+1)*(U : ℚ)*(∏ p ∈ S, (1+(p : ℚ))) =
      2*((2 : ℚ)^a*(c : ℚ))*(∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hp : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hq : (∏ p ∈ S, (1+1/(p : ℚ))) =
      (∏ p ∈ S, (1+(p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp [hn] <;> ring
  rw [hq]
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha : (2 : ℚ)^a ≠ 0 := by positivity
  field_simp [hp.ne',hn,ha] <;> linear_combination h

/- Residual consumers of a simple prime are unique. This supplies the
graph hypothesis of the reflection lemma for any state. -/
theorem node_unique {a : ℕ} {S F : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) :
    ∀ r ∈ S \ F, ∀ p ∈ S \ F, ∀ q ∈ S \ F, r ∣ p+1 → r ∣ q+1 → p=q := by
  obtain ⟨_,_,hu,_,_,_,_,_⟩ := facts hp core_support E
  intro r hr p hm q hn
  have hrS := (Finset.mem_sdiff.mp hr).1
  exact hu r (hp r hrS).1 (hp r hrS).2 (hout r hrS) p (Finset.mem_sdiff.mp hm).1 q (Finset.mem_sdiff.mp hn).1

/- The factor W consumed by an arbitrary state has an upper bound that
depends on its finite known set F and the common cutoff 64, uniformly in a. -/
theorem node_index {a : ℕ} {S F : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) (ha : 64 ≤ a) (hf : F ⊆ S) :
    (2:ℚ) ≤ ((1+1/(2:ℚ)^64) * ((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) * ∏ p ∈ F, (1+1/(p:ℚ))) *
      ∏ p ∈ S \ F, (1+1/(p:ℚ)) := by
  have hbody : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (1+p)) =
      2*(2^a*(19^2*181^2 : ℕ))*(∏ p ∈ S,p) := by
    have hprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
      Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
    rw [hprod]
    calc (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S,p) := E
      _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl
  have hbal := balance_ratio (by decide : (19^2*181^2 : ℕ) ≠ 0) (fun p h => (hp p h).1.pos) hbody
  have hsmall := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^64)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have hpref : (1+1/(2:ℚ)^a)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) ≤ (1+1/(2:ℚ)^64)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hsmall) (by positivity)
  have hprod : (0:ℚ) ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
  have hh := hbal.symm.le.trans (mul_le_mul_of_nonneg_right hpref hprod)
  rw [← Finset.prod_sdiff hf] at hh
  exact hh.trans_eq (by ac_rfl)

end Core19181


/- Sound one-node inference rules for the fixed-core search. The path
lemmas are @adammcarter's Graham estimates used in R2.H2.R1 and
R1.H2.R1.H1.R1. The mass inequality is the elementary finite-product
bound from the fixed-core mass calculation. -/

namespace Core19181Reflection

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
theorem reject_node {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    {W M : ℚ} (hW : 0 ≤ W) (hbal : 2 ≤ W * ∏ p ∈ R, (1+1/(p:ℚ)))
    (hcost : (∑ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ M) (hM : M < 1)
    (checked : W < 2*(1-M)) : False := by
  have hmass (q : ℕ) (hq : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) : 0 ≤ (fun q : ℕ => 2 / ((q:ℚ)-1)) q := by
    have hh : (1:ℚ) < q := by exact_mod_cast (hp q (Finset.mem_filter.mp hq).1).1.one_lt
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)
  have hnprod : 0 ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hmass q hq])
  have hprod : (∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q))*(1-M) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost 1) hnprod).trans
      (product_times_gap ((fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) (fun q : ℕ => 2 / ((q:ℚ)-1)) hmass)
  have htwo := hbal.trans (mul_le_mul_of_nonneg_left (root_product hp uniq) hW)
  have h2 := mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hM.le)
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h2.trans (by simpa using mul_le_mul_of_nonneg_left hprod hW))) checked

end Core19181Reflection


/- Odd-factor capacity in the fixed-core branch 19²·181².
The cancellation of the powers of two uses the prime-to-two part of a
successor as in @ubuwaits's accepted R2.H2.R3. The product bound below
tracks the remaining copies of all donors simultaneously. -/

namespace Core19181Capacity




/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd

/- The update can also be expressed by exact natural division. -/
theorem take_root_div {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) ((D / (fun q : ℕ => ordCompl[2] (q+1)) q)*q) := by
  have hd := root_dvd hcap hR hq hroot
  exact take_root hcap hq (Nat.mul_div_cancel' hd).symm

/- Assign each of these roots to donor p. The cardinality cannot exceed
the donor's available multiplicity, even if a root actually uses p twice. -/
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))

private theorem residual_odd_divisor (R : Finset ℕ) :
    (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ ∏ q ∈ R, (q+1) :=
  Finset.prod_dvd_prod_of_dvd (s := R) (fun q : ℕ => ordCompl[2] (q+1)) (fun q => q+1) (fun q _ => Nat.ordCompl_dvd (q+1) 2)

private theorem residual_odd_coprime (R : Finset ℕ) :
    (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime 2 :=
  Nat.coprime_prod_left_iff.mpr (fun q _ =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0))).symm)

/- A donor outside the residual set cannot be replenished by any residual
prime. This bound applies to all its users, including non-roots. -/
theorem charge_card_external {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hout : p ∉ R)
    (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R) (hcharge : ∀ q ∈ T, p ∣ q+1) :
    T.card ≤ D.factorization p := by
  have hp2' : ¬ 2 ∣ p := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1))
      (fun q hq => Nat.dvd_ordCompl_of_dvd_not_dvd (hcharge q hq) hp2')
  have hcop : p.Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp (hR r hr)).mp h
    apply hout
    rwa [he]
  exact (hp.pow_dvd_iff_le_factorization hD).mp <|
    (Nat.Coprime.pow_left T.card hcop).dvd_of_dvd_mul_right
      ((hd.trans (Finset.prod_dvd_prod_of_subset T R (fun q : ℕ => ordCompl[2] (q+1)) hT)).trans hcap)

/- This weaker initial bound needs no congruence assumption on a. -/
theorem capacity_of_balance {a K K' : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*K'*(∏ p ∈ S, (p+1)) = 2^(a+1)*K*(∏ p ∈ S, p)) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) S K := by
  have hd : (∏ q ∈ S, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ 2^(a+1)*(K*(∏ p ∈ S, p)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (residual_odd_divisor S).mul_left _
  exact ((residual_odd_coprime S).pow_right (a+1)).dvd_of_dvd_mul_left hd

/- In this form the known abundance at a search node is 2^B/(5D). -/

/- Cancel the known simple primes to initialise the exact state. -/
theorem initial_exact_of_known {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S) : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a 19 (19^2*181) (S \ ({3,5,8191,16381} : Finset ℕ)) := by
  let R := S \ ({3,5,8191,16381} : Finset ℕ)
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
    ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*(∏ p ∈ ({3,5,8191,16381} : Finset ℕ), (p+1))) =
    2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*(∏ p ∈ ({3,5,8191,16381} : Finset ℕ), p)) at E
  rw [show (∏ p ∈ ({3,5,8191,16381} : Finset ℕ), (p+1)) = 3220832256 by decide,
      show (∏ p ∈ ({3,5,8191,16381} : Finset ℕ), p) = 2012651565 by decide] at E
  change (2^a+1)*2^19*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*(19^2*181)*(∏ p ∈ R, p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 72857986653)
  calc
    _ = (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*3220832256) := by ring
    _ = 2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*2012651565) := E
    _ = _ := by ring

theorem capacity_of_exact {a B D : ℕ} {R : Finset ℕ}
    (E : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a B D R) (h5 : 5 ∣ 2^a+1) : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D := by
  obtain ⟨k,hk⟩ := h5
  change (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p) at E
  rw [hk] at E
  have eq : (k*2^B)*(∏ p ∈ R, (p+1)) = 2^(a+1)*(D*(∏ p ∈ R, p)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = 5*k*2^B*(∏ p ∈ R, (p+1)) := by ac_rfl
         _ = _ := E.trans (by ac_rfl)
  have hd : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ 2^(a+1)*(D*(∏ p ∈ R, p)) := by
    rw [← eq]
    exact (residual_odd_divisor R).mul_left _
  exact ((residual_odd_coprime R).pow_right (a+1)).dvd_of_dvd_mul_left hd

theorem initial_of_known {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S) (h5 : 5 ∣ 2^a+1) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181) :=
  capacity_of_exact (initial_exact_of_known E hf) h5

/- Debit exactly t, credit q and add b to the binary exponent. -/
theorem take_exact {a B D q t D' b : ℕ} {R : Finset ℕ}
    (E : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a B D R) (hq : q ∈ R) (ht : 0 < t)
    (hform : q+1 = 2^b*t) (hsplit : D=t*D') :
    (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a (B+b) (D'*q) (R.erase q) := by
  change (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p) at E
  change (2^a+1)*2^(B+b)*(∏ p ∈ R.erase q, (p+1)) =
    5*2^(a+1)*(D'*q)*(∏ p ∈ R.erase q, p)
  rw [← Finset.mul_prod_erase R (fun p => p+1) hq,
      ← Finset.mul_prod_erase R (fun p : ℕ => p) hq, hsplit, hform] at E
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [pow_add (2:ℕ) B b]
  calc
    _ = (2^a+1)*2^B*((2^b*t)*(∏ r ∈ R.erase q, (r+1))) := by ac_rfl
    _ = 5*2^(a+1)*(t*D')*(q*∏ r ∈ R.erase q, r) := E
    _ = _ := by ac_rfl

/- The initial four known simple primes and both invariants follow
directly from the original perfect-number balance. -/
theorem initial {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (ha : a%4=2)
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p)) :
    ({3,5,8191,16381} : Finset ℕ) ⊆ S ∧ (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181) ∧
    (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a 19 (19^2*181) (S \ ({3,5,8191,16381} : Finset ℕ)) := by
  have h5seed : 5 ∣ 2^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 5).mp
    push_cast
    rw [show a = 4*(a/4)+2 by omega, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide,
      one_pow] <;> decide
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬ q ∣ (19^2*181^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have step (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (19^2*181^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h5 := force 5 (by decide) (by decide) (by decide) ((h5seed.mul_right _).mul_right _)
  have h3 := step 5 3 h5 (by decide) (by decide) (by decide) (by decide)
  have h16 := force 16381 (by norm_num) (by decide) (by decide)
    (((show 16381 ∣ (1+19^2)*(1+181^2) by decide).mul_left (2^a+1)).mul_right _)
  have h8 := step 16381 8191 h16 (by norm_num) (by decide) (by decide) (by decide)
  have hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h8
    · exact h16
  exact ⟨hf, initial_of_known E hf h5seed, initial_exact_of_known E hf⟩

/- If the simple prime 3 has already been removed and is absent from the
donors, all remaining primes are 1 modulo 3. -/
theorem residue_three {R : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (h3R : 3 ∉ R) (h3D : ¬3∣D) :
    ∀ q ∈ R, q%3=1 := by
  have no3 (q : ℕ) (hq : q ∈ R) : ¬3∣q := by
    intro hd
    apply h3R
    rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq)).mp hd]
  have h3prod : ¬3 ∣ (∏ r ∈ R, r) := by
    intro h
    obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact no3 r hr hd
  intro q hq
  have h0 := no3 q hq
  have h1 : ¬3∣q+1 := by
    intro hd
    have hi : 3 ∣ (fun q : ℕ => ordCompl[2] (q+1)) q := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide : ¬2∣3)
    exact (Nat.prime_three.dvd_mul.mp
      ((hi.trans (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (q+1)) hq)).trans hcap)).elim h3D h3prod
  omega

/- The entire initial residue set satisfies the arithmetic screens used to
enumerate trial candidates; this predicate survives every deletion. -/
theorem initial_screen {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hn19 : 19 ∉ S) (hn181 : 181 ∉ S)
    (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181)) :
    ∀ q ∈ S \ ({3,5,8191,16381} : Finset ℕ),
      7 ≤ q ∧ q%3=1 ∧ q≠19 ∧ q≠181 ∧ q≠8191 ∧ q≠16381 := by
  have h3R : 3 ∉ S \ ({3,5,8191,16381} : Finset ℕ) := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have hres := residue_three hcap (fun r hr => (hp r (Finset.mem_sdiff.mp hr).1).1) h3R (by decide)
  intro q hq
  obtain ⟨hS, hout⟩ := Finset.mem_sdiff.mp hq
  have hpr := (hp q hS).1
  have hmod := hres q hq
  have h2 := (hp q hS).2
  have hsmall : 7 ≤ q := by
    have hge := hpr.two_le
    obtain ⟨j,hj⟩ := hpr.odd_of_ne_two h2
    omega
  refine ⟨hsmall,hmod,fun h => hn19 (h ▸ hS),fun h => hn181 (h ▸ hS),?_,?_⟩
  · rintro rfl
    exact hout (by decide)
  · rintro rfl
    exact hout (by decide)

end Core19181Capacity


/- Additive mass of pure roots in a fixed-core certificate node. The sum is
over distinct roots, and includes the endpoint `H` in the finite scan. -/

namespace Core19181MersenneTail

private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/- `E` enumerates a superset of the pure roots in the closed interval
`[N,H]`. Extra candidates, for instance pseudoprimes, may only increase
the mass if they are at least two. -/
theorem mersenne_interval_tail_of_cutoff (R E : Finset ℕ) {N H x : ℕ}
    (hx : 2 < x) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E)
    (cutoff : ∀ q ∈ R, H < q → x ≤ q + 1) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((x : ℚ) - 2) := by
  have hsub : R.filter (fun q => q ≤ H) ⊆ E := by
    intro q hq
    obtain ⟨hr, hhi⟩ := Finset.mem_filter.mp hq
    exact cover q hr (hN q hr) hhi
  have hsmall : ∑ q ∈ R.filter (fun q => q ≤ H), 2 / ((q : ℚ) - 1) ≤
      ∑ q ∈ E, 2 / ((q : ℚ) - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hE q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hlarge := mersenne_tail (R.filter (fun q => ¬q ≤ H)) hx
    (fun q hq => cutoff q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    (fun q hq => hp q (Finset.mem_filter.mp hq).1)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun q => q ≤ H)
    (fun q => 2 / ((q : ℚ) - 1))]
  exact add_le_add hsmall hlarge

/- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
Only the lower bracket `2^j ≤ H+1` is needed for an upper bound. -/
theorem mersenne_interval_tail (R E : Finset ℕ) {N H j : ℕ}
    (hj : 1 ≤ j) (hprev : 2 ^ j ≤ H + 1) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((2 : ℚ) ^ (j + 1) - 2) := by
  have hx : 2 < 2 ^ (j + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcut : ∀ q ∈ R, H < q → 2 ^ (j + 1) ≤ q + 1 := by
    intro q hq hH
    obtain ⟨b, hb⟩ := hp q hq
    have hjb : j < b := by
      by_contra h
      have : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hb]
    exact Nat.pow_le_pow_right (by norm_num) hjb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mersenne_interval_tail_of_cutoff R E hx hN hp hE cover hcut

end Core19181MersenneTail


/- The least deficiency margin among all 3,215 terminal certificates in
    the 6,429-state verification for the odd powerful core 19²·181².
    The five donor costs correspond to 155383, 24293339263, 8521164783583,
    15196015294717, and 2568441981419527. There are no unused core factors.
    This is the arithmetic statement for a single leaf of the complete tree. -/
namespace Core19181Certificate

theorem tightest_leaf_arithmetic :
    let A : ℚ := ((12554203470773361527671578846415332832204710888928069025792 : ℚ) / 6277101735386685184166808770307733517933273114551669770065)
    let M : ℚ := ((2 : ℚ) / 144115188075855871) +
      (2 / (5338919226834943 - 1 : ℚ)) +
      (2 / (30198175477621831 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ))
    0 ≤ M ∧ M < 1 ∧ (4 : ℚ) / 10^16 < 2 - A * (1 + 1/(2 : ℚ)^64) / (1 - M) := by
  norm_num

end Core19181Certificate

/- The odd and four-divisible exponents for the fixed core 19²·181².
@ubuwaits proved both cases in section 10 of Erdős1052-core-bounds.txt.
The thirty-two small-prime masks below give an independent certificate. This
block follows the square-core, reflection, capacity and Mersenne-tail helpers. -/

namespace Core19181
namespace OtherResidues

-- Prime extraction from @adammcarter's accepted R1.H2.R1.H1.R1.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem masks : ∀ X ∈ ({7,13,31,37,61} : Finset ℕ).powerset,
    let donors : Finset ℕ := {19,181} ∪ X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q+1)
    let floorFor (d : ℕ) : ℕ :=
      if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487
    let cap (d : ℕ) : ℕ := if d=19 ∨ d=181 then 2 else 1
    let cost : ℚ := 2/126 + 4/1022 +
      ∑ d ∈ donors, (cap d : ℚ) * (2 / ((floorFor d : ℚ)-1))
    let weight : ℚ := (1+1/(2:ℚ)^15) * ((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) * (102/101) *
      ∏ p ∈ ({3,8191,16381} : Finset ℕ) ∪ X, (1+1/(p:ℚ))
    0 ≤ weight ∧ cost < 1 ∧ weight < 2*(1-cost) := by
  decide +kernel

private theorem donor_data : ∀ d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ),
    let bound : ℕ := if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487
    d.Prime ∧ 1 < bound ∧ bound ≤ 1447 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem screen : ∀ q : Fin 1447, 62 ≤ q.val → q.val % 3 = 1 → q.val.Prime →
    ∀ d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ), d ∣ q.val+1 →
      (if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487 : ℕ) ≤ q.val := by
  intro u hlo hmod hp d hd hdiv
  let q := u.val
  change 62 ≤ q at hlo
  change q % 3 = 1 at hmod
  change Nat.Prime q at hp
  change d ∣ q+1 at hdiv
  have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h121 : q ≠ 121 := fun h => (by decide : ¬Nat.Prime 121) (h ▸ hp)
  have h361 : q ≠ 361 := fun h => (by decide : ¬Nat.Prime 361) (h ▸ hp)
  obtain ⟨k,hk⟩ := hdiv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;>
    norm_num <;> change _ ≤ q <;> omega

private theorem min_donor {q d : ℕ} (hq : 62 ≤ q) (hr : q%3=1) (hp : q.Prime)
    (hd : d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ)) (div : d ∣ q+1) :
    (if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487 : ℕ) ≤ q := by
  by_cases h : q < 1447
  · exact screen ⟨q,h⟩ hq hr hp d hd div
  · exact (donor_data d hd).2.2.trans (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem small_periods : ∀ p : Fin 101, p.val.Prime → p.val%3=2 → p.val≠2 →
    p.val≠17 → ∃ i : Fin 50, Odd i.val ∧ (16^(i.val):ℕ)%p.val=1 := by decide +kernel

private theorem seed_large {a p : ℕ} (ha : 4 ∣ a) (hp : p.Prime) (hr : p%3 = 2)
    (hp2 : p≠2) (hp17 : p≠17) (hd : p ∣ 2^a+1) : 101 ≤ p := by
  by_contra! hlt
  obtain ⟨i,hi,hper⟩ := small_periods ⟨p,hlt⟩ hp hr hp2 hp17
  rcases ha with ⟨m,rfl⟩
  rw [pow_mul] at hd
  change p ∣ 16^m+1 at hd
  have hneg := (ZMod.natCast_eq_zero_iff (16^m+1) p).mpr hd
  push_cast at hneg
  have hpow : (16:ZMod p)^m = -1 := eq_neg_of_add_eq_zero_left hneg
  have hper' : (16:ZMod p)^i.val = 1 := by
    have h := congrArg (fun t : ℕ => (t:ZMod p)) hper
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have heq : (1 : ZMod p) = -1 := calc
    _ = ((16:ZMod p)^i.val)^m := by rw [hper',one_pow]
    _ = ((16:ZMod p)^m)^i.val := by rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val m]
    _ = -1 := by rw [hpow,hi.neg_one_pow]
  have hzero : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination heq
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))

/-- After discarding either nothing or the single simple prime supplied by the
dyadic seed, 3 and the seed prime cannot divide any remaining successor. -/
private theorem remove_seed {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) (ha : Odd a ∨ 4 ∣ a) :
    ∃ I : Finset ℕ, I ⊆ S ∧ 3 ∈ S ∧ (∏ p ∈ I, (1+1/(p:ℚ))) ≤ 102/101 ∧
      (∀ p ∈ I, ∀ q ∈ S, ¬ p ∣ q+1) ∧ (∀ q ∈ S, q ∉ I → ¬ 3 ∣ q+1) := by
  obtain ⟨shift, seed, uniq, ex, _, square, _, _⟩ := Core19181.facts hp Core19181.core_support E
  rcases ha with ho | hf
  · have h3 : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n:=a) ho
    refine ⟨∅,Finset.empty_subset _,seed 3 (by decide) (by decide) (by decide) h3,by norm_num,by simp,?_⟩
    exact fun q hq _ => ex 3 (by decide) (by decide) (by decide) h3 q hq
  · have even := (by decide : 2 ∣ 4).trans hf
    have hm : (2^a+1)%3=2 := by
      obtain ⟨k,hk⟩ := even
      rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨p,hpr,hd,hres⟩ := exists_prime_mod3 _ hm
    have hpa : 0 < a := by have := Core19181.min_exponent hp E; omega
    have hnp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2^a := dvd_pow_self 2 hpa.ne'
      omega
    have hout : p ∉ ({19,181} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl) <;> norm_num at hres
    have hmem := seed p hpr hnp2 hout hd
    have h17 : p ≠ 17 := by
      rintro rfl
      exact square 3 (by decide) (by decide) (by decide) 17 hmem (by decide)
    have h101 := seed_large hf hpr hres hnp2 h17 hd
    have h3 : 3 ∣ p+1 := by omega
    refine ⟨{p},Finset.singleton_subset_iff.mpr hmem,
      shift 3 (by decide) (by decide) (by decide) p hmem h3,?_,?_,?_⟩
    · have hx : (101:ℚ) ≤ p := by exact_mod_cast h101
      have hz := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<101) hx
      simp only [Finset.prod_singleton]
      linarith
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact ex p hpr hnp2 hout hd
    · intro q hq hn hq3
      exact hn (Finset.mem_singleton.mpr (uniq 3 (by decide) (by decide) (by decide) q hq p hmem hq3 h3))

private theorem pure_sum (T : Finset ℕ) (hmin : ∀ q ∈ T, 62 ≤ q)
    (hp : ∀ q ∈ T, q.Prime) (hform : ∀ q ∈ T, ∃ b : ℕ, q+1=2^b) :
    (∑ q ∈ T, (2/((q:ℚ)-1))) ≤ 2/126 + 4/1022 := by
  have h := Core19181MersenneTail.mersenne_interval_tail T {127} (N:=62) (H:=1022) (j:=9)
    (by decide) (by decide) hmin hform (by decide) (by
      intro q hq hlo hhi
      obtain ⟨b,hb⟩ := hform q hq
      have h10 : b < 10 := by
        by_contra! hn
        have hpow : 1024 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < 2) hn
        omega
      have hqpr := hp q hq
      have heq : q=2^b-1 := by omega
      rw [heq] at hlo hhi hqpr ⊢
      exact (by decide +kernel : ∀ i : Fin 10, 62 ≤ 2^i.val-1 → 2^i.val-1 ≤ 1022 →
        (2^i.val-1).Prime → 2^i.val-1 ∈ ({127}:Finset ℕ)) ⟨b,h10⟩ hlo hhi hqpr)
  rw [Finset.sum_singleton] at h
  convert h using 1
  norm_num

private theorem full_index {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p≠2)
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) : (2:ℚ) ≤
    (1+1/(2:ℚ)^15)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ))*∏ q ∈ S, (1+1/(q:ℚ)) := by
  have he : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ q ∈ S, (1+q)) = 2*(2^a*(19^2*181^2 : ℕ))*(∏ q ∈ S, q) := by
    rw [show (∏ q ∈ S, (1+q)) = ∏ q ∈ S, (q+1) from Finset.prod_congr rfl (fun q _ => Nat.add_comm 1 q)]
    calc _ = _ := E
         _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl
  have h := Core19181.balance_ratio (by decide : (19^2*181^2 : ℕ)≠0) (fun p hm => (hp p hm).1.pos) he
  have hbin := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^15)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Core19181.min_exponent hp E))
  exact h.symm.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hbin) (by positivity))
    (Finset.prod_nonneg (fun _ _ => by positivity)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem excluded {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p))
    (ha : Odd a ∨ 4 ∣ a) : False := by
  let core : ℕ := (19^2*181^2 : ℕ)
  let coreSum : ℕ := ((1+19^2)*(1+181^2) : ℕ)
  let base : Finset ℕ := ({3,8191,16381} : Finset ℕ)
  let small : Finset ℕ := ({7,13,31,37,61} : Finset ℕ)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let mass (q : ℕ) : ℚ := 2 / ((q:ℚ)-1)
  let donors (X : Finset ℕ) : Finset ℕ := {19,181} ∪ X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q+1)
  let floorFor (d : ℕ) : ℕ :=
    if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
    else if d=31 then 247 else if d=37 then 73 else 487
  let cap (d : ℕ) : ℕ := if d=19 ∨ d=181 then 2 else 1
  let totalCost (X : Finset ℕ) : ℚ :=
    2/126 + 4/1022 + ∑ d ∈ donors X, (cap d : ℚ) * mass (floorFor d)
  let abundance (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let W (X : Finset ℕ) : ℚ :=
    (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core)*(102/101)*∏ p ∈ base ∪ X, abundance p
  classical
  obtain ⟨shift, _, uniq, _, _, _, cseed, cfree⟩ := Core19181.facts hp Core19181.core_support E
  obtain ⟨I,hI,h3,hIf,banI,ban3⟩ := remove_seed hp E ha
  have h16 := cseed 16381 (by norm_num) (by decide) (by decide) (by decide)
  have h8 := shift 8191 (by norm_num) (by decide) (by decide) 16381 h16 (by decide)
  have hbase : base ⊆ S := by
    intro p hm
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  let X := small ∩ S
  have hXs : X ⊆ small := Finset.inter_subset_left
  have hXS : X ⊆ S := Finset.inter_subset_right
  let F := (base ∪ X) ∪ I
  let R := S \ F
  have hF : F ⊆ S := Finset.union_subset (Finset.union_subset hbase hXS) hI
  have hRS : R ⊆ S := Finset.sdiff_subset
  have absent {p : ℕ} (hm : p ∈ R) : p ∉ F := (Finset.mem_sdiff.mp hm).2
  have hnon {p : ℕ} (hm : p ∈ R) : ¬ 3 ∣ p+1 :=
    ban3 p (hRS hm) (fun hi => absent hm (Finset.mem_union_right _ hi))
  have hmod {p : ℕ} (hm : p ∈ R) : p%3=1 := by
    have hn : ¬ 3 ∣ p := by
      intro hd
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (hRS hm)).1).mp hd
      apply absent hm
      rw [← eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : 3 ∈ ({3,8191,16381} : Finset ℕ)))
    have := hnon hm
    omega
  have hmin {p : ℕ} (hm : p ∈ R) : 62 ≤ p := by
    by_contra! hlt
    have hc : p ∈ small ∨ p=19 ∨ p=43 :=
      (by decide +kernel : ∀ q : Fin 62, q.val.Prime → q.val%3=1 → q.val ∈ ({7,13,31,37,61} : Finset ℕ) ∨ q.val=19 ∨ q.val=43)
        ⟨p,hlt⟩ (hp p (hRS hm)).1 (hmod hm)
    rcases hc with hh | rfl | rfl
    · exact absent hm (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hh,hRS hm⟩)))
    · exact hout 19 (hRS hm) (by decide)
    · have h11 := shift 11 (by decide) (by decide) (by decide) 43 (hRS hm) (by decide)
      have hnI : 11 ∉ I := fun hi => banI 11 hi 43 (hRS hm) (by decide)
      exact ban3 11 h11 hnI (by decide)
  have rootR {q : ℕ} (hq : q ∈ roots R) : q ∈ R := (Finset.mem_filter.mp hq).1
  let M := (roots R).filter (fun q => oddPart q ≠ 1)
  let T := (roots R).filter (fun q => ¬ oddPart q ≠ 1)
  let label q := (oddPart q).minFac
  have hM : M ⊆ roots R := Finset.filter_subset _ _
  have hT : T ⊆ roots R := Finset.filter_subset _ _
  have div (q : ℕ) : label q ∣ q+1 := (Nat.minFac_dvd (oddPart q)).trans (Nat.ordCompl_dvd (q+1) 2)
  have lab (q : ℕ) (hq : q ∈ M) : label q ∈ donors X := by
    let p := label q
    have hqR := rootR (hM hq)
    have hpr : p.Prime := Nat.minFac_prime (Finset.mem_filter.mp hq).2
    have hp2 : p ≠ 2 := by
      intro he
      have hd : p ∣ oddPart q := Nat.minFac_dvd _
      rw [he] at hd
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1 ≠ 0) hd
    by_cases hz : p ∈ ({19,181}:Finset ℕ)
    · exact Finset.mem_union_left _ hz
    have hps := shift p hpr hp2 hz q (hRS hqR) (div q)
    have hpF : p ∈ F := by
      by_contra hn
      exact (Finset.mem_filter.mp (hM hq)).2 p (Finset.mem_sdiff.mpr ⟨hps,hn⟩) (div q)
    rcases Finset.mem_union.mp hpF with hb | hi
    · rcases Finset.mem_union.mp hb with hB | hX
      · simp only [base,Finset.mem_insert,Finset.mem_singleton] at hB
        have hd : p ∣ q+1 := div q
        rcases hB with heq | heq | heq
        · rw [heq] at hd
          exact (hnon hqR hd).elim
        · rw [heq] at hd
          have eql := uniq 8191 (by norm_num) (by decide) (by decide) q (hRS hqR) 16381 h16 hd (by decide)
          apply False.elim
          apply absent hqR
          rw [eql]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : 16381 ∈ ({3,8191,16381} : Finset ℕ)))
        · rw [heq] at hd
          exact (cfree 16381 (by norm_num) (by decide) (by decide) (by decide) q (hRS hqR) hd).elim
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX,?_⟩)
        intro r hr hdr
        have eq := uniq p hpr hp2 hz q (hRS hqR) r (hXS hr) (div q) hdr
        apply absent hqR
        rw [eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · exact (banI p hi q (hRS hqR) (div q)).elim
  have donor_subset : donors X ⊆ ({19,181} : Finset ℕ) ∪ small := by
    intro p h
    rcases Finset.mem_union.mp h with hm | hm
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (hXs (Finset.mem_filter.mp hm).1)
  have hcapS : (∏ q ∈ S, oddPart q) ∣ core * ∏ q ∈ S, q := Core19181Capacity.capacity_of_balance E
  have count (p : ℕ) (hm : p ∈ donors X) : (M.filter (fun q => label q=p)).card ≤ cap p := by
    have hpr := (donor_data p (donor_subset hm)).1
    by_cases hz : p=19 ∨ p=181
    · have hnot : p ∉ S := fun h => hout p h (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz)
      have hd := Core19181Capacity.charge_card_external hcapS (by decide : (19^2*181^2 : ℕ) ≠ 0) hpr
        (by rcases hz with rfl | rfl <;> decide) hnot (fun r h => (hp r h).1)
        (T:=M.filter (fun q => label q=p)) (fun _ h => hRS (rootR (hM (Finset.mem_filter.mp h).1)))
        (fun q h => (Finset.mem_filter.mp h).2 ▸ div q)
      have hval : core.factorization p = 2 := by
        rcases hz with rfl | rfl <;> dsimp only [core] <;> decide +kernel
      simpa only [cap,if_pos hz,hval] using hd
    · simp only [cap,if_neg hz]
      apply Finset.card_le_one.mpr
      intro q hq r hr
      have hdq : p ∣ q+1 := (Finset.mem_filter.mp hq).2 ▸ div q
      have hdr : p ∣ r+1 := (Finset.mem_filter.mp hr).2 ▸ div r
      have hs : p ∈ S := hXS (Finset.mem_filter.mp ((Finset.mem_union.mp hm).resolve_left
        (fun h => hz (by simpa only [Finset.mem_insert,Finset.mem_singleton] using h)))).1
      exact uniq p hpr (hp p hs).2 (hout p hs)
        q (hRS (rootR (hM (Finset.mem_filter.mp hq).1)))
        r (hRS (rootR (hM (Finset.mem_filter.mp hr).1))) hdq hdr
  have mixed := Core19181Reflection.charge_bound M (donors X) label cap (fun p => mass (floorFor p))
    lab count (fun p hm => by
      have h : (1:ℚ) < floorFor p := by exact_mod_cast (donor_data p (donor_subset hm)).2.1
      exact div_nonneg (by norm_num) (by linarith)) (fun q hq => by
      have hr := rootR (hM hq)
      have h := min_donor (hmin hr) (hmod hr) (hp q (hRS hr)).1 (donor_subset (lab q hq)) (div q)
      have hp : (1:ℚ) < floorFor (label q) := by exact_mod_cast (donor_data _ (donor_subset (lab q hq))).2.1
      have hcast : (floorFor (label q):ℚ) ≤ q := by exact_mod_cast h
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  have pure := pure_sum T (fun q h => hmin (rootR (hT h))) (fun q h => (hp q (hRS (rootR (hT h)))).1) (by
    intro q h
    have he : oddPart q=1 := not_not.mp (Finset.mem_filter.mp h).2
    refine ⟨(q+1).factorization 2, ?_⟩
    have hm : 2^(q+1).factorization 2 * oddPart q=q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    simpa only [he,mul_one] using hm.symm)
  have mass_le : (∑ q ∈ roots R, mass q) ≤ totalCost X := by
    have split : (∑ q ∈ M, mass q) + (∑ q ∈ T, mass q) = ∑ q ∈ roots R, mass q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    dsimp only [totalCost]
    linarith only [split,mixed,pure]
  have hfpos (q : ℕ) : 0 ≤ abundance q := by dsimp [abundance]; positivity
  have hf1 (q : ℕ) : 1 ≤ abundance q := by
    have h : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    dsimp [abundance]; linarith
  have hbF : base ∪ X ⊆ F := Finset.subset_union_left
  have hrest : F \ (base ∪ X) ⊆ I := by
    intro p h
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_union.mp hm).resolve_left hn
  have hfweight : (∏ q ∈ F, abundance q) ≤ (102/101) * ∏ q ∈ base ∪ X, abundance q := by
    rw [← Finset.prod_sdiff hbF]
    exact mul_le_mul_of_nonneg_right ((Finset.prod_le_prod_of_subset_of_one_le hrest
      (fun q _ => hfpos q) (fun q _ _ => hf1 q)).trans hIf) (Finset.prod_nonneg (fun q _ => hfpos q))
  have hidx := full_index hp E
  rw [← Finset.prod_sdiff hF] at hidx
  have hprod0 : 0 ≤ ∏ q ∈ R, abundance q := Finset.prod_nonneg fun q _ => hfpos q
  have hweight : (2:ℚ) ≤ W X * ∏ q ∈ R, (1+1/(q:ℚ)) := by
    have hscaled := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfweight hprod0)
      (by positivity : (0:ℚ) ≤ (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core))
    change 2 ≤ (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core)*((∏ q ∈ R, abundance q)*(∏ q ∈ F, abundance q)) at hidx
    change 2 ≤ _ * ∏ q ∈ R, abundance q
    exact (hidx.trans hscaled).trans_eq (by dsimp only [W]; ring)
  obtain ⟨hW,hMlt,hchk⟩ := masks X (Finset.mem_powerset.mpr hXs)
  exact Core19181Reflection.reject_node (fun q h => hp q (hRS h))
    (Core19181.node_unique (F:=F) hp hout E) hW hweight mass_le hMlt hchk

end OtherResidues
end Core19181


namespace Core19181Packed

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_debit_prod :
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod),
    L.prod = t * (debit L t).prod := by
  intro debit
  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring
  exact @debit_prod

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_mem_of_mem_debit :
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t),
    p ∈ L := by
  intro debit
  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)
  exact @mem_of_mem_debit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_rounded_upper :
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  ∀ {k d : ℕ} (hd : 0 < d),
    (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
  intro scale rounded
  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))
  exact @rounded_upper

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_top :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
    v.foldl (lowerStep L p) a ≤ a := by
  intro Hit label lowerStep
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  exact @lowerWalk_top

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_le_cap :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
    lower N L v p ≤ 64*N+1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @proof_lowerWalk_top
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  exact @lower_le_cap

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
    v.foldl (lowerStep L p) a ≤ r.1 := by
  intro Hit label lowerStep
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @proof_lowerWalk_top
  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr
  exact @lowerWalk_hit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_le_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1),
    lower N L v (label L r.2.1) ≤ r.1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_hit :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
        v.foldl (lowerStep L p) a ≤ r.1 := @proof_lowerWalk_hit
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 :=
    lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  exact @lower_le_hit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_floor :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1),
    b ≤ v.foldl (lowerStep L p) a := by
  intro Hit label lowerStep
  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)
  exact @lowerWalk_floor

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_range :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1),
    N ≤ lower N L v p := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_floor :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
          (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1),
        b ≤ v.foldl (lowerStep L p) a := @proof_lowerWalk_floor
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p :=
    lowerWalk_floor L p v _ _ (by omega) hv
  exact @lower_range

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_prime_mem_of_dvd_list :
  ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
    p ∈ L := by
  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)
  exact @prime_mem_of_dvd_list

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_find_donor :
  ∀ (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t),
    ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  exact @find_donor

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_label_dvd_mem :
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p),
    label L t ∈ L ∧ label L t ∣ t := by
  intro label
  have prime_mem_of_dvd_list :
      ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
          (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
        p ∈ L := @proof_prime_mem_of_dvd_list
  have find_donor :
      ∀ (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t),
        ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := @proof_find_donor
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  exact @label_dvd_mem

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_divisor_sublist :
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  ∀ {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod),
    ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
  intro subProducts
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simpa [hprod], ?_⟩
        · first | exact .cons_cons p hS | exact .cons₂ p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)
  exact @divisor_sublist

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_exponent_in_row :
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N),
    ∃ j ∈ List.range 7, start N t + j = b := by
  intro start
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩
  exact @exponent_in_row

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_proper_prime :
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  ∀ {q : ℕ} (hq : Nat.Prime q) (d : ℕ),
    proper q d = false := by
  intro proper
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  exact @proper_prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_screen_prime (hint : ℕ → ℕ) :
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
    screen q = true := by
  intro proper small screen Eligible
  have proper_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (d : ℕ),
        proper q d = false := @proof_proper_prime
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : small.any (proper q) = false := by
      apply List.any_eq_false.mpr
      intro d _ h
      exact (by decide : false ≠ true) ((proper_prime hq d).symm.trans h)
    have hc : decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧
        q ≠ 8191 ∧ q ≠ 16381) = true := decide_eq_true he
    change (decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧
      q ≠ 8191 ∧ q ≠ 16381) && !(small.any (proper q)) &&
      !(proper q (hint q))) = true
    rw [hc,hany,show proper q (hint q) = false from proper_prime hq _]
    rfl
  exact @screen_prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_mem_row_of_form (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true),
    (⟨q,t,b⟩ : Hit) ∈ row N t := by
  intro Hit proper small screen start row
  have exponent_in_row :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N),
        ∃ j ∈ List.range 7, start N t + j = b := @proof_exponent_in_row
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  exact @mem_row_of_form

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_root_mem_hits (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N),
    (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
  intro Hit proper small screen subProducts start row hits oddPart Capacity Eligible
  have divisor_sublist :
      ∀ {L : List ℕ} {d : ℕ}
          (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod),
        ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := @proof_divisor_sublist
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @proof_screen_prime hint
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
          (hs : screen q = true),
        (⟨q,t,b⟩ : Hit) ∈ row N t := @proof_mem_row_of_form hint
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩
  exact @root_mem_hits

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_subProduct_closed :
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
    P t := by
  intro subProducts
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)
  exact @subProduct_closed

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_row_spec (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
  intro Hit proper small screen start row
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  exact @row_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_hits_spec (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
  intro Hit proper small screen subProducts start row hits
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @proof_subProduct_closed
  have row_spec :
      ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := @proof_row_spec hint
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  exact @hits_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_hits_canonical (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L),
    h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
  intro Hit proper small screen subProducts start row hits oddPart
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @proof_subProduct_closed
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm
  exact @hits_canonical

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
    0 < L.prod := by
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  exact @ledger_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_count :
  ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
    L.prod.factorization p = L.count p := by
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @proof_ledger_pos
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
  exact @ledger_count

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_sum :
  ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D),
    (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [List.count_cons, Nat.add_mul, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]
  exact @ledger_sum

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_covered_sum :
  ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v),
    ∑ q ∈ Q, w q ≤ (v.map w).sum := by
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @proof_ledger_sum
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  exact @covered_sum

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_atom_bound :
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
    mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
  intro scale rounded mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @proof_rounded_upper
  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))
  exact @atom_bound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_pure_cost (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
    ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
  intro Hit proper small screen start row scale rounded tailPower mersenneCost mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @proof_rounded_upper
  have covered_sum :
      ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
          (inc : ∀ q ∈ Q, q ∈ v),
        ∑ q ∈ Q, w q ≤ (v.map w).sum := @proof_covered_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @proof_atom_bound
  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]
  exact @pure_cost

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_node_mass (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q),
    (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
  intro Hit proper small screen subProducts start row hits label lower scale rounded tailPower mersenneCost totalCost oddPart roots mass Capacity Eligible
  have lower_le_cap :
      ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
        lower N L v p ≤ 64*N+1 := @proof_lower_le_cap
  have lower_le_hit :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1),
        lower N L v (label L r.2.1) ≤ r.1 := @proof_lower_le_hit
  have lower_range :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
          (hv : ∀ r ∈ v, N ≤ r.1),
        N ≤ lower N L v p := @proof_lower_range
  have label_dvd_mem :
      ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
          (hp : ∀ p ∈ L, Nat.Prime p),
        label L t ∈ L ∧ label L t ∣ t := @proof_label_dvd_mem
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @proof_screen_prime hint
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
          (hs : screen q = true),
        (⟨q,t,b⟩ : Hit) ∈ row N t := @proof_mem_row_of_form hint
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N),
        (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @proof_root_mem_hits hint
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @proof_ledger_pos
  have ledger_count :
      ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
        L.prod.factorization p = L.count p := @proof_ledger_count
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @proof_ledger_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @proof_atom_bound
  have pure_cost :
      ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
          (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
          (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
        ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := @proof_pure_cost hint
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  exact @node_mass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_list_prod_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p),
    0 < L.prod := by
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  exact @list_prod_pos

end Core19181Packed

namespace Group19

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_take_interval :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D'),
    invariant (B+b) (D'*q) (R.erase q) := by
  intro lin low high invariant
  have take_interval {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D') :
      invariant (B+b) (D'*q) (R.erase q) := by
    have EQ (f : ℕ) : t*((f*(D'*q))*(∏ p ∈ R.erase q,p)) = f*D*(∏ p ∈ R,p) := by
      rw [hD,← Finset.mul_prod_erase R (fun r : ℕ => r) hq]
      ac_rfl
    have EC : t*(lin (B+b)*(∏ p ∈ R.erase q,(p+1))) = lin B*(∏ p ∈ R,(p+1)) := by
      rw [← Finset.mul_prod_erase R (fun r : ℕ => r+1) hq,hform]
      simp only [lin,pow_add]
      ac_rfl
    constructor
    · exact Nat.le_of_mul_le_mul_left (c := t) (by rw [EC]; exact (EQ _).trans_le E.1) ht
    · apply Nat.lt_of_mul_lt_mul_left (a := t)
      rw [EC]
      exact E.2.trans_eq (EQ _).symm
  exact @take_interval

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_residual_le :
  ∀ (R : Finset ℕ),
    (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := by
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  exact @residual_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_state_head :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
    lin B < high D := by
  intro lin low high invariant
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := @semantic_residual_le
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  exact @state_head

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_cutoff_floor :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R),
    (lin B)/(high D-lin B)+1 ≤ p := by
  intro lin low high invariant
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := @semantic_residual_le
  have state_head :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
        lin B < high D := @semantic_state_head
  have cutoff_floor {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R) :
      (lin B)/(high D-lin B)+1 ≤ p := by
    have hd := state_head E
    have e := E.2
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at e
    have h : lin B*(p+1) < high D*p := by
      by_contra! hn
      apply (not_lt_of_ge ?_) e
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hn (residual_le (R.erase p))
    have hg : lin B*(p+1) = lin B*p+lin B := by ring
    have hg' : high D*p = lin B*p + p*(high D-lin B) := by
      have hsum : lin B+(high D-lin B) = high D := by omega
      calc _ = (lin B+(high D-lin B))*p := congrArg (·*p) hsum.symm
           _ = _ := by ring
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  exact @cutoff_floor

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_gain_cross :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  ∀ {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p),
    gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
  intro gain
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  exact @gain_cross

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_lower_gain :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p),
    (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
  intro lin low high gain invariant
  have gain_cross :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p),
        gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := @semantic_gain_cross
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<1048575) hD)
    have hP : (0:ℚ)<∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have h1 : (low D:ℚ)*(∏ p ∈ R,(p:ℚ)) ≤ (lin B:ℚ)*(∏ p ∈ R,((p:ℚ)+1)) := by
      have z := (Nat.cast_le (α := ℚ)).mpr E.1
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using z
    rw [← gain_cross hp] at h1
    have hx : (low D:ℚ) ≤ (lin B:ℚ)*gain R := by
      apply le_of_mul_le_mul_right ?_ hP
      simpa only [mul_assoc] using h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  exact @lower_gain

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_checked_below :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let scale : ℕ := 2^96
  ∀ {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)),
    m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
  intro lin low scale
  have checked_below {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)) :
      m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at E
      omega
    have hd : 0 < low D := by
      by_contra! h
      rw [show low D = 0 by omega,zero_mul] at E
      omega
    have hq : (lin B:ℚ)*(scale:ℚ)<(low D:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have h := (show ((lin B*scale:ℕ):ℚ)<((low D*(scale-m):ℕ):ℚ) from by exact_mod_cast E)
      simpa only [Nat.cast_mul,Nat.cast_sub hm.le] using h
    refine ⟨hm,?_⟩
    have hd' : 0<(low D:ℚ) := by exact_mod_cast hd
    have hs' : 0<(scale:ℚ) := by exact_mod_cast hs
    apply (div_lt_iff₀ hd').mpr
    apply (lt_of_mul_lt_mul_right _ hs'.le)
    field_simp [hs'.ne']
    linarith
  exact @checked_below

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_list_prod_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p), 0 < L.prod := by
  have list_prod_pos : ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p), 0 < L.prod := @Core19181Packed.proof_list_prod_pos
  exact @list_prod_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_root_mem_hits (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N), (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
  intro Hit proper small screen subProducts start row hits oddPart Capacity Eligible
  have root_mem_hits : ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N), (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @Core19181Packed.proof_root_mem_hits hint
  exact @root_mem_hits

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_hits_spec (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L), N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
  intro Hit proper small screen subProducts start row hits
  have hits_spec : ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L), N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := @Core19181Packed.proof_hits_spec hint
  exact @hits_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_hits_canonical (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L), h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
  intro Hit proper small screen subProducts start row hits oddPart
  have hits_canonical : ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L), h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := @Core19181Packed.proof_hits_canonical hint
  exact @hits_canonical

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_debit_prod :
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod), L.prod = t * (debit L t).prod := by
  intro debit
  have debit_prod : ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod), L.prod = t * (debit L t).prod := @Core19181Packed.proof_debit_prod
  exact @debit_prod

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_mem_of_mem_debit :
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t), p ∈ L := by
  intro debit
  have mem_of_mem_debit : ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t), p ∈ L := @Core19181Packed.proof_mem_of_mem_debit
  exact @mem_of_mem_debit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_node_mass (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q), (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
  intro Hit proper small screen subProducts start row hits label lower scale rounded tailPower mersenneCost totalCost oddPart roots mass Capacity Eligible
  have node_mass : ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q), (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := @Core19181Packed.proof_node_mass hint
  exact @node_mass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_pick_sources :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  ∀ {x : Option Hit} {h r : Hit}
      (he : pick x h = some r),
    r = h ∨ x = some r := by
  intro Hit pick
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  exact @pick_sources

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_foldPick_sources :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  ∀ {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r),
    r ∈ v ∨ x = some r := by
  intro Hit pick
  have pick_sources :
      ∀ {x : Option Hit} {h r : Hit}
          (he : pick x h = some r),
        r = h ∨ x = some r := @semantic_pick_sources
  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx
  exact @foldPick_sources

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_pick_keep :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b),
    AtMost (pick x h) b := by
  intro Hit pick AtMost
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  exact @pick_keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_pick_new :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {x : Option Hit} (h : Hit),
    AtMost (pick x h) h.1 := by
  intro Hit pick AtMost
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  exact @pick_new

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_foldPick_keep :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b),
    AtMost (v.foldl pick x) b := by
  intro Hit pick AtMost
  have pick_keep :
      ∀ {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b),
        AtMost (pick x h) b := @semantic_pick_keep
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  exact @foldPick_keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_foldPick_new :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
    AtMost (v.foldl pick x) h.1 := by
  intro Hit pick AtMost
  have pick_new :
      ∀ {x : Option Hit} (h : Hit),
        AtMost (pick x h) h.1 := @semantic_pick_new
  have foldPick_keep :
      ∀ (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b),
        AtMost (v.foldl pick x) b := @semantic_foldPick_keep
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  exact @foldPick_new

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_firstHit_mem :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
    r ∈ v := by
  intro Hit pick firstHit
  have foldPick_sources :
      ∀ {v : List Hit} {x : Option Hit} {r : Hit}
          (he : v.foldl pick x = some r),
        r ∈ v ∨ x = some r := @semantic_foldPick_sources
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  exact @firstHit_mem

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_firstHit_min :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  ∀ {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v),
    r.1 ≤ h.1 := by
  intro Hit pick firstHit
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  have foldPick_new :
      ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
        AtMost (v.foldl pick x) h.1 := @semantic_foldPick_new
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  exact @firstHit_min

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_firstHit_none :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  ∀ {v : List Hit} (h : firstHit v = none),
    ∀ r, r ∉ v := by
  intro Hit pick firstHit
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  have foldPick_new :
      ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
        AtMost (v.foldl pick x) h.1 := @semantic_foldPick_new
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  exact @firstHit_none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_accZero (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  ∀ (s : St),
    accepted 0 s = false := by
  intro Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero (s : St) : accepted 0 s = false := rfl
  exact @accZero

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_accSucc (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  ∀ (k : ℕ) (s : St),
    accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := by
  intro Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  exact @accSucc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_accepted_sound (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  ∀ (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w),
    ∀ fuel s, accepted fuel s = true → ¬P s := by
  intro Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero :
      ∀ (s : St),
        accepted 0 s = false := @semantic_accZero hint
  have accSucc :
      ∀ (k : ℕ) (s : St),
        accepted (k+1) s =
          (match step s with
           | .inl _ => true
           | .inr (.inl v) => accepted k v
           | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := @semantic_accSucc hint
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simpa only [he] using hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw
  exact @accepted_sound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_donor_pos :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R),
    0 < s.2.1.prod := by
  intro lin low high invariant St oddPart Capacity Eligible StateBalance Model
  have list_prod_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p), 0 < L.prod := @semantic_list_prod_pos
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  exact @donor_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_state_cutoff_le :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  ∀ {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
    ∀ p ∈ R, cutoff s ≤ p := by
  intro lin low high invariant St den cutoff StateBalance
  have cutoff_floor :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R),
        (lin B)/(high D-lin B)+1 ≤ p := @semantic_cutoff_floor
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  exact @state_cutoff_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_cutoff_six :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R),
    6 ≤ cutoff s := by
  intro lin low high invariant St den cutoff oddPart Capacity Eligible StateBalance Model
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      6 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  exact @cutoff_six

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_covered (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
    (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits den cutoff oddPart roots Capacity Eligible StateBalance Model
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N), (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @semantic_root_mem_hits hint
  have state_cutoff_le :
      ∀ {s : St} {R : Finset ℕ}
          (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @semantic_state_cutoff_le
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  exact @covered

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_first_le_residual (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    ∀ p ∈ R, v.1 ≤ p := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit den cutoff oddPart Capacity Eligible StateBalance Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L), N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @semantic_hits_spec hint
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @semantic_firstHit_mem
  have firstHit_min :
      ∀ {v : List Hit} {r : Hit} (hr : firstHit v = some r)
          {h : Hit} (hh : h ∈ v),
        r.1 ≤ h.1 := @semantic_firstHit_min
  have covered :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @semantic_covered hint
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  exact @first_le_residual

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_empty_window (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit den cutoff oddPart Capacity Eligible StateBalance Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have firstHit_none :
      ∀ {v : List Hit} (h : firstHit v = none),
        ∀ r, r ∉ v := @semantic_firstHit_none
  have covered :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @semantic_covered hint
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  exact @empty_window

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_skip_model :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
    Model (skip s k) R := by
  intro lin low high invariant St skip oddPart Capacity Eligible StateBalance Model
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  exact @skip_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_jump_model (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    Model (skip s (64*cutoff s)) R := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit den cutoff skip oddPart Capacity Eligible StateBalance Model
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        6 ≤ cutoff s := @semantic_cutoff_six
  have empty_window :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        ∀ p ∈ R, 64*cutoff s+1 ≤ p := @semantic_empty_window hint
  have skip_model :
      ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
        Model (skip s k) R := @semantic_skip_model
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  exact @jump_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_first_is_root (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    ∀ r ∈ R, ¬r ∣ v.1+1 := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit den cutoff oddPart Capacity Eligible StateBalance Model
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @semantic_first_le_residual hint
  have first_is_root {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega
  exact @first_is_root

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_present_model (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    Model (take s v) (R.erase v.1) := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit debit den cutoff take oddPart Capacity Eligible StateBalance Model
  have take_interval :
      ∀ {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
          (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D'),
        invariant (B+b) (D'*q) (R.erase q) := @semantic_take_interval
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L), N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @semantic_hits_spec hint
  have hits_canonical :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L), h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := @semantic_hits_canonical hint
  have debit_prod :
      ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
          (ht : t ∣ L.prod), L.prod = t * (debit L t).prod := @semantic_debit_prod
  have mem_of_mem_debit :
      ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t), p ∈ L := @semantic_mem_of_mem_debit
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @semantic_firstHit_mem
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        6 ≤ cutoff s := @semantic_cutoff_six
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @semantic_first_le_residual hint
  have first_is_root :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        ∀ r ∈ R, ¬r ∣ v.1+1 := @semantic_first_is_root hint
  have present_model {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_interval M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 6 ≤ v.1+1
      omega
  exact @present_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_fork_model (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
  intro lin low high invariant Hit St proper small screen subProducts start row hits pick firstHit debit den cutoff skip take oddPart Capacity Eligible StateBalance Model
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L), N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @semantic_hits_spec hint
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @semantic_firstHit_mem
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        6 ≤ cutoff s := @semantic_cutoff_six
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @semantic_first_le_residual hint
  have skip_model :
      ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
        Model (skip s k) R := @semantic_skip_model
  have present_model :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        Model (take s v) (R.erase v.1) := @semantic_present_model hint
  have fork_model {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega
  exact @fork_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_step_model (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
  intro lin low high invariant Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity Eligible StateBalance Model
  have state_head :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
        lin B < high D := @semantic_state_head
  have jump_model :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        Model (skip s (64*cutoff s)) R := @semantic_jump_model hint
  have fork_model :
      ∀ {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := @semantic_fork_model hint
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬1048577*den s ≤ 16777216*2^s.2.2 := not_le_of_gt (state_head M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp only [step,if_neg habove,if_pos hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using fork_model M hf
  exact @step_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_move (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ (s : St)
      (hs : ∃ R : Finset ℕ, Model s R),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
  intro lin low high invariant Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity Eligible StateBalance Model
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  have lower_gain :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
          (hp : ∀ p ∈ R, 0 < p),
        (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := @semantic_lower_gain
  have checked_below :
      ∀ {B D scale m : ℕ} (hs : 0 < scale)
          (E : lin B*scale < low D*(scale-m)),
        m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := @semantic_checked_below
  have node_mass :
      ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
          (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
          (hfloor : ∀ q ∈ R, N ≤ q), (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := @semantic_node_mass hint
  have donor_pos :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        0 < s.2.1.prod := @semantic_donor_pos
  have state_cutoff_le :
      ∀ {s : St} {R : Finset ℕ}
          (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @semantic_state_cutoff_le
  have step_model :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => Model v R
          | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := @semantic_step_model hint
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hDeficient
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hDeficient
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      obtain ⟨hscale,hchk⟩ := checked_below (by decide : 0 < scale) hn
      exact Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (by positivity)
        (lower_gain M.1 (donor_pos M) (fun p hp => (M.2.2.1 p hp).1.pos)) hmass
        ((div_lt_one hspos).mpr (by exact_mod_cast hscale)) hchk)
    cases he : step s with
    | inl _ => simpa only [he] using sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model v R ∨ Model w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)
  exact @move

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_accepted_impossible (hint : ℕ → ℕ) :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R),
    False := by
  intro lin low high invariant Hit St Step proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted oddPart Capacity Eligible StateBalance Model
  have accepted_sound :
      ∀ (P : St → Prop)
          (move : ∀ s, P s → match step s with
            | .inl _ => False
            | .inr (.inl v) => P v
            | .inr (.inr (_,v,w)) => P v ∨ P w),
        ∀ fuel s, accepted fuel s = true → ¬P s := @semantic_accepted_sound hint
  have move :
      ∀ (s : St)
          (hs : ∃ R : Finset ℕ, Model s R),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
          | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := @semantic_move hint
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  exact @accepted_impossible

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_unique_consumers :
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  ∀ {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 19)
      (capacity : Capacity R 19),
    ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro oddPart Capacity
  have unique_consumers {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 19)
      (capacity : Capacity R 19) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hR p hp q hq hd he
    by_contra hne
    have hprime := (hr r hR).1
    have h2 : ¬2 ∣ r := fun h =>
      (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    have hsub : ({p,q} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
      have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
      simpa only [Finset.prod_pair hne] using h
    have rr : r*r ∣ 19*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num : Nat.Prime 19)).mp h)
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  exact @unique_consumers

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_root_interval :
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {R : Finset ℕ} (hp : ∀ p ∈ R,0<p)
      (hlo : (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ gain R)
      (hhi : gain R < (19:ℚ)/16*(1+1/(2:ℚ)^20)),
    invariant 0 19 R := by
  intro lin low high gain invariant
  have gain_cross :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p),
        gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := @semantic_gain_cross
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p)
      (hlo : (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ gain R)
      (hhi : gain R < (19:ℚ)/16*(1+1/(2:ℚ)^20)) : invariant 0 19 R := by
    have l : (low 19:ℚ) ≤ (lin 0:ℚ)*gain R := by
      norm_num [low,lin] at hlo ⊢
      linarith
    have u : (lin 0:ℚ)*gain R < (high 19:ℚ) := by
      norm_num [high,lin] at hhi ⊢
      linarith
    have pos : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have l' := mul_le_mul_of_nonneg_right l pos.le
    have u' := mul_lt_mul_of_pos_right u pos
    rw [mul_assoc,gain_cross hp] at l' u'
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l'
    · apply (Nat.cast_lt (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u'
  exact @root_interval

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem semantic_calculation :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let hint (q : ℕ) : ℕ := if q = 6943 then 53 else if q = 9727 then 71 else if q = 15871 then 59 else if q = 18847 then 47 else if q = 38911 then 167 else if q = 1243063 then 89 else if q = 8388607 then 47 else if q = 14152471 then 991 else if q = 16777087 then 71 else if q = 34650631 then 97 else if q = 39778303 then 2693 else 1
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  ∃ fuel, accepted fuel (6,[19],0) = true := by
  intro Hit St Step hint proper small screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have calculation : ∃ fuel, accepted fuel (6,[19],0) = true := by
    refine ⟨14,?_⟩
    decide +kernel
  exact @calculation

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem group19_interval_excluded :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime)
      (he : ∀ q ∈ R, 7 ≤ q ∧ q%3=1 ∧ q≠19 ∧ q≠181 ∧ q≠8191 ∧ q≠16381)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 19*(∏ q ∈ R,q))
      (hlo : (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (19:ℚ)/16*(1+1/(2:ℚ)^20)),
    False := by
  let lin (B : ℕ) := 16777216 * 2^B
  let low (D : ℕ) := 1048575*D
  let high (D : ℕ) := 1048577*D
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let hint (q : ℕ) : ℕ := if q = 6943 then 53 else if q = 9727 then 71 else if q = 15871 then 59 else if q = 18847 then 47 else if q = 38911 then 167 else if q = 1243063 then 89 else if q = 8388607 then 47 else if q = 14152471 then 991 else if q = 16777087 then 71 else if q = 34650631 then 97 else if q = 39778303 then 2693 else 1
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool := decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((16777216*2^s.2.2)/(1048577*den s-16777216*2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (16777216*2^s.2.2*scale < 1048575*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if 1048577*den s ≤ 16777216*2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop := 7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  have accepted_impossible :
      ∀ {fuel : ℕ} {s : St} {R : Finset ℕ}
          (checked : accepted fuel s = true) (M : Model s R),
        False := @semantic_accepted_impossible hint
  have unique_consumers :
      ∀ {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 19)
          (capacity : Capacity R 19),
        ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := @semantic_unique_consumers
  have root_interval :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R,0<p)
          (hlo : (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ gain R)
          (hhi : gain R < (19:ℚ)/16*(1+1/(2:ℚ)^20)),
        invariant 0 19 R := @semantic_root_interval
  have calculation :
      ∃ fuel, accepted fuel (6,[19],0) = true := @semantic_calculation
  have group19_interval_excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime)
      (he : ∀ q ∈ R, 7 ≤ q ∧ q%3=1 ∧ q≠19 ∧ q≠181 ∧ q≠8191 ∧ q≠16381)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 19*(∏ q ∈ R,q))
      (hlo : (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (19:ℚ)/16*(1+1/(2:ℚ)^20)) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have hr : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 19 := by
      intro q hq
      exact ⟨hp q hq,by have := (he q hq).1; omega,(he q hq).2.2.1⟩
    refine ⟨root_interval (fun q h => (hp q h).pos) hlo hhi,?_,fun q h=>⟨hp q h,(hr q h).2.1⟩,?_,?_,he,?_,by decide,unique_consumers hr hc⟩
    · simpa using hc
    · simp
      norm_num
    · intro q hq h
      have eq : q=19 := List.mem_singleton.mp hq
      exact (hr q h).2.2 eq
    · exact fun q h => (show 6 ≤ 7 by decide).trans (he q h).1
  exact @group19_interval_excluded

end Group19


/- Cancellation for the two-factor proof of the square-core case of Erdős 1052. -/
namespace SquareGroup19

/-- Cancel the two large forced primes, keeping 3 and 5 in the support for the split. -/
theorem remove_two {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (fixed : ({8191,16381} : Finset ℕ) ⊆ S) :
    let R := S \ ({8191,16381} : Finset ℕ)
    (2^a+1)*2^16*(∏ p ∈ R, (p+1)) = 2^(a+1)*65341*(∏ p ∈ R, p) := by
  intro R
  rw [← Finset.prod_sdiff fixed (f := fun p => p+1),
      ← Finset.prod_sdiff fixed (f := fun p => p)] at E
  change (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*(∏ p ∈ ({8191,16381} : Finset ℕ), (p+1))) =
    2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*(∏ p ∈ ({8191,16381} : Finset ℕ), p)) at E
  rw [show (∏ p ∈ ({8191,16381} : Finset ℕ), (p+1)) = 134201344 by decide,
      show (∏ p ∈ ({8191,16381} : Finset ℕ), p) = 134176771 by decide] at E
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24285995551)
  calc
    _ = (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*134201344) := by ring
    _ = 2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*134176771) := E
    _ = _ := by ring

/-- Take odd parts to get the exact equality needed by the generic support split. -/
theorem residual_odd {a : ℕ} {R : Finset ℕ} (ha : 0 < a)
    (hR : ∀ r ∈ R, Odd r)
    (balance : (2^a+1)*2^16*(∏ p ∈ R, (p+1)) = 2^(a+1)*65341*(∏ p ∈ R, p)) :
    (2^a+1)*(∏ p ∈ R, ordCompl[2] (p+1)) = 65341*(∏ p ∈ R, p) := by
  have odd_fixed (x : ℕ) (hx : Odd x) : ordCompl[2] x = x := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).2
    right
    rcases hx with ⟨u,hu⟩
    omega
  have odd_seed : Odd (2^a+1 : ℕ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    exact ⟨2^j, by rw [pow_succ]; omega⟩
  have shifts (T : Finset ℕ) :
      ordCompl[2] (∏ p ∈ T, (p+1)) = ∏ p ∈ T, ordCompl[2] (p+1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih => simp only [Finset.prod_insert hp,Nat.ordCompl_mul,ih]
  have balance' := congrArg (fun x : ℕ => ordCompl[2] x) balance
  simp only [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,odd_fixed _ odd_seed,
    odd_fixed 65341 (by decide),odd_fixed _ (Core19181.odd_product R hR),shifts,
    mul_one,one_mul] at balance'
  exact balance'

/-- The remaining five small exponents fail the original perfect-number balance. -/
theorem exponent_ge_86 {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (ha : a%4=2) : 86 ≤ a := by
  have base := Core19181.large_exponent hp E ha
  obtain ⟨shift,seed,uniq,noShift,noSquare,_,_,_⟩ := Core19181.facts hp Core19181.core_support E
  have hf := Core19181.seed_five ha
  have h5 := seed 5 (by decide) (by decide) (by decide) hf
  have bad (r : ℕ) (hr : r ∈ S) (hne : r ≠ 5) (hd : 3 ∣ r+1) : False :=
    hne (uniq 3 (by decide) (by decide) (by decide) r hr 5 h5 hd (by decide))
  by_contra! h
  obtain e|e|e|e|e : a=66 ∨ a=70 ∨ a=74 ∨ a=78 ∨ a=82 := by omega
  · have p := seed 397 (by norm_num) (by decide) (by decide) (by rw [e]; decide +kernel)
    have q := shift 199 (by norm_num) (by decide) (by decide) 397 p (by decide)
    exact noShift 5 (by decide) (by decide) (by decide) hf 199 q (by decide)
  · exact noSquare 5 (by decide) (by decide) (by decide) (by rw [e]; decide +kernel)
  · exact bad 149 (seed 149 (by norm_num) (by decide) (by decide) (by rw [e]; decide +kernel))
      (by decide) (by decide)
  · exact bad 53 (seed 53 (by norm_num) (by decide) (by decide) (by rw [e]; decide +kernel))
      (by decide) (by decide)
  · exact bad 10169 (seed 10169 (by norm_num) (by decide) (by decide) (by rw [e]; decide +kernel))
      (by decide) (by decide)

/-- The residual support has total abundancy strictly below twice the reciprocal fixed factor. -/
theorem abundance_bound {a : ℕ} {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p)
    (balance : (2^a+1)*2^16*(∏ p ∈ R, (p+1)) = 2^(a+1)*65341*(∏ p ∈ R, p)) :
    (∏ p ∈ R, (1+1/(p : ℚ))) < 2 / (65536/65341 : ℚ) := by
  have b : ((2^a+1)*65536)*(∏ p ∈ R, (1+p)) = 2*(2^a*65341)*(∏ p ∈ R, p) := by
    convert balance using 1
    · simp only [Nat.add_comm 1]
      rfl
    · rw [pow_succ]; ac_rfl
  have e := Core19181.balance_ratio (by decide : 65341 ≠ 0) hp b
  let g : ℚ := ∏ p ∈ R, (1+1/(p : ℚ))
  have pos : 0 < g := Finset.prod_pos (fun p h => by positivity)
  change (1+1/(2 : ℚ)^a)*(65536/65341)*g = 2 at e
  change g < 2 / (65536/65341 : ℚ)
  apply (lt_div_iff₀ (by norm_num : 0 < (65536/65341 : ℚ))).2
  calc
    g*(65536/65341) = (65536/65341)*g := mul_comm _ _
    _ < (1+1/(2 : ℚ)^a)*((65536/65341)*g) := by
      apply lt_mul_of_one_lt_left (mul_pos (by norm_num) pos)
      have : 0 < 1/(2 : ℚ)^a := by positivity
      linarith
    _ = 2 := by simpa only [mul_assoc] using e

/-- Produce the support and both balances needed by the two-group argument. -/
theorem prepare_split {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (ha : a%4=2)
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p)) :
    ∃ (k : ℕ) (R : Finset ℕ), 21 ≤ k ∧ a=4*k+2 ∧ 3 ∈ R ∧ 5 ∈ R ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({19,181,8191,16381} : Finset ℕ)) ∧
      (2^a+1)*(∏ p ∈ R, ordCompl[2] (p+1)) = 65341*(∏ p ∈ R, p) ∧
      (∏ p ∈ R, (1+1/(p : ℚ))) < 2 / (65536/65341 : ℚ) := by
  have big := exponent_ge_86 hp E ha
  obtain ⟨all_fixed,_,_⟩ := Core19181Capacity.initial (fun p h => (hp p h).1) ha E
  let F : Finset ℕ := {8191,16381}
  let R := S \ F
  have fixed : F ⊆ S := fun p h => all_fixed (by
    rcases Finset.mem_insert.mp h with h|h
    · simp [h]
    · simp [Finset.mem_singleton.mp h])
  have props (p : ℕ) (h : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ ({19,181,8191,16381} : Finset ℕ) := by
    obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp h
    have hC := hout p hS
    simp [F] at hF
    simp at hC
    exact ⟨(hp p hS).1,(hp p hS).2,by simp [hC.1,hC.2,hF.1,hF.2]⟩
  have bal := remove_two E fixed
  refine ⟨a/4,R,by omega,by omega,?_,?_,props,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨all_fixed (by decide),by decide⟩
  · exact Finset.mem_sdiff.mpr ⟨all_fixed (by decide),by decide⟩
  · exact residual_odd (by omega) (fun p h => (props p h).1.odd_of_ne_two (props p h).2.1) bal
  · exact abundance_bound (fun p h => (props p h).1.pos) bal

end SquareGroup19


/- Generic mathematical lemmas by @ubuwaits, with elementary definitions expanded from
   notes/Erdos1052/PrimeDouble625.lean in ubuwaits/open-math-agents,
   commit 3956165ebdbbe5920bf147a1d571025cce305579,
   Git blob 2db9f32fdd9dacfb8d0a98ad58649801200ff9ef.
   The original source reports verification against the accepted R2 ancestor. -/

namespace Erdos1052.CoreBounds

theorem twice_oddPart_shift_le {q : ℕ} (hq : Odd q) : 2 * (fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) ≤ q + 1 := by
  have h2 : 2 ∣ 1 + q := by
    rw [Nat.add_comm, ← even_iff_two_dvd]
    exact hq.add_one
  obtain ⟨r, hr⟩ := h2
  have hpart : (fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) = (fun (n : ℕ) => (ordCompl[2] n : ℕ)) r := by
    rw [hr, show 2 * r = 2 ^ 1 * r by simp]
    exact Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
  have hle := Nat.le_of_dvd (by omega : 0 < r) (Nat.ordCompl_dvd r 2)
  rw [hpart]
  change r / _ ≤ r at hle
  dsimp []
  omega

end Erdos1052.CoreBounds

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

theorem chain_cast (k i m : ℕ) :
    ((fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i : ZMod m) = 1 + 2 ^ i * (2 ^ k - 1) := by
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  simp [Nat.cast_sub h]

theorem four_power_residue (t : ℕ) : (4^(t+1) : ℕ) % 12 = 4 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

theorem no_prime_chain {k : ℕ} (hk : 12 ≤ k) :
    ¬ ∀ i : ℕ, 1 ≤ i → i ≤ k+1 → ((fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i).Prime := by
  intro hall
  have hlarge (i : ℕ) (hi : 1 ≤ i) : 13 < (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by
    have hx : 2 ^ 12 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have hy : 2 ^ 1 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
    dsimp only
    norm_num at hx hy
    have ht : 13 < 2^k - 1 := by omega
    exact lt_trans ht (by nlinarith only [Nat.mul_le_mul_right (2 ^ k - 1) (show 1 ≤ 2^i by omega)])
  obtain ⟨m, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  let u := 2 ^ m
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
  change k = u * d at hkd
  by_cases hsingle : d = 1
  · have hpower : k = 2^m := by simpa [hsingle, u] using hkd
    have hm2 : 2 ≤ m := by
      by_contra! hh
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show m ≤ 1 by omega)
      omega
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨v, hv⟩ := hm
      have hv1 : 1 ≤ v := by omega
      obtain ⟨t, ht⟩ : ∃ t, v = t+1 := ⟨v-1, by omega⟩
      have hmod : k % 12 = 4 := by
        rw [hpower, show m = 2 * (t+1) by omega, pow_mul]
        exact four_power_residue t
      have hk12 : k = 12 * (k / 12) + 4 := by omega
      have hx : (2 : ZMod 13)^k = 3 := by
        conv_lhs => rw [hk12, pow_add, pow_mul]
        rw [show (2 : ZMod 13)^12 = 1 by decide, one_pow, one_mul]
        decide
      have hdiv : 13 ∣ (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (k+1) := (ZMod.natCast_eq_zero_iff _ _).1 (by
        rw [chain_cast, pow_succ, hx]
        decide)
      have heq := ((hall _ (by omega) (by omega)).dvd_iff_eq (by decide : 13 ≠ 1)).1 hdiv
      have := hlarge (k+1) (by omega)
      omega
    · obtain ⟨v, hv⟩ := hm
      have hmod : k % 3 = 2 := by
        rw [hpower, show m = 2 * v + 1 by omega, pow_succ, pow_mul,
          Nat.mul_mod, Nat.pow_mod]
        simp
      have hk3 : k + 1 = 3 * ((k+1)/3) := by omega
      have hx : (2:ZMod 7)^(k+1) = 1 := by
        conv_lhs => rw [hk3, pow_mul]
        rw [show (2 : ZMod 7)^3 = 1 by decide, one_pow]
      have hdiv : 7 ∣ (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by
        rw [chain_cast]
        rw [pow_succ] at hx
        linear_combination hx)
      have heq := ((hall 1 (by decide) (by omega)).dvd_iff_eq (by decide : 7 ≠ 1)).1 hdiv
      have := hlarge 1 (by decide)
      omega
  · have hd3 : 3 ≤ d := by obtain ⟨v,hv⟩ := hd; omega
    let N := 2^u + 1
    let i := 2*u-1
    have hk' : 3*u ≤ k := by rw [hkd]; nlinarith [Nat.mul_le_mul_left u hd3]
    have hi : 1 ≤ i := by dsimp [i]; omega
    have hile : i ≤ k+1 := by dsimp [i]; omega
    have hix : i+1 = 2*u := by dsimp [i]; omega
    have hneg : (2:ZMod N)^u = -1 := by
      have hh : ((2:ZMod N)^u + 1) = 0 := by
        have hh' := ZMod.natCast_self N
        change (((2^u+1 : ℕ) : ZMod N)) = 0 at hh'
        push_cast at hh'
        exact hh'
      linear_combination hh
    have hx : (2:ZMod N)^k = -1 := by rw [hkd, pow_mul, hneg, hd.neg_one_pow]
    have hy : (2:ZMod N)^i * 2 = 1 := by
      rw [← pow_succ, hix, mul_comm 2 u, pow_mul, hneg]
      norm_num
    have hdiv : N ∣ (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := (ZMod.natCast_eq_zero_iff _ _).1 (by
      rw [chain_cast, hx]
      linear_combination -hy)
    have hN : 1 < N := by dsimp [N]; have := Nat.two_pow_pos u; omega
    have hexp : 2^(u+1) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hexp
    have hge : 2 ^ 1 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
    have hu2 : 2 ≤ (2:ℕ)^u := by exact Nat.pow_le_pow_right (n := 2) (by decide) hu
    have hnq : N < (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by
      dsimp [N]
      have hsub : 2^k - 1 ≥ 2^u := by omega
      have hh := Nat.mul_le_mul (show 2 ≤ 2^i by simpa using hge) hsub
      omega
    have heq := ((hall i hi hile).dvd_iff_eq hN.ne').1 hdiv
    omega

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) R)
    (hbal : A * B * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R = D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R) : (fun (A B D : ℕ) (R : Finset ℕ) => (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T = d * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T ∧ B * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) U = e * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) U : Prop)) A B D R := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R = D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R) (hpa : p ∣ a) :
        (fun (A B D : ℕ) (R : Finset ℕ) => (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T = d * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T ∧ B * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) U = e * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) U : Prop)) a b D R := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * b * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) (R.erase p) = D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) (R.erase p) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * b * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) (R.erase p))
            = (p*w) * b * ((fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) (R.erase p)) := by ac_rfl
          _ = (p*w) * b * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R := by rw [Finset.mul_prod_erase R (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) hp]
          _ = D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R := hb
          _ = p * (D * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) (R.erase p)) := by
            rw [show (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R = p * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) (R.erase p) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · change p*w * (∏ q ∈ insert p T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q) = d * ∏ q ∈ insert p T, q
        rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T) = d * (p * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T)
        calc p*w * ((fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T) = p * (w * (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) p * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T) := by ac_rfl
          _ = p * (d * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T) := by rw [ht]
          _ = d * (p * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q :=
  le_add_of_nonneg_right (by positivity)

theorem gain_le_total {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) : (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q ≤ (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T := by
  have h : 1 ≤ (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) (T.erase q) := Finset.one_le_prod fun r _ => gain_one_le r
  calc (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q = (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q * 1 := (mul_one _).symm
    _ ≤ (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) (T.erase q) := mul_le_mul_of_nonneg_left h (zero_le_one.trans (gain_one_le _))
    _ = (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T := Finset.mul_prod_erase T (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) hq

theorem prime_mem_of_dvd {R : Finset ℕ} (hr : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) R) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R) : p ∈ R := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hr q hq).1.dvd_iff_eq hp.ne_one).mp hdiv] using hq

theorem neutral_group_impossible {k : ℕ} (hk : 12 ≤ k) {T : Finset ℕ} (hp : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) T)
    (hbal : (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (k+1) * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T = (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T)
    (hratio : ((fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (k+1) : ℚ) * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T = 2 * ((2:ℚ)^k)^2) : False := by
  let X := 2^k
  let Y := X-1
  let A := (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (k+1)
  have hX : 2 ≤ X := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
  have hxy : Y+1 = X := by dsimp [Y]; omega
  have hY : 1 ≤ Y := by omega
  have ha : A = 1+2*X*Y := by dsimp [A, Y, X]; rw [pow_succ]; ring
  have hasq : A < (2*Y+1)^2 := by rw [ha, ← hxy]; nlinarith
  have ha1 : 1 < A := by rw [ha]; nlinarith
  change A * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T = (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T at hbal
  change (A : ℚ) * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T = _ at hratio
  have hratX : (A : ℚ) * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T = 2 * (X : ℚ)^2 := by simpa [X] using hratio
  have lower (q : ℕ) (hq : q ∈ T) : X ≤ q := by
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (hp q hq).1.pos
    have haQ : (A : ℚ) = 1+2*(X : ℚ)*(Y : ℚ) := by exact_mod_cast ha
    have hxyQ : (Y : ℚ)+1 = X := by exact_mod_cast hxy
    have hYQ : (1 : ℚ) ≤ Y := by exact_mod_cast hY
    have h := mul_le_mul_of_nonneg_left (gain_le_total hq) (by positivity : (0:ℚ) ≤ A)
    rw [hratX] at h
    change (A : ℚ) * (1+1/(q:ℚ)) ≤ _ at h
    field_simp at h
    by_contra! hsmall
    have hqY : (q : ℚ) ≤ Y := by exact_mod_cast (show q ≤ Y by omega)
    rw [haQ, ← hxyQ] at h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*(Y:ℚ)+1) (sub_nonneg.mpr hqY)]
  have hT : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp at hbal
    omega
  let r := T.min' hT
  have hr : r ∈ T := Finset.min'_mem T hT
  have hdp (q : ℕ) (hq : q ∈ T) : (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q ∣ (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) hq) A
  have hdr : (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) r = 1 := by
    by_contra hn
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd hn
    have hmem := prime_mem_of_dvd hp hprime (hd.trans (hdp r hr))
    have hle : r ≤ p := Finset.min'_le T p hmem
    have hdo := twice_oddPart_shift_le ((hp _ hr).1.odd_of_ne_two (hp _ hr).2)
    have hpd := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0)) hd
    change p ≤ (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) r at hpd
    change 2 * (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) r ≤ r+1 at hdo
    have := (hp r hr).1.two_le
    omega
  have rootpow := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
  change 2 ^ (1+r).factorization 2 * (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) r = 1+r at rootpow
  rw [hdr,mul_one] at rootpow
  have hkr : k < (1+r).factorization 2 := by
    by_contra! he
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) he
    rw [rootpow] at hh
    have := lower r hr
    change _ ≤ X at hh
    omega
  have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ (1+r).factorization 2 by omega)
  rw [rootpow, pow_succ] at hh
  change X*2 ≤ 1+r at hh
  have hmin (p : ℕ) (h : p ∈ T) : 2*Y+1 ≤ p := by
    have hle : r ≤ p := Finset.min'_le T p h
    omega
  have small (v : ℕ) (hv : 1 < v) (hs : v < (2*Y+1)^2) (hd : v ∣ (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T) : v ∈ T := by
    apply prime_mem_of_dvd hp _ hd
    by_contra hnp
    have hmf := prime_mem_of_dvd hp (Nat.minFac_prime hv.ne') ((Nat.minFac_dvd v).trans hd)
    have hlow := Nat.pow_le_pow_left (hmin _ hmf) 2
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) hnp
    omega
  have hA : A ∈ T := small A ha1 hasq (hbal ▸ dvd_mul_right _ _)
  have hchain (i : ℕ) (hi : i ≤ k+1) : 1 ≤ i → (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i ∈ T := by
    induction hi using Nat.decreasingInduction with
    | self => exact fun _ => hA
    | of_succ i hi ih =>
      intro hi1
      have hcur := ih (by omega : 1 ≤ i+1)
      have h1 : 1 < (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by
        change 1 < 1 + 2^i*Y
        have := Nat.two_pow_pos i
        exact Nat.lt_add_of_pos_right (Nat.mul_pos this (by omega))
      have hle : (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i ≤ A := by
        change 1 + 2^i * Y ≤ 1 + 2^(k+1) * Y
        gcongr
        omega
      have hodd : ¬ 2 ∣ (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by
        have h2i : 2 ∣ 2^i := dvd_pow_self _ (by omega)
        change ¬ 2 ∣ 1 + 2^i * Y
        have hmul := dvd_mul_of_dvd_left h2i Y
        exact fun h => (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_left hmul).mpr h)
      have hd : (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) ((fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (i+1)) = (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by
        have hs : 1+(fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (i+1) = 2^1 * (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k i := by dsimp only; rw [pow_succ]; ring
        dsimp only []
        rw [hs]
        exact Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two hodd
      exact small _ h1 (lt_of_le_of_lt hle hasq) (hd ▸ hdp _ hcur)
  exact no_prime_chain hk (fun i hi hj => (hp _ (hchain i hj hi)).1)

end Erdos1052.Core625



/- Dyadic routing for the square core 19²·181². The generic split support and
neutral-group obstruction are the checked lemmas by @ubuwaits reproduced above.
The cross-multiplication and rounding arguments adapt that author's PrimeDouble625. -/

namespace SquareGroupRouting
open Erdos1052.Core625

private theorem cross {S : Finset ℕ} (hp : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) S) :
    (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) S * ((fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) S) {A d : ℕ}
    (hb : A * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S = d * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S) :
    (A : ℚ) * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) S = (2:ℚ)^(fun (S : Finset ℕ) => (∑ q ∈ S, (1+q).factorization 2 : ℕ)) S * d := by
  have h : (A : ℚ) * ((fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S : ℚ) = (d:ℚ) * ((fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S : ℚ) := by exact_mod_cast hb
  have hz : (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(fun (S : Finset ℕ) => (∑ q ∈ S, (1+q).factorization 2 : ℕ)) S * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (fun (S : Finset ℕ) => (∑ q ∈ S, (1+q).factorization 2 : ℕ)) S * ((fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S : ℚ)) = 2 ^ (fun (S : Finset ℕ) => (∑ q ∈ S, (1+q).factorization 2 : ℕ)) S * (A * ((fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S : ℚ)) := by ring
    _ = _ := by rw [h]; ring

theorem pairs {d e : ℕ} (h : d*e=65341) :
    (d=181 ∧ e=361) ∨ (d=3439 ∧ e=19) ∨ (d=65341 ∧ e=1) ∨
    (e=181 ∧ d=361) ∨ (e=3439 ∧ d=19) ∨ (e=65341 ∧ d=1) := by
  have one {u v : ℕ} (huv : u*v=65341) (hu : 181 ∣ u) :
      (u=181 ∧ v=361) ∨ (u=3439 ∧ v=19) ∨ (u=65341 ∧ v=1) := by
    obtain ⟨w,rfl⟩ := hu
    have hprod : w*v=361 := by
      rw [Nat.mul_assoc] at huv
      omega
    obtain ⟨i,hi,hw⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 19) (m:=2)).mp
      (show w ∣ 19^2 from ⟨v,by simpa using hprod.symm⟩)
    subst w
    interval_cases i <;> norm_num at * <;> omega
  have hdiv : 181 ∣ d*e := by rw [h]; decide
  rcases (show Nat.Prime 181 by norm_num).dvd_mul.mp hdiv with hd|he
  · rcases one h hd with h|h|h <;> tauto
  · rcases one (u:=e) (v:=d) (by simpa [Nat.mul_comm] using h) he with h|h|h <;> tauto

theorem round {E l d : ℕ} {A B : ℚ} (hA : 0<A) (hB : 1≤B) (hcap : B<(2/(65536/65341) : ℚ))
    (hlo : (1-(1/1048576 : ℚ))*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+(1/1048576 : ℚ))*A)
    (hpos : 0<(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d) (hs : ((fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d)*(1+(1/1048576 : ℚ))<2)
    (ht : (2/(65536/65341) : ℚ) < 2*((fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d)*(1-(1/1048576 : ℚ))) (heq : A*B=(2:ℚ)^E*d) :
    A*B=(2:ℚ)^l*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d ∧ (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d*(1-(1/1048576 : ℚ))<B ∧ B<(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d*(1+(1/1048576 : ℚ)) := by
  have rep : A*B=(2:ℚ)^(E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d)*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d := by
    rw [heq, pow_add]
    dsimp only
    field_simp
  have htwoA : 0<(2:ℚ)^(E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) := by positivity
  have lead : E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d=l := by
    rcases lt_trichotomy (E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) l with h|h|h
    · have hh : (2:ℚ)^(E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hpos.le
      have h1 := mul_lt_mul_of_pos_right hhi hpos
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hB hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^(E+(fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hpos.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hpos)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  rw [lead] at rep
  refine ⟨rep, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*((fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d*(1-(1/1048576 : ℚ))) = ((1-(1/1048576 : ℚ))*A)*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d := by ring
      _ < (2:ℚ)^l*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d := mul_lt_mul_of_pos_right hlo hpos
      _ = A*B := rep.symm
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*B = (2:ℚ)^l*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d := rep
      _ < ((1+(1/1048576 : ℚ))*A)*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d := mul_lt_mul_of_pos_right hhi hpos
      _ = A*((fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) d*(1+(1/1048576 : ℚ))) := by ring


theorem three_of_five {T : Finset ℕ} (hp : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) T) {A d : ℕ}
    (hb : A * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T = d * (fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T) (hd : ¬3∣d) (h5 : 5∈T) : 3∈T := by
  have h5d : (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) 5 = 3 := by
    change ordCompl[2] (2^1*3) = 3
    exact Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two (by decide)
  have h3 : 3 ∣ (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T :=
    (show 3 ∣ (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) 5 by rw [h5d]).trans (Finset.dvd_prod_of_mem (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) h5)
  apply prime_mem_of_dvd hp (by decide : Nat.Prime 3)
  exact ((show Nat.Prime 3 by decide).dvd_mul.mp (hb ▸ dvd_mul_of_dvd_right h3 A)).resolve_left hd

private theorem large_of_five {T : Finset ℕ} (h3 : 3∈T) (h5 : 5∈T) : 8/5 ≤ (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T := by
  have hs : ({3,5} : Finset ℕ) ⊆ T := by
    intro p hp
    rcases (show p=3 ∨ p=5 by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp) with rfl|rfl
    · exact h3
    · exact h5
  have he := Finset.prod_le_prod_of_subset_of_one_le hs
    (fun q _ => zero_le_one.trans (gain_one_le q)) (fun q _ _ => gain_one_le q)
  have hnum : (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) ({3,5} : Finset ℕ) = 8/5 := by norm_num [Finset.prod_insert]
  exact hnum ▸ he

set_option maxHeartbeats 2000000 in
/-- Extract the only possible budget-19 group. -/
theorem exists_nineteen_group {R : Finset ℕ} {k : ℕ} (hk : 21 ≤ k)
    (hp : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) R) (_h3 : 3∈R) (h5 : 5∈R)
    (hb : (2^(4*k+2)+1)*(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R = 65341*(fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) R)
    (hm : (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) R < (2:ℚ)/(65536/65341)) :
    ∃ T : Finset ℕ, T⊆R ∧ 3∉T ∧ 5∉T ∧ (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) T ∧
      (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) T ∣ 19*(fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) T ∧ (19/16:ℚ)*(1-1/1048576) < (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T ∧
      (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T < (19/16:ℚ)*(1+1/1048576) := by
  let X := 2^k
  let l := 2*k+1
  let L := 2^l
  let A := 1+2*X*(X+1)
  let B := (fun (k i : ℕ) => (1 + 2 ^ i * (2 ^ k - 1) : ℕ)) k (k+1)
  have hx : 2097152 ≤ X := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have lx : L = 2*X^2 := by dsimp [L, l, X]; rw [pow_succ,Nat.mul_comm 2 k,pow_mul]; ring
  have bx : B = 1+2*X*(X-1) := by dsimp [B, X]; rw [pow_succ]; ring
  have hAB : A*B = 2^(4*k+2)+1 := by
    rw [show 2^(4*k+2)=L^2 by dsimp [L, l]; rw [← pow_mul]; congr 1; omega,lx,bx]
    let Y := X-1
    change (1+2*X*(X+1))*(1+2*X*Y) = (2*X^2)^2+1
    have hX : X=Y+1 := by dsimp [Y]; omega
    rw [hX]; ring
  obtain ⟨T,U,d,e,_,hunion,hde,hdt,heu⟩ := split_support R hp (show A*B*(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) R=_ by rw [hAB];exact hb)
  have hT : T⊆R := hunion ▸ Finset.subset_union_left
  have hU : U⊆R := hunion ▸ Finset.subset_union_right
  have ht : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) T := fun p h => hp p (hT h)
  have hu : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) U := fun p h => hp p (hU h)
  have mag {S : Finset ℕ} (hs : S⊆R) : (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) S < (2/(65536/65341) : ℚ) :=
    (Finset.prod_le_prod_of_subset_of_one_le hs (fun q _ => zero_le_one.trans (gain_one_le q))
      (fun q _ _ => gain_one_le q)).trans_lt hm
  have lxq : (2:ℚ)^l=2*(X:ℚ)^2 := by exact_mod_cast lx
  have axq : (A:ℚ)=1+2*(X:ℚ)*(X+1) := by dsimp only [A];push_cast;ring
  have bxq : (B:ℚ)=1+2*(X:ℚ)*(X-1) := by rw [bx];push_cast [Nat.cast_sub (show 1≤X by omega)];ring
  have hxq : (2097152:ℚ) ≤ X := by exact_mod_cast hx
  have convex := mul_nonneg (show 0≤(X:ℚ) by positivity) (sub_nonneg.mpr hxq)
  have hA : 0<(A:ℚ) := by rw [axq];positivity
  have hB : 0<(B:ℚ) := by rw [bxq];nlinarith
  have normalize {v : ℕ} (hv : v=1 ∨ v=19 ∨ v=181 ∨ v=361 ∨ v=3439 ∨ v=65341) :
      0<(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) v ∧ (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) v*(1+(1/1048576 : ℚ))<2 ∧ (2/(65536/65341) : ℚ)<2*(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) v*(1-(1/1048576 : ℚ)) := by
    rcases hv with h|h|h|h|h|h <;> subst v <;> norm_num []
  have opts := pairs hde
  have dv : d=1 ∨ d=19 ∨ d=181 ∨ d=361 ∨ d=3439 ∨ d=65341 := by rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have ev : e=1 ∨ e=19 ∨ e=181 ∨ e=361 ∨ e=3439 ∨ e=65341 := by rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  obtain ⟨dp,ds,dl⟩ := normalize dv
  obtain ⟨ep,es,el⟩ := normalize ev
  have rt := round hA (Finset.one_le_prod fun q (_ : q∈T) => gain_one_le q) (mag hT)
    (show (1-(1/1048576 : ℚ))*(A:ℚ)<(2:ℚ)^l by rw [lxq,axq]; nlinarith)
    (show (2:ℚ)^l<(1+(1/1048576 : ℚ))*(A:ℚ) by rw [lxq,axq]; nlinarith)
    dp ds dl (group_ratio ht hdt)
  have ru := round hB (Finset.one_le_prod fun q (_ : q∈U) => gain_one_le q) (mag hU)
    (show (1-(1/1048576 : ℚ))*(B:ℚ)<(2:ℚ)^l by rw [lxq,bxq]; nlinarith)
    (show (2:ℚ)^l<(1+(1/1048576 : ℚ))*(B:ℚ) by rw [lxq,bxq]; nlinarith)
    ep es el (group_ratio hu heu)
  have win {V : Finset ℕ} {C : ℕ} (hvR : V⊆R) (hv : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) V)
      (hvb : C*(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) V=19*(fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) V)
      (hvl : (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 19*(1-(1/1048576 : ℚ))<(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) V) (hvh : (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) V<(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 19*(1+(1/1048576 : ℚ))) :
      ∃ S : Finset ℕ, S⊆R ∧ 3∉S ∧ 5∉S ∧ (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) S ∧
        (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) S ∣ 19*(fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) S ∧ (19/16:ℚ)*(1-1/1048576)<(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) S ∧
        (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) S<(19/16:ℚ)*(1+1/1048576) := by
    have val : (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 19=19/16 := by norm_num []
    refine ⟨V,hvR,?_,?_,hv,hvb ▸ dvd_mul_left ((fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) V) C,by rw [←val]; exact hvl,by rw [←val]; exact hvh⟩
    · intro h;exact (not_lt_of_ge (gain_le_total h)) (hvh.trans (by norm_num [] : (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 19*(1+(1/1048576 : ℚ))<(fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) 3))
    · intro h;exact (not_lt_of_ge (gain_le_total h)) (hvh.trans (by norm_num [] : (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 19*(1+(1/1048576 : ℚ))<(fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) 5))
  have five : 5∈T ∨ 5∈U := Finset.mem_union.mp (hunion ▸ h5)
  have exclude {V : Finset ℕ} {C v : ℕ} (hV : (fun (T : Finset ℕ) => (∀ q ∈ T, q.Prime ∧ q ≠ 2 : Prop)) V)
      (hbV : C*(fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => ((fun (n : ℕ) => (ordCompl[2] n : ℕ)) (1 + q) : ℕ)) q : ℕ)) V=v*(fun (T : Finset ℕ) => (∏ q ∈ T, q : ℕ)) V) (hvh : (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) V<(fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) v*(1+(1/1048576 : ℚ)))
      (hv : v=181 ∨ v=361) : 5∉V := by
    intro hf
    have hn : ¬3∣v := by rcases hv with h|h <;> subst v <;> decide
    have low := large_of_five (three_of_five hV hbV hn hf) hf
    have upp : (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) v*(1+(1/1048576 : ℚ))<8/5 := by rcases hv with h|h <;> subst v <;> norm_num []
    exact (not_lt_of_ge low) (hvh.trans upp)
  rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (five.elim (exclude ht hdt rt.2.2 (Or.inl rfl)) (exclude hu heu ru.2.2 (Or.inr rfl)))
  · exact win hU hu heu ru.2.1 ru.2.2
  · exfalso
    apply neutral_group_impossible (k:=k) (by omega) hu (by simpa [B] using heu)
    simpa [B,show (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 1=1 by norm_num [],lxq,X] using ru.1
  · exact False.elim (five.elim (exclude ht hdt rt.2.2 (Or.inr rfl)) (exclude hu heu ru.2.2 (Or.inl rfl)))
  · exact win hT ht hdt rt.2.1 rt.2.2
  · exfalso
    have lower := mul_le_mul_of_nonneg_left (Finset.one_le_prod fun q (_ : q∈T) => gain_one_le q) hA.le
    have hrat := rt.1
    rw [show (fun (d : ℕ) => ((d:ℚ)/2^((fun (d : ℕ) => (if d=1 then 0 else if d=19 then 4 else if d=181 then 7 else if d=361 then 8 else if d=3439 then 11 else 15 : ℕ)) d) : ℚ)) 1=1 by norm_num [],mul_one,lxq,axq] at hrat
    rw [axq] at lower
    change _ ≤ _ * (fun (T : Finset ℕ) => (∏ q ∈ T, (fun (q : ℕ) => (1 + 1 / (q : ℚ) : ℚ)) q : ℚ)) T at lower
    nlinarith

end SquareGroupRouting

namespace SquareGroup19

/-- Combine the exact support partition with the interval calculation for budget 19. -/
theorem residue_two_group
    (gap : ∀ {T : Finset ℕ}, (∀ q ∈ T, q.Prime) →
      (∀ q ∈ T, 7 ≤ q ∧ q%3=1 ∧ q≠19 ∧ q≠181 ∧ q≠8191 ∧ q≠16381) →
      ((∏ q ∈ T, ordCompl[2] (q+1)) ∣ 19*(∏ q ∈ T,q)) →
      (19:ℚ)/16*(1-1/(2:ℚ)^20) ≤ ∏ q ∈ T,(1+1/(q:ℚ)) →
      (∏ q ∈ T,(1+1/(q:ℚ))) < (19:ℚ)/16*(1+1/(2:ℚ)^20) → False)
    {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (ha : a%4=2)
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p)) : False := by
  obtain ⟨k,R,hk,rfl,h3,h5,props,oddEq,total⟩ := prepare_split hp hout ha E
  have primeR := fun p (h : p ∈ R) => And.intro (props p h).1 (props p h).2.1
  have hb : (2^(4*k+2)+1)*(∏ q ∈ R, ordCompl[2] (1+q)) =
      65341*(∏ q ∈ R,q) := by simpa only [Nat.add_comm 1] using oddEq
  obtain ⟨T,hT,no3,no5,primeT,capacity,lo,hi⟩ :=
    SquareGroupRouting.exists_nineteen_group hk primeR h3 h5 hb total
  change (∏ q ∈ T, ordCompl[2] (1+q)) ∣ 19*(∏ q ∈ T,q) at capacity
  have cap : (∏ q ∈ T, ordCompl[2] (q+1)) ∣ 19*(∏ q ∈ T,q) := by
    simpa only [Nat.add_comm 1] using capacity
  have residues := Core19181Capacity.residue_three (D := 19) cap (fun q h => (primeT q h).1) no3 (by decide)
  apply gap (fun q h => (primeT q h).1) _ cap
  · simpa only [show (2:ℚ)^20=1048576 by norm_num] using lo.le
  · simpa only [show (2:ℚ)^20=1048576 by norm_num] using hi
  · intro q h
    have pri := (primeT q h).1
    have n2 := (primeT q h).2
    have n3 : q ≠ 3 := fun eq => no3 (eq ▸ h)
    have n5 : q ≠ 5 := fun eq => no5 (eq ▸ h)
    have min : 7 ≤ q := by
      by_contra! lt
      interval_cases q <;> norm_num at *
    have ex := (props q (hT h)).2.2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ex
    exact ⟨min,residues q h,ex.1,ex.2.1,ex.2.2.1,ex.2.2.2⟩

end SquareGroup19

namespace Core19181Packed

/-- The closest terminal upper bound in the 45-state dyadically rounded calculation. -/
theorem group19_tightest_leaf :
    (19/16 : ℚ)*(1-1/1048576) - (808170621437228850725514692650449502208/680565470305808198903346479181930184289) =
      1741785724941082737443985452621189832397/11417993897462130207572407004074745998736359424 ∧ (1:ℚ)/10000000 < 1741785724941082737443985452621189832397/11417993897462130207572407004074745998736359424 := by
  constructor <;> norm_num

theorem square_balance_closed {a : ℕ} {S : Finset ℕ}
    (hp : ∀ p∈S,p.Prime ∧ p≠2) (hout : ∀p∈S,p∉({19,181}:Finset ℕ))
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p∈S,(p+1))=2^(a+1)*(19^2*181^2 : ℕ)*(∏ p∈S,p)) : False := by
  by_cases ha : a%4=2
  · exact SquareGroup19.residue_two_group (@Group19.group19_interval_excluded) hp hout ha E
  · apply Core19181.OtherResidues.excluded hp hout E
    by_cases odd : a%2=1
    · exact Or.inl (Nat.odd_iff.mpr odd)
    · exact Or.inr (by omega)

theorem square_excluded {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(19^2*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(19^2*181^2 : ℕ)).primeFactors,
        (1+q^(2^a*(19^2*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S,p)) : False := by
  have h2 : 2 ∣ 2^a*(19^2*181^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (19^2*181^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [Core19181.sigma_power_two_times (c:=(19^2*181^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    Core19181.core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  apply square_balance_closed hps hout
  change (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)
  calc
    _ = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl


end Core19181Packed

namespace Core19181Packed

/-- No unitary perfect number has odd powerful core `19² · 181²`.
In [section 10](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L766-L797),
@ubuwaits gave the original proof using supporting Lean lemmas and finite
Python computations. This theorem independently verifies the exclusion in Lean
for every exponent of `2`. -/
theorem excluded_unitary_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ (19^2*181^2 : ℕ) := by
  intro hc
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,repr,_⟩ := h
  by_cases hsmall : n.factorization 2 < 5
  · have hdiv : (19^2*181^2 : ℕ) ∣ n := by
      rw [repr]
      exact (dvd_mul_left (19^2*181^2 : ℕ) (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hsmall with e|e|e <;>
      rw [e] at hdiv <;> norm_num at hdiv
  · exact square_excluded (by omega : 0 < n.factorization 2) hp E

theorem R2_test_set_empty :
    {a : ℕ |
      let b := 2^a*(19^2*181^2 : ℕ)
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)} = ∅ := by
  ext a
  constructor
  · rintro ⟨ha,S,_,_,hp,E⟩
    exact (square_excluded (by omega : 0<a) hp E).elim
  · simp

end Core19181Packed

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
      {a : ℕ |
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ¬ (k = 2 ∧ h = 2) →
    let c := 19^k*181^h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Section 10 of [@ubuwaits's original proof](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L766-L797)
excludes the square core using supporting Lean lemmas and finite Python
computations. This independent Lean verification checks the finite search
and its number-theoretic interpretation before splitting the remaining cores. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro outside inside c ho powerful
  by_cases hf : ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h
  · obtain ⟨k,h,hk,hh,rfl⟩ := hf
    by_cases square : k = 2 ∧ h = 2
    · obtain ⟨rfl,rfl⟩ := square
      apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
      rintro a ⟨ha,S,_,_,hp,E⟩
      exact (Core19181Packed.square_excluded (by omega : 0 < a) hp E).elim
    · exact inside k h hk hh square
  · exact outside c ho powerful hf

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7
