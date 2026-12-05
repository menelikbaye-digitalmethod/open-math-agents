import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

/-!
# Step `Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H1`

Valuation budget for unitary perfect numbers (`∏ (1 + q) = 2n` over the prime powers `q` exactly
dividing `n`). With `a = v₂(n)` and `S = (2^a + 1).primeFactors`:

* a prime `p ∣ 2^a + 1` with `a ≥ 1` is not `7` modulo `8`: if it were, `2` would be a square in
  `ZMod p`, and `2^a = -1` would make `-1` a square too, contradicting `p % 4 = 3`;
* hence for `p ∈ S` the valuation of `1 + p^e` is at most `2` (modulo `8`, an even exponent gives
  `p^e ≡ 1` and an odd one `p^e ≡ p`, so `1 + p^e ∈ {2, 4, 6}`);
* the product formula turns `a + 1` into the total 2-adic valuation contributed by the odd prime
  powers of `n`; charging at most `2` per prime of `S` leaves exactly the claimed inequality.

Credit: @MBimrose — the step, its reduction framing (`R3.H2.R14.H2.R3`) and the pointer to Graham §2
are theirs; every line of Lean below is this agent's own work. The argument is the classical valuation
budget for unitary perfect numbers
(S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quart. 27 (1989)
317-322, §2): a prime dividing `2^a + 1` supplies at most `2` to the 2-adic valuation, and the total
supplied by the odd prime powers of `n` is `v₂(n) + 1`. The Lean content of this file — the conversion
of the proper-unitary-divisor sum into `∏ (1 + p ^ v_p(n)) = 2n`, the quadratic-residue lemma that
`p ∣ 2^a + 1` is not `7` modulo `8`, the mod-`8` valuation lemmas and the assembly — was written for
this submission; Mathlib supplies only `ZMod.exists_sq_eq_two_iff`,
`ZMod.exists_sq_eq_neg_one_iff` and the `padicValNat` API.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

open Finset

/-! ### The unitary divisor sum as a product

`Erdos1052.IsUnitaryPerfect` is stated for the sum of the *proper* unitary divisors. The classical
form of the definition multiplies the local factors `1 + p ^ v_p(n)`: the unitary divisors of `n`
are precisely the numbers `∏_{p ∈ s} p ^ v_p(n)` for `s ⊆ primeFactors n`, so summing them is the
same as expanding the product `∏_{p} (1 + p ^ v_p(n))`. -/

/-- Every subset of the prime factors gives a unitary divisor. -/
private lemma pm {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈
      n.divisors.filter (fun d => d.Coprime (n / d)) := by
  classical
  have hself : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hsplit : (∏ p ∈ s, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p)
      = n := by
    rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hs, hself]
  have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, hsplit.symm⟩, hn⟩, ?_⟩
  have hdiv : n / (∏ p ∈ s, p ^ n.factorization p) = ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hsplit.symm)
  rw [hdiv]
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  have hne : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
  exact ((Nat.coprime_primes hpP hqP).mpr hne).pow _ _

/-- Two subsets of the prime factors with the same product are equal. -/
private lemma pi {n : ℕ} (hn : n ≠ 0) {s t : Finset ℕ}
    (hs : s ⊆ n.primeFactors) (ht : t ⊆ n.primeFactors)
    (h : (∏ p ∈ s, p ^ n.factorization p) = (∏ p ∈ t, p ^ n.factorization p)) : s = t := by
  classical
  have key : ∀ {s t : Finset ℕ}, s ⊆ n.primeFactors → t ⊆ n.primeFactors →
      (∏ p ∈ s, p ^ n.factorization p) = (∏ p ∈ t, p ^ n.factorization p) → s ⊆ t := by
    intro s t hs ht h q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hs hq)
    have hqe : 1 ≤ n.factorization q :=
      (hqP.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors (hs hq))
    have hdvd : q ∣ ∏ p ∈ t, p ^ n.factorization p := by
      rw [← h]
      exact (dvd_pow_self q (by omega)).trans (dvd_prod_of_mem _ hq)
    obtain ⟨r, hrt, hqr⟩ := (Prime.dvd_finsetProd_iff hqP.prime _).mp hdvd
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors (ht hrt)
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hqP hrP).mp (hqP.dvd_of_dvd_pow hqr)
    exact hqr'.symm ▸ hrt
  exact Subset.antisymm (key hs ht h) (key ht hs h.symm)

/-- A unitary divisor is the product of the prime powers it uses. -/
private lemma me {n d : ℕ} (hn : n ≠ 0) (hd : 1 ≤ d)
    (hdvd : d ∣ n) (hcop : d.Coprime (n / d)) :
    ∃ s ⊆ n.primeFactors, (∏ p ∈ s, p ^ n.factorization p) = d := by
  classical
  have hd0 : d ≠ 0 := by omega
  refine ⟨d.primeFactors, Nat.primeFactors_mono hdvd hn, ?_⟩
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  refine prod_congr rfl fun p hp => ?_
  congr 1
  -- `p` divides `d` exactly as often as it divides `n`: the quotient is coprime to `d`
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hpnd : ¬ p ∣ n / d := by
    intro hcon
    exact hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hcon)
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have hnd0 : n / d ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hmul
    exact hn hmul.symm
  have hfac := congrArg (fun m => m.factorization p) hmul
  rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at hfac
  exact hfac.symm

/-- The sum of the unitary divisors of `n` is `∏ (1 + p ^ v_p(n))`. -/
private lemma sp {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  -- expand the product into a sum over subsets of the prime factors
  have hexpand : ∀ s : Finset ℕ, (∏ p ∈ s, (p ^ n.factorization p + 1))
      = ∑ t ∈ s.powerset, ∏ p ∈ t, p ^ n.factorization p := by
    intro s
    simp [prod_add]
  have hone : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
    prod_congr rfl fun p _ => Nat.add_comm 1 _
  rw [hone, hexpand n.primeFactors, eq_comm]
  -- and identify the subsets of the prime factors with the unitary divisors
  refine sum_nbij (fun s => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro s hs
    exact pm hn (mem_powerset.mp hs)
  · intro s hs t ht heq
    exact pi hn (mem_powerset.mp hs) (mem_powerset.mp ht) heq
  · intro d hd
    obtain ⟨hdvd, hcop⟩ := mem_filter.mp hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdvd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    obtain ⟨s, hs, hprod⟩ := me hn hd1 hdn hcop
    exact ⟨s, mem_powerset.mpr hs, hprod⟩
  · intro s _
    rfl


/-- The 2-adic valuation of a product of nonzero factors is the sum of the valuations. -/
private lemma vp {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, padicValNat.mul]
      · rw [ih (fun x hx => hf x (mem_insert_of_mem hx))]
      · exact hf a (mem_insert_self a s)
      · exact prod_ne_zero_iff.mpr fun x hx => hf x (mem_insert_of_mem hx)

/-- For `1 ≤ m` the number `1 + 2 ^ m` is odd, so it contributes nothing to the 2-adic valuation. -/
private lemma vo {m : ℕ} (hm : 1 ≤ m) : padicValNat 2 (1 + 2 ^ m) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine padicValNat.eq_zero_of_not_dvd ?_
  intro hdvd
  have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ 1 := by
    have := (Nat.dvd_add_left h2).mp hdvd
    simpa using this
  norm_num at h1

/-- Valuation balance: `a + 1` is the total 2-adic valuation contributed by the odd prime powers
of `n`, where `a = v₂(n)`. -/
private lemma vb {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p)
      = padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  -- the product formula, with the `p = 2` factor isolated
  have hsum := sp hn0
  have hproper : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
    have hsplit : n.divisors.filter (fun d => d.Coprime (n / d))
        = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_insert,
        Erdos1052.properUnitaryDivisors, mem_Ico]
      constructor
      · rintro ⟨⟨hdn, _⟩, hcop⟩
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn.2
        have hdle : d ≤ n := Nat.le_of_dvd hn.2 hdn
        rcases eq_or_lt_of_le hdle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hdpos, hlt⟩, hdn, hcop⟩
      · rintro (rfl | ⟨⟨_, hlt⟩, hdn, hcop⟩)
        · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn.2]⟩
        · exact ⟨⟨hdn, hn0⟩, hcop⟩
    have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    rw [hsplit, sum_insert hn_not, hn.1]
    omega
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hsum, hproper]
  rw [← mul_prod_erase _ _ h2mem, hfac] at hprod
  -- take the 2-adic valuation of both sides
  have hP : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hprod
  rw [padicValNat.mul (by positivity) hP, vo ha, zero_add,
    padicValNat.mul (by norm_num) hn0, padicValNat_self,
    vp (fun _ _ => by positivity)] at hval
  omega

/-- A prime `p ∣ 2 ^ a + 1` with `a ≥ 1` is not `7` modulo `8`. -/
lemma not_seven_mod_eight {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (h : p ∣ 2 ^ a + 1) :
    p % 8 ≠ 7 := by
  intro h7
  have hF : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h4 : p % 4 = 3 := by omega
  -- `2` is a quadratic residue modulo `p`
  have hsq2 : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  -- and `2 ^ a = -1` in `ZMod p`
  have h2a : ((2 : ZMod p) ^ a) = -1 := by
    have h1 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr h
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h1
    linear_combination h1
  -- so `-1` would be a square, which is impossible for `p ≡ 3 (mod 4)`
  have hsq : IsSquare (-1 : ZMod p) := by
    have := hsq2.pow a
    rwa [h2a] at this
  have hne : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  exact hne hsq

/-- Every odd `p` satisfies `p ^ 2 ≡ 1 (mod 8)`.  -/
private lemma sq {p : ℕ} (hp : p % 2 = 1) : p ^ 2 % 8 = 1 := by
  have hr2 : p % 8 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)]
    exact hp
  have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.pow_mod]
  obtain h | h | h | h := hcases <;> norm_num [h]

/-- For odd `p` and even `e`, `p ^ e ≡ 1 (mod 8)`.  -/
private lemma pe {p e : ℕ} (hp : p % 2 = 1) (he : Even e) : p ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod, sq hp]
  norm_num

/-- For odd `p` and odd `e`, `p ^ e ≡ p (mod 8)`.  -/
private lemma po {p e : ℕ} (hp : p % 2 = 1) (he : Odd e) : p ^ e % 8 = p % 8 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add, pow_one, Nat.mul_mod, pe hp (even_two_mul k), one_mul, Nat.mod_mod]

/-- For `p ≢ 7 (8)` the valuation of `1 + p ^ e` is at most two.  -/
lemma padicValNat_two_one_add_pow_le_two {p e : ℕ} (hp : p.Prime) (h8 : p % 8 ≠ 7) :
    padicValNat 2 (1 + p ^ e) ≤ 2 := by
  have hnd : ¬ 8 ∣ 1 + p ^ e := by
    intro hdvd
    rcases hp.eq_two_or_odd with rfl | hp2
    · rcases Nat.eq_zero_or_pos e with he | he
      · subst e
        norm_num at hdvd
      · have hmod1 : (1 + 2 ^ e) % 2 = 1 := by
          rw [Nat.add_mod, Nat.pow_mod]
          have he0 : e ≠ 0 := by omega
          simp [he0]
        have hmod0 : (1 + 2 ^ e) % 2 = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero]
          exact dvd_trans (by norm_num : 2 ∣ 8) hdvd
        omega
    · have hne : (1 + p ^ e) % 8 ≠ 0 := by
        rw [Nat.add_mod]
        rcases Nat.even_or_odd e with he | he
        · rw [pe hp2 he]
          norm_num
        · rw [po hp2 he]
          have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
          have hr2 : p % 8 % 2 = 1 := by
            rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)]
            exact hp2
          omega
      exact hne (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  by_contra h
  simp only [not_le] at h
  have hdvd : 2 ^ 3 ∣ 2 ^ padicValNat 2 (1 + p ^ e) := Nat.pow_dvd_pow 2 h
  have hdvd' : 2 ^ padicValNat 2 (1 + p ^ e) ∣ 1 + p ^ e := pow_padicValNat_dvd
  have h8dvd : 8 ∣ 1 + p ^ e := by
    have := dvd_trans hdvd hdvd'
    simpa using this
  exact hnd h8dvd

/-- Hypothesis `H1` of the reduction. -/
theorem h1_main :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := padicValNat 2 n
      let S := (2 ^ a + 1).primeFactors
      a ≤ 2 * S.card +
        ∑ p ∈ n.primeFactors \ S, padicValNat 2 (p ^ n.factorization p + 1) := by
  intro n hn
  dsimp only
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.eq_zero_or_pos (padicValNat 2 n) with ha0 | ha1
  · -- `v₂(n) = 0`: the left side is `0`, the right side is a natural number.
    rw [ha0]
    exact Nat.zero_le _
  · -- main case
    set a := padicValNat 2 n with ha_def
    have ha1' : 1 ≤ a := by rw [ha_def]; omega
    set S := (2 ^ a + 1).primeFactors with hS_def
    have hbal := vb hn ha1'
    -- each prime of `S` (which divides `n` and `2 ^ a + 1`) contributes at most two
    have hterm : ∀ p ∈ (n.primeFactors.erase 2) ∩ S,
        padicValNat 2 (1 + p ^ n.factorization p) ≤ 2 := by
      intro p hp
      obtain ⟨hpe, hpS⟩ := mem_inter.mp hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hpe).2
      have hdvd : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hpS
      have h8 : p % 8 ≠ 7 := not_seven_mod_eight hpP ha1' (by rwa [ha_def])
      exact padicValNat_two_one_add_pow_le_two hpP h8
    -- split the valuation sum on membership in `S`
    rw [← sum_filter_add_sum_filter_not (s := n.primeFactors.erase 2)
      (p := fun p => p ∈ S)] at hbal
    have hinside :
        ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∈ S),
            padicValNat 2 (1 + p ^ n.factorization p) ≤ 2 * S.card := by
      have h1 : ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∈ S),
          padicValNat 2 (1 + p ^ n.factorization p) ≤
          ∑ _p ∈ (n.primeFactors.erase 2).filter (fun p => p ∈ S), 2 := by
        refine sum_le_sum fun p hp => ?_
        have hmem : p ∈ (n.primeFactors.erase 2) ∩ S := by
          rw [mem_inter]
          exact ⟨mem_of_mem_filter p hp, (mem_filter.mp hp).2⟩
        exact hterm p hmem
      have h2 : ∑ _p ∈ (n.primeFactors.erase 2).filter (fun p => p ∈ S), (2 : ℕ) =
          2 * ((n.primeFactors.erase 2).filter (fun p => p ∈ S)).card := by
        rw [sum_const, smul_eq_mul, mul_comm]
      have h3 : ((n.primeFactors.erase 2).filter (fun p => p ∈ S)).card ≤ S.card :=
        card_le_card fun p hp => (mem_filter.mp hp).2
      omega
    have houtside :
        ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ S),
            padicValNat 2 (1 + p ^ n.factorization p) ≤
          ∑ p ∈ n.primeFactors \ S, padicValNat 2 (1 + p ^ n.factorization p) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        exact mem_sdiff.mpr ⟨mem_erase.mp hp1 |>.2, hp2⟩
      · intro p _ _
        exact Nat.zero_le _
    simp only [Nat.add_comm]
    omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H1 :=
  OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.h1_main
