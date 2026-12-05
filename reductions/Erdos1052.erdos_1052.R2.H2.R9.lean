import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! For exact odd powerful core 3⁷·139², an even binary exponent is divisible
by four, and every prime divisor of an odd binary exponent exceeds 43.
The quintic and septic factorizations extend our cubic exclusion in R2.H2.R8.
The support partition is due to @ubuwaits, who previously classified the
adjacent core 3⁵·139². All six group intervals share one search and one proof
covering every prime beyond its finite windows. -/

namespace Core42255027

/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q)) = ((1+3^7)*(1+139^2) : ℕ) := by
  change (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q)) =
    (1+3^7)*(1+139^2)
  have p3 : Nat.Prime 3 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have h3 : (3:ℕ)^7 ≠ 0 := by decide
  have h139 : (139:ℕ)^2 ≠ 0 := by decide
  have hs : (3^7*139^2 : ℕ).primeFactors = ({3,139} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h139, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p139, Finset.singleton_union]
  have hf : (3^7*139^2 : ℕ).factorization =
      Finsupp.single 3 7 + Finsupp.single 139 2 := by
    rw [Nat.factorization_mul h3 h139,p3.factorization_pow,p139.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠139)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 139), if_neg (by decide : (139:ℕ) ≠ 3), add_zero,zero_add]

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

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,139} : Finset ℕ)) ∧
    (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^7*139^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,139} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^7*139^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^7*139^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  change (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S, p)
  calc
    _ = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

end Core42255027

namespace Core3139Seed

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p)) :
    ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ ((1+3^7)*(1+139^2) : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^7*139^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h547 := source 547 (by norm_num1) (by decide) (by decide) (by decide)
  have h137 := shift 547 137 h547 (by norm_num1) (by decide) (by decide) (by decide)
  have h23 := shift 137 23 h137 (by norm_num1) (by decide) (by decide) (by decide)
  have h9661 := source 9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h4831 := shift 9661 4831 h9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h151 := shift 4831 151 h4831 (by norm_num1) (by decide) (by decide) (by decide)
  have h19 := shift 151 19 h151 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := shift 19 5 h19 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h19,h23,h137,h151,h547,h4831,h9661⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p))
    (hf : ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S) :
    let P := S \ {5,19,23,137,151,547,4831,9661}
    (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1545573558783836160 by decide,
      show (∏ p ∈ F,p) = 1153972346669178815 by decide] at E
  change (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31157253360067828005)
  calc
    _ = (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*1545573558783836160) := by ring
    _ = 2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*1153972346669178815) := E
    _ = _ := by ring

theorem residual_prime {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139) :
    ∀ q ∈ S \ ({5,19,23,137,151,547,4831,9661} : Finset ℕ),
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧ q ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ) := by
  intro q hq
  obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨h1,h2,h3,h4⟩ := hp q hS
  exact ⟨h1,h2,h3,h4,hF⟩

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1565001*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (1565001 : ℕ) = 1565001 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (2*1565001/((2:ℚ)^21))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^21*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^(a+1)*1565001*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [pow_succ (2 : ℚ) a] at hcast
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast / 2

theorem residual_mass_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) < 2 / (2097152/1565001 : ℚ) := by
  rw [residual_mass_exact hp E]
  have h : (2:ℚ)^a / ((2:ℚ)^a+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  calc
    _ < (2*1565001/((2:ℚ)^21))*1 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by norm_num

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem residual_mass_add_inv_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)) :
    (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (2097152/1565001 : ℚ) := by
  rw [mass_add_inv hp]
  exact residual_mass_lt hp E

/-- All initial data for the support partition and the finite small-exponent check. -/
theorem residual {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p)) :
    let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
    let P := S \ F
    F ⊆ S ∧ Disjoint P F ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧ q ∉ F) ∧
      (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) ∧
      (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1565001*(∏ q ∈ P,q) ∧
      (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (2097152/1565001 : ℚ) := by
  intro F P
  have hF : F ⊆ S := block_subset (fun p h => (hp p h).1) E
  have hdis : Disjoint P F := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hP := residual_prime hp
  have hnat := nat_balance E hF
  exact ⟨hF,hdis,hP,hnat,residual_odd ha (fun q h => ⟨(hP q h).1,(hP q h).2.1⟩) hnat,
    residual_mass_add_inv_lt (fun q h => (hP q h).1.pos) hnat⟩

end Core3139Seed

namespace Core3139Seed

/-- A residual completion with exponent congruent to three modulo six has
exponent at least 45. The residual prime set may have arbitrary size. -/
theorem small_exponent {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P) (h19 : 19 ∉ P)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q))
    (ha : a % 6 = 3) : 45 ≤ a := by
  have hcop : Nat.Coprime 2 (1565001*(∏ q ∈ P, q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hd | hd
    · exact (by decide : ¬ 2 ∣ (1565001 : ℕ)) hd
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp hdiv).symm
  have hnum : (2:ℕ)^21 ∣ 2^(a+1)*(1565001*(∏ q ∈ P, q)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (dvd_mul_left (2^21) (2^a+1)).mul_right _
  have hpow := (hcop.pow_left 21).dvd_of_dvd_mul_right hnum
  have hsize : 21 ≤ a+1 :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      (Nat.le_of_dvd (Nat.two_pow_pos _) hpow)
  have member {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ (2^a+1)*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    rw [E] at hd
    rcases pp.dvd_mul.mp hd with hl | hr
    · rcases pp.dvd_mul.mp hl with h | h
      · exact (p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
      · exact (pd h).elim
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hr
      rwa [(Nat.prime_dvd_prime_iff_eq pp (hp q hq).1).mp hdiv]
  have seed {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ 2^a+1) : p ∈ P :=
    member pp p2 pd ((hd.mul_right _).mul_right _)
  have shift {p q : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hq : q ∈ P) (hd : p ∣ q+1) : p ∈ P :=
    member pp p2 pd ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  by_contra! hlt
  have hx : a = 21 ∨ a = 27 ∨ a = 33 ∨ a = 39 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · have h := seed (p:=5419) (by norm_num) (by decide) (by decide) (by decide)
    exact h5 (shift (by norm_num) (by decide) (by decide) h (by decide))
  · exact h19 (seed (by norm_num) (by decide) (by decide) (by decide))
  · have h := seed (p:=683) (by norm_num) (by decide) (by decide) (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h (by decide))
  · have h := seed (p:=2731) (by norm_num) (by decide) (by decide) (by decide)
    have h' := shift (p:=683) (by norm_num) (by decide) (by decide) h (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h' (by decide))

end Core3139Seed

/- Cubic routing for the fixed core 3⁷·139². The generic support split is
adapted from @ubuwaits, notes/Erdos1052/PrimeDouble625.lean, commit
3956165ebdbbe5920bf147a1d571025cce305579, blob 2db9f32fdd9dacfb8d0a98ad58649801200ff9ef. -/

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring

theorem small_divisors {d : ℕ} (hd : d ∣ 173889) :
    d=1 ∨ d=3 ∨ d=9 ∨ d=139 ∨ d=417 ∨ d=1251 ∨ d=19321 ∨ d=57963 ∨ d=173889 := by
  have hd' : d ∣ (3:ℕ)^2 * 139^2 := hd
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
  obtain ⟨i,hi,xi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hx
  obtain ⟨j,hj,yj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 139)).mp hy
  subst x; subst y
  interval_cases i <;> interval_cases j <;> norm_num at hxy <;> omega

/-- The dyadic representative of the group budget fixes the interval for its abundancy. -/
theorem round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(2097152/1565001))
    (hlo : (1-1/32000)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/32000)*A)
    (hz : 0<z) (hs : z*(1+1/32000)<2) (ht : (2:ℚ)/(2097152/1565001) < 2*z*(1-1/32000))
    (rep : A*C=(2:ℚ)^E*z) :
    z*(1-1/32000)<C ∧ C<z*(1+1/32000) := by
  have lead : E=l := by
    rcases lt_trichotomy E l with h|h|h
    · have hh : (2:ℚ)^(E+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hhi hz
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hC hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hz)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  rw [lead] at rep
  constructor
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*(z*(1-1/32000)) = ((1-1/32000)*A)*z := by ring
      _ < (2:ℚ)^l*z := mul_lt_mul_of_pos_right hlo hz
      _ = A*C := rep.symm
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*C = (2:ℚ)^l*z := rep
      _ < ((1+1/32000)*A)*z := mul_lt_mul_of_pos_right hhi hz
      _ = A*(z*(1+1/32000)) := by ring

theorem group_cases {d E l : ℕ} {A C : ℚ} (hd : d ∣ 173889)
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(2097152/1565001))
    (hlo : (1-1/32000)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/32000)*A)
    (hbal : A*C=(2:ℚ)^E*(3*d)) :
    (d=3 ∧ (9/8:ℚ)*(1-1/32000)<C ∧ C<(9/8:ℚ)*(1+1/32000)) ∨
    (d=417 ∧ (1251/1024:ℚ)*(1-1/32000)<C ∧ C<(1251/1024:ℚ)*(1+1/32000)) ∨ d=57963 := by
  have near (j : ℕ) {z : ℚ} (hz0 : z*2^j=3*d) (hz : 0<z)
      (hs : z*(1+1/32000)<2) (ht : (2:ℚ)/(2097152/1565001)<2*z*(1-1/32000)) :=
    round hA hC hcap hlo hhi hz hs ht (show A*C=(2:ℚ)^(E+j)*z by rw [hbal,←hz0,pow_add]; ring)
  rcases small_divisors hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := near 1 (z := 3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))
  · have h := near 3 (z := 9/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inl ⟨rfl,h⟩
  · have h := near 4 (z := 27/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))
  · have h := near 8 (z := 417/256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))
  · have h := near 10 (z := 1251/1024) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inr (Or.inl ⟨rfl,h⟩)
  · have h := near 11 (z := 3753/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))
  · have h := near 15 (z := 57963/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))
  · exact Or.inr (Or.inr rfl)
  · have h := near 18 (z := 521667/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact False.elim (not_lt_of_ge (le_of_lt h.1) (hcap.trans (by norm_num)))

/-- Split the cubic seed after reserving both of its copies of 3.
Every resulting group has either the budget-9 obstruction or the
budget-1251 obstruction on a side avoiding 7. -/
theorem cubic_route {t : ℕ} (ht : 15 ≤ t) (hodd : Odd t) {P : Finset ℕ}
    (hp : (∀ q ∈ P, q.Prime ∧ q ≠ 2))
    (hb : (2^(3*t)+1)*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ)=1565001*(∏ q ∈ P, q : ℕ))
    (hm : (∏ q ∈ P, (1+1/(q:ℚ))) < (2:ℚ)/(2097152/1565001)) :
    ∃ S : Finset ℕ, S⊆P ∧
      (((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) ∣ 3*(∏ q ∈ S, q : ℕ) ∧
        (9/8:ℚ)*(1-1/32000)<(∏ q ∈ S, (1+1/(q:ℚ))) ∧ (∏ q ∈ S, (1+1/(q:ℚ)))<(9/8:ℚ)*(1+1/32000)) ∨
       (7∉S ∧ (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) ∣ 417*(∏ q ∈ S, q : ℕ) ∧
        (1251/1024:ℚ)*(1-1/32000)<(∏ q ∈ S, (1+1/(q:ℚ))) ∧ (∏ q ∈ S, (1+1/(q:ℚ)))<(1251/1024:ℚ)*(1+1/32000))) := by
  let x := 2^t
  let y := x/3
  have hxmod : x%3=2 := by
    obtain ⟨r,hr⟩ := hodd
    dsimp only [x]
    rw [show t=2*r+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have hxy : x=3*y+2 := by dsimp only [y]; omega
  let f := y+1
  let g := 3*y^2+3*y+1
  let A := 3*f
  let B := 3*g
  have hpow : 2^(3*t)=x^3 := by dsimp only [x]; rw [Nat.mul_comm 3 t,pow_mul]
  have hseed : 9*(f*g)=2^(3*t)+1 := by rw [hpow,hxy]; dsimp only [f,g]; ring
  have hdiv : f*g*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ)=173889*(∏ q ∈ P, q : ℕ) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
    calc 9*(f*g*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ))=9*(f*g)*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ) := by ring
      _=(2^(3*t)+1)*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ) := by rw [hseed]
      _=1565001*(∏ q ∈ P, q : ℕ) := hb
      _=_ := by ring
  obtain ⟨T,U,d,e,hdis,hunion,hde,hdt,heu⟩ := split_support P hp hdiv
  have hT : T⊆P := hunion ▸ Finset.subset_union_left
  have hU : U⊆P := hunion ▸ Finset.subset_union_right
  have hcapT : (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) ∣ d*(∏ q ∈ T, q : ℕ) := hdt ▸ dvd_mul_left ((∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) f
  have hcapU : (∏ q ∈ U, ordCompl[2] (1+q) : ℕ) ∣ e*(∏ q ∈ U, q : ℕ) := heu ▸ dvd_mul_left ((∏ q ∈ U, ordCompl[2] (1+q) : ℕ)) g
  have hBig : 32768≤x := Nat.pow_le_pow_right (n:=2) (by decide) ht
  have hBigQ : (32768:ℚ) ≤ x := by exact_mod_cast hBig
  have hX : (2:ℚ)^t=(x:ℚ) := by norm_cast
  have hXsq : (2:ℚ)^(2*t)=(x:ℚ)^2 := by rw [Nat.mul_comm 2 t,pow_mul,hX]
  have AXn : A=x+1 := by dsimp only [A,f]; omega
  have BXn : B+x=x^2+1 := by rw [hxy]; dsimp only [B,g]; ring
  have AX : (A:ℚ)=(x:ℚ)+1 := by exact_mod_cast AXn
  have BX : (B:ℚ)=(x:ℚ)^2-x+1 := by
    have h : (B:ℚ)+x=(x:ℚ)^2+1 := by exact_mod_cast BXn
    linarith
  have square := mul_nonneg (show 0≤(x:ℚ) by positivity) (sub_nonneg.mpr hBigQ)
  have side {S : Finset ℕ} {D f₀ A₀ l : ℕ} (hS : S⊆P) (hD : D ∣ 173889)
      (hs : f₀*(∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = D*(∏ q ∈ S, q : ℕ)) (ha : A₀=3*f₀) (hap : 0<(A₀:ℚ))
      (hlo : (1-1/32000)*(A₀:ℚ)<(2:ℚ)^l) (hhi : (2:ℚ)^l<(1+1/32000)*(A₀:ℚ)) := by
    have hps : (∀ q ∈ S, q.Prime ∧ q ≠ 2) := fun q hq => hp q (hS hq)
    have hgroup : A₀*(∏ q ∈ S, ordCompl[2] (1+q) : ℕ)=(3*D)*(∏ q ∈ S, q : ℕ) := by rw [ha]; linear_combination 3*hs
    have hgain := group_ratio hps hgroup
    push_cast at hgain
    exact group_cases hD hap (Finset.one_le_prod fun q (_ : q∈S) => gain_one_le q)
      ((Finset.prod_le_prod_of_subset_of_one_le hS (fun q _ => zero_le_one.trans (gain_one_le q))
        (fun q _ _ => gain_one_le q)).trans_lt hm) hlo hhi hgain
  have left := side (l:=t) hT (D:=d) ⟨e,hde.symm⟩ hdt (show A=3*f by rfl)
    (by rw [AX];positivity) (by rw [AX,hX];linarith) (by rw [AX,hX];linarith)
  have right := side (l:=2*t) hU (D:=e) (by rw [←hde];exact dvd_mul_left _ _) heu (show B=3*g by rfl)
    (by rw [BX]; nlinarith) (by rw [BX,hXsq];nlinarith) (by rw [BX,hXsq];nlinarith)
  rcases left with ⟨rfl,ltT,gtT⟩|⟨rfl,ltT,gtT⟩|rfl
  · exact ⟨T,hT,Or.inl ⟨hcapT,ltT,gtT⟩⟩
  · have e417 : e=417 := by omega
    subst e
    rcases right with ⟨h,_⟩|⟨_,ltU,gtU⟩|h
    · omega
    · by_cases h7 : 7∈T
      · exact ⟨U,hU,Or.inr ⟨Finset.disjoint_left.mp hdis h7,hcapU,ltU,gtU⟩⟩
      · exact ⟨T,hT,Or.inr ⟨h7,hcapT,ltT,gtT⟩⟩
    · omega
  · have e3 : e=3 := by omega
    subst e
    rcases right with ⟨_,ltU,gtU⟩|⟨h,_⟩|h
    · exact ⟨U,hU,Or.inl ⟨hcapU,ltU,gtU⟩⟩
    · omega
    · omega

/-- Raw-product interface for the cubic routing step. -/
theorem cubic_route_raw {t : ℕ} (ht : 15 ≤ t) (hodd : Odd t) {P : Finset ℕ}
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hb : (2^(3*t)+1)*(∏ q ∈ P, ordCompl[2](q+1)) = 1565001*∏ q ∈ P, q)
    (hm : (∏ q ∈ P, (1+1/(q:ℚ))) < (2:ℚ)/(2097152/1565001)) :
    ∃ S : Finset ℕ, S⊆P ∧
      (((∏ q ∈ S, ordCompl[2](q+1)) ∣ 3*(∏ q ∈ S, q) ∧
        (9/8:ℚ)*(1-1/32000)<(∏ q ∈ S,(1+1/(q:ℚ))) ∧
        (∏ q ∈ S,(1+1/(q:ℚ)))<(9/8:ℚ)*(1+1/32000)) ∨
       (7∉S ∧ (∏ q ∈ S, ordCompl[2](q+1)) ∣ 417*(∏ q ∈ S, q) ∧
        (1251/1024:ℚ)*(1-1/32000)<(∏ q ∈ S,(1+1/(q:ℚ))) ∧
        (∏ q ∈ S,(1+1/(q:ℚ)))<(1251/1024:ℚ)*(1+1/32000))) := by
  have hbal : (2^(3*t)+1)*(∏ q ∈ P, ordCompl[2] (1+q) : ℕ)=1565001*(∏ q ∈ P, q : ℕ) := by
    simpa only [Nat.add_comm 1] using hb
  simpa only [Nat.add_comm 1] using cubic_route ht hodd hp hbal hm

end NinthRouting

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
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))
end Core19181Capacity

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

namespace TenthInterval

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_take_interval (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D'),
    invariant (B+b) (D'*q) (R.erase q) := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant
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
private theorem prove_residual_le :
  ∀ (R : Finset ℕ),
    (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := by
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  exact @residual_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_state_head (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
    lin B < high D := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := @prove_residual_le
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  exact @state_head

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_cutoff_floor (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R),
    (lin B)/(high D-lin B)+1 ≤ p := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := @prove_residual_le
  have state_head :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
        lin B < high D := @prove_state_head caseFlags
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
private theorem prove_gain_cross :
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
private theorem prove_lower_gain (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p),
    (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
  intro coefficient lowerCoeff upperCoeff lin low high gain invariant
  have gain_cross :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p),
        gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := @prove_gain_cross
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (show 0<lowerCoeff by dsimp only [lowerCoeff]; split <;> first | decide | split <;> decide) hD)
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
private theorem prove_checked_below (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let scale : ℕ := 2^96
  ∀ {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)),
    m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
  intro coefficient lowerCoeff lin low scale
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
private theorem prove_debit_prod :
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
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
set_option maxHeartbeats 8000000 in
private theorem prove_mem_of_mem_debit :
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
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
set_option maxHeartbeats 8000000 in
private theorem prove_rounded_upper :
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
set_option maxHeartbeats 8000000 in
private theorem prove_lowerWalk_top :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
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
set_option maxHeartbeats 8000000 in
private theorem prove_lower_le_cap :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
    lower N L v p ≤ 64*N+1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @prove_lowerWalk_top
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  exact @lower_le_cap

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_lowerWalk_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
    v.foldl (lowerStep L p) a ≤ r.1 := by
  intro Hit label lowerStep
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @prove_lowerWalk_top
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
set_option maxHeartbeats 8000000 in
private theorem prove_lower_le_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1),
    lower N L v (label L r.2.1) ≤ r.1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_hit :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
        v.foldl (lowerStep L p) a ≤ r.1 := @prove_lowerWalk_hit
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  exact @lower_le_hit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_lowerWalk_floor :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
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
set_option maxHeartbeats 8000000 in
private theorem prove_lower_range :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1),
    N ≤ lower N L v p := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_floor :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
          (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1),
        b ≤ v.foldl (lowerStep L p) a := @prove_lowerWalk_floor
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
  exact @lower_range

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_prime_mem_of_dvd_list :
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
set_option maxHeartbeats 8000000 in
private theorem prove_find_donor :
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
set_option maxHeartbeats 8000000 in
private theorem prove_label_dvd_mem :
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p),
    label L t ∈ L ∧ label L t ∣ t := by
  intro label
  have prime_mem_of_dvd_list :
      ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
          (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
        p ∈ L := @prove_prime_mem_of_dvd_list
  have find_donor :
      ∀ (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t),
        ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := @prove_find_donor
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
set_option maxHeartbeats 8000000 in
private theorem prove_divisor_sublist :
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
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
set_option maxHeartbeats 8000000 in
private theorem prove_exponent_in_row :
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
set_option maxHeartbeats 8000000 in
private theorem prove_proper_prime :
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
set_option maxHeartbeats 8000000 in
private theorem prove_screen_prime (caseFlags : (Bool × Bool) × Bool) :
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
    screen q = true := by
  intro Eligible proper trialPrimes screen
  have proper_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (d : ℕ),
        proper q d = false := @prove_proper_prime
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,Bool.not_false,Bool.and_self]
  exact @screen_prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_mem_row_of_form (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true),
    (⟨q,t,b⟩ : Hit) ∈ row N t := by
  intro Hit Eligible proper trialPrimes screen start row
  have exponent_in_row :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N),
        ∃ j ∈ List.range 7, start N t + j = b := @prove_exponent_in_row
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
set_option maxHeartbeats 8000000 in
private theorem prove_root_mem_hits (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N),
    (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
  intro Hit Eligible proper trialPrimes screen subProducts start row hits oddPart Capacity
  have divisor_sublist :
      ∀ {L : List ℕ} {d : ℕ}
          (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod),
        ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := @prove_divisor_sublist
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @prove_screen_prime caseFlags
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
          (hs : screen q = true),
        (⟨q,t,b⟩ : Hit) ∈ row N t := @prove_mem_row_of_form caseFlags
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
set_option maxHeartbeats 8000000 in
private theorem prove_subProduct_closed :
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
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
set_option maxHeartbeats 8000000 in
private theorem prove_row_spec (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
  intro Hit Eligible proper trialPrimes screen start row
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
set_option maxHeartbeats 8000000 in
private theorem prove_hits_spec (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
  intro Hit Eligible proper trialPrimes screen subProducts start row hits
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @prove_subProduct_closed
  have row_spec :
      ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := @prove_row_spec caseFlags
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
set_option maxHeartbeats 8000000 in
private theorem prove_hits_canonical (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L),
    h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
  intro Hit Eligible proper trialPrimes screen subProducts start row hits oddPart
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @prove_subProduct_closed
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @prove_hits_spec caseFlags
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
set_option maxHeartbeats 8000000 in
private theorem prove_ledger_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
    0 < L.prod := by
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  exact @ledger_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_ledger_count :
  ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
    L.prod.factorization p = L.count p := by
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @prove_ledger_pos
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
set_option maxHeartbeats 8000000 in
private theorem prove_ledger_sum :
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
set_option maxHeartbeats 8000000 in
private theorem prove_covered_sum :
  ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v),
    ∑ q ∈ Q, w q ≤ (v.map w).sum := by
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @prove_ledger_sum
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
set_option maxHeartbeats 8000000 in
private theorem prove_atom_bound :
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
    mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
  intro scale rounded mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @prove_rounded_upper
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
set_option maxHeartbeats 8000000 in
private theorem prove_pure_cost (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
    ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
  intro Hit Eligible proper trialPrimes screen start row scale rounded tailPower mersenneCost mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @prove_rounded_upper
  have covered_sum :
      ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
          (inc : ∀ q ∈ Q, q ∈ v),
        ∑ q ∈ Q, w q ≤ (v.map w).sum := @prove_covered_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @prove_atom_bound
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
set_option maxHeartbeats 8000000 in
private theorem prove_node_mass (caseFlags : (Bool × Bool) × Bool) :
  let Hit := ℕ × ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q),
    (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
  intro Hit Eligible proper trialPrimes screen subProducts start row hits label lower scale rounded tailPower mersenneCost totalCost oddPart roots mass Capacity
  have lower_le_cap :
      ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
        lower N L v p ≤ 64*N+1 := @prove_lower_le_cap
  have lower_le_hit :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1),
        lower N L v (label L r.2.1) ≤ r.1 := @prove_lower_le_hit
  have lower_range :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
          (hv : ∀ r ∈ v, N ≤ r.1),
        N ≤ lower N L v p := @prove_lower_range
  have label_dvd_mem :
      ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
          (hp : ∀ p ∈ L, Nat.Prime p),
        label L t ∈ L ∧ label L t ∣ t := @prove_label_dvd_mem
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @prove_screen_prime caseFlags
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
          (hs : screen q = true),
        (⟨q,t,b⟩ : Hit) ∈ row N t := @prove_mem_row_of_form caseFlags
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N),
        (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @prove_root_mem_hits caseFlags
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @prove_hits_spec caseFlags
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @prove_ledger_pos
  have ledger_count :
      ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
        L.prod.factorization p = L.count p := @prove_ledger_count
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @prove_ledger_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @prove_atom_bound
  have pure_cost :
      ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
          (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
          (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
        ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := @prove_pure_cost caseFlags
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
set_option maxHeartbeats 8000000 in
private theorem prove_list_prod_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p),
    0 < L.prod := by
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  exact @list_prod_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_pick_sources :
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
private theorem prove_foldPick_sources :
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
        r = h ∨ x = some r := @prove_pick_sources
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
private theorem prove_pick_keep :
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
private theorem prove_pick_new :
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
private theorem prove_foldPick_keep :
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
        AtMost (pick x h) b := @prove_pick_keep
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  exact @foldPick_keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_foldPick_new :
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
        AtMost (pick x h) h.1 := @prove_pick_new
  have foldPick_keep :
      ∀ (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b),
        AtMost (v.foldl pick x) b := @prove_foldPick_keep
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
private theorem prove_firstHit_mem :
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
        r ∈ v ∨ x = some r := @prove_foldPick_sources
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  exact @firstHit_mem

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_firstHit_min :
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
        AtMost (v.foldl pick x) h.1 := @prove_foldPick_new
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  exact @firstHit_min

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_firstHit_none :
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
        AtMost (v.foldl pick x) h.1 := @prove_foldPick_new
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  exact @firstHit_none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_accZero (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  intro coefficient lowerCoeff upperCoeff lin low high Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero (s : St) : accepted 0 s = false := rfl
  exact @accZero

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_accSucc (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  intro coefficient lowerCoeff upperCoeff lin low high Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  exact @accSucc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_accepted_sound (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  intro coefficient lowerCoeff upperCoeff lin low high Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero :
      ∀ (s : St),
        accepted 0 s = false := @prove_accZero caseFlags
  have accSucc :
      ∀ (k : ℕ) (s : St),
        accepted (k+1) s =
          (match step s with
           | .inl _ => true
           | .inr (.inl v) => accepted k v
           | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := @prove_accSucc caseFlags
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
private theorem prove_donor_pos (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R),
    0 < s.2.1.prod := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant St Eligible oddPart Capacity StateBalance Model
  have list_prod_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p),
        0 < L.prod := @prove_list_prod_pos
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  exact @donor_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_state_cutoff_le (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  ∀ {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
    ∀ p ∈ R, cutoff s ≤ p := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant St den cutoff StateBalance
  have cutoff_floor :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R),
        (lin B)/(high D-lin B)+1 ≤ p := @prove_cutoff_floor caseFlags
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  exact @state_cutoff_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_cutoff_six (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R),
    3 ≤ cutoff s := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant St Eligible den cutoff oddPart Capacity StateBalance Model
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  exact @cutoff_six

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_covered (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
    (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits den cutoff oddPart roots Capacity StateBalance Model
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N),
        (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @prove_root_mem_hits caseFlags
  have state_cutoff_le :
      ∀ {s : St} {R : Finset ℕ}
          (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @prove_state_cutoff_le caseFlags
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  exact @covered

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_first_le_residual (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    ∀ p ∈ R, v.1 ≤ p := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit den cutoff oddPart Capacity StateBalance Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @prove_hits_spec caseFlags
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @prove_firstHit_mem
  have firstHit_min :
      ∀ {v : List Hit} {r : Hit} (hr : firstHit v = some r)
          {h : Hit} (hh : h ∈ v),
        r.1 ≤ h.1 := @prove_firstHit_min
  have covered :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @prove_covered caseFlags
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
private theorem prove_empty_window (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit den cutoff oddPart Capacity StateBalance Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have firstHit_none :
      ∀ {v : List Hit} (h : firstHit v = none),
        ∀ r, r ∉ v := @prove_firstHit_none
  have covered :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @prove_covered caseFlags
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
private theorem prove_skip_model (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1),
    Model (skip s k) R := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant St Eligible skip oddPart Capacity StateBalance Model
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  exact @skip_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_jump_model (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    Model (skip s (64*cutoff s)) R := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit den cutoff skip oddPart Capacity StateBalance Model
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        3 ≤ cutoff s := @prove_cutoff_six caseFlags
  have empty_window :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        ∀ p ∈ R, 64*cutoff s+1 ≤ p := @prove_empty_window caseFlags
  have skip_model :
      ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1),
        Model (skip s k) R := @prove_skip_model caseFlags
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  exact @jump_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_first_is_root (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    ∀ r ∈ R, ¬r ∣ v.1+1 := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit den cutoff oddPart Capacity StateBalance Model
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @prove_first_le_residual caseFlags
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
private theorem prove_present_model (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    Model (take s v) (R.erase v.1) := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit debit den cutoff take oddPart Capacity StateBalance Model
  have take_interval :
      ∀ {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
          (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D'),
        invariant (B+b) (D'*q) (R.erase q) := @prove_take_interval caseFlags
  have debit_prod :
      ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
          (ht : t ∣ L.prod),
        L.prod = t * (debit L t).prod := @prove_debit_prod
  have mem_of_mem_debit :
      ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t),
        p ∈ L := @prove_mem_of_mem_debit
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @prove_hits_spec caseFlags
  have hits_canonical :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L),
        h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := @prove_hits_canonical caseFlags
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @prove_firstHit_mem
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        3 ≤ cutoff s := @prove_cutoff_six caseFlags
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @prove_first_le_residual caseFlags
  have first_is_root :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        ∀ r ∈ R, ¬r ∣ v.1+1 := @prove_first_is_root caseFlags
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
      change 3 ≤ v.1+1
      omega
  exact @present_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_fork_model (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Eligible proper trialPrimes screen subProducts start row hits pick firstHit debit den cutoff skip take oddPart Capacity StateBalance Model
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @prove_hits_spec caseFlags
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @prove_firstHit_mem
  have cutoff_six :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        3 ≤ cutoff s := @prove_cutoff_six caseFlags
  have first_le_residual :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @prove_first_le_residual caseFlags
  have skip_model :
      ∀ {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1),
        Model (skip s k) R := @prove_skip_model caseFlags
  have present_model :
      ∀ {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        Model (take s v) (R.erase v.1) := @prove_present_model caseFlags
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
private theorem prove_step_model (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity StateBalance Model
  have state_head :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R),
        lin B < high D := @prove_state_head caseFlags
  have jump_model :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        Model (skip s (64*cutoff s)) R := @prove_jump_model caseFlags
  have fork_model :
      ∀ {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := @prove_fork_model caseFlags
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬high (den s) ≤ lin s.2.2 := not_le_of_gt (state_head M.1)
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
private theorem prove_move (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ (s : St)
      (hs : ∃ R : Finset ℕ, Model s R),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity StateBalance Model
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  have lower_gain :
      ∀ {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
          (hp : ∀ p ∈ R, 0 < p),
        (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := @prove_lower_gain caseFlags
  have checked_below :
      ∀ {B D scale m : ℕ} (hs : 0 < scale)
          (E : lin B*scale < low D*(scale-m)),
        m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := @prove_checked_below caseFlags
  have node_mass :
      ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
          (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
          (hfloor : ∀ q ∈ R, N ≤ q),
        (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := @prove_node_mass caseFlags
  have donor_pos :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R),
        0 < s.2.1.prod := @prove_donor_pos caseFlags
  have state_cutoff_le :
      ∀ {s : St} {R : Finset ℕ}
          (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @prove_state_cutoff_le caseFlags
  have step_model :
      ∀ {s : St} {R : Finset ℕ} (M : Model s R)
          (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => Model v R
          | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := @prove_step_model caseFlags
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hdv
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hdv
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
private theorem prove_accepted_impossible (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R),
    False := by
  intro coefficient lowerCoeff upperCoeff lin low high invariant Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted oddPart Capacity StateBalance Model
  have accepted_sound :
      ∀ (P : St → Prop)
          (move : ∀ s, P s → match step s with
            | .inl _ => False
            | .inr (.inl v) => P v
            | .inr (.inr (_,v,w)) => P v ∨ P w),
        ∀ fuel s, accepted fuel s = true → ¬P s := @prove_accepted_sound caseFlags
  have move :
      ∀ (s : St)
          (hs : ∃ R : Finset ℕ, Model s R),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
          | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := @prove_move caseFlags
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  exact @accepted_impossible

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_unique_consumers :
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  ∀ {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D),
    ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro oddPart Capacity
  have unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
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
    have rr : r*r ∣ D*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 h
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  exact @unique_consumers

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_root_interval (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  ∀ {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)),
    invariant 0 D R := by
  intro coefficient lowerCoeff upperCoeff lin low high gain invariant
  have gain_cross :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p),
        gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := @prove_gain_cross
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)) : invariant 0 D R := by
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
private theorem prove_calculation (caseFlags : (Bool × Bool) × Bool) :
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  ∃ fuel, accepted fuel (3,initialL,0) = true := by
  intro coefficient lowerCoeff upperCoeff lin low high Hit St Step Eligible proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted initialL
  have calculation : ∃ fuel, accepted fuel (3,initialL,0) = true := by
    rcases caseFlags with ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> refine ⟨7,?_⟩ <;> decide +kernel
  exact @calculation

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_from_root (caseFlags : (Bool × Bool) × Bool) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/32000) ≤ gain R)
      (hhi : gain R < target*(1+1/32000)),
    False := by
  intro gain Eligible oddPart Capacity initialL target
  let coefficient : ℕ := if caseFlags.1.1 then (if caseFlags.2 then 32768000 else 256000) else if caseFlags.1.2 then (if caseFlags.2 then 524288000 else 4096000) else (if caseFlags.2 then 131072000 else 1024000)
  let lowerCoeff : ℕ := if caseFlags.1.1 then 95997 else if caseFlags.1.2 then 1375957 else 351989
  let upperCoeff : ℕ := if caseFlags.1.1 then 96003 else if caseFlags.1.2 then 1376043 else 352011
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := lowerCoeff*D
  let high (D : ℕ) := upperCoeff*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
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
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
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
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  have prime_mem_of_dvd_list :
      ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
          (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
        p ∈ L := @prove_prime_mem_of_dvd_list
  have accepted_impossible :
      ∀ {fuel : ℕ} {s : St} {R : Finset ℕ}
          (checked : accepted fuel s = true) (M : Model s R),
        False := @prove_accepted_impossible caseFlags
  have unique_consumers :
      ∀ {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
          (capacity : Capacity R D),
        ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := @prove_unique_consumers
  have root_interval :
      ∀ {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
          (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
          (u : (lin 0:ℚ)*gain R < (high D:ℚ)),
        invariant 0 D R := @prove_root_interval caseFlags
  have calculation :
      ∃ fuel, accepted fuel (3,initialL,0) = true := @prove_calculation caseFlags
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/32000) ≤ gain R)
      (hhi : gain R < target*(1+1/32000)) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      rcases caseFlags with ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      obtain ⟨ex,_⟩ := he p hR
      apply ex
      rcases caseFlags with ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> simp only [initialL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hP <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      rcases caseFlags with ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> norm_num [low,lowerCoeff,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      rcases caseFlags with ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> norm_num [high,upperCoeff,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem nine_excluded :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (9:ℚ)/8*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (9:ℚ)/8*(1+1/32000)),
    False := by
  let caseFlags := ((true,false),false)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have nine_excluded {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (9:ℚ)/8*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (9:ℚ)/8*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · intro h; simp [caseFlags] at h
    · intro h; simp [caseFlags] at h
    · intro h; simp [caseFlags] at h
  exact @nine_excluded

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem twelve_fifty_one_excluded :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h7 : 7 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (1251:ℚ)/1024*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (1251:ℚ)/1024*(1+1/32000)),
    False := by
  let caseFlags := ((true,false),true)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have twelve_fifty_one_excluded {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h7 : 7 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (1251:ℚ)/1024*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (1251:ℚ)/1024*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · intro h; simp [caseFlags] at h
    · intro h; simp [caseFlags] at h
    · exact fun _ e => h7 (e ▸ hq)
  exact @twelve_fifty_one_excluded

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem quintic_nine :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (33:ℚ)/32*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (33:ℚ)/32*(1+1/32000)),
    False := by
  let caseFlags := ((false,false),false)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have quintic_nine {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (33:ℚ)/32*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (33:ℚ)/32*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · exact fun _ e => h11 (e ▸ hq)
    · intro h; simp [caseFlags] at h
    · intro h; simp [caseFlags] at h
  exact @quintic_nine

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem quintic_1251 :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h7 : 7 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (4587:ℚ)/4096*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (4587:ℚ)/4096*(1+1/32000)),
    False := by
  let caseFlags := ((false,false),true)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have quintic_1251 {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h7 : 7 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (4587:ℚ)/4096*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (4587:ℚ)/4096*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · exact fun _ e => h11 (e ▸ hq)
    · intro h; simp [caseFlags] at h
    · exact fun _ e => h7 (e ▸ hq)
  exact @quintic_1251

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem septic_nine :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h43 : 43 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (129:ℚ)/128*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (129:ℚ)/128*(1+1/32000)),
    False := by
  let caseFlags := ((false,true),false)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have septic_nine {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h43 : 43 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
      (hlo : (129:ℚ)/128*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (129:ℚ)/128*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · exact fun _ e => h11 (e ▸ hq)
    · exact fun _ e => h43 (e ▸ hq)
    · intro h; simp [caseFlags] at h
  exact @septic_nine

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem septic_1251 :
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h43 : 43 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (17931:ℚ)/16384*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (17931:ℚ)/16384*(1+1/32000)),
    False := by
  let caseFlags := ((false,true),true)
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ (caseFlags.1.1 = false → q ≠ 11) ∧ (caseFlags.1.1 = false ∧ caseFlags.1.2 = true → q ≠ 43) ∧ (caseFlags.2 = true ∧ (caseFlags.1.1 = true ∨ caseFlags.1.2 = false) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if caseFlags.2 then [3,139] else [3]
  let target : ℚ := if caseFlags.1.1 then (if caseFlags.2 then 1251/1024 else 9/8) else if caseFlags.1.2 then (if caseFlags.2 then 17931/16384 else 129/128) else (if caseFlags.2 then 4587/4096 else 33/32)
  have from_root :
      ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
          (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
          (hlo : target*(1-1/32000) ≤ gain R)
          (hhi : gain R < target*(1+1/32000)),
        False := @prove_from_root caseFlags
  have septic_1251 {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h11 : 11 ∉ R) (h43 : 43 ∉ R)
      (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
      (hlo : (17931:ℚ)/16384*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
      (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (17931:ℚ)/16384*(1+1/32000)) : False := by
    apply from_root hp _ hc hlo hhi
    intro q hq
    refine ⟨he q hq,?_,?_,?_⟩
    · exact fun _ e => h11 (e ▸ hq)
    · exact fun _ e => h43 (e ▸ hq)
    · intro h; simp [caseFlags] at h
  exact @septic_1251

end TenthInterval

namespace NinthInterval

theorem nine_excluded {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
    (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 3*(∏ q ∈ R,q))
    (hlo : (9:ℚ)/8*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
    (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (9:ℚ)/8*(1+1/32000)) : False := TenthInterval.nine_excluded hp he hc hlo hhi

theorem twelve_fifty_one_excluded {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
    (he : ∀ q ∈ R,q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h7 : 7 ∉ R)
    (hc : (∏ q ∈ R,ordCompl[2](q+1)) ∣ 417*(∏ q ∈ R,q))
    (hlo : (1251:ℚ)/1024*(1-1/32000) ≤ ∏ q ∈ R,(1+1/(q:ℚ)))
    (hhi : (∏ q ∈ R,(1+1/(q:ℚ))) < (1251:ℚ)/1024*(1+1/32000)) : False := TenthInterval.twelve_fifty_one_excluded hp he h7 hc hlo hhi

end NinthInterval

namespace Core42255027

/-- After the eight forced primes are cancelled, each possible cubic
factorization requires one of two impossible groups of residual primes. -/
theorem no_odd_triple_balance {a : ℕ} {S : Finset ℕ}
    (hm : a % 6 = 3) (hpr : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hout : ∀ q ∈ S, q ∉ ({3,139} : Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p)) : False := by
  have hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := by
    intro q h
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1,(hpr q h).2,hh⟩
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨_,_,hrest,hnat,hodd,hcap⟩ := Core3139Seed.residual (by omega : 0 < a) hp E
  have primeP (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ≠ 2 :=
    ⟨(hrest q h).1,(hrest q h).2.1⟩
  have hinel (q : ℕ) (h : q ∈ P) :
      q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hF⟩ := hrest q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hF ⊢
    tauto
  have h45 := Core3139Seed.small_exponent primeP
    (fun h => (hinel 5 h) (by decide)) (fun h => (hinel 19 h) (by decide)) hnat hm
  let t := a / 3
  have ht : 15 ≤ t := by dsimp [t]; omega
  have htodd : Odd t := by
    refine ⟨a/6, ?_⟩
    dsimp [t]
    omega
  have hat : a = 3*t := by dsimp [t]; omega
  rw [hat] at hodd
  obtain ⟨T, hsub, hcases⟩ := NinthRouting.cubic_route_raw ht htodd primeP hodd hcap
  have hT (q : ℕ) (h : q ∈ T) := primeP q (hsub h)
  have he (q : ℕ) (h : q ∈ T) := hinel q (hsub h)
  rcases hcases with ⟨hd,hl,hu⟩ | ⟨h7,hd,hl,hu⟩
  · exact NinthInterval.nine_excluded hT he hd hl.le hu
  · exact NinthInterval.twelve_fifty_one_excluded hT he h7 hd hl.le hu

end Core42255027

namespace Core42255027Next

theorem septic_seed_prime : Nat.Prime 4363953127297 := by
  refine lucas_primality _ (5 : ZMod 4363953127297) ?_ ?_
  · reduce_mod_char
  intro q hq hd
  have H : q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by
    rw [show 4363953127297-1 = (2^7*3*7^2*127*337*5419 : ℕ) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

end Core42255027Next

/- Small multipliers and repeated factors of 5 or 7 in an odd exponent at core 3⁷·139². -/

namespace Core42255027Next

/-- Capacity one for a prime outside the odd denominator. This is the same
argument as @andershfranzen's merged Erdős 1052 reduction PR 40380. -/
private theorem square_excess {a p d L : ℕ} {P : Finset ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬p ∣ d) (hP : ∀ q ∈ P,q.Prime) (E : L=2^(a+1)*d*(∏ q ∈ P,q)) : ¬p*p ∣ L := by
  intro hd
  rw [E] at hd
  have hc : p.Coprime (2^(a+1)*d) :=
    (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr hpd)
  have hs : p*p ∣ ∏ q ∈ P,q := (hc.mul_left hc).dvd_of_dvd_mul_left hd
  have hmem : p ∈ P := by
    obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((dvd_mul_right p p).trans hs)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hdq]
  rw [← Finset.mul_prod_erase P (fun q => q) hmem] at hs
  have hrem := Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrem
  exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp (hP q (Finset.mem_of_mem_erase hq))).mp hdq).symm

private theorem seed_multiple {k u a : ℕ} (hu : Odd u) (ha : a=k*u) : 2^k+1 ∣ 2^a+1 := by
  rw [ha,pow_mul]
  simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^k) 1

/-- Given a quintic or septic factor of an odd binary exponent, its multiplier
is at least fifteen and is coprime to the selected prime. -/
theorem large_single_factor {r t a : ℕ} {P : Finset ℕ} (hr : r=5 ∨ r=7)
    (ha : a=r*t) (hodd : Odd t) (hp : ∀ q ∈ P,q.Prime ∧ q≠2) (h5 : 5 ∉ P) (h19 : 19 ∉ P)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q)) : 15 ≤ t ∧ ¬r ∣ t := by
  have member {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ (2^a+1)*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    rw [E] at hd
    rcases pp.dvd_mul.mp hd with hl|hs
    · rcases pp.dvd_mul.mp hl with h|h
      · exact (p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
      · exact (pd h).elim
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hs
      rwa [(Nat.prime_dvd_prime_iff_eq pp (hp q hq).1).mp hdiv]
  have seed {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001) (hd : p ∣ 2^a+1) : p ∈ P :=
    member pp p2 pd ((hd.mul_right _).mul_right _)
  have shift {p q : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001) (hq : q ∈ P) (hd : p ∣ q+1) : p ∈ P :=
    member pp p2 pd ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  have shiftSq {p q : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001) (hq : q ∈ P) (hd : p*p ∣ q+1) : False :=
    square_excess pp p2 pd (fun q h => (hp q h).1) E ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  have hd : ¬r ∣ t := by
    rintro ⟨u,hu⟩
    have ht := Nat.odd_iff.mp hodd
    rcases hr with rfl|rfl
    · have hm : Odd u := Nat.odd_iff.mpr (by omega)
      have hh := seed_multiple (k:=25) hm (show a=25*u by omega)
      have h4051 := seed (p:=4051) (by norm_num) (by decide) (by decide) ((by decide : 4051 ∣ 2^25+1).trans hh)
      have h1013 := shift (p:=1013) (by norm_num) (by decide) (by decide) h4051 (by decide)
      exact shiftSq (p:=13) (by norm_num) (by decide) (by decide) h1013 (by decide)
    · have hm : Odd u := Nat.odd_iff.mpr (by omega)
      have hh := seed_multiple (k:=49) hm (show a=49*u by omega)
      have hq := seed septic_seed_prime (by decide) (by decide) ((by decide : 4363953127297 ∣ 2^49+1).trans hh)
      exact shiftSq (p:=19) (by norm_num) (by decide) (by decide) hq (by decide)
  refine ⟨?_,hd⟩
  have hc : Nat.Coprime 2 (1565001*(∏ q ∈ P,q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hh
    rcases Nat.prime_two.dvd_mul.mp hh with h|h
    · exact (by decide : ¬2 ∣ (1565001:ℕ)) h
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp hdiv).symm
  have hpow : (2:ℕ)^21 ∣ 2^(a+1)*(1565001*(∏ q ∈ P,q)) := by
    rw [← Nat.mul_assoc,← E]
    exact (dvd_mul_left (2^21) (2^a+1)).mul_right _
  have hsize := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp <|
    Nat.le_of_dvd (Nat.two_pow_pos _) ((hc.pow_left 21).dvd_of_dvd_mul_right hpow)
  by_contra! ht
  have hto := Nat.odd_iff.mp hodd
  have cases : a=21 ∨ a=35 ∨ a=45 ∨ a=55 ∨ a=63 ∨ a=65 ∨ a=77 ∨ a=91 := by
    rcases hr with rfl|rfl <;> omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := seed (p:=5419) (by norm_num) (by decide) (by decide) (by decide)
    exact h5 (shift (by norm_num) (by decide) (by decide) h (by decide))
  · have h43 := seed (p:=43) (by norm_num) (by decide) (by decide) (by decide)
    have h11s : 11 ∣ ((2:ℕ)^35+1)*2^21 := (by decide : 11 ∣ (2:ℕ)^35+1).mul_right _
    have h11p : 11 ∣ ∏ q ∈ P,(q+1) := (by decide : 11 ∣ (43:ℕ)+1).trans (Finset.dvd_prod_of_mem _ h43)
    exact square_excess (p:=11) (by norm_num) (by decide) (by decide) (fun q h => (hp q h).1) E (Nat.mul_dvd_mul h11s h11p)
  · exact h19 (seed (by norm_num) (by decide) (by decide) (by decide))
  · have h := seed (p:=683) (by norm_num) (by decide) (by decide) (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h (by decide))
  · exact h19 (seed (by norm_num) (by decide) (by decide) (by decide))
  · have h := seed (p:=2731) (by norm_num) (by decide) (by decide) (by decide)
    have h' := shift (p:=683) (by norm_num) (by decide) (by decide) h (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h' (by decide))
  · have h := seed (p:=683) (by norm_num) (by decide) (by decide) (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h (by decide))
  · have h := seed (p:=2731) (by norm_num) (by decide) (by decide) (by decide)
    have h' := shift (p:=683) (by norm_num) (by decide) (by decide) h (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) h' (by decide))

end Core42255027Next

namespace Core3139Collision

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)

set_option maxRecDepth 5000 in
private theorem prime_2796203 : Nat.Prime 2796203 := by
  apply lucas_factors 2796203 5 [2,23,89,683]
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply lucas_factors 715827883 5 [2,3,7,11,31,151,331]
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem prime_25781083 : Nat.Prime 25781083 := by
  apply lucas_factors 25781083 5 [2,3,37,116131]
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem prime_8831418697 : Nat.Prime 8831418697 := by
  apply lucas_factors 8831418697 15 [2,2,2,3,3,41,2991673]
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_factors 2932031007403 3 [2,3,7,7,43,127,337,5419]
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

private theorem odd_seed_lift {a m : ℕ} (ha : Odd a) (hd : m ∣ a) :
    2^m+1 ∣ 2^a+1 := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [pow_mul, one_pow] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2^m) 1

/-- Every odd exponent of a residual balance avoids eight fixed prime divisors. -/
theorem forbidden_divisors_residual {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (h5 : 5 ∉ P) (h19 : 19 ∉ P) (h23 : 23 ∉ P)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q))
    (ha : Odd a) :
    ∀ m ∈ ({11,13,23,29,31,37,41,43} : Finset ℕ), ¬ m ∣ a := by
  have member {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ (2^a+1)*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    rw [E] at hd
    rcases pp.dvd_mul.mp hd with hl | hr
    · rcases pp.dvd_mul.mp hl with h | h
      · exact (p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
      · exact (pd h).elim
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hr
      rwa [(Nat.prime_dvd_prime_iff_eq pp (hp q hq)).mp hdiv]
  have seed {m p : ℕ} (hm : m ∣ a) (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ 2^m+1) : p ∈ P :=
    member pp p2 pd (((hd.trans (odd_seed_lift ha hm)).mul_right _).mul_right _)
  have shift {p q : ℕ} (hq : q ∈ P) (pp : p.Prime) (p2 : p ≠ 2) (pd : ¬p ∣ 1565001)
      (hd : p ∣ q+1) : p ∈ P :=
    member pp p2 pd ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  intro m hm hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h683 := seed hd (p := 683) (by norm_num1) (by decide) (by decide) (by decide)
    exact h19 (shift h683 (p := 19) (by norm_num1) (by decide) (by decide) (by decide))
  · have h2731 := seed hd (p := 2731) (by norm_num1) (by decide) (by decide) (by decide)
    have h683 := shift h2731 (p := 683) (by norm_num1) (by decide) (by decide) (by decide)
    exact h19 (shift h683 (p := 19) (by norm_num1) (by decide) (by decide) (by decide))
  · have h2796203 := seed hd (p := 2796203) prime_2796203 (by decide) (by decide) (by decide)
    have h5419 := shift h2796203 (p := 5419) (by norm_num1) (by decide) (by decide) (by decide)
    exact h5 (shift h5419 (p := 5) (by norm_num1) (by decide) (by decide) (by decide))
  · have h59 := seed hd (p := 59) (by norm_num1) (by decide) (by decide) (by decide)
    exact h5 (shift h59 (p := 5) (by norm_num1) (by decide) (by decide) (by decide))
  · have h715827883 := seed hd (p := 715827883) prime_715827883 (by decide) (by decide) (by decide)
    have h59 := shift h715827883 (p := 59) (by norm_num1) (by decide) (by decide) (by decide)
    exact h5 (shift h59 (p := 5) (by norm_num1) (by decide) (by decide) (by decide))
  · have h25781083 := seed hd (p := 25781083) prime_25781083 (by decide) (by decide) (by decide)
    have h920753 := shift h25781083 (p := 920753) (by norm_num1) (by decide) (by decide) (by decide)
    have h59 := shift h920753 (p := 59) (by norm_num1) (by decide) (by decide) (by decide)
    exact h5 (shift h59 (p := 5) (by norm_num1) (by decide) (by decide) (by decide))
  · have h8831418697 := seed hd (p := 8831418697) prime_8831418697 (by decide) (by decide) (by decide)
    exact h23 (shift h8831418697 (p := 23) (by norm_num1) (by decide) (by decide) (by decide))
  · have h2932031007403 := seed hd (p := 2932031007403) prime_2932031007403 (by decide) (by decide) (by decide)
    have h8831418697 := shift h2932031007403 (p := 8831418697) prime_8831418697 (by decide) (by decide) (by decide)
    exact h23 (shift h8831418697 (p := 23) (by norm_num1) (by decide) (by decide) (by decide))

/-- At the exact core 3⁷·139², an odd exponent avoids each listed prime factor. -/
theorem forbidden_divisors {a : ℕ} {S : Finset ℕ} (hpos : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p))
    (ha : Odd a) : ∀ m ∈ ({11,13,23,29,31,37,41,43} : Finset ℕ), ¬ m ∣ a := by
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨_, _, hP, hnat, _, _⟩ := Core3139Seed.residual hpos hp E
  have forbidden {q : ℕ} (h : q ∈ F) : q ∉ P := fun hq => (Finset.mem_sdiff.mp hq).2 h
  exact forbidden_divisors_residual (fun q h => (hP q h).1)
    (forbidden (by decide)) (forbidden (by decide)) (forbidden (by decide)) hnat ha

end Core3139Collision

namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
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
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
/-- For any collection of remaining odd simple primes, the pure roots
are at least 31 and at most two other roots can begin a path. -/
theorem reject_sparse {R : Finset ℕ}
    (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 139)
    (hc : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ (139:ℕ)^2*(∏ q ∈ R,q))
    (hm : 2 ≤ (17/10 : ℚ)*(∏ q ∈ R,(1+1/(q:ℚ)))) : False := by
  classical
  let T := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let pure (q : ℕ) := ordCompl[2] (q+1) = 1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  have primeR (q : ℕ) (h : q ∈ R) : q.Prime ∧ q ≠ 2 := ⟨(hp q h).1,(hp q h).2.1⟩
  have root_data (q : ℕ) (h : q ∈ T) :=
    Core19181Capacity.root_form hc primeR (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have hcharge (q : ℕ) (h : q ∈ T) (hn : ¬pure q) : 139 ∣ ordCompl[2] (q+1) := by
    obtain ⟨k,hk,hval⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 139)).mp (root_data q h).2.1
    change ordCompl[2] (q+1) = 139^k at hval
    interval_cases k
    · exact (hn (by simpa only [pow_zero] using hval)).elim
    · rw [hval]; decide
    · rw [hval]; decide
  have p139 : (139:ℕ).Prime := by decide
  have uniq := unique_consumers (D:=(139:ℕ)^2) (R:=R) (fun q h =>
    ⟨(hp q h).1,(hp q h).2.1,fun hd => (hp q h).2.2.2.2
      ((Nat.prime_dvd_prime_iff_eq (hp q h).1 p139).mp ((hp q h).1.dvd_of_dvd_pow hd))⟩) hc
  apply Core19181Reflection.reject_node primeR uniq (M := (4/30+4/276 : ℚ)) (by norm_num) hm
  · change (∑ q ∈ T, mass q) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not T pure mass]
    apply add_le_add
    · rw [show (4/30:ℚ) = 4/((32:ℕ) - (2:ℚ)) by norm_num]
      apply Core19181MersenneTail.mersenne_tail (T.filter pure) (x:=32) (by decide)
      · intro q h
        obtain ⟨hT,hp1⟩ := Finset.mem_filter.mp h
        by_contra! hlt
        have hR := hp q (Finset.mem_filter.mp hT).1
        have check : ∀ i : Fin 31, (i:ℕ).Prime → (i:ℕ) ≠ 2 → (i:ℕ) ≠ 3 →
            (i:ℕ) ≠ 7 → ordCompl[2] ((i:ℕ)+1) ≠ 1 := by decide +kernel
        exact check ⟨q,by omega⟩ hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hp1
      · intro q h
        obtain ⟨hT,hp1⟩ := Finset.mem_filter.mp h
        exact ⟨_,by simpa only [show ordCompl[2] (q+1)=1 from hp1, mul_one] using (root_data q hT).2.2⟩
    · let Q := T.filter fun q => ¬pure q
      have card := Core19181Capacity.charge_card hc (by decide) p139 (fun q h => (hp q h).1)
        (T:=Q) (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
        (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
        (fun q h => hcharge q (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
      have hcard : Q.card ≤ 2 := by
        exact card.trans (by decide +kernel)
      have bound (q : ℕ) (h : q ∈ Q) : mass q ≤ 2/276 := by
        obtain ⟨hT,hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hv,_,hfac⟩ := root_data q hT
        have hodd : 139 ≤ ordCompl[2] (q+1) := Nat.le_of_dvd
          (Nat.ordCompl_pos 2 (by omega)) (hcharge q hT hn)
        have h2 : 2 ≤ (2:ℕ)^(q+1).factorization 2 := le_trans (by decide : 2 ≤ 2^1)
          (Nat.pow_le_pow_right (by decide) hv)
        have hlo : 277 ≤ q := by nlinarith only [hfac,Nat.mul_le_mul h2 hodd]
        have hrat : (277:ℚ) ≤ q := by exact_mod_cast hlo
        unfold mass
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith
      calc
        (∑ q ∈ Q, mass q) ≤ ∑ _q ∈ Q, (2/276:ℚ) := Finset.sum_le_sum bound
        _ = Q.card*(2/276:ℚ) := by simp
        _ ≤ 2*(2/276:ℚ) := by gcongr; exact_mod_cast hcard
        _ = 4/276 := by norm_num
  · norm_num
  · norm_num


/-- Exact cancellation of further forced simple primes leaves two copies of 139. -/
theorem reject_full_seed {a s : ℕ} {U P : Finset ℕ}
    (ha : 17 ≤ a) (hseed : s ∣ 2^a+1) (hU : U ⊆ P) (h7 : 7 ∈ U)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139)
    (hledger : s*(∏ q ∈ U,ordCompl[2] (q+1)) = 81*(∏ q ∈ U,q))
    (hu : (∏ q ∈ U,(1+1/(q:ℚ))) ≤ 633/500)
    (en : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q))
    (eo : (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1565001*(∏ q ∈ P,q)) : False := by
  classical
  let R := P \ U
  have hfull := Core3139Seed.residual_mass_exact (fun q h => (hp q h).1.pos) en
  rw [← Core3139Seed.mass_add_inv (fun q h => (hp q h).1.pos),
    ← Finset.prod_sdiff hU (f := fun q : ℕ => (1+1/(q:ℚ)))] at hfull
  rw [← Finset.prod_sdiff hU (f := fun q => ordCompl[2] (q+1)),
      ← Finset.prod_sdiff hU (f := fun q => q)] at eo
  obtain ⟨z,hz⟩ := hseed
  have posU : 0 < ∏ q ∈ U,q := Finset.prod_pos fun q h => (hp q (hU h)).1.pos
  have hcan : z*(∏ q ∈ R,ordCompl[2] (q+1)) = 139^2*∏ q ∈ R,q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 81) posU)
    calc
      _ = (s*(∏ q ∈ U,ordCompl[2] (q+1)))*(z*(∏ q ∈ R,ordCompl[2] (q+1))) := by rw [hledger]
      _ = (2^a+1)*((∏ q ∈ R,ordCompl[2] (q+1))*(∏ q ∈ U,ordCompl[2] (q+1))) := by rw [hz]; ac_rfl
      _ = 1565001*((∏ q ∈ R,q)*(∏ q ∈ U,q)) := eo
      _ = _ := by ring
  apply reject_sparse (R:=R)
  · intro q h
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hpr,h2,h3,h139⟩ := hp q hin
    exact ⟨hpr,h2,h3,fun e => hout (e ▸ h7),h139⟩
  · exact ⟨z,by rw [← hcan]; ac_rfl⟩
  · let X : ℚ := 2^a
    let G : ℚ := ∏ q ∈ U,(1+1/(q:ℚ))
    let K : ℚ := ∏ q ∈ R,(1+1/(q:ℚ))
    have hx : (2:ℚ)^17 ≤ X := pow_le_pow_right₀ (by norm_num) ha
    have hxpos : 0 < X+1 := by positivity
    have hgp : 0 < G := Finset.prod_pos fun q h => by
      have hq : (0:ℚ) < q := by exact_mod_cast (hp q (hU h)).1.pos
      positivity
    have hxfrac : (2:ℚ)^17/(2^17+1) ≤ X/(X+1) := (div_le_div_iff₀ (by norm_num) hxpos).mpr (by linarith)
    change K*G = (2*1565001/((2:ℚ)^21))*(X/(X+1)) at hfull
    have hfloor : (2*1565001/((2:ℚ)^21))*((2:ℚ)^17/(2^17+1)) ≤ K*G := by
      rw [hfull]
      exact mul_le_mul_of_nonneg_left hxfrac (by norm_num)
    change 2 ≤ 17/10*K
    by_contra! h
    have hk : K < 20/17 := by linarith
    have hcontra : K*G < (20/17:ℚ)*(633/500) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hk hgp) (mul_le_mul_of_nonneg_left hu (by norm_num))
    linarith

/-- The original seed and each forced shift require their simple factors in P. -/
theorem forcing {a : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139)
    (eo : (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1565001*(∏ q ∈ P,q))
    {p : ℕ} (pr : p.Prime) (pd : ¬p ∣ 1565001) :
    (p ∣ 2^a+1 ∨ (∃ q ∈ P, p ∣ q+1 ∧ ¬2 ∣ p)) → p ∈ P := by
  intro h
  have hd : p ∣ (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) := by
    rcases h with h|⟨q,hq,hd,h2⟩
    · exact h.mul_right _
    · exact ((Nat.dvd_ordCompl_of_dvd_not_dvd hd h2).trans
        (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (q+1)) hq)).mul_left _
  rw [eo] at hd
  have hprod := (pr.dvd_mul.mp hd).resolve_left pd
  obtain ⟨q,hq,hdiv⟩ := (pr.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hdiv]

theorem odd_seed_17_19 {a m : ℕ} {P : Finset ℕ} (hm : m=17 ∨ m=19)
    (ho : Odd a) (hd : m ∣ a) (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139)
    (en : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q))
    (eo : (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1565001*(∏ q ∈ P,q)) : False := by
  obtain ⟨t,rfl⟩ := hd
  have ht : Odd t := (Nat.odd_mul.mp ho).2
  have htpos : 0 < t := by obtain ⟨k,hk⟩ := ht; omega
  have hseed : 2^m+1 ∣ 2^(m*t)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^m) 1
  have get {p : ℕ} (pr : p.Prime) (hd : ¬p ∣ 1565001) (hs : p ∣ 2^m+1) : p ∈ P :=
    forcing hp eo pr hd (Or.inl (hs.trans hseed))
  have shift {p q : ℕ} (pr : p.Prime) (hd : ¬p ∣ 1565001) (h2 : ¬2 ∣ p)
      (hq : q ∈ P) (hdvd : p ∣ q+1) : p ∈ P := forcing hp eo pr hd (Or.inr ⟨q,hq,hdvd,h2⟩)
  rcases hm with rfl|rfl
  · let U : Finset ℕ := {43691,331,83,7,11}
    have h43691 : 43691 ∈ P := get (by norm_num) (by decide) (by decide)
    have h331 : 331 ∈ P := shift (by norm_num) (by decide) (by decide) h43691 (by decide)
    have h83 : 83 ∈ P := shift (by norm_num) (by decide) (by decide) h331 (by decide)
    have h7 : 7 ∈ P := shift (by norm_num) (by decide) (by decide) h83 (by decide)
    have h11 : 11 ∈ P := shift (by norm_num) (by decide) (by decide) h43691 (by decide)
    have sub : U ⊆ P := by
      intro q h
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
    apply reject_full_seed (s:=2^17+1) (U:=U) (by omega) hseed sub (by decide) hp (by decide +kernel) (by decide +kernel) en eo
  · let U : Finset ℕ := {174763,43691,331,83,7,11}
    have h174763 : 174763 ∈ P := get (by norm_num) (by decide) (by decide)
    have h43691 : 43691 ∈ P := shift (by norm_num) (by decide) (by decide) h174763 (by decide)
    have h331 : 331 ∈ P := shift (by norm_num) (by decide) (by decide) h43691 (by decide)
    have h83 : 83 ∈ P := shift (by norm_num) (by decide) (by decide) h331 (by decide)
    have h7 : 7 ∈ P := shift (by norm_num) (by decide) (by decide) h83 (by decide)
    have h11 : 11 ∈ P := shift (by norm_num) (by decide) (by decide) h43691 (by decide)
    have sub : U ⊆ P := by
      intro q h
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    apply reject_full_seed (s:=2^19+1) (U:=U) (by omega) hseed sub (by decide) hp (by decide +kernel) (by decide +kernel) en eo

end Sparse139

namespace TenthRouting

private theorem split_factors {r p t : ℕ} (hr : Odd r) (ht : Odd t) (hprime : p.Prime)
    (hdiv : p ∣ 2^r+1) (horder : orderOf (-2 : ZMod p)=r) (hn : ¬r∣t) :
    ∃ B : ℕ, 2^(r*t)+1 = (2^t+1)*B ∧ p∣B := by
  have H := hr.nat_add_dvd_pow_add_pow (2^t) 1
  rw [one_pow,←pow_mul,Nat.mul_comm t r] at H
  obtain ⟨B,hB⟩ := H
  have H' := ht.nat_add_dvd_pow_add_pow (2^r) 1
  rw [one_pow,←pow_mul] at H'
  have hAB : p ∣ (2^t+1)*B := hB ▸ hdiv.trans H'
  refine ⟨B,hB,(hprime.dvd_mul.mp hAB).resolve_left ?_⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hz
  have hneg : (-2 : ZMod p)^t=1 := by rw [ht.neg_pow]; linear_combination -hz
  exact hn (horder ▸ orderOf_dvd_of_pow_eq_one hneg)

private theorem seed_windows {r t B : ℕ} (ht : 15≤t) (hr : 1≤r)
    (hb : 2^(r*t)+1=(2^t+1)*B) :
    0 < (B:ℚ) ∧ (1-1/32000)*(B:ℚ)<(2:ℚ)^((r-1)*t) ∧
      (2:ℚ)^((r-1)*t)<(1+1/32000)*(B:ℚ) ∧
      (1-1/32000)*((2:ℚ)^t+1)<(2:ℚ)^t ∧ (2:ℚ)^t<(1+1/32000)*((2:ℚ)^t+1) := by
  let x := (2:ℚ)^t
  let y := (2:ℚ)^((r-1)*t)
  have hx : (32768:ℚ) ≤ x := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ht
    norm_num at h
    exact h
  have hy : 1≤y := by dsimp only [y]; exact one_le_pow₀ (by norm_num)
  have hexp : r*t = t+(r-1)*t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have hc : (2:ℚ)^(r*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast hb
  rw [hexp,pow_add] at hc
  change x*y+1=(x+1)*B at hc
  have hBnat : B≠0 := by rintro rfl; simp at hb
  have hB : (0:ℚ)<B := by exact_mod_cast (Nat.pos_of_ne_zero hBnat)
  have hbl : (B:ℚ)≤y := by
    apply le_of_mul_le_mul_left (a := x+1) _ (by linarith : 0 < x+1)
    linarith
  change 0<(B:ℚ) ∧ (1-1/32000)*(B:ℚ)<y ∧ y<(1+1/32000)*(B:ℚ) ∧
    (1-1/32000)*(x+1)<x ∧ x<(1+1/32000)*(x+1)
  refine ⟨hB,by linarith,?_,by linarith,by linarith⟩
  nlinarith [mul_nonneg (show 0≤x-32000 by linarith) (sub_nonneg.mpr hbl)]

private theorem mem_prime {S : Finset ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2) {p : ℕ}
    (h : p.Prime) (hd : p∣∏q∈S,q) : p∈S := by
  obtain ⟨q,hq,hdiv⟩ := (h.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hp q hq).1.dvd_iff_eq h.ne_one).mp hdiv] using hq

private theorem charge_three {S : Finset ℕ} {A d : ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2)
    (h3 : 3∉S) (hb : A*(∏q∈S,ordCompl[2](q+1))=d*∏q∈S,q)
    (hn : 3∣ A*(∏q∈S,ordCompl[2](q+1))) : 3∣d := by
  rw [hb] at hn
  exact ((by decide : Nat.Prime 3).dvd_mul.mp hn).resolve_right (fun h => h3 (mem_prime hp (by decide) h))

private theorem mandatory {S : Finset ℕ} {B d p : ℕ} (hp : ∀q∈S,q.Prime ∧ q≠2)
    (hbal : B*(∏q∈S,ordCompl[2](q+1)) = d*(∏q∈S,q))
    (hpc : p.Prime) (havoid : ¬p∣1565001) (hd : d∣1565001)
    (hD : p∣B*(∏q∈S,ordCompl[2](q+1))) : p∈S := by
  rw [hbal] at hD
  exact mem_prime hp hpc ((hpc.dvd_mul.mp hD).resolve_left (fun h => havoid (h.trans hd)))

private theorem odd11 : ordCompl[2](11+1) = 3 := by
  change ordCompl[2](2^2*3) = 3
  exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)

private theorem odd43 : ordCompl[2](43+1) = 11 := by
  change ordCompl[2](2^2*11) = 11
  exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)

private theorem forces_eleven {P : Finset ℕ} {B d : ℕ} (hp : ∀q∈P,q.Prime ∧ q≠2)
    (hbal : B*(∏q∈P,ordCompl[2](q+1)) = d*(∏q∈P,q))
    (hd : d∣1565001) (hB : 11∣B ∨ 43∣B) : 11∈P := by
  apply mandatory hp hbal (by decide) (by decide) hd
  rcases hB with h|h
  · exact dvd_mul_of_dvd_left h _
  · have h43 := mandatory hp hbal (by decide : Nat.Prime 43) (by decide) hd (dvd_mul_of_dvd_left h _)
    apply dvd_mul_of_dvd_right _ B
    have hq := Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) h43
    exact (show 11∣ordCompl[2](43+1) by rw [odd43]).trans hq

/-- Select the group belonging to the larger cyclotomic factor.  The two
interval exclusions already established in R8 are used for the other side. -/
private theorem choose_second {r t B : ℕ} {P : Finset ℕ} (ht : 15≤t) (hr : 1≤r)
    (hodd : Odd t) (hseed : 2^(r*t)+1 = (2^t+1)*B) (hforced : 11∣B ∨ 43∣B)
    (hp : ∀ q∈P, q.Prime ∧ q≠2) (he : ∀ q∈P, q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hb : (2^(r*t)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q : ℕ)) (hm : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) :
    ∃ U : Finset ℕ, U⊆P ∧
      ((B*(∏q∈U,ordCompl[2](q+1))=9*(∏q∈U,q : ℕ) ∧ (9/8:ℚ)*(1-1/32000)<(∏q∈U,(1+1/(q:ℚ))) ∧ (∏q∈U,(1+1/(q:ℚ)))<(9/8:ℚ)*(1+1/32000)) ∨
       (7∉U ∧ B*(∏q∈U,ordCompl[2](q+1))=1251*(∏q∈U,q : ℕ) ∧ (1251/1024:ℚ)*(1-1/32000)<(∏q∈U,(1+1/(q:ℚ))) ∧
          (∏q∈U,(1+1/(q:ℚ)))<(1251/1024:ℚ)*(1+1/32000))) := by
  have split := NinthRouting.split_support P hp (A:=2^t+1) (B:=B) (D:=1565001)
  simp only [Nat.add_comm 1] at split
  rw [hseed] at hb
  obtain ⟨T,U,dd,ee,dis,un,de,dt,eu⟩ := split hb
  have hT : T⊆P := un ▸ Finset.subset_union_left
  have hU : U⊆P := un ▸ Finset.subset_union_right
  have hpT : ∀q∈T, q.Prime∧q≠2 := fun q h => hp q (hT h)
  have hpU : ∀q∈U, q.Prime∧q≠2 := fun q h => hp q (hU h)
  have heT : ∀q∈T,q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := fun q h => he q (hT h)
  have no3 : 3∉P := fun h => he 3 h (by decide)
  have hA3 : 3∣2^t+1 := by simpa using hodd.nat_add_dvd_pow_add_pow 2 1
  have d3 := charge_three hpT (fun h => no3 (hT h)) dt (dvd_mul_of_dvd_left hA3 _)
  have U11 := forces_eleven hpU eu (by rw [←de];exact dvd_mul_left _ _) hforced
  have U3 := Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) U11
  rw [odd11] at U3
  have e3 := charge_three hpU (fun h => no3 (hU h)) eu (dvd_mul_of_dvd_right U3 B)
  obtain ⟨d,rfl⟩ := d3
  obtain ⟨e,rfl⟩ := e3
  have hde : d*e=173889 := by nlinarith only [de]
  obtain ⟨bpos,blo,bhi,alo,ahi⟩ := seed_windows ht hr hseed
  have casesAt {S : Finset ℕ} {v A l : ℕ} (hS : S⊆P) (dv : v∣173889)
      (hbS : A*(∏q∈S,ordCompl[2](q+1))=(3*v)*(∏q∈S,q : ℕ)) (pos : (0:ℚ)<A)
      (low : (1-1/32000)*(A:ℚ)<(2:ℚ)^l) (high : (2:ℚ)^l<(1+1/32000)*(A:ℚ)) := by
    have gr := NinthRouting.group_ratio (fun p (h : p∈S) => hp p (hS h)) (A:=A) (d:=3*v)
    simp only [Nat.add_comm 1] at gr
    have rat := gr hbS
    push_cast at rat
    exact NinthRouting.group_cases dv pos (Finset.one_le_prod fun q (_ : q∈S) => NinthRouting.gain_one_le q)
      ((Finset.prod_le_prod_of_subset_of_one_le hS (fun q _ => zero_le_one.trans (NinthRouting.gain_one_le q))
        (fun q _ _ => NinthRouting.gain_one_le q)).trans_lt hm) low high rat
  have Ct := casesAt (l:=t) hT (v:=d) ⟨e,hde.symm⟩ dt (by positivity)
    (by push_cast;exact alo) (by push_cast;exact ahi)
  have Cu := casesAt (l:=(r-1)*t) hU (v:=e) (by rw [←hde];exact dvd_mul_left _ _) eu bpos blo bhi
  obtain ⟨f,hf⟩ := hA3
  have spend : (∏q∈T,ordCompl[2](q+1)) ∣ d*(∏q∈T,q : ℕ) := by
    rw [hf] at dt
    have reduced : f*(∏q∈T,ordCompl[2](q+1))=d*(∏q∈T,q : ℕ) := by nlinarith only [dt]
    exact reduced ▸ dvd_mul_left _ _
  rcases Ct with ⟨rfl,cl,ch⟩|⟨rfl,cl,ch⟩|rfl
  · exact False.elim (NinthInterval.nine_excluded hpT heT spend cl.le ch)
  · have T7 : 7∈T := by
      by_contra nh
      exact NinthInterval.twelve_fifty_one_excluded hpT heT nh spend cl.le ch
    have heq : e=417 := by omega
    subst e
    rcases Cu with ⟨h,_⟩ | ⟨_,lo,hi⟩ | h
    · omega
    · exact ⟨U,hU,Or.inr ⟨Finset.disjoint_left.mp dis T7,eu,lo,hi⟩⟩
    · omega
  · have heq : e=3 := by omega
    subst e
    rcases Cu with ⟨_,lo,hi⟩ | ⟨h,_⟩ | h
    · exact ⟨U,hU,Or.inl ⟨eu,lo,hi⟩⟩
    · omega
    · omega

private theorem peel {U : Finset ℕ} {A d p : ℕ} (hp : p∈U) (hpos : 0<p) (hdiv : p∣A)
    (hb : A*(∏q∈U,ordCompl[2](q+1))=d*(∏q∈U,q : ℕ)) :
    ∃ f : ℕ, (f*ordCompl[2](p+1))*(∏q∈U.erase p,ordCompl[2](q+1))=d*(∏q∈U.erase p,q) := by
  obtain ⟨f,rfl⟩ := hdiv
  refine ⟨f,Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  have dm := Finset.mul_prod_erase U (fun q : ℕ => ordCompl[2](q+1)) hp
  have pm := Finset.mul_prod_erase U (fun q : ℕ => q) hp
  rw [←dm,←pm] at hb
  linear_combination hb

private theorem quintic_strip {U : Finset ℕ} {B v : ℕ} {z : ℚ}
    (h11 : 11∈U) (hb : 11∣B) (hu : B*(∏q∈U,ordCompl[2](q+1))=(3*v)*(∏q∈U,q : ℕ))
    (lo : z*(1-1/32000)<(∏q∈U,(1+1/(q:ℚ)))) (hi : (∏q∈U,(1+1/(q:ℚ)))<z*(1+1/32000)) :
    ∃ V : Finset ℕ, V⊆U ∧ 11∉V ∧ (∏q∈V,ordCompl[2](q+1)) ∣ v*(∏q∈V,q : ℕ) ∧
        (z*(11/12))*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(z*(11/12))*(1+1/32000) := by
  obtain ⟨f,red⟩ := peel h11 (by decide) hb hu
  rw [odd11] at red
  let V := U.erase 11
  have reduced : f*(∏q∈V,ordCompl[2](q+1))=v*(∏q∈V,q : ℕ) := by dsimp only [V]; nlinarith only [red]
  have hgain := Finset.mul_prod_erase U (fun q : ℕ => (1+1/(q:ℚ))) h11
  change (1+1/11)*(∏q∈V,(1+1/(q:ℚ)))=(∏q∈U,(1+1/(q:ℚ))) at hgain
  refine ⟨V,Finset.erase_subset _ _,Finset.notMem_erase _ _,reduced ▸ dvd_mul_left _ _,?_,?_⟩ <;> linarith

private theorem septic_strip {U : Finset ℕ} {B v : ℕ} {z : ℚ}
    (h11 : 11∈U) (h43 : 43∈U) (hb : 43∣B) (hu : B*(∏q∈U,ordCompl[2](q+1))=(3*v)*(∏q∈U,q : ℕ))
    (lo : z*(1-1/32000)<(∏q∈U,(1+1/(q:ℚ)))) (hi : (∏q∈U,(1+1/(q:ℚ)))<z*(1+1/32000)) :
    ∃ V : Finset ℕ, V⊆U ∧ 11∉V ∧ 43∉V ∧ (∏q∈V,ordCompl[2](q+1)) ∣ v*(∏q∈V,q : ℕ) ∧
        (z*(43/48))*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(z*(43/48))*(1+1/32000) := by
  obtain ⟨f,red⟩ := peel h43 (by decide) hb hu
  rw [odd43] at red
  let W := U.erase 43
  have hW11 : 11∈W := Finset.mem_erase.mpr ⟨by decide,h11⟩
  obtain ⟨g,red'⟩ := peel hW11 (by decide) (dvd_mul_left 11 f) red
  rw [odd11] at red'
  let V := W.erase 11
  have reduced : g*(∏q∈V,ordCompl[2](q+1))=v*(∏q∈V,q : ℕ) := by dsimp only [V]; nlinarith only [red']
  have hV : V⊆W := Finset.erase_subset _ _
  have hW : W⊆U := Finset.erase_subset _ _
  have hgain1 := Finset.mul_prod_erase U (fun q : ℕ => (1+1/(q:ℚ))) h43
  have hgain2 := Finset.mul_prod_erase W (fun q : ℕ => (1+1/(q:ℚ))) hW11
  change (1+1/43)*(∏q∈W,(1+1/(q:ℚ)))=(∏q∈U,(1+1/(q:ℚ))) at hgain1
  change (1+1/11)*(∏q∈V,(1+1/(q:ℚ)))=(∏q∈W,(1+1/(q:ℚ))) at hgain2
  refine ⟨V,hV.trans hW,Finset.notMem_erase _ _,fun h => Finset.notMem_erase _ _ (hV h),
    reduced ▸ dvd_mul_left _ _,?_,?_⟩ <;> linarith

/-- Large odd multiples of 5 force one of the two residual intervals. -/
theorem large_quintic {t : ℕ} {P : Finset ℕ} (ht : 15≤t) (hodd : Odd t) (hn : ¬5∣t)
    (hp : ∀q∈P,q.Prime ∧ q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hb : (2^(5*t)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q : ℕ)) (hm : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) :
    ∃ V : Finset ℕ, V⊆P ∧ 11∉V ∧ 
      (((∏q∈V,ordCompl[2](q+1)) ∣ 3*(∏q∈V,q : ℕ) ∧ (33/32:ℚ)*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(33/32:ℚ)*(1+1/32000)) ∨
       (7∉V ∧ (∏q∈V,ordCompl[2](q+1)) ∣ 417*(∏q∈V,q : ℕ) ∧ (4587/4096:ℚ)*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(4587/4096:ℚ)*(1+1/32000))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ho : orderOf (-2 : ZMod 11)=5 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨B,hseed,hB⟩ := split_factors (p:=11) (by decide : Odd 5) hodd (by decide) (by decide) ho hn
  obtain ⟨U,hU,hc⟩ := choose_second ht (by decide) hodd hseed (Or.inl hB) hp he hb hm
  have hpU : ∀q∈U,q.Prime∧q≠2 := fun q hq => hp q (hU hq)
  rcases hc with ⟨bal,lo,hi⟩|⟨no7,bal,lo,hi⟩
  · have h11 := forces_eleven hpU bal (by decide : 9∣1565001) (Or.inl hB)
    obtain ⟨V,hV,n11,cap,low,high⟩ := quintic_strip (v:=3) h11 hB bal lo hi
    refine ⟨V,hV.trans hU,n11,Or.inl ⟨cap,?_,?_⟩⟩
    · convert low using 1; norm_num
    · convert high using 1; norm_num
  · have h11 := forces_eleven hpU bal (by decide : 1251∣1565001) (Or.inl hB)
    obtain ⟨V,hV,n11,cap,low,high⟩ := quintic_strip (v:=417) h11 hB bal lo hi
    refine ⟨V,hV.trans hU,n11,Or.inr ⟨fun h => no7 (hV h),cap,?_,?_⟩⟩
    · convert low using 1; norm_num
    · convert high using 1; norm_num

/-- Large odd multiples of 7 force one of the two residual intervals. -/
theorem large_septic {t : ℕ} {P : Finset ℕ} (ht : 15≤t) (hodd : Odd t) (hn : ¬7∣t)
    (hp : ∀q∈P,q.Prime ∧ q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hb : (2^(7*t)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q : ℕ)) (hm : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) :
    ∃ V : Finset ℕ, V⊆P ∧ 11∉V ∧ 43∉V ∧ 
      (((∏q∈V,ordCompl[2](q+1)) ∣ 3*(∏q∈V,q : ℕ) ∧ (129/128:ℚ)*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(129/128:ℚ)*(1+1/32000)) ∨
       (7∉V ∧ (∏q∈V,ordCompl[2](q+1)) ∣ 417*(∏q∈V,q : ℕ) ∧ (17931/16384:ℚ)*(1-1/32000)<(∏q∈V,(1+1/(q:ℚ))) ∧ (∏q∈V,(1+1/(q:ℚ)))<(17931/16384:ℚ)*(1+1/32000))) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ho : orderOf (-2 : ZMod 43)=7 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨B,hseed,hB⟩ := split_factors (p:=43) (by decide : Odd 7) hodd (by decide) (by decide) ho hn
  obtain ⟨U,hU,hc⟩ := choose_second ht (by decide) hodd hseed (Or.inr hB) hp he hb hm
  have hpU : ∀q∈U,q.Prime∧q≠2 := fun q hq => hp q (hU hq)
  rcases hc with ⟨bal,lo,hi⟩|⟨no7,bal,lo,hi⟩
  · have h11 := forces_eleven hpU bal (by decide : 9∣1565001) (Or.inr hB)
    have h43 := mandatory hpU bal (by decide : Nat.Prime 43) (by decide) (by decide) (dvd_mul_of_dvd_left hB _)
    obtain ⟨V,hV,n11,n43,cap,low,high⟩ := septic_strip (v:=3) h11 h43 hB bal lo hi
    refine ⟨V,hV.trans hU,n11,n43,Or.inl ⟨cap,?_,?_⟩⟩
    · convert low using 1; norm_num
    · convert high using 1; norm_num
  · have h11 := forces_eleven hpU bal (by decide : 1251∣1565001) (Or.inr hB)
    have h43 := mandatory hpU bal (by decide : Nat.Prime 43) (by decide) (by decide) (dvd_mul_of_dvd_left hB _)
    obtain ⟨V,hV,n11,n43,cap,low,high⟩ := septic_strip (v:=417) h11 h43 hB bal lo hi
    refine ⟨V,hV.trans hU,n11,n43,Or.inr ⟨fun h => no7 (hV h),cap,?_,?_⟩⟩
    · convert low using 1; norm_num
    · convert high using 1; norm_num

end TenthRouting

namespace Core42255027Primes

/-- For odd exponents at this core, the quintic and septic seed intervals exclude
5 and 7. Together with the smaller fixed divisor tests, they exclude each prime
factor of the exponent through 43. -/
theorem odd_prime_divisor {a p : ℕ} {S : Finset ℕ}
    (ha : Odd a) (pr : p.Prime) (hd : p ∣ a)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hout : ∀ q ∈ S, q ∉ ({3,139} : Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ q ∈ S, (q+1)) =
      2^(a+1)*(3^7*139^2)*(∏ q ∈ S,q)) : 43 < p := by
  by_contra! hle
  have hpos : 0 < a := by obtain ⟨k,h⟩ := ha; omega
  have hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := by
    intro q h
    have h' := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact ⟨(hp q h).1,(hp q h).2,h'⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,em⟩ := Core3139Seed.residual hpos hS E
  have primeP (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ≠ 2 := ⟨(hr q h).1,(hr q h).2.1⟩
  have ban (q : ℕ) (h : q ∈ P) :
      q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf ⊢
    tauto
  by_cases pair : p = 5 ∨ p = 7
  · obtain ⟨t,hat⟩ := hd
    have ht : Odd t := (Nat.odd_mul.mp (hat ▸ ha)).2
    obtain ⟨big,once⟩ := Core42255027Next.large_single_factor pair hat ht primeP
      (fun h => ban 5 h (by decide)) (fun h => ban 19 h (by decide)) en
    rw [hat] at eo
    rcases pair with rfl|rfl
    · obtain ⟨V,sub,h11,alt⟩ := TenthRouting.large_quintic big ht once primeP ban eo em
      have pp (q : ℕ) (h : q ∈ V) := primeP q (sub h)
      have he (q : ℕ) (h : q ∈ V) := ban q (sub h)
      rcases alt with ⟨cap,lo,hi⟩|⟨h7,cap,lo,hi⟩
      · exact TenthInterval.quintic_nine pp he h11 cap lo.le hi
      · exact TenthInterval.quintic_1251 pp he h11 h7 cap lo.le hi
    · obtain ⟨V,sub,h11,h43,alt⟩ := TenthRouting.large_septic big ht once primeP ban eo em
      have pp (q : ℕ) (h : q ∈ V) := primeP q (sub h)
      have he (q : ℕ) (h : q ∈ V) := ban q (sub h)
      rcases alt with ⟨cap,lo,hi⟩|⟨_,cap,lo,hi⟩
      · exact TenthInterval.septic_nine pp he h11 h43 cap lo.le hi
      · exact TenthInterval.septic_1251 pp he h11 h43 cap lo.le hi
  · by_cases low : p=2 ∨ p=3
    · rcases low with rfl|rfl
      · obtain ⟨k,hk⟩ := ha
        omega
      · obtain ⟨k,hk⟩ := ha
        exact Core42255027.no_odd_triple_balance (by omega) hp hout E
    by_cases sparse : p=17 ∨ p=19
    · exact Sparse139.odd_seed_17_19 sparse ha hd
        (fun q h => ⟨(hr q h).1,(hr q h).2.1,(hr q h).2.2.1,(hr q h).2.2.2.1⟩) en eo
    have small : p ∈ ({11,13,23,29,31,37,41,43} : Finset ℕ) := by
      have check : ∀ i : Fin 44, (i:ℕ).Prime → ¬((i:ℕ)=2 ∨ (i:ℕ)=3) →
          ¬((i:ℕ)=5 ∨ (i:ℕ)=7) → ¬((i:ℕ)=17 ∨ (i:ℕ)=19) →
          (i:ℕ) ∈ ({11,13,23,29,31,37,41,43} : Finset ℕ) := by decide +kernel
      exact check ⟨p,by omega⟩ pr low pair sparse
    exact Core3139Collision.forbidden_divisors_residual (fun q h => (primeP q h).1)
      (fun h => ban 5 h (by decide)) (fun h => ban 19 h (by decide))
      (fun h => ban 23 h (by decide)) en ha p small hd

/-- If the odd powerful core is 3⁷·139² and the exponent of two is odd,
then all prime factors of that exponent exceed 43. -/
theorem unitary_perfect_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ)) (ha : Odd (n.factorization 2)) :
    ∀ p ∈ (n.factorization 2).primeFactors, 43 < p := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  have hpos : 0 < n.factorization 2 := by obtain ⟨k,hk⟩ := ha; omega
  obtain ⟨hpr,hout,heq⟩ := Core42255027.balance_of_test hpos hp E
  exact fun p h => odd_prime_divisor ha (Nat.prime_of_mem_primeFactors h)
    (Nat.dvd_of_mem_primeFactors h) hpr hout heq

end Core42255027Primes

namespace Core42255027Primes

/-- The seed at an even exponent congruent to two modulo four would supply
a second copy of 5 after the fixed 139-chain has already supplied it. -/
theorem even_four {a : ℕ} {S : Finset ℕ} (ha : Even a) (hp0 : 0 < a)
    (hp : ∀ q ∈ S,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ q ∈ S,(q+1)) =
       2^(a+1)*(3^7*139^2)*(∏ q ∈ S,q)) : 4 ∣ a := by
  obtain ⟨k,hk⟩ := ha
  by_contra bad
  have hkodd : Odd k := by refine ⟨k/2, ?_⟩; omega
  have hseed : 5 ∣ 2^a+1 := by
    apply dvd_trans (b:=(2:ℕ)^2+1) (by decide)
    rw [show a = 2*k by omega, pow_mul]
    simpa only [one_pow] using hkodd.nat_add_dvd_pow_add_pow ((2:ℕ)^2) 1
  obtain ⟨_,_,hr,_,eo,_⟩ := Core3139Seed.residual hp0 hp E
  have mem := Sparse139.forcing
    (fun q h => ⟨(hr q h).1,(hr q h).2.1,(hr q h).2.2.1,(hr q h).2.2.2.1⟩)
    eo (p:=5) (by decide) (by decide) (Or.inl hseed)
  exact (hr 5 mem).2.2.2.2 (by decide)

end Core42255027Primes

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      (Even a ∧ (c = 3^7*139^2 → 4 ∣ a)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      (Odd a ∧ (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

/-- Separate the even and odd exponent finiteness questions and restrict each
to the possible exponents established at the core 3⁷·139². -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro even odd c ho powerful
  apply ((even c ho powerful).union (odd c ho powerful)).subset
  rintro a hw
  rcases Nat.even_or_odd a with h|h
  · apply Or.inl
    refine ⟨⟨h,?_⟩,hw⟩
    intro hc
    subst c
    obtain ⟨ha,S,_,_,hp,E⟩ := hw
    obtain ⟨hpr,hout,heq⟩ := Core42255027.balance_of_test (by omega : 0<a) hp E
    apply Core42255027Primes.even_four h (by omega : 0<a) _ heq
    intro q hq
    have pair := hout q hq
    simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at pair
    exact ⟨(hpr q hq).1,(hpr q hq).2,pair⟩
  · apply Or.inr
    refine ⟨⟨h,?_⟩,hw⟩
    intro hc
    subst c
    obtain ⟨ha,S,_,_,hp,E⟩ := hw
    obtain ⟨hpr,hout,heq⟩ := Core42255027.balance_of_test (by omega : 0<a) hp E
    exact fun p hp => Core42255027Primes.odd_prime_divisor h
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hpr hout heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9
