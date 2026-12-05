import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! At the exact unitary-perfect core 3⁷·139² an odd binary exponent is prime. An even exponent has binary height two or three, or is a pure power of two of height at least fourteen.

The partition into groups and the neutral-layer Mersenne bound follow @ubuwaits,
fixed-core notes, sections 5, 6 and 13, version 3956165e. The four full-denominator
interval exclusions use the Graham path estimate, including the unbounded tail.
The small square-capacity argument follows @andershfranzen's PR 40380.
The Fermat divisors at heights 5–13 are classical; the certificates verify their primality and shifted-factor chains.
The parent development credits @adammcarter for the unitary divisor identities. -/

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
end Sparse139

namespace CompositeSmall

-- The square-capacity argument follows @andershfranzen's PR 40380. The
-- individual seed/shift collisions and Lucas certificate come from the
-- earlier R8/R9 fixed-core work. No lemmas from those modules are required.

private theorem septic_seed_prime : Nat.Prime 4363953127297 := by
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


/-- The factor pairs below 15 admit direct collisions. All arithmetic
is checked by the kernel, including primality in the exceptional square at 49. -/
private theorem factor_certificate :
    ∀ i j : Fin 15, 3 ≤ i.val → 3 ≤ j.val → Odd i.val → Odd j.val → 20 ≤ i.val*j.val →
      let s := 2^(i.val*j.val)+1
      19∣s ∨ 5419∣s ∨ 683∣s ∨ 2731∣s ∨ 4051∣s ∨ (43∣s ∧ 11∣s) ∨ 4363953127297∣s := by
  decide +kernel

/-- Every odd composite exponent satisfying the residual natural balance has
an odd prime factor with an odd complementary factor of at least 15. -/
theorem large_factors {a : ℕ} {P : Finset ℕ} (ha : Odd a) (comp : ¬a.Prime)
    (hp : ∀q∈P,q.Prime∧q≠2) (h5 : 5∉P) (h19 : 19∉P)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏q∈P,q)) :
    ∃ m t : ℕ, a=m*t ∧ m.Prime ∧ Odd m ∧ Odd t ∧ 3 ≤ m ∧ 15≤t := by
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
  let m := a.minFac
  let t := a/m
  have prime_m : m.Prime := Nat.minFac_prime (by omega)
  have hm : m*t=a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have hmt : m≤t := Nat.minFac_le_div (by omega) comp
  have hoods : Odd m ∧ Odd t := Nat.odd_mul.mp (hm ▸ ha)
  have low : 3 ≤ m := by
    have := prime_m.two_le
    have := Nat.odd_iff.mp hoods.1
    omega
  refine ⟨m,t,hm.symm,prime_m,hoods.1,hoods.2,low,?_⟩
  by_contra! short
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
  have certified := factor_certificate ⟨m,by omega⟩ ⟨t,short⟩ low (low.trans hmt) hoods.1 hoods.2
    (by change 20 ≤ m*t; omega)
  change 19∣2^(m*t)+1 ∨ 5419∣2^(m*t)+1 ∨ 683∣2^(m*t)+1 ∨ 2731∣2^(m*t)+1 ∨
    4051∣2^(m*t)+1 ∨ (43∣2^(m*t)+1 ∧ 11∣2^(m*t)+1) ∨ 4363953127297∣2^(m*t)+1 at certified
  rw [hm] at certified
  rcases certified with h|h|h|h|h|⟨h43,h11⟩|h
  · exact h19 (seed (by norm_num) (by decide) (by decide) h)
  · exact h5 (shift (by norm_num) (by decide) (by decide)
      (seed (p:=5419) (by norm_num) (by decide) (by decide) h) (by decide))
  · exact h19 (shift (by norm_num) (by decide) (by decide)
      (seed (p:=683) (by norm_num) (by decide) (by decide) h) (by decide))
  · have hq := seed (p:=2731) (by norm_num) (by decide) (by decide) h
    have hs := shift (p:=683) (by norm_num) (by decide) (by decide) hq (by decide)
    exact h19 (shift (by norm_num) (by decide) (by decide) hs (by decide))
  · have hq := seed (p:=4051) (by norm_num) (by decide) (by decide) h
    have hs := shift (p:=1013) (by norm_num) (by decide) (by decide) hq (by decide)
    exact shiftSq (p:=13) (by norm_num) (by decide) (by decide) hs (by decide)
  · have hq := seed (p:=43) (by norm_num) (by decide) (by decide) h43
    have h11q : 11∣∏ q ∈ P,(q+1) :=
      (by decide : 11∣(43:ℕ)+1).trans (Finset.dvd_prod_of_mem _ hq)
    exact square_excess (p:=11) (by norm_num) (by decide) (by decide) (fun q h => (hp q h).1) E
      (Nat.mul_dvd_mul (h11.mul_right (2^21)) h11q)
  · have hq := seed septic_seed_prime (by decide) (by decide) h
    exact h19 (shift (by norm_num) (by decide) (by decide) hq (by decide))

end CompositeSmall

namespace CompositePositive

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem prove_from_root (large second : Bool) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∧ ((large = false ∧ second = true) → q ≠ 7)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if large then (if second then [139,139] else [139]) else (if second then [3,3,139] else [3,3])
  let target : ℚ := if large then (if second then 19321/16384 else 139/128) else (if second then 1251/1024 else 9/8)
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/32000) ≤ gain R)
      (hhi : gain R < target*(1+1/32000)),
    False := by
  intro gain Eligible oddPart Capacity initialL target
  let coefficient : ℕ := if large then (if second then 524288000 else 4096000) else (if second then 32768000 else 256000)
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := 31999*D
  let high (D : ℕ) := 32001*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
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
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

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
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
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
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<31999) hD)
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
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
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
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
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
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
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
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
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
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,Bool.not_false,Bool.and_self]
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
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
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
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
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
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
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
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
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
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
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
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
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
  have calculation : ∃ fuel, accepted fuel (3,initialL,0) = true := by
    cases large <;> cases second <;> refine ⟨10,?_⟩ <;> decide +kernel
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/32000) ≤ gain R)
      (hhi : gain R < target*(1+1/32000)) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      cases large <;> cases second <;> simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      obtain ⟨ex,_⟩ := he p hR
      apply ex
      cases large <;> cases second <;> simp only [initialL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hP <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      cases large <;> cases second <;> norm_num [low,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      cases large <;> cases second <;> norm_num [high,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root


theorem d9_excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hB : ∀ q ∈ R, q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 9*(∏ q ∈ R, q))
    (hlo : (1-1/32000)*((9:ℚ)/8) < ∏ q ∈ R, (1 + 1/(q:ℚ)))
    (hhi : (∏ q ∈ R, (1 + 1/(q:ℚ))) < ((9:ℚ)/8)*(1+1/32000)) : False := by
  exact prove_from_root false false hp (fun q hq => ⟨hB q hq, by simp⟩) hc (by
    change ((9:ℚ)/8)*(1-1/32000) ≤ _
    rw [mul_comm ((9:ℚ)/8)]
    exact hlo.le) hhi

theorem d1251_excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hB : ∀ q ∈ R, q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (h7 : 7 ∉ R)
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 1251*(∏ q ∈ R, q))
    (hlo : (1-1/32000)*((1251:ℚ)/1024) < ∏ q ∈ R, (1 + 1/(q:ℚ)))
    (hhi : (∏ q ∈ R, (1 + 1/(q:ℚ))) < ((1251:ℚ)/1024)*(1+1/32000)) : False := by
  exact prove_from_root false true hp (fun q hq => ⟨hB q hq, fun _ e => h7 (e ▸ hq)⟩) hc (by
    change ((1251:ℚ)/1024)*(1-1/32000) ≤ _
    rw [mul_comm ((1251:ℚ)/1024)]
    exact hlo.le) hhi

theorem d19321_excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hB : ∀ q ∈ R, q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 19321*(∏ q ∈ R, q))
    (hlo : (1-1/32000)*((19321:ℚ)/16384) < ∏ q ∈ R, (1 + 1/(q:ℚ)))
    (hhi : (∏ q ∈ R, (1 + 1/(q:ℚ))) < ((19321:ℚ)/16384)*(1+1/32000)) : False := by
  exact prove_from_root true true hp (fun q hq => ⟨hB q hq, by simp⟩) hc (by
    change ((19321:ℚ)/16384)*(1-1/32000) ≤ _
    rw [mul_comm ((19321:ℚ)/16384)]
    exact hlo.le) hhi

theorem d139_excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hB : ∀ q ∈ R, q ∉ ({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (hc : (∏ q ∈ R, ordCompl[2](q+1)) ∣ 139*(∏ q ∈ R, q))
    (hlo : (1-1/32000)*((139:ℚ)/128) < ∏ q ∈ R, (1 + 1/(q:ℚ)))
    (hhi : (∏ q ∈ R, (1 + 1/(q:ℚ))) < ((139:ℚ)/128)*(1+1/32000)) : False := by
  exact prove_from_root true false hp (fun q hq => ⟨hB q hq, by simp⟩) hc (by
    change ((139:ℚ)/128)*(1-1/32000) ≤ _
    rw [mul_comm ((139:ℚ)/128)]
    exact hlo.le) hhi

end CompositePositive

namespace CompositeNeutral

-- Neutral-layer path argument from @ubuwaits's fixed-core note, sections 5–6.
-- The R9 root-product and geometric-tail lemmas cover the entire group.

private theorem loss_window {x y b : ℚ} (hx : 16≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ 2*b/y<2*(1-4/(5*x)) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have h := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at h
  · have hv : 5*x*b < (5*x-4)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(5*x*b) = 5*x*((x+1)*b) := by ring
        _ = 5*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((5*x-4)*y) := by nlinarith [mul_nonneg (show 0≤x-16 by linarith) hy0.le]
    have h : b/y < (5*x-4)/(5*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rw [sub_div,div_self (show 5*x≠0 by positivity)] at h
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left h (by norm_num : 0<(2:ℚ))

private theorem root_cost {t : ℕ} (ht : 15≤t) (ho : Odd t) {T : Finset ℕ}
    (hp : ∀ q ∈ T, q.Prime) (floor : ∀ q ∈ T,2^t<q)
    (powers : ∀ q ∈ T, ∃ k : ℕ, q+1=2^k) :
    ∑ q ∈ T, 2/((q:ℚ)-1) ≤ 4/(5*(2:ℚ)^t) := by
  let x := 2^t
  have hx : 16≤x := (show 2^4≤2^t from Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : 2^(t+2)=4*x := by dsimp only [x]; rw [pow_add]; ring
  have h16 : 2^(t+4)=16*x := by dsimp only [x]; rw [pow_add]; ring
  have shape (q : ℕ) (hq : q∈T) : q=4*x-1 ∨ 16*x≤q+1 := by
    obtain ⟨k,hk⟩ := powers q hq
    have prior : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := floor q hq
      omega
    have mq : mersenne k=q := by unfold mersenne; omega
    have pk : k.Prime := Nat.Prime.of_mersenne (mq ▸ hp q hq)
    have ok := pk.odd_of_ne_two (by omega)
    by_cases h : k=t+2
    · rw [h,h4] at hk
      exact Or.inl (by omega)
    · have htodd := Nat.odd_iff.mp ho
      have hkodd := Nat.odd_iff.mp ok
      have hle : t+4≤k := by omega
      have := Nat.pow_le_pow_right (by decide : 0<2) hle
      exact Or.inr (by omega)
  have th := Core19181MersenneTail.mersenne_interval_tail_of_cutoff T {4*x-1}
    (N:=0) (H:=16*x-2) (x:=16*x) (by omega) (fun _ _ => Nat.zero_le _) powers
    (by intro q hq; have := Finset.mem_singleton.mp hq; omega)
    (by intro q hq _ hi; apply Finset.mem_singleton.mpr; rcases shape q hq with h|h <;> omega)
    (by intro q _ hi; omega)
  simp only [Finset.sum_singleton] at th
  have hxq : (16:ℚ)≤x := by exact_mod_cast hx
  have cast4 : ((4*x-1 : ℕ):ℚ) = 4*(x:ℚ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [cast4] at th
  push_cast at th
  have small : 2/(4*(x:ℚ)-1-1)≤8/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have tail : 4/(16*(x:ℚ)-2)≤4/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hx0 : (x:ℚ)≠0 := by linarith
  calc
    _ ≤ 8/(15*(x:ℚ))+4/(15*x) := th.trans (add_le_add small tail)
    _ = 4/(5*(x:ℚ)) := by field_simp; ring
    _ = _ := by simp [x]

/-- A neutral group for the layer (2^(m*t)+1)/(2^t+1) is impossible at odd t≥15. -/
theorem excluded {m t B : ℕ} {T : Finset ℕ} (ht : 15≤t) (ho : Odd t) (hm : 3 ≤ m)
    (hp : ∀ q ∈ T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q)
    (gain : (B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : False := by
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have hx : 16≤x := by
    change (2:ℚ)^4≤2^t
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have y0 : y≠0 := by linarith
  have g : (∏ q ∈ T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏ q ∈ T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : 2^t<q := by
    have rest : 1≤∏ r ∈ T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏ r ∈ T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (2:ℚ)^t<q := by change x<(q:ℚ); linarith
    exact_mod_cast yy
  let L := T.filter fun q => ∀ r ∈ T, ¬r∣q+1
  have pure (q : ℕ) (hq : q∈L) : ∃ k : ℕ,q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    exact ⟨_,by simpa only [Nat.dvd_one.mp hodd,mul_one] using form⟩
  have cost := root_cost ht ho (fun q (hq : q∈L) => (hp q (Finset.mem_filter.mp hq).1).1)
    (fun q hq => floor q (Finset.mem_filter.mp hq).1) pure
  apply Core19181Reflection.reject_node hp un (W:=2*B/y) (M:=4/(5*x))
    (div_nonneg (by positivity) (by linarith)) _ cost _ checked
  · have eqn : (2*(B:ℚ)/y)*(∏ q ∈ T,(1+1/(q:ℚ))) = 2 := by
      calc _ = 2*((B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ))))/y := by ring
           _ = 2*y/y := by rw [gain]
           _ = 2 := by field_simp
    exact eqn.ge
  · exact (div_lt_iff₀ (by linarith : 0<5*x)).mpr (by linarith)

end CompositeNeutral

/- Even neutral quotient layers. The pure-root loss sum and the exceptional
first root follow @ubuwaits, Erdős1052-core-bounds, §6, lines 393–430,
https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L393-L430 -/
namespace EvenNeutral

private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring

private theorem cutoff_mod {h : ℕ} (hh : 4≤h) (hp : Nat.Prime (2^h+1)) :
    2^h%10=6 := by
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : h≠0) hp
  have kn : 2≤k := by
    by_contra! u
    interval_cases k <;> simp_all
  have hd : 4∣h := hk ▸ (show (2:ℕ)^2∣2^k from pow_dvd_pow _ kn)
  obtain ⟨j,ej⟩ := hd
  have mod5 : 2^h %5=1 := by
    have v := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j
    rw [ej,pow_mul]
    exact (show ((2^4)^j:ℕ)%5=1%5 from by simpa only [Nat.ModEq,one_pow] using v)
  have ev : 2∣2^h := dvd_pow_self _ (by omega)
  omega

private theorem residue11 {t : ℕ} (ht : t%10=6) : 2^t%11=9 := by
  have et : t=10*(t/10)+6 := by omega
  have v := ((show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (t/10)).mul_right (2^6)
  change ((2^10)^(t/10)*2^6)%11=(1^(t/10)*2^6)%11 at v
  conv_lhs => rw [et,pow_add,pow_mul]
  exact (show _=(2^6)%11 from by simpa only [one_pow,one_mul] using v).trans (by decide)

private theorem residue3 {t : ℕ} (ht : 2∣t) : 2^t%3=1 := by
  obtain ⟨j,rfl⟩ := ht
  have v := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  rw [pow_mul]
  exact (show ((2^2)^j:ℕ)%3=1%3 from by simpa only [Nat.ModEq,one_pow] using v)


private theorem no_three {T : Finset ℕ} {B : ℕ} (hp : ∀r∈T,r.Prime ∧ r≠2)
    (h3 : 3∉T) (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q) {r : ℕ}
    (hr : r∈T) : ¬3∣r+1 := by
  intro hd
  have ho : 3∣ordCompl[2](r+1) := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)
  have hv := dvd_mul_of_dvd_right (ho.trans (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hr)) B
  rw [hb] at hv
  obtain ⟨s,hs,hd⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp s hs).1).mp hd
  exact h3 (eq ▸ hs)

private theorem next_large {h t x Q r : ℕ} (hh : 4≤h) (tval : t=2^h)
    (xval : x=2^t) (qval : Q+1=2*x) (hq : Q.Prime ∧ Q≠2)
    (hr : r.Prime ∧ r≠2) (_lr : 11<r) (hd : Q∣r+1) (no3 : ¬3∣r+1) : 8*Q≤r+1 := by
  have mq : mersenne (t+1)=Q := by unfold mersenne; rw [pow_succ,←xval]; omega
  have pt := Nat.Prime.of_mersenne (mq ▸ hq.1)
  have m10 := cutoff_mod hh (tval ▸ pt)
  have m11 : x%11=9 := xval ▸ residue11 (tval ▸ m10)
  have tv : 2∣t := tval ▸ dvd_pow_self 2 (by omega)
  have m3 : x%3=1 := xval ▸ residue3 tv
  have he := Nat.odd_iff.mp (hr.1.odd_of_ne_two hr.2)
  have ec : Nat.Coprime 2 Q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.symm
  obtain ⟨j,eq⟩ := ec.mul_dvd_of_dvd_of_dvd (show 2∣r+1 by omega) hd
  by_cases large : 4≤j
  · exact (show 8*Q=(2*Q)*4 by ring) ▸ (eq ▸ Nat.mul_le_mul_left (2*Q) large)
  · interval_cases j
    · simp at eq
    · simp at eq
      have k : 11∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr.1).mp k
      omega
    · have k : 3∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr.1).mp k
      omega
    · exact False.elim (no3 (by omega))

private theorem root_shape {t x Q q : ℕ} (et : 2∣t) (ht : 16≤t)
    (xval : x=2^t) (qval : Q+1=2*x) (pp : q.Prime) (floor : x<q) (ne : q≠Q)
    (power : ∃k:ℕ,q+1=2^k) : 8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
  obtain ⟨k,hk⟩ := power
  have prior : t<k := by
    by_contra! h
    have sm := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have mq : mersenne k=q := by unfold mersenne; omega
  have pk := Nat.Prime.of_mersenne (mq ▸ pp)
  have ok := pk.odd_of_ne_two (by omega)
  have ne1 : k≠t+1 := by
    intro e
    rw [e,pow_succ,← xval] at hk
    omega
  have ok' := Nat.odd_iff.mp ok
  have hle : t+3≤k := by omega
  have hv := Nat.pow_le_pow_right (by decide : 0<2) hle
  rw [pow_add,←xval,←hk] at hv
  exact ⟨by omega,⟨k,ok,hk⟩⟩

private theorem roots_after_erase {h t x Q : ℕ} {T : Finset ℕ} (hh : 4≤h)
    (tval : t=2^h) (xval : x=2^t) (qval : Q+1=2*x)
    (ht : 16≤t) (hx : 48≤x) (hp : ∀r∈T,r.Prime ∧ r≠2) (floor : ∀r∈T,x<r)
    (cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏q∈T,q))
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (n3 : ∀r∈T,¬3∣r+1) :
    ∑ q ∈ (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1), 2/((q:ℚ)+1) ≤
      1/(3*(x:ℚ))+1/(4*(Q:ℚ)) := by
  classical
  let L := (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1)
  let original := fun (q : ℕ) => ∀r∈T, ¬r∣q+1
  let P := L.filter original
  let Z := L.filter fun q => ¬original q
  have actual {q} (hq : q∈L) : q∈T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have shape (q : ℕ) (hq : q∈P) :
      8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
    obtain ⟨l,orig⟩ := Finset.mem_filter.mp hq
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp l).1
    have qr := actual l
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp qr orig
    exact root_shape (tval ▸ dvd_pow_self 2 (by omega)) ht xval qval (hp q qr).1
      (floor q qr) ne ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have psmall := pure_tail P (8*x) (by omega) (fun q v => (shape q v).1) (fun q v => (shape q v).2)
  have ps : ∑q∈P,2/((q:ℚ)+1) ≤ 1/(3*(x:ℚ)) := by
    push_cast at psmall
    convert psmall using 1
    field_simp
  have donor (q : ℕ) (hq : q∈Z) : Q∈T ∧ Q∣q+1 := by
    obtain ⟨l,bad⟩ := Finset.mem_filter.mp hq
    change ¬∀r∈T,¬r∣q+1 at bad
    push Not at bad
    obtain ⟨r,hr,hd⟩ := bad
    by_cases eq : r=Q
    · exact eq ▸ ⟨hr,hd⟩
    · exact False.elim ((Finset.mem_filter.mp l).2 r (Finset.mem_erase.mpr ⟨eq,hr⟩) hd)
  have zsmall : ∑q∈Z,2/((q:ℚ)+1) ≤ 1/(4*(Q:ℚ)) := by
    by_cases ze : Z.Nonempty
    · obtain ⟨q,hq⟩ := ze
      have d := donor q hq
      have qt := actual (Finset.mem_filter.mp hq).1
      have eq : Z={q} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq,fun r hr => ?_⟩
        exact uniq Q d.1 r (actual (Finset.mem_filter.mp hr).1) q qt (donor r hr).2 d.2
      rw [eq,Finset.sum_singleton]
      have bound := next_large hh tval xval qval (hp Q d.1) (hp q qt)
        (by have := floor q qt; omega) d.2 (n3 q qt)
      have bq : 8*(Q:ℚ) ≤ q+1 := by exact_mod_cast bound
      have Qp : 0<(Q:ℚ) := by exact_mod_cast (hp Q d.1).1.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ze,Finset.sum_empty]
      positivity
  change ∑q∈L,2/((q:ℚ)+1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L original]
  exact add_le_add ps zsmall

private theorem loss_window {x y b : ℚ} (hx : 48≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ b/y<1-23/(24*x) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have result := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at result
  · have hv : 24*x*b < (24*x-23)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(24*x*b) = 24*x*((x+1)*b) := by ring
        _ = 24*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((24*x-23)*y) := by nlinarith [mul_nonneg (show 0≤x-48 by linarith) hy0.le]
    have res : b/y < (24*x-23)/(24*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rwa [sub_div,div_self (show 24*x≠0 by positivity)] at res

private theorem erased_reciprocal {T : Finset ℕ} {Q : ℕ}
    (hp : ∀r∈T,r.Prime ∧ r≠2)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    {x : ℚ} (hx : 48≤x) (eq : (Q:ℚ)+1=2*x)
    (cost : ∑q∈(T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(3*x)+1/(4*(Q:ℚ))) :
    1-23/(24*x) ≤ 1/(∏ q∈T, (1+1/(q:ℚ))) := by
  let R := T.erase Q
  have rb := reciprocal_bound R (fun p hp' => hp p (Finset.mem_of_mem_erase hp'))
    (fun r hr p hp q hq => uniq r (Finset.mem_of_mem_erase hr) p (Finset.mem_of_mem_erase hp)
      q (Finset.mem_of_mem_erase hq))
  have tpos : 0<∏q∈T,(1+1/(q:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have full : ∏q∈T,(1+1/(q:ℚ)) ≤ (1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ))) := by
    by_cases hQ : Q∈T
    · exact (Finset.mul_prod_erase T (fun q : ℕ => (1+1/(q:ℚ))) hQ).symm.le
    · simp only [R,Finset.erase_eq_of_notMem hQ]
      exact le_mul_of_one_le_left tpos.le (NinthRouting.gain_one_le Q)
  have Qp : 0<(Q:ℚ) := by linarith
  have factor : 0<1+1/(Q:ℚ) := by positivity
  have ls : 1-(1/(3*x)+1/(4*(Q:ℚ))) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) := by
    exact (sub_le_sub_left cost 1).trans rb
  have num : (1-23/(24*x))*(1+1/(Q:ℚ)) ≤ 1-(1/(3*x)+1/(4*(Q:ℚ))) := by
    field_simp [Qp,show 0<x by linarith]
    nlinarith
  calc
    _ ≤ (1/(∏q∈R,(1+1/(q:ℚ))))/(1+1/(Q:ℚ)) := (le_div_iff₀ factor).mpr (num.trans ls)
    _ = 1/((1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ)))) := by rw [div_div,mul_comm]
    _ ≤ _ := one_div_le_one_div_of_le tpos full

/-- The quotient (2^(m*t)+1)/(2^t+1) has no neutral group for t=2^h and h≥4.
The exceptional Mersenne-root estimate follows @ubuwaits, fixed-core note §6. -/
theorem excluded {m t h B : ℕ} {T : Finset ℕ} (hh : 4≤h) (tval : t=2^h) (hm : 3 ≤ m)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (B:ℚ)*(∏q∈T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : False := by
  let X : ℕ := 2^t
  let Q := 2*X-1
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have ht : 16≤t := tval ▸ Nat.pow_le_pow_right (by decide : 0<2) hh
  have hX : 48≤X := calc
    48 ≤ 2^6 := by decide
    _ ≤ X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have castX : (X:ℚ)=x := by simp [X,x]
  have eq : Q+1=2*X := by dsimp only [Q]; omega
  have eqrat : (Q:ℚ)+1=2*x := by rw [←castX]; exact_mod_cast eq
  have hx : 48≤x := by rw [←castX]; exact_mod_cast hX
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have g : (∏ q∈T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : X<q := by
    have rest : 1≤∏ r∈T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏r∈T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (X:ℚ)<q := by rw [castX]; linarith
    exact_mod_cast yy
  have n3 : 3∉T := by intro e; have := floor 3 e; omega
  have cost := roots_after_erase hh tval (show X=2^t from rfl) eq ht hX hp floor cap un
    (fun _ hq => no_three hp n3 hb hq)
  rw [castX] at cost
  have lower := erased_reciprocal hp un hx eqrat cost
  rw [g,one_div_div] at lower
  exact (not_lt_of_ge lower) checked

end EvenNeutral

namespace EvenCoreLeft

-- The residue-two prime extraction follows the elementary descent of
-- @adammcarter and R2.H2.R5. The proofs here have only the R2 parent import.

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

private theorem residue_two_outside {q : ℕ} (hq : q.Prime) (h3 : q%3=2) : ¬q ∣ 1565001 := by
  intro h
  rw [show 1565001=3^4*139^2 by decide] at h
  rcases hq.dvd_mul.mp h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139)).mp (hq.dvd_of_dvd_pow h)
    omega


private theorem member_of_prod {T : Finset ℕ} {q : ℕ} (hp : ∀ p ∈ T,p.Prime)
    (hq : q.Prime) (h : q ∣ ∏ p ∈ T,p) : q∈T := by
  obtain ⟨p,hpT,hd⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hpT)).mp hd]

/-- The left group at an even height necessarily uses a factor of three. -/
theorem left_spends_three {t d : ℕ} {T : Finset ℕ} (ht : Even t)
    (hp : ∀ p ∈ T,p.Prime) (no3 : 3∉T) (hd : d∣1565001)
    (hb : (2^t+1)*(∏ p ∈ T,ordCompl[2](p+1))=d*(∏ p ∈ T,p)) : 3∣d := by
  obtain ⟨k,hk⟩ := ht
  have hres : (2:ℕ)^t%3=1 := by
    rw [show t=2*k by omega,pow_mul]
    simpa only [Nat.ModEq,one_pow,Nat.one_mod] using
      (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  obtain ⟨q,hq,hseed,hq3⟩ := exists_prime_mod3 (2^t+1) (by rw [Nat.add_mod,hres])
  have rhs : q∣d*(∏ p ∈ T,p) := hb ▸ hseed.mul_right _
  have hmem : q∈T := member_of_prod hp hq ((hq.dvd_mul.mp rhs).resolve_left
    (fun h => residue_two_outside hq hq3 (h.trans hd)))
  have pay : 3∣∏ p ∈ T,ordCompl[2](p+1) :=
    (Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3∣q+1) (by decide : ¬2∣3)).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hmem)
  exact (Nat.prime_three.dvd_mul.mp (hb ▸ pay.mul_left _)).resolve_right
    (fun h => no3 (member_of_prod hp Nat.prime_three h))

/-- If a positive exponent is not a pure power of two, its odd part is at least three. -/
theorem odd_factor {a : ℕ} (ha : 0<a) (hne : a≠2^(a.factorization 2)) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ a=m*2^(a.factorization 2) := by
  let m := ordCompl[2] a
  have eqn : a=m*2^(a.factorization 2) := by
    simpa only [m,Nat.mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have hodd : Odd m := Nat.odd_iff.mpr (by
    have h : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    omega)
  have hone : m≠1 := by
    intro h
    exact hne (by simpa only [h,one_mul] using eqn)
  refine ⟨m,hodd,?_,eqn⟩
  obtain ⟨j,hj⟩ := hodd
  omega

end EvenCoreLeft

namespace ExponentGroups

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

private theorem exact_round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(2097152/1565001))
    (hlo : (1-1/32000)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/32000)*A)
    (hz : 0<z) (hs : z*(1+1/32000)<2) (ht : (2:ℚ)/(2097152/1565001) < 2*z*(1-1/32000))
    (rep : A*C=(2:ℚ)^E*z) :
    A*C=(2:ℚ)^l*z := by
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
  simpa only [lead] using rep

private theorem divisors {v : ℕ} (h : v∣521667) :
    v=1 ∨ v=3 ∨ v=9 ∨ v=27 ∨ v=139 ∨ v=417 ∨ v=1251 ∨ v=3753 ∨ v=19321 ∨ v=57963 ∨ v=173889 ∨ v=521667 := by
  have h' : v ∣ (3:ℕ)^3 * 139^2 := h
  obtain ⟨x,y,hx,hy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul h'
  obtain ⟨i,hi,xi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hx
  obtain ⟨j,hj,yj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 139)).mp hy
  subst x; subst y
  interval_cases i <;> interval_cases j <;> norm_num at eq <;> omega

/-- Split the binary seed and bound each group, including the full undebited
denominator on the second side. The neutral side has dyadic exponent exactly
(m−1)t and is handled by the Mersenne path estimate. -/
theorem incompatible {m t : ℕ} {P : Finset ℕ}
    (hm : 3≤ m) (oddm : Odd m) (ht : 15≤t)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ))
    (hb : (2^(m*t)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001))
    (first : ∀ (T : Finset ℕ) (d : ℕ), T⊆P → d∣1565001 →
      (2^t+1)*(∏q∈T,ordCompl[2](q+1))=d*(∏q∈T,q) → 3∣d)
    (neutral : ∀ (U : Finset ℕ) (B : ℕ), (∀q∈U,q.Prime∧q≠2) →
      2^(m*t)+1=(2^t+1)*B → B*(∏q∈U,ordCompl[2](q+1))=(∏q∈U,q) →
      (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False) : False := by
  have hmult := oddm.nat_add_dvd_pow_add_pow (2^t : ℕ) 1
  rw [one_pow,←pow_mul,Nat.mul_comm t m] at hmult
  obtain ⟨B,hseed⟩ := hmult
  have split := NinthRouting.split_support P hp (A:=2^t+1) (B:=B) (D:=1565001)
  simp only [Nat.add_comm 1] at split
  rw [hseed] at hb
  obtain ⟨T,U,d,e,dis,un,de,dt,eu⟩ := split hb
  have subT : T⊆P := un ▸ Finset.subset_union_left
  have subU : U⊆P := un ▸ Finset.subset_union_right
  have pT (q : ℕ) (h : q∈T) := hp q (subT h)
  have pU (q : ℕ) (h : q∈U) := hp q (subU h)
  have eT (q : ℕ) (h : q∈T) := he q (subT h)
  have eU (q : ℕ) (h : q∈U) := he q (subU h)
  have d3 := first T d subT (by rw [←de];exact dvd_mul_right _ _) dt
  obtain ⟨v,rfl⟩ := d3
  have dve : v*e=521667 := by nlinarith only [de]
  have dv : v∣521667 := ⟨e,dve.symm⟩
  obtain ⟨bpos,blo,bhi,alo,ahi⟩ := seed_windows ht (by omega : 1≤ m) hseed
  have up {S : Finset ℕ} (s : S⊆P) := (Finset.prod_le_prod_of_subset_of_one_le s
    (fun q _ => zero_le_one.trans (NinthRouting.gain_one_le q)) (fun q _ _ => NinthRouting.gain_one_le q)).trans_lt hmass
  have capA := up subT
  have capB := up subU
  have unityA := Finset.one_le_prod fun q (_ : q∈T) => NinthRouting.gain_one_le q
  have unityB := Finset.one_le_prod fun q (_ : q∈U) => NinthRouting.gain_one_le q
  have capT : (∏q∈T,ordCompl[2](q+1)) ∣ (3*v)*(∏q∈T,q) := dt ▸ dvd_mul_left _ _
  have capU : (∏q∈U,ordCompl[2](q+1)) ∣ e*(∏q∈U,q) := eu ▸ dvd_mul_left _ _
  have ratioA := NinthRouting.group_ratio pT (A:=2^t+1) (d:=3*v)
  have ratioB := NinthRouting.group_ratio pU (A:=B) (d:=e)
  simp only [Nat.add_comm 1] at ratioA ratioB
  specialize ratioA dt
  specialize ratioB eu
  push_cast at ratioA ratioB
  have nearA {z:ℚ} {j:ℕ} (hj : z*2^j=3*v) (hz : 0<z) (hs : z*(1+1/32000)<2)
      (hw : (2:ℚ)/(2097152/1565001)<2*z*(1-1/32000)) :=
    NinthRouting.round (by positivity) unityA capA alo ahi hz hs hw
      (show _ = (2:ℚ)^((∑q∈T,(q+1).factorization 2)+j)*z by rw [ratioA,←hj,pow_add];ring)
  have nearB {z:ℚ} {j:ℕ} (hj : z*2^j=e) (hz : 0<z) (hs : z*(1+1/32000)<2)
      (hw : (2:ℚ)/(2097152/1565001)<2*z*(1-1/32000)) :=
    NinthRouting.round bpos unityB capB blo bhi hz hs hw
      (show _ = (2:ℚ)^((∑q∈U,(q+1).factorization 2)+j)*z by rw [ratioB,←hj,pow_add];ring)
  rcases divisors dv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have na := nearA (z:=(3/2:ℚ)) (j:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact CompositePositive.d9_excluded pT eT capT (by linarith only [na.1]) na.2
  · have na := nearA (z:=(27/16:ℚ)) (j:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(81/64:ℚ)) (j:=6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have eqe : e=19321 := by omega
    subst e
    have nb := nearB (z:=(19321/16384:ℚ)) (j:=14) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact CompositePositive.d19321_excluded pU eU capU (by linarith only [nb.1]) nb.2
  · have na := nearA (z:=(417/256:ℚ)) (j:=8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(1251/1024:ℚ)) (j:=10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have eqe : e=1251 := by omega
    subst e
    have nb := nearB (z:=(1251/1024:ℚ)) (j:=10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases h7 : 7∈T
    · exact CompositePositive.d1251_excluded pU eU (Finset.disjoint_left.mp dis h7) capU (by linarith only [nb.1]) nb.2
    · exact CompositePositive.d1251_excluded pT eT h7 capT (by linarith only [na.1]) na.2
  · have na := nearA (z:=(3753/2048:ℚ)) (j:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(11259/8192:ℚ)) (j:=13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have eqe : e=139 := by omega
    subst e
    have nb := nearB (z:=(139/128:ℚ)) (j:=7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact CompositePositive.d139_excluded pU eU capU (by linarith only [nb.1]) nb.2
  · have na := nearA (z:=(57963/32768:ℚ)) (j:=15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(173889/131072:ℚ)) (j:=17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have eqe : e=9 := by omega
    subst e
    have nb := nearB (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact CompositePositive.d9_excluded pU eU capU (by linarith only [nb.1]) nb.2
  · have na := nearA (z:=(521667/262144:ℚ)) (j:=18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(1565001/1048576:ℚ)) (j:=20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have eqe : e=1 := by omega
    subst e
    have ne : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)*1 := exact_round bpos unityB capB blo bhi (z:=1) (by norm_num) (by norm_num) (by norm_num) (by simpa using ratioB)
    exact neutral U B pU hseed (by simpa only [one_mul] using eu) (by simpa using ne)

theorem odd_incompatible {m t : ℕ} {P : Finset ℕ}
    (hm : 3 ≤ m) (oddm : Odd m) (ht : 15≤t) (oddt : Odd t)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ))
    (hb : (2^(m*t)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) : False := by
  apply incompatible hm oddm ht hp he hb hmass
  · intro T d sub _ dt
    have a3 : 3∣2^t+1 := by simpa using oddt.nat_add_dvd_pow_add_pow 2 1
    exact charge_three (fun q h => hp q (sub h)) (fun h => he 3 (sub h) (by decide)) dt (dvd_mul_of_dvd_left a3 _)
  · exact fun _ _ pU hseed eu ne => CompositeNeutral.excluded ht oddt hm pU hseed eu ne

end ExponentGroups

namespace Core42255027Prime

/-- At the exact odd powerful core 3⁷·139², the full balance forces
every odd binary exponent to be prime. -/
theorem exponent {a : ℕ} {S : Finset ℕ} (ha : Odd a)
    (hp : ∀q∈S,q.Prime∧q≠2) (outside : ∀q∈S,q∉({3,139}:Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏q∈S,(q+1))=2^(a+1)*(3^7*139^2)*(∏q∈S,q)) : a.Prime := by
  by_contra comp
  have hpos : 0<a := by obtain ⟨j,hj⟩ := ha; omega
  have hps (q : ℕ) (h : q∈S) : q.Prime∧q≠2∧q≠3∧q≠139 := by
    have o := outside q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨(hp q h).1,(hp q h).2,o⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,em⟩ := Core3139Seed.residual hpos hps E
  have pp (p : ℕ) (h : p∈P) : p.Prime∧p≠2 := ⟨(hr p h).1,(hr p h).2.1⟩
  have ban (p : ℕ) (h : p∈P) : p∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr p h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  obtain ⟨m,t,eq,_,om,ot,hm,ht⟩ := CompositeSmall.large_factors ha comp pp
    (fun h => ban 5 h (by decide)) (fun h => ban 19 h (by decide)) en
  rw [eq] at eo
  exact ExponentGroups.odd_incompatible hm om ht ot pp ban eo em

/-- Every odd exponent of two in a unitary-perfect number with exact odd
powerful core 3⁷·139² is prime. -/
theorem unitary_perfect_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ)) (ha : Odd (n.factorization 2)) :
    (n.factorization 2).Prime := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  have pos : 0<n.factorization 2 := by obtain ⟨j,hj⟩ := ha; omega
  obtain ⟨hpr,hout,eq⟩ := Core42255027.balance_of_test pos hp E
  exact exponent ha hpr hout eq

end Core42255027Prime

namespace Core42255027Shape

/-- If 16 divides the binary exponent at the exact core 3⁷·139², the
exponent is a power of two. -/
theorem even_shape {a : ℕ} {S : Finset ℕ} (pos : 0<a) (hh : 4≤a.factorization 2)
    (hp : ∀q∈S,q.Prime∧q≠2) (outside : ∀q∈S,q∉({3,139}:Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏q∈S,(q+1))=2^(a+1)*(3^7*139^2)*(∏q∈S,q)) :
    a=2^(a.factorization 2) := by
  by_contra wrong
  obtain ⟨m,om,hm,eq⟩ := EvenCoreLeft.odd_factor pos wrong
  let h := a.factorization 2
  let t := 2^h
  have ht : 15≤t := by
    have h16 : 2^4 ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
    change 15≤2^h
    omega
  have et : Even t := (by decide : Even (2:ℕ)).pow_of_ne_zero (by dsimp [h];omega : h≠0)
  have hps (p : ℕ) (h : p∈S) : p.Prime∧p≠2∧p≠3∧p≠139 := by
    have o := outside p h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨(hp p h).1,(hp p h).2,o⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,_,eo,em⟩ := Core3139Seed.residual pos hps E
  have pp (p : ℕ) (h : p∈P) : p.Prime∧p≠2 := ⟨(hr p h).1,(hr p h).2.1⟩
  have ban (p : ℕ) (h : p∈P) : p∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr p h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  change a=m*t at eq
  rw [eq] at eo
  apply ExponentGroups.incompatible hm om ht pp ban eo em
  · intro T d sub hd bal
    exact EvenCoreLeft.left_spends_three et (fun p H => (pp p (sub H)).1)
      (fun H => ban 3 (sub H) (by decide)) hd bal
  · exact fun _ _ ps seed bal gain => EvenNeutral.excluded hh (t:=t) rfl hm ps seed bal gain

end Core42255027Shape

/- Fermat divisors at heights 5 through 13. The fixed block has already used
the ordinary primes 5 and 23. Primality uses the R9 Lucas certificate method.
The historical Fermat divisors are tabulated in Wilfrid Keller's compilation,
https://homes.cerias.purdue.edu/~ssw/keller.html. -/
namespace FermatLow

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

private theorem prime_114689 : Nat.Prime 114689 := by
  apply lucas_factors 114689 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_137089 : Nat.Prime 137089 := by
  apply lucas_factors 137089 11 [2,2,2,2,2,2,2,3,3,7,17]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_274177 : Nat.Prime 274177 := by
  apply lucas_factors 274177 5 [2,2,2,2,2,2,2,2,3,3,7,17]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_319489 : Nat.Prime 319489 := by
  apply lucas_factors 319489 23 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,13]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_752107 : Nat.Prime 752107 := by
  apply lucas_factors 752107 2 [2,3,103,1217]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_factors 1896229 2 [2,2,3,3,52673]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_factors 2424833 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_3350209 : Nat.Prime 3350209 := by
  apply lucas_factors 3350209 13 [2,2,2,2,2,2,3,17449]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_6700417 : Nat.Prime 6700417 := by
  apply lucas_factors 6700417 5 [2,2,2,2,2,2,2,3,17449]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_45592577 : Nat.Prime 45592577 := by
  apply lucas_factors 45592577 3 [2,2,2,2,2,2,2,2,2,2,2,2,11131]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_611065913 : Nat.Prime 611065913 := by
  apply lucas_factors 611065913 3 [2,2,2,1013,75403]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_factors 3853149761 6 [2,2,2,2,2,2,5,719,16747]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_factors 18533742247 6 [2,3,3,3,181,1896229]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1896229
  · decide +kernel
  · decide +kernel

private theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  apply lucas_factors 2710954639361 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_752107
  · decide +kernel
  · decide +kernel

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_factors 116503103764643 2 [2,7,449,18533742247]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_18533742247
  · decide +kernel
  · decide +kernel

private theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  apply lucas_factors 206487726925483 2 [2,3,3,18773,611065913]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_611065913
  · decide +kernel
  · decide +kernel

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_factors 1238926361552897 3 [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_3853149761
  · decide +kernel
  · decide +kernel

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_factors 59649589127497217 3 [2,2,2,2,2,2,2,2,2,116503103764643]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl
    · norm_num1
    · exact prime_116503103764643
  · decide +kernel
  · decide +kernel

/-- On the residual natural balance, a pure binary exponent at a height from
five through thirteen forces one of the already consumed primes 5 and 23. -/
theorem excluded {a h : ℕ} {P : Finset ℕ} (ha : a=2^h) (lo : 5 ≤ h) (hi : h≤13)
    (hp : ∀q∈P,q.Prime ∧ q≠2) (h5 : 5∉P) (h23 : 23∉P)
    (E : (2^a+1)*2^21*(∏ q∈P,(q+1))=2^(a+1)*1565001*(∏q∈P,q)) : False := by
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
  subst a
  interval_cases h
  · have h0 := seed (p:=6700417) prime_6700417 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=3350209) prime_3350209 (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=5) (by norm_num1) (by decide) (by decide) h1 (by decide)
    exact h5 h2
  · have h0 := seed (p:=274177) prime_274177 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=137089) prime_137089 (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=5) (by norm_num1) (by decide) (by decide) h1 (by decide)
    exact h5 h2
  · have h0 := seed (p:=59649589127497217) prime_59649589127497217 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=733) (by norm_num1) (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=367) (by norm_num1) (by decide) (by decide) h1 (by decide)
    have h3 := shift (p:=23) (by norm_num1) (by decide) (by decide) h2 (by decide)
    exact h23 h3
  · have h0 := seed (p:=1238926361552897) prime_1238926361552897 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=206487726925483) prime_206487726925483 (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=11621) (by norm_num1) (by decide) (by decide) h1 (by decide)
    have h3 := shift (p:=149) (by norm_num1) (by decide) (by decide) h2 (by decide)
    have h4 := shift (p:=5) (by norm_num1) (by decide) (by decide) h3 (by decide)
    exact h5 h4
  · have h0 := seed (p:=2424833) prime_2424833 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=1259) (by norm_num1) (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=5) (by norm_num1) (by decide) (by decide) h1 (by decide)
    exact h5 h2
  · have h0 := seed (p:=45592577) prime_45592577 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=23) (by norm_num1) (by decide) (by decide) h0 (by decide)
    exact h23 h1
  · have h0 := seed (p:=319489) prime_319489 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=5) (by norm_num1) (by decide) (by decide) h0 (by decide)
    exact h5 h1
  · have h0 := seed (p:=114689) prime_114689 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=5) (by norm_num1) (by decide) (by decide) h0 (by decide)
    exact h5 h1
  · have h0 := seed (p:=2710954639361) prime_2710954639361 (by decide) (by decide) (by decide +kernel)
    have h1 := shift (p:=59) (by norm_num1) (by decide) (by decide) h0 (by decide)
    have h2 := shift (p:=5) (by norm_num1) (by decide) (by decide) h1 (by decide)
    exact h5 h2

/-- A residual completion whose binary exponent equals 2^h with h≥4 must
have h≥14. The remaining index four is too small for the forced binary factor. -/
theorem height_at_least_fourteen {a h : ℕ} {P : Finset ℕ} (ha : a=2^h) (hh : 4 ≤ h)
    (hp : ∀q∈P,q.Prime ∧ q≠2) (h5 : 5∉P) (h23 : 23∉P)
    (E : (2^a+1)*2^21*(∏ q∈P,(q+1))=2^(a+1)*1565001*(∏q∈P,q)) : 14≤h := by
  by_contra! hi
  by_cases h4 : h=4
  · have ea : a=16 := by simpa [h4] using ha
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
    omega
  · exact excluded ha (by omega) (by omega) hp h5 h23 E

end FermatLow

namespace FinalParity

/-- A product of distinct primes can contain at most one factor 2. -/
private theorem four_avoids_product {S : Finset ℕ} (hp : ∀p∈S,p.Prime) :
    ¬4∣∏p∈S,p := by
  intro hd
  have h2 := (by decide : 2∣4).trans hd
  obtain ⟨p,hpS,hpd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp h2
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hpS)).mp hpd
  have ht : 2∈S := eq ▸ hpS
  rw [← Finset.mul_prod_erase S (fun p:ℕ => p) ht] at hd
  have rem := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    (show 2*2∣2*(∏p∈S.erase 2,p) from hd)
  obtain ⟨r,hr,hrd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp rem
  exact (Finset.ne_of_mem_erase hr)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp r (Finset.mem_of_mem_erase hr))).mp hrd).symm

/-- At a zero binary exponent the core contributes eight on the left,
whereas the distinct simple primes on the right can supply only one extra two. -/
theorem positive_of_test {a : ℕ} {S : Finset ℕ}
    (core_sum : (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q))
      = ((1+3^7)*(1+139^2) : ℕ))
    (hp : ∀p∈S,p.Prime)
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) : 0<a := by
  by_contra! ha
  have hz : a=0 := by omega
  simp only [hz,pow_zero,one_mul,core_sum] at E
  have hd := dvd_mul_of_dvd_left (by decide : 8 ∣ ((1+3^7)*(1+139^2) : ℕ)) (∏p∈S,(1+p))
  rw [E,Nat.mul_assoc] at hd
  have h4 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    (show 2*4∣2*((3^7*139^2)*(∏p∈S,p)) from hd)
  exact four_avoids_product hp ((by decide : Nat.Coprime 4 (3^7*139^2)).dvd_of_dvd_mul_left h4)

/-- An even binary exponent must be divisible by four: otherwise its seed
would resupply the forbidden prime 5. -/
theorem four_dvd_of_even {a : ℕ} {P : Finset ℕ} (ha : Even a)
    (hp : ∀q∈P,q.Prime) (h5 : 5∉P)
    (E : (2^a+1)*(∏ q∈P,ordCompl[2](q+1))=1565001*(∏ q∈P,q)) : 4∣a := by
  by_contra h4
  obtain ⟨j,eq⟩ : ∃ j,a=4*j+2 := ⟨a/4,by have := Nat.even_iff.mp ha; omega⟩
  have u := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j).mul_right (2^2)
  have rem : 2^a%5=4 := by
    rw [eq,pow_add,pow_mul]
    exact (show _=2^2%5 from by simpa only [Nat.ModEq,one_pow,one_mul] using u)
  have dvd : 5∣2^a+1 := by omega
  have on_rhs := dvd_mul_of_dvd_left dvd (∏q∈P,ordCompl[2](q+1))
  rw [E] at on_rhs
  have hh := (by decide : Nat.Coprime 5 1565001).dvd_of_dvd_mul_left on_rhs
  obtain ⟨r,hr,div⟩ := ((by decide : Nat.Prime 5).prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp hh
  exact h5 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp r hr)).mp div) ▸ hr)

/-- If a positive multiple of four has binary height below four, it has height two or three. -/
theorem low_height {a : ℕ} (ha : 0<a) (h4 : 4∣a) (hi : a.factorization 2<4) :
    a.factorization 2=2 ∨ a.factorization 2=3 := by
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp (show 2^2∣a from h4)
  omega

end FinalParity

namespace Core42255027Shape

/-- The two residual mixed even heights have separate exact-arithmetic
certificates. This Lean statement retains both heights. -/
theorem balance_shapes {a : ℕ} {S : Finset ℕ} (pos : 0<a)
    (hp : ∀q∈S,q.Prime∧q≠2) (outside : ∀q∈S,q∉({3,139}:Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏q∈S,(q+1))=2^(a+1)*(3^7*139^2)*(∏q∈S,q)) :
    (Odd a ∧ a.Prime) ∨ a.factorization 2=2 ∨ a.factorization 2=3 ∨
      (14≤a.factorization 2 ∧ a=2^(a.factorization 2)) := by
  have hps (q : ℕ) (H : q∈S) : q.Prime∧q≠2∧q≠3∧q≠139 := by
    have o := outside q H
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨(hp q H).1,(hp q H).2,o⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,_⟩ := Core3139Seed.residual pos hps E
  have pp (p : ℕ) (H : p∈P) : p.Prime∧p≠2 := ⟨(hr p H).1,(hr p H).2.1⟩
  have h5 : 5∉P := fun H => (hr 5 H).2.2.2.2 (by decide)
  have h23 : 23∉P := fun H => (hr 23 H).2.2.2.2 (by decide)
  rcases Nat.even_or_odd a with ev|od
  · by_cases hi : 4≤a.factorization 2
    · have pure := even_shape pos hi hp outside E
      exact Or.inr (Or.inr (Or.inr ⟨FermatLow.height_at_least_fourteen pure hi pp h5 h23 en,pure⟩))
    · have four := FinalParity.four_dvd_of_even ev (fun p H => (pp p H).1) h5 eo
      rcases FinalParity.low_height pos four (by omega) with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl ⟨od,Core42255027Prime.exponent od hp outside E⟩

/-- Possible binary exponents at the exact powerful odd core 3⁷·139². -/
theorem unitary_perfect_four_shapes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ)) :
    let a := n.factorization 2
    (Odd a ∧ a.Prime) ∨ a.factorization 2=2 ∨ a.factorization 2=3 ∨
      (14≤a.factorization 2 ∧ a=2^(a.factorization 2)) := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  have pos := FinalParity.positive_of_test Core42255027.core_sum_eq (fun p H => (hp p H).1) E
  obtain ⟨hpr,hout,eq⟩ := Core42255027.balance_of_test pos hp E
  exact balance_shapes pos hpr hout eq

end Core42255027Shape

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10

def H1 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    ((Odd a ∧ a.Prime) ∨ a.factorization 2=2 ∨ a.factorization 2=3 ∨ (14≤a.factorization 2 ∧ a=2^(a.factorization 2))) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

/-- Isolate the core 42,255,027 and restrict its odd and higher even exponents. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro fixedCore other c odd powerful
  by_cases hc : c=3^7*139^2
  · subst c
    apply fixedCore.subset
    intro a hw
    refine ⟨?_,hw⟩
    obtain ⟨low,S,_,_,hp,E⟩ := hw
    obtain ⟨hpr,hout,eq⟩ := Core42255027.balance_of_test (by omega : 0<a) hp E
    exact Core42255027Shape.balance_shapes (by omega) hpr hout eq
  · exact other c odd powerful hc

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10
