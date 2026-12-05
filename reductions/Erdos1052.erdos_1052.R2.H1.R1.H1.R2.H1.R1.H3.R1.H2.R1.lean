import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1

/-!
A necessary condition for the shared-prime case of Erdős problem 1052.
The main inequality counts the contributions of two distinct components of a
unitary perfect number to the multiplicity of the same odd prime. The final
theorem bounds the odd part of the number in terms of its Fermat index.
-/

-- Credit: @caprest

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1

/-- The odd part of the successor contains a different repeated odd prime. -/
def H1 : Prop := ∃ K : ℕ, ∀ n p q : ℕ,
  Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
  2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
  4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
  let a := n.factorization 2
  let s := a.factorization 2
  let e := n.factorization p
  let u := p ^ e
  let d := (u + 1) / 2
  12 < s → 1000000 < p → p.Prime → p ∣ Nat.fermatNumber s → q ∈ n.primeFactors.erase 2 →
  p ∣ 1 + q ^ n.factorization q → 2 + a.factorization p + (n.factorization q).factorization p ≤ e →
  u * d ∣ ordCompl[2] n →
  p ^ (1 + (n.factorization q).factorization p) * d ∣ ordCompl[2] n / (2 ^ a + 1) →
  (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ p ∧ r ∣ d ∧ r ^ 2 ∣ ordCompl[2] n) → s ≤ K

/-- The entire odd successor is squarefree and coprime to all other source factors. -/
def H2 : Prop := ∃ K : ℕ, ∀ n p q : ℕ,
  Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
  2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
  4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
  let a := n.factorization 2
  let s := a.factorization 2
  let e := n.factorization p
  let u := p ^ e
  let d := (u + 1) / 2
  let t := ∏ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r)
  12 < s → 1000000 < p → p.Prime → p ∣ Nat.fermatNumber s → q ∈ n.primeFactors.erase 2 →
  p ∣ 1 + q ^ n.factorization q → 2 + a.factorization p + (n.factorization q).factorization p ≤ e →
  u * d ∣ ordCompl[2] n →
  p ^ (1 + (n.factorization q).factorization p) * d ∣ ordCompl[2] n / (2 ^ a + 1) →
  1 < d → d * t = n → Squarefree d → d.Coprime t → s ≤ K


open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

/-- Lifting the exponent after stripping its `p`-part. This uses the argument
of `source_valuation_gt_exponent` from the Left to Solve reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R1`. -/
lemma shifted_power {p b e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (h : p ∣ 1 + b ^ e) : e.factorization p < (1 + b ^ e).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ : p ^ padicValNat p e ∣ e := pow_padicValNat_dvd
  have split : (b ^ m) ^ (p ^ padicValNat p e) = b ^ e := by
    rw [← pow_mul, Nat.mul_comm, ← hm]
  have base : p ∣ b ^ m + 1 := by
    have hmod := (ZMod.natCast_eq_zero_iff (1 + b ^ e) p).2 h
    rw [← split] at hmod
    push_cast at hmod
    rw [ZMod.pow_card_pow] at hmod
    apply (ZMod.natCast_eq_zero_iff _ p).1
    push_cast
    rwa [add_comm]
  have unit : ¬ p ∣ b ^ m := fun hd => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).2 base)
  have positive := (hp.dvd_iff_one_le_factorization (by omega : b ^ m + 1 ≠ 0)).1 base
  rw [Nat.factorization_def _ hp] at positive
  have lift := padicValNat.pow_add_pow hodd base unit (hodd.pow : Odd (p ^ padicValNat p e))
  rw [one_pow, split, padicValNat.prime_pow] at lift
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, add_comm 1]
  omega

/-- All odd-component contributions, plus the exact Fermat-seed contribution. -/
theorem valuation_identity {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (htwo : 2 ∈ n.primeFactors) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2)) :
    n.factorization p =
      (Nat.fermatNumber ((n.factorization 2).factorization 2)).factorization p +
      (n.factorization 2).factorization p +
      ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization p := by
  let a := n.factorization 2
  let F := Nat.fermatNumber (a.factorization 2)
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htwo)
  have oddp := (Nat.odd_fermatNumber _).of_dvd_nat hF
  have hp2 : p ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ oddp)
  have hpn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hf : 0 < F := Nat.lt_trans (by decide) (Nat.two_lt_fermatNumber _)
  have hab : F * ((2 ^ a + 1) / F) = 2 ^ a + 1 := Nat.mul_div_cancel' (fermat_dvd_seed ha)
  have hquot : (2 ^ a + 1) / F ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact (Nat.succ_ne_zero _) hab.symm
  have hqval : ((2 ^ a + 1) / F).factorization p = (ordCompl[2] a).factorization p :=
    quotient_factorization_of_dvd_fermat ha hp hF
  have seed : (1 + 2 ^ a).factorization p = F.factorization p + a.factorization p := by
    rw [add_comm, ← hab, Nat.factorization_mul hf.ne' hquot, Finsupp.add_apply,
      hqval, Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hnz (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hbalance : f 2 * (∏ q ∈ n.primeFactors.erase 2, f q) = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors f htwo).trans hprod
  have hval := congrArg (fun z : ℕ => z.factorization p) hbalance
  change (f 2 * (∏ q ∈ n.primeFactors.erase 2, f q)).factorization p = (2 * n).factorization p at hval
  rw [Nat.factorization_mul (hnz 2) (Finset.prod_ne_zero_iff.mpr fun q _ => hnz q),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hnpos.ne', Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpn2, zero_add,
    Nat.factorization_prod_apply (fun q _ => hnz q)] at hval
  change (1 + 2 ^ a).factorization p + _ = n.factorization p at hval
  rw [seed] at hval
  exact hval.symm

/-- A common odd prime is repeated, with an extra copy for every occurrence
of that prime in either source exponent. -/
theorem collision_budget {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h₂ : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hcross : p ∣ 1 + q ^ n.factorization q) :
    2 + (n.factorization 2).factorization p + (n.factorization q).factorization p ≤ n.factorization p := by
  have hfp := hp.factorization_pos_of_dvd (Nat.ne_of_gt (lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber _))) hF
  have hqp := shifted_power hp ((Nat.odd_fermatNumber _).of_dvd_nat hF) hcross
  have hsum := Finset.single_le_sum (f := fun i : ℕ => (1 + i ^ n.factorization i).factorization p)
    (fun _ _ => Nat.zero_le _) hq
  have hid := valuation_identity hn h₂ hp hF
  omega

/-- Lucas's congruence forces a large square whenever the witness prime is repeated. -/
theorem large_square {n p s : ℕ} (hs : 1 < s) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber s) (he : 2 ≤ n.factorization p) :
    (2 ^ (s + 2) + 1) ^ 2 ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at he
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt s p hs hp hF
  have hkpos : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    exact hp.ne_one hk
  have hsize : 2 ^ (s + 2) + 1 ≤ p := by
    rw [hk]
    simpa using Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ (s + 2)) hkpos) 1
  exact (Nat.pow_le_pow_left hsize 2).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((hp.pow_dvd_iff_le_factorization hn).2 he))

/-- The large square already occurs in the odd part of the unitary perfect number. -/
theorem odd_part_lower_bound {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h₂ : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hcross : p ∣ 1 + q ^ n.factorization q) (hs : 1 < (n.factorization 2).factorization 2) :
    (2 ^ ((n.factorization 2).factorization 2 + 2) + 1) ^ 2 ≤ ordCompl[2] n := by
  have he := collision_budget hn h₂ hq hp hF hcross
  have hodd := (Nat.odd_fermatNumber _).of_dvd_nat hF
  have hp2 : p ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ hodd)
  apply large_square hs hp hF
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
  omega

/-- Cancelling the whole component at `p` identifies its odd successor as a
divisor of the odd part, coprime to the original component. -/
theorem successor_factors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hs : 1 < (n.factorization 2).factorization 2)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (he : 2 ≤ n.factorization p) :
    let u := p ^ n.factorization p
    let d := (u + 1) / 2
    let t := ∏ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r)
    1 < d ∧ Odd d ∧ u.Coprime d ∧ d * t = n ∧ u * d ∣ ordCompl[2] n := by
  let e := n.factorization p
  let u := p ^ e
  let d := (u + 1) / 2
  let t := ∏ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r)
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt _ p hs hp hF
  have hmod : p ≡ 1 [MOD 4] := by
    rw [hk]
    change (_ * 2 ^ (_ + 2) + 1) % 4 = 1
    simp [pow_add, Nat.add_mod, Nat.mul_mod]
  have umod' : p ^ e ≡ 1 [MOD 4] := by simpa only [one_pow] using hmod.pow e
  have umod : u % 4 = 1 := umod'
  have upos : 2 < u := by
    have hp2 := hp.two_le
    have hpmod : p % 4 = 1 := hmod
    have ep : e ≠ 0 := by change n.factorization p ≠ 0; omega
    have hle : p ≤ u := Nat.le_self_pow ep p
    omega
  have dpos : 1 < d := by dsimp [d]; omega
  have dodd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have twice : 2 * d = 1 + u := by dsimp [d]; omega
  have ddvd : d ∣ u + 1 := ⟨2, by omega⟩
  have hcop : u.Coprime d := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)).coprime_dvd_right ddvd
  have hpN : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have balance : (1 + u) * t = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) hpN).trans hprod
  have cancel : d * t = n := by
    rw [← twice, Nat.mul_assoc] at balance
    omega
  have hdN : d ∣ n := ⟨t, cancel.symm⟩
  have huN : u ∣ n := Nat.ordProj_dvd n p
  have uodd : Odd u := ((Nat.odd_fermatNumber _).of_dvd_nat hF).pow
  exact ⟨dpos, dodd, hcop, cancel,
    Nat.dvd_ordCompl_of_dvd_not_dvd (hcop.mul_dvd_of_dvd_of_dvd huN hdN) (uodd.mul dodd).not_two_dvd_nat⟩

/-- A factor avoiding every repeated prime is squarefree and coprime to its cofactor. -/
theorem successor_cases {n d t : ℕ} (hsplit : d * t = n) :
    (∃ r : ℕ, r.Prime ∧ r ∣ d ∧ r ^ 2 ∣ n) ∨ (Squarefree d ∧ d.Coprime t) := by
  by_cases repeated : ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ r ^ 2 ∣ n
  · exact Or.inl repeated
  right
  have hdN : d ∣ n := ⟨t, hsplit.symm⟩
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hrr
    have hrD : r ∣ d := (dvd_mul_right r r).trans hrr
    exact repeated ⟨r, hr, hrD, by simpa [pow_two] using hrr.trans hdN⟩
  · apply Nat.coprime_of_dvd
    intro r hr hrd hrt
    exact repeated ⟨r, hr, hrd, by simpa [pow_two, hsplit] using Nat.mul_dvd_mul hrd hrt⟩

/-- A collision of index `s ≥ 2` forces a quartic lower bound for the odd part,
independently of how many other prime factors the perfect number has. -/
theorem quartic_bound {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (htwo : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hx : p ∣ 1 + q ^ n.factorization q) (hs : 1 < (n.factorization 2).factorization 2) :
    let x := (2 ^ ((n.factorization 2).factorization 2 + 2) + 1) ^ 2
    x * ((x + 1) / 2) ≤ ordCompl[2] n := by
  have hb := collision_budget hn htwo hq hp hF hx
  have he : 2 ≤ n.factorization p := by omega
  let u := p ^ n.factorization p
  let x := (2 ^ ((n.factorization 2).factorization 2 + 2) + 1) ^ 2
  have hxu : x ≤ u := by
    apply large_square hs hp hF
    simpa [u, hp.factorization_pow] using he
  have hd := (successor_factors hn hp hs hF he).2.2.2.2
  have lower : x * ((x + 1) / 2) ≤ u * ((u + 1) / 2) := Nat.mul_le_mul hxu (by omega)
  exact lower.trans (Nat.le_of_dvd (Nat.ordCompl_pos 2 hn.2.ne') hd)

/-- The odd successor and the odd source's contribution both survive removal
of the entire Fermat seed from the odd part. -/
theorem cofactor_divisibility {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (htwo : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hx : p ∣ 1 + q ^ n.factorization q) (hs : 1 < (n.factorization 2).factorization 2)
    (hseed : 2 ^ n.factorization 2 + 1 ∣ ordCompl[2] n) :
    let w := p ^ (1 + (n.factorization q).factorization p)
    let d := (p ^ n.factorization p + 1) / 2
    w * d ∣ ordCompl[2] n / (2 ^ n.factorization 2 + 1) := by
  let a := n.factorization 2
  let seed := 2 ^ a + 1
  let m := ordCompl[2] n
  let c := m / seed
  let u := p ^ n.factorization p
  let d := (u + 1) / 2
  let w := p ^ (1 + (n.factorization q).factorization p)
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  let P := ∏ r ∈ n.primeFactors.erase 2, f r
  have hodd := (Nat.odd_fermatNumber _).of_dvd_nat hF
  have hp2 : p ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ hodd)
  have b := collision_budget hn htwo hq hp hF hx
  have he : 2 ≤ n.factorization p := by omega
  obtain ⟨_, hdodd, hcop, _, _⟩ := successor_factors hn hp hs hF he
  have hpN : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hseedm : seed * c = m := Nat.mul_div_cancel' hseed
  have hmn : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  obtain ⟨hpos, balance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at balance
  have src : seed * P = 2 * n := by
    change (2 ^ a + 1) * P = _
    rw [add_comm]
    exact (Finset.mul_prod_erase n.primeFactors f htwo).trans balance
  have normalized : P = 2 ^ (a + 1) * c := by
    apply Nat.eq_of_mul_eq_mul_left (by dsimp [seed]; positivity : 0 < seed)
    calc
      seed * P = 2 * n := src
      _ = seed * (2 ^ (a + 1) * c) := by rw [← hmn, ← hseedm, pow_succ]; ac_rfl
  have hwq : w ∣ f q := by
    apply (hp.pow_dvd_iff_le_factorization (by dsimp [f]; omega)).2
    have hv := shifted_power hp hodd hx
    change 1 + (n.factorization q).factorization p ≤ (1 + q ^ n.factorization q).factorization p
    omega
  have horig : Odd u := hodd.pow
  have hdp : d ∣ f p := by
    refine ⟨2, ?_⟩
    change 1 + u = (u + 1) / 2 * 2
    have := Nat.odd_iff.mp horig
    omega
  have hwp : w ∣ P := hwq.trans (Finset.dvd_prod_of_mem f hq)
  have hdp' : d ∣ P := hdp.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hp2, hpN⟩))
  have cop : p.Coprime d := hcop.coprime_dvd_left (dvd_pow_self p (by omega : n.factorization p ≠ 0))
  have hwd := (cop.pow_left (1 + (n.factorization q).factorization p)).mul_dvd_of_dvd_of_dvd hwp hdp'
  rw [normalized] at hwd
  have oddwd : Odd (w * d) := (hodd.pow : Odd w).mul hdodd
  exact (oddwd.coprime_two_right.pow_right (a + 1)).dvd_of_dvd_mul_left hwd


set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem finite_divisors : ∀ i : Fin 12, ∀ j : Fin (1000000 / 2 ^ (i.val + 8) + 1),
    let p := j.val * 2 ^ (i.val + 8) + 1
    0 < j.val → p ∣ Nat.fermatNumber (i.val + 6) →
    (i.val = 0 ∧ p = 274177) ∨ (i.val = 5 ∧ (p = 319489 ∨ p = 974849)) ∨
      (i.val = 6 ∧ p = 114689) := by
  decide +kernel

/-- The large-index rows of the complete table of Fermat-number prime divisors up to a million. -/
theorem index_table {s p : ℕ} (hs : 6 ≤ s) (hp : p.Prime) (hB : p ≤ 1000000)
    (hF : p ∣ Nat.fermatNumber s) :
    (s = 6 ∧ p = 274177) ∨ (s = 11 ∧ (p = 319489 ∨ p = 974849)) ∨ (s = 12 ∧ p = 114689) := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt s p (by omega) hp hF
  have hkpos : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    exact hp.ne_one hk
  have hsize : 2 ^ (s + 2) ≤ k * 2 ^ (s + 2) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (s + 2)) hkpos
  have htop : s < 18 := by
    by_contra! h
    have bigger := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ s + 2)
    norm_num at bigger
    omega
  let i : Fin 12 := ⟨s - 6, by omega⟩
  have hi : i.val + 6 = s := by dsimp [i]; omega
  have hi' : i.val + 8 = s + 2 := by omega
  have hkbound : k ≤ 1000000 / 2 ^ (i.val + 8) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [hi']
    omega
  let j : Fin (1000000 / 2 ^ (i.val + 8) + 1) := ⟨k, by omega⟩
  have hrow := finite_divisors i j
  change 0 < k → k * 2 ^ (i.val + 8) + 1 ∣ Nat.fermatNumber (i.val + 6) → _ at hrow
  obtain h := hrow hkpos (by rwa [hi, hi', ← hk])
  change (_ ∧ k * 2 ^ (i.val + 8) + 1 = _) ∨ (_ ∧ (_ ∨ _)) ∨ (_ ∧ _) at h
  simp only [hi', ← hk, j] at h
  omega

theorem bounded_index {s p : ℕ} (hp : p.Prime) (hB : p ≤ 1000000) (hF : p ∣ Nat.fermatNumber s) :
    s ≤ 12 := by
  by_cases hs : 6 ≤ s
  · have h := index_table hs hp hB hF
    omega
  · omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem sharp_example : Nat.Prime 114689 ∧ 114689 ∣ Nat.fermatNumber 12 := by
  constructor
  · norm_num1
  · decide +kernel


/-- A uniform bound on the subclass with bounded repeated odd primes.
The hypothesis imposes no restriction on the sizes or the number of simple primes. -/
theorem bounded_repeated_support {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h₂ : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hx : p ∣ 1 + q ^ n.factorization q)
    (hsmall : ∀ r : ℕ, r.Prime → Odd r → r ^ 2 ∣ n → r ≤ 1000000) :
    (n.factorization 2).factorization 2 ≤ 12 := by
  have budget := collision_budget hn h₂ hq hp hF hx
  have square : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)
  exact bounded_index hp (hsmall p hp ((Nat.odd_fermatNumber _).of_dvd_nat hF) square) hF

/-- After removing both the power of two and the entire seed, a collision above
index twelve still leaves a cofactor exceeding `5 * 10^17`. -/
theorem large_index_cofactor {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h₂ : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) (hp : p.Prime)
    (hF : p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2))
    (hx : p ∣ 1 + q ^ n.factorization q) (hs : 12 < (n.factorization 2).factorization 2)
    (hseed : 2 ^ n.factorization 2 + 1 ∣ ordCompl[2] n) :
    500000000000000000 < ordCompl[2] n / (2 ^ n.factorization 2 + 1) := by
  have pbig : 1000000 < p := by
    by_contra! small
    exact (Nat.not_lt_of_ge (bounded_index hp small hF)) hs
  have b := collision_budget hn h₂ hq hp hF hx
  have he : 2 ≤ n.factorization p := by omega
  let u := p ^ n.factorization p
  let w := p ^ (1 + (n.factorization q).factorization p)
  have hu : 1000001 ^ 2 ≤ u := (Nat.pow_le_pow_left pbig 2).trans (Nat.pow_le_pow_right hp.pos he)
  have hw : 1000001 ≤ w := pbig.trans_le (Nat.le_self_pow (by omega : 1 + (n.factorization q).factorization p ≠ 0) p)
  have part := cofactor_divisibility hn h₂ hq hp hF hx (by omega) hseed
  have positive := Nat.div_pos (Nat.le_of_dvd (Nat.ordCompl_pos 2 hn.2.ne') hseed) (Nat.succ_pos _)
  calc
    500000000000000000 < 1000001 * ((1000001 ^ 2 + 1) / 2) := by decide
    _ ≤ w * ((u + 1) / 2) := Nat.mul_le_mul hw (by omega)
    _ ≤ _ := Nat.le_of_dvd positive part

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1.H2 := by
  rintro ⟨K₁, first⟩ ⟨K₂, second⟩
  refine ⟨max 12 (max K₁ K₂), ?_⟩
  intro n hn ha hseed
  dsimp only
  intro hfour hw
  let s := (n.factorization 2).factorization 2
  obtain ⟨p, hp, hF, q, hq, hcross⟩ := hw
  change p ∣ Nat.fermatNumber s at hF
  change s ≤ max 12 (max K₁ K₂)
  by_cases hs : 12 < s
  · have h₂ : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def _ Nat.prime_two]
      omega
    have hlarge : 1000000 < p := by
      by_contra! h
      have small := bounded_index hp h hF
      change s ≤ 12 at small
      omega
    have hbudget := collision_budget hn h₂ hq hp hF hcross
    have he : 2 ≤ n.factorization p := by omega
    obtain ⟨hdpos, hdodd, hcop, hcancel, hpart⟩ := successor_factors hn hp (by omega : 1 < s) hF he
    have hseed' : 2 ^ n.factorization 2 + 1 ∣ ordCompl[2] n := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using hseed
    have hcof := cofactor_divisibility hn h₂ hq hp hF hcross (by omega : 1 < s) hseed'
    rcases successor_cases hcancel with ⟨r, hr, hrd, hrr⟩ | ⟨hsq, hind⟩
    · have hrodd := hdodd.of_dvd_nat hrd
      have hr2 : r ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ hrodd)
      have hrp : r ≠ p := by
        intro heq
        have hu := dvd_pow_self p (by omega : n.factorization p ≠ 0)
        have hpd : p ∣ (p ^ n.factorization p + 1) / 2 := heq ▸ hrd
        apply hp.not_dvd_one
        simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hu hpd
      have hrrpart := Nat.dvd_ordCompl_of_dvd_not_dvd hrr (hrodd.pow : Odd (r ^ 2)).not_two_dvd_nat
      exact (first n p q hn ha hseed hfour hs hlarge hp hF hq hcross hbudget hpart hcof
        ⟨r, hr, hr2, hrp, hrd, hrrpart⟩).trans ((le_max_left K₁ K₂).trans (le_max_right 12 _))
    · exact (second n p q hn ha hseed hfour hs hlarge hp hF hq hcross hbudget hpart hcof hdpos hcancel hsq hind).trans
        ((le_max_right K₁ K₂).trans (le_max_right 12 _))
  · exact (Nat.le_of_not_gt hs).trans (le_max_left 12 _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
