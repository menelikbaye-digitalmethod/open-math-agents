import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2

/-!
# Counting the suppliers of 65537

If 65537 divides a component b^m+1, each factor of 65537 in m produces
a distinct repeated prime q that is 2 modulo 3 and 1 modulo 65537.
None of these primes can itself supply 65537. This bounds the part of the
valuation that depends on m. The remaining part is controlled by the
single base test b^65536 modulo 65537².

The fresh-prime argument goes back to @Rexarrior (0fe7f2da8) and is
available through @proxical's #51039 and @Katsurado's #67670.
The component-divisibility lemma is from @DPS0340. The order and
lifting-the-exponent lemmas are from Mathlib.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2 (erdos1052_fresh_layer_general)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1 (component_dvd lift_odd_dvd)

private theorem primeF : Nat.Prime 65537 := by norm_num

/-- A new divisor of x^65537+1 sees -x with exact order 65537. -/
private theorem new_factor_residue {x q : ℕ} (hq : q.Prime)
    (h : q ∣ x^65537 + 1) (hnew : ¬ q ∣ x + 1) : q % 65537 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 65537) := ⟨primeF⟩
  have hpow := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hpow
  have hneg : (-(x : ZMod q))^65537 = 1 := by
    rw [(by decide : Odd 65537).neg_pow]
    linear_combination -hpow
  have hne : -(x : ZMod q) ≠ 1 := by
    intro eq
    apply hnew
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -eq
  have ho := orderOf_eq_prime hneg hne
  have h0 : -(x : ZMod q) ≠ 0 := by
    intro eq
    simp [eq] at hneg
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  rw [ho] at hd
  have := hq.two_le
  omega

/-- Count only the new primes in the specified residue class. The seed need
not belong to T. -/
private theorem count_lifts {b m : ℕ} {T : Finset ℕ}
    (hb3 : b % 3 = 1 ∨ (b % 3 = 2 ∧ Even m))
    (hseed : 65537 ∣ b^m + 1)
    (hforce : ∀ q : ℕ, q.Prime → q % 3 = 2 → q % 65537 = 1 →
      q ∣ b^m + 1 → q ∈ T) : padicValNat 65537 m ≤ T.card := by
  classical
  let k := padicValNat 65537 m
  obtain ⟨u, hu⟩ : 65537^k ∣ m := pow_padicValNat_dvd
  let x (i : ℕ) := b^(u * 65537^i)
  have step (i : ℕ) : x (i+1) = (x i)^65537 := by
    dsimp only [x]
    rw [pow_succ, ← mul_assoc, pow_mul]
  have last : x k = b^m := by simp only [x, Nat.mul_comm u, ← hu]
  have divides (i j : ℕ) (hij : i ≤ j) : x i + 1 ∣ x j + 1 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    have eq : x (i+d) = (x i)^(65537^d) := by
      dsimp only [x]
      rw [pow_add, ← mul_assoc, pow_mul]
    rw [eq]
    simpa only [one_pow] using ((by decide : Odd 65537).pow (n := d)).nat_add_dvd_pow_add_pow (x i) 1
  let : Fact (Nat.Prime 65537) := ⟨primeF⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ 65537).mpr hseed
  push_cast at hzero
  rw [hu, Nat.mul_comm (65537^k) u, pow_mul, ZMod.pow_card_pow] at hzero
  have seed (i : ℕ) : 65537 ∣ x i + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ 65537).mp
    dsimp only [x]
    push_cast
    rwa [pow_mul, ZMod.pow_card_pow]
  have residue (i : ℕ) : x i % 3 = 1 := by
    change b^(u*65537^i) ≡ 1 [MOD 3]
    rcases hb3 with hb | ⟨hb, he⟩
    · simpa only [one_pow] using (show b ≡ 1 [MOD 3] from hb).pow (u*65537^i)
    · rw [hu, Nat.even_mul] at he
      have hEven := he.resolve_left (Nat.not_even_iff_odd.mpr ((by decide : Odd 65537).pow (n := k)))
      obtain ⟨j, hj⟩ := (hEven.mul_right (65537^i)).two_dvd
      rw [hj, pow_mul]
      have hb2 : b^2 ≡ 1 [MOD 3] := ((show b ≡ 2 [MOD 3] from hb).pow 2).trans (by decide)
      simpa only [one_pow] using hb2.pow j
  let U (i : ℕ) := T.filter (fun q => q ∣ x i + 1)
  have size (i : ℕ) (hi : i ≤ k) : i ≤ (U i).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨q, hq, _, hq3, hqnext, hqprev⟩ :=
        erdos1052_fresh_layer_general primeF (by decide) (by decide) (residue i) (seed i)
      have hqF := new_factor_residue hq hqnext hqprev
      rw [← step] at hqnext
      have hqend := hqnext.trans (divides (i+1) k hi)
      rw [last] at hqend
      have newmem : q ∈ U (i+1) := Finset.mem_filter.mpr ⟨hforce q hq hq3 hqF hqend, hqnext⟩
      have fresh : q ∉ U i := fun h => hqprev (Finset.mem_filter.mp h).2
      have sub : insert q (U i) ⊆ U (i+1) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact newmem
        · obtain ⟨hpT,hpd⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpT, hpd.trans (divides i (i+1) (by omega))⟩
      have bound := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem fresh] at bound
      exact (Nat.succ_le_succ (ih (by omega))).trans bound
  exact (size k le_rfl).trans (Finset.card_le_card (Finset.filter_subset _ _))

/-- The 65537-adic valuation of a contributing component is the sum of a
base-dependent Fermat valuation and the valuation of its exponent. -/
theorem supplier_valuation {b m : ℕ} (hb : 1 < b) (hm : 0 < m)
    (hcop : ¬ 65537 ∣ b) (hit : 65537 ∣ 1+b^m) :
    (1+b^m).factorization 65537 = (b^65536-1).factorization 65537 + padicValNat 65537 m := by
  let : Fact (Nat.Prime 65537) := ⟨primeF⟩
  have base_gt : 1 < b^65536 := one_lt_pow₀ hb (by decide)
  have hd : 65537 ∣ b^65536-1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card primeF (primeF.coprime_iff_not_dvd.mpr hcop).symm)
  have lte := padicValNat.pow_sub_pow (p := 65537) (x := b^65536) (y := 1)
    (by decide) base_gt hd (fun h => hcop (primeF.dvd_of_dvd_pow h)) hm.ne'
  rw [one_pow] at lte
  have gt := one_lt_pow₀ hb hm.ne'
  have sq : (b^m)^2-1 = (1+b^m)*(b^m-1) := by
    simpa only [one_pow, Nat.add_comm 1] using Nat.pow_two_sub_pow_two (b^m) 1
  have hd2 : 65537 ∣ (b^m)^2-1 := sq ▸ dvd_mul_of_dvd_left hit _
  have lte2 := padicValNat.pow_sub_pow (p := 65537) (x := (b^m)^2) (y := 1)
    (by decide) (one_lt_pow₀ gt (by decide)) hd2
    (fun h => hcop (primeF.dvd_of_dvd_pow (primeF.dvd_of_dvd_pow h))) (by decide : (32768 : ℕ) ≠ 0)
  have powers : ((b^m)^2)^32768 = (b^65536)^m := by
    rw [← pow_mul, show 2*32768 = 65536 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have no_minus : ¬ 65537 ∣ b^m-1 := by omega
  rw [one_pow, powers, lte, sq, padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd no_minus,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 65537 ∣ 32768), add_zero, add_zero] at lte2
  simpa only [Nat.factorization_def _ primeF] using lte2.symm

private theorem base_ordinary {b : ℕ} (hb : 1 < b)
    (hsq : ¬ 65537^2 ∣ b^65536-1) : (b^65536-1).factorization 65537 ≤ 1 := by
  have pos := one_lt_pow₀ hb (by decide : (65536 : ℕ) ≠ 0)
  have h := mt (primeF.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt pos)).2 hsq
  omega

private theorem ordinary_test {b : ℕ} (hb : 1 < b)
    (h : (b : ZMod (65537^2))^65536 ≠ 1) : ¬ 65537^2 ∣ b^65536-1 := by
  intro hd
  have z := (ZMod.natCast_eq_zero_iff _ (65537^2)).mpr hd
  rw [Nat.cast_sub (one_lt_pow₀ hb (by decide)).le, Nat.cast_pow, Nat.cast_one] at z
  exact h (sub_eq_zero.mp z)

set_option maxHeartbeats 800000 in
private theorem kernel_mem {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hq : q.Prime) (hqn : q ∣ n)
    (hq3 : q % 3 = 2) (hq2 : q ≠ 2) (hq5 : q ≠ 5) : q ∈ S := by
  have h3S : 3 ∉ S := fun h => by have := hmin _ h; omega
  have h5S : 5 ∉ S := fun h => by have := hmin _ h; omega
  by_contra hqS
  obtain ⟨K, K', P, hP, hK, _, _, hE, hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS h2
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK hE
  exact hq5 (unique 3 (by decide) (by decide) h3S q
    ((hmem q).mpr ⟨hq,hq2,hqn,hqS⟩) 5
    ((hmem 5).mpr ⟨by decide,by decide,h5,h5S⟩) (by omega) (by decide))

/-- Every lift is paid for by a prime that cannot contribute to the same
valuation. This also holds for the binary component. -/
theorem exponent_lift_bound {n b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hbn : b ∣ n)
    (hb3 : b % 3 = 1 ∨ (b % 3 = 2 ∧ Even (n.factorization b)))
    (hd : 65537 ∣ 1+b^n.factorization b) :
    padicValNat 65537 (n.factorization b) ≤
      (S.filter (fun q => q % 3 = 2 ∧ q % 65537 = 1)).card := by
  apply count_lifts hb3 (by simpa only [Nat.add_comm] using hd)
  intro q hq hq3 hqF dvd
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hqF
  have hq5 : q ≠ 5 := by rintro rfl; norm_num at hqF
  have hqn := component_dvd hn hb hbn hq hq2 dvd
  exact Finset.mem_filter.mpr ⟨kernel_mem hn h2 h5 hS hmin hq hqn hq3 hq2 hq5, hq3, hqF⟩

private theorem residue_blocks {q m : ℕ} (hq : q % 65537 = 1) : ¬ 65537 ∣ 1+q^m := by
  have hp := (show q ≡ 1 [MOD 65537] from hq).pow m
  rw [one_pow] at hp
  have hmod : 1+q^m ≡ 2 [MOD 65537] := hp.add_left 1
  exact fun hd => by
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    change (1+q^m) % 65537 = 2 at hmod
    omega

private theorem repeated_residue {p m : ℕ} (hp : p.Prime) (hmin : 128 ≤ p)
    (heven : p%3 = 2 → Even m) : p%3 = 1 ∨ (p%3 = 2 ∧ Even m) := by
  have nr : p%3 ≠ 0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero z)
    omega
  by_cases r : p%3 = 2
  · exact Or.inr ⟨r,heven r⟩
  · exact Or.inl (by omega)

private theorem sum_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization 65537) =
      n.factorization 65537 := by
  have h := congrArg (fun t : ℕ => t.factorization 65537)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 65537 =
    (2*n).factorization 65537 at h
  have nz (p : ℕ) (_ : p ∈ n.primeFactors) : 1+p^n.factorization p ≠ 0 := by omega
  rw [Nat.factorization_prod nz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 65537 ∣ 2), zero_add] at h
  exact h

/-- If all the contributing bases pass the ordinary test, the simple
suppliers count once each. The other suppliers use the complementary
part of the repeated-prime support. -/
theorem ordinary_supplier_bound {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hF : 65537 ∈ S)
    (hm : Even (n.factorization 2))
    (heven : ∀ p ∈ S, p % 3 = 2 → Even (n.factorization p))
    (hsimple : ∀ p ∈ n.primeFactors, ¬ p^2 ∣ n → ¬ 65537^2 ∣ p+1)
    (hrepeat : ∀ p ∈ S, p ≠ 14379237889 → 65537 ∣ 1+p^n.factorization p →
      ¬ 65537^2 ∣ p^65536-1) :
    let t := (S.filter (fun q => q % 3 = 2 ∧ q % 65537 = 1)).card
    let L := n.primeFactors.filter (fun p => ¬ p^2 ∣ n ∧ 65537 ∣ p+1)
    n.factorization 65537 ≤ L.card + (S.card-t)*(t+1) := by
  classical
  let T := S.filter (fun q => q % 3 = 2 ∧ q % 65537 = 1)
  let G := insert 2 (S.erase 65537 \ T)
  let L := n.primeFactors.filter (fun p => ¬ p^2 ∣ n ∧ 65537 ∣ p+1)
  let w (p : ℕ) := (1+p^n.factorization p).factorization 65537
  change n.factorization 65537 ≤ L.card + (S.card-T.card)*(T.card+1)
  have h2S : 2 ∉ S := fun h => ((hS _).mp h).2.1 rfl
  have sub : T ⊆ S.erase 65537 := by
    intro q hq
    obtain ⟨mem,_,res⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨by rintro rfl; norm_num at res,mem⟩
  have h2out : 2 ∉ S.erase 65537 \ T := fun h => h2S (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1)
  have cardG : G.card = S.card - T.card := by
    have hp := Finset.card_erase_add_one hF
    have ht := Finset.card_sdiff_add_card_eq_card sub
    dsimp only [G]
    rw [Finset.card_insert_of_notMem h2out]
    omega
  let C := n.primeFactors.filter (fun p => 65537 ∣ 1+p^n.factorization p)
  have whole : n.factorization 65537 = ∑ p ∈ C, w p := by
    rw [← sum_valuation hn]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpo
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hpo (Finset.mem_filter.mpr ⟨hp,hd⟩)
  have local_bound (p : ℕ) (hpC : p ∈ C) :
      w p ≤ (if p ∈ L then 1 else 0) + (if p ∈ G then T.card+1 else 0) := by
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hpC
    obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
    have mpos := pp.factorization_pos_of_dvd hn.2.ne' pn
    have notF : p ≠ 65537 := by
      rintro rfl
      have dp := dvd_pow_self 65537 mpos.ne'
      exact primeF.not_dvd_one ((Nat.dvd_add_iff_left dp).mpr hd)
    by_cases big : p = 2 ∨ p ∈ S
    · have gp : p ∈ G := by
        rcases big with rfl | ps
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_sdiff.mpr
          exact ⟨Finset.mem_erase.mpr ⟨notF,ps⟩,fun h => residue_blocks (Finset.mem_filter.mp h).2.2 hd⟩
      have res : p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p)) := by
        rcases big with rfl | ps
        · exact Or.inr ⟨by decide,hm⟩
        · exact repeated_residue pp (hmin p ps) (heven p ps)
      have bound : padicValNat 65537 (n.factorization p) ≤ T.card :=
        exponent_lift_bound hn h2 h5 hS hmin pp pn res hd
      have ordinary : ¬ 65537^2 ∣ p^65536-1 := by
        rcases big with rfl | ps
        · exact ordinary_test (by decide) (by reduce_mod_char <;> decide)
        · by_cases eq : p = 14379237889
          · subst p
            exact ordinary_test (by decide) (by reduce_mod_char <;> decide)
          · exact hrepeat p ps eq hd
      have cop : ¬ 65537 ∣ p := fun d => notF ((Nat.prime_dvd_prime_iff_eq primeF pp).mp d).symm
      have val := (supplier_valuation pp.one_lt mpos cop hd).le.trans
        (Nat.add_le_add (base_ordinary pp.one_lt ordinary) bound)
      change (1+p^n.factorization p).factorization 65537 ≤ _
      rw [if_pos gp]
      omega
    · obtain ⟨hne,notS⟩ := not_or.mp big
      have nsq : ¬ p^2 ∣ n := fun sq => notS ((hS p).mpr ⟨pp,hne,sq⟩)
      have m1 : n.factorization p = 1 := by
        have := mt (pp.pow_dvd_iff_le_factorization hn.2.ne').2 nsq
        omega
      rw [m1, pow_one, Nat.add_comm] at hd
      have mem : p ∈ L := Finset.mem_filter.mpr ⟨hp,nsq,hd⟩
      have bound := mt (primeF.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).2 (hsimple p hp nsq)
      change ¬ 2 ≤ (p+1).factorization 65537 at bound
      dsimp only [w]
      rw [m1,pow_one,Nat.add_comm 1,if_pos mem]
      omega
  have sums (V : Finset ℕ) (j : ℕ) :
      (∑ p ∈ C, if p ∈ V then j else 0) ≤ V.card*j := by
    rw [← Finset.sum_filter]
    simpa using Nat.mul_le_mul_right j (Finset.card_le_card
      (show C.filter (fun p => p ∈ V) ⊆ V from fun p hp => (Finset.mem_filter.mp hp).2))
  rw [whole]
  refine (Finset.sum_le_sum local_bound).trans ?_
  rw [Finset.sum_add_distrib, ← cardG]
  simpa using Nat.add_le_add (sums L 1) (sums G (T.card+1))

private theorem exceptional_simple_form {p n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ b, b ∈ S ↔ b.Prime ∧ b ≠ 2 ∧ b^2 ∣ n)
    (hmin : ∀ b ∈ S, 128 ≤ b) (hp : p ∈ n.primeFactors)
    (hns : ¬ p^2 ∣ n) (hd : 65537^2 ∣ p+1) :
    ∃ k : ℕ, 0 < k ∧ p+1 = (6*k+2)*65537^2 := by
  have large := Nat.le_of_dvd (Nat.succ_pos p) hd
  norm_num at large
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
  have h2p : p ≠ 2 := by omega
  have h3p : p ≠ 3 := by omega
  have h5p : p ≠ 5 := by omega
  have hodd := pp.eq_two_or_odd.resolve_left h2p
  have h3 : p % 3 ≠ 0 := by
    intro h
    exact h3p ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hnot : p % 3 ≠ 2 := fun h =>
    hns ((hS _).mp (kernel_mem hn h2 h5 hS hmin pp pn h h2p h5p)).2.2
  have hp3 : p % 3 = 1 := by clear * - h3 hnot; omega
  obtain ⟨c,hc⟩ := hd
  have rc (m : ℕ) : (p%m + 1%m)%m = ((65537^2)%m * (c%m))%m := by
    rw [← Nat.add_mod, ← Nat.mul_mod, hc]
  have c2 := rc 2
  have c3 := rc 3
  rw [hodd] at c2
  rw [hp3] at c3
  norm_num at c2 c3
  have hc6 : c % 6 = 2 := by clear * - c2 c3; omega
  have eqc : c = 6*(c/6)+2 := by clear * - hc6; omega
  have hp0 : p ≠ 8590196737 := by
    rintro rfl
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 401 ∣ 8590196737) (by decide) (by decide)) pp
  refine ⟨c / 6, ?_, hc.trans (by nth_rw 1 [eqc]; exact Nat.mul_comm _ _)⟩
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero] at eqc
  rw [eqc] at hc
  norm_num at hc
  clear * - hc hp0
  omega

/-- The single factor at 65537 in the thinness inequality bounds the size
of the repeated-prime support. This estimate also appears in #67670. -/
private theorem support_cap {S : Finset ℕ} (hF : 65537 ∈ S)
    (hh : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    S.card ≤ 121 := by
  let w (z : ℕ) := ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have den {z : ℕ} (hz : z ∈ S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have : (S.card:ℚ)+3 ≤ z := by exact_mod_cast (hh z hz).2
    linarith
  have ge {z : ℕ} (hz : z ∈ S) : 1 ≤ w z := by
    apply (le_div_iff₀ (den hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have rest : 1 ≤ ∏ z ∈ S.erase 65537, w z :=
    Finset.one_le_prod (fun _ hz => ge (Finset.mem_of_mem_erase hz))
  change (∏ z ∈ S, w z) ≤ _ at hprod
  rw [← Finset.mul_prod_erase _ _ hF] at hprod
  have bound := (div_le_iff₀ (den hF)).mp
    ((le_mul_of_one_le_right (by linarith [ge hF] : 0 ≤ w 65537) rest).trans hprod)
  norm_num at bound
  by_contra! hc
  have : (122:ℚ) ≤ S.card := by exact_mod_cast hc
  linarith

private theorem cap_product {k t : ℕ} (hk : k ≤ 121) (ht : t ≤ k) :
    (k-t)*(t+1) ≤ 3721 := by
  refine (Nat.mul_le_mul_right (t+1) (Nat.sub_le_sub_right hk t)).trans ?_
  have h := ht.trans hk
  zify [h]
  nlinarith [sq_nonneg ((t:ℤ)-60)]

/-- Ordinary contributing bases. The simple count must cover the remaining valuation. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 65537
    let u := ∑ p ∈ ((n.primeFactors.erase 2).erase 65537).erase 14379237889, (1+p^n.factorization p).factorization 65537
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    ∀ S : Finset ℕ, let t := (S.filter (fun q => q%3=2 ∧ q%65537=1)).card
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, z=65537 ∨ 40422 ≤ z) →
    8191 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 ∨ (¬ q^2 ∣ n ∧ q < 41348) →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    ¬ (126943 ∣ n ∧ ¬ 126943^2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071^2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383^2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111^2 ∣ n) →
    a%32=16 → 65537 ∈ S → (∀ d ∈ ({3,7,17,31,41,43,73,83,109} : Finset ℕ), ¬ d ∣ a) →
    e%256=128 → (∀ d ∈ ({7,13,41} : Finset ℕ), ¬ d ∣ e) →
    14379237889 ∈ S → 16 ∣ n.factorization 14379237889 →
    padicValNat 65537 a ≤ min 119 t → e ≤ 120+2*u →
    (∀ p ∈ n.primeFactors, ¬ p^2 ∣ n → ¬ 65537^2 ∣ p+1) →
    (∀ p ∈ S, p ≠ 14379237889 → 65537 ∣ 1+p^n.factorization p → ¬ 65537^2 ∣ p^65536-1) →
    S.card ≤ 121 →
    e ≤ (n.primeFactors.filter (fun p => ¬ p^2 ∣ n ∧ 65537 ∣ p+1)).card +
      min 3721 ((S.card-t)*(t+1)) → a ≤ A

/-- An exceptional simple prime satisfies a congruence with a positive cofactor parameter. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 65537
    let u := ∑ p ∈ ((n.primeFactors.erase 2).erase 65537).erase 14379237889, (1+p^n.factorization p).factorization 65537
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    ∀ S : Finset ℕ, let t := (S.filter (fun q => q%3=2 ∧ q%65537=1)).card
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, z=65537 ∨ 40422 ≤ z) →
    8191 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 ∨ (¬ q^2 ∣ n ∧ q < 41348) →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    ¬ (126943 ∣ n ∧ ¬ 126943^2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071^2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383^2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111^2 ∣ n) →
    a%32=16 → 65537 ∈ S → (∀ d ∈ ({3,7,17,31,41,43,73,83,109} : Finset ℕ), ¬ d ∣ a) →
    e%256=128 → (∀ d ∈ ({7,13,41} : Finset ℕ), ¬ d ∣ e) →
    14379237889 ∈ S → 16 ∣ n.factorization 14379237889 →
    padicValNat 65537 a ≤ min 119 t → e ≤ 120+2*u →
    (∃ p ∈ n.primeFactors, ¬ p^2 ∣ n ∧ ∃ k : ℕ, 0 < k ∧ p+1 = (6*k+2)*65537^2) → a ≤ A

/-- An exceptional repeated base hits modulo 65537 squared already at the fixed exponent. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 65537
    let u := ∑ p ∈ ((n.primeFactors.erase 2).erase 65537).erase 14379237889, (1+p^n.factorization p).factorization 65537
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    ∀ S : Finset ℕ, let t := (S.filter (fun q => q%3=2 ∧ q%65537=1)).card
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, z=65537 ∨ 40422 ≤ z) →
    8191 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 ∨ (¬ q^2 ∣ n ∧ q < 41348) →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    ¬ (126943 ∣ n ∧ ¬ 126943^2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071^2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383^2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111^2 ∣ n) →
    a%32=16 → 65537 ∈ S → (∀ d ∈ ({3,7,17,31,41,43,73,83,109} : Finset ℕ), ¬ d ∣ a) →
    e%256=128 → (∀ d ∈ ({7,13,41} : Finset ℕ), ¬ d ∣ e) →
    14379237889 ∈ S → 16 ∣ n.factorization 14379237889 →
    padicValNat 65537 a ≤ min 119 t → e ≤ 120+2*u →
    (∀ p ∈ n.primeFactors, ¬ p^2 ∣ n → ¬ 65537^2 ∣ p+1) →
    (∃ p ∈ S, p ≠ 65537 ∧ p ≠ 14379237889 ∧ 65537^2 ∣ p^65536-1 ∧
      65537^2 ∣ 1+p^n.factorization p ∧ padicValNat 65537 (n.factorization p) ≤ t) → a ≤ A

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n
  dsimp only
  intro hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80
    hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf h119 hbudget
  let a := padicValNat 2 n
  let T := S.filter (fun q => q%3=2 ∧ q%65537=1)
  have small (q : ℕ) (hq : q.Prime) (hqn : q ∣ n)
      (h : q < 40422 ∨ (¬ q^2 ∣ n ∧ q < 41348)) :
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with lt | ⟨sq,lt⟩
    · exact hall q hq hqn lt
    · exact hsimple q hq hqn sq lt
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 80).trans h80)
  have hmin (p : ℕ) (hp : p ∈ S) := (hadm p hp).1
  have even2 : Even (n.factorization 2) := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have evenS := (hsup S (fun _ h => h)
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hthin).2
  have binary : 65537 ∣ 1+2^n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two,Nat.add_comm]
    exact lift_odd_dvd (d := 16) hm (by decide)
  have ba := exponent_lift_bound hn h2 h5 hS hmin Nat.prime_two h2 (Or.inr ⟨by decide,even2⟩) binary
  rw [Nat.factorization_def n Nat.prime_two] at ba
  have sharpen : padicValNat 65537 a ≤ min 119 T.card := le_min h119 ba
  by_cases sx : ∃ p ∈ n.primeFactors, ¬ p^2 ∣ n ∧ 65537^2 ∣ p+1
  · obtain ⟨p,hp,nsq,hit⟩ := sx
    have form := exceptional_simple_form hn h2 h5 hS hmin hp nsq hit
    exact (hB n hn hns S hS hadm hthin h3 h5 h7 h19 hsup h31 h223 h607 h3967 h80 hY hge
      h8191 h19423 small hfour hm hF hma he hde hQ hf sharpen hbudget ⟨p,hp,nsq,form⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have so (p : ℕ) (hp : p ∈ n.primeFactors) (nsq : ¬ p^2 ∣ n) : ¬ 65537^2 ∣ p+1 :=
    fun hit => sx ⟨p,hp,nsq,hit⟩
  by_cases rx : ∃ p ∈ S, p ≠ 14379237889 ∧ 65537 ∣ 1+p^n.factorization p ∧ 65537^2 ∣ p^65536-1
  · obtain ⟨p,ps,pQ,hit,sq⟩ := rx
    obtain ⟨pp,_,p2n⟩ := (hS p).mp ps
    have pn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans p2n
    have pos := pp.factorization_pos_of_dvd hn.2.ne' pn
    have cop : ¬ 65537 ∣ p := by
      intro h
      have dp := h.trans (dvd_pow_self p pos.ne')
      exact primeF.not_dvd_one ((Nat.dvd_add_iff_left dp).mpr hit)
    have notF : p ≠ 65537 := fun eq => cop (eq ▸ dvd_refl _)
    have eq := supplier_valuation pp.one_lt pos cop hit
    have gt := one_lt_pow₀ pp.one_lt (by decide : (65536:ℕ) ≠ 0)
    have two := (primeF.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt gt)).mp sq
    have hit2 : 65537^2 ∣ 1+p^n.factorization p := by
      apply (primeF.pow_dvd_iff_le_factorization
        ((Nat.add_comm 1 (p^n.factorization p)).trans_ne (Nat.succ_ne_zero _))).mpr
      rw [eq]
      exact Nat.le_add_right_of_le two
    have res := repeated_residue pp (hmin p ps) (evenS p ps)
    have cap := exponent_lift_bound hn h2 h5 hS hmin pp pn res hit
    exact (hC n hn hns S hS hadm hthin h3 h5 h7 h19 hsup h31 h223 h607 h3967 h80 hY hge
      h8191 h19423 small hfour hm hF hma he hde hQ hf sharpen hbudget so
      ⟨p,ps,notF,pQ,sq,hit2,cap⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ro (p : ℕ) (ps : p ∈ S) (pQ : p ≠ 14379237889) (hit : 65537 ∣ 1+p^n.factorization p) :
      ¬ 65537^2 ∣ p^65536-1 := fun sq => rx ⟨p,ps,pQ,hit,sq⟩
  have bound := ordinary_supplier_bound hn h2 h5 hS hmin hF even2 evenS so ro
  have s121 := support_cap hF hadm hthin
  have prod := cap_product s121 (Finset.card_le_card (Finset.filter_subset _ S) :
    T.card ≤ S.card)
  let L := n.primeFactors.filter (fun p => ¬ p^2 ∣ n ∧ 65537 ∣ p+1)
  have finalBound : n.factorization 65537 ≤ L.card + min 3721 ((S.card-T.card)*(T.card+1)) := by
    rw [min_eq_right prod]
    exact bound
  exact (hA n hn hns S hS hadm hthin h3 h5 h7 h19 hsup h31 h223 h607 h3967 h80 hY hge
    h8191 h19423 small hfour hm hF hma he hde hQ hf sharpen hbudget so ro s121 finalBound).trans
    (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1
