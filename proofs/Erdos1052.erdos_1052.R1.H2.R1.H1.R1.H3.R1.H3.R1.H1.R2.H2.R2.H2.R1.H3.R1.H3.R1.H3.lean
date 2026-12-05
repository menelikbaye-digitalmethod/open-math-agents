import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

/-! The endpoint with two repeated odd primes and the ordinary supplier forest. -/

namespace OMA.Endpoint41761

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance master_gen one_add_le_B B_anti exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_two_mul_of_src two_src le_fact_of_sq fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1
  (exponent_coprime primitive_seeds odd_prime_factor)

private abbrev ordinary (n z : ℕ) : Finset ℕ :=
  (((n.primeFactors.erase 2).erase 17).erase z)

private abbrev factor (n r : ℕ) : ℕ := r ^ n.factorization r + 1

private structure Data (n z q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  binary : padicValNat 2 n % 8 = 4
  binary_large : 1 < padicValNat 2 n / 4
  cores : ∀ p, p ∈ ({17,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n
  z_ne : z ≠ 17
  q_mem : q ∈ n.primeFactors
  q_class : q % 9 = 5
  q_one : n.factorization q = 1
  unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q
  phase17 : padicValNat 2 (n.factorization 17) = 2

private theorem memOrd {n z p : ℕ} :
    p ∈ ordinary n z ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≠ z := by
  simp only [ordinary, mem_erase]
  tauto

private theorem Data.core_mem {n z q p : ℕ} (h : Data n z q)
    (hp : p ∈ ({17,z} : Finset ℕ)) : p ∈ n.primeFactors := by
  obtain ⟨pr, _, sq⟩ := (h.cores p).mp hp
  exact Nat.mem_primeFactors.mpr
    ⟨pr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, h.perfect.2.ne'⟩

private theorem Data.mem17 {n z q : ℕ} (h : Data n z q) : 17 ∈ n.primeFactors :=
  h.core_mem (mem_insert_self _ _)

private theorem Data.memz {n z q : ℕ} (h : Data n z q) : z ∈ n.primeFactors :=
  h.core_mem (mem_insert_of_mem (mem_singleton_self _))

private theorem Data.mem2 {n z q : ℕ} (h : Data n z q) : 2 ∈ n.primeFactors := by
  have ha := h.binary
  have f := Nat.factorization_def n Nat.prime_two
  have hd : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, h.perfect.2.ne'⟩

private theorem Data.simple {n z q p : ℕ} (h : Data n z q) (hp : p ∈ ordinary n z) :
    n.factorization p = 1 := by
  obtain ⟨hm, h2, h17, hz⟩ := memOrd.mp hp
  have pos := fact_pos hm
  by_contra hn
  have pp := Nat.prime_of_mem_primeFactors hm
  have div := (pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr (show 2 ≤ n.factorization p by omega)
  have hc := (h.cores p).mpr ⟨pp,h2,div⟩
  simp [h17,hz] at hc

private theorem Data.qOrd {n z q : ℕ} (h : Data n z q) : q ∈ ordinary n z := by
  refine memOrd.mpr ⟨h.q_mem, ?_, ?_, ?_⟩
  · have := h.q_class
    omega
  · have := h.q_class
    omega
  · intro eq
    have sq := (h.cores z).mp (mem_insert_of_mem (mem_singleton_self _))
    have le := (sq.1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq.2.2
    have fo := h.q_one
    rw [eq] at fo
    omega

private theorem Data.threeOrExceptional {n z q p : ℕ} (h : Data n z q)
    (hp : p ∈ ordinary n z) : p % 3 = 1 ∨ p = 3 ∨ p = q := by
  have hm := (memOrd.mp hp).1
  have pp := Nat.prime_of_mem_primeFactors hm
  rcases eq_or_ne (p % 3) 1 with h1 | h1
  · exact Or.inl h1
  rcases eq_or_ne (p % 3) 0 with h0 | h0
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm)
  · exact Or.inr (Or.inr (h.unique p hm (by omega) (by simp [h.simple hp])))

private theorem Data.incoming {n z q r p : ℕ} (h : Data n z q) (hr : r ∈ n.primeFactors)
    (pp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ factor n r) : p ∈ n.primeFactors := by
  have div := dvd_two_mul_of_src h.perfect hr (by simpa only [factor, add_comm 1] using hd)
  exact Nat.mem_primeFactors.mpr
    ⟨pp, (cop2 pp p2).dvd_of_dvd_mul_left div, h.perfect.2.ne'⟩

private theorem Data.noSquare {n z q p r : ℕ} (h : Data n z q)
    (hp : p ∈ ordinary n z) (hr : r ∈ n.primeFactors) : ¬ p ^ 2 ∣ factor n r := by
  intro hd
  have hm := memOrd.mp hp
  have div := dvd_two_mul_of_src h.perfect hr (by simpa only [factor, add_comm 1] using hd)
  have le := le_fact_of_sq h.perfect.2.ne' (Nat.prime_of_mem_primeFactors hm.1) hm.2.1
    (by simpa only [pow_two] using div)
  simp [h.simple hp] at le

private theorem Data.sameSource {n z q p r s : ℕ} (h : Data n z q)
    (hp : p ∈ ordinary n z) (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (hpr : p ∣ factor n r) (hps : p ∣ factor n s) : r = s := by
  by_contra hne
  have div := two_src h.perfect hr hs hne
    (by simpa only [factor, add_comm 1] using hpr)
    (by simpa only [factor, add_comm 1] using hps)
  have hm := memOrd.mp hp
  have le := le_fact_of_sq h.perfect.2.ne' (Nat.prime_of_mem_primeFactors hm.1) hm.2.1 div
  simp [h.simple hp] at le

private theorem Data.someSource {n z q p : ℕ} (h : Data n z q) (hp : p ∈ n.primeFactors) :
    ∃ r ∈ n.primeFactors, p ∣ factor n r := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have div : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h.perfect]
    exact (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left _ _)
  simpa only [factor, add_comm 1] using (Prime.dvd_finsetProd_iff pp.prime _).mp div

private theorem Data.shiftOrd {n z q p r : ℕ} (h : Data n z q)
    (hr : r ∈ ordinary n z) (hp : p.Prime) (hn2 : p ≠ 2) (hn17 : p ≠ 17) (hnz : p ≠ z)
    (hd : p ∣ r + 1) : p ∈ ordinary n z := by
  have div : p ∣ factor n r := by simpa [factor, h.simple hr] using hd
  exact memOrd.mpr ⟨h.incoming (memOrd.mp hr).1 hp hn2 div, hn2, hn17, hnz⟩

private theorem oddPart {e : ℕ} (he : e ≠ 0) :
    let t := padicValNat 2 e
    let u := e / 2 ^ t
    Odd u ∧ 2 ^ t * u = e := by
  dsimp only
  rw [← Nat.factorization_def e Nat.prime_two]
  have hd := Nat.not_dvd_ordCompl Nat.prime_two he
  exact ⟨Nat.odd_iff.mpr (by omega), Nat.ordProj_mul_ordCompl_eq_self e 2⟩

-- adapted from `dyadic_divisor` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H3.R1.H1.lean.
private theorem dyadicFactor {b e : ℕ} (he : e ≠ 0) :
    b ^ (2 ^ padicValNat 2 e) + 1 ∣ b ^ e + 1 := by
  obtain ⟨ho, heq⟩ := oddPart he
  have h := ho.nat_add_dvd_pow_add_pow (b ^ (2 ^ padicValNat 2 e)) 1
  rwa [one_pow, ← pow_mul, heq] at h

private theorem Data.first17 {n z q : ℕ} (h : Data n z q) : 41761 ∣ factor n 17 := by
  have d := dyadicFactor (b := 17) (Nat.ne_of_gt (fact_pos h.mem17))
  rw [h.phase17] at d
  exact (by decide +kernel : 41761 ∣ 17 ^ (2 ^ 2) + 1).trans d

private theorem four_dvd_of_phase {e : ℕ} (h : 2 ≤ padicValNat 2 e) : 4 ∣ e :=
  (show 2 ^ 2 ∣ 2 ^ padicValNat 2 e from pow_dvd_pow 2 h).trans pow_padicValNat_dvd

private theorem Data.phase17_four {n z q : ℕ} (h : Data n z q) :
    4 ∣ n.factorization 17 := four_dvd_of_phase (by rw [h.phase17])

private theorem order_dyadic {b t p : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (hd : p ∣ b ^ (2 ^ t) + 1) : orderOf (b : ZMod p) = 2 ^ (t + 1) := by
  let : Fact p.Prime := ⟨pp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have eq : (b : ZMod p) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hz
  have one : (b : ZMod p) ^ (2 ^ t) ≠ 1 := by
    rw [eq]
    intro bad
    have hzero : (2 : ZMod p) = 0 := by linear_combination -bad
    have htwo := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hzero)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp htwo)
  have top : (b : ZMod p) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, eq]
    norm_num
  exact orderOf_eq_prime_pow one top

private theorem order_dvd {b e p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ b ^ e + 1) :
    orderOf (b : ZMod p) ∣ p - 1 := by
  let : Fact p.Prime := ⟨pp⟩
  have hb : (b : ZMod p) ≠ 0 := by
    intro hz
    have hp := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hp
    cases e with
    | zero =>
      have hdiv : p ∣ 2 := by simpa using hd
      exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hdiv)
    | succ e => simp [hz] at hp
  exact ZMod.orderOf_dvd_card_sub_one hb

private theorem eight_dvd {b e p : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (he : 4 ∣ e) (hd : p ∣ b ^ e + 1) : 8 ∣ p - 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [Nat.mul_comm 4 k, pow_mul] at hd
  have ord : orderOf ((b ^ k : ℕ) : ZMod p) = 8 := order_dyadic (t := 2) pp p2 hd
  exact ord ▸ order_dvd pp p2 hd

private theorem Data.primeOrd {n z q p : ℕ} (_ : Data n z q) (hp : p ∈ ordinary n z) :
    p.Prime ∧ p ≠ 2 :=
  ⟨Nat.prime_of_mem_primeFactors (memOrd.mp hp).1, (memOrd.mp hp).2.1⟩

private theorem Data.parents {n z q c : ℕ} (h : Data n z q)
    (hc : c ∈ ordinary n z) (hnone : ∀ r ∈ ordinary n z, ¬ c ∣ r + 1) :
    c ∣ factor n 2 ∨ c ∣ factor n 17 ∨ c ∣ factor n z := by
  obtain ⟨r,hr,hd⟩ := h.someSource (memOrd.mp hc).1
  by_cases h2 : r = 2
  · exact Or.inl (h2 ▸ hd)
  by_cases h17 : r = 17
  · exact Or.inr (Or.inl (h17 ▸ hd))
  by_cases hz : r = z
  · exact Or.inr (Or.inr (hz ▸ hd))
  have hm := memOrd.mpr ⟨hr,h2,h17,hz⟩
  exact (hnone r hm (by simpa [factor, h.simple hm] using hd)).elim

private theorem Data.leGrowth {n z q c r : ℕ} (h : Data n z q)
    (hc : c ∈ ordinary n z) (hr : r ∈ ordinary n z) (hd : c ∣ r + 1) :
    2 * c ≤ r + 1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (h.primeOrd hc).1 (h.primeOrd hc).2 (h.primeOrd hr).1 (h.primeOrd hr).2 hd

private theorem Data.parent_class {n z q c r : ℕ} (h : Data n z q)
    (hc : c ∈ ordinary n z) (hr : r ∈ ordinary n z) (hc5 : 5 ≤ c) (hd : c ∣ r + 1)
    (hexcl : r ≠ q) : r % 6 = 1 := by
  have growth := h.leGrowth hc hr hd
  have ro := Nat.odd_iff.mp ((h.primeOrd hr).1.odd_of_ne_two (h.primeOrd hr).2)
  rcases h.threeOrExceptional hr with h1 | e | e <;> omega

private theorem pow_mod_eq_one {b m k : ℕ} (hm : 1 < m) (h : b ^ k % m = 1) {e : ℕ} (he : k ∣ e) :
    b ^ e % m = 1 := by
  obtain ⟨j, rfl⟩ := he
  rw [pow_mul, Nat.pow_mod, h, one_pow, Nat.mod_eq_of_lt hm]

private theorem not_five {b e : ℕ} (hb : b ^ 4 % 5 = 1) (he : 4 ∣ e) :
    ¬ 5 ∣ b ^ e + 1 := by
  intro hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, pow_mod_eq_one (by decide) hb he] at hm
  omega

private theorem forest {n : ℕ} (h : Data n 41761 5) (h4 : 4 ∣ n.factorization 41761) :
    (∀ c ∈ ordinary n 41761, c % 8 ≠ 1 →
      ∃ r ∈ ordinary n 41761, c ∣ r + 1 ∧ 2*c ≤ r+1 ∧ (5≤c → r%6=1) ∧
        ∀ v ∈ ordinary n 41761, c ∣ v+1 → v=r) ∧
    (∀ c ∈ ordinary n 41761, ∃ w ∈ ordinary n 41761, w%24=1 ∧
      (∀ v ∈ ordinary n 41761, ¬w∣v+1) ∧
      (w∣factor n 2 ∨ w∣factor n 17 ∨ w∣factor n 41761) ∧
      Relation.ReflTransGen (fun i j : ℕ => j ∈ ordinary n 41761 ∧ i<j ∧ i∣j+1) c w) := by
  have h2 : 4 ∣ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    have := h.binary
    omega
  have root {c : ℕ} (hc : c ∈ ordinary n 41761)
      (seed : c ∣ factor n 2 ∨ c ∣ factor n 17 ∨ c ∣ factor n 41761) : c % 24 = 1 := by
    obtain ⟨pp,p2⟩ := h.primeOrd hc
    have dv8 : 8 ∣ c - 1 := by
      rcases seed with hb | h17 | hz
      · exact eight_dvd pp p2 h2 hb
      · exact eight_dvd pp p2 h.phase17_four h17
      · exact eight_dvd pp p2 h4 hz
    have ppos := pp.pos
    have m8 : c % 8 = 1 := by omega
    rcases h.threeOrExceptional hc with h1 | e | e <;> omega
  constructor
  · intro c hc bad
    have ex : ∃ r ∈ ordinary n 41761, c ∣ r + 1 := by
      by_contra! hn
      have := root hc (h.parents hc hn)
      omega
    obtain ⟨r,hr,hd⟩ := ex
    have growth := h.leGrowth hc hr hd
    refine ⟨r,hr,hd,growth,fun hc5 => h.parent_class hc hr hc5 hd (by omega),?_⟩
    intro v hv hcv
    exact h.sameSource hc (memOrd.mp hv).1 (memOrd.mp hr).1
      (by simpa [factor, h.simple hv] using hcv) (by simpa [factor, h.simple hr] using hd)
  · intro c
    induction c using (measure (fun c : ℕ => n - c)).wf.induction with
    | h c ih =>
      intro hc
      by_cases hex : ∃ r ∈ ordinary n 41761, c ∣ r + 1
      · obtain ⟨r,hr,hd⟩ := hex
        have hc2 := (h.primeOrd hc).1.two_le
        have growth := h.leGrowth hc hr hd
        have hrdvd := Nat.dvd_of_mem_primeFactors (memOrd.mp hr).1
        have hrle := Nat.le_of_dvd h.perfect.2 hrdvd
        have lt : c < r := by omega
        obtain ⟨w,hw,h24,hn,hs,hpath⟩ := ih r (show n-r < n-c by omega) hr
        exact ⟨w,hw,h24,hn,hs,Relation.ReflTransGen.head ⟨hr,lt,hd⟩ hpath⟩
      · push Not at hex
        have seed := h.parents hc hex
        exact ⟨c,hc,root hc seed,hex,seed,Relation.ReflTransGen.refl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem Data.balance {n z q : ℕ} (h : Data n z q) :
    (2 ^ n.factorization 2 + 1) * (factor n 17 * factor n z) *
        ∏ p ∈ ordinary n z, (p+1) =
    2 ^ (n.factorization 2 + 1) * (17 ^ n.factorization 17 * z ^ n.factorization z) *
        ∏ p ∈ ordinary n z, p := by
  have hz2 : z ≠ 2 := ((h.cores z).mp (mem_insert_of_mem (mem_singleton_self _))).2.1
  have er : (n.primeFactors.erase 2).filter (fun p => p ∈ ({17,z} : Finset ℕ)) = {17,z} := by
    ext p
    simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide,h.mem17⟩,Or.inl rfl⟩
      · exact ⟨⟨hz2,h.memz⟩,Or.inr rfl⟩
  have er' : (n.primeFactors.erase 2).filter (fun p => p ∉ ({17,z} : Finset ℕ)) =
      ordinary n z := by
    ext p
    simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
    tauto
  have eq := kernel_balance (N := ({17,z} : Finset ℕ)) h.perfect (Nat.dvd_of_mem_primeFactors h.mem2)
    (fun p hm p2 hN => h.simple (memOrd.mpr ⟨hm,p2,by simpa using hN⟩))
  rw [er,er'] at eq
  simpa only [prod_pair h.z_ne.symm, factor, add_comm 1] using eq

-- adapted from `residue_eq` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H3.R1.H1.lean.
private def phaseResidue (b m : ℕ) : ℕ → ℕ
  | 0 => b % m
  | s+1 => let r := phaseResidue b m s; (r*r)%m

private theorem phaseResidue_eq (b m s : ℕ) : b^(2^s)%m = phaseResidue b m s := by
  induction s with
  | zero => simp [phaseResidue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem phase_mod (b m s : ℕ) : (b^(2^s)+1)%m = (phaseResidue b m s+1)%m := by
  rw [Nat.add_mod, phaseResidue_eq, Nat.add_mod_mod]

private theorem phase_dvd {p b t : ℕ} (cert : (phaseResidue b p t + 1) % p = 0) :
    p ∣ b ^ (2 ^ t) + 1 :=
  Nat.dvd_of_mod_eq_zero ((phase_mod ..).trans cert)

private theorem Data.badDivisor {n r m : ℕ} (h : Data n 41761 5) (hr : r ∈ n.primeFactors)
    (hm : m ∣ factor n r) (h3 : m % 3 = 2)
    (h2 : ¬ 2 ∣ m) (h17 : ¬ 17 ∣ m) (hz : ¬ 41761 ∣ m) (h5 : ¬ 5 ∣ m) : False := by
  obtain ⟨p,pp,pd,pc⟩ := exists_prime_mod3 m h3
  have p2 : p ≠ 2 := fun e => h2 (e ▸ pd)
  have p17 : p ≠ 17 := fun e => h17 (e ▸ pd)
  have pz : p ≠ 41761 := fun e => hz (e ▸ pd)
  have hp := memOrd.mpr ⟨h.incoming hr pp p2 (pd.trans hm),p2,p17,pz⟩
  exact h5 ((h.unique p (memOrd.mp hp).1 pc (by simp [h.simple hp])) ▸ pd)

private theorem Data.phaseOrd {n p t : ℕ} (h : Data n 41761 5)
    (ht : padicValNat 2 (n.factorization 41761) = t) (pp : p.Prime)
    (p2 : p ≠ 2) (p17 : p ≠ 17) (pz : p ≠ 41761)
    (hd : p ∣ 41761 ^ (2 ^ t) + 1) : p ∈ ordinary n 41761 := by
  have dy := dyadicFactor (b := 41761) (Nat.ne_of_gt (fact_pos h.memz))
  rw [ht] at dy
  exact memOrd.mpr ⟨h.incoming h.memz pp p2 (hd.trans dy), p2, p17, pz⟩

-- adapted from `SeventeenPratt.certify` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H3.R1.H1.lean.
private def modularPower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let r := modularPower m a fuel (e/2)
    (r*r*(a^(e%2))) % m

private theorem modularPower_eq (m a fuel e : ℕ) (he : e < 2^fuel) :
    modularPower m a fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [he0, modularPower]
  | succ fuel ih =>
    have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
    rw [modularPower, ih _ hh]
    have h₁ := (Nat.mod_modEq (a^(e/2)) m).mul (Nat.mod_modEq (a^(e/2)) m)
    have h₂ := h₁.mul_right (a^(e%2))
    rw [←pow_add, ←pow_add, show e/2+e/2+e%2=e by omega] at h₂
    exact h₂

private theorem lucas_certified (p a k : ℕ) (fs : List ℕ) (hp : 1 < p)
    (hk : p - 1 < 2^k) (hfs : fs.prod = p-1) (pr : ∀ r ∈ fs, r.Prime)
    (cert : modularPower p a k (p-1) = 1 ∧
      fs.all (fun r => modularPower p a k ((p-1)/r) != 1) = true) : p.Prime := by
  have translate (e : ℕ) (he : e < 2^k) :
      (a : ZMod p)^e = 1 ↔ modularPower p a k e = 1 := by
    rw [modularPower_eq _ _ _ _ he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp] using
      (ZMod.natCast_eq_natCast_iff' (a^e) 1 p)
  apply lucas_primality p (a : ZMod p) ((translate (p-1) hk).mpr cert.1)
  intro r rp rd
  rw [← hfs] at rd
  obtain ⟨s,hs,rs⟩ := (Prime.dvd_prod_iff rp.prime).mp rd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq rp (pr s hs)).mp rs
  have test := List.all_eq_true.mp cert.2 r hs
  have notone : modularPower p a k ((p-1)/r) ≠ 1 := by simpa using test
  exact fun eq => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)).mp eq)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem prime176330145793 : Nat.Prime 176330145793 := by
  apply lucas_certified 176330145793 5 38
    (List.replicate 15 2 ++ [3,37,48479]) (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp at hr
    rcases hr with e | e | e | e <;> subst r <;> norm_num
  · decide +kernel

private theorem prime3221225473 : Nat.Prime 3221225473 := by
  apply lucas_certified 3221225473 5 32 (List.replicate 30 2 ++ [3])
    (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem prime20387503 : Nat.Prime 20387503 := by
  apply lucas_certified 20387503 3 25 [2,3,3,1132639] (by decide) (by decide) (by decide)
  · intro p hp
    simp at hp
    rcases hp with e | e | e <;> subst p <;> norm_num
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem phase_exclusions {n : ℕ} (h : Data n 41761 5) :
    padicValNat 2 (n.factorization 41761) ∉
      ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28] : List ℕ) := by
  let t := padicValNat 2 (n.factorization 41761)
  let rows : List (ℕ × ℕ) := [(2,89455004423659313), (3,131671504475737073),
    (4,36929), (5,20141441), (6,19457), (7,257), (8,67073), (10,74905601),
    (11,190185473), (14,377947095041), (15,65537), (17,839385089),
    (19,7340033), (22,998244353), (25,3892314113)]
  have cover : ∀ t ∈ ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28] : List ℕ),
      t ∈ rows.map Prod.fst ∨ t = 13 ∨ t = 28 := by decide +kernel
  have check : ∀ v ∈ rows, (phaseResidue 41761 v.2 v.1 + 1) % v.2 = 0 ∧
      v.2 % 3 = 2 ∧ ¬ 2 ∣ v.2 ∧ ¬ 17 ∣ v.2 ∧ ¬ 41761 ∣ v.2 ∧ ¬ 5 ∣ v.2 := by
    decide +kernel
  intro tmem
  rcases cover t tmem with listed | h13 | h28
  · obtain ⟨v,hv,vt⟩ := List.mem_map.mp listed
    obtain ⟨dvd,m3,m2,m17,mz,m5⟩ := check v hv
    have dv := phase_dvd dvd
    rw [vt] at dv
    exact h.badDivisor h.memz (dv.trans (dyadicFactor (Nat.ne_of_gt (fact_pos h.memz))))
      m3 m2 m17 mz m5
  · have p := h.phaseOrd h13 prime176330145793 (by decide) (by decide) (by decide)
      (phase_dvd (by decide +kernel))
    have h11 := h.shiftOrd p (show Nat.Prime 11 by decide) (by decide) (by decide) (by decide)
      (by decide : 11 ∣ 176330145793 + 1)
    have eq := h.unique 11 (memOrd.mp h11).1 (by decide) (by simp [h.simple h11])
    exact (by decide : (11 : ℕ) ≠ 5) eq
  · have p := h.phaseOrd h28 prime3221225473 (by decide) (by decide) (by decide)
      (phase_dvd (by decide +kernel))
    have hp := h.shiftOrd p prime20387503 (by decide) (by decide)
      (by decide) (by decide : 20387503 ∣ 3221225473 + 1)
    have hm : 29633 ∣ factor n 20387503 := by
      rw [factor, h.simple hp, pow_one]
      decide
    exact h.badDivisor (memOrd.mp hp).1 hm (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem phase_minimum {n : ℕ} (h : Data n 41761 5) (h4 : 4 ∣ n.factorization 41761) :
    9 ≤ padicValNat 2 (n.factorization 41761) := by
  let f := n.factorization 41761
  let t := padicValNat 2 f
  have fpos : f ≠ 0 := Nat.ne_of_gt (fact_pos h.memz)
  have low : 2 ≤ t := by
    have hf := (Nat.prime_two.pow_dvd_iff_le_factorization fpos).mp
      (show 2^2 ∣ f from h4)
    rwa [Nat.factorization_def f Nat.prime_two] at hf
  change 9 ≤ t
  have notmem : t ∉ ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28] : List ℕ) :=
    phase_exclusions h
  by_contra! small
  apply notmem
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem component_info {n : ℕ} (h : Data n 41761 5)
    (h8 : 8 ∣ n.factorization 41761) :
    Squarefree (factor n 41761) ∧
    ∀ p, p.Prime → p ≠ 2 → p ∣ factor n 41761 →
      p ∈ ordinary n 41761 ∧ p % 3 = 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ 41761 → ¬ p ∣ factor n r := by
  have no17 : ¬ 17 ∣ factor n 41761 := by
    intro d
    have m := Nat.mod_eq_zero_of_dvd d
    rw [Nat.add_mod, pow_mod_eq_one (by decide) (by decide +kernel : 41761^8%17=1) h8] at m
    omega
  have nz : ¬ 41761 ∣ factor n 41761 := by
    exact fun d => (by decide : ¬ 41761 ∣ 1)
      ((Nat.dvd_add_right (dvd_pow_self _ (Nat.ne_of_gt (fact_pos h.memz)))).mp d)
  have no5 : ¬ 5 ∣ factor n 41761 := not_five (by decide +kernel) ((by decide : 4 ∣ 8).trans h8)
  have no3 : ¬ 3 ∣ factor n 41761 := by
    intro d
    have m := Nat.mod_eq_zero_of_dvd d
    rw [Nat.add_mod, pow_mod_eq_one (by decide) (by decide : 41761^1%3=1) (one_dvd _)] at m
    omega
  have mem {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ factor n 41761) :
      p ∈ ordinary n 41761 :=
    memOrd.mpr ⟨h.incoming h.memz pp p2 hd, p2,
      by rintro rfl; exact no17 hd, by rintro rfl; exact nz hd⟩
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp hs
    by_cases p2 : p = 2
    · subst p
      have m := Nat.mod_eq_zero_of_dvd hs
      rw [Nat.add_mod, pow_mod_eq_one (by decide) (by decide : 41761^1%4=1) (one_dvd _)] at m
      omega
    · have hs' : p^2 ∣ factor n 41761 := by simpa only [pow_two] using hs
      exact h.noSquare (mem pp p2 ((dvd_mul_right p p).trans hs)) h.memz hs'
  · intro p pp p2 hd
    have hp := mem pp p2 hd
    have hm : p % 3 = 1 := by
      rcases h.threeOrExceptional hp with h1 | rfl | rfl
      · exact h1
      · exact (no3 hd).elim
      · exact (no5 hd).elim
    exact ⟨hp, hm, fun r hr hn div => hn (h.sameSource hp hr h.memz div hd)⟩

private theorem lift_order {M : Type*} [Monoid M] (x : M) {t d : ℕ}
    (ord : orderOf (x ^ (2 ^ t)) = 2*d) : orderOf x = 2^(t+1)*d := by
  induction t generalizing x with
  | zero => simpa using ord
  | succ t ih =>
    rw [pow_succ (2 : ℕ), Nat.mul_comm, pow_mul] at ord
    have hs := ih (x^2) ord
    have hdiv := orderOf_pow_dvd (x := x) 2
    rw [hs] at hdiv
    have hd2 : 2 ∣ 2^(t+1)*d := (dvd_pow_self 2 (by omega : t+1 ≠ 0)).trans (dvd_mul_right ..)
    have div := hd2.trans hdiv
    have eq := orderOf_pow_of_dvd (x := x) (by decide : (2 : ℕ) ≠ 0) div
    obtain ⟨k,hk⟩ := div
    rw [hs,hk,Nat.mul_comm 2 k,Nat.mul_div_cancel _ (by decide : 0 < 2)] at eq
    rw [hk, ← eq, pow_succ]
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem component_primitive {n : ℕ} (h : Data n 41761 5)
    (h8 : 8 ∣ n.factorization 41761) :
    let f := n.factorization 41761
    let t := padicValNat 2 f
    let u := f / 2^t
    Squarefree (41761^f+1) ∧ u.Coprime (41761^f+1) ∧
      (∀ d, d ∣ u → ∃ p ∈ ordinary n 41761, p%3=1 ∧
        orderOf (41761 : ZMod p) = 2^(t+1)*d ∧ Nat.lcm 3 (2^(t+1)*d) ∣ p-1 ∧ p ∣ 41761^f+1 ∧
        ∀ r ∈ n.primeFactors, r ≠ 41761 → ¬ p ∣ factor n r) := by
  intro f t u
  obtain ⟨sq,info⟩ := component_info h h8
  obtain ⟨ou,eq⟩ := oddPart (Nat.ne_of_gt (fact_pos h.memz))
  change Odd u at ou
  change 2^t*u = f at eq
  let b : ℕ := 41761^(2^t)
  have bf : b^u+1 = factor n 41761 := by dsimp [b, factor]; rw [← pow_mul, eq]
  have sB : Squarefree (b^u+1) := bf ▸ sq
  have bl : 4 ≤ b := by
    calc 4 ≤ 41761^1 := by decide
         _ ≤ b := Nat.pow_le_pow_right (n := 41761) (by decide) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
  have cp := exponent_coprime ou sB
  rw [bf] at cp
  refine ⟨sq,cp,?_⟩
  intro d hd
  obtain ⟨p,pp,p2,ps,ord⟩ := primitive_seeds bl ou sB d hd
  rw [bf] at ps
  obtain ⟨hp,cls,iso⟩ := info p pp p2 ps
  have hor : orderOf (((41761 : ℕ) : ZMod p)^(2^t)) = 2*d := by
    rw [← Nat.cast_pow]
    exact ord
  have ord' := lift_order ((41761 : ℕ) : ZMod p) hor
  have dvd := order_dvd pp p2 ps
  rw [ord'] at dvd
  have ord'' : orderOf (41761 : ZMod p) = 2^(t+1)*d := by
    simpa only [Nat.cast_ofNat] using ord'
  exact ⟨p,hp,cls,ord'',Nat.lcm_dvd (by have := pp.pos; omega) dvd,ps,iso⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no_small_nine : (List.range 32552).all (fun k => let p := 3072*(k+1)+1
    (phaseResidue 41761 p 9 + 1) % p != 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no_small_twelve : (List.range 4069).all (fun k => let p := 24576*(k+1)+1
    (phaseResidue 41761 p 12 + 1) % p != 0) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem large_phase_prime {t : ℕ} (ht : 9 ≤ t)
    (hex : t ∉ ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28] : List ℕ))
    (sq : Squarefree (41761^(2^t)+1))
    (cls : ∀ p, p.Prime → p ≠ 2 → p ∣ 41761^(2^t)+1 → p % 3 = 1) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ 100000000 < p ∧ p ∣ 41761^(2^t)+1 := by
  let T : ℕ := 41761^(2^t)+1
  have large : 2 < T := by
    have h : 41761^1 ≤ 41761^(2^t) := Nat.pow_le_pow_right (n := 41761) (by decide) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
    dsimp [T]
    omega
  have ordDiv {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : p ∣ T) :
      2^(t+1) ∣ p-1 := by
    have ord := order_dyadic pp p2 pd
    exact ord ▸ order_dvd pp p2 pd
  have crt {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pd : p ∣ T) :
      3*2^(t+1) ∣ p-1 := by
    have h3 := cls p pp p2 pd
    have cp : Nat.Coprime 3 (2^(t+1)) := (show Nat.Coprime 3 2 by decide).pow_right _
    exact cp.mul_dvd_of_dvd_of_dvd (by have := pp.pos; omega) (ordDiv pp p2 pd)
  by_cases hcase : t = 9 ∨ t = 12
  · obtain ⟨p,pp,p2,dvd⟩ := odd_prime_factor large sq
    have div := crt pp p2 dvd
    have hp := pp.two_le
    refine ⟨p,pp,p2,?_,dvd⟩
    by_contra! small
    rcases hcase with nine | twelve
    · rw [nine] at div
      obtain ⟨k,hk⟩ := div
      change p-1 = 3072*k at hk
      have hk' : k-1 ∈ List.range 32552 := List.mem_range.mpr (by omega)
      have check := List.all_eq_true.mp no_small_nine (k-1) hk'
      have eq : 3072 * (k-1+1) + 1 = p := by omega
      dsimp only at check
      rw [eq] at check
      have md := Nat.mod_eq_zero_of_dvd dvd
      change (41761^(2^t)+1)%p=0 at md
      rw [phase_mod,nine] at md
      rw [md] at check
      simp at check
    · rw [twelve] at div
      obtain ⟨k,hk⟩ := div
      change p-1 = 24576*k at hk
      have hk' : k-1 ∈ List.range 4069 := List.mem_range.mpr (by omega)
      have check := List.all_eq_true.mp no_small_twelve (k-1) hk'
      have eq : 24576 * (k-1+1) + 1 = p := by omega
      dsimp only at check
      rw [eq] at check
      have md := Nat.mod_eq_zero_of_dvd dvd
      change (41761^(2^t)+1)%p=0 at md
      rw [phase_mod,twelve] at md
      rw [md] at check
      simp at check
  · have ht14 : 14 ≤ t := by
      by_contra! ht'
      have table : ∀ j : Fin 14, 9 ≤ j.val →
          j.val = 9 ∨ j.val = 12 ∨ j.val ∈ ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28] : List ℕ) := by decide +kernel
      rcases table ⟨t,ht'⟩ ht with e | e | he
      · exact hcase (Or.inl e)
      · exact hcase (Or.inr e)
      · exact hex he
    by_contra! missing
    let F : Finset ℕ := (range 3052).image (fun k => 32768*k+1)
    have small (p : ℕ) (hp : p ∈ T.primeFactors) : p ≤ 100000000 := by
      by_cases h2 : p = 2
      · omega
      by_contra! big
      exact missing p (Nat.prime_of_mem_primeFactors hp) h2 big (Nat.dvd_of_mem_primeFactors hp)
    have sub : T.primeFactors ⊆ insert 2 F := by
      intro p hp
      by_cases h2 : p = 2
      · subst p
        exact mem_insert_self ..
      have pp := Nat.prime_of_mem_primeFactors hp
      have pd := Nat.dvd_of_mem_primeFactors hp
      have dv := (pow_dvd_pow 2 (show 15 ≤ t+1 by omega)).trans (ordDiv pp h2 pd)
      obtain ⟨k,hk⟩ := dv
      have hp := small p hp
      have pos := pp.pos
      change p-1 = 32768*k at hk
      exact mem_insert_of_mem (mem_image.mpr ⟨k, mem_range.mpr (by omega), by omega⟩)
    have card : T.primeFactors.card ≤ 3053 :=
      (card_le_card sub).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right ((card_image_le).trans_eq (card_range 3052)) 1))
    have upper : T ≤ 2 ^ 100000 := by
      calc
        T = ∏ p ∈ T.primeFactors, p := (Nat.prod_primeFactors_of_squarefree sq).symm
        _ ≤ (2^27)^T.primeFactors.card := prod_le_pow_card _ id _ (fun p hp =>
          (small p hp).trans (by decide))
        _ = 2^(27*T.primeFactors.card) := (pow_mul ..).symm
        _ ≤ 2^100000 := Nat.pow_le_pow_right (by decide) (by omega)
    have ht' : 16384 ≤ 2^t := Nat.pow_le_pow_right (n := 2) (by decide) ht14
    have lower : 2^100000 < T := by
      calc
        2^100000 < 2^(15*2^t) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = (2^15)^(2^t) := pow_mul ..
        _ ≤ 41761^(2^t) := Nat.pow_le_pow_left (show 2^15 ≤ 41761 by decide) _
        _ < T := Nat.lt_succ_self _
    exact (not_lt_of_ge upper) lower

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem component_large {n : ℕ} (h : Data n 41761 5)
    (h4 : 4 ∣ n.factorization 41761) :
    let t := padicValNat 2 (n.factorization 41761)
    ∃ p ∈ ordinary n 41761, 100000000 < p ∧ p % 3 = 1 ∧
      orderOf (41761 : ZMod p) = 2^(t+1) ∧ p ∣ 41761^(2^t)+1 ∧
      ∀ r ∈ n.primeFactors, r ≠ 41761 → ¬ p ∣ factor n r := by
  intro t
  have ht := phase_minimum h h4
  have d8 : 8 ∣ n.factorization 41761 :=
    (show 2^3 ∣ 2^t from pow_dvd_pow 2 (by change 9 ≤ t at ht; omega)).trans pow_padicValNat_dvd
  obtain ⟨sq,info⟩ := component_info h d8
  have dy := dyadicFactor (b := 41761) (Nat.ne_of_gt (fact_pos h.memz))
  have cs := sq.squarefree_of_dvd dy
  obtain ⟨p,pp,p2,big,div⟩ := large_phase_prime ht (phase_exclusions h) cs
    (fun p pp p2 dp => (info p pp p2 (dp.trans dy)).2.1)
  obtain ⟨hp,hcls,hiso⟩ := info p pp p2 (div.trans dy)
  have ord := order_dyadic pp p2 div
  exact ⟨p,hp,big,hcls,by simpa only [Nat.cast_ofNat] using ord,div,hiso⟩

-- adapted from `product_le_disjoint` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R1.H3.R1.lean.
private theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The reciprocal sum of positive integers supported on a finite prime set.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem product_le_disjoint (L S C : Finset ℕ) (B : ℕ) (δ : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hL : ∀ q ∈ L, B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ S)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ S)
    (hsep : ∀ q ∈ L, (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) :
    ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 1 / (1 - δ) := by
  let half (q : ℕ) := (q + 1) / 2
  have hx (q : ℕ) (hq : q ∈ L) : 2 * half q = q + 1 := by
    obtain ⟨_, heven, _⟩ := hL q hq
    exact Nat.mul_div_cancel' heven
  have hinj : ∀ u ∈ L, ∀ v ∈ L, half u = half v → u = v := by
    intro u hu v hv eq
    have hu' := hx u hu
    have hv' := hx v hv
    rw [eq] at hu'
    omega
  have disj : Disjoint C (L.image half) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht'
    exact hsep q hq ht
  have hs := smooth_recip S hS (C ∪ L.image half) (by
    intro t ht
    rcases Finset.mem_union.mp ht with hc | hl
    · obtain ⟨hpos, hsupp⟩ := hC t hc
      exact ⟨hpos.ne', fun r hr hd => hsupp (Nat.mem_primeFactors.mpr ⟨hr, hd, hpos.ne'⟩)⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      have he := hx q hq
      refine ⟨by omega, fun r hr hd => (hL q hq).2.2 ?_⟩
      apply Nat.mem_primeFactors.mpr
      refine ⟨hr, ?_, by omega⟩
      rw [← he]
      exact hd.trans (dvd_mul_left _ _))
  rw [Finset.sum_union disj, Finset.sum_image hinj] at hs
  let c : ℚ := ((B : ℚ) + 2) / B
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (q : ℕ) (hq : q ∈ L) :
      2 / ((q : ℚ) - 1) ≤ c * (1 / (half q : ℚ)) := by
    have hqℕ : B + 1 ≤ q := (hL q hq).1
    have hqℚ : (B : ℚ) + 1 ≤ q := by exact_mod_cast hqℕ
    have he : 2 * (half q : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hx q hq
    have ht : 0 < (half q : ℚ) := by linarith
    dsimp [c]
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) ht)]
    nlinarith [congrArg (fun x : ℚ => (B : ℚ) * x) he]
  have hsum : (∑ q ∈ L, 2 / ((q : ℚ) - 1)) ≤ δ := by
    calc
      _ ≤ ∑ q ∈ L, c * (1 / (half q : ℚ)) := Finset.sum_le_sum hpoint
      _ = c * ∑ q ∈ L, 1 / (half q : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ c * ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ δ := hδ
  have hp (q : ℕ) (hq : q ∈ L) : (0 : ℚ) < (q : ℚ) - 1 := by
    have ht := (hL q hq).1
    have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    linarith
  have heq : (∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    field_simp [(hp q hq).ne']
    ring
  rw [heq, le_div_iff₀ (by linarith)]
  have hprod : 0 ≤ ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => by have := hp q hq; positivity
  have hbig := one_sub_sum_mul_prod_le L (fun q => 2 / ((q : ℚ) - 1))
    (fun q hq => by have := hp q hq; positivity)
  calc
    _ = (1 - δ) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := mul_comm _ _
    _ ≤ (1 - ∑ q ∈ L, 2 / ((q : ℚ) - 1)) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hprod
    _ ≤ 1 := hbig


private inductive Profile
  | fiveCore
  | exceptional
  | noSeven
  | missingSmall
  deriving DecidableEq

private def Profile.core : Profile → ℕ
  | .fiveCore => 5
  | _ => 41761

private def Profile.missing : Profile → Finset ℕ
  | .noSeven => {7}
  | .missingSmall => {13,19,31}
  | _ => ∅

private abbrev A (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
private abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private def weight (mode : Profile) (p : ℕ) : ℚ :=
  if p=3 then
    match mode with
    | .noSeven => A 3 * (4/3)
    | .missingSmall => A 3 * A 5 * B 79
    | _ => 351/250
  else if p=5 then
    match mode with
    | .noSeven => 4/3
    | .missingSmall => A 5 * B 79
    | _ => B p
  else if p=7 then
    match mode with
    | .fiveCore => A 7 * B 41761
    | .exceptional => A 7 * A 13 * B 103
    | .missingSmall => A 7 * B 139
    | .noSeven => B p
  else if p=19 ∧ mode = .fiveCore then A 19
  else if p=13 then A 13 * B 103
  else if p=23 then A 23 * B 229
  else if p=31 then A 31 * A 61 * B 487
  else if p=61 then A 61 * B 487
  else if p=67 then A 67 * B 937
  else if p=127 then A 127 * B 1777
  else B p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem weight_bounds (mode : Profile) {p : ℕ} (pp : p.Prime) :
    A p ≤ weight mode p ∧ weight mode p ≤ B p := by
  by_cases hs : p ∈ ([3,5,7,13,19,23,31,61,67,127] : List ℕ)
  · have table : ∀ j ∈ ([3,5,7,13,19,23,31,61,67,127] : List ℕ),
        A j ≤ weight mode j ∧ weight mode j ≤ B j := by
      cases mode <;> decide +kernel
    exact table p hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
    obtain ⟨h3,h5,h7,h13,h19,h23,h31,h61,h67,h127⟩ := hs
    delta weight
    simp only [h3,h5,h7,h13,h19,h23,h31,h61,h67,h127,false_and,if_false,le_refl,and_true]
    exact one_add_le_B pp.two_le

private theorem Data.three_mem {n z q : ℕ} (h : Data n z q) (hz : z ≠ 3) :
    3 ∈ ordinary n z := by
  have hc := h.q_class
  exact h.shiftOrd h.qOrd Nat.prime_three (by decide) (by decide) hz.symm (by omega)

private theorem Data.ordParentThree {n z q r : ℕ} (h : Data n z q)
    (hr : r ∈ ordinary n z) (hd : 3 ∣ r+1) : r = q := by
  rcases h.threeOrExceptional hr with c | e | e <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem prime41761 : Nat.Prime 41761 := by norm_num

private theorem Data.coreFiveSources {n q : ℕ} (h : Data n 5 q) :
    41761 ∈ ordinary n 5 ∧ 7 ∈ ordinary n 5 ∧ 19 ∈ ordinary n 5 ∧
    (∀ r ∈ ordinary n 5, (7 ∣ r+1 ∨ 19 ∣ r+1) → r=41761) := by
  have hp := memOrd.mpr ⟨h.incoming h.mem17 prime41761
    (by decide) h.first17,(by decide : 41761 ≠ 2),(by decide : 41761 ≠ 17),(by decide : 41761 ≠ 5)⟩
  have h7 := h.shiftOrd hp (show Nat.Prime 7 by decide) (by decide) (by decide) (by decide)
    (by decide : 7 ∣ 41761+1)
  have h19 := h.shiftOrd hp (show Nat.Prime 19 by decide) (by decide) (by decide) (by decide)
    (by decide : 19 ∣ 41761+1)
  have onlyParent {p : ℕ} (ho : p ∈ ordinary n 5) (hd : p ∣ 41761+1)
      (r : ℕ) (hr : r ∈ ordinary n 5) (hrd : p ∣ r+1) : r=41761 :=
    h.sameSource ho (memOrd.mp hr).1 (memOrd.mp hp).1
      (by simpa only [factor, h.simple hr, pow_one] using hrd)
      (by simpa only [factor, h.simple hp, pow_one] using hd)
  exact ⟨hp,h7,h19,fun r hr hd => hd.elim (onlyParent h7 (by decide) r hr) (onlyParent h19 (by decide) r hr)⟩

private theorem below_child_bound {c r kmax limit : ℕ} {Q : ℕ → Prop}
    (limit' : limit < c*kmax)
    (test : ∀ k : Fin kmax, let p := c*k.val-1; p.Prime → p%6=1 → Q p)
    (pp : r.Prime) (rm : r%6=1) (div : c ∣ r+1) (small : r<limit) : Q r := by
  obtain ⟨k,hk⟩ := div
  have ku : k < kmax := by
    by_contra! high
    have le := Nat.mul_le_mul_left c high
    omega
  have eq : c*k-1 = r := by omega
  have check := test ⟨k,ku⟩
  change (c*k-1).Prime → (c*k-1)%6=1 → Q (c*k-1) at check
  rw [eq] at check
  exact check pp rm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem weight_step {n q : ℕ} (mode : Profile) (h : Data n mode.core q)
    (hq : if mode = .fiveCore ∨ mode = .exceptional then q ≠ 5 else q = 5)
    (absent : ∀ p ∈ mode.missing, p ∉ ordinary n mode.core) :
    ∀ p ∈ ordinary n mode.core, ∀ c ∈ ordinary n mode.core, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17,mode.core}:Finset ℕ) → c' ∣ p+1 → c ≤ c') →
      weight mode c ≠ B c → A c * weight mode p ≤ weight mode c := by
  intro p hp c hc edge least special
  have pp := (h.primeOrd hp).1
  have pc := (h.primeOrd hc).1
  have cls (hc5 : 5 ≤ c) : p % 6 = 1 := by
    apply h.parent_class hc hp hc5 edge
    intro eq
    have chr := h.q_class
    have bound := least 3 Nat.prime_three (by decide) (by cases mode <;> decide) (by omega)
    omega
  have standard (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ p)
      (cap : A c * B k ≤ weight mode c) : A c * weight mode p ≤ weight mode c :=
    (mul_le_mul_of_nonneg_left ((weight_bounds mode pp).2.trans (B_anti hk hle)) (by positivity)).trans cap
  have chosen : c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=13 ∨ c=23 ∨ c=31 ∨ c=61 ∨ c=67 ∨ c=127 := by
    by_contra! hn
    obtain ⟨h3,h5,h7,h19,h13,h23,h31,h61,h67,h127⟩ := hn
    apply special
    delta weight
    simp [h3,h5,h7,h19,h13,h23,h31,h61,h67,h127]
  rcases chosen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have p_eq := h.ordParentThree hp edge
    have case_large (neq : q ≠ 5) (value : weight mode 3 = 351/250) :
        A 3 * weight mode p ≤ weight mode 3 := by
      rw [value]
      by_cases eq23 : p = 23
      · rw [eq23]
        cases mode <;> decide +kernel
      · have p41 : 41 ≤ p := by
          have hd := h.q_class
          have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (h.primeOrd hp).2)
          have h5 : p ≠ 5 := by simpa only [p_eq] using neq
          omega
        exact (mul_le_mul_of_nonneg_left ((weight_bounds mode pp).2.trans (B_anti (by decide : 2≤41) p41))
          (by positivity)).trans (by decide +kernel)
    cases mode
    · exact case_large (by simpa using hq) (by rfl)
    · exact case_large (by simpa using hq) (by rfl)
    · have p5 : p=5 := p_eq.trans (by simpa using hq)
      rw [p5]
      decide +kernel
    · have p5 : p=5 := p_eq.trans (by simpa using hq)
      rw [p5]
      decide +kernel
  · have c1 := cls (by decide)
    have floor19 : 19 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 4, let r := 5*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 19 < 5*4 by decide) tab pp c1 edge sm
    cases mode
    · exact (special (by decide +kernel)).elim
    · exact (special (by decide +kernel)).elim
    · exact standard 19 (by decide) floor19 (by decide +kernel)
    · have floor79 : 79 ≤ p := by
        by_contra! sm
        have tab : ∀ i : Fin 16, let r := 5*i.val-1; r.Prime → r%6=1 → r=19 := by decide +kernel
        have eq := below_child_bound (Q := fun r => r = 19) (show 79 < 5*16 by decide) tab pp c1 edge sm
        exact absent 19 (by decide) (eq ▸ hp)
      exact standard 79 (by decide) floor79 (by decide +kernel)
  · have c1 := cls (by decide)
    cases mode
    · obtain ⟨_,_,_,onlyParent⟩ := h.coreFiveSources
      exact standard 41761 (by decide) (onlyParent p hp (Or.inl edge)).ge (by decide +kernel)
    · by_cases e : p=13
      · rw [e]
        decide +kernel
      · have floor23 : 23 ≤ p := by
          by_contra! sm
          have tab : ∀ i : Fin 4, let r := 7*i.val-1; r.Prime → r%6=1 → r=13 := by decide +kernel
          exact e (below_child_bound (Q := fun r => r = 13) (show 23 < 7*4 by decide) tab pp c1 edge sm)
        exact standard 23 (by decide) floor23 (by decide +kernel)
    · exact (absent 7 (by decide) hc).elim
    · have floor139 : 139 ≤ p := by
        by_contra! sm
        have tab : ∀ i : Fin 20, let r := 7*i.val-1; r.Prime → r%6=1 →
            r=13 ∨ r=97 := by decide +kernel
        rcases below_child_bound (Q := fun r => r = 13 ∨ r = 97) (show 139 < 7*20 by decide) tab pp c1 edge sm with eq | eq
        · exact absent 13 (by decide) (eq ▸ hp)
        · subst p
          exact h.noSquare hc (memOrd.mp hp).1
            (by simpa only [factor, h.simple hp, pow_one] using (by decide : 7^2 ∣ 97+1))
      exact standard 139 (by decide) floor139 (by decide +kernel)
  · cases mode
    · obtain ⟨_,_,_,onlyParent⟩ := h.coreFiveSources
      have eq := onlyParent p hp (Or.inr edge)
      have small := least 7 (by decide) (by decide) (by decide) (by rw [eq]; decide)
      omega
    · exact (special (by decide +kernel)).elim
    · exact (special (by decide +kernel)).elim
    · exact (special (by decide +kernel)).elim
  · have floor103 : 103 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 8, let r := 13*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 103 < 13*8 by decide) tab pp (cls (by decide)) edge sm
    exact standard 103 (by decide) floor103 (by cases mode <;> decide +kernel)
  · have floor229 : 229 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 10, let r := 23*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 229 < 23*10 by decide) tab pp (cls (by decide)) edge sm
    exact standard 229 (by decide) floor229 (by cases mode <;> decide +kernel)
  · by_cases e : p = 61
    · rw [e]
      cases mode <;> decide +kernel
    · have floor127 : 127 ≤ p := by
        by_contra! sm
        have tab : ∀ i : Fin 5, let r := 31*i.val-1; r.Prime → r%6=1 → r=61 := by decide +kernel
        exact e (below_child_bound (Q := fun r => r = 61) (show 127 < 31*5 by decide) tab pp (cls (by decide)) edge sm)
      exact standard 127 (by decide) floor127 (by cases mode <;> decide +kernel)
  · have floor487 : 487 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 8, let r := 61*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 487 < 61*8 by decide) tab pp (cls (by decide)) edge sm
    exact standard 487 (by decide) floor487 (by cases mode <;> decide +kernel)
  · have floor937 : 937 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 14, let r := 67*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 937 < 67*14 by decide) tab pp (cls (by decide)) edge sm
    exact standard 937 (by decide) floor937 (by cases mode <;> decide +kernel)
  · have floor1777 : 1777 ≤ p := by
      by_contra! sm
      have tab : ∀ i : Fin 14, let r := 127*i.val-1; r.Prime → r%6=1 → False := by decide +kernel
      exact below_child_bound (Q := fun _ => False) (show 1777 < 127*14 by decide) tab pp (cls (by decide)) edge sm
    exact standard 1777 (by decide) floor1777 (by cases mode <;> decide +kernel)

private def smallSmooth (mode : Profile) : Finset ℕ :=
  match mode with
  | .fiveCore =>
    {1,2,4,5,8,10,16,17,20,25,32,34,40,50,64,68,80,85,100,125,128,136,
      160,170,200,250,256,272,289,320,340,400,425,500,512,544,578,625,640,
      680,800,850,1000,1024,1088,1156,1250,1280,1360,1445}
  | _ =>
    {1,2,4,8,16,17,32,34,64,68,128,136,256,272,289,512,544,578,1024,1088,1156}

private def smallLeaves (mode : Profile) : Finset ℕ :=
  match mode with
  | .fiveCore => {3,7,19,31,67,79,127,199,271,499,577,1087,1249,1279,1699,1999,2311,2719}
  | .exceptional => {3,7,31,67,127,271,577,1087,2311}
  | .noSeven => {3,31,67,127,271,577,1087,2311}
  | .missingSmall => {3,7,67,127,271,577,1087,2311}

private def delta (mode : Profile) : ℚ :=
  if mode = .fiveCore then 13/1000 else 4/1000

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem smooth_cover (mode : Profile) {t : ℕ} (ht : 0 < t)
    (pr : t.primeFactors ⊆ ({2,17,mode.core} : Finset ℕ)) (size : t ≤ 1500) :
    t ∈ smallSmooth mode := by
  let i := t.factorization 2
  let j := t.factorization 17
  let k := t.factorization mode.core
  have z17 : mode.core ≠ 17 := by cases mode <;> decide
  have z2 : mode.core ≠ 2 := by cases mode <;> decide
  have pz : mode.core.Prime := by cases mode <;> first | exact prime41761 | decide
  have eq : t = 2^i * 17^j * mode.core^k := by
    calc
      t = ∏ x ∈ t.primeFactors, x ^ t.factorization x :=
        Nat.prod_primeFactors_pow_factorization ht.ne'
      _ = ∏ x ∈ ({2,17,mode.core} : Finset ℕ), x ^ t.factorization x := by
        apply prod_subset pr
        intro x _ h
        have h0 : t.factorization x = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization]
          exact h)
        rw [h0, pow_zero]
      _ = _ := by
        rw [prod_insert (by simp [z2.symm] : 2 ∉ ({17,mode.core} : Finset ℕ)),
          prod_pair z17.symm]
        dsimp only [i,j,k]
        ring
  have d2 : 2^i ∣ t := (Nat.prime_two.pow_dvd_iff_le_factorization ht.ne').mpr (by rfl)
  have d17 : 17^j ∣ t :=
    ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization ht.ne').mpr (by rfl)
  have dz : mode.core^k ∣ t := (pz.pow_dvd_iff_le_factorization ht.ne').mpr (by rfl)
  have hi : i < 11 := by
    by_contra! big
    have hd := (pow_dvd_pow 2 big).trans d2
    have := Nat.le_of_dvd ht hd
    omega
  have hj : j < 3 := by
    by_contra! big
    have hd := (pow_dvd_pow 17 big).trans d17
    have := Nat.le_of_dvd ht hd
    omega
  have hk : k < 5 := by
    by_contra! big
    have hd := (pow_dvd_pow mode.core big).trans dz
    have bound := Nat.le_of_dvd ht hd
    have hz : 5 ≤ mode.core := by cases mode <;> decide
    have lower := Nat.pow_le_pow_left hz 5
    omega
  have table : ∀ (ii : Fin 11) (jj : Fin 3) (kk : Fin 5),
      2^ii.val * 17^jj.val * mode.core^kk.val ≤ 1500 →
      2^ii.val * 17^jj.val * mode.core^kk.val ∈ smallSmooth mode := by
    cases mode <;> decide +kernel
  rw [eq] at size ⊢
  exact table ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ size

private theorem inverse_bound {b m : ℕ} (hb : 0 < b) (h : b ≤ m) :
    (1:ℚ)+1/m ≤ 1+1/b := by
  have bpos : (0:ℚ) < b := by exact_mod_cast hb
  have b_le : (b:ℚ) ≤ m := by exact_mod_cast h
  linarith [one_div_le_one_div_of_le bpos b_le]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem ratio_cap {n q : ℕ} (mode : Profile) (h : Data n mode.core q)
    (fivePhase : mode = .fiveCore → 16 ≤ n.factorization mode.core) :
    (1 + 1 / (2 : ℚ)^n.factorization 2) *
      (((factor n 17 * factor n mode.core : ℕ) : ℚ) /
        ((17^n.factorization 17 * mode.core^n.factorization mode.core : ℕ) : ℚ)) ≤
      (1001/1000:ℚ) := by
  have a12 : 12 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    have := h.binary
    have := h.binary_large
    omega
  have e4 := Nat.le_of_dvd (fact_pos h.mem17) h.phase17_four
  have zlarge : 41761 ≤ mode.core^n.factorization mode.core := by
    cases mode
    · exact (show 41761 ≤ 5^16 by decide +kernel).trans
        (Nat.pow_le_pow_right (by decide) (fivePhase rfl))
    all_goals
      exact Nat.pow_le_pow_right (n := 41761) (by decide) (fact_pos h.memz)
  have b2 := inverse_bound (show 0 < 4096 by decide)
    (show 4096 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (n := 2) (by decide) a12)
  have b17 := inverse_bound (show 0 < 83521 by decide)
    (show 83521 ≤ 17^n.factorization 17 from Nat.pow_le_pow_right (n := 17) (by decide) e4)
  have bz := inverse_bound (show 0 < 41761 by decide) zlarge
  have zpos : 0 < mode.core := by cases mode <;> decide
  have castz : (0:ℚ) < mode.core := by exact_mod_cast zpos
  have ratio : (((factor n 17 * factor n mode.core : ℕ) : ℚ) /
        ((17^n.factorization 17 * mode.core^n.factorization mode.core : ℕ) : ℚ)) =
      (1+1/(17:ℚ)^n.factorization 17)*(1+1/(mode.core:ℚ)^n.factorization mode.core) := by
    push_cast [factor]
    field_simp
  push_cast at b2 b17 bz
  rw [ratio]
  calc
    _ ≤ (1+1/4096:ℚ)*((1+1/83521)*(1+1/41761)) :=
      mul_le_mul b2 (mul_le_mul b17 bz (by positivity) (by norm_num)) (by positivity) (by norm_num)
    _ ≤ (1001/1000:ℚ) := by norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem abundancy_obstruction {n q : ℕ} (mode : Profile) (h : Data n mode.core q)
    (hq : if mode = .fiveCore ∨ mode = .exceptional then q ≠ 5 else q = 5)
    (absent : ∀ p ∈ mode.missing, p ∉ ordinary n mode.core)
    (fivePhase : mode = .fiveCore → 16 ≤ n.factorization mode.core) : False := by
  have zpos : 0 < mode.core := by cases mode <;> decide
  have pz := Nat.prime_of_mem_primeFactors h.memz
  have factors (p : ℕ) (pp : p.Prime)
      (d : p ∣ 17^n.factorization 17 * mode.core^n.factorization mode.core) :
      p ∈ ({17,mode.core} : Finset ℕ) := by
    rcases pp.dvd_mul.mp d with d | d
    · have e := (Nat.prime_dvd_prime_iff_eq pp (show Nat.Prime 17 by decide)).mp (pp.dvd_of_dvd_pow d)
      simp [e]
    · have e := (Nat.prime_dvd_prime_iff_eq pp pz).mp (pp.dvd_of_dvd_pow d)
      simp [e]
  obtain ⟨L,sub,leaf,lower⟩ := master_gen (fun _ hp => h.primeOrd hp) factors (by positivity) h.balance (weight mode)
    (fun _ hp => weight_bounds mode (h.primeOrd hp).1) (weight_step mode h hq absent)
  have below : (2:ℚ) ≤ (1001/1000) * ∏ p ∈ L, weight mode p :=
    lower.trans (mul_le_mul_of_nonneg_right (ratio_cap mode h fivePhase)
      (prod_nonneg fun p hp => (by
        have := (weight_bounds mode (h.primeOrd (sub hp)).1).1
        exact (show 0 ≤ A p by positivity).trans this)))
  let S : Finset ℕ := {2,17,mode.core}
  let C := smallSmooth mode
  let Q := smallLeaves mode
  have Lsmooth (p : ℕ) (hp : p ∈ L) : (p+1).primeFactors ⊆ S := by
    intro r hr
    by_cases r2 : r = 2
    · simp [S,r2]
    · exact mem_insert_of_mem (leaf p hp r (Nat.prime_of_mem_primeFactors hr) r2
        (Nat.dvd_of_mem_primeFactors hr))
  have Lclass (p : ℕ) (hp : p ∈ L) : p = 3 ∨ p % 3 = 1 := by
    rcases h.threeOrExceptional (sub hp) with h1 | rfl | eq
    · exact Or.inr h1
    · exact Or.inl rfl
    · have qclass := h.q_class
      have p3 : 3 ∣ p+1 := by omega
      have bad := leaf p hp 3 Nat.prime_three (by decide) p3
      exact ((show 3 ∉ ({17,mode.core}:Finset ℕ) by cases mode <;> decide) bad).elim
  have small_cover (t : ℕ) (ht : t ∈ C) (p : ℕ) (hp : p ∈ L) (eq : p = 2*t-1) :
      p ∈ Q := by
    have table : ∀ t ∈ smallSmooth mode, let p := 2*t-1
        p.Prime → (p=3 ∨ p%3=1) → p≠17 → p≠mode.core → p∉mode.missing →
        p∈smallLeaves mode := by
      cases mode <;> decide +kernel
    have hm := memOrd.mp (sub hp)
    have nmiss : p ∉ mode.missing := fun ha => absent p ha (sub hp)
    have hppr := (h.primeOrd (sub hp)).1
    have hpclass := Lclass p hp
    rw [eq] at hm nmiss hppr hpclass ⊢
    exact table t ht hppr hpclass hm.2.2.1 hm.2.2.2 nmiss
  let L₀ := L.filter (fun p => p ∈ Q)
  let L₁ := L.filter (fun p => p ∉ Q)
  have cut (p : ℕ) (hp : p ∈ L₁) : 3000 < p ∧ 2 ∣ p+1 ∧ (p+1).primeFactors ⊆ S ∧ (p+1)/2 ∉ C := by
    obtain ⟨hL,hQ⟩ := mem_filter.mp hp
    obtain ⟨pp,p2⟩ := h.primeOrd (sub hL)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have ppos := pp.pos
    let t := (p+1)/2
    have eq : p=2*t-1 := by dsimp [t]; omega
    have he : 2*t=p+1 := by dsimp [t]; omega
    have nond : t∉C := fun ht => hQ (small_cover t ht p hL eq)
    refine ⟨?_,by omega,Lsmooth p hL,nond⟩
    by_contra! hle
    have fp : t.primeFactors ⊆ S := by
      intro r hr
      have rd := (Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_left t 2)
      rw [he] at rd
      exact Lsmooth p hL (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,rd,by omega⟩)
    exact nond (smooth_cover mode (by dsimp [t]; omega) fp (by dsimp [t]; omega))
  have S_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_two
    · decide
    · exact pz
  have tail := product_le_disjoint L₁ S C 3000 (delta mode)
    S_prime (by decide)
    (fun p hp => ⟨(cut p hp).1,(cut p hp).2.1,(cut p hp).2.2.1⟩)
    (by cases mode <;> decide +kernel) (fun p hp => (cut p hp).2.2.2)
    (by cases mode <;> decide +kernel) (by cases mode <;> decide +kernel)
  have nonneg (p : ℕ) (hp : p ∈ L) : 0 ≤ weight mode p :=
    (show 0 ≤ A p by positivity).trans (weight_bounds mode (h.primeOrd (sub hp)).1).1
  have WQ : ∀ p∈Q, 1 ≤ weight mode p := by cases mode <;> decide +kernel
  have small_le : (∏ p ∈ L₀, weight mode p) ≤ ∏ p ∈ Q, weight mode p :=
    prod_le_prod_of_subset_of_one_le (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => nonneg p (mem_filter.mp hp).1) (fun p hp _ => WQ p hp)
  have tail_le : (∏ p ∈ L₁, weight mode p) ≤ 1/(1-delta mode) :=
    (prod_le_prod (fun p hp => nonneg p (mem_filter.mp hp).1)
      (fun p hp => (weight_bounds mode (h.primeOrd (sub (mem_filter.mp hp).1)).1).2)).trans tail
  have split : (∏ p ∈ L₀, weight mode p) * (∏ p ∈ L₁, weight mode p) = ∏ p ∈ L, weight mode p :=
    prod_filter_mul_prod_filter_not L _ _
  have num : (1001/1000:ℚ)*((∏ p ∈ Q, weight mode p)*(1/(1-delta mode))) < 2 := by
    cases mode <;> decide +kernel
  have positive : 0 ≤ ∏ p ∈ Q, weight mode p := prod_nonneg fun p hp => zero_le_one.trans (WQ p hp)
  have le : (∏ p ∈ L₀, weight mode p) * (∏ p ∈ L₁, weight mode p) ≤
      (∏ p ∈ Q, weight mode p) * (1/(1-delta mode)) :=
    mul_le_mul small_le tail_le (prod_nonneg fun p hp => nonneg p (mem_filter.mp hp).1) positive
  rw [← split] at below
  exact (not_lt_of_ge (below.trans (mul_le_mul_of_nonneg_left le (by norm_num)))) num

end OMA.Endpoint41761

open OMA.Endpoint41761

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro n z q a P hup ha hu hcores hz hz17 hq hq9 hqone hunique h17 hcases h5 h41761
  have data : Data n z q :=
    ⟨hup,ha,hu,hcores,hz17,hq,hq9,hqone,hunique,h17⟩
  have zEq : z = 41761 := by
    rcases hcases with rfl | h
    · have qne : q ≠ 5 := (memOrd.mp data.qOrd).2.2.2
      have fpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos data.memz
      have hd : 16 ∣ n.factorization 5 :=
        (show 2^4 ∣ 2^padicValNat 2 (n.factorization 5) from pow_dvd_pow 2 (h5 rfl)).trans pow_padicValNat_dvd
      exact (abundancy_obstruction .fiveCore data (by simpa using qne)
        (by simp [Profile.missing]) (fun _ => Nat.le_of_dvd fpos hd)).elim
    · exact h
  subst z
  have qEq : q = 5 := by
    by_contra qne
    exact abundancy_obstruction .exceptional data (by simpa using qne)
      (by simp [Profile.missing]) (by intro impossible; cases impossible)
  subst q
  have m7 : 7 ∈ ordinary n 41761 := by
    by_contra missing
    exact abundancy_obstruction .noSeven data (by decide)
      (by
        intro p hp
        have eq : p = 7 := Finset.mem_singleton.mp hp
        subst p
        exact missing) (by intro impossible; cases impossible)
  have small : 13 ∈ ordinary n 41761 ∨ 19 ∈ ordinary n 41761 ∨ 31 ∈ ordinary n 41761 := by
    by_contra! missing
    apply abundancy_obstruction .missingSmall data (by decide) _ (by intro impossible; cases impossible)
    intro p pm
    simp [Profile.missing] at pm
    rcases pm with rfl | rfl | rfl
    · exact missing.1
    · exact missing.2.1
    · exact missing.2.2
  have d4 := h41761 rfl
  have t9 := phase_minimum data d4
  have d512 : 512 ∣ n.factorization 41761 :=
    (show 2^9 ∣ 2^padicValNat 2 (n.factorization 41761) from pow_dvd_pow 2 t9).trans pow_padicValNat_dvd
  have d8 := (by decide : 8 ∣ 512).trans d512
  obtain ⟨sq,cp,primitive⟩ := component_primitive data d8
  obtain ⟨parents,roots⟩ := forest data d4
  refine ⟨rfl,rfl,m7,small,⟨d512,phase_exclusions data,sq,cp,primitive,component_large data d4⟩,parents,?_⟩
  simpa only [factor, Nat.factorization_def n Nat.prime_two] using roots
