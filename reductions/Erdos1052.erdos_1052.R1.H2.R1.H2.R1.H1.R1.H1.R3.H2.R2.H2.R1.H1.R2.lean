import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1

/-!
# Isolating the two possible repeated-prime pairs

The binary shift has factors 274177 and 67280421310721. Its larger factor
has exponent at least four, even under the 152 cutoff. If there are at most
two repeated odd primes, their bases are therefore fixed, the other exponent
is at least four as well, and a rational gap for an abstract set of simple
primes suffices. No unbounded exponent or unitary perfect number occurs
in the first child. For three or more repeated odd primes it is enough
to bound each individual unmarked prime power, using the parent's
cancellation formula. The finite gap remains a separate Lean goal.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2


-- The Lucas certificate and prime-shift lemmas through five_layer come from the
-- merged thick-607 reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1.
-- The argument below uses the weaker 152 cutoff of the present branch.
namespace TenthArithmetic
open Finset
theorem zmod_cast_ne_one {p c : ℕ} (h1 : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h
  apply h1
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

-- The unitary factor of a prime of n divides 2 * n.
theorem ufactor_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

theorem odd_prime_dvd {n c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ 2 * n) : c ∣ n := by
  rcases (Nat.Prime.dvd_mul hc).mp hd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2) hc2
  · exact hn

theorem pow_layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem layer_dvd {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ z ^ d + 1) (hl : n.factorization z % (2 * d) = d) : c ∣ n :=
  odd_prime_dvd hc hc2 ((hcd.trans (pow_layer hl)).trans (ufactor_dvd h hz hzn))

-- Two different primes of n whose unitary factors share a divisor c give c * c ∣ 2 * n.
theorem two_sources {n p q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hcp : c ∣ p ^ n.factorization p + 1)
    (hcq : c ∣ q ^ n.factorization q + 1) : c * c ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_pair hpq, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e1 : 1 + p ^ n.factorization p = p ^ n.factorization p + 1 := add_comm _ _
  have e2 : 1 + q ^ n.factorization q = q ^ n.factorization q + 1 := add_comm _ _
  rw [e1, e2] at hd
  exact (mul_dvd_mul hcp hcq).trans hd

theorem simple_fact {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn hpn
  have small : ¬ 2 ≤ n.factorization p := fun big => hsq ((hp.pow_dvd_iff_le_factorization hn).mpr big)
  omega

-- 5 has the source 19; a layer divisible by 5 of another prime would give 25 ∣ n.
theorem five_layer {n z d : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) (h19 : 19 ∣ n)
    (hz : z.Prime) (hz19 : z ≠ 19) (hzn : z ∣ n) (hcd : 5 ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hn : n ≠ 0 := h.2.ne'
  have h19sq : ¬ 19 ^ 2 ∣ n := fun hd => by
    have h128 := (hadm1 19 ((hS 19).mpr ⟨by norm_num, by norm_num, hd⟩)).1
    omega
  have f19 : n.factorization 19 = 1 := simple_fact hn (by norm_num) h19 h19sq
  have hts := two_sources h (p := 19) (q := z) (c := 5) (by norm_num) hz (Ne.symm hz19) h19 hzn
    (by rw [f19]; norm_num) (hcd.trans (pow_layer hl))
  have hcop : Nat.Coprime (5 * 5) 2 := by norm_num
  have h25 : 5 * 5 ∣ n := hcop.dvd_of_dvd_mul_left hts
  have h128 := (hadm1 5 ((hS 5).mpr ⟨by norm_num, by norm_num, by rw [pow_two]; exact h25⟩)).1
  omega


/-- A divisor of the sixth Fermat number divides the binary shift in this stratum. -/
theorem fermat_seed {a c : ℕ} (ha : a % 128 = 64) (hc : c ∣ 2^64+1) :
    c ∣ 2^a+1 := by
  have he : a = 64 * (2 * (a / 128) + 1) := by omega
  rw [he, pow_mul]
  exact Nat.dvd_trans hc (by simpa only [one_pow] using
    (show Odd (2*(a/128)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^64) 1)

private theorem four_of_layers {e : ℕ} (he : 0<e) (h1 : e%2≠1) (h2 : e%4≠2) :
    4≤e := by omega

/-- The exponent-four denominator estimate only needs the 152 prime gap.
The binary shift already supplies both Fermat factors. -/
theorem exact_anchors {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (h19 : 19 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) :
    67280421310721 ∈ S ∧ 4 ≤ n.factorization 67280421310721 ∧
    274177 ∣ n ∧
    (137089 ∈ S → 4 ≤ n.factorization 137089) ∧
    (137089 ∉ S → 4 ≤ n.factorization 274177) := by
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have hb := ufactor_dvd hn Nat.prime_two h2n
  rw [Nat.factorization_def _ Nat.prime_two] at hb
  have qn : 67280421310721 ∣ n := odd_prime_dvd prime_67280421310721 (by decide)
    ((fermat_seed ha (by decide)).trans hb)
  have fp : Nat.Prime 274177 := by norm_num
  have tp : Nat.Prime 137089 := by norm_num
  have fn : 274177 ∣ n := odd_prime_dvd fp (by decide) ((fermat_seed ha (by decide)).trans hb)
  have ban {c : ℕ} (pc : c.Prime) (hlt : c < 152)
      (hne : ¬ (c=2 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=31)) : ¬ c ∣ n :=
    fun hd => hne (gap c pc hd hlt)
  have n109 := ban (by norm_num : Nat.Prime 109) (by decide) (by decide)
  have n13 := ban (by norm_num : Nat.Prime 13) (by decide) (by decide)
  have eQ0 : n.factorization 67280421310721 % 2 ≠ 1 := fun he =>
    n109 (layer_dvd hn prime_67280421310721 qn (by norm_num) (by decide)
      (d:=1) (by decide) he)
  have eQ1 : n.factorization 67280421310721 % 4 ≠ 2 := fun he =>
    n13 (layer_dvd hn prime_67280421310721 qn (by norm_num) (by decide)
      (d:=2) (by decide) he)
  have posQ := prime_67280421310721.factorization_pos_of_dvd hn.2.ne' qn
  have bigQ := four_of_layers posQ eQ0 eQ1
  refine ⟨(hs _).mpr ⟨prime_67280421310721,by decide,
    (prime_67280421310721.pow_dvd_iff_le_factorization hn.2.ne').mpr
      ((by decide : 2≤4).trans bigQ)⟩,bigQ,fn,?_,?_⟩
  · intro hT
    have tn := (dvd_pow_self 137089 (by decide : 2 ≠ 0)).trans ((hs _).mp hT).2.2
    have e0 := five_layer hn hs size h19 tp (by decide) tn (d:=1) (by decide)
    have e1 : n.factorization 137089 % 4 ≠ 2 := fun he =>
      n109 (layer_dvd hn tp tn (by norm_num) (by decide) (d:=2) (by decide) he)
    exact four_of_layers (tp.factorization_pos_of_dvd hn.2.ne' tn) e0 e1
  · intro hT
    have e0 : n.factorization 274177 % 2 ≠ 1 := by
      intro he
      have tn := layer_dvd hn fp fn tp (by decide) (d:=1) (by decide) he
      have ht1 := simple_fact hn.2.ne' tp tn (fun hd => hT ((hs _).mpr ⟨tp,by decide,hd⟩))
      have excluded := five_layer hn hs size h19 tp (by decide) tn (d:=1) (by decide)
      simp [ht1] at excluded
    have e1 := five_layer hn hs size h19 fp (by decide) fn (d:=2) (by decide)
    exact four_of_layers (fp.factorization_pos_of_dvd hn.2.ne' fn) e0 e1

theorem pair_of_small {S : Finset ℕ} {r q : ℕ}
    (hr : r∈S) (hq : q∈S) (ne : r≠q) (hc : S.card ≤ 2) : S={r,q} := by
  have incl : ({r,q}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hr
    · exact hq
  have card : ({r,q}:Finset ℕ).card = 2 := by simp [ne]
  exact (Finset.eq_of_subset_of_card_le incl (by omega)).symm

end TenthArithmetic


/- The divisor forest and exact rational abundancy of the simple odd components. -/

namespace ForestPhysical

open Finset

theorem classify {n p : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (hpn : p∈n.primeFactors) (odd : p≠2) : p∈P ∨ p∈S := by
  by_cases one : n.factorization p=1
  · exact Or.inl ((hp p).mpr ⟨hpn,odd,one⟩)
  · have pr := Nat.prime_of_mem_primeFactors hpn
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    exact Or.inr ((hs p).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem ledger {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (odd : r≠2) :
    (∑ u ∈ n.primeFactors, (1+u^n.factorization u).factorization r) = n.factorization r := by
  have no : ¬r∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have eqn := congrArg (fun x : ℕ => x.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add] at eqn
  exact eqn

theorem closure {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c : ℕ} (pp : p∈P) (pr : c.Prime) (odd : c≠2) (dv : c∣p+1) : c∈P ∨ c∈S := by
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  have g := ledger hn pr odd
  have le := Finset.single_le_sum (f:=fun u : ℕ => (1+u^n.factorization u).factorization c)
    (fun _ _ => Nat.zero_le _) pm
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  change 0 < (p+1).factorization c at pos
  rw [one,pow_one,add_comm 1,g] at le
  exact classify hn hs hp (Nat.mem_primeFactors.mpr ⟨pr,
    Nat.dvd_of_factorization_pos ((pos.trans_le le).ne'),hn.2.ne'⟩) odd

theorem squarefree {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c : ℕ} (pp : p∈P) (cc : c∈P) : ¬ c^2∣p+1 := by
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  obtain ⟨cm,odd,cone⟩ := (hp c).mp cc
  have pr := Nat.prime_of_mem_primeFactors cm
  have le := Finset.single_le_sum (f:=fun u : ℕ => (1+u^n.factorization u).factorization c)
    (fun _ _ => Nat.zero_le _) pm
  rw [one,pow_one,add_comm 1,ledger hn pr odd,cone] at le
  intro dv
  have big : 2 ≤ (p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp dv
  omega

theorem external {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c u : ℕ} (pp : p∈P) (cc : c∈P) (um : u∈n.primeFactors) (ne : u≠p)
    (du : c∣1+u^n.factorization u) : ¬ c∣p+1 := by
  intro dp
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  obtain ⟨cm,odd,cone⟩ := (hp c).mp cc
  have pr := Nat.prime_of_mem_primeFactors cm
  let f := fun q : ℕ => (1+q^n.factorization q).factorization c
  have pu : 0 < f u := pr.factorization_pos_of_dvd (by positivity) du
  have pp' : 0 < f p := by
    simpa [f,one,add_comm] using pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dp
  have le := Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne,um⟩ : u∈n.primeFactors.erase p)
  have h : ∑ q ∈ n.primeFactors,f q = 1 := (ledger hn pr odd).trans cone
  rw [←Finset.add_sum_erase _ _ pm] at h
  omega

theorem unique_incoming {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p q c : ℕ} (pp : p∈P) (qq : q∈P) (cc : c∈P) (dp : c∣p+1) (dq : c∣q+1) : p=q := by
  by_contra h
  obtain ⟨qm,_,one⟩ := (hp q).mp qq
  exact external hn hp pp cc qm (Ne.symm h) (by simpa [one,add_comm] using dq) dp

theorem gain_identity {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (two : 2∈n.primeFactors) :
    (1+1/(2:ℚ)^n.factorization 2)*(∏ z ∈ S,(1+1/(z:ℚ)^n.factorization z))*
      (∏ p ∈ P,(1+1/(p:ℚ))) = 2 := by
  classical
  let f := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have npos : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have whole : (∏ p ∈ n.primeFactors, f p) = 2 := by
    have numerator := congrArg (Nat.cast : ℕ → ℚ)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    have denominator := congrArg (Nat.cast : ℕ → ℚ)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne')
    push_cast at numerator denominator
    calc
      _ = (∏ p ∈ n.primeFactors,(1+(p:ℚ)^n.factorization p)) /
            (∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p) := by
        rw [←Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro p pm
        have pos : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors pm).ne_zero
        dsimp [f]
        field_simp [pos]
        ring
      _ = 2 := by rw [numerator,denominator]; field_simp
  have smem {z : ℕ} (hz : z∈S) : z∈n.primeFactors := by
    obtain ⟨pr,_,dv⟩ := (hs z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self z (by decide : 2≠0)).trans dv,hn.2.ne'⟩
  have dis : Disjoint S P := Finset.disjoint_left.mpr (fun z hS hP => by
    obtain ⟨pr,_,dv⟩ := (hs z).mp hS
    have := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dv
    have := ((hp z).mp hP).2.2
    omega)
  have ns : 2∉S := fun h => ((hs 2).mp h).2.1 rfl
  have np : 2∉P := fun h => ((hp 2).mp h).2.1 rfl
  have eqn : n.primeFactors = insert 2 (S ∪ P) := by
    ext p
    simp only [mem_insert,mem_union]
    constructor
    · intro pm
      by_cases b : p=2
      · exact Or.inl b
      · exact Or.inr (classify hn hs hp pm b).symm
    · rintro (rfl|h|h)
      · exact two
      · exact smem h
      · exact ((hp p).mp h).1
  have pprod : (∏ p ∈ P,f p) = ∏ p ∈ P,(1+1/(p:ℚ)) :=
    prod_congr rfl fun p pm => by simp [f,((hp p).mp pm).2.2]
  rw [eqn,prod_insert (by simp [ns,np]),prod_union dis,pprod,←mul_assoc] at whole
  exact whole

theorem gain_bounds {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (height : 64≤n.factorization 2) (four : ∀ z∈S,4≤n.factorization z) :
    (∏ p ∈ P,(1+1/(p:ℚ))) < 2 ∧
    2 ≤ (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*(∏ p ∈ P,(1+1/(p:ℚ))) := by
  let G := ∏ p ∈ P,(1+1/(p:ℚ))
  let F := ∏ z ∈ S,(1+1/(z:ℚ)^n.factorization z)
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  have exactG : (1+1/(2:ℚ)^n.factorization 2)*F*G=2 := gain_identity hn hs hp two
  have f1 : 1≤F := by
    dsimp [F]
    simpa using Finset.prod_le_prod (s:=S) (f:=fun _ : ℕ => (1:ℚ))
      (g:=fun z : ℕ => 1+1/(z:ℚ)^n.factorization z) (fun _ _ => by norm_num)
      (fun z _ => by
        have : (0:ℚ)≤1/(z:ℚ)^n.factorization z := by positivity
        linarith)
  have gpos : 0<G := Finset.prod_pos (fun p _ => by positivity)
  have dy : 1 < 1+1/(2:ℚ)^n.factorization 2 := by
    have : (0:ℚ)<1/(2:ℚ)^n.factorization 2 := by positivity
    linarith
  have bigger : 1 < (1+1/(2:ℚ)^n.factorization 2)*F := by nlinarith
  constructor
  · change G<2
    nlinarith [mul_lt_mul_of_pos_right bigger gpos]
  · have pow2 : (2:ℚ)^64 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) height
    have e2 := one_div_le_one_div_of_le (show (0:ℚ)<2^64 by positivity) pow2
    have zle : F ≤ ∏ z ∈ S,(1+1/(z:ℚ)^4) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z zs
      have pr := ((hs z).mp zs).1
      have zpos : (0:ℚ)<z := by exact_mod_cast pr.pos
      have z1 : (1:ℚ)≤z := by exact_mod_cast pr.one_lt.le
      apply add_le_add_right
      exact one_div_le_one_div_of_le (pow_pos zpos _) (pow_le_pow_right₀ z1 (four z zs))
    exact exactG.ge.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add_right e2 1) zle (by linarith) (by positivity)) gpos.le)

end ForestPhysical


open Finset

/-- A rational gap question about two fixed sets of allowed repeated primes.
P is an arbitrary finite set of simple odd primes. The binary shift has
already consumed 274177 whenever this prime is simple. -/
def H1 : Prop :=
  ∀ (S P : Finset ℕ), (S={274177,67280421310721} ∨ S={137089,67280421310721}) →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p∉S) →
    ({3,5,7,19,31,223} : Finset ℕ) ⊆ P →
    (274177 ∈ P ∨ 274177 ∈ S) →
    (∀ p ∈ P, 274177 ∈ P → ¬ 274177 ∣ p+1) →
    (∀ p ∈ P, ∀ c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈P ∨ c∈S) →
    (∀ p ∈ P, ∀ c ∈ P, ¬c^2∣p+1) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c∣p+1 → c∣q+1 → p=q) →
    (∏ p ∈ P,(1+1/(p:ℚ))) < 2 →
    (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*(∏ p ∈ P,(1+1/(p:ℚ))) < 2

/-- Uniform control of each individual unmarked prime power in the remaining
case. Bounding the product is unnecessary in this hypothesis. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    3 ≤ S.card → 67280421310721 ∈ S → 4 ≤ n.factorization 67280421310721 →
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    ∀ p ∈ M.primeFactors, ¬p∣2^M+1 → p^M.factorization p ≤ A

theorem combine_prime_powers {M B : ℕ} (hm : 0<M)
    (localBound : ∀ p ∈ M.primeFactors, ¬p∣2^M+1 → p^M.factorization p ≤ B) :
    M / M.gcd (2^M+1) ≤ (max B 1)^(B+1) := by
  classical
  let T := M.primeFactors \ (M.primeFactors.filter (fun p => p∣2^M+1))
  have props {p : ℕ} (h : p∈T) : p∈M.primeFactors ∧ ¬p∣2^M+1 := by
    obtain ⟨pm,np⟩ := mem_sdiff.mp h
    exact ⟨pm,fun dp => np (mem_filter.mpr ⟨pm,dp⟩)⟩
  have bounded {p : ℕ} (h : p∈T) : p^M.factorization p ≤ B :=
    localBound p (props h).1 (props h).2
  have incl : T ⊆ range (B+1) := by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors (props h).1
    have e := pr.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors (props h).1)
    have le : p ≤ p^M.factorization p := by
      simpa using Nat.pow_le_pow_right pr.pos (show 1≤M.factorization p by omega)
    exact mem_range.mpr (by have := bounded h; omega)
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.unmarked_quotient hm]
  change (∏ p ∈ T,p^M.factorization p) ≤ _
  calc
    _ ≤ ∏ _p ∈ T,max B 1 := prod_le_prod' (fun _ h => (bounded h).trans (le_max_left B 1))
    _ = (max B 1)^T.card := prod_const _
    _ ≤ (max B 1)^(B+1) := Nat.pow_le_pow_right (by omega)
      (by simpa using card_le_card incl)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.H1 := by
  classical
  intro forest hlocal
  obtain ⟨B,loc⟩ := hlocal
  refine ⟨(max B 1)^(B+1),?_⟩
  intro n hn ns S hs sz adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
  obtain ⟨bq,eq4,fn,et,ef⟩ := TenthArithmetic.exact_anchors hn hs sz h19 dy gap
  by_cases large : 3 ≤ S.card
  · let a := padicValNat 2 n
    let G := a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G,p^a.factorization p
    have pos : 0<M := prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
    exact combine_prime_powers pos
      (loc n hn ns S hs sz adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor large bq eq4)
  · have sc : S.card≤2 := Nat.le_of_lt_succ (lt_of_not_ge large)
    have pair : S={274177,67280421310721} ∨ S={137089,67280421310721} := by
      rcases anchor with hf|ht
      · exact Or.inl (TenthArithmetic.pair_of_small hf bq (by decide) sc)
      · exact Or.inr (TenthArithmetic.pair_of_small ht bq (by decide) sc)
    have four : ∀ z∈S,4≤n.factorization z := by
      intro z hz
      rcases pair with e|e
      · have noT : 137089∉S := by rw [e]; decide
        rw [e] at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ef noT
        · exact eq4
      · have yesT : 137089∈S := by rw [e]; decide
        rw [e] at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact et yesT
        · exact eq4
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    have hp (q : ℕ) : q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1 :=
      mem_filter
    have spec (p : ℕ) (h : p∈P) : p.Prime ∧ p≠2 ∧ p∉S := by
      obtain ⟨pm,odd,one⟩ := (hp p).mp h
      refine ⟨Nat.prime_of_mem_primeFactors pm,odd,fun s => ?_⟩
      have bound := four p s
      rw [one] at bound
      exact (by decide : ¬4≤1) bound
    have hlow (p : ℕ) (hpr : p.Prime) (ho : p≠2) (hd : p∣n) (small : p<1000) : p∈P := by
      have outsider : p∉S := by
        intro inside
        rcases pair with e|e <;> rw [e] at inside <;>
          simp only [mem_insert,mem_singleton] at inside <;>
          rcases inside with rfl|rfl <;> norm_num at small
      exact (ForestPhysical.classify hn hs hp (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.2.ne'⟩) ho).resolve_right outsider
    have fixed : ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
      intro p pm
      simp only [mem_insert,mem_singleton] at pm
      rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hlow 3 (by norm_num) (by decide) h3 (by decide)
      · exact hlow 5 (by norm_num) (by decide) h5 (by decide)
      · exact hlow 7 (by norm_num) (by decide) h7 (by decide)
      · exact hlow 19 (by norm_num) (by decide) h19 (by decide)
      · exact hlow 31 (by norm_num) (by decide) h31 (by decide)
      · exact hlow 223 (by norm_num) (by decide) h223 (by decide)
    have ap : 64 ≤ n.factorization 2 := by
      rw [Nat.factorization_def _ Nat.prime_two, ← dy]
      exact Nat.mod_le _ _
    have seedP := ForestPhysical.classify hn hs hp
      (Nat.mem_primeFactors.mpr ⟨show Nat.Prime 274177 by norm_num,fn,hn.2.ne'⟩) (by decide)
    have blocked (p : ℕ) (pm : p∈P) (fm : 274177∈P) : ¬274177∣p+1 := by
      have twomem : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ((by decide : 0<64).trans_le ap).ne',hn.2.ne'⟩
      apply ForestPhysical.external hn hp pm fm twomem (spec p pm).2.1.symm
      rw [add_comm, Nat.factorization_def _ Nat.prime_two]
      exact TenthArithmetic.fermat_seed dy (by decide)
    obtain ⟨below,above⟩ := ForestPhysical.gain_bounds hn hs hp ap four
    have impossible := forest S P pair spec fixed seedP blocked
      (fun _ pm _ pr odd dv => ForestPhysical.closure hn hs hp pm pr odd dv)
      (fun _ pm _ cm => ForestPhysical.squarefree hn hp pm cm)
      (fun _ pm _ qm _ cm => ForestPhysical.unique_incoming hn hp pm qm cm) below
    exact False.elim ((not_lt_of_ge above) impossible)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2
