import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1

/-! Dyadic sources for two repeated odd primes in the unitary-perfect equation. -/
namespace OMA.SeventeenPartners
open Finset
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n

structure Data (n : ℕ) (S : Finset ℕ) (q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : Kernel n S
  seventeen : 17∈S
  qclass : q%9=5
  uniq : ∀y∈n.primeFactors,y%3=2 → n.factorization y%2=1 → y=q

private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem dyadic_divisor {b e : ℕ} (pos : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  let u := e/2^(e.factorization 2)
  have nd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have eq : 2^(padicValNat 2 e)*u=e := by
    simpa only [u,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,eq] at d

private theorem simple {n q z p : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (pp : p.Prime) (p2 : p≠2) (pn : p∣n) (n17 : p≠17) (nz : p≠z) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' pn
  have small : ¬2≤n.factorization p := by
    intro le
    have ins := (h.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le⟩
    simp [pair,n17,nz] at ins
  omega

private theorem successor {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (rn : r∣n)
    (one : n.factorization r=1) (pp : p.Prime) (p2 : p≠2) (d : p∣r+1) : p∣n :=
  from_component h rp rn pp p2 (by simpa only [one,pow_one] using d)

private theorem exceptional {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (pn : p∣n) (cl : p%3=2) (one : n.factorization p=1) : p=q :=
  h.uniq p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cl (by simp [one])

private theorem square_at_one {n p : ℕ} (hp : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (one : n.factorization p=1) (dv : p^2∣2*n) (odd : p≠2) : False := by
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2
  have bad := (pr.pow_dvd_iff_le_factorization hp.2.ne').mp (cop.dvd_of_dvd_mul_left dv)
  omega


private theorem repeated_mem {n q b : ℕ} {S : Finset ℕ} (h : Data n S q) (hr : b∈S) :
    b.Prime ∧ b∣n := by
  have ⟨bp,_,sq⟩ := (h.kernel b).mp hr
  exact ⟨bp,(dvd_pow_self b (by decide : 2≠0)).trans sq⟩

private theorem first_edge {n q b s p : ℕ} {S : Finset ℕ} (h : Data n S q)
    (hr : b∈S) (phase : padicValNat 2 (n.factorization b)=s)
    (edge : p∣b^(2^s)+1) : p∣b^(n.factorization b)+1 := by
  obtain ⟨pr,d⟩ := repeated_mem h hr
  exact edge.trans (phase ▸ dyadic_divisor (pr.factorization_pos_of_dvd h.perfect.2.ne' d))

private theorem pair_supply {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (yr : y∣r^(n.factorization r)+1) (ys : y∣s^(n.factorization s)+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | s+1 => let r:=residue b m s; (r*r)%m

private theorem residue_eq (b m s : ℕ) : b^(2^s)%m=residue b m s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem phase_mod (b m s : ℕ) : (b^(2^s)+1)%m=(residue b m s+1)%m := by
  rw [Nat.add_mod, residue_eq, Nat.add_mod_mod]

private theorem divides_phase {p b s : ℕ} (cert : (residue b p s+1)%p=0) :
    p∣b^(2^s)+1 := Nat.dvd_of_mod_eq_zero ((phase_mod ..).trans cert)
namespace SeventeenPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end SeventeenPratt


private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime37 : Nat.Prime 37 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime79 : Nat.Prime 79 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime101 : Nat.Prime 101 := by decide +kernel

private theorem prime113 : Nat.Prime 113 := by decide +kernel

private theorem prime131 : Nat.Prime 131 := by decide +kernel

private theorem prime149 : Nat.Prime 149 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime181 : Nat.Prime 181 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime293 : Nat.Prime 293 := by decide +kernel

private theorem prime313 : Nat.Prime 313 := by decide +kernel

private theorem prime359 : Nat.Prime 359 := by decide +kernel

private theorem prime383 : Nat.Prime 383 := by decide +kernel

private theorem prime449 : Nat.Prime 449 := by decide +kernel

private theorem prime479 : Nat.Prime 479 := by decide +kernel

private theorem prime503 : Nat.Prime 503 := by decide +kernel

private theorem prime509 : Nat.Prime 509 := by decide +kernel

private theorem prime641 : Nat.Prime 641 := by decide +kernel

private theorem prime769 : Nat.Prime 769 := by decide +kernel

private theorem prime863 : Nat.Prime 863 := by decide +kernel

private theorem prime1097 : Nat.Prime 1097 := by decide +kernel

private theorem prime1277 : Nat.Prime 1277 := by decide +kernel

private theorem prime1279 : Nat.Prime 1279 := by decide +kernel

private theorem prime1297 : Nat.Prime 1297 := by decide +kernel

private theorem prime2609 : Nat.Prime 2609 := by decide +kernel

private theorem prime3121 : Nat.Prime 3121 := by
  apply SeventeenPratt.certify 3121 7 12 [2,2,2,2,3,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,3,5,13] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=13 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
  · decide +kernel

private theorem prime3769 : Nat.Prime 3769 := by
  apply SeventeenPratt.certify 3769 7 12 [2,2,2,3,157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,3,157] : List ℕ), r=2 ∨ r=3 ∨ r=157 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime157
  · decide +kernel

private theorem prime3833 : Nat.Prime 3833 := by
  apply SeventeenPratt.certify 3833 3 12 [2,2,2,479] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,479] : List ℕ), r=2 ∨ r=479 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime479
  · decide +kernel

private theorem prime7537 : Nat.Prime 7537 := by
  apply SeventeenPratt.certify 7537 7 13 [2,2,2,2,3,157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,3,157] : List ℕ), r=2 ∨ r=3 ∨ r=157 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime157
  · decide +kernel

private theorem prime9461 : Nat.Prime 9461 := by
  apply SeventeenPratt.certify 9461 3 14 [2,2,5,11,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,5,11,43] : List ℕ), r=2 ∨ r=5 ∨ r=11 ∨ r=43 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime43
  · decide +kernel

private theorem prime11489 : Nat.Prime 11489 := by
  apply SeventeenPratt.certify 11489 3 14 [2,2,2,2,2,359] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,359] : List ℕ), r=2 ∨ r=359 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime359
  · decide +kernel

private theorem prime15073 : Nat.Prime 15073 := by
  apply SeventeenPratt.certify 15073 5 14 [2,2,2,2,2,3,157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,3,157] : List ℕ), r=2 ∨ r=3 ∨ r=157 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime157
  · decide +kernel

private theorem prime18049 : Nat.Prime 18049 := by
  apply SeventeenPratt.certify 18049 13 15 [2,2,2,2,2,2,2,3,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,3,47] : List ℕ), r=2 ∨ r=3 ∨ r=47 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime47
  · decide +kernel

private theorem prime19457 : Nat.Prime 19457 := by
  apply SeventeenPratt.certify 19457 3 15 [2,2,2,2,2,2,2,2,2,2,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,19] : List ℕ), r=2 ∨ r=19 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime19
  · decide +kernel

private theorem prime30649 : Nat.Prime 30649 := by
  apply SeventeenPratt.certify 30649 7 15 [2,2,2,3,1277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,3,1277] : List ℕ), r=2 ∨ r=3 ∨ r=1277 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime1277
  · decide +kernel

private theorem prime36097 : Nat.Prime 36097 := by
  apply SeventeenPratt.certify 36097 5 16 [2,2,2,2,2,2,2,2,3,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,3,47] : List ℕ), r=2 ∨ r=3 ∨ r=47 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime47
  · decide +kernel

private theorem prime41761 : Nat.Prime 41761 := by
  apply SeventeenPratt.certify 41761 19 16 [2,2,2,2,2,3,3,5,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,3,3,5,29] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=29 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
  · decide +kernel

private theorem prime151681 : Nat.Prime 151681 := by
  apply SeventeenPratt.certify 151681 11 18 [2,2,2,2,2,2,2,3,5,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,3,5,79] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=79 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime79
  · decide +kernel

private theorem prime170299 : Nat.Prime 170299 := by
  apply SeventeenPratt.certify 170299 2 18 [2,3,3,9461] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,3,3,9461] : List ℕ), r=2 ∨ r=3 ∨ r=9461 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime9461
  · decide +kernel

private theorem prime1021793 : Nat.Prime 1021793 := by
  apply SeventeenPratt.certify 1021793 3 20 [2,2,2,2,2,37,863] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,37,863] : List ℕ), r=2 ∨ r=37 ∨ r=863 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime37
    · exact prime863
  · decide +kernel

private theorem prime1655809 : Nat.Prime 1655809 := by
  apply SeventeenPratt.certify 1655809 31 21 [2,2,2,2,2,2,2,2,2,2,3,7,7,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,3,7,7,11] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=11 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
  · decide +kernel

private theorem prime17273021 : Nat.Prime 17273021 := by
  apply SeventeenPratt.certify 17273021 2 25 [2,2,5,17,101,503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,5,17,101,503] : List ℕ), r=2 ∨ r=5 ∨ r=17 ∨ r=101 ∨ r=503 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime101
    · exact prime503
  · decide +kernel

private theorem prime29423041 : Nat.Prime 29423041 := by
  apply SeventeenPratt.certify 29423041 11 25 [2,2,2,2,2,2,3,5,30649] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,3,5,30649] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=30649 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime30649
  · decide +kernel

private theorem prime89455004423659313 : Nat.Prime 89455004423659313 := by
  apply SeventeenPratt.certify 89455004423659313 3 57 [2,2,2,2,97,1279,2609,17273021] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,97,1279,2609,17273021] : List ℕ), r=2 ∨ r=97 ∨ r=1279 ∨ r=2609 ∨ r=17273021 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime97
    · exact prime1279
    · exact prime2609
    · exact prime17273021
  · decide +kernel

private theorem cert5_13_1 : 13∣5^(2^1)+1 := divides_phase (by decide +kernel)

private theorem cert5_257_7 : 257∣5^(2^7)+1 := divides_phase (by decide +kernel)

private theorem cert5_313_2 : 313∣5^(2^2)+1 := divides_phase (by decide +kernel)

private theorem cert5_641_5 : 641∣5^(2^5)+1 := divides_phase (by decide +kernel)

private theorem cert5_769_6 : 769∣5^(2^6)+1 := divides_phase (by decide +kernel)

private theorem cert5_11489_3 : 11489∣5^(2^3)+1 := divides_phase (by decide +kernel)

private theorem cert5_19457_9 : 19457∣5^(2^9)+1 := divides_phase (by decide +kernel)

private theorem cert5_1655809_8 : 1655809∣5^(2^8)+1 := divides_phase (by decide +kernel)

private theorem cert5_29423041_4 : 29423041∣5^(2^4)+1 := divides_phase (by decide +kernel)

private theorem cert17_41761_2 : 41761∣17^(2^2)+1 := divides_phase (by decide +kernel)

private theorem cert19_5_0 : 5∣19^(2^0)+1 := divides_phase (by decide +kernel)

private theorem cert19_97_4 : 97∣19^(2^4)+1 := divides_phase (by decide +kernel)

private theorem cert19_181_1 : 181∣19^(2^1)+1 := divides_phase (by decide +kernel)

private theorem cert19_257_7 : 257∣19^(2^7)+1 := divides_phase (by decide +kernel)

private theorem cert19_3833_2 : 3833∣19^(2^2)+1 := divides_phase (by decide +kernel)

private theorem cert19_15073_3 : 15073∣19^(2^3)+1 := divides_phase (by decide +kernel)

private theorem cert19_36097_6 : 36097∣19^(2^6)+1 := divides_phase (by decide +kernel)

private theorem cert19_151681_5 : 151681∣19^(2^5)+1 := divides_phase (by decide +kernel)

private theorem cert79_5_0 : 5∣79^(2^0)+1 := divides_phase (by decide +kernel)

private theorem cert79_97_3 : 97∣79^(2^3)+1 := divides_phase (by decide +kernel)

private theorem cert79_257_6 : 257∣79^(2^6)+1 := divides_phase (by decide +kernel)

private theorem cert79_449_5 : 449∣79^(2^5)+1 := divides_phase (by decide +kernel)

private theorem cert79_769_7 : 769∣79^(2^7)+1 := divides_phase (by decide +kernel)

private theorem cert79_1097_2 : 1097∣79^(2^2)+1 := divides_phase (by decide +kernel)

private theorem cert79_3121_1 : 3121∣79^(2^1)+1 := divides_phase (by decide +kernel)

private theorem cert79_1021793_4 : 1021793∣79^(2^4)+1 := divides_phase (by decide +kernel)

private theorem cert157_29_1 : 29∣157^(2^1)+1 := divides_phase (by decide +kernel)

private theorem cert157_79_0 : 79∣157^(2^0)+1 := divides_phase (by decide +kernel)

private theorem cert157_113_2 : 113∣157^(2^2)+1 := divides_phase (by decide +kernel)

private theorem cert157_1297_3 : 1297∣157^(2^3)+1 := divides_phase (by decide +kernel)

private theorem cert41761_19_0 : 19∣41761^(2^0)+1 := divides_phase (by decide +kernel)

private theorem cert41761_157_0 : 157∣41761^(2^0)+1 := divides_phase (by decide +kernel)

private theorem cert41761_293_1 : 293∣41761^(2^1)+1 := divides_phase (by decide +kernel)

private theorem cert41761_89455004423659313_2 : 89455004423659313∣41761^(2^2)+1 := divides_phase (by decide +kernel)
private theorem reject5_1 {n q : ℕ} (h : Data n {17,5} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 5)=1) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_13 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_13_1
  have d13 := from_component h.perfect prime5 d5 prime13 (by decide) e5_13
  have u13 := simple h rfl prime13 (by decide) d13 (by decide) (by decide)
  have e13_7 : 7∣13^(n.factorization 13)+1 := by rw [u13,pow_one]; decide
  have d7 := from_component h.perfect prime13 d13 prime7 (by decide) e13_7
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_7 : 7∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq := pair_supply h.perfect prime13 d13 prime41761 d41761 (by decide) e13_7 e41761_7
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject5_2 {n q : ℕ} (h : Data n {17,5} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 5)=2) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_313 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_313_2
  have d313 := from_component h.perfect prime5 d5 prime313 (by decide) e5_313
  have u313 := simple h rfl prime313 (by decide) d313 (by decide) (by decide)
  have e313_157 : 157∣313^(n.factorization 313)+1 := by rw [u313,pow_one]; decide
  have d157 := from_component h.perfect prime313 d313 prime157 (by decide) e313_157
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_157 : 157∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have u157 := simple h rfl prime157 (by decide) d157 (by decide) (by decide)
  have sq := pair_supply h.perfect prime313 d313 prime41761 d41761 (by decide) e313_157 e41761_157
  exact square_at_one h.perfect prime157 u157 sq (by decide)

private theorem reject5_3 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=3) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_11489 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_11489_3
  have d11489 := from_component h.perfect prime5 d5 prime11489 (by decide) e5_11489
  have u11489 := simple h rfl prime11489 (by decide) d11489 (by decide) (by decide)
  have e11489_383 : 383∣11489^(n.factorization 11489)+1 := by rw [u11489,pow_one]; decide
  have d383 := from_component h.perfect prime11489 d11489 prime383 (by decide) e11489_383
  have u383 := simple h rfl prime383 (by decide) d383 (by decide) (by decide)
  exact (by decide : 383≠11489) ((exceptional h prime383 d383 (by decide) u383).trans (exceptional h prime11489 d11489 (by decide) u11489).symm)

private theorem reject5_4 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=4) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_29423041 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_29423041_4
  have d29423041 := from_component h.perfect prime5 d5 prime29423041 (by decide) e5_29423041
  have u29423041 := simple h rfl prime29423041 (by decide) d29423041 (by decide) (by decide)
  have e29423041_11 : 11∣29423041^(n.factorization 29423041)+1 := by rw [u29423041,pow_one]; decide
  have d11 := from_component h.perfect prime29423041 d29423041 prime11 (by decide) e29423041_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject5_5 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=5) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_641 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_641_5
  have d641 := from_component h.perfect prime5 d5 prime641 (by decide) e5_641
  have u641 := simple h rfl prime641 (by decide) d641 (by decide) (by decide)
  have eq := exceptional h prime641 d641 (by decide) u641
  exact (by decide : 641%9≠5) (eq.symm ▸ h.qclass)

private theorem reject5_6 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=6) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_769 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_769_6
  have d769 := from_component h.perfect prime5 d5 prime769 (by decide) e5_769
  have u769 := simple h rfl prime769 (by decide) d769 (by decide) (by decide)
  have e769_11 : 11∣769^(n.factorization 769)+1 := by rw [u769,pow_one]; decide
  have d11 := from_component h.perfect prime769 d769 prime11 (by decide) e769_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject5_7 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=7) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_257 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_257_7
  have d257 := from_component h.perfect prime5 d5 prime257 (by decide) e5_257
  have u257 := simple h rfl prime257 (by decide) d257 (by decide) (by decide)
  have e257_43 : 43∣257^(n.factorization 257)+1 := by rw [u257,pow_one]; decide
  have d43 := from_component h.perfect prime257 d257 prime43 (by decide) e257_43
  have u43 := simple h rfl prime43 (by decide) d43 (by decide) (by decide)
  have e43_11 : 11∣43^(n.factorization 43)+1 := by rw [u43,pow_one]; decide
  have d11 := from_component h.perfect prime43 d43 prime11 (by decide) e43_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject5_8 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=8) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_1655809 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_1655809_8
  have d1655809 := from_component h.perfect prime5 d5 prime1655809 (by decide) e5_1655809
  have u1655809 := simple h rfl prime1655809 (by decide) d1655809 (by decide) (by decide)
  have e1655809_47 : 47∣1655809^(n.factorization 1655809)+1 := by rw [u1655809,pow_one]; decide
  have d47 := from_component h.perfect prime1655809 d1655809 prime47 (by decide) e1655809_47
  have u47 := simple h rfl prime47 (by decide) d47 (by decide) (by decide)
  have eq := exceptional h prime47 d47 (by decide) u47
  exact (by decide : 47%9≠5) (eq.symm ▸ h.qclass)

private theorem reject5_9 {n q : ℕ} (h : Data n {17,5} q)
    (partner : padicValNat 2 (n.factorization 5)=9) : False := by
  have d5 := (repeated_mem h (by simp : 5∈({17,5}:Finset ℕ))).2
  have e5_19457 := first_edge h (by simp : 5∈({17,5}:Finset ℕ)) partner cert5_19457_9
  have d19457 := from_component h.perfect prime5 d5 prime19457 (by decide) e5_19457
  have u19457 := simple h rfl prime19457 (by decide) d19457 (by decide) (by decide)
  have eq := exceptional h prime19457 d19457 (by decide) u19457
  exact (by decide : 19457%9≠5) (eq.symm ▸ h.qclass)

private theorem reject19_0 {n q : ℕ} (h : Data n {17,19} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 19)=0) : False := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_157 : 157∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d157 := from_component h.perfect prime41761 d41761 prime157 (by decide) e41761_157
  have u157 := simple h rfl prime157 (by decide) d157 (by decide) (by decide)
  have e157_79 : 79∣157^(n.factorization 157)+1 := by rw [u157,pow_one]; decide
  have d79 := from_component h.perfect prime157 d157 prime79 (by decide) e157_79
  have u79 := simple h rfl prime79 (by decide) d79 (by decide) (by decide)
  have e79_5 : 5∣79^(n.factorization 79)+1 := by rw [u79,pow_one]; decide
  have d5 := from_component h.perfect prime79 d79 prime5 (by decide) e79_5
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_5 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_5_0
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have sq := pair_supply h.perfect prime79 d79 prime19 d19 (by decide) e79_5 e19_5
  exact square_at_one h.perfect prime5 u5 sq (by decide)

private theorem reject19_1 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=1) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_181 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_181_1
  have d181 := from_component h.perfect prime19 d19 prime181 (by decide) e19_181
  have u181 := simple h rfl prime181 (by decide) d181 (by decide) (by decide)
  have e181_13 : 13∣181^(n.factorization 181)+1 := by rw [u181,pow_one]; decide
  have d13 := from_component h.perfect prime181 d181 prime13 (by decide) e181_13
  have u13 := simple h rfl prime13 (by decide) d13 (by decide) (by decide)
  have e13_7 : 7∣13^(n.factorization 13)+1 := by rw [u13,pow_one]; decide
  have d7 := from_component h.perfect prime13 d13 prime7 (by decide) e13_7
  have e181_7 : 7∣181^(n.factorization 181)+1 := by rw [u181,pow_one]; decide
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq := pair_supply h.perfect prime13 d13 prime181 d181 (by decide) e13_7 e181_7
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject19_2 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=2) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_3833 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_3833_2
  have d3833 := from_component h.perfect prime19 d19 prime3833 (by decide) e19_3833
  have u3833 := simple h rfl prime3833 (by decide) d3833 (by decide) (by decide)
  have eq := exceptional h prime3833 d3833 (by decide) u3833
  exact (by decide : 3833%9≠5) (eq.symm ▸ h.qclass)

private theorem reject19_3 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=3) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_15073 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_15073_3
  have d15073 := from_component h.perfect prime19 d19 prime15073 (by decide) e19_15073
  have u15073 := simple h rfl prime15073 (by decide) d15073 (by decide) (by decide)
  have e15073_7537 : 7537∣15073^(n.factorization 15073)+1 := by rw [u15073,pow_one]; decide
  have d7537 := from_component h.perfect prime15073 d15073 prime7537 (by decide) e15073_7537
  have u7537 := simple h rfl prime7537 (by decide) d7537 (by decide) (by decide)
  have e7537_3769 : 3769∣7537^(n.factorization 7537)+1 := by rw [u7537,pow_one]; decide
  have d3769 := from_component h.perfect prime7537 d7537 prime3769 (by decide) e7537_3769
  have u3769 := simple h rfl prime3769 (by decide) d3769 (by decide) (by decide)
  have e3769_29 : 29∣3769^(n.factorization 3769)+1 := by rw [u3769,pow_one]; decide
  have d29 := from_component h.perfect prime3769 d3769 prime29 (by decide) e3769_29
  have u29 := simple h rfl prime29 (by decide) d29 (by decide) (by decide)
  have eq := exceptional h prime29 d29 (by decide) u29
  exact (by decide : 29%9≠5) (eq.symm ▸ h.qclass)

private theorem reject19_4 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=4) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_97 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_97_4
  have d97 := from_component h.perfect prime19 d19 prime97 (by decide) e19_97
  have u97 := simple h rfl prime97 (by decide) d97 (by decide) (by decide)
  have e97_7 : 7∣97^(n.factorization 97)+1 := by rw [u97,pow_one]; decide
  have d7 := from_component h.perfect prime97 d97 prime7 (by decide) e97_7
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq : 7^2∣2*n := (by decide : 7^2∣97+1).trans (by simpa only [u97,pow_one,Nat.add_comm] using component h.perfect prime97 d97)
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject19_5 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=5) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_151681 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_151681_5
  have d151681 := from_component h.perfect prime19 d19 prime151681 (by decide) e19_151681
  have u151681 := simple h rfl prime151681 (by decide) d151681 (by decide) (by decide)
  have e151681_149 : 149∣151681^(n.factorization 151681)+1 := by rw [u151681,pow_one]; decide
  have d149 := from_component h.perfect prime151681 d151681 prime149 (by decide) e151681_149
  have e151681_509 : 509∣151681^(n.factorization 151681)+1 := by rw [u151681,pow_one]; decide
  have d509 := from_component h.perfect prime151681 d151681 prime509 (by decide) e151681_509
  have u149 := simple h rfl prime149 (by decide) d149 (by decide) (by decide)
  have u509 := simple h rfl prime509 (by decide) d509 (by decide) (by decide)
  exact (by decide : 149≠509) ((exceptional h prime149 d149 (by decide) u149).trans (exceptional h prime509 d509 (by decide) u509).symm)

private theorem reject19_6 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=6) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_36097 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_36097_6
  have d36097 := from_component h.perfect prime19 d19 prime36097 (by decide) e19_36097
  have u36097 := simple h rfl prime36097 (by decide) d36097 (by decide) (by decide)
  have e36097_18049 : 18049∣36097^(n.factorization 36097)+1 := by rw [u36097,pow_one]; decide
  have d18049 := from_component h.perfect prime36097 d36097 prime18049 (by decide) e36097_18049
  have u18049 := simple h rfl prime18049 (by decide) d18049 (by decide) (by decide)
  have e18049_5 : 5∣18049^(n.factorization 18049)+1 := by rw [u18049,pow_one]; decide
  have d5 := from_component h.perfect prime18049 d18049 prime5 (by decide) e18049_5
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have sq : 5^2∣2*n := (by decide : 5^2∣18049+1).trans (by simpa only [u18049,pow_one,Nat.add_comm] using component h.perfect prime18049 d18049)
  exact square_at_one h.perfect prime5 u5 sq (by decide)

private theorem reject19_7 {n q : ℕ} (h : Data n {17,19} q)
    (partner : padicValNat 2 (n.factorization 19)=7) : False := by
  have d19 := (repeated_mem h (by simp : 19∈({17,19}:Finset ℕ))).2
  have e19_257 := first_edge h (by simp : 19∈({17,19}:Finset ℕ)) partner cert19_257_7
  have d257 := from_component h.perfect prime19 d19 prime257 (by decide) e19_257
  have u257 := simple h rfl prime257 (by decide) d257 (by decide) (by decide)
  have e257_43 : 43∣257^(n.factorization 257)+1 := by rw [u257,pow_one]; decide
  have d43 := from_component h.perfect prime257 d257 prime43 (by decide) e257_43
  have u43 := simple h rfl prime43 (by decide) d43 (by decide) (by decide)
  have e43_11 : 11∣43^(n.factorization 43)+1 := by rw [u43,pow_one]; decide
  have d11 := from_component h.perfect prime43 d43 prime11 (by decide) e43_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject79_0 {n q : ℕ} (h : Data n {17,79} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 79)=0) : False := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_19 : 19∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d19 := from_component h.perfect prime41761 d41761 prime19 (by decide) e41761_19
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have e19_5 : 5∣19^(n.factorization 19)+1 := by rw [u19,pow_one]; decide
  have d5 := from_component h.perfect prime19 d19 prime5 (by decide) e19_5
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_5 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_5_0
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have sq := pair_supply h.perfect prime19 d19 prime79 d79 (by decide) e19_5 e79_5
  exact square_at_one h.perfect prime5 u5 sq (by decide)

private theorem reject79_1 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=1) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_3121 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_3121_1
  have d3121 := from_component h.perfect prime79 d79 prime3121 (by decide) e79_3121
  have u3121 := simple h rfl prime3121 (by decide) d3121 (by decide) (by decide)
  have e3121_223 : 223∣3121^(n.factorization 3121)+1 := by rw [u3121,pow_one]; decide
  have d223 := from_component h.perfect prime3121 d3121 prime223 (by decide) e3121_223
  have u223 := simple h rfl prime223 (by decide) d223 (by decide) (by decide)
  have e223_7 : 7∣223^(n.factorization 223)+1 := by rw [u223,pow_one]; decide
  have d7 := from_component h.perfect prime223 d223 prime7 (by decide) e223_7
  have e3121_7 : 7∣3121^(n.factorization 3121)+1 := by rw [u3121,pow_one]; decide
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq := pair_supply h.perfect prime223 d223 prime3121 d3121 (by decide) e223_7 e3121_7
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject79_2 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=2) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_1097 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_1097_2
  have d1097 := from_component h.perfect prime79 d79 prime1097 (by decide) e79_1097
  have u1097 := simple h rfl prime1097 (by decide) d1097 (by decide) (by decide)
  have eq := exceptional h prime1097 d1097 (by decide) u1097
  exact (by decide : 1097%9≠5) (eq.symm ▸ h.qclass)

private theorem reject79_3 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=3) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_97 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_97_3
  have d97 := from_component h.perfect prime79 d79 prime97 (by decide) e79_97
  have u97 := simple h rfl prime97 (by decide) d97 (by decide) (by decide)
  have e97_7 : 7∣97^(n.factorization 97)+1 := by rw [u97,pow_one]; decide
  have d7 := from_component h.perfect prime97 d97 prime7 (by decide) e97_7
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq : 7^2∣2*n := (by decide : 7^2∣97+1).trans (by simpa only [u97,pow_one,Nat.add_comm] using component h.perfect prime97 d97)
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject79_4 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=4) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_1021793 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_1021793_4
  have d1021793 := from_component h.perfect prime79 d79 prime1021793 (by decide) e79_1021793
  have u1021793 := simple h rfl prime1021793 (by decide) d1021793 (by decide) (by decide)
  have e1021793_170299 : 170299∣1021793^(n.factorization 1021793)+1 := by rw [u1021793,pow_one]; decide
  have d170299 := from_component h.perfect prime1021793 d1021793 prime170299 (by decide) e1021793_170299
  have u170299 := simple h rfl prime170299 (by decide) d170299 (by decide) (by decide)
  have e170299_131 : 131∣170299^(n.factorization 170299)+1 := by rw [u170299,pow_one]; decide
  have d131 := from_component h.perfect prime170299 d170299 prime131 (by decide) e170299_131
  have u131 := simple h rfl prime131 (by decide) d131 (by decide) (by decide)
  exact (by decide : 131≠1021793) ((exceptional h prime131 d131 (by decide) u131).trans (exceptional h prime1021793 d1021793 (by decide) u1021793).symm)

private theorem reject79_5 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=5) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_449 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_449_5
  have d449 := from_component h.perfect prime79 d79 prime449 (by decide) e79_449
  have u449 := simple h rfl prime449 (by decide) d449 (by decide) (by decide)
  have eq := exceptional h prime449 d449 (by decide) u449
  exact (by decide : 449%9≠5) (eq.symm ▸ h.qclass)

private theorem reject79_6 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=6) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_257 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_257_6
  have d257 := from_component h.perfect prime79 d79 prime257 (by decide) e79_257
  have u257 := simple h rfl prime257 (by decide) d257 (by decide) (by decide)
  have e257_43 : 43∣257^(n.factorization 257)+1 := by rw [u257,pow_one]; decide
  have d43 := from_component h.perfect prime257 d257 prime43 (by decide) e257_43
  have u43 := simple h rfl prime43 (by decide) d43 (by decide) (by decide)
  have e43_11 : 11∣43^(n.factorization 43)+1 := by rw [u43,pow_one]; decide
  have d11 := from_component h.perfect prime43 d43 prime11 (by decide) e43_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject79_7 {n q : ℕ} (h : Data n {17,79} q)
    (partner : padicValNat 2 (n.factorization 79)=7) : False := by
  have d79 := (repeated_mem h (by simp : 79∈({17,79}:Finset ℕ))).2
  have e79_769 := first_edge h (by simp : 79∈({17,79}:Finset ℕ)) partner cert79_769_7
  have d769 := from_component h.perfect prime79 d79 prime769 (by decide) e79_769
  have u769 := simple h rfl prime769 (by decide) d769 (by decide) (by decide)
  have e769_11 : 11∣769^(n.factorization 769)+1 := by rw [u769,pow_one]; decide
  have d11 := from_component h.perfect prime769 d769 prime11 (by decide) e769_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject157_0 {n q : ℕ} (h : Data n {17,157} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 157)=0) : False := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_19 : 19∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d19 := from_component h.perfect prime41761 d41761 prime19 (by decide) e41761_19
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have e19_5 : 5∣19^(n.factorization 19)+1 := by rw [u19,pow_one]; decide
  have d5 := from_component h.perfect prime19 d19 prime5 (by decide) e19_5
  have d157 := (repeated_mem h (by simp : 157∈({17,157}:Finset ℕ))).2
  have e157_79 := first_edge h (by simp : 157∈({17,157}:Finset ℕ)) partner cert157_79_0
  have d79 := from_component h.perfect prime157 d157 prime79 (by decide) e157_79
  have u79 := simple h rfl prime79 (by decide) d79 (by decide) (by decide)
  have e79_5 : 5∣79^(n.factorization 79)+1 := by rw [u79,pow_one]; decide
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have sq := pair_supply h.perfect prime19 d19 prime79 d79 (by decide) e19_5 e79_5
  exact square_at_one h.perfect prime5 u5 sq (by decide)

private theorem reject157_1 {n q : ℕ} (h : Data n {17,157} q)
    (partner : padicValNat 2 (n.factorization 157)=1) : False := by
  have d157 := (repeated_mem h (by simp : 157∈({17,157}:Finset ℕ))).2
  have e157_29 := first_edge h (by simp : 157∈({17,157}:Finset ℕ)) partner cert157_29_1
  have d29 := from_component h.perfect prime157 d157 prime29 (by decide) e157_29
  have u29 := simple h rfl prime29 (by decide) d29 (by decide) (by decide)
  have eq := exceptional h prime29 d29 (by decide) u29
  exact (by decide : 29%9≠5) (eq.symm ▸ h.qclass)

private theorem reject157_2 {n q : ℕ} (h : Data n {17,157} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (partner : padicValNat 2 (n.factorization 157)=2) : False := by
  have d157 := (repeated_mem h (by simp : 157∈({17,157}:Finset ℕ))).2
  have e157_113 := first_edge h (by simp : 157∈({17,157}:Finset ℕ)) partner cert157_113_2
  have d113 := from_component h.perfect prime157 d157 prime113 (by decide) e157_113
  have u113 := simple h rfl prime113 (by decide) d113 (by decide) (by decide)
  have e113_19 : 19∣113^(n.factorization 113)+1 := by rw [u113,pow_one]; decide
  have d19 := from_component h.perfect prime113 d113 prime19 (by decide) e113_19
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_19 : 19∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have sq := pair_supply h.perfect prime113 d113 prime41761 d41761 (by decide) e113_19 e41761_19
  exact square_at_one h.perfect prime19 u19 sq (by decide)

private theorem reject157_3 {n q : ℕ} (h : Data n {17,157} q)
    (partner : padicValNat 2 (n.factorization 157)=3) : False := by
  have d157 := (repeated_mem h (by simp : 157∈({17,157}:Finset ℕ))).2
  have e157_1297 := first_edge h (by simp : 157∈({17,157}:Finset ℕ)) partner cert157_1297_3
  have d1297 := from_component h.perfect prime157 d157 prime1297 (by decide) e157_1297
  have u1297 := simple h rfl prime1297 (by decide) d1297 (by decide) (by decide)
  have e1297_11 : 11∣1297^(n.factorization 1297)+1 := by rw [u1297,pow_one]; decide
  have d11 := from_component h.perfect prime1297 d1297 prime11 (by decide) e1297_11
  have u11 := simple h rfl prime11 (by decide) d11 (by decide) (by decide)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

private theorem reject41761_0 {n q : ℕ} (h : Data n {17,41761} q)
    (partner : padicValNat 2 (n.factorization 41761)=0) : False := by
  have d41761 := (repeated_mem h (by simp : 41761∈({17,41761}:Finset ℕ))).2
  have e41761_157 := first_edge h (by simp : 41761∈({17,41761}:Finset ℕ)) partner cert41761_157_0
  have d157 := from_component h.perfect prime41761 d41761 prime157 (by decide) e41761_157
  have u157 := simple h rfl prime157 (by decide) d157 (by decide) (by decide)
  have e157_79 : 79∣157^(n.factorization 157)+1 := by rw [u157,pow_one]; decide
  have d79 := from_component h.perfect prime157 d157 prime79 (by decide) e157_79
  have u79 := simple h rfl prime79 (by decide) d79 (by decide) (by decide)
  have e79_5 : 5∣79^(n.factorization 79)+1 := by rw [u79,pow_one]; decide
  have d5 := from_component h.perfect prime79 d79 prime5 (by decide) e79_5
  have e41761_19 := first_edge h (by simp : 41761∈({17,41761}:Finset ℕ)) partner cert41761_19_0
  have d19 := from_component h.perfect prime41761 d41761 prime19 (by decide) e41761_19
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have e19_5 : 5∣19^(n.factorization 19)+1 := by rw [u19,pow_one]; decide
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have sq := pair_supply h.perfect prime79 d79 prime19 d19 (by decide) e79_5 e19_5
  exact square_at_one h.perfect prime5 u5 sq (by decide)

private theorem reject41761_1 {n q : ℕ} (h : Data n {17,41761} q)
    (partner : padicValNat 2 (n.factorization 41761)=1) : False := by
  have d41761 := (repeated_mem h (by simp : 41761∈({17,41761}:Finset ℕ))).2
  have e41761_293 := first_edge h (by simp : 41761∈({17,41761}:Finset ℕ)) partner cert41761_293_1
  have d293 := from_component h.perfect prime41761 d41761 prime293 (by decide) e41761_293
  have u293 := simple h rfl prime293 (by decide) d293 (by decide) (by decide)
  have e293_7 : 7∣293^(n.factorization 293)+1 := by rw [u293,pow_one]; decide
  have d7 := from_component h.perfect prime293 d293 prime7 (by decide) e293_7
  have u7 := simple h rfl prime7 (by decide) d7 (by decide) (by decide)
  have sq : 7^2∣2*n := (by decide : 7^2∣293+1).trans (by simpa only [u293,pow_one,Nat.add_comm] using component h.perfect prime293 d293)
  exact square_at_one h.perfect prime7 u7 sq (by decide)

private theorem reject41761_2 {n q : ℕ} (h : Data n {17,41761} q)
    (partner : padicValNat 2 (n.factorization 41761)=2) : False := by
  have d41761 := (repeated_mem h (by simp : 41761∈({17,41761}:Finset ℕ))).2
  have e41761_89455004423659313 := first_edge h (by simp : 41761∈({17,41761}:Finset ℕ)) partner cert41761_89455004423659313_2
  have d89455004423659313 := from_component h.perfect prime41761 d41761 prime89455004423659313 (by decide) e41761_89455004423659313
  have u89455004423659313 := simple h rfl prime89455004423659313 (by decide) d89455004423659313 (by decide) (by decide)
  have eq := exceptional h prime89455004423659313 d89455004423659313 (by decide) u89455004423659313
  exact (by decide : 89455004423659313%9≠5) (eq.symm ▸ h.qclass)

private theorem fix19 {n q : ℕ} (h : Data n {17,19} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : q=5 := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_157 : 157∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d157 := from_component h.perfect prime41761 d41761 prime157 (by decide) e41761_157
  have u157 := simple h rfl prime157 (by decide) d157 (by decide) (by decide)
  have e157_79 : 79∣157^(n.factorization 157)+1 := by rw [u157,pow_one]; decide
  have d79 := from_component h.perfect prime157 d157 prime79 (by decide) e157_79
  have u79 := simple h rfl prime79 (by decide) d79 (by decide) (by decide)
  have e79_5 : 5∣79^(n.factorization 79)+1 := by rw [u79,pow_one]; decide
  have d5 := from_component h.perfect prime79 d79 prime5 (by decide) e79_5
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have eq := exceptional h prime5 d5 (by decide) u5
  exact eq.symm

private theorem fix79 {n q : ℕ} (h : Data n {17,79} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : q=5 := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_19 : 19∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d19 := from_component h.perfect prime41761 d41761 prime19 (by decide) e41761_19
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have e19_5 : 5∣19^(n.factorization 19)+1 := by rw [u19,pow_one]; decide
  have d5 := from_component h.perfect prime19 d19 prime5 (by decide) e19_5
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have eq := exceptional h prime5 d5 (by decide) u5
  exact eq.symm

private theorem fix157 {n q : ℕ} (h : Data n {17,157} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : q=5 := by
  have d17 := (repeated_mem h h.seventeen).2
  have e17_41761 := first_edge h h.seventeen phase cert17_41761_2
  have d41761 := from_component h.perfect prime17 d17 prime41761 (by decide) e17_41761
  have u41761 := simple h rfl prime41761 (by decide) d41761 (by decide) (by decide)
  have e41761_19 : 19∣41761^(n.factorization 41761)+1 := by rw [u41761,pow_one]; decide
  have d19 := from_component h.perfect prime41761 d41761 prime19 (by decide) e41761_19
  have u19 := simple h rfl prime19 (by decide) d19 (by decide) (by decide)
  have e19_5 : 5∣19^(n.factorization 19)+1 := by rw [u19,pow_one]; decide
  have d5 := from_component h.perfect prime19 d19 prime5 (by decide) e19_5
  have u5 := simple h rfl prime5 (by decide) d5 (by decide) (by decide)
  have eq := exceptional h prime5 d5 (by decide) u5
  exact eq.symm

private theorem reject5_0 {n q : ℕ} (h : Data n {17,5} q)
    (qone : n.factorization q=1) (partner : padicValNat 2 (n.factorization 5)=0) : False := by
  have ⟨pr,d⟩ := repeated_mem h (b:=5) (by simp)
  have pos := pr.factorization_pos_of_dvd h.perfect.2.ne' d
  have odd : n.factorization 5%2=1 := by
    by_contra! bad
    have ev : 2∣n.factorization 5 := Nat.dvd_of_mod_eq_zero (by omega)
    have lo := one_le_padicValNat_of_dvd pos.ne' ev
    omega
  have eq := h.uniq 5 (Nat.mem_primeFactors.mpr ⟨pr,d,h.perfect.2.ne'⟩) (by decide) odd
  have two := (pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ((h.kernel 5).mp (by simp)).2.2
  rw [←eq] at qone
  omega

private theorem floor5 {n q : ℕ} (h : Data n {17,5} q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (qone : n.factorization q=1) : 10≤padicValNat 2 (n.factorization 5) := by
  by_contra! small
  generalize hh : padicValNat 2 (n.factorization 5)=t at small
  interval_cases t
  · exact reject5_0 h qone hh
  · exact reject5_1 h phase hh
  · exact reject5_2 h phase hh
  · exact reject5_3 h hh
  · exact reject5_4 h hh
  · exact reject5_5 h hh
  · exact reject5_6 h hh
  · exact reject5_7 h hh
  · exact reject5_8 h hh
  · exact reject5_9 h hh

private theorem floor19 {n q : ℕ} (h : Data n {17,19} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : 8≤padicValNat 2 (n.factorization 19) := by
  by_contra! small
  generalize hh : padicValNat 2 (n.factorization 19)=t at small
  interval_cases t
  · exact reject19_0 h phase hh
  · exact reject19_1 h hh
  · exact reject19_2 h hh
  · exact reject19_3 h hh
  · exact reject19_4 h hh
  · exact reject19_5 h hh
  · exact reject19_6 h hh
  · exact reject19_7 h hh

private theorem floor79 {n q : ℕ} (h : Data n {17,79} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : 8≤padicValNat 2 (n.factorization 79) := by
  by_contra! small
  generalize hh : padicValNat 2 (n.factorization 79)=t at small
  interval_cases t
  · exact reject79_0 h phase hh
  · exact reject79_1 h hh
  · exact reject79_2 h hh
  · exact reject79_3 h hh
  · exact reject79_4 h hh
  · exact reject79_5 h hh
  · exact reject79_6 h hh
  · exact reject79_7 h hh

private theorem floor157 {n q : ℕ} (h : Data n {17,157} q)
    (phase : padicValNat 2 (n.factorization 17)=2) : 4≤padicValNat 2 (n.factorization 157) := by
  by_contra! small
  generalize hh : padicValNat 2 (n.factorization 157)=t at small
  interval_cases t
  · exact reject157_0 h phase hh
  · exact reject157_1 h hh
  · exact reject157_2 h phase hh
  · exact reject157_3 h hh

private theorem floor41761 {n q : ℕ} (h : Data n {17,41761} q) : 3≤padicValNat 2 (n.factorization 41761) := by
  by_contra! small
  generalize hh : padicValNat 2 (n.factorization 41761)=t at small
  interval_cases t
  · exact reject41761_0 h hh
  · exact reject41761_1 h hh
  · exact reject41761_2 h hh

theorem phase_two {n z q : ℕ} (h : Data n {17,z} q)
    (one : n.factorization q=1) (phase : padicValNat 2 (n.factorization 17)=2)
    (cases : z∈({5,19,79,157,41761}:Finset ℕ)) :
    (if z=5 then 10 else if z=19 ∨ z=79 then 8 else if z=157 then 4 else 3)≤padicValNat 2 (n.factorization z) ∧
      (z∈({19,79,157}:Finset ℕ) → q=5) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by simpa using floor5 h phase one,fun m => False.elim ((by decide : 5∉({19,79,157}:Finset ℕ)) m)⟩
  · exact ⟨by simpa using floor19 h phase,fun _ => fix19 h phase⟩
  · exact ⟨by simpa using floor79 h phase,fun _ => fix79 h phase⟩
  · exact ⟨by simpa using floor157 h phase,fun _ => fix157 h phase⟩
  · exact ⟨by simpa using floor41761 h,fun m => False.elim ((by decide : 41761∉({19,79,157}:Finset ℕ)) m)⟩

end OMA.SeventeenPartners

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro n z q s hn ker q9 one unq phase cases
  exact OMA.SeventeenPartners.phase_two ⟨hn,ker,by simp,q9,unq⟩ one phase cases
