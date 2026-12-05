import FormalConjectures.ErdosProblems.«1142»
import Mathlib
/-! An exact finite-sieve criterion for Erdős 1142.

At prime cutoff B, inspect every required positive shift n−2^k. Reject it
when it has a prime divisor at most B distinct from the shift itself.
Candidates have at least eight ones in binary. A period-36 argument proves
this necessary for every sufficiently large solution. The final equivalence
identifies exactly the remaining boundedness assertion. The theorem below proves the
CRT hypothesis H1: arbitrarily large odd multiples of every chosen odd prime
can simultaneously end in eight binary ones. In particular no fixed prime
cutoff can suffice to exclude all candidates.

The remaining condition H2 is boundedness, for each lower search bound, of
the least surviving candidate as B increases. A cutoff equal to the alleged
upper search bound decides primality of every tested shift. -/
namespace OMA.R_Erdos1142_erdos_1142_R2
open Erdos1142 Finset

/-- Any finite collection of odd prime obstructions can be avoided arbitrarily
far out, with the last eight binary digits all equal to one. -/
def H1 : Prop := ∀ L B : ℕ, ∃ n ≥ L, n ≡ 255 [MOD 256] ∧
  ∀ p : ℕ, p.Prime → p≠2 → p≤B → p ∣ n

/-- For each starting point the least surviving candidate stays bounded as
the prime-divisor cutoff grows. The candidate tests all required shifts;
a prime divisor equal to the entire difference is expressly permitted. -/
def H2 : Prop := ∀ L : ℕ, ∃ U : ℕ, ∀ B : ℕ,
  sInf {n : ℕ | L≤n ∧ 8≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤B → p ∣ n-2^k → n-2^k=p} ≤ U

theorem finite_sieve_unbounded : H1 := by
  intro L B
  let I := (range (B+1)).filter fun p : ℕ => p.Prime ∧ p≠2
  let Q := ∏ p ∈ I, p
  have qpos : 0<Q := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have co2 : Nat.Coprime 2 Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have ph := (mem_filter.mp hp).2
    exact (Nat.coprime_primes Nat.prime_two ph.1).mpr (Ne.symm ph.2)
  have co : Nat.Coprime 256 Q := by
    change Nat.Coprime (2^8) Q
    exact co2.pow_left _
  obtain ⟨r,hr,hq⟩ := Nat.chineseRemainder co 255 0
  let z := 256*Q*L+r
  have zl : L≤z := by
    dsimp [z]
    have one : 1≤256*Q := by omega
    have le := Nat.mul_le_mul_right L one
    omega
  have z256 : z ≡ r [MOD 256] := by
    symm
    apply (Nat.modEq_iff_dvd' (show r≤z by dsimp [z]; omega)).mpr
    dsimp [z]
    simpa only [Nat.add_sub_cancel] using dvd_mul_of_dvd_left (dvd_mul_right 256 Q) L
  have zQ : Q ∣ z := by
    have rd := Nat.modEq_zero_iff_dvd.mp hq
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left Q 256) L) rd
  refine ⟨z,zl,z256.trans hr,?_⟩
  intro p pp p2 pB
  exact (dvd_prod_of_mem id (show p∈I from mem_filter.mpr ⟨mem_range.mpr (by omega),pp,p2⟩)).trans zQ

private theorem many_digits {n : ℕ} (h : n ≡ 255 [MOD 256]) : 8≤n.bitIndices.length := by
  have rem : n%256=255 := h
  have nn : n=256*(n/256)+255 := by omega
  let a := n/256
  have eq : n=2*(2*(2*(2*(2*(2*(2*(2*a+1)+1)+1)+1)+1)+1)+1)+1 := by
    calc n=256*a+255 := nn
         _ = _ := by ring
  rw [eq]
  simp only [Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
  omega

private theorem many_digits_ne_one {n k : ℕ} (six : 8≤n.bitIndices.length) (hk : 0<k)
    (ht : 2^k<n) : n-2^k≠1 := by
  intro no
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have eq : n=2*2^i+1 := by rw [pow_succ,Nat.mul_comm] at ht no; omega
  rw [eq,Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_pow] at six
  simp at six

theorem main : H1 → H2 → type_of% @Erdos1142.erdos_1142 := by
  intro h₁ h₂
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  let L := max (K+1) 3
  obtain ⟨U,hU⟩ := h₂ L
  let A := {n : ℕ | L≤n ∧ 8≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤U → p ∣ n-2^k → n-2^k=p}
  have ne : A.Nonempty := by
    obtain ⟨n,hn,mod,primes⟩ := h₁ L U
    refine ⟨n,hn,many_digits mod,?_⟩
    intro k p hk ht hp pU dvd
    have congr : 2^k ≡ n [MOD p] := (Nat.modEq_iff_dvd' ht.le).mpr dvd
    have odd : n ≡ 255 [MOD 2] := mod.of_dvd (by decide)
    have peq : p=2 := by
      by_contra p2
      have pn := primes p hp p2 pU
      have dp := Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr pn))
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dp))
    subst p
    have ev : 2^k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact False.elim ((by decide : ¬0≡255 [MOD 2]) (ev.symm.trans (congr.trans odd)))
  let z := sInf A
  have hz : z∈A := Nat.sInf_mem ne
  have upper : z≤U := hU U
  obtain ⟨zl,six,pass⟩ := hz
  have high : K<z := (lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)).trans_le zl
  have z3 : 3≤z := (le_max_right _ _).trans zl
  refine ⟨z,⟨by omega,?_⟩,high⟩
  intro k hk ht
  let w := z-2^k
  have wp : 0<w := Nat.sub_pos_of_lt ht
  have wn : w≠1 := many_digits_ne_one six hk ht
  have prime := Nat.minFac_prime wn
  have le : w.minFac≤U := (Nat.le_of_dvd wp (Nat.minFac_dvd _)).trans ((Nat.sub_le _ _).trans upper)
  have eq := pass k w.minFac hk ht prime le (Nat.minFac_dvd w)
  change w=w.minFac at eq
  change w.Prime
  rw [eq]
  exact prime


private theorem residue {n p e : ℕ} (h : Erdos1142Prop n) (hp : 1 < p)
    (he : 0 < e) (hl : 2^e+p<n) : ¬ n ≡ 2^e [MOD p] := by
  intro cong
  have prime := h.2 e he (by omega)
  have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
  rcases prime.eq_one_or_self_of_dvd p dvd with h|h <;> omega

/-- Every power of two, even a future power, is excluded modulo any prime
whose entire exponent period can already be tested strictly below n. -/
theorem avoids_power {n p : ℕ} (h : Erdos1142Prop n) (hp : p.Prime)
    (size : 2^(p-1)+p<n) (k : ℕ) (hk : 0 < k) : ¬ n ≡ 2^k [MOD p] := by
  intro cong
  by_cases two : p=2
  · subst p
    have even : 2^k ≡ 0 [MOD 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact residue h (p:=2) (e:=1) (by decide) (by decide) (by simpa using size)
      (cong.trans (even.trans (by decide : 0 ≡ 2^1 [MOD 2])))
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm two)
  let r := k % (p-1)
  have ht : 2^k ≡ 2^r [MOD p] := by
    change 2^k%p = 2^r%p
    simpa only [r,Nat.totient_prime hp] using
      (Nat.pow_totient_mod (x:=2) (k:=k) hp.one_lt cp)
  have pos := hp.one_lt
  have small : r < p-1 := Nat.mod_lt _ (by omega)
  by_cases hz : r=0
  · have e : 2^r ≡ 2^(p-1) [MOD p] := by
      simpa only [hz,pow_zero] using (Nat.ModEq.pow_card_sub_one_eq_one hp cp).symm
    exact residue h hp.one_lt (by omega) size (cong.trans (ht.trans e))
  · have le : (2:ℕ)^r ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) small.le
    exact residue h hp.one_lt (by omega : 0<r) (by omega) (cong.trans ht)

private theorem forced_eleven {n : ℕ} (h : Erdos1142Prop n) (size : 1035<n) : 11 ∣ n := by
  by_contra hn
  have nonzero : n%11 ≠ 0 := fun z => hn (Nat.dvd_of_mod_eq_zero z)
  have cover : ∀ a : Fin 11, a.val ≠ 0 → ∃ e : Fin 11, 0<e.val ∧ a.val=2^e.val%11 := by decide
  obtain ⟨e,he,mod⟩ := cover ⟨n%11,Nat.mod_lt _ (by decide)⟩ nonzero
  exact avoids_power h (by decide : Nat.Prime 11) (by norm_num; omega) e he mod

/-- No Mersenne number 2^k−1 with k≥11 has the Erdős 1142 property. -/
theorem not_mersenne {n k : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (hn : n+1=2^k) : False := by
  have low : (2:ℕ)^11 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have div := forced_eleven h (by norm_num at low; omega)
  have mod : 2^k%11=1 := by rw [←hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  have period : 2^k%11=2^(k%10)%11 := by
    simpa only [show Nat.totient 11=10 from by decide] using
      (Nat.pow_totient_mod (x:=2) (k:=k) (n:=11) (by decide) (by decide))
  have order : ∀ j : Fin 10, 2^j.val%11=1 → j.val=0 := by decide
  have ten : 10 ∣ k := Nat.dvd_of_mod_eq_zero
    (order ⟨k%10,Nat.mod_lt _ (by decide)⟩ (period.symm.trans mod))
  obtain ⟨t,kt⟩ := (show 5 ∣ k from (by decide : 5 ∣ 10).trans ten)
  have tp : 1 ≤ t := by omega
  let x := 2^t
  have xlow : 2≤x := by simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) tp
  let y := x-2
  have xy : x=y+2 := by dsimp [y]; omega
  let a := y^2+3*y+3
  let b := y^3+6*y^2+11*y+5
  have fa : 1<a := by dsimp [a]; omega
  have fb : 1<b := by dsimp [b]; omega
  have fac : a*b+x^4+1=x^5 := by rw [xy]; dsimp [a,b]; ring
  have fifth : n+1=x^5 := by rw [hn,kt]; dsimp [x]; rw [←pow_mul, Nat.mul_comm t 5]
  have fourth : 2^(4*t)=x^4 := by dsimp [x]; rw [←pow_mul,Nat.mul_comm t 4]
  have ab : a<a*b := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left fb (by omega : 0<a)
  have pr := h.2 (4*t) (by omega) (by omega)
  rw [show n-2^(4*t)=a*b from by omega] at pr
  rcases pr.eq_one_or_self_of_dvd a (dvd_mul_right a b) with eq|eq <;> omega

private theorem dyadic_scale (k : ℕ) (hk : 11 ≤ k) : k^2+k+2 < (2:ℕ)^(k-1) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : (2:ℕ)^k=2^(k-1)*2 := by
      calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
           _ = _ := pow_succ _ _
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_left k hk]

/-- In the full quadratic neighborhood of 2^k, either sign of the offset
must be an odd prime exceeding k. This is uniform in the dyadic exponent. -/
theorem quadratic_offset {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (bound : d≤k^2)
    (loc : n+d=2^k ∨ 2^k+d=n) : d.Prime ∧ k<d := by
  have power : (2:ℕ)^k=2^(k-1)*2 := by
    calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
         _ = _ := pow_succ _ _
  have hl := dyadic_scale k hk
  have far : 2^(k-1)+k<n := by rcases loc with eq|eq <;> omega
  have excluded (q : ℕ) (hq : q.Prime) (qk : q≤k) (qd : q ∣ d) : False := by
    have ple : (2:ℕ)^(q-1) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    apply avoids_power h hq (by omega) k (by omega)
    rcases loc with minus|plus
    · have m : n ≡ n+d [MOD q] := Nat.left_modEq_add_iff.mpr qd
      rwa [minus] at m
    · rw [←plus]
      exact (Nat.left_modEq_add_iff.mpr qd).symm
  have dz : d≠0 := by intro zd; exact excluded 2 Nat.prime_two (by omega) (by simp [zd])
  have dneone : d≠1 := by
    rintro rfl
    rcases loc with minus|plus
    · exact not_mersenne h hk minus
    · have pr := h.2 k (by omega) (by omega)
      rw [show n-2^k=1 from by omega] at pr
      exact Nat.not_prime_one pr
  have mp := Nat.minFac_prime dneone
  have rough : k < d.minFac := lt_of_not_ge (fun le => excluded d.minFac mp le (Nat.minFac_dvd _))
  have kd : k<d := rough.trans_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _))
  refine ⟨?_,kd⟩
  by_contra comp
  have square := Nat.minFac_sq_le_self (by omega : 0<d) comp
  have strict := Nat.pow_lt_pow_left rough (by decide : 2≠0)
  omega

theorem no_dyadic_band {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (small : d≤k)
    (loc : n+d=2^k ∨ 2^k+d=n) : False := by
  have bound : d≤k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  exact (Nat.not_lt.mpr small) (quadratic_offset h hk bound loc).2

private theorem double_square_below_half_power (k : ℕ) (hk : 11≤k) : 2*k^2 < (2:ℕ)^(k-1) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have eu : (2:ℕ)^k=2^(k-1)*2 := by
      calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
           _ = _ := pow_succ _ _
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_left k hk]

/-- Every positive multiplicative period of 2 modulo the offset is at least k. -/
theorem offset_order {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (bound : d≤k^2)
    (loc : n+d=2^k ∨ 2^k+d=n) : k ≤ orderOf (2 : ZMod d) := by
  obtain ⟨prime,kd⟩ := quadratic_offset h hk bound loc
  let : Fact d.Prime := ⟨prime⟩
  have nz : (2 : ZMod d) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let t := orderOf (2 : ZMod d)
  have dt : t ∣ d-1 := ZMod.orderOf_dvd_card_sub_one nz
  have pos : 0<t := Nat.pos_of_dvd_of_pos dt (by omega)
  by_contra! short
  have ek : k=(k-t)+t := by omega
  have pe : (2:ℕ)^k ≡ 2^(k-t) [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    calc (2:ZMod d)^k = 2^((k-t)+t) := congrArg (fun j : ℕ => (2 : ZMod d)^j) ek
         _ = _ := by rw [pow_add, show (2:ZMod d)^t=1 from pow_orderOf_eq_one _,mul_one]
  have c : n ≡ 2^k [MOD d] := by
    rcases loc with minus|plus
    · have step : n ≡ n+d [MOD d] := Nat.left_modEq_add_iff.mpr (dvd_refl _)
      rwa [minus] at step
    · rw [←plus]; exact (Nat.left_modEq_add_iff.mpr (dvd_refl d)).symm
  have pp : (2:ℕ)^k=2^(k-1)*2 := by
    calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
         _ = _ := pow_succ _ _
  have upper : (2:ℕ)^(k-t)≤2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have big := double_square_below_half_power k hk
  have far : 2^(k-t)+d<n := by rcases loc with eq|eq <;> omega
  exact residue h prime.one_lt (by omega : 0<k-t) far (c.trans pe)

/-- At distance at most 2k the offset must be a prime with primitive root 2,
necessarily congruent to 3 or 5 modulo 8. Both signs are covered. -/
theorem primitive_offset {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (small : d≤2*k)
    (loc : n+d=2^k ∨ 2^k+d=n) : d.Prime ∧ k<d ∧ orderOf (2 : ZMod d)=d-1 ∧
      (d%8=3 ∨ d%8=5) := by
  have bound : d≤k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  obtain ⟨prime,kd⟩ := quadratic_offset h hk bound loc
  let : Fact d.Prime := ⟨prime⟩
  have nz : (2 : ZMod d) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let t := orderOf (2 : ZMod d)
  have lower : k≤t := offset_order h hk bound loc
  obtain ⟨v,hv⟩ : t ∣ d-1 := ZMod.orderOf_dvd_card_sub_one nz
  have v1 : v=1 := by
    by_contra hvv
    rcases Nat.eq_zero_or_pos v with rfl|vp
    · simp at hv; omega
    · have product := Nat.mul_le_mul_left t (show 2≤v by omega)
      omega
  have full : t=d-1 := by simpa [v1] using hv.symm
  refine ⟨prime,kd,full,?_⟩
  by_contra! other
  have square : IsSquare (2 : ZMod d) := FiniteField.isSquare_two_iff.mpr (by simpa only [ZMod.card] using other)
  obtain ⟨a,ha⟩ := square
  have an : a≠0 := by intro az; simp [az] at ha; exact nz ha
  have odd := (prime.mod_two_eq_one_iff_ne_two).mpr (show d≠2 by omega)
  have de : 2*((d-1)/2)=d-1 := by omega
  have half : (2 : ZMod d)^((d-1)/2)=1 := by
    rw [ha,←pow_two,←pow_mul,de]
    exact ZMod.pow_card_sub_one_eq_one an
  have dvd : t ∣ (d-1)/2 := orderOf_dvd_of_pow_eq_one half
  have last := Nat.le_of_dvd (show 0<(d-1)/2 by omega) dvd
  omega


set_option maxHeartbeats 2400000 in
theorem at_least_six_binary_ones {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
    6 ≤ n.bitIndices.length := by
  let M : ℕ := 73815
  let choices : List ℕ := 0 :: (List.range 36).map (fun i => 2^i % M)
  let shiftUnion (mask : ℕ) (xs : List ℕ) : ℕ :=
    xs.foldr (fun a v => (mask <<< a) ||| v) 0
  let reachable : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 2 (fun _ mask => shiftUnion mask choices)

  have shiftUnion_sound {mask i a : ℕ} {xs : List ℕ}
      (bit : mask.testBit i=true) (mem : a∈xs) :
      (shiftUnion mask xs).testBit (i+a)=true := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      change (((mask <<< x) ||| shiftUnion mask xs).testBit (i+a))=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases List.mem_cons.mp mem with eq|hm
      · subst x
        exact Or.inl (by simp [Nat.testBit_shiftLeft,bit])
      · exact Or.inr (ih hm)

  have power_mem (k : ℕ) : 2^k%M ∈ choices := by
    have period : 2^36 ≡ 1 [MOD M] := by decide
    have fact : 2^k = 2^(k%36)*(2^36)^(k/36) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    have cong : 2^k ≡ 2^(k%36) [MOD M] := by
      rw [fact]
      simpa only [one_pow,mul_one] using (period.pow (k/36)).mul_left (2^(k%36))
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨k%36,List.mem_range.mpr (Nat.mod_lt _ (by decide)),cong.symm⟩

  let reducedSum (xs : List ℕ) := 1+(xs.map (fun j => 2^j%M)).sum

  have reach_list (xs : List ℕ) : (reachable xs.length).testBit (reducedSum xs)=true := by
    induction xs with
    | nil => decide
    | cons a xs ih =>
      have h := shiftUnion_sound ih (power_mem a)
      simpa [reducedSum,reachable,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

  have reach_mono {n j k : ℕ} (e : (reachable j).testBit n=true) (le : j≤k) :
      (reachable k).testBit n=true := by
    induction k,le using Nat.le_induction with
    | base => exact e
    | succ k _ ih =>
      change (shiftUnion (reachable k) choices).testBit n = true
      simpa only [Nat.add_zero] using shiftUnion_sound ih (show 0∈choices from List.mem_cons_self)

  have sum_cong (xs : List ℕ) :
      (xs.map (fun j => 2^j)).sum ≡ (xs.map (fun j => 2^j%M)).sum [MOD M] := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using ((Nat.mod_modEq (2^j) M).symm.add ih)

  have sum_bound (xs : List ℕ) : (xs.map (fun j => 2^j%M)).sum ≤ xs.length*M := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have less := Nat.mod_lt (2^j) (by decide : 0<M)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

  /- This is the project Mientka–Weitzenkamp certificate's elementary residue lemma. -/
  have residue {n p e : ℕ} (h : Erdos1142Prop n) (hp : 1<p)
      (he : 0<e) (size : 2^e+p<n) : ¬n ≡ 2^e [MOD p] := by
    intro cong
    have prime := h.2 e he (by omega)
    have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
    rcases prime.eq_one_or_self_of_dvd p dvd with eq|eq <;> omega

  have forced {n p : ℕ} (h : Erdos1142Prop n) (hp : 1<p) (size : 2^36+37<n)
      (small : p≤37) (cover : (List.range p).all (fun r => r==0 ||
        (List.range 36).any (fun j => r==2^(j+1)%p))=true) : p ∣ n := by
    by_contra no
    have nz : n%p≠0 := fun hz => no (Nat.dvd_of_mod_eq_zero hz)
    have hr := List.all_eq_true.mp cover (n%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    simp only [beq_iff_eq.not.mpr nz, Bool.false_or] at hr
    obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp hr
    have jl := List.mem_range.mp hj
    have bnd : (2:ℕ)^(j+1)≤2^36 := Nat.pow_le_pow_right (by decide) (by omega)
    exact residue h hp (by omega : 0<j+1) (by omega) (beq_iff_eq.mp eq)

  have certificate :
      (List.range 30).all (fun j => let u := 10545*j
        u%7==1 || u%7==2 || u%7==4 || !(reachable 4).testBit u)=true := by decide +kernel

  have odd_expansion {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
      n.bitIndices = 0 :: ((n/2).bitIndices.map (·+1)) := by
    have hn := residue h (p:=2) (e:=1) (by decide) (by decide) ((by decide : 2^1+2<2^36+37).trans size)
    change n%2≠0 at hn
    have odd : n=2*(n/2)+1 := by clear * - hn; omega
    exact (congrArg Nat.bitIndices odd).trans (Nat.bitIndices_two_mul_add_one _)

  have small_index {j s : ℕ} (sm : s ≤ 1+4*73815) (sj : s=10545*j) : j<30 := by omega

  by_contra! short
  have d3 := forced h (p:=3) (by decide) size (by decide) (by decide +kernel)
  have d5 := forced h (p:=5) (by decide) size (by decide) (by decide +kernel)
  have d19 := forced h (p:=19) (by decide) size (by decide) (by decide +kernel)
  have d37 := forced h (p:=37) (by decide) size (by decide) (by decide +kernel)
  have dn : 10545 ∣ n := (by decide : Nat.Coprime 285 37).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 15 19).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5) d19) d37
  let xs := (n/2).bitIndices.map (·+1)
  have digits : n.bitIndices=0::xs := odd_expansion h size
  have small : xs.length≤4 := by
    have lens : n.bitIndices.length = xs.length+1 := congrArg List.length digits
    clear * - lens short
    omega
  have actual := Nat.sum_map_two_pow_bitIndices n
  rw [digits] at actual
  simp only [List.map_cons,List.sum_cons,pow_zero] at actual
  let s := reducedSum xs
  have cong : n ≡ s [MOD M] := by
    calc n = 1+(xs.map (fun j => 2^j)).sum := actual.symm
         _ ≡ s [MOD M] := (sum_cong xs).add_left 1
  have ds : 10545 ∣ s := Nat.modEq_zero_iff_dvd.mp
    ((cong.of_dvd (by decide : 10545 ∣ M)).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn))
  obtain ⟨j,sj⟩ := ds
  have bnd := sum_bound xs
  have sm : s ≤ 1+4*73815 := by
    change 1+(xs.map (fun j => 2^j%M)).sum ≤ _
    change (xs.map (fun j => 2^j%M)).sum ≤ xs.length*73815 at bnd
    exact Nat.add_le_add_left (bnd.trans (Nat.mul_le_mul_right 73815 small)) 1
  have hj : j<30 := small_index sm sj
  have hit : (reachable 4).testBit (10545*j)=true := by rw [←sj]; exact reach_mono (reach_list xs) small
  have ok := List.all_eq_true.mp certificate j (List.mem_range.mpr hj)
  have c7 : n%7=(10545*j)%7 := (cong.of_dvd (by decide : 7∣M)).trans (congrArg (fun x : ℕ => x%7) sj)
  have avoid (e : Fin 4) (pos : 0<e.val) : (10545*j)%7≠2^e.val%7 := by
    intro eq
    have le : (2:ℕ)^e.val≤2^3 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ e.isLt)
    exact residue h (p:=7) (by decide) pos ((Nat.add_le_add_right le 7).trans_lt ((by decide : 2^3+7<2^36+37).trans size)) (c7.trans eq)
  have a1 := avoid ⟨3,by decide⟩ (by decide)
  have a2 := avoid ⟨1,by decide⟩ (by decide)
  have a4 := avoid ⟨2,by decide⟩ (by decide)
  change (10545*j)%7≠1 at a1
  change (10545*j)%7≠2 at a2
  change (10545*j)%7≠4 at a4
  simp [hit,a1,a2,a4] at ok



private theorem forced {n p : ℕ} (h : Erdos1142Prop n) (hp : 1<p) (size : 2^36+37<n)
    (small : p≤37) (cover : (List.range p).all (fun r => r==0 ||
      (List.range 36).any (fun j => r==2^(j+1)%p))=true) : p ∣ n := by
  by_contra no
  have nz : n%p≠0 := fun hz => no (Nat.dvd_of_mod_eq_zero hz)
  have hr := List.all_eq_true.mp cover (n%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [beq_iff_eq.not.mpr nz, Bool.false_or] at hr
  obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp hr
  have jl := List.mem_range.mp hj
  have bnd : (2:ℕ)^(j+1)≤2^36 := Nat.pow_le_pow_right (by decide) (by omega)
  exact residue h hp (by omega : 0<j+1) (by omega) (beq_iff_eq.mp eq)

private theorem odd_expansion {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
    n.bitIndices = 0 :: ((n/2).bitIndices.map (·+1)) := by
  have hn := residue h (p:=2) (e:=1) (by decide) (by decide) ((by decide : 2^1+2<2^36+37).trans size)
  change n%2≠0 at hn
  have odd : n=2*(n/2)+1 := by clear * - hn; omega
  exact (congrArg Nat.bitIndices odd).trans (Nat.bitIndices_two_mul_add_one _)

private theorem complement703 {x y : ℕ} (h : (x+y)%703=0) : y%703=(703-x%703)%703 := by
  rw [Nat.add_mod] at h
  have xx := Nat.mod_lt x (by decide : 0<703)
  have yy := Nat.mod_lt y (by decide : 0<703)
  by_cases z : x%703=0
  · simp only [z,Nat.zero_add,Nat.mod_mod] at h
    simp [z,h]
  · have hlt : 703-x%703<703 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega


set_option maxHeartbeats 3200000 in
private theorem checked_tuple (a b c d e : ℕ) (ha : a<36) (hb : b<36) (hc : c<36)
    (hd : d<36) (he : e<36)
    (dv : 137085 ∣ 1+(2^a)+(2^b)+(2^c)+(2^d)+(2^e))
    (avoid : let u := 1+(2^a)+(2^b)+(2^c)+(2^d)+(2^e)
      u%7≠1 ∧ u%7≠2 ∧ u%7≠4) :
    ∀ z∈([6,12,18,24,30] : List ℕ), z∈[a,b,c,d,e] := by
  let lookup : Array (Array (List Nat)) := #[
    #[[],[1295],[0],[1,36,227,402,1042,1252],[37],[2,72],[38,73,264,439,1079,1289],[595,700],[74],[3,108],[39,109],[1073],[30,75,110,301,476,1080],[66,681,1081,1206],[632,737],[102,346,801,1082],[111],[4,144],[40,145],[138,1083],[76,146],[380,495,730,985],[1110],[31,635,845,926,961,1116],[67,112,147,338,513,1117],[],[103,718,1118,1243],[174,429,1084,1199],[669,774],[],[139,383,838,1119],[],[148],[5,180,820,1030,1111,1146],[41,181],[448,588],[77,182]],
    #[[314,944],[175,1120],[],[113,183],[557,627],[417,532,767,1022],[210,1085],[1147],[32,1152],[68,672,882,963,998,1153],[],[104,149,184,375,550,1154],[],[],[349,909],[140,755,1155,1280],[270,655],[211,466,1121,1236],[1112,1182],[706,811],[749,1064],[],[],[176,420,875,1156],[863,1283],[],[],[185],[6,216,297,332,523,698],[42,217,857,1067,1148,1183],[263,403],[78,218],[928,1033],[485,625],[],[114,219],[]],
    #[[351,981],[246,1086],[212,1157],[373,478],[],[575,1275],[150,220],[],[594,664],[316,1016],[454,569,804,1059],[],[247,1122],[],[1184],[33,1188],[69,1189],[],[105,709,919,1000,1035,1190],[446,516],[],[638,953],[141,186,221,412,587,1191],[],[],[1113,1218],[],[682,1242],[386,946],[740],[21,177,756,1192],[57,757],[307,692],[93,758],[248,503,1158,1273],[],[1149,1219]],
    #[[129,759],[743,848],[497,1057],[786,1101],[430,711,991,1235],[],[],[],[165,760],[213,457,912,1193],[851],[24,864],[60,341,621,865],[],[96,787,866,1137],[],[],[222],[7,132,252,867],[43,253,334,369,560,735],[670,810],[79,254,894,1104,1185,1220],[971,1286],[300,440],[201,761],[115,255],[168,868],[965,1070],[282,563,843,1087],[522,662],[640,1025],[],[459,895,984,1140],[151,256],[418,803],[],[788,1173]],
    #[[388,1018],[],[283,1123],[],[249,1194],[204,869],[410,515],[],[],[555],[16,576],[52,488,577,733],[187,257],[88,359,578,1269],[],[],[631,701],[124,579,896,1176],[353,1053],[237,673,762,918],[491,606,841,1096],[],[],[379,694],[284,1159],[160,580],[],[],[1221],[34,1224],[70,1225],[607,1043,1132,1288],[106,1226],[306,421,656,911],[],[],[142,746,956,1037,1072,1227]],
    #[[240,870],[483,553],[1114,1254],[],[196,581],[675,990],[789,1209],[178,223,258,449,624,1228],[854,959],[],[299,404],[],[],[1150,1255],[372,442],[],[608,1168],[719,1279],[],[423,983],[],[777],[22,713,792,1063],[58,214,793,1229],[897,1212],[94,794],[566,951],[344,729],[],[130,795],[481],[14,285,504,1195],[50,505,822,1102],[],[86,506],[1186,1256],[232,347,582,837]],
    #[[166,796],[122,507],[780,885],[],[534,1094],[],[823,1138],[],[467,748,1028,1272],[158,273,508,763],[],[],[],[461,1056],[],[535,1130],[202,797],[339,549,630,665,856,1031],[250,494,949,1230],[],[888],[25,900],[61,901],[609,1204],[97,378,658,902],[194,509],[],[276,871],[133,824,903,1174],[],[],[413,623,704,739,930,1105],[],[],[259],[8,288,568,1023],[44,169,289,904]],
    #[[536,1166],[80,290,371,406,597,772],[],[707,847],[],[116,291,931,1141,1222,1257],[962],[27,972],[63,318,973,1088],[337,477],[99,974],[238,798],[],[152,292],[135,975],[205,905],[],[1002,1107],[683,1278],[319,600,880,1124],[230,510,790,1245],[559,699],[171,452,732,976],[677,1062],[],[],[268,583],[496,932,1021,1177],[1003,1143],[188,293],[],[455,840],[431,1271],[],[350,945],[825,1210],[]],
    #[[425,1055],[207,898,977,1248],[],[],[320,1160],[],[],[537,1202],[286,1231],[],[241,906],[],[447,552],[487,697,778,813,1004,1179],[],[964,1034],[],[],[592],[17,612],[53,613],[],[89,525,614,770],[],[224,294],[333],[10,125,360,615],[46,361],[],[82,362,642,1097],[],[816,886],[668,738],[118,243,363,978],[161,616,933,1213],[],[390,1090]],
    #[[610,1240],[274,710,799,955],[],[528,643,878,1133],[154,364,445,480,671,846],[],[352,1017],[],[],[416,731],[266,391,511,1126],[321,1196],[781,921],[197,617],[],[],[],[],[419,839],[1258],[35,190,365,1005,1215,1260],[71,1261],[558,663],[107,1262],[1036],[29,644,1044,1169],[65,309,764,1045],[143,1263],[101,1046],[343,458,693,948],[598,808,889,924,1115,1290],[],[137,392,1047,1162],[],[],[179,783,993,1074,1109,1264],[411,551]],
    #[[277,907],[],[520,590],[173,1048],[1151,1291],[],[],[312,872],[233,618],[1075,1145],[712,1027],[],[826,1246],[],[215,260,295,486,661,1265],[226,366],[891,996],[],[],[209,1049],[336,441],[538,1238],[],[279,979],[],[],[1187,1292],[],[409,479],[601,916],[],[1076,1181],[645,1205],[703],[20,720],[56,721],[]],
    #[[92,722],[460,1020],[393,674,954,1198],[],[128,723],[814],[23,304,584,828],[59,750,829,1100],[],[95,251,830,1266],[633,773],[934,1249],[164,724],[131,831],[245,526,806,1050],[603,988],[422,858,947,1103],[381,766],[751,1136],[],[],[167,832],[],[518],[15,451,540,696],[51,322,541,1232],[],[87,542,859,1139],[200,636,725,881],[],[342,657],[123,543],[],[1223,1293],[570,1006,1095,1251],[269,384,619,874],[]],
    #[[203,833],[1077,1217],[159,544],[752,1172],[817,922],[262,367],[],[335,405],[571,1131],[],[],[676,791,1026,1281],[860,1175],[529,914],[],[444],[13,468,785,1065],[49,469],[195,310,545,800],[85,470],[],[],[],[121,236,471,726],[],[424,1019],[498,1093],[302,512,593,628,819,994],[],[899,1284],[572,1167],[157,472],[239,834],[],[376,586,667,702,893,1068],[],[287,531,986,1267]],
    #[[499,1129],[],[],[925],[26,281,936,1051],[62,937],[],[98,938],[],[646,1241],[193,473,753,1208],[134,415,695,939],[],[231,546],[966,1106],[],[394,1234],[313,908],[],[170,861,940,1211],[],[],[500,1165],[],[],[450,660,741,776,967,1142],[927,997],[],[611,1276],[],[],[296],[9,324],[45,325,605,1060],[779,849],[81,206,326,941],[]],
    #[[573,1203],[],[117,327,408,443,634,809],[315,980],[],[229,354,474,1089],[744,884],[],[],[382,802],[153,328,968,1178,1259,1294],[521,626],[999],[28,272,727,1008],[64,1009],[561,771,852,887,1078,1253],[100,355,1010,1125],[],[374,514],[],[136,1011],[],[275,835],[1038,1108],[],[],[189,329],[],[172,1012],[501,1201],[242,942],[],[],[564,879],[1039,1144],[666],[19,684]],
    #[[55,685],[356,637,917,1161],[91,686],[267,547,827,1282],[],[596,736],[127,687],[208,489,769,1013],[385,821,910,1066],[714,1099],[],[],[414,539,659,1274],[],[163,599,688,844],[305,620],[],[533,969,1058,1214],[],[1040,1180],[715,1135],[225,330],[298,368],[],[639,754,989,1244],[492,877],[407],[12,432],[48,433],[],[84,199,434,689],[387,982],[265,475,556,591,782,957],[862,1247],[120,435],[],[]],
    #[[462,1092],[],[244,935,1014,1285],[],[],[156,436,716,1171],[],[929,1069],[357,1197],[],[],[463,1128],[],[890,960],[574,1239],[],[323,1268],[742,812],[],[],[278,943],[192,317,437,1052],[],[345,765],[484,589],[235,690,1007,1287],[524,734,815,850,1041,1216],[],[],[],[1001,1071],[],[],[464,1164],[],[527,842],[629]],
    #[[18,648],[54,649],[],[90,650],[348,784,873,1029],[],[377,502,622,1237],[126,562,651,807],[],[],[678,1098],[261,331],[602,717,952,1207],[370],[11,396],[47,162,397,652],[228,438,519,554,745,920],[83,398],[],[],[],[119,399,679,1134],[892,1032],[],[426,1091],[853,923],[],[705,775],[],[155,280,400,1015],[308,728],[198,653,970,1250],[],[],[],[427,1127],[490,805]],
    #[[647,1277],[],[311,747,836,992],[340,465,585,1200],[],[641,1061],[565,680,915,1170],[395,1270],[191,401,482,517,708,883],[],[],[855,995],[389,1054],[],[],[271,691],[],[],[453,768],[],[303,428,548,1163],[604,1024],[358,1233],[],[818,958],[],[234,654],[],[],[567,987],[],[],[],[530,950],[],[493,913],[456,876]]
  ]
  let bucket (r : Nat) : List Nat := (lookup.getD (r/37) #[]).getD (r%37) []
  let val (i : Nat) : Nat := 2^i
  let need (a b c : Nat) : Nat := (703-(1+val a+val b+val c)%703)%703
  let good (a b c d e : Nat) : Bool :=
    let n := 1+val a+val b+val c+val d+val e
    (n%137085 != 0) || n%7==1 || n%7==2 || n%7==4 ||
      ([6,12,18,24,30] : List Nat).all (fun j => [a,b,c,d,e].contains j)
  let row (a b c : Nat) : Bool :=
    (bucket (need a b c)).all (fun z => good a b c (z/36) (z%36))
  let completePair : Bool := (List.range 36).all (fun d => (List.range 36).all (fun e =>
      (bucket ((val d+val e)%703)).contains (36*d+e)))
  have pair_complete : completePair=true := by decide +kernel
  let slice (a : Nat) : Bool := (List.range 36).all (fun b => (List.range 36).all (fun c => row a b c))
  have slice_0 : slice 0=true := by decide +kernel
  have slice_1 : slice 1=true := by decide +kernel
  have slice_2 : slice 2=true := by decide +kernel
  have slice_3 : slice 3=true := by decide +kernel
  have slice_4 : slice 4=true := by decide +kernel
  have slice_5 : slice 5=true := by decide +kernel
  have slice_6 : slice 6=true := by decide +kernel
  have slice_7 : slice 7=true := by decide +kernel
  have slice_8 : slice 8=true := by decide +kernel
  have slice_9 : slice 9=true := by decide +kernel
  have slice_10 : slice 10=true := by decide +kernel
  have slice_11 : slice 11=true := by decide +kernel
  have slice_12 : slice 12=true := by decide +kernel
  have slice_13 : slice 13=true := by decide +kernel
  have slice_14 : slice 14=true := by decide +kernel
  have slice_15 : slice 15=true := by decide +kernel
  have slice_16 : slice 16=true := by decide +kernel
  have slice_17 : slice 17=true := by decide +kernel
  have slice_18 : slice 18=true := by decide +kernel
  have slice_19 : slice 19=true := by decide +kernel
  have slice_20 : slice 20=true := by decide +kernel
  have slice_21 : slice 21=true := by decide +kernel
  have slice_22 : slice 22=true := by decide +kernel
  have slice_23 : slice 23=true := by decide +kernel
  have slice_24 : slice 24=true := by decide +kernel
  have slice_25 : slice 25=true := by decide +kernel
  have slice_26 : slice 26=true := by decide +kernel
  have slice_27 : slice 27=true := by decide +kernel
  have slice_28 : slice 28=true := by decide +kernel
  have slice_29 : slice 29=true := by decide +kernel
  have slice_30 : slice 30=true := by decide +kernel
  have slice_31 : slice 31=true := by decide +kernel
  have slice_32 : slice 32=true := by decide +kernel
  have slice_33 : slice 33=true := by decide +kernel
  have slice_34 : slice 34=true := by decide +kernel
  have slice_35 : slice 35=true := by decide +kernel

  have slice_ok (a : ℕ) (ha : a<36) : slice a=true := by
    interval_cases a
    · exact slice_0
    · exact slice_1
    · exact slice_2
    · exact slice_3
    · exact slice_4
    · exact slice_5
    · exact slice_6
    · exact slice_7
    · exact slice_8
    · exact slice_9
    · exact slice_10
    · exact slice_11
    · exact slice_12
    · exact slice_13
    · exact slice_14
    · exact slice_15
    · exact slice_16
    · exact slice_17
    · exact slice_18
    · exact slice_19
    · exact slice_20
    · exact slice_21
    · exact slice_22
    · exact slice_23
    · exact slice_24
    · exact slice_25
    · exact slice_26
    · exact slice_27
    · exact slice_28
    · exact slice_29
    · exact slice_30
    · exact slice_31
    · exact slice_32
    · exact slice_33
    · exact slice_34
    · exact slice_35

  change 137085∣(1+val a+val b+val c+val d+val e) at dv
  change (1+val a+val b+val c+val d+val e)%7≠1 ∧ (1+val a+val b+val c+val d+val e)%7≠2 ∧ (1+val a+val b+val c+val d+val e)%7≠4 at avoid
  have first := List.all_eq_true.mp pair_complete d (List.mem_range.mpr hd)
  have pr := List.all_eq_true.mp first e (List.mem_range.mpr he)
  have divisible := (by decide : 703 ∣ 137085).trans dv
  have summer : ((1+val a+val b+val c)+(val d+val e))%703=0 := by
    rw [←Nat.add_assoc]; exact Nat.mod_eq_zero_of_dvd divisible
  have bm : 36*d+e∈bucket (need a b c) := by
    rw [show need a b c = (val d+val e)%703 from (complement703 summer).symm]
    simpa using pr
  have rb := List.all_eq_true.mp (slice_ok a ha) b (List.mem_range.mpr hb)
  have rc := List.all_eq_true.mp rb c (List.mem_range.mpr hc)
  have ans := List.all_eq_true.mp rc (36*d+e) bm
  rw [show (36*d+e)/36=d by omega,show (36*d+e)%36=e by omega] at ans
  obtain ⟨v1,v2,v4⟩ := avoid
  have dz := Nat.mod_eq_zero_of_dvd dv
  simp only [good,dz,show ((0:ℕ) != 0)=false by decide,beq_false_of_ne v1,beq_false_of_ne v2,beq_false_of_ne v4,Bool.false_or] at ans
  intro z hz
  simpa using List.all_eq_true.mp ans z hz

private theorem five_list {xs : List ℕ} (h : xs.length=5) :
    ∃ a b c d e, xs=[a,b,c,d,e] := by
  rcases xs with _|⟨a,xs⟩
  · simp at h
  rcases xs with _|⟨b,xs⟩
  · simp at h
  rcases xs with _|⟨c,xs⟩
  · simp at h
  rcases xs with _|⟨d,xs⟩
  · simp at h
  rcases xs with _|⟨e,xs⟩
  · simp at h
  rcases xs with _|⟨v,xs⟩
  · exact ⟨a,b,c,d,e,rfl⟩
  · simp at h

private theorem phase36 (k : ℕ) : 2^k ≡ 2^(k%36) [MOD 959595] := by
  have period : 2^36 ≡ 1 [MOD 959595] := by decide
  have fac : 2^k=2^(k%36)*(2^36)^(k/36) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [fac]
  simpa only [one_pow,mul_one] using (period.pow (k/36)).mul_left (2^(k%36))

set_option maxHeartbeats 1200000 in
/-- Above the finite threshold a solution with at most six ones would have a
binary support with precisely these six residue classes modulo 36. -/
theorem six_classes {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n)
    (short : n.bitIndices.length≤6) :
    ∃ A B C D E : ℕ, A%36=6 ∧ B%36=12 ∧ C%36=18 ∧ D%36=24 ∧ E%36=30 ∧
      n=1+2^A+2^B+2^C+2^D+2^E := by
  let xs := (n/2).bitIndices.map (·+1)
  have digits : n.bitIndices=0::xs := odd_expansion h size
  have lens : n.bitIndices.length=xs.length+1 := congrArg List.length digits
  have six := at_least_six_binary_ones h size
  have length : xs.length=5 := by clear * - lens six short; omega
  obtain ⟨a,b,c,d,e,ls⟩ := five_list length
  have actual := Nat.sum_map_two_pow_bitIndices n
  rw [digits] at actual
  simp only [List.map_cons,List.sum_cons,pow_zero] at actual
  have shape : n=1+2^a+2^b+2^c+2^d+2^e := by
    rw [←actual,ls]; simp [Nat.add_assoc]
  let val (i : Nat) : Nat := 2^i
  let y := 1+val (a%36)+val (b%36)+val (c%36)+val (d%36)+val (e%36)
  have cg : n ≡ y [MOD 959595] := by
    rw [shape]
    exact (((((Nat.ModEq.refl 1).add (phase36 a)).add (phase36 b)).add (phase36 c)).add (phase36 d)).add (phase36 e)
  have dv3 := forced h (p:=3) (by decide) size (by decide) (by decide +kernel)
  have dv5 := forced h (p:=5) (by decide) size (by decide) (by decide +kernel)
  have dv13 := forced h (p:=13) (by decide) size (by decide) (by decide +kernel)
  have dv19 := forced h (p:=19) (by decide) size (by decide) (by decide +kernel)
  have dv37 := forced h (p:=37) (by decide) size (by decide) (by decide +kernel)
  have smallD : 10545 ∣ n := (by decide : Nat.Coprime 285 37).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 15 19).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd dv3 dv5) dv19) dv37
  have dn : 137085 ∣ n := (by decide : Nat.Coprime 10545 13).mul_dvd_of_dvd_of_dvd smallD dv13
  have dy : 137085 ∣ y := Nat.modEq_zero_iff_dvd.mp
    ((cg.of_dvd (by decide : 137085∣959595)).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn))
  have avoid (t : Fin 4) (pos : 0<t.val) : y%7≠2^t.val%7 := by
    intro eq
    have le : (2:ℕ)^t.val≤2^3 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ t.isLt)
    exact residue h (p:=7) (by decide) pos ((Nat.add_le_add_right le 7).trans_lt
      ((by decide : 2^3+7<2^36+37).trans size)) ((cg.of_dvd (by decide : 7∣959595)).trans eq)
  have avoid1 := avoid ⟨3,by decide⟩ (by decide)
  have avoid2 := avoid ⟨1,by decide⟩ (by decide)
  have avoid4 := avoid ⟨2,by decide⟩ (by decide)
  change y%7≠(2:ℕ)^3%7 at avoid1
  change y%7≠(2:ℕ)^1%7 at avoid2
  change y%7≠(2:ℕ)^2%7 at avoid4
  rw [show (2:ℕ)^3%7=1 by decide] at avoid1
  rw [show (2:ℕ)^1%7=2 by decide] at avoid2
  rw [show (2:ℕ)^2%7=4 by decide] at avoid4
  have each := checked_tuple (a%36) (b%36) (c%36) (d%36) (e%36)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) dy
    ⟨avoid1,avoid2,avoid4⟩
  have all (z : ℕ) (mem : z∈([6,12,18,24,30] : List ℕ)) : ∃ t∈xs, t%36=z := by
    have hmem : z∈xs.map (·%36) := by simpa only [ls,List.map_cons,List.map_nil] using each z mem
    exact List.mem_map.mp hmem
  obtain ⟨A,hA,mA⟩ := all 6 (by decide)
  obtain ⟨B,hB,mB⟩ := all 12 (by decide)
  obtain ⟨C,hC,mC⟩ := all 18 (by decide)
  obtain ⟨D,hD,mD⟩ := all 24 (by decide)
  obtain ⟨E,hE,mE⟩ := all 30 (by decide)
  have nd : n.bitIndices.Nodup := Nat.bitIndices_nodup
  rw [digits] at nd
  have nodup := (List.nodup_cons.mp nd).2
  let selected : Finset ℕ := {A,B,C,D,E}
  have sub : selected ⊆ xs.toFinset := by
    intro t ht
    simp only [selected,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> apply List.mem_toFinset.mpr <;> assumption
  have separate {v w j k : ℕ} (hv : v%36=j) (hw : w%36=k) (num : j≠k) : v≠w :=
    fun eq => num (hv.symm.trans ((congrArg (·%36) eq).trans hw))
  have AB : A≠B := separate mA mB (by decide)
  have AC : A≠C := separate mA mC (by decide)
  have AD : A≠D := separate mA mD (by decide)
  have AE : A≠E := separate mA mE (by decide)
  have BC : B≠C := separate mB mC (by decide)
  have BD : B≠D := separate mB mD (by decide)
  have BE : B≠E := separate mB mE (by decide)
  have CD : C≠D := separate mC mD (by decide)
  have CE : C≠E := separate mC mE (by decide)
  have DE : D≠E := separate mD mE (by decide)
  have count : selected.card=5 := by simp [selected,AB,AC,AD,AE,BC,BD,BE,CD,CE,DE]
  have seteq : selected=xs.toFinset := Finset.eq_of_subset_of_card_le sub
    (by rw [count]; rw [List.toFinset_card_of_nodup nodup,length])
  refine ⟨A,B,C,D,E,mA,mB,mC,mD,mE,?_⟩
  rw [←List.sum_toFinset _ nodup,←seteq] at actual
  simpa [selected,AB,AC,AD,AE,BC,BD,BE,CD,CE,DE,Nat.add_assoc] using actual.symm
private theorem lift_residue (a z : ℕ) (eq : a%36=z) : ∃ i : Fin 5, a%180=z+36*i.val := by
  have hmm := Nat.mod_mod_of_dvd a (by decide : 36 ∣ 180)
  have hlt := Nat.mod_lt a (by decide : 0<180)
  refine ⟨⟨(a%180)/36,by omega⟩,?_⟩
  change a%180=z+36*((a%180)/36)
  omega

private theorem periodic {p : ℕ} (period : 2^180 ≡ 1 [MOD p]) (k : ℕ) :
    2^k ≡ 2^(k%180) [MOD p] := by
  have fact : 2^k=2^(k%180)*(2^180)^(k/180) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [fact]
  simpa only [one_pow,mul_one] using (period.pow (k/180)).mul_left (2^(k%180))

private theorem proper_divisor {n p j : ℕ} (h : Erdos1142Prop n) (hp : 1<p)
    (hj : 0<j) (hl : 2^j+p<n) : ¬n ≡ 2^j [MOD p] := by
  intro cong
  have pp := h.2 j hj (by omega)
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
  rcases pp.eq_one_or_self_of_dvd p hd with eq|eq <;> omega


set_option maxHeartbeats 3200000 in
theorem rule_excludes {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n)
    (ex : ∃ a b c d e : ℕ, a%36=6 ∧ b%36=12 ∧ c%36=18 ∧ d%36=24 ∧ e%36=30 ∧
      n=1+2^a+2^b+2^c+2^d+2^e) : False := by
  let packedRow (a b : Fin 5) : ℕ :=
    match a.val*5+b.val with
    | 0 => 0x2c2016080b2005862d45052100b2005840a4103e200b14058602c607a100b2405820f4503e203d0c1e840f42016100b10058a02c103e082904058602c1016200b1405860a41016400b24058402c107a1029041e9002c7016203d0c5aae0a41052081f04058a02c2016381f14058a0a4d016200b0c05820a4703e200b24058c2d45016200b241e900f43052100b0c1e840a4107a400b200f8a02c1016380b1405880a42016101f040f8a02c9016102908058a02c107bd81f04058a02c2016380b200f8a02c1016382908148402c407a10290405900a42052400b04148202c5016100b04059002c3052381f041e8c02c3016080b100f8a02c507a280b10058602c403e180b080f8207c5
    | 1 => 0x7c3016500b04058e02c5016100b04059002c3052681f04058e02c3016080b100f8a02c5052080b10058602c403e180b080f8207c5016189704058e0a43016101f04148202c3016080b10a5840f420160829100f8802c9016100b100f8802c1052200b0c0f8252c2016483dd4058c02c5016100b1c0f8a02c516a100b1005862d47016100b100f8802c1016303d08058602c1016200b04149607c5016480b18058402c103e180b0c1eea02c4052100b080f8207c5016280b0c0f8252c2016480b04149e07c516a080b18059202c2016202910058202c103e100b284b8202c605210292005820a4101628b5084b8202c707a100b08149e0f45016280b081e8402c2016081f0c05860a4b
    | 2 => 0x2c403e180b080f8207c507a100b08058802c501608291c0f8202c5016100b1c059007c5016080b1c058a02c70162029185a8c02c8052200b0c0f8252c20164829040f8202c5016100b1c1e8452c2016100b18059402c3016480b1c148e02c212e100b145a9407c3016180b04149607c5016480b18059007c5016080b1c058a02c3016480b1c059402c207a100b18058a02c2016380b08058202c80161a7790059202c201620291005820a4216a183d08148202c812e100b14148e0f42016180b08058202c8016183d081e842d47016389708058402c2016081f0c05860a4b016201f0c058407c103e280b14058607c1296100b2405820f4d03e280b24058c02c9016100b10058a02c1
    | 3 => 0x7c5016282904058802c3016083d140f880f4307a100b1c05880a4816aa8291c058a02c3016300b20059202c803e280b04058e02c5016480b08058807c4016080b1c05880f4307ac02904059407c407b003d0c1e8402c2016080b20058607c3016180b24058e0a47016100b181e8402c3016080b10148402c307a1029041e9002c201608291c1e8407c3016380b10059207c307a103d08058c02c5016100b1c05820a4f03e280b24058c02c803e280b04058e0a42016180b24058e02ca01610b544058c02c5016100b1c058402c1016400b0c1e840a4f07a280b1405840f4203e280b141e8a02c4016180b24058402c403e200b04058c02c7016180b04058802c107a681f14059202c6
    | 4 => 0x7c1016380b0c058202c4016280b0c058c0f42016480b08058202c8016183d98058e02c4052427730148e0a4703e080b14058402c7296103d0805820a4403e200b0805820f42052083d20058c0a45016180b04058802ca03e203d801e860f4207a114b08058402c6016500b24058402c403e200b04058e02c4016483d201e860a41052183d98058802c3016100b04148e0f4203e180b0c5a8402c7016500b08058a02c303e094b0805922d6403e080b14058402c703e194b08058402c6052080b0c059202c7016500b084b8402c5052383d08058602c312e080b1c1e8402c203e083d18058602c1016214b08059402c105228290c059202c2016201f1005822d43016181f04a58402c9
    | 5 => 0x2c5016180b18059002c903e082914058a02c2016380b101e8802c2016301f10058602c9016381f1005840a47016281f04058802c3016100b04059002c3052682908059002c2052081f10058a02c3016303d085a8802c107a281f101e860f4207a100b08058802c5016080b1c05882d41052680b20058602c9016381f10058402c1052181f10059202c601620291405840f42016500b18058e02c3016080b10149202c6016280b08058e02ca016281f04148402c3016480b08058802c5016080b18058e02c3016080b1005820a45052383d08058c02c603e080b0c058202c4016280b0c148a02c8016480b0805820f4401618290c058e9dc101648b50c148a0a45016300b14058402c7
    | 6 => 0x2c603e080b0c058202c4016280b0c058c02c8016480b08058202c8016182944148402c401648290405900f6f016300b14058402c703e180b28058202c7016280b08058202c80161829340f8202c7016180b04058807c5016282904058802c3016201f0c058407c103e28290c5a8202c4016280b04058e02c401648293405900f4101628b53c058802c3016100b04059002c303e200b0c059202c703e280b08058a02c3016301f0c14860a49016300b14058402c7016201f0c058407c107a080b0c05920a4203e280b081e8e02c507b780b10058602c3052381f04059402c216a101f04058602c1016201f0c1e8802c1016380b14059202c24ee080b14058202c5016180b180f8602c9
    | 7 => 0xf6f016300b14058402c7052380b140f8202c4016180b24058402c4016280b04058c0a44016180b04058802c1a52282908148c02c6016201f0c058407c103e283d08058402c4016280b04148e07c116a080b08058e02c803e280b04058e02c5016380b10148c0a5401640b504059202c703e280b08058c02c7016180b04058802c803e280b04058e02c503e180b08058802c5016080b14058602c616a201f0c1e8e02c507b780b10058602c105228291c1e8402c6016380b1005920a47016400b14058602c6016401f0c148e02ca016080b1c058a02c5016180b180f8602c9052280b18058a02c2016380b101e8202c203e081f1405860a41052201f14058402ca0162d2914058802c3
    | 8 => 0xa42016200b24148202c8016180b24058e07c4016100b041e8607c4052400b18058802c8016100b18149002c6052200b0c058202c403e280b14148202c4016180b041e8a07c407a183d08058e02c4052403d80148e02c5016180b18059002c9016401f1405822d43016280b08058202c801618b50405880a45016103d08059402c5016180b18148e02c9016081f10149002c9016301f0c058402c4016280b04058602c9052101f14058402c6016380b0c058202c416a181f14058202c7016281f0c058402c416a200b04058a02c316a100b200f8602c9016100b10058a02c1016380b105a900f45052281f1414840f43016200b0c058402c1016400b0c0f8802c30520829100f8a9dc1
    | 9 => 0x2c2016080b2005860a51016203d10058402c603e200b141e840a43016400b2405820f4303e202920058c2d41016100b10058a02c103e080b1c058602c1016200b14058602c607a100b24058402c1016400b0c1ecc02c70162029201ec00a47052381f04058a02c2016383d04058a0a5116a080b0c05820a4303e200b24058c02c7016200b241ecc02c8016280b0c058c0a47016480b200f8a02c1016380b14058807c3016101f041e8202c9016100b10058a02c1052781f04058a02c2016380b200f8a02c1016380b14058e02c401648291c059007c307a200b04058e02c5016100b041e8802c3052181f04058e0f42016080b100f8a0a4207a180b10058602c407a080b080f8207c5
    | 10 => 0x2c603e080b0c058202c4016280b0c148a02c8016480b0805820f4401618290c058e02c4016483d14148a0a45016300b14058402c705210292005820a414ee180b08058202c801618291c0f820f46016180b04058807c5016283d14058802c3016201f0c058407c103e28b514058402c4016280b04058e02c401648291c059007c501628290c058802c3016100b04148a02c303e200b0c059202c703e280b08058a02c301630290805920f47016300b14058402c7016201f0c058407c103e280b0c059202c703e280b085a8802c5052280b10058602c307a301f04149002c2016301f04058602c1016201f0c059402c107a300b14059202c2016200b14058202c5016180b180f8602c9
    | 11 => 0x2c3052381f053b8802c2016301f04058602c1016201f0c1e8802c1016380b14059202c201620b508058202c5016180b180f8602c9016081f08059425c1016302908149002c1052080b14058625c1016383d0805840a4f07a280b1405840f42016100b040f8602c3052580b10059002c2016300b28059202c2016200b1405820a41052180b14058402c703e10291405820f42016280b1c058802c9052581f08058c02c7016180b04058802c5016180b18148402c9016100b040f8602c3052080b1c058802c9052781f085aa60a45016280b08058e2d4201620291c0f8402c816a083d180f820a48016100b040f840f4412e08290c05880a46016103d14148a0a45016380b0c058202c4
    | 12 => 0x2c5016180b180f8602c9052280b18058a02c2016380b101e8202c203e081f1405860a41052201f14058402ca0162d2914058802c3016100b040f8602c3052580b100f8602c203e081f14058a02c303e094b08059202c116a201f14059202c6016480b08058802c5016080b1c058802c9052581f08058602c9016381f14058402c107ab81f14059202c6016201f08058402c6016500b18058e02c3016080b105a9a0a45016280b08058e02ca016282914058802c3016480b08058802c5016080b18148c02c3016080b1005822d5a016500b24058c0a45016380b0c058202c4016280b0c058c07c3016480b0805820f41016183d5c148c02c4052083d340f849dde016300b14058402c7
    | 13 => 0x2c9016100b10058a02c1016380b1005920f45052281f1414840f43016200b0c058402c1016400b0c0f8802c30520829100f8a02c2052783d153b8602c207a101f14058a0f45016200b0c059202c2016201f10058202c6016380b0c058202c4016083d340f8a02c9016301f08148a02c107a100b14058402c116a200b0c0f8802c6016380b0c05820a43016500b140f8802c4016180b100f8402c2016300b28058e02c401648293c0f8402c3016480b1c0f8a02c20160829380f8a02c90163029040f8402c2016300b28058c0a4616a080b04058802c4052300b081e8a0a45016480b08058802c501608b510058c0a42016100b1c0f8402ca016080b1c058a0a460162029041e9a07c2
    | 14 => 0x7c307a200b04058e02c5016100b041e8802c3052181f04058e0f42016080b100f8a0a4207a180b10058602c407a080b080f8207c5016189704058e0f42016101f041e8c02c3016080b10a5842d43016082914148602c9016100b100f8802c1016280b0c0f8252c2016482904148602c5016100b1c0f8a02c5052180b1005860a48016100b10148602c1016300b1c058602c1052180b045a9c07c5016480b18058402c103e180b0c148202c403e180b080f8207c5016280b0c0f8252c2052400b04149c07c5016480b18059202c2016200b14058202c103e103d104b820a4303e180b2805820f46016280b0c4b8202c7016500b08149c02c6052100b08058e02c2016083d0405860f57
    | 15 => 0xa49016300b1405842d42016500b140f820a4216a080b24058402c4016280b04058c02c7016180b04058802c105228291c1e8402c6016202908058407c103e280b2405840a42016280b041ef607c1016280b08058e02c803e280b04058e0a42052100b101e840a41016400b0c059202c703e280b08058c02c7016180b0405882d4203e280b04058e02c503e180b0805880a42016080b14058602c6016401f0c059402c5052480b10058602c107a380b28059202c6052180b1005922d47052300b14058602c6016401f0c059002ca016082908058a02c5016180b18148402c907a380b18058a02c2016380b100f8602c203e081f14058602c9016381f14058402ca016282914058802c3
    | 16 => 0x2c5016180b180f860a43052480b18058a02c2016380b100f8602c203e083d04058602c9052101f1405840f474ee10b598058802c3016100b040f8602c307ba80b10148402c203e081f14058a02c303e094b08059202c1052781f14059202c6016480b0805880a44016080b1c05880a4307ba81f08058602c9016381f14058402c1052083d04059202c6016201f08058402c6016500b18058e02c3016080b105a9602c6016280b08058e02ca016282924058802c3016480b08058802c5016080b18058e02c3016080b1005822d4d07a380b24058c02c6016380b0c058202c4016280b0c058c0a42016480b08058207c3016182904058e02c401648293c0f842d42052280b14058402c7
    | 17 => 0xf47016283dbc058802c3016082914148e0f42016300b1c058802c916a180b20058a02c3016300b200f860a47016500b04058e02c5016480b0805880a4401608290805880f42052080b204b8402c5052383d08058602c2016080b2005860f4207a100b24058e25c2016100b18058e02c3016080b10058a02c3016300b200f860a41016080b2005860f604ee180b100f860f42016401f08058c02c5016100b1c05822d5707a380b24058c02c8016500b04148402c5016180b24058e25c2052081f08058c02c5016100b1c058402c1052383d080f849dde052280b14058402c7016500b14148a02c4016180b24058402c4016280b04058c0a46016180b04058802c116b380b28059202c6
    | 18 => 0x2c30164829080f8a02c2016300b1c058602c1016200b200f8a02c1016380b140f8602c2016200b14058202c5016180b18059007c301608293c0f8a02c9016300b200f8a02c1016382908058602c9016380b2805840f52016300b14058402c7016100b04059002c307a100b100f8402c2016300b280f8602c201620290805820f5a016300b1405840a41016400b28058202c7016280b1c058807c307a100b20058c2d45016180b04058802c5016180b18059007c3016100b04059002c307ad03d08148207c307a900b200f8402c6016280b08058e02c7016200b24149e07c2016180b24058e07c54ee080b04149c07c5016480b18148207c2016100b18059402c6052300b0c058202c4
    | 19 => 0x2c403e180b080f820f41016480b08058802c501608293c0f8202c5016100b1c059007c5016080b1c058a02c7016200b24148e02c8016280b0c0f8252c2016483dec0f8202c5016100b1c0f8652c2016100b18148202c316a080b1c059402c212e100b14148e0f42016180b0414820f41016480b18148c07c5016080b1c058a0a42052400b1c148202c216a780b18058a02c2052082904058202c8016183d80059202c2016200b1405820a43016200b241ef60a4612e100b14149e07c3052100b08058202c801618b508058602c9016389708148202c2016081f0c05860a41016201f0c058407c103e280b14058607c129610292005820a4e03e280b24058c02c9016100b10058a02c1
    | 20 => 0x2c7016200b24149a02c8016180b24058e07c4016100b04148607c4016480b1805880a45016103d08059402c6016380b0c058202c403e280b14149a02c4016180b045a8407c4016480b18058e02c4016483d201e860a42016183d0814820f48016401f14058202c7016280b08058202c8016182908058802c8016100b181e8802c5016180b181e860f42016081f1005940f4807a181f0c058402c4016280b04058602c9016381f14058402c6016380b0c058202c4052301f14058202c7016281f0c058402c4052100b04058a02c3016300b200f8602c9016100b10058a02c10163a770405920a4716a201f14058a0a43016200b0c058402c1052280b0c0f8802c3016480b1c0f8a02c2
    | 21 => 0xa43016100b10058a02c116a300b105a8a0a4d016403d04058a0a51016200b0c058402c1016400b0c0f8802c3016480b1c0f8a02c216af00b18058a02c2016381f14058a0a4d016200b0c059202c2016201f10058202c607a100b0c058202c401608292c0f8a02c9016301f08059402c1016380b14058402c1016400b0c14842d44016380b0c058202c416a380b140f8802c4016180b100f8402c2016300b28058e02c4052183dd40f8402c3016480b1c0f8a02c20160829041e8202c9016300b100f8402c2016300b28058c02c7016180b04058802c4016400b08058c02ca016480b093b8202c5016082904148602c5016100b1c0f840a45016083d08058a02c7016200b24149607c2
    | 22 => 0x2c3016480b1c0f8a02c2016300b1c058602c1016200b200f8a02c1016380b140f8602c2016200b14058202c5016180b18059007c301608292c0f8a02c9016300b200f8a02c1016380b1405862d46016380b2805840f42016300b14058402c7016100b04059002c307bc00b100f8402c2016300b280f8602c2016200b1405820f60016300b1405840a45016400b28058202c70162a770c058807c307bc00b20058c02c7016180b04058802c5016180b18059007c3052080b04059002c307b000b1c058807c307a100b200f842d44016280b08058e02c701620b508149607c2016180b245a8207c5016100b041eae07c5016480b18058807c2016100b18059402c6016380b0c058202c4
    | 23 => 0x2c2016080b20058607c401620291405840f42016500b14058602c6052380b24058207c4052400b24058c07c3016100b105a8202c1016303d08058602c101620290805860f42052083d20058402c1052383d080f8602c7016200b240f860f4207a100b18058a02c2016380b28058a07c4016200b0c058207c4016503d201e860a41052180b240f8602c8016280b0c058c0f42016480b20059402c1016380b14058807c2016100b18059407c3016100b10148402c107ad00b18058a02c2052080b205a9202c1016380b14058e02c403e183d08059007c2052280b041e8402c5016100b04148a02c303e200b18058e02c301608290c059402c503e200b10058602c403e100b08058c02ca
    | 24 => 0xf41016282944058802c301608290c5a8602c9016300b1c5a8402c94ee600b20058a02c301630291c059202c803e280b04058e02c5016480b08058807c4016080b1c058802c907a403d0c14820a4307b300b10058602c201608291c1e8407c3016180b24058e02ca016100b18058e02c3016080b10058a02c3016303d0c1e8402c2016080b20058607c305208290c059207c3016403d80058c02c501610291405820a4107a080b24058c0a4603e280b04058e02c5052102920058e0a41016127718058c02c5016102904148202c1016400b0c1ec00a41052180b14058402c703e280b14148602c4016182920058402c4052180b04058c02c7016180b04148602c107ab81f14059202c6
    | _ => 0
  let rule (a b c d e : Fin 5) : ℕ :=
    ((packedRow a b) >>> (17*((5*c.val+d.val)*5+e.val)))%131072
  let represented (a b c d e : Fin 5) : ℕ :=
    1+2^(6+36*a.val)+2^(12+36*b.val)+2^(18+36*c.val)+2^(24+36*d.val)+2^(30+36*e.val)
  let valid (a b c d e : Fin 5) : Prop :=
      let x := represented a b c d e
      let v := rule a b c d e
      let p := v/64
      let j := v%64
      1<p ∧ 0<j ∧ 2^180%p=1%p ∧ x%p=2^j%p ∧ 2^j+p < max (2^36+38) x
  have block00 : ∀ c d e : Fin 5, valid 0 0 c d e := by dsimp only [valid]; decide +kernel
  have block01 : ∀ c d e : Fin 5, valid 0 1 c d e := by dsimp only [valid]; decide +kernel
  have block02 : ∀ c d e : Fin 5, valid 0 2 c d e := by dsimp only [valid]; decide +kernel
  have block03 : ∀ c d e : Fin 5, valid 0 3 c d e := by dsimp only [valid]; decide +kernel
  have block04 : ∀ c d e : Fin 5, valid 0 4 c d e := by dsimp only [valid]; decide +kernel
  have block10 : ∀ c d e : Fin 5, valid 1 0 c d e := by dsimp only [valid]; decide +kernel
  have block11 : ∀ c d e : Fin 5, valid 1 1 c d e := by dsimp only [valid]; decide +kernel
  have block12 : ∀ c d e : Fin 5, valid 1 2 c d e := by dsimp only [valid]; decide +kernel
  have block13 : ∀ c d e : Fin 5, valid 1 3 c d e := by dsimp only [valid]; decide +kernel
  have block14 : ∀ c d e : Fin 5, valid 1 4 c d e := by dsimp only [valid]; decide +kernel
  have block20 : ∀ c d e : Fin 5, valid 2 0 c d e := by dsimp only [valid]; decide +kernel
  have block21 : ∀ c d e : Fin 5, valid 2 1 c d e := by dsimp only [valid]; decide +kernel
  have block22 : ∀ c d e : Fin 5, valid 2 2 c d e := by dsimp only [valid]; decide +kernel
  have block23 : ∀ c d e : Fin 5, valid 2 3 c d e := by dsimp only [valid]; decide +kernel
  have block24 : ∀ c d e : Fin 5, valid 2 4 c d e := by dsimp only [valid]; decide +kernel
  have block30 : ∀ c d e : Fin 5, valid 3 0 c d e := by dsimp only [valid]; decide +kernel
  have block31 : ∀ c d e : Fin 5, valid 3 1 c d e := by dsimp only [valid]; decide +kernel
  have block32 : ∀ c d e : Fin 5, valid 3 2 c d e := by dsimp only [valid]; decide +kernel
  have block33 : ∀ c d e : Fin 5, valid 3 3 c d e := by dsimp only [valid]; decide +kernel
  have block34 : ∀ c d e : Fin 5, valid 3 4 c d e := by dsimp only [valid]; decide +kernel
  have block40 : ∀ c d e : Fin 5, valid 4 0 c d e := by dsimp only [valid]; decide +kernel
  have block41 : ∀ c d e : Fin 5, valid 4 1 c d e := by dsimp only [valid]; decide +kernel
  have block42 : ∀ c d e : Fin 5, valid 4 2 c d e := by dsimp only [valid]; decide +kernel
  have block43 : ∀ c d e : Fin 5, valid 4 3 c d e := by dsimp only [valid]; decide +kernel
  have block44 : ∀ c d e : Fin 5, valid 4 4 c d e := by dsimp only [valid]; decide +kernel
  have check_rules : ∀ a b c d e : Fin 5,
      let x := represented a b c d e
      let v := rule a b c d e
      let p := v/64
      let j := v%64
      1<p ∧ 0<j ∧ 2^180%p=1%p ∧ x%p=2^j%p ∧ 2^j+p < max (2^36+38) x := by
    intro a b
    change ∀ c d e : Fin 5, valid a b c d e
    fin_cases a <;> fin_cases b <;> first
    | exact block00
    | exact block01
    | exact block02
    | exact block03
    | exact block04
    | exact block10
    | exact block11
    | exact block12
    | exact block13
    | exact block14
    | exact block20
    | exact block21
    | exact block22
    | exact block23
    | exact block24
    | exact block30
    | exact block31
    | exact block32
    | exact block33
    | exact block34
    | exact block40
    | exact block41
    | exact block42
    | exact block43
    | exact block44

  obtain ⟨a,b,c,d,e,ma,mb,mc,md,me,actual⟩ := ex
  obtain ⟨ia,ma₁⟩ := lift_residue a 6 ma
  obtain ⟨ib,mb₁⟩ := lift_residue b 12 mb
  obtain ⟨ic,mc₁⟩ := lift_residue c 18 mc
  obtain ⟨id,md₁⟩ := lift_residue d 24 md
  obtain ⟨ie,me₁⟩ := lift_residue e 30 me

  let v := rule ia ib ic id ie
  let p := v/64
  let j := v%64
  let x := represented ia ib ic id ie
  have cert : 1<p ∧ 0<j ∧ 2^180%p=1%p ∧ x%p=2^j%p ∧ 2^j+p < max (2^36+38) x :=
    check_rules ia ib ic id ie
  obtain ⟨hp,hj,prd,hit,small⟩ := cert
  have ca := periodic (p:=p) prd a
  rw [ma₁] at ca
  have la : (2:ℕ)^(6+36*ia.val)≤2^a := by rw [←ma₁]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)
  have cb := periodic (p:=p) prd b
  rw [mb₁] at cb
  have lb : (2:ℕ)^(12+36*ib.val)≤2^b := by rw [←mb₁]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)
  have cc := periodic (p:=p) prd c
  rw [mc₁] at cc
  have lc : (2:ℕ)^(18+36*ic.val)≤2^c := by rw [←mc₁]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)
  have cd := periodic (p:=p) prd d
  rw [md₁] at cd
  have ld : (2:ℕ)^(24+36*id.val)≤2^d := by rw [←md₁]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)
  have ce := periodic (p:=p) prd e
  rw [me₁] at ce
  have le : (2:ℕ)^(30+36*ie.val)≤2^e := by rw [←me₁]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)

  have congr : n ≡ x [MOD p] := by
    rw [actual]
    exact (((((Nat.ModEq.refl 1).add ca).add cb).add cc).add cd).add ce
  have xn : x≤n := by
    dsimp only [x,represented]
    clear * - actual la lb lc ld le
    omega
  exact proper_divisor h hp hj (small.trans_le (max_le (Nat.succ_le_of_lt size) xn)) (congr.trans hit)
/-- Above the proven finite threshold, every solution has at least seven binary ones. -/
theorem at_least_seven_binary_ones {n : ℕ} (h : Erdos1142Prop n) (big : 2^36+37<n) :
    7≤n.bitIndices.length := by
  by_contra! short
  exact rule_excludes h big (six_classes h big (by omega))


set_option maxHeartbeats 2000000 in
/-- At weight seven the forced modulus already forces two coincident exponent residues. -/
theorem no_distinct_seven (s : Finset ℕ) (sub : s⊆range 36) (card : s.card=7) :
    ¬137085∣∑ j∈s, 2^j := by
  let stride : ℕ := 1048576
  let D : ℕ := 137085
  let packed : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1
    (fun i prev => prev ||| (prev <<< (stride+2^i%D)))
  have packed_succ (i : ℕ) : packed (i+1) = packed i ||| (packed i <<< (stride+2^i%D)) := rfl

  have support (i : ℕ) (s : Finset ℕ) (sub : s⊆range i) :
      (packed i).testBit (s.card*stride+∑ j∈s, 2^j%D)=true := by
    induction i generalizing s with
    | zero => have z : s=∅ := Finset.Subset.antisymm (by simpa only [range_zero] using sub) (Finset.empty_subset s)
              simp [z,packed]
    | succ i ih =>
      rw [packed_succ,Nat.testBit_or,Bool.or_eq_true]
      by_cases hi : i∈s
      · let t := s.erase i
        have st : t⊆range i := by
          intro j hj
          obtain ⟨ne,old⟩ := mem_erase.mp hj
          exact mem_range.mpr (by have h := mem_range.mp (sub old); omega)
        have reachable := ih t st
        have fresh : i∉t := notMem_erase _ _
        have si : insert i t=s := insert_erase hi
        have val : s.card*stride+∑ j∈s, 2^j%D =
            (t.card*stride+∑ j∈t, 2^j%D)+(stride+2^i%D) := by
          conv_lhs => rw [←si,card_insert_of_notMem fresh,sum_insert fresh]
          ring
        exact Or.inr (by rw [val]; simp [Nat.testBit_shiftLeft,reachable])
      · exact Or.inl (ih s (by intro j hj; have h := mem_range.mp (sub hj); apply mem_range.mpr; have ne : j≠i := fun e => hi (e▸hj); omega))

  have excludes : ∀ k : Fin 8, (packed 36).testBit (7*stride+D*k.val)=false := by decide +kernel
  intro dvd
  have sumcong : (∑ j∈s, 2^j%D) ≡ ∑ j∈s, 2^j [MOD D] := by
    apply Nat.ModEq.sum
    intro j _
    exact Nat.mod_modEq _ _
  have dsum : D ∣ ∑ j∈s, 2^j%D := Nat.modEq_zero_iff_dvd.mp
    (sumcong.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
  obtain ⟨k,hk⟩ := dsum
  have bound : (∑ j∈s, 2^j%D) ≤ s.card*(D-1) := by
    calc _ ≤ ∑ _j∈s, (D-1) := sum_le_sum fun j _ => by have t := Nat.mod_lt (2^j) (by decide : 0<D); omega
         _ = _ := by simp
  rw [card,hk] at bound
  have small : k<8 := by dsimp only [D] at bound; omega
  have got := support 36 s sub
  rw [card,hk] at got
  have bad := excludes ⟨k,small⟩
  exact Bool.noConfusion (got.symm.trans bad)

private theorem power_mod {p m : ℕ} (per : 2^m ≡ 1 [MOD p]) (k : ℕ) : 2^k ≡ 2^(k%m) [MOD p] := by
  have fac : 2^k=2^(k%m)*(2^m)^(k/m) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [fac]
  simpa only [one_pow,mul_one] using (per.pow (k/m)).mul_left (2^(k%m))
private theorem lift5 {e z : ℕ} (bound : e<180) (eq : e%36=z) : ∃ j : Fin 5, e=z+36*j.val :=
  ⟨⟨e/36,by omega⟩,by change e=z+36*(e/36); omega⟩

set_option maxHeartbeats 4000000 in
/-- Any seven-term support with a repeated exponent class modulo 36 and the five
indicated relative classes is impossible above the explicit fixed threshold. -/
theorem normalized_seven_excludes {n : ℕ} (h : Erdos1142Prop n) (big : 2^60+631<n)
    {s t a b c d e : ℕ} (actual : n=2^s+2^t+2^a+2^b+2^c+2^d+2^e)
    (mt : t%36=s%36) (ma : a%36=(s+7)%36) (mb : b%36=(s+13)%36)
    (mc : c%36=(s+19)%36) (md : d%36=(s+25)%36) (me : e%36=(s+31)%36) : False := by
  let u := fun k : ℕ => (k+180-s%180)%180
  let rules : List (ℕ × ℕ) := [(11,10),(31,5),(41,20),(61,60),(331,30),(631,45),(151,15)]
  let table (p : ℕ) : ℕ := match p with
    | 11 => 0x51831c9102201280
    | 31 => 0x4000000000003000002001140
    | 41 => 0xa2c03110003454800000003801804c90100040000000083c30001c2001500
    | 61 => 0x1e7e483495386ad6d98a53a891af8d99b9b9ce2f0545edd8f34a9b09e50dd868dbc4732a083d7303c47582181f00
    | 331 => 0xf4004400004800000000004c000000000000000000001950000000000000000000000000000000000000000000068054000000000000000800000000000d0000000000000000000000000000000000000000000000000000000000006c000058000000000000000000000000000000024000000000000000000001d38000000000000000000001800000000000000000000000000000000700000c0000000000000000000000000000000000000000000000000000000000007000000000005c000000000000000600b000000000000000000000000000000000000000000005280000000000000000000004000000000003000002001780
    | 631 => 0xd0000000000000003800000000000000000000000000000003c0000000000000000000000000000000000027000013000000000000000000000400000000000000000000000000000000000000000000009000000000000000000000000000a0000000000051c000000000000000000000000000000000000000025440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000019000000000000000000000000000000a4000000000000002100000054074000000000000000000000000000002c00000000c00000000000000000000000000000000000000000098048000000000000000000000000000000000800000000000000000001b00000000000000000002400000000000000000000000000000000000000000000000000000000001800000000000000000000002000000000000000000002b0002c000000000000000000000000000000000000000700000000068000000002300000000000000000000000000001700000000001f000000000a80000000000000000000006000000000880000000000000580000780000000000000005000000000000000000000004000000000003000002001b40
    | 151 => 0x700000000000000a0000000000000000002000000000000000000000000000002c000000000000e00000000000000000600000024000000000000000000000000000000d0000000050000000000000000003000040000000000030000020013c0
    | _ => 0
  let discrete (p n : ℕ) : ℕ := ((table p) >>> (6*(n%p)))%64
  let value (a b c d e f : Fin 5) : ℕ := 1+2^(36*a.val)+2^(7+36*b.val)+
      2^(13+36*c.val)+2^(19+36*d.val)+2^(25+36*e.val)+2^(31+36*f.val)
  let good (a b c d e f : Fin 5) : Bool :=
    let n:=value a b c d e f
    rules.any fun (p,t) => let j:=discrete p n
      decide (1<p ∧ p≤631 ∧ 0<t ∧ t≤60 ∧ 2^t%p=1%p ∧ 2^180%p=1%p ∧ 0<j ∧ n%p=2^j%p)
  have block00 : ∀ c d e f : Fin 5, good 0 0 c d e f=true := by decide +kernel
  have block01 : ∀ c d e f : Fin 5, good 0 1 c d e f=true := by decide +kernel
  have block02 : ∀ c d e f : Fin 5, good 0 2 c d e f=true := by decide +kernel
  have block03 : ∀ c d e f : Fin 5, good 0 3 c d e f=true := by decide +kernel
  have block04 : ∀ c d e f : Fin 5, good 0 4 c d e f=true := by decide +kernel
  have block10 : ∀ c d e f : Fin 5, good 1 0 c d e f=true := by decide +kernel
  have block11 : ∀ c d e f : Fin 5, good 1 1 c d e f=true := by decide +kernel
  have block12 : ∀ c d e f : Fin 5, good 1 2 c d e f=true := by decide +kernel
  have block13 : ∀ c d e f : Fin 5, good 1 3 c d e f=true := by decide +kernel
  have block14 : ∀ c d e f : Fin 5, good 1 4 c d e f=true := by decide +kernel
  have block20 : ∀ c d e f : Fin 5, good 2 0 c d e f=true := by decide +kernel
  have block21 : ∀ c d e f : Fin 5, good 2 1 c d e f=true := by decide +kernel
  have block22 : ∀ c d e f : Fin 5, good 2 2 c d e f=true := by decide +kernel
  have block23 : ∀ c d e f : Fin 5, good 2 3 c d e f=true := by decide +kernel
  have block24 : ∀ c d e f : Fin 5, good 2 4 c d e f=true := by decide +kernel
  have block30 : ∀ c d e f : Fin 5, good 3 0 c d e f=true := by decide +kernel
  have block31 : ∀ c d e f : Fin 5, good 3 1 c d e f=true := by decide +kernel
  have block32 : ∀ c d e f : Fin 5, good 3 2 c d e f=true := by decide +kernel
  have block33 : ∀ c d e f : Fin 5, good 3 3 c d e f=true := by decide +kernel
  have block34 : ∀ c d e f : Fin 5, good 3 4 c d e f=true := by decide +kernel
  have block40 : ∀ c d e f : Fin 5, good 4 0 c d e f=true := by decide +kernel
  have block41 : ∀ c d e f : Fin 5, good 4 1 c d e f=true := by decide +kernel
  have block42 : ∀ c d e f : Fin 5, good 4 2 c d e f=true := by decide +kernel
  have block43 : ∀ c d e f : Fin 5, good 4 3 c d e f=true := by decide +kernel
  have block44 : ∀ c d e f : Fin 5, good 4 4 c d e f=true := by decide +kernel
  have valid (a b c d e f : Fin 5) : ∃ p t j : ℕ, 1<p ∧ p≤631 ∧ 0<t ∧ t≤60 ∧
      2^t ≡ 1 [MOD p] ∧ 2^180 ≡ 1 [MOD p] ∧ 0<j ∧ value a b c d e f ≡ 2^j [MOD p] := by
    have cert : good a b c d e f=true := by
      fin_cases a <;> fin_cases b
      · exact block00 c d e f
      · exact block01 c d e f
      · exact block02 c d e f
      · exact block03 c d e f
      · exact block04 c d e f
      · exact block10 c d e f
      · exact block11 c d e f
      · exact block12 c d e f
      · exact block13 c d e f
      · exact block14 c d e f
      · exact block20 c d e f
      · exact block21 c d e f
      · exact block22 c d e f
      · exact block23 c d e f
      · exact block24 c d e f
      · exact block30 c d e f
      · exact block31 c d e f
      · exact block32 c d e f
      · exact block33 c d e f
      · exact block34 c d e f
      · exact block40 c d e f
      · exact block41 c d e f
      · exact block42 c d e f
      · exact block43 c d e f
      · exact block44 c d e f
    obtain ⟨⟨p,t⟩,_,okay⟩ := List.any_eq_true.mp cert
    exact ⟨p,t,_,of_decide_eq_true okay⟩
  have us : u s=0 := by dsimp only [u]; omega
  obtain ⟨it,et⟩ := lift5 (e:=u t) (z:=0) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - mt; omega)
  obtain ⟨ia,ea⟩ := lift5 (e:=u a) (z:=7) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - ma; omega)
  obtain ⟨ib,eb⟩ := lift5 (e:=u b) (z:=13) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - mb; omega)
  obtain ⟨ic,ec⟩ := lift5 (e:=u c) (z:=19) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - mc; omega)
  obtain ⟨id,ed⟩ := lift5 (e:=u d) (z:=25) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - md; omega)
  obtain ⟨ie,ee⟩ := lift5 (e:=u e) (z:=31) (Nat.mod_lt _ (by decide)) (by dsimp only [u]; clear * - me; omega)
  obtain ⟨p,m,j,hp,pb,mp,mbd,period,full,jp,hit⟩ := valid it ia ib ic id ie
  have shift (k : ℕ) : 2^k ≡ 2^s*2^(u k) [MOD p] := by
    have ph : (s+u k)%180=k%180 := by dsimp only [u]; omega
    have right := power_mod full (s+u k)
    rw [ph,pow_add] at right
    exact (power_mod full k).trans right.symm
  have cg : n ≡ 2^s*value it ia ib ic id ie [MOD p] := by
    rw [actual]
    have z := ((((((shift s).add (shift t)).add (shift a)).add (shift b)).add (shift c)).add (shift d)).add (shift e)
    rw [us,et,ea,eb,ec,ed,ee] at z
    simpa only [value,pow_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one] using z
  let v := (s+j-1)%m+1
  have step : 2^(s+j) ≡ 2^v [MOD p] := by
    have raw := (power_mod period (s+j-1)).mul_right 2
    rw [←pow_succ,←pow_succ,show s+j-1+1=s+j by omega] at raw
    exact raw
  have fullhit : n ≡ 2^v [MOD p] := by
    have tmp := cg.trans (hit.mul_left (2^s))
    rw [←pow_add] at tmp
    exact tmp.trans step
  have hv : 0<v ∧ v≤60 := by dsimp only [v]; have idx := Nat.mod_lt (s+j-1) mp; omega
  have powle := Nat.pow_le_pow_right (by decide : 1≤2) hv.2
  have hr := h.2 v hv.1 (by omega)
  have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq fullhit)
  rcases hr.eq_one_or_self_of_dvd p dvd with eq|eq <;> omega

private theorem phase {p m : ℕ} (per : 2^m ≡ 1 [MOD p]) (k : ℕ) :
    2^k ≡ 2^(k%m) [MOD p] := by
  have fac : 2^k=2^(k%m)*(2^m)^(k/m) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [fac]
  simpa only [one_pow,mul_one] using (per.pow (k/m)).mul_left (2^(k%m))

private theorem forced_modulus {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
    137085 ∣ n := by
  have dv3 := forced h (p:=3) (by decide) size (by decide) (by decide +kernel)
  have dv5 := forced h (p:=5) (by decide) size (by decide) (by decide +kernel)
  have dv13 := forced h (p:=13) (by decide) size (by decide) (by decide +kernel)
  have dv19 := forced h (p:=19) (by decide) size (by decide) (by decide +kernel)
  have dv37 := forced h (p:=37) (by decide) size (by decide) (by decide +kernel)
  have partialD : 10545 ∣ n := (by decide : Nat.Coprime 285 37).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 15 19).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd dv3 dv5) dv19) dv37
  exact (by decide : Nat.Coprime 10545 13).mul_dvd_of_dvd_of_dvd partialD dv13

private theorem repeated_phase {S : Finset ℕ} (card : S.card=7)
    (dv : 137085∣∑ i∈S, 2^i) : ∃ s∈S, ∃ t∈S, s≠t ∧ s%36=t%36 := by
  by_contra none
  let f := fun i : ℕ => i%36
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro s hs t ht eq
    by_contra ne
    exact none ⟨s,hs,t,ht,ne,eq⟩
  let R := S.image f
  have sub : R⊆range 36 := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have size : R.card=7 := (Finset.card_image_of_injOn inj).trans card
  apply no_distinct_seven R sub size
  have cg : (∑ i∈S, 2^i) ≡ ∑ i∈S, 2^(f i) [MOD 137085] := by
    apply Nat.ModEq.sum
    exact fun i _ => phase (by decide : 2^36 ≡ 1 [MOD 137085]) i
  have eq : (∑ i∈R, 2^i) = ∑ i∈S, 2^(f i) := Finset.sum_image inj
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mp (cg.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))

set_option maxHeartbeats 2400000 in
/-- A repeated exponent, counted twice, leaves five distinct relative phases modulo 36. -/
theorem shape {n : ℕ} (h : Erdos1142Prop n) (large : 2^60+631<n)
    (weight : n.bitIndices.length=7) :
    ∃ s t a b c d e : ℕ, n=2^s+2^t+2^a+2^b+2^c+2^d+2^e ∧
      t%36=s%36 ∧ a%36=(s+7)%36 ∧ b%36=(s+13)%36 ∧
      c%36=(s+19)%36 ∧ d%36=(s+25)%36 ∧ e%36=(s+31)%36 := by
  let S := n.bitIndices.toFinset
  have card : S.card=7 := (List.toFinset_card_of_nodup Nat.bitIndices_nodup).trans weight
  have total : (∑ i∈S, 2^i)=n := Finset.sum_toFinset_bitIndices_two_pow n
  have size : 2^36+37<n := (by decide : 2^36+37<2^60+631).trans large
  have dv := forced_modulus h size
  obtain ⟨s,hs,t,ht,ne,mt⟩ := repeated_phase card (by rw [total]; exact dv)
  let R := (S.erase s).erase t
  have ht' : t∈S.erase s := mem_erase.mpr ⟨ne.symm,ht⟩
  have cr : R.card=5 := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem ht',Finset.card_erase_of_mem hs,card]
  have rest : n=2^s+2^t+∑ i∈R, 2^i := by
    have es := Finset.sum_erase_add S (fun i => (2:ℕ)^i) hs
    have et := Finset.sum_erase_add (S.erase s) (fun i => (2:ℕ)^i) ht'
    change (∑ i∈R, 2^i) + 2^t = _ at et
    omega
  let xs := R.toList
  have length : xs.length=5 := (Finset.length_toList _).trans cr
  obtain ⟨a,b,c,d,e,ls⟩ := five_list length
  have five : (∑ i∈R, 2^i)=2^a+2^b+2^c+2^d+2^e := by
    have eq := List.sum_toFinset (fun i => (2:ℕ)^i) R.nodup_toList
    rw [Finset.toList_toFinset] at eq
    change (∑ i∈R, 2^i)=(xs.map (fun i => 2^i)).sum at eq
    rw [eq,ls]
    simp [Nat.add_assoc]
  let v := fun i : ℕ => (i+72-s%36-1)%36
  let val (j : ℕ) : ℕ := 2^j
  let y := 1+val (v a)+val (v b)+val (v c)+val (v d)+val (v e)
  have per : 2^36 ≡ 1 [MOD 959595] := by decide
  have shift (i : ℕ) : 2^i ≡ 2^(s+1)*2^(v i) [MOD 959595] := by
    have steps : (s+1+v i)%36=i%36 := by dsimp only [v]; omega
    have rt := phase per (s+1+v i)
    rw [steps,pow_add] at rt
    exact (phase per i).trans rt.symm
  have same : 2^t ≡ 2^s [MOD 959595] := by
    have q := phase per t
    rw [←mt] at q
    exact q.trans (phase per s).symm
  have pair : 2^s+2^t ≡ 2^(s+1) [MOD 959595] := by
    simpa only [pow_succ,Nat.mul_two] using (Nat.ModEq.refl (2^s)).add same
  have cg : n ≡ 2^(s+1)*y [MOD 959595] := by
    have z := (((((pair.add (shift a)).add (shift b)).add (shift c)).add (shift d)).add (shift e))
    rw [rest,five]
    simpa only [y,val,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using z
  have prod : 137085∣2^(s+1)*y := Nat.modEq_zero_iff_dvd.mp
    ((cg.of_dvd (by decide : 137085∣959595)).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have dy : 137085∣y := ((by decide : Nat.Coprime 137085 2).pow_right (s+1)).dvd_of_dvd_mul_left prod
  have avoid (j : ℕ) (eq : y ≡ 2^j [MOD 7]) : False := by
    have hit := (cg.of_dvd (by decide : 7∣959595)).trans (eq.mul_left (2^(s+1)))
    rw [←pow_add] at hit
    have step := (phase (by decide : 2^3 ≡ 1 [MOD 7]) (s+j)).mul_right 2
    rw [←pow_succ,←pow_succ,show s+j+1=s+1+j by omega] at step
    have low : (s+j)%3+1≤3 := by omega
    have small := Nat.pow_le_pow_right (by decide : 1≤2) low
    exact residue h (p:=7) (by decide) (by omega) (by omega) (hit.trans step)
  have each := checked_tuple (v a) (v b) (v c) (v d) (v e)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) dy
    ⟨fun eq => avoid 0 eq,fun eq => avoid 1 eq,fun eq => avoid 2 eq⟩
  have all (z : ℕ) (mem : z∈([6,12,18,24,30] : List ℕ)) : ∃ T∈R, v T=z := by
    have hm : z∈xs.map v := by simpa only [ls,List.map_cons,List.map_nil] using each z mem
    obtain ⟨T,hT,eq⟩ := List.mem_map.mp hm
    exact ⟨T,Finset.mem_toList.mp hT,eq⟩
  obtain ⟨A,hA,mA⟩ := all 6 (by decide)
  obtain ⟨B,hB,mB⟩ := all 12 (by decide)
  obtain ⟨C,hC,mC⟩ := all 18 (by decide)
  obtain ⟨D,hD,mD⟩ := all 24 (by decide)
  obtain ⟨E,hE,mE⟩ := all 30 (by decide)
  let selected : Finset ℕ := {A,B,C,D,E}
  have sub : selected⊆R := by
    intro T hT
    simp only [selected,mem_insert,mem_singleton] at hT
    rcases hT with rfl|rfl|rfl|rfl|rfl <;> assumption
  have separate {i k j l : ℕ} (hi : v i=j) (hk : v k=l) (numbers : j≠l) : i≠k :=
    fun eq => numbers (hi.symm.trans ((congrArg v eq).trans hk))
  have AB : A≠B := separate mA mB (by decide)
  have AC : A≠C := separate mA mC (by decide)
  have AD : A≠D := separate mA mD (by decide)
  have AE : A≠E := separate mA mE (by decide)
  have BC : B≠C := separate mB mC (by decide)
  have BD : B≠D := separate mB mD (by decide)
  have BE : B≠E := separate mB mE (by decide)
  have CD : C≠D := separate mC mD (by decide)
  have CE : C≠E := separate mC mE (by decide)
  have DE : D≠E := separate mD mE (by decide)
  have count : selected.card=5 := by simp [selected,AB,AC,AD,AE,BC,BD,BE,CD,CE,DE]
  have sel : selected=R := Finset.eq_of_subset_of_card_le sub (by rw [count,cr])
  refine ⟨s,t,A,B,C,D,E,?_,mt.symm,?_,?_,?_,?_,?_⟩
  · rw [←sel] at rest
    simpa [selected,AB,AC,AD,AE,BC,BD,BE,CD,CE,DE,Nat.add_assoc] using rest
  all_goals dsimp only [v] at mA mB mC mD mE
  all_goals clear * - mA mB mC mD mE; omega

/-- Above the explicit finite threshold a solution would need at least eight binary ones. -/
theorem eight_ones {n : ℕ} (h : Erdos1142Prop n) (big : 2^60+631<n) :
    8≤n.bitIndices.length := by
  by_contra! small
  have seven := at_least_seven_binary_ones h ((by decide : 2^36+37<2^60+631).trans big)
  obtain ⟨s,t,a,b,c,d,e,actual,mt,ma,mb,mc,md,me⟩ := shape h big (by omega)
  exact normalized_seven_excludes h big actual mt ma mb mc md me


/-- Every infinite solution set supplies a uniform bound on the least
survivor of each truncated prime sieve. Together with main and the CRT
construction this identifies the precise remaining assertion. -/
theorem boundedness_necessary (inf : Infinite {n : ℕ | Erdos1142Prop n}) : H2 := by
  intro L
  have more := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp inf)
  obtain ⟨n,hn,gt⟩ := more (max L (2^60+631))
  have nL : L≤n := ((le_max_left _ _).trans_lt gt).le
  have size : 2^60+631<n := (le_max_right _ _).trans_lt gt
  have digits := eight_ones hn size
  refine ⟨n,fun B => Nat.sInf_le ⟨nL,digits,?_⟩⟩
  intro k p hk ht pp _ dvd
  have pr := hn.2 k hk ht
  exact ((Nat.prime_dvd_prime_iff_eq pp pr).mp dvd).symm

/-- Boundedness of the least finite-sieve survivor is equivalent to the
infinitude in Erdős 1142. The CRT side has been discharged unconditionally. -/
theorem boundedness_iff : H2 ↔ Infinite {n : ℕ | Erdos1142Prop n} :=
  ⟨main finite_sieve_unbounded, boundedness_necessary⟩

end OMA.R_Erdos1142_erdos_1142_R2
