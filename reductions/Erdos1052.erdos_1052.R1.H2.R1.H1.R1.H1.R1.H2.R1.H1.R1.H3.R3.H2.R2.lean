import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3

/-!
Write the exponent as 8m. Factor the seed 256^m+1 and replace each ordinary
prime p by the factors of p+1. Stop at 2, 3, 37 and 257. After canceling
38=2*19 for the known member 37, the balance determines the number of visits
to every odd prime. Multiplicativity transfers the odd visit budgets and a
strict upper bound for the terminal product to the smaller seed 256^d+1 for
every divisor d of m.

This reduces the problem to bounding prime indices and finding one obstruction
on each surviving prime-power tower. The finite certificates rule out 42 prime
indices and six squares. The earlier pair-cover reduction by RGerhardt-Pressmind
in the first reduction of this step uses the same cancellation of 37.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2

open Finset

private def stops : Finset ℕ := {2,3,37,257}

/-- Count a marked prime at every visit. Stop at the five distinguished primes. At each other
odd prime factor p, open p+1 as one 2 and the factors of (p+1)/2. -/
private def node (r : ℕ) (p : ℕ) : ℕ :=
  (if r = p then 1 else 0) +
  (if h : 2 < p ∧ p ∉ stops then
    (if r = 2 then 1 else 0) +
    ((((p+1)/2).primeFactorsList.attach).map (fun q =>
      node r q.val)).sum else 0)
termination_by p
decreasing_by
  have := Nat.le_of_mem_primeFactorsList q.property
  omega

private def visits (r x : ℕ) : ℕ := (x.primeFactorsList.map (node r)).sum

private theorem vp {p : ℕ} (r : ℕ) (hp : p.Prime) : visits r p = node r p := by
  simp [visits,Nat.primeFactorsList_prime hp]

private theorem vm (r x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    visits r (x*y) = visits r x + visits r y := by
  simpa [visits] using ((Nat.perm_primeFactorsList_mul hx hy).map (node r)).sum_eq

private theorem terminal (r p : ℕ) (hp : p ∈ stops) :
    visits r p = if r = p then 1 else 0 := by
  have prime : p.Prime := by
    simp only [stops,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  rw [vp r prime,node]; simp [hp]

private theorem vtwo (r : ℕ) : visits r 2 = if r = 2 then 1 else 0 :=
  terminal r 2 (by decide)

private theorem step (r p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ∉ stops) :
    visits r p = visits r (p+1) + (if r = p then 1 else 0) := by
  have hh := hp.eq_two_or_odd.resolve_left h2
  have hgt : 2 < p := by have := hp.two_le; omega
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_rhs => rw [he,vm _ _ _ (by decide) (by omega),vtwo]
  rw [vp r hp,node]
  simp [hgt,hz,visits,List.map_subtype,add_comm]

private theorem visits_pow (r x : ℕ) (hx : x ≠ 0) (k : ℕ) :
    visits r (x^k) = k * visits r x := by
  induction k with
  | zero => simp [visits]
  | succ k ih => rw [pow_succ,vm _ _ _ (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem visits_prod (r : ℕ) (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≠ 0) :
    visits r (∏ p ∈ P,f p) = ∑ p ∈ P, visits r (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [visits]
  | insert p P h ih =>
    have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (mem_insert_of_mem hq)
    rw [prod_insert h,sum_insert h,vm _ _ _ (hf p (mem_insert_self ..))
      (prod_ne_zero_iff.mpr h'),ih h']

private def forbidden : Finset ℕ := {5,7,11,17,19,43,67,83,331,661}

private def budget (r : ℕ) := if r=3 then 5 else if r ∈ forbidden then 0 else 1

private def viable (d : ℕ) : Prop :=
  ∀ r : ℕ, r ≠ 2 → visits r (256^d+1) ≤ budget r

private theorem mono_dvd (r : ℕ) {x y : ℕ} (xy : x∣y) (hy : y ≠ 0) :
    visits r x ≤ visits r y := by
  obtain ⟨z,rfl⟩ := xy
  rw [vm _ _ _ (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private theorem seed_dvd {d m : ℕ} (hm : Odd m) (hd : d∣m) : 256^d+1 ∣ 256^m+1 := by
  obtain ⟨k,rfl⟩ := hd
  have h := Odd.nat_add_dvd_pow_add_pow (256^d : ℕ) 1 (Odd.of_dvd_nat hm (dvd_mul_left k d))
  simpa [← pow_mul] using h

private theorem descent {a : ℕ} {T : Finset ℕ} (h37 : 37 ∈ T)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (eqn : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    (r : ℕ) :
    visits r (2^a+1) + 21*(if r=2 then 1 else 0) =
      a*(if r=2 then 1 else 0) + 5*(if r=3 then 1 else 0) +
      (if r=257 then 1 else 0) + (if r=37 then 1 else 0) +
      (if r ∈ T.erase 37 then 1 else 0) := by
  classical
  let S := T.erase 37
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h37,← mul_prod_erase T (fun p : ℕ => p) h37] at eqn
  have E : (2^a+1)*2^22*(∏ p ∈ S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p ∈ S,p) := by
    dsimp only [S]
    nlinarith only [eqn]
  have pos (p : ℕ) (h : p ∈ S) := (prime p (mem_of_mem_erase h)).1.ne_zero
  have pos' (p : ℕ) (_ : p ∈ S) : p+1≠0 := by omega
  have V := congrArg (visits r) E
  rw [vm _ _ _ (by positivity) (prod_ne_zero_iff.mpr pos'),vm _ _ _ (by positivity) (by positivity),
    vm _ _ _ (by positivity) (prod_ne_zero_iff.mpr pos),vm _ _ _ (by positivity) (by decide),
    vm _ _ _ (by decide) (by decide),vm _ _ _ (by decide) (by decide),
    visits_pow _ _ (by decide),visits_pow _ _ (by decide),visits_pow _ _ (by decide),
    vtwo,terminal r 3 (by decide),terminal r 37 (by decide),terminal r 257 (by decide),
    visits_prod _ _ _ pos',visits_prod _ _ _ pos] at V
  have cancel : (∑ p ∈ S, visits r p) = (∑ p ∈ S, visits r (p+1)) +
      (if r∈S then 1 else 0) := by
    calc _ = ∑ p ∈ S,(visits r (p+1) + (if p=r then 1 else 0)) := by
               apply sum_congr rfl
               intro p h
               obtain ⟨pr,two,off⟩ := prime p (mem_of_mem_erase h)
               have n37 := (mem_erase.mp h).1
               have out : p ∉ stops := by
                 simp only [mem_insert,mem_singleton,stops] at off ⊢
                 tauto
               simpa only [eq_comm] using step r p pr two out
         _ = _ := by simp [sum_add_distrib]
  rw [cancel] at V
  change _ = _ + (if r∈S then 1 else 0)
  by_cases e : r=2 <;> simp [e] at V ⊢ <;> omega

private theorem inherited {a m : ℕ} {T : Finset ℕ} (hm : Odd m) (ha : a=8*m)
    (h37 : 37 ∈ T)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (eqn : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    {d : ℕ} (hd : d ∣ m) : viable d := by
  intro r ne
  have h := descent h37 prime eqn r
  have ex (hr : r ∈ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) : r ∉ T.erase 37 :=
    fun mem => (prime r (mem_of_mem_erase mem)).2.2 hr
  have small : visits r (2^a+1) ≤ budget r := by
    by_cases e3 : r=3
    · subst r
      simpa [budget,ex (by decide : 3 ∈ _)] using h.le
    by_cases e37 : r=37
    · subst r
      simpa [budget,forbidden] using h.le
    by_cases e257 : r=257
    · subst r
      simpa [budget,forbidden,ex (by decide : 257 ∈ _)] using h.le
    by_cases f : r ∈ forbidden
    · have sub : forbidden ⊆ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) := by decide
      simpa [budget,ne,e3,e37,e257,f,ex (sub f)] using h.le
    · simp [budget,e3,f]
      simp [ne,e3,e37,e257] at h
      split_ifs at h <;> omega
  rw [ha,pow_mul,show (2:ℕ)^8=256 by decide] at small
  exact (mono_dvd _ (seed_dvd hm hd) (by positivity)).trans small

private def mass (x : ℕ) := ∏ r ∈ stops, r^(visits r x)

private theorem mm (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    mass (x*y) = mass x * mass y := by simp [mass,vm _ _ _ hx hy,pow_add,Finset.prod_mul_distrib]

private theorem lift_mass (x : ℕ) (hx : x ≠ 0)
    (h : ∀ p, p.Prime → p ∣ x → p ≤ mass p) : x ≤ mass x := by
  induction x using Nat.recOnMul with
  | zero => contradiction
  | one => simp [mass,visits]
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    have za : a ≠ 0 := left_ne_zero_of_mul hx
    have zb : b ≠ 0 := right_ne_zero_of_mul hx
    rw [mm _ _ za zb]
    exact Nat.mul_le_mul (ha za (fun p hp hd => h p hp (hd.mul_right b)))
      (hb zb (fun p hp hd => h p hp (hd.mul_left a)))

private theorem mass_ge (x : ℕ) (hx : x ≠ 0) : x ≤ mass x := by
  apply lift_mass _ hx
  suffices hp : ∀ p, p.Prime → p ≤ mass p by exact fun p h _ => hp p h
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hz : p ∈ stops
    · have eq : mass p = p := by
        classical
        simp [mass,terminal _ _ hz,apply_ite,hz]
      omega
    have h2 : p ≠ 2 := fun h => hz (h ▸ (by decide : 2 ∈ stops))
    have half : (p+1)/2 < p := by have := hp.two_le; omega
    have nz : (p+1)/2 ≠ 0 := by have := hp.two_le; omega
    have bound := lift_mass _ nz (fun q hq hd => ih q ((Nat.le_of_dvd (by omega) hd).trans_lt half) hq)
    have odd := hp.eq_two_or_odd.resolve_left h2
    have he : p+1 = 2*((p+1)/2) := by omega
    have eq : mass p = mass (p+1) := by
      apply Finset.prod_congr rfl
      intro r hr
      have ne : r ≠ p := fun eq => hz (eq ▸ hr)
      simp [step _ p hp h2 hz,ne]
    rw [eq,he,mm _ _ (by decide) nz,show mass 2 = 2 by simp [mass,vtwo,apply_ite,stops]]
    omega

private theorem mass_formula (x : ℕ) :
    mass x = 2^(visits 2 x)*3^(visits 3 x)*37^(visits 37 x)*257^(visits 257 x) := by
  simp [mass,stops]; ring

private def narrow (d : ℕ) : Prop :=
  2^21 * mass (256^d+1) < (3^5*37*257)*(256^d+1)

private theorem partial_mass {B D : ℕ} (dv : D ∣ B) (nz : B≠0)
    (h : 2^21*mass B < (3^5*37*257)*B) :
    2^21*mass D < (3^5*37*257)*D := by
  obtain ⟨c,rfl⟩ := dv
  have cn := right_ne_zero_of_mul nz
  have cm := mass_ge c cn
  rw [mm _ _ (left_ne_zero_of_mul nz) cn,← mul_assoc,← mul_assoc] at h
  exact lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ cm).trans_lt h) (Nat.zero_le _)

private theorem narrow_of {a m : ℕ} {T : Finset ℕ} (hm : Odd m) (ha : a=8*m)
    (h37 : 37 ∈ T)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (eqn : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    {d : ℕ} (hd : d ∣ m) : narrow d := by
  have V := descent h37 prime eqn
  have out (r : ℕ) (h : r ∈ ({2,3,257} : Finset ℕ)) : r ∉ T.erase 37 := by
    intro mem
    obtain ⟨_,ne,off⟩ := prime r (mem_of_mem_erase mem)
    simp only [mem_insert,mem_singleton] at h off
    tauto
  have v2 : visits 2 (2^a+1)+21=a := by simpa [out 2 (by decide)] using V 2
  have v3 : visits 3 (2^a+1)=5 := by simpa [out 3 (by decide)] using V 3
  have v37 : visits 37 (2^a+1)=1 := by simpa using V 37
  have v257 : visits 257 (2^a+1)=1 := by simpa [out 257 (by decide)] using V 257
  have id : 2^21*mass (2^a+1) = (3^5*37*257)*2^a := by
    rw [mass_formula,v3,v37,v257]
    conv_rhs => rw [← v2,pow_add]
    ring
  have bound : 2^21*mass (2^a+1) < (3^5*37*257)*(2^a+1) := by rw [id]; omega
  rw [ha,pow_mul,show (2:ℕ)^8=256 by decide] at bound
  exact partial_mass (seed_dvd hm hd) (by positivity) bound

private theorem rough {m a q : ℕ} (om : Odd m) (eq : a=8*m) (pr : q.Prime) (dv : q∣m)
    (sieve : ∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) : 53 ≤ q := by
  by_contra! small
  have tab : ∀ z : Fin 53, z.val.Prime → 8*z.val ≤ 400 ∧
      8*z.val ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by decide
  obtain ⟨hi,out⟩ := tab ⟨q,small⟩ pr
  have pos := pr.pos
  obtain ⟨k,hk⟩ := dv
  have ok : Odd k := Odd.of_dvd_nat om (hk ▸ dvd_mul_left k q)
  obtain ⟨j,hj⟩ := ok
  have e : a = 8*q+(2*(8*q))*j := by rw [eq,hk,hj]; ring
  apply sieve (8*q) (by omega) hi out
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

private def atoms : Finset ℕ := {5,7,11,13,17,19,29,43,67,97,173,1019,1091,1579,1669,2683,3541,3617,4289,6113,6277,6763,7457,7649,11489,14177,15329,16097,17729,19777,23873,33889,37057,38113,40357,40577,41729,43609,43627,43969,50849,56843,58913,65809,75323,80449,80713,94529,118529,122561,129313,131617,149377,166081,203617,261761,275393,290497,341057,451937,686177,744721,782209,784961,998561,1201217,1211489,1452833,1489441,2483777,6925153,10137857,11788129,23576257,24403009}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
private theorem atom_prime {p : ℕ} (mem : p ∈ atoms) : p.Prime := by
  simp only [atoms,mem_insert,mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl <;> norm_num

/-- A route from a prime factor of the seed to a forbidden odd prime. -/
private def route (p : ℕ) : List ℕ → Bool
  | [] => decide (p ∈ atoms ∧ p ∈ forbidden)
  | q :: qs => decide (p ∈ atoms ∧ p ∉ stops ∧ q ∣ p+1) && route q qs

private theorem route_sound {p : ℕ} {tail : List ℕ} (h : route p tail = true) :
    ∃ r ∈ forbidden, 0 < visits r p := by
  induction tail generalizing p with
  | nil =>
    obtain ⟨pa,off⟩ := of_decide_eq_true h
    have pr := atom_prime pa
    refine ⟨p,off,?_⟩
    have sep : Disjoint forbidden stops := by decide
    have out := Finset.disjoint_left.mp sep off
    have ne : p ≠ 2 := fun e => out (e ▸ (by decide : 2 ∈ stops))
    simp [step p p pr ne out]
  | cons q qs ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pa,out,div⟩ := of_decide_eq_true left
    have pr := atom_prime pa
    obtain ⟨r,off,pos⟩ := ih right
    have ne : p ≠ 2 := fun e => out (e ▸ (by decide : 2 ∈ stops))
    refine ⟨r,off,?_⟩
    exact (pos.trans_le (mono_dvd r div (by omega))).trans_le
      (by rw [step r p pr ne out]; omega)

private def rows : List (ℕ × ℕ × List ℕ) := [
  (67,4289,[5]),
  (89,290497,[13, 7]),
  (97,782209,[5]),
  (101,203617,[1669, 5]),
  (103,19777,[11]),
  (107,1489441,[744721, 11]),
  (113,3617,[67]),
  (131,1211489,[5]),
  (163,41729,[5]),
  (173,166081,[7]),
  (179,6925153,[17]),
  (191,6113,[1019, 5]),
  (193,37057,[7]),
  (211,94529,[5]),
  (223,784961,[43609, 5]),
  (227,50849,[5]),
  (229,43969,[5]),
  (233,7457,[11]),
  (239,7649,[5]),
  (263,58913,[1091, 7]),
  (271,24403009,[5]),
  (277,17729,[5]),
  (317,40577,[6763, 19]),
  (331,275393,[7]),
  (353,33889,[5]),
  (359,11489,[5]),
  (373,23873,[173, 29, 5]),
  (383,122561,[11]),
  (389,149377,[19]),
  (397,38113,[17]),
  (409,261761,[43627, 13, 7]),
  (419,80449,[5]),
  (443,14177,[17]),
  (449,129313,[19]),
  (457,131617,[65809, 5]),
  (463,118529,[5]),
  (479,15329,[5]),
  (487,451937,[75323, 6277, 43]),
  (503,16097,[2683, 11]),
  (523,686177,[97, 7]),
  (547,1452833,[80713, 40357, 17]),
  (3721,23576257,[11788129, 5]),
  (5329,341057,[56843, 1579, 5]),
  (6241,998561,[3541, 7]),
  (18769,1201217,[19]),
  (38809,2483777,[11]),
  (39601,10137857,[97, 7])
]

private def excluded : Finset ℕ := {67,89,97,101,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,359,373,383,389,397,409,419,443,449,457,463,479,487,503,523,547}

private theorem row_bad {d p : ℕ} {tail : List ℕ}
    (dv : p ∣ 256^d+1) (rt : route p tail = true) : ¬ viable d := by
  intro v
  obtain ⟨r,off,pos⟩ := route_sound rt
  have ne2 : r ≠ 2 := fun e => (by decide : 2 ∉ forbidden) (e ▸ off)
  have ne3 : r ≠ 3 := fun e => (by decide : 3 ∉ forbidden) (e ▸ off)
  have bad := v r ne2
  have lo := pos.trans_le (mono_dvd _ dv (by positivity))
  simp [budget,off,ne3] at bad
  omega

/-- Binary powering with at most k squarings, for checking the seed divisors. -/
private def residue (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d => ((residue p k (d/2))^2 * 256^(d%2)) % p

private theorem residue_spec (p k d : ℕ) (small : d < 2^k) :
    residue p k d ≡ 256^d [MOD p] := by
  induction k generalizing d with
  | zero =>
    have : d=0 := by simpa using small
    simp [this,residue,Nat.ModEq]
  | succ k ih =>
    rw [pow_succ] at small
    have h := ih (d/2) (by omega)
    have eq : 256^d = (256^(d/2))^2 * 256^(d%2) := by
      rw [← pow_mul,← pow_add]
      congr 1
      omega
    rw [eq,residue]
    exact (Nat.mod_modEq ..).trans ((h.pow 2).mul (Nat.ModEq.refl _))

private theorem seed_test {d p : ℕ} (hd : d < 2^16) (ok : (residue p 16 d+1)%p=0) :
    p ∣ 256^d+1 := by
  apply Nat.dvd_of_mod_eq_zero
  have eq := (residue_spec p 16 d hd).add (Nat.ModEq.refl 1)
  exact Eq.trans (Eq.symm eq) ok

private theorem double_257 : ¬ viable 257 := by
  intro v
  have w := mono_dvd 257 (seed_test (d:=257) (p:=257*257) (by decide) (by decide)) (by positivity)
  have z := v 257 (by decide)
  rw [vm _ _ _ (by decide) (by decide),terminal 257 257 (by decide)] at w
  rw [show budget 257 = 1 by decide] at z
  simp only [if_true] at w
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem checked_rows : ∀ row ∈ rows,
    row.1 < 2^16 ∧ (residue row.2.1 16 row.1+1)%row.2.1=0 ∧ route row.2.1 row.2.2 = true := by decide +kernel

theorem excluded_row {d : ℕ} (h : d ∈ rows.map Prod.fst) : ¬ viable d := by
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp h
  obtain ⟨size,dv,path⟩ := checked_rows _ mem
  exact eq ▸ row_bad (seed_test size dv) path

private theorem survives {q : ℕ} (v : viable q) : q ∉ excluded := by
  intro mem
  have cover : ∀ q ∈ excluded, q=257 ∨ q ∈ rows.map Prod.fst := by decide
  rcases cover q mem with rfl | h
  · exact double_257 v
  · exact excluded_row h v

/-- Bound primes whose first binary seed passes both hereditary tests. -/
def H1 : Prop :=
  ∀ v : ℕ → ℕ → ℕ,
  (∀ r x y, x ≠ 0 → y ≠ 0 → v r (x*y)=v r x+v r y) →
  (∀ r p, p ∈ ({2,3,37,257} : Finset ℕ) → v r p = if r=p then 1 else 0) →
  (∀ r p : ℕ, p.Prime → p ∉ ({2,3,37,257} : Finset ℕ) →
    v r p = v r (p+1) + (if r=p then 1 else 0)) →
  let good (d : ℕ) :=
    let x := 256^d+1
    (∀ r : ℕ, r ≠ 2 → v r x ≤ (if r=3 then 5 else if r ∈
      ({5,7,11,17,19,43,67,83,331,661} : Finset ℕ) then 0 else 1)) ∧
    2^21*(2^(v 2 x)*3^(v 3 x)*37^(v 37 x)*257^(v 257 x)) < (3^5*37*257)*x
  ∃ B : ℕ, ∀ q : ℕ, q.Prime → 53 ≤ q →
    q ∉ ({67,89,97,101,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,359,373,383,389,397,409,419,443,449,457,463,479,487,503,523,547} : Finset ℕ) → good q → q ≤ B

/-- On each surviving prime tower, find one power whose seed fails either test.
Six towers have a certified obstruction already at the square. -/
def H2 : Prop :=
  ∀ v : ℕ → ℕ → ℕ,
  (∀ r x y, x ≠ 0 → y ≠ 0 → v r (x*y)=v r x+v r y) →
  (∀ r p, p ∈ ({2,3,37,257} : Finset ℕ) → v r p = if r=p then 1 else 0) →
  (∀ r p : ℕ, p.Prime → p ∉ ({2,3,37,257} : Finset ℕ) →
    v r p = v r (p+1) + (if r=p then 1 else 0)) →
  let good (d : ℕ) :=
    let x := 256^d+1
    (∀ r : ℕ, r ≠ 2 → v r x ≤ (if r=3 then 5 else if r ∈
      ({5,7,11,17,19,43,67,83,331,661} : Finset ℕ) then 0 else 1)) ∧
    2^21*(2^(v 2 x)*3^(v 3 x)*37^(v 37 x)*257^(v 257 x)) < (3^5*37*257)*x
  ∀ q : ℕ, q.Prime → 53 ≤ q → q ∉ ({67,89,97,101,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,359,373,383,389,397,409,419,443,449,457,463,479,487,503,523,547} : Finset ℕ) →
    q ∉ ({61,73,79,137,197,199} : Finset ℕ) → good q →
    ∃ e : ℕ, ¬ good (q^e)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 := by
  classical
  intro first tower
  have rule (r p : ℕ) (pr : p.Prime) (out : p ∉ stops) :=
    step r p pr (fun e => out (e ▸ (by decide : 2 ∈ stops))) out
  let G (d : ℕ) := viable d ∧ narrow d
  let Good (d : ℕ) := (∀ r : ℕ, r ≠ 2 → visits r (256^d+1) ≤ budget r) ∧
    2^21*(2^(visits 2 (256^d+1))*3^(visits 3 (256^d+1))*
      37^(visits 37 (256^d+1))*257^(visits 257 (256^d+1))) < (3^5*37*257)*(256^d+1)
  have conv (d : ℕ) : Good d ↔ G d := by simp only [Good,G,viable,narrow,mass_formula]
  obtain ⟨B,bound⟩ := first visits vm terminal rule
  have height : ∀ q : ℕ, ∃ e : ℕ, ¬ ((q.Prime ∧ 53 ≤ q ∧ q ∉ excluded ∧ G q) ∧ G (q^e)) := by
    intro q
    by_cases eligible : q.Prime ∧ 53 ≤ q ∧ q ∉ excluded ∧ G q
    · obtain ⟨pr,lo,out,eq⟩ := eligible
      by_cases sq : q ∈ ({61,73,79,137,197,199} : Finset ℕ)
      · have tab : ∀ q ∈ ({61,73,79,137,197,199} : Finset ℕ), q^2 ∈ rows.map Prod.fst := by decide
        exact ⟨2,fun h => excluded_row (tab _ sq) h.2.1⟩
      · obtain ⟨e,he⟩ := tower visits vm terminal rule q pr lo out sq ((conv q).mpr eq)
        exact ⟨e,fun h => he ((conv _).mpr h.2)⟩
    · exact ⟨0,fun h => eligible h.1⟩
  choose ht hht using height
  let I := range (B+1)
  refine ⟨8*(∏ q ∈ I, max 1 q ^ ht q),?_⟩
  intro a T h8 ha sieve prime eqn _ _ _ h37
  let m := a/8
  have am : a=8*m := by dsimp [m]; omega
  have om : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have nz : m ≠ 0 := by omega
  have allGood {d : ℕ} (dv : d∣m) : G d :=
    ⟨inherited om am h37 prime eqn dv,narrow_of om am h37 prime eqn dv⟩
  have prime_data (q : ℕ) (mem : q∈m.primeFactors) : q ≤ B ∧ m.factorization q ≤ ht q := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have g := allGood dv
    have out := survives g.1
    have lo := rough om am pr dv sieve
    refine ⟨bound q pr lo out ((conv q).mpr g),?_⟩
    by_contra! lt
    exact hht q ⟨⟨pr,lo,out,g⟩,allGood ((pr.pow_dvd_iff_le_factorization nz).mpr lt.le)⟩
  have sub : m.primeFactors ⊆ I := fun q h => mem_range.mpr (Nat.lt_succ_of_le (prime_data q h).1)
  rw [am]
  apply Nat.mul_le_mul_left
  calc m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := Nat.prod_primeFactors_pow_factorization nz
       _ ≤ ∏ q ∈ m.primeFactors, max 1 q ^ ht q := by
           apply prod_le_prod'
           intro q h
           have one := (Nat.prime_of_mem_primeFactors h).one_lt.le
           rw [max_eq_right one]
           exact Nat.pow_le_pow_right (by omega) (prime_data q h).2
       _ ≤ _ := prod_le_prod_of_subset_of_one_le' sub (fun q _ _ => Nat.one_le_pow _ _ (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2
