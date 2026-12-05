import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
An odd-exponent least repeated prime below 47162223 has no repeated
divisor in its shift. Six small simple divisors already have suppliers.
The remaining simple divisors give nine explicit candidate primes or
a single large simple prime with one of six cofactors. An even-exponent
least prime forces a new odd prime divisor of a square plus one.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1



lemma nine {q : ℕ} (hq : q.Prime) (hlo : 25000 ≤ q) (hhi : q < 47162223) (hq3 : q%3=1)
    (i : Fin 26) {T : Finset ℕ} (hT : T ⊆ {223,607,3967,16381})
    (he : q+1 = 2^i.val * ∏ p ∈ T, p) :
    q ∈ ({126943,131071,524287,1769281,2031103,7077127,17326207,19886533,33548287} : Finset ℕ) := by
  let L : List ℕ := [5,7,11,13,17,19,29,31,43,47,181,233]
  have sieve : ∀ j : Fin 26, ∀ U ∈ ({223,607,3967,16381} : Finset ℕ).powerset,
      let v := 2^j.val*(∏ p ∈ U, p)-1
      25000 ≤ v → v < 47162223 → v%3=1 → L.all (fun p => v%p != 0) →
        v ∈ ({126943,131071,524287,1769281,2031103,7077127,17326207,19886533,33548287} : Finset ℕ) := by
    decide +kernel
  have small : ∀ p ∈ L, 1 < p ∧ p < 25000 := by decide +kernel
  have hL : L.all (fun p => q%p != 0) := List.all_eq_true.mpr (by
    intro p hp
    simp only [bne_iff_ne]
    intro heq
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero heq) with eq | eq <;> have := small p hp <;> omega)
  have hs := sieve i T (Finset.mem_powerset.mpr hT)
  have eq : 2^i.val*(∏ p ∈ T,p)-1=q := by omega
  simpa only [eq] using hs
    (eq ▸ hlo) (eq ▸ hhi) (eq ▸ hq3) (eq ▸ hL)

lemma six {p q : ℕ} (hhi : q < 47162223) (hq3 : q % 3 = 1) (hp3 : p % 3 = 1)
    (hp : 68378 ≤ p) (i : Fin 26) {u : ℕ} (hu : u = 1 ∨ u = 223)
    (he : q+1 = 2^i.val*u*p) :
    ∃ c ∈ ({2,8,32,128,446,512} : Finset ℕ), q+1 = c*p := by
  let c := 2^i.val*u
  have hc : c ≤ 689 := by
    by_contra! bad
    have hh := Nat.mul_le_mul bad hp
    change q+1 = c*p at he
    omega
  have hmod : c%3 = 2 := by
    have eq := congrArg (fun x : ℕ => x%3) he
    change (q+1)%3 = (c*p)%3 at eq
    rw [Nat.add_mod, Nat.mul_mod, hq3, hp3] at eq
    omega
  have cert : ∀ j : Fin 26, ∀ t ∈ ([1,223] : List ℕ), let v := 2^j.val*t
    v ≤ 689 → v%3=2 → v ∈ ({2,8,32,128,446,512} : Finset ℕ) := by
    intro j t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl <;> revert j <;> decide +kernel
  exact ⟨c,cert i u (by simpa using hu) hc hmod,he⟩

lemma classify {q : ℕ} (hq : q.Prime) (lo : 25000 ≤ q) (hi : q < 47162223)
    (q3 : q % 3 = 1)
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 → ¬ p^2 ∣ q+1)
    (source : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 →
      p ∈ ({223,607,3967,16381} : Finset ℕ) ∨ (68378 ≤ p ∧ p%3=1)) :
    q ∈ ({126943,131071,524287,1769281,2031103,7077127,17326207,19886533,33548287} : Finset ℕ) ∨
    ∃ p : ℕ, p.Prime ∧ 68378 ≤ p ∧ p < 23581112 ∧ p%3=1 ∧
      ∃ c ∈ ({2,8,32,128,446,512} : Finset ℕ), q+1=c*p := by
  classical
  obtain ⟨i,u,hodd,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  have hu : 0 < u := hodd.pos
  have hpow := Nat.le_mul_of_pos_right (2^i) hu
  have il : i < 26 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have ev : 2 ∣ q+1 := by have := hq.eq_two_or_odd.resolve_left (show q ≠ 2 by omega); omega
  have ne2 : ¬2 ∣ u := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have i0 : i ≠ 0 := by
    rintro rfl; simp only [pow_zero,one_mul] at he; exact ne2 (he ▸ ev)
  have two : 2 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ i by omega)
  have tu := Nat.mul_le_mul_right u two
  have ud : u ∣ q+1 := ⟨2^i,he.trans (Nat.mul_comm ..)⟩
  have oddprime {p : ℕ} (hd : p ∣ u) : p ≠ 2 := fun h => ne2 (h ▸ hd)
  have square : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (fun p hp hd => by
    have ph := (dvd_mul_right p p).trans hd
    exact hsq p hp (oddprime ph) (ph.trans ud) (by simpa [sq] using hd.trans ud))
  by_cases hT : u.primeFactors ⊆ {223,607,3967,16381}
  · left
    apply nine hq lo hi q3 ⟨i,il⟩ hT
    simpa only [Nat.prod_primeFactors_of_squarefree square] using he
  · right
    obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp hT
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨large,hm3⟩ := (source p pp (oddprime pd) (pd.trans ud)).resolve_left hn
    obtain ⟨v,hv⟩ := pd
    have vp : 0 < v := Nat.pos_of_ne_zero (fun h => hu.ne' (by simp [hv,h]))
    have vl : v ≤ 345 := by
      by_contra! bad
      have hh := Nat.mul_le_mul large bad
      omega
    have vd : v ∣ u := ⟨p,hv.trans (Nat.mul_comm ..)⟩
    have choices : v=1 ∨ v=223 := by
      by_cases h : v=1
      · exact Or.inl h
      let r := v.minFac
      have rp : r.Prime := Nat.minFac_prime h
      have rd : r ∣ v := Nat.minFac_dvd v
      have rb := Nat.le_of_dvd vp rd
      rcases source r rp (oddprime (rd.trans vd)) ((rd.trans vd).trans ud) with hr | hr
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with h | h | h | h <;> rw [h] at rd <;> omega
      · omega
    have half : p < 23581112 := by
      have hh := Nat.le_mul_of_pos_right p vp
      rw [←hv] at hh
      omega
    refine ⟨p,pp,large,half,hm3,six hi q3 hm3 large ⟨i,il⟩ choices ?_⟩
    change q+1 = 2^i*v*p
    calc q+1 = 2^i*u := he
         _ = 2^i*v*p := by rw [hv]; ring

lemma mod3_ne_zero {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : p%3 ≠ 0 := fun h =>
  h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

lemma mod3_shift {p : ℕ} (hm : p%3=2) : 3 ∣ p+1 := by omega

lemma odd_child_twice_le {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : p ∣ q+1) : 2*p ≤ q+1 := by
  have h2 : 2 ∣ q+1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2))
  exact Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd h2 hd)

lemma no_smaller_shift {q : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (qm : q ∈ S) (least : ∀ p ∈ S, q ≤ p) : ∀ p ∈ S, ¬p ∣ q+1 := by
  intro p pm hd
  have hh := odd_child_twice_le (hp p pm).1 (hp p pm).2 (hp q qm).1 (hp q qm).2 hd
  have ge := least p pm
  have pos := (hp p pm).1.two_le
  omega

lemma thin_no_shift {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (thin : ∏ z ∈ S, (1+5/(z : ℚ)) ≤ 5001/5000)
    {q : ℕ} (qm : q ∈ S) (qlo : q ≤ 75002) : ∀ p ∈ S, ¬p ∣ q+1 := by
  intro p pm hd
  have twice := odd_child_twice_le (hp p pm).1 (hp p pm).2 (hp q qm).1 (hp q qm).2 hd
  have pp := (hp p pm).1.two_le
  have qp := (hp q qm).1.two_le
  have hne : q ≠ p := by omega
  have ple : p ≤ 37501 := by omega
  let F (z : ℕ) : ℚ := 1+5/(z : ℚ)
  have h1 (z : ℕ) : 1 ≤ F z := by simp only [F,le_add_iff_nonneg_right]; positivity
  have sub : ({q,p} : Finset ℕ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨qm,Finset.singleton_subset_iff.mpr pm⟩
  have H := Finset.prod_le_prod_of_subset_of_one_le (f:=F) sub
    (fun z _ => zero_le_one.trans (h1 z)) (fun z _ _ => h1 z)
  rw [Finset.prod_pair hne] at H
  have mono {a b : ℕ} (a0 : 0 < a) (ab : a ≤ b) : F b ≤ F a := by
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
      (by exact_mod_cast a0) (by exact_mod_cast ab)) 1
  have hd' := mul_le_mul (mono (by omega : 0 < q) qlo) (mono (by omega : 0 < p) ple)
    (zero_le_one.trans (h1 37501)) (zero_le_one.trans (h1 q))
  have hx : F 75002 * F 37501 ≤ 5001/5000 := hd'.trans (H.trans thin)
  norm_num [F] at hx

lemma simple_shift {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ∣ n) (hs : ¬p^2 ∣ n) : 1+p^n.factorization p=1+p := by
  have pos := hp.factorization_pos_of_dvd hn hd
  have neg := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  have one : n.factorization p = 1 := by clear * - pos neg; omega
  rw [one,pow_one]

lemma component_pair {n a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a.Prime) (hb : b.Prime) (han : a ∣ n) (hbn : b ∣ n) (hne : a ≠ b) :
    (1+a^n.factorization a)*(1+b^n.factorization b) ∣ 2*n := by
  let f (p : ℕ) := 1+p^n.factorization p
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change ∏ p ∈ n.primeFactors, f p = 2*n at bal
  have sub : ({a,b} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha,han,hn.2.ne'⟩,
      Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hb,hbn,hn.2.ne'⟩)⟩
  have H := Finset.prod_dvd_prod_of_subset _ _ f sub
  rwa [Finset.prod_pair hne,bal] at H

lemma residue_one {p : ℕ} (h0 : p%3 ≠ 0) (h2 : p%3 ≠ 2) : p%3=1 := by omega

set_option maxHeartbeats 1600000 in
lemma odd_structure {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (floor : ∀ p ∈ S, 25000 ≤ p)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n) (d607 : 607 ∣ n) (d3967 : 3967 ∣ n)
    (d16381 : 16381 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨ p = 8191 ∨ p = 16381)
    (hm : q ∈ S) (noChild : ∀ p ∈ S, ¬p ∣ q+1) (hi : q < 47162223)
    (ho : Odd (n.factorization q)) :
    q ∈ ({126943,131071,524287,1769281,2031103,7077127,17326207,19886533,33548287} : Finset ℕ) ∨
    ∃ p : ℕ, p.Prime ∧ 68378 ≤ p ∧ p < 23581112 ∧ p%3=1 ∧ p ∣ n ∧ ¬p^2 ∣ n ∧
      ∃ c ∈ ({2,8,32,128,446,512} : Finset ℕ), q+1=c*p := by
  have info := (mem q).mp hm
  have qd : q ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans info.2.2
  have qlo := floor q hm
  let f (p : ℕ) := 1+p^n.factorization p
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change ∏ p ∈ n.primeFactors, f p = 2*n at bal
  have comp (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have shift : q+1 ∣ f q := by simpa [f, Nat.add_comm] using ho.nat_add_dvd_pow_add_pow q 1
  have q2n : q+1 ∣ 2*n := by
    rw [← bal]
    exact shift.trans (Finset.dvd_prod_of_mem f (comp q info.1 qd))
  have smallnsq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlo : p < 25000) : ¬p^2 ∣ n :=
    fun hd => (not_le_of_gt hlo) (floor p ((mem p).mpr ⟨hp,hp2,hd⟩))
  have fst {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hns : ¬p^2 ∣ n) : f p=1+p := simple_shift hp hn.2.ne' hd hns
  have clash {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (pl : p < 25000)
      (hr : r.Prime) (hr2 : r ≠ 2) (rl : r < 25000) (rd : r ∣ n)
      (pr : p ∣ r+1) : ¬p ∣ q+1 := by
    intro hd
    have fr := fst hr rd (smallnsq hr hr2 rl)
    have twice := (mul_dvd_mul (hd.trans shift) (show p ∣ f r by rwa [fr,add_comm])).trans
      (component_pair hn info.1 hr qd rd ((rl.trans_le qlo).ne'))
    have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
    exact smallnsq hp hp2 pl (cop.dvd_of_dvd_mul_left (by simpa [sq] using twice))
  have d3' := clash Nat.prime_three (by decide) (by decide) (by decide : Nat.Prime 5)
    (by decide) (by decide) d5 (by decide)
  have q3 : q%3=1 := by
    have h0 := mod3_ne_zero info.1 ((show 3 < 25000 by decide).trans_le qlo).ne'
    have h2 : q%3 ≠ 2 := fun h => d3' (mod3_shift h)
    exact residue_one h0 h2
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q+1) :
      p ∣ n ∧ ¬p^2 ∣ n := by
    have cp := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact ⟨cp.dvd_of_dvd_mul_left (hd.trans q2n),fun hs => noChild p ((mem p).mpr ⟨hp,hp2,hs⟩) hd⟩
  have hsq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q+1) : ¬p^2 ∣ q+1 := by
    intro hsq
    exact (simple hp hp2 hd).2 (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
      |>.dvd_of_dvd_mul_left (hsq.trans q2n))
  have source (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q+1) :
      p ∈ ({223,607,3967,16381} : Finset ℕ) ∨ 68378 ≤ p ∧ p%3=1 := by
    obtain ⟨hpn,hps⟩ := simple hp hp2 hd
    by_cases big : 68378 ≤ p
    · right; refine ⟨big,?_⟩
      have m0 := mod3_ne_zero hp ((show 3 < 68378 by decide).trans_le big).ne'
      have no2 : p%3 ≠ 2 := by
        intro h
        have f5 := fst (by decide : Nat.Prime 5) d5 (smallnsq (by decide) (by decide) (by decide))
        have fp := fst hp hpn hps
        have twice : 3*3 ∣ 2*n :=
          (mul_dvd_mul (show 3 ∣ f p by rw [fp,add_comm]; exact mod3_shift h)
            (show 3 ∣ f 5 by rw [f5]; decide)).trans
            (component_pair hn hp (by decide) hpn d5 ((show 5 < 68378 by decide).trans_le big).ne')
        exact smallnsq Nat.prime_three (by decide) (by decide)
          ((by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left (by simpa [sq] using twice))
      exact residue_one m0 no2
    · left
      have used (p r : ℕ) (pp : p.Prime) (pr : r.Prime) (rd : r ∣ n)
          (hp2 : p ≠ 2) (hr2 : r ≠ 2) (pl : p < 25000) (rl : r < 25000)
          (pr' : p ∣ r+1) : ¬p ∣ q+1 := clash pp hp2 pl pr hr2 rl rd pr'
      rcases small p hp hpn hps (Nat.lt_of_not_ge big) with h|h|h|h|h|h|h|h|h|h|h <;> subst p
      · contradiction
      · exact False.elim (d3' hd)
      · exact False.elim (used 5 19 (by decide) (by decide) d19 (by decide) (by decide) (by decide) (by decide) (by decide) hd)
      · exact False.elim (used 7 223 (by decide) (by norm_num) d223 (by decide) (by decide) (by decide) (by decide) (by decide) hd)
      · exact False.elim (used 19 607 (by decide) (by norm_num) d607 (by decide) (by decide) (by decide) (by decide) (by decide) hd)
      · exact False.elim (used 31 3967 (by decide) (by norm_num) d3967 (by decide) (by decide) (by decide) (by decide) (by decide) hd)
      · decide
      · decide
      · decide
      · exact False.elim (used 8191 16381 (by norm_num) (by norm_num) d16381 (by decide) (by decide) (by decide) (by decide) (by decide) hd)
      · decide
  rcases classify info.1 qlo hi q3 (fun _ => hsq) source with num | ⟨p,hp,lo,hi',mod3,c,hc,eq⟩
  · exact Or.inl num
  · have pd : p ∣ q+1 := ⟨c,eq.trans (Nat.mul_comm ..)⟩
    have ss := simple hp ((show 2 < 68378 by decide).trans_le lo).ne' pd
    exact Or.inr ⟨p,hp,lo,hi',mod3,ss.1,ss.2,c,hc,eq⟩

lemma fresh_factor {q e : ℕ} (hq : Odd q) (he : Even e) (elo : 2 ≤ e) (lo : 25000 ≤ q)
    (avoid : ¬16381^2 ∣ 1+q^e) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 16381 ∧ p%4=1 ∧ p ∣ 1+q^e := by
  obtain ⟨t,ht⟩ := he
  let x := q^t
  have hx : q^e=x^2 := by rw [ht,pow_add]; exact (sq x).symm
  obtain ⟨b,hb⟩ := hq.pow (n:=t)
  let u := 2*b*(b+1)+1
  have eq : 1+q^e=2*u := by rw [hx]; change 1+(q^t)^2=2*(2*b*(b+1)+1); rw [hb]; ring
  have oddU : Odd u := ⟨b*(b+1),by dsimp [u]; ring⟩
  have uBig : 16381 < u := by
    have h1 := Nat.pow_le_pow_left lo 2
    have h2 := Nat.pow_le_pow_right (show 0<q by omega) elo
    omega
  have ud : u ∣ 1+q^e := ⟨2,eq.trans (Nat.mul_comm ..)⟩
  have pick : ∃ p, Nat.Prime p ∧ p ∣ u ∧ p ≠ 16381 := by
    by_cases h : 16381 ∣ u
    · obtain ⟨w,hw⟩ := h
      have wBig : 1 < w := by omega
      let p := w.minFac
      have hp := Nat.minFac_prime (show w ≠ 1 by omega)
      have hd : p ∣ w := Nat.minFac_dvd w
      have wd : w ∣ u := ⟨16381,hw.trans (Nat.mul_comm ..)⟩
      refine ⟨p,hp,hd.trans wd,fun heq => avoid ?_⟩
      have h163 : 16381 ∣ w := heq ▸ hd
      exact (show 16381^2 ∣ u by rw [hw,sq]; exact Nat.mul_dvd_mul_left _ h163).trans ud
    · exact ⟨u.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd u,
        fun eq => h (eq ▸ Nat.minFac_dvd u)⟩
  obtain ⟨p,hp,hd,hne⟩ := pick
  have hp2 : p ≠ 2 := fun ep => (Nat.not_even_iff_odd.mpr oddU) (even_iff_two_dvd.mpr (ep ▸ hd))
  have hroot := hd.trans ud
  let : Fact p.Prime := ⟨hp⟩
  have sqneg : (x : ZMod p)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hroot
    rw [hx] at hz
    push_cast at hz
    linear_combination hz
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one sqneg
  have od := hp.eq_two_or_odd.resolve_left hp2
  exact ⟨p,hp,hp2,hne,by omega,hroot⟩

lemma only_five_or_16381 {p : ℕ} (h4 : p%4=1)
    (hp : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) :
    p=5 ∨ p=16381 := by
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *

set_option maxHeartbeats 1600000 in
lemma even_structure {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (floor : ∀ p ∈ S, 25000 ≤ p)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨ p = 8191 ∨ p = 16381)
    (hm : q ∈ S) (hmin : ∀ p ∈ S, q ≤ p) (he : Even (n.factorization q)) :
    ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p ∣ 1+q^(n.factorization q) ∧
      ((p ∈ S ∧ q < p) ∨ (68378 ≤ p ∧ p%3=1 ∧ p ∣ n ∧ ¬p^2 ∣ n)) := by
  obtain ⟨pq,q2,qs⟩ := (mem q).mp hm
  have lo := floor q hm
  have qd := (dvd_pow_self q (by decide : 2 ≠ 0)).trans qs
  have elo := (pq.pow_dvd_iff_le_factorization hn.2.ne').mp qs
  let f (p : ℕ) := 1+p^n.factorization p
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change ∏ p ∈ n.primeFactors, f p = 2*n at bal
  have comp {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have sqfree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (small : p<25000) : ¬p^2 ∣ n := fun hs =>
    (not_le_of_gt small) (floor p ((mem p).mpr ⟨hp,hp2,hs⟩))
  have fst {p : ℕ} (hp : p.Prime) (hpD : p ∣ n) (hnS : ¬p^2 ∣ n) : f p = 1+p := simple_shift hp hn.2.ne' hpD hnS
  have fn : f q ∣ 2*n := by rw [←bal]; exact Finset.dvd_prod_of_mem f (comp pq qd)
  have avoid : ¬16381^2 ∣ f q := fun hd =>
    sqfree (by norm_num : Nat.Prime 16381) (by decide) (by decide)
      ((by decide : Nat.Coprime (16381^2) 2).dvd_of_dvd_mul_left (hd.trans fn))
  obtain ⟨p,pp,p2,p163,p4,hd⟩ := fresh_factor (Nat.odd_iff.mpr (pq.eq_two_or_odd.resolve_left q2))
    he elo lo avoid
  have dn := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).dvd_of_dvd_mul_left (hd.trans fn)
  refine ⟨p,pp,p4,hd,?_⟩
  by_cases hpS : p ∈ S
  · left
    have ne : p ≠ q := by
      rintro rfl
      have dq := dvd_pow_self p (by clear * - elo; omega : n.factorization p ≠ 0)
      have d1 : p ∣ 1 := (Nat.dvd_add_left dq).mp hd
      exact pp.not_dvd_one d1
    exact ⟨hpS,lt_of_le_of_ne (hmin p hpS) ne.symm⟩
  · right
    have hps : ¬p^2 ∣ n := fun h => hpS ((mem p).mpr ⟨pp,p2,h⟩)
    have f19 := fst (by decide : Nat.Prime 19) d19 (sqfree (by decide) (by decide) (by decide))
    have p5 : p ≠ 5 := by
      rintro rfl
      have twice := (mul_dvd_mul hd (show 5 ∣ f 19 by rw [f19]; decide)).trans
        (component_pair hn pq (by decide) qd d19 ((show 19<25000 by decide).trans_le lo).ne')
      exact sqfree (by decide : Nat.Prime 5) (by decide) (by decide)
        ((by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left (by simpa [sq] using twice))
    have large : 68378 ≤ p := by
      by_contra! lt
      exact (only_five_or_16381 p4 (small p pp dn hps lt)).elim p5 p163
    have no2 : p%3 ≠ 2 := by
      intro h
      have fp := fst pp dn hps
      have f5 := fst (by decide : Nat.Prime 5) d5 (sqfree (by decide) (by decide) (by decide))
      have twice := (mul_dvd_mul (show 3 ∣ f p by rw [fp,add_comm]; exact mod3_shift h)
        (show 3 ∣ f 5 by rw [f5]; decide)).trans (component_pair hn pp (by decide) dn d5 p5)
      exact sqfree Nat.prime_three (by decide) (by decide)
        ((by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left (by simpa [sq] using twice))
    have no0 := mod3_ne_zero pp ((show 3 < 68378 by decide).trans_le large).ne'
    exact ⟨large,residue_one no0 no2,dn,hps⟩

lemma finite_bound {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ A, P i A) : ∃ B, ∀ i ∈ s, ∃ A ≤ B, P i A := by
  classical
  let A (i : ι) := if hi : i ∈ s then (h i hi).choose else 0
  refine ⟨s.sup A, fun i hi => ⟨A i, Finset.le_sup hi, ?_⟩⟩
  simpa only [A, dif_pos hi] using (h i hi).choose_spec

/-- A least repeated prime of even exponent has a distinct successor. -/
def H1 : Prop :=
  ∀ q ∈ Finset.Ico 25000 47162223, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Even (n.factorization q) →
    (∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p ∣ 1+q^(n.factorization q) ∧
      ((p ∈ S ∧ q < p) ∨ (68378 ≤ p ∧ p%3=1 ∧ p ∣ n ∧ ¬p^2 ∣ n))) →
    padicValNat 2 n ≤ A

/-- Nine possible least primes with odd exponent and only small odd divisors in the shift. -/
def H2 : Prop :=
  ∀ q ∈ ({126943,131071,524287,1769281,2031103,7077127,17326207,19886533,33548287} : Finset ℕ), ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) → q ∈ S → (∀ r ∈ S, q ≤ r) → Odd (n.factorization q) → padicValNat 2 n ≤ A

/-- A large simple prime divisor of the shift fixes the least repeated prime up to six possibilities. -/
def H3 : Prop :=
  ∀ p ∈ Finset.Ico 68378 23581112, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) →
    p.Prime → p%3=1 → p ∣ n → ¬p^2 ∣ n →
    ∀ c ∈ ({2,8,32,128,446,512} : Finset ℕ), ∀ q ∈ S, (∀ r ∈ S, q ≤ r) → q < 47162223 →
      Odd (n.factorization q) → q+1=c*p → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 q hq
  obtain ⟨B₁,b₁⟩ := finite_bound _ _ h1
  obtain ⟨B₂,b₂⟩ := finite_bound _ _ h2
  obtain ⟨B₃,b₃⟩ := finite_bound _ _ h3
  refine ⟨max B₁ (max B₂ B₃), ?_⟩
  intro n hn nsq S mem adm product h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
    d8191 no7933 d16381 no19423 f126 f131 thick card small htwo qS
  let w := S.min' ⟨q,qS⟩
  have wS : w ∈ S := Finset.min'_mem _ _
  have least (r : ℕ) (hr : r ∈ S) : w ≤ r := Finset.min'_le _ _ hr
  have hi := (least q qS).trans_lt (Finset.mem_Ico.mp hq).2
  have wi := Finset.mem_Ico.mpr ⟨floor w wS,hi⟩
  have hp (p : ℕ) (pm : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨((mem p).mp pm).1,((mem p).mp pm).2.1⟩
  have gap (z : ℕ) (zm : z ∈ S) (zl : z ≤ 75002) : Even (n.factorization z) := by
    by_contra ev
    have zz := odd_structure hn mem floor d5 d19 d223 d607 d3967 d16381 small zm
      (thin_no_shift hp thin zm zl) (zl.trans_lt (by decide)) (Nat.not_even_iff_odd.mp ev)
    rcases zz with num | ⟨p,_,lp,_,_,_,_,c,hc,eq⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton] at num
      clear * - num zl
      omega
    · have lc : 2 ≤ c := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hc
        clear * - hc
        omega
      have ll := Nat.mul_le_mul lc lp
      clear * - ll eq zl
      omega
  by_cases ev : Even (n.factorization w)
  · obtain ⟨A,leA,hA⟩ := b₁ w wi
    have hh := even_structure hn mem floor d5 d19 small wS least ev
    exact (hA n hn nsq S mem adm product h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
      d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap wS least ev hh).trans (leA.trans (le_max_left _ _))
  · have odd := Nat.not_even_iff_odd.mp ev
    rcases odd_structure hn mem floor d5 d19 d223 d607 d3967 d16381 small wS (no_smaller_shift hp wS least) hi odd with num | lin
    · obtain ⟨A,leA,hA⟩ := b₂ w num
      exact (hA n hn nsq S mem adm product h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
      d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap wS least odd).trans (leA.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · obtain ⟨p,pp,lo,high,mod3,dvd,simple,c,hc,eq⟩ := lin
      obtain ⟨A,leA,hA⟩ := b₃ p (Finset.mem_Ico.mpr ⟨lo,high⟩)
      exact (hA n hn nsq S mem adm product h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
      d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap pp mod3 dvd simple c hc w wS least hi odd eq).trans
        (leA.trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
