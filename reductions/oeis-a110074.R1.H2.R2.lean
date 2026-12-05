import OMAReductions.R_oeis_a110074_R1

-- Factor the residual two-prime equation, then enumerate complementary divisors.
-- The squarefreeness and factor-five lemmas are due to @kelanok (PR 113610).
namespace OMA.R_oeis_a110074_R1_H2_R2

/-- Three prefix primes give a finite divisor test for five-factor solutions. -/
def H1 : Prop := ∀ a : List ℕ, a.length = 3 → a.Pairwise (· < ·) →
    (∀ p ∈ a, 6 < p ∧ p.Prime) →
    let u : ℤ := 6 * ((a.map Nat.pred).prod : ℕ)
    let v : ℤ := 5 * (a.prod : ℕ)
    let D := u-v
    let K := u*v-D
    0 < D → ∀ d : ℤ, 1 < d → d ∣ K → d*d ≤ K → D ∣ u+d → D ∣ u+K/d →
    let r := ((u+d)/D).toNat
    let s := ((u+K/d)/D).toNat
    (∀ p ∈ a, p < r) → r < s → r.Prime → s.Prime → ¬(8*a.prod*r*s+1).Prime

/-- Longer prefixes: the same finite divisor test for every higher factor count. -/
def H2 : Prop := ∀ a : List ℕ, 4 ≤ a.length → a.Pairwise (· < ·) →
    (∀ p ∈ a, 6 < p ∧ p.Prime) →
    let u : ℤ := 6 * ((a.map Nat.pred).prod : ℕ)
    let v : ℤ := 5 * (a.prod : ℕ)
    let D := u-v
    let K := u*v-D
    0 < D → ∀ d : ℤ, 1 < d → d ∣ K → d*d ≤ K → D ∣ u+d → D ∣ u+K/d →
    let r := ((u+d)/D).toNat
    let s := ((u+K/d)/D).toNat
    (∀ p ∈ a, p < r) → r < s → r.Prime → s.Prime → ¬(8*a.prod*r*s+1).Prime

lemma residual_squarefree {v : ℕ} (h : 6 * v.totient + 1 = 5 * v) : Squarefree v := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have ht := Nat.totient_dvd_of_dvd hd
  rw [← pow_two, Nat.totient_prime_pow_succ hp 1, pow_one] at ht
  have hφ : p ∣ v.totient := dvd_trans (dvd_mul_right ..) ht
  have hv : p ∣ v := dvd_trans (dvd_mul_right ..) hd
  have hsum : p ∣ 6 * v.totient + 1 := h ▸ dvd_mul_of_dvd_right hv 5
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hφ 6)).mpr hsum)

lemma five_divisor {v : ℕ} (h : 6 * v.totient + 1 = 5 * v) (hd : 5 ∣ v) : v = 5 := by
  have hs := residual_squarefree h
  obtain ⟨t, rfl⟩ := hd
  have ht : ¬5 ∣ t := fun d =>
    (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide)) (Nat.mul_dvd_mul_left 5 d)
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) ht] at h
  have := t.totient_le
  omega

theorem totprod (l : List ℕ) (hs : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, Nat.Prime p) :
    l.prod.totient = (l.map Nat.pred).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hpr p (by simp)
    obtain ⟨hpl, hls⟩ := List.pairwise_cons.mp hs
    have hpr' : ∀ q ∈ l, q.Prime := fun q hq => hpr q (by simp [hq])
    have cop (s : List ℕ) (hh : ∀ q ∈ s, p.Coprime q) : p.Coprime s.prod := by
      induction s with
      | nil => simp
      | cons q s ihs =>
        exact (hh q (by simp)).mul_right (ihs (fun x hx => hh x (by simp [hx])))
    have hc := cop l (fun q hq => (Nat.coprime_primes hp (hpr' q hq)).mpr (hpl q hq).ne)
    simpa only [List.prod_cons,List.map_cons,Nat.totient_mul hc,Nat.totient_prime hp, Nat.pred_eq_sub_one] using congrArg ((p-1) * ·) (ih hls hpr')

theorem primes_data {v : ℕ} (hs : Squarefree v) (ho : Odd v) (hc : Nat.Coprime 3 v) (h5 : ¬5 ∣ v) :
    v.primeFactorsList.Pairwise (· < ·) ∧ (∀ p ∈ v.primeFactorsList, 6 < p ∧ p.Prime) := by
  constructor
  · have sorted := (Nat.primeFactorsList_sorted v).pairwise
    have nd := hs.nodup_primeFactorsList
    exact (sorted.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  · intro p hm
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    refine ⟨?_,hp⟩
    by_contra! h
    have h2 := ho.not_two_dvd_nat
    have h3 := (show (3:ℕ).Prime by decide).coprime_iff_not_dvd.mp hc
    interval_cases p <;> norm_num at hp <;> contradiction

/-- For the last two factors of a residual Euler-product equation, their
shifted values form complementary divisors of a number fixed by the prefix. -/
theorem last_pair {u v r s : ℤ} (hu : 2 ≤ u) (hr : 2 ≤ r) (hrs : r < s)
    (h : u*(r-1)*(s-1)+1 = v*r*s) :
    let D := u-v
    let K := u*v-D
    ∃ d : ℤ, 0 < D ∧ 0 < d ∧ d ∣ K ∧ d*d ≤ K ∧ D ∣ u+d ∧ D ∣ u+K/d ∧
      (u+d)/D = r ∧ (u+K/d)/D = s := by
  dsimp only
  let D := u-v
  let d := D*r-u
  let e := D*s-u
  have hpos : 0 < u*(r-1)-1 := by
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ r-1 by omega) (show 0 ≤ u by omega)
    linarith
  have hd : 0 < d := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ s by omega)
    dsimp [d,D] at hh
    nlinarith only [h, hh, hpos]
  have hD : 0 < D := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ r by omega)
    dsimp [d] at hd
    linarith
  have hde : d < e := by
    have := mul_lt_mul_of_pos_left hrs hD
    dsimp [d,e]
    linarith
  have heq : d*e = u*v-D := by
    dsimp [d,e,D]
    linear_combination (u-v)*h
  have hquo : (u*v-D)/d = e := by rw [← heq,Int.mul_ediv_cancel_left _ hd.ne']
  have hdr : u+d = D*r := by dsimp [d]; ring
  have hes : u+e = D*s := by dsimp [e]; ring
  refine ⟨d,hD,hd,⟨e,heq.symm⟩,?_,⟨r,hdr⟩,?_,?_,?_⟩
  · exact heq ▸ mul_le_mul_of_nonneg_left hde.le hd.le
  · exact ⟨s,by change u+(u*v-D)/d = D*s; rw [hquo,hes]⟩
  · change (u+d)/D = r
    rw [hdr, Int.mul_ediv_cancel_left _ hD.ne']
  · change (u+(u*v-D)/d)/D = s
    rw [hquo, hes, Int.mul_ediv_cancel_left _ hD.ne']

theorem predprod_le (l : List ℕ) : (l.map Nat.pred).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => exact Nat.mul_le_mul (Nat.pred_le a) ih

/-- Bounding each reciprocal by the reciprocal of the least factor gives a product bound. -/
theorem prod_bound (p : ℕ) (l : List ℕ) (h : ∀ q ∈ l, p ≤ q) :
    p * l.prod ≤ p * (l.map Nat.pred).prod + l.length * l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpx := h x (by simp)
    have hi := ih (fun q hq => h q (by simp [hq]))
    have hprod : (xs.map Nat.pred).prod ≤ xs.prod := predprod_le xs
    have hstep := Nat.mul_le_mul_right xs.prod hpx
    have hpred : x ≤ x.pred + 1 := by simp only [Nat.pred_eq_sub_one]; omega
    have hbase := Nat.mul_le_mul_right (p * (xs.map Nat.pred).prod) hpred
    have hcost := Nat.mul_le_mul_left p hprod
    have hscale := Nat.mul_le_mul_left x hi
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    nlinarith only [hstep,hbase,hcost,hscale]

/-- An exact Euler product forces an explicit bound on its least remaining prime. -/
theorem next_bound (u v p : ℕ) (l : List ℕ) (hp : 0 < p) (hsmall : ∀ q ∈ l, p ≤ q)
    (huv : v ≤ u) (he : u * (l.map Nat.pred).prod + 1 = v * l.prod) :
    (u-v)*p < l.length*u := by
  have h := Nat.mul_le_mul_left u (prod_bound p l hsmall)
  have hmul := congrArg (p * ·) he
  have h' := Nat.sub_add_cancel huv
  suffices hcross : ((u-v)*p)*l.prod < (l.length*u)*l.prod from Nat.lt_of_mul_lt_mul_right hcross
  nlinarith only [h,hmul,congrArg (fun i => i*p*l.prod) h',hp]

theorem gap_pos (u v p : ℕ) (l : List ℕ) (hu : 2 ≤ u) (hp : 0 < p)
    (hpos : ∀ q ∈ l, 0 < q)
    (he : u * ((p::l).map Nat.pred).prod + 1 = v * (p::l).prod) : v < u := by
  have htail : 0 < l.prod := List.prod_pos hpos
  have hgap : ((p::l).map Nat.pred).prod < (p::l).prod :=
    (Nat.mul_le_mul_left p.pred (predprod_le l)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.pred_lt hp.ne') htail)
  have h := Nat.mul_le_mul_left u (show ((p::l).map Nat.pred).prod + 1 ≤ (p::l).prod from hgap)
  suffices hcross : v*(p::l).prod < u*(p::l).prod from Nat.lt_of_mul_lt_mul_right hcross
  nlinarith only [h, hu, he]

set_option maxHeartbeats 4000000 in
theorem at_least_five_factors (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hpr : ∀ q ∈ l, 6 < q ∧ q.Prime)
    (he : 6 * (l.map Nat.pred).prod + 1 = 5 * l.prod) : 5 ≤ l.length := by
  let admissible (p : ℕ) : Bool :=
    p % 2 != 0 && p % 3 != 0 && p % 5 != 0
  let anyBlock (f : ℕ → Bool) : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) f (fun d ih a => ih a || ih (a + 2^d))
  let scan : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun u v _ => u+1 == v)
      (fun k ih u v lo => match k with
        | 0 =>
          let d := u-v
          let p := (u-1)/d
          d*p == u-1 && lo < p && admissible p
        | j+1 =>
          let d := u-v
          let lower := max (lo+1) (u/d+1)
          let upper := ((j+2)*u-1)/d
          lower ≤ upper && anyBlock (fun p => p ≤ upper && admissible p &&
            ih (u*(p-1)) (v*p) p) ((upper-lower).log2 + 1) lower)
  have certificate : ∀ t : Fin 5, scan t.val 6 5 6 = false := by
    dsimp only [scan,anyBlock,admissible]
    decide +kernel

  have anyBlock_true (f : ℕ → Bool) (d a p : ℕ)
      (hm : a ≤ p) (hb : p < a+2^d) (hf : f p = true) : anyBlock f d a = true := by
    induction d generalizing a with
    | zero =>
      have : p = a := by simp at hb; omega
      simpa [anyBlock,this] using hf
    | succ d ih =>
      by_cases h : p < a + 2 ^ d
      · simp [anyBlock, ih a hm h]
      · have h' : p < (a+2^d)+2^d := by rw [pow_succ] at hb; omega
        simp [anyBlock, ih (a + 2^d) (by omega) h']

  have scan_of_witness (l : List ℕ) (u v lo : ℕ) (hu : 2 ≤ u) (hlo : 6 ≤ lo)
      (hs : l.Pairwise (· < ·)) (hpr : ∀ q ∈ l, lo < q ∧ admissible q = true)
      (he : u * (l.map Nat.pred).prod + 1 = v * l.prod) :
      scan l.length u v lo = true := by
    induction l generalizing u v lo with
    | nil => simpa [scan] using he
    | cons p tail ih =>
      obtain ⟨hlp,hp⟩ := hpr p (by simp)
      have hpos : 0 < p := by omega
      obtain ⟨hs1,hs2⟩ := List.pairwise_cons.mp hs
      have huv := gap_pos u v p tail hu hpos
        (fun z hz => by have := (hpr z (by simp [hz])).1; omega) he
      cases tail with
      | nil =>
        have he' : u * (p-1) + 1 = v * p := by simpa using he
        have hpred : p-1+1=p := by omega
        have hx : (u-v)*p = u-1 := by
          rw [Nat.sub_mul]
          have hh := congrArg (u * ·) hpred
          simp only [Nat.mul_add,Nat.mul_one] at hh
          omega
        have hval : (u-1)/(u-v) = p := by
          rw [← hx,Nat.mul_div_cancel_left _ (by omega)]
        simp [scan,hval,hx,hlp,hp]
      | cons q qs =>
        have hmin : ∀ z ∈ p::q::qs, p ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rfl
          · exact (hs1 z hz).le
        have hb := next_bound u v p (p::q::qs) hpos hmin huv.le he
        have hb' : p ≤ ((qs.length+2)*u-1)/(u-v) := by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have hb0 : (u-v)*p < (qs.length+2)*u := hb
          rw [Nat.mul_comm p]
          omega
        have hu' : 2 ≤ u*(p-1) := le_trans hu (Nat.le_mul_of_pos_right _ (by omega))
        have ht : u*(p-1)*((q::qs).map Nat.pred).prod+1 = v*p*(q::qs).prod := by
          simpa only [List.map_cons,List.prod_cons,Nat.pred_eq_sub_one,Nat.mul_assoc] using he
        have hpq := hs1 q (by simp)
        have hgap := gap_pos (u*(p-1)) (v*p) q qs hu' (by omega)
          (fun z hz => by have := hs1 z (by simp [hz]); omega) ht
        have huD : u/(u-v)<p := by
          apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          rw [Nat.mul_comm p, Nat.sub_mul]
          have hrec : u*(p-1)+u=u*p := by
            rw [←Nat.mul_succ]; congr 1; omega
          omega
        let lower := max (lo+1) (u/(u-v)+1)
        let upper := ((qs.length+2)*u-1)/(u-v)
        have hl : lower ≤ p := by dsimp [lower]; omega
        have hh : upper-lower < 2^((upper-lower).log2+1) := by
          rw [Nat.log2_eq_log_two]
          exact Nat.lt_pow_succ_log_self (by decide) _
        have hi := ih _ _ p hu' (by omega) hs2
          (fun z hz => ⟨hs1 z hz,(hpr z (by simp [hz])).2⟩) ht
        change (decide (lower ≤ upper) && anyBlock _ ((upper-lower).log2+1) lower) = true
        apply Bool.and_eq_true_iff.mpr
        refine ⟨decide_eq_true (show lower≤upper from hl.trans hb'),?_⟩
        refine anyBlock_true (fun t => decide (t ≤ upper) && admissible t && scan (q::qs).length (u*(t-1)) (v*t) t) ((upper-lower).log2+1) lower p hl (by omega) ?_
        simpa only [decide_eq_true (show p ≤ upper from hb'), hp, Bool.true_and] using hi

  have admissible_of_prime {p : ℕ} (hp : p.Prime) (h : 6 < p) : admissible p = true := by
    have hdiv (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
      intro he
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    have htwo : p % 2 = 1 := by have := hdiv 2 (by decide) (by omega); omega
    simp [admissible,htwo,hdiv 3 (by decide) (by omega),
      hdiv 5 (by decide) (by omega)]

  have h := scan_of_witness l 6 5 6 (by decide) (by decide) hs (fun q hq =>
    ⟨(hpr q hq).1,admissible_of_prime (hpr q hq).2 (hpr q hq).1⟩) he
  by_contra! hlen
  have hh := certificate ⟨l.length,by omega⟩
  change scan l.length 6 5 6 = false at hh
  rw [hh] at h
  contradiction

lemma last_two {l : List ℕ} (h : 2 ≤ l.length) : ∃ a r s, l = a ++ [r,s] := by
  let t := l.drop (l.length-2)
  have ht : t.length = 2 := by dsimp [t]; rw [List.length_drop]; omega
  obtain ⟨r,s,hrs⟩ := List.length_eq_two.mp ht
  refine ⟨l.take (l.length-2),r,s,?_⟩
  rw [← hrs]
  exact (List.take_append_drop _ _).symm

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1.H2 := by
  intro hfour hmore n ho hc he hn
  by_cases h5 : 5 ∣ n
  · exact five_divisor he h5
  exfalso
  have hs := residual_squarefree he
  obtain ⟨sort,pr⟩ := primes_data hs ho hc h5
  have prodn := Nat.prod_primeFactorsList hs.ne_zero
  have φ := totprod _ sort (fun p hp => (pr p hp).2)
  rw [prodn] at φ
  have hEuler : 6*(n.primeFactorsList.map Nat.pred).prod+1 = 5*n.primeFactorsList.prod := by
    rw [←φ,prodn]
    exact he
  have hlen := at_least_five_factors _ sort pr hEuler
  obtain ⟨a,r,s,hl⟩ := last_two (show 2 ≤ n.primeFactorsList.length by omega)
  rw [hl] at pr sort prodn φ hlen
  obtain ⟨ha,hrs,har⟩ := List.pairwise_append.mp sort
  have hrs' : r < s := by simpa using hrs
  have hpr := pr r (by simp)
  have hps := pr s (by simp)
  have hap : ∀ p ∈ a, 6 < p ∧ Nat.Prime p := fun p hp => pr p (by simp [hp])
  have hapr : ∀ p ∈ a, p < r := fun p hp => har p hp r (by simp)
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  simp only [List.prod_append,List.map_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Nat.mul_one,Nat.pred_eq_sub_one] at prodn φ
  let u : ℤ := 6 * ((a.map Nat.pred).prod : ℕ)
  let v : ℤ := 5 * (a.prod : ℕ)
  have hup : 0 < (a.map Nat.pred).prod := by
    apply List.prod_pos
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have := (hap q hq).1
    rw [Nat.pred_eq_sub_one]
    omega
  have hvp : 0 < a.prod := List.prod_pos (fun p hp => (hap p hp).2.pos)
  have hu : 2 ≤ u := by dsimp [u]; omega
  have hv : 2 ≤ v := by dsimp [v]; omega
  have hnat : (6*(a.map Nat.pred).prod)*(r-1)*(s-1)+1 = (5*a.prod)*r*s := by
    rw [φ] at he
    simpa only [←prodn,Nat.mul_assoc] using he
  have hr : 2 ≤ r := hpr.2.two_le
  have hs' : 2 ≤ s := hps.2.two_le
  zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at hnat
  have heq : u*((r:ℤ)-1)*(s-1)+1 = v*r*s := by simpa [u,v] using hnat
  have hri : (2:ℤ) ≤ r := by exact_mod_cast hr
  have hrsi : (r:ℤ)<s := by exact_mod_cast hrs'
  obtain ⟨d,hD,hd,hdk,hds,h1,h2,hrq,hsq⟩ := last_pair hu hri hrsi heq
  have hbig : 1 < d := by
    by_contra! hb
    have hd1 : d=1 := by omega
    subst d
    have hh := Int.ediv_mul_cancel h1
    rw [hrq] at hh
    have hd2 : (u-v)*(r:ℤ) = u+1 := by linarith only [hh, mul_comm (r:ℤ) (u-v)]
    have hd3 : u+(u*v-(u-v))/1 = v*(u+1) := by simp; ring
    rw [hd3,←hd2,←mul_assoc,mul_comm v (u-v),mul_assoc,Int.mul_ediv_cancel_left _ hD.ne'] at hsq
    have hdvd : r ∣ s := by
      have hh' : (s:ℤ) = r*v := by linarith only [hsq,mul_comm v (r:ℤ)]
      exact_mod_cast (show (r:ℤ) ∣ s from ⟨v,hh'⟩)
    rcases (Nat.dvd_prime hps.2).mp hdvd with ht | ht <;> omega
  have hrf : ((u+d)/(u-v)).toNat = r := by rw [hrq]; rfl
  have hsf : ((u+(u*v-(u-v))/d)/(u-v)).toNat = s := by rw [hsq]; rfl
  have hcert : ¬(8*a.prod*r*s+1).Prime := by
    by_cases hlen2 : a.length = 3
    · have hh := hfour a hlen2 ha hap hD d hbig hdk hds h1 h2
      let x := ((u+d)/(u-v)).toNat
      let y := ((u+(u*v-(u-v))/d)/(u-v)).toNat
      change (∀ p ∈ a, p < x) → x < y → x.Prime → y.Prime → ¬(8*a.prod*x*y+1).Prime at hh
      dsimp only [x,y] at hh
      simp only [hrf,hsf] at hh
      exact hh hapr hrs' hpr.2 hps.2
    · have hh := hmore a (by omega) ha hap hD d hbig hdk hds h1 h2
      let x := ((u+d)/(u-v)).toNat
      let y := ((u+(u*v-(u-v))/d)/(u-v)).toNat
      change (∀ p ∈ a, p < x) → x < y → x.Prime → y.Prime → ¬(8*a.prod*x*y+1).Prime at hh
      dsimp only [x,y] at hh
      simp only [hrf,hsf] at hh
      exact hh hapr hrs' hpr.2 hps.2
  apply hcert
  simpa only [←prodn,Nat.mul_assoc] using hn

end OMA.R_oeis_a110074_R1_H2_R2
