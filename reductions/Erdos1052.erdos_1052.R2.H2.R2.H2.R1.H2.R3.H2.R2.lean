import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

/-!
A prime t of the fixed core that divides q+1 bounds the length of the
Cunningham chain xᵢ = 2ⁱ(q-1)+1 above q. Deleting the whole chain from
the support leaves a reduced fraction with gap 2^(j+1)-1. If another
prime w supplies the last xⱼ with multiplier m greater than two, delete
w as well. The gcd of w+1 with the new denominator recovers m exactly.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H2.R2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2

theorem chain_offset (e i : ℕ) :
    (2^i * e + 1) + (2^(i+1) - 1) = 2^i * (e+2) := by
  have h := Nat.two_pow_pos i
  rw [pow_succ, Nat.mul_add]
  omega

/-- At the first missing term, all preceding Mersenne numbers have avoided t. -/
theorem chain_exit {S : Finset ℕ} {e t : ℕ} (ht : t.Prime) (htodd : Odd t)
    (htq : t ∣ e+2) (hstart : e+1 ∈ S) (hfree : ∀ s ∈ S, ¬ t ∣ s) :
    ∃ j : ℕ, j+3 ≤ t ∧ (∀ i ≤ j, 2^i * e + 1 ∈ S) ∧
      2^(j+1) * e + 1 ∉ S ∧ (∀ i ≤ j, ¬ t ∣ 2^(i+1)-1) := by
  classical
  let x := fun i : ℕ => 2^i * e + 1
  have sieve (i : ℕ) (hi : x i ∈ S) : ¬ t ∣ 2^(i+1)-1 := by
    intro hd
    apply hfree (x i) hi
    apply (Nat.dvd_add_iff_left hd).mpr
    rw [show x i + (2^(i+1)-1) = 2^i * (e+2) from chain_offset e i]
    exact dvd_mul_of_dvd_right htq _
  have ht3 : 3 ≤ t := by
    have h := ht.two_le
    have hn := htodd.not_two_dvd_nat
    omega
  have stop : x (t-2) ∉ S := by
    intro hin
    apply sieve _ hin
    rw [show t-2+1 = t-1 by omega]
    exact Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card ht (Nat.coprime_two_left.mpr htodd))
  have missing : ∃ i, x i ∉ S := ⟨_, stop⟩
  have hmiss := Nat.find_spec missing
  have hbound := Nat.find_min' missing stop
  have hzero : x 0 ∈ S := by simpa [x] using hstart
  have hpos : 0 < Nat.find missing := by
    by_contra! hn
    have heq : Nat.find missing = 0 := by omega
    exact hmiss (heq ▸ hzero)
  let j := Nat.find missing - 1
  have hj : j+1 = Nat.find missing := by dsimp [j]; omega
  have below (i : ℕ) (hi : i ≤ j) : x i ∈ S :=
    not_not.mp (Nat.find_min missing (m := i) (by omega))
  exact ⟨j, by omega, below, hj ▸ hmiss, fun i hi => sieve i (below i hi)⟩

theorem telescoping_chain (e j : ℕ) :
    (∏ i ∈ Finset.range (j+1), (1 + (2^i*e+1))) * (2^j*e+1) =
      (2^j*(e+2)) * ∏ i ∈ Finset.range (j+1), (2^i*e+1) := by
  induction j with
  | zero => simp [Nat.add_comm]; omega
  | succ j ih =>
    rw [Finset.prod_range_succ _ (j+1), Finset.prod_range_succ _ (j+1)]
    have step : 1 + (2^(j+1)*e+1) = 2*(2^j*e+1) := by rw [pow_succ]; ring
    rw [step]
    calc
      _ = ((∏ i ∈ Finset.range (j+1), (1+(2^i*e+1))) * (2^j*e+1)) *
            (2*(2^(j+1)*e+1)) := by ac_rfl
      _ = _ := by rw [ih, pow_succ]; ring

theorem chain_strictMono {e : ℕ} (he : 0 < e) :
    StrictMono fun i : ℕ => 2^i*e+1 := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < 2^i*e := Nat.mul_pos (Nat.two_pow_pos _) he
  rw [pow_succ]
  nlinarith only [hp]

/-- Deleting or restoring the chain preserves the balance exactly. -/
theorem remove_chain {u v e j : ℕ} {S : Finset ℕ} (he : 0 < e)
    (hin : ∀ i ≤ j, 2^i*e+1 ∈ S) :
    let C := (Finset.range (j+1)).image fun i : ℕ => 2^i*e+1
    let T := S \ C
    (u * (∏ s ∈ S, (1+s)) = v * ∏ s ∈ S, s) ↔
      (u * ∏ s ∈ T, (1+s)) * (2^j*(e+2)) = (v * ∏ s ∈ T, s) * (2^j*e+1) := by
  classical
  intro C T
  have sub : C ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hin i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hprod : (∏ s ∈ C, (1+s)) * (2^j*e+1) = (2^j*(e+2)) * ∏ s ∈ C, s := by
    dsimp only [C]
    simp only [Finset.prod_image (chain_strictMono he).injective.injOn]
    exact telescoping_chain e j
  have hpos : 0 < ∏ s ∈ C, s := by
    apply Finset.prod_pos
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.succ_pos _
  have left_eq : (u * ∏ s ∈ S, (1+s)) * (2^j*e+1) =
      ((u * ∏ s ∈ T, (1+s)) * (2^j*(e+2))) * ∏ s ∈ C, s := by
    rw [← Finset.prod_sdiff (f := fun s : ℕ => 1+s) sub]
    calc
      _ = (u * ∏ s ∈ T, (1+s)) * ((∏ s ∈ C, (1+s)) * (2^j*e+1)) := by ac_rfl
      _ = _ := by rw [hprod]; ac_rfl
  have right_eq : (v * ∏ s ∈ S, s) * (2^j*e+1) =
      ((v * ∏ s ∈ T, s) * (2^j*e+1)) * ∏ s ∈ C, s := by
    rw [← Finset.prod_sdiff (f := fun s : ℕ => s) sub]
    ac_rfl
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← left_eq, ← right_eq, h]
  · intro h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^j*e))
    rw [left_eq, right_eq, h]

/-- Recover a coprime pair from any positive multiple of its ratio. -/
theorem reduced_ratio {A B x y : ℕ} (hA : 0 < A) (hx : 0 < x)
    (hcop : x.Coprime y) (h : A*y = B*x) :
    A / A.gcd B = x ∧ B / A.gcd B = y := by
  obtain ⟨g, hg⟩ : x ∣ A := hcop.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  have hgpos : 0 < g := by by_contra! hn; simp [show g = 0 by omega] at hg; omega
  have hb : B = g*y := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [← h, hg]
    ac_rfl
  have ha : A = g*x := hg.trans (mul_comm _ _)
  rw [ha, hb, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos]
  exact ⟨rfl, rfl⟩

/-- A core numerator can only supply a prime of size at most c+1 outside the seed. -/
theorem large_prime_of_core_product {a c y : ℕ} (hc : Odd c)
    (hy : y.Prime) (hlarge : c+1 < y)
    (hd : y ∣ ∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) :
    y ∣ 2^a+1 := by
  obtain ⟨l, hl, hlval⟩ := (Prime.dvd_finsetProd_iff hy.prime _).mp hd
  have hlp := Nat.prime_of_mem_primeFactors hl
  have hf := Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne'
  by_cases h2 : l = 2
  · subst l
    simpa [hf, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, Nat.add_comm] using hlval
  · have hn : ¬ l ∣ 2^a := fun hdvd =>
      h2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow hdvd))
    have hh : y ∣ 1+l^c.factorization l := by
      rwa [hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at hlval
    have hu := Nat.le_of_dvd (by positivity : 0 < 1+l^c.factorization l) hh
    have hlc := Nat.le_of_dvd hc.pos (Nat.ordProj_dvd c l)
    omega

/-- Deleting a supplier w with w+1 = m*y replaces the ratio y/v by w/(m*v). -/
theorem remove_supplier {A B y v w m : ℕ} (hA : 0 < A) (hy : 0 < y) (hm : 0 < m)
    (hw : w.Prime) (hcop : y.Coprime v) (hmw : m < w) (hvw : v < w) (hv : 0 < v)
    (hedge : w+1 = m*y) (balance : (A*(1+w))*v = (B*w)*y) :
    let n := A / A.gcd B
    let d := B / A.gcd B
    let k := (n+1).gcd d
    n = w ∧ d = m*v ∧ k = m ∧ (n+1)/k = y ∧ d/k = v := by
  have hcross : A*(m*v) = B*w := by
    apply Nat.eq_of_mul_eq_mul_right hy
    calc
      _ = (A*(m*y))*v := by ac_rfl
      _ = (B*w)*y := by rwa [← hedge, Nat.add_comm w 1]
  have hcop' : w.Coprime (m*v) :=
    (hw.coprime_iff_not_dvd.mpr (fun h => hmw.not_ge (Nat.le_of_dvd hm h))).mul_right
      (hw.coprime_iff_not_dvd.mpr (fun h => hvw.not_ge (Nat.le_of_dvd hv h)))
  obtain ⟨hn, hd⟩ := reduced_ratio hA hw.pos hcop' hcross
  dsimp only
  rw [hn, hd, hedge, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- For a fixed length, bound the large support primes in the reduced denominator
when the recovered chain ends at a prime divisor of the dyadic seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
  ∀ j : ℕ, ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let b := 2^a*c
    let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
    let A := u * ∏ s ∈ T, (1+s)
    let B := (2*b) * ∏ s ∈ T, s
    let g := A.gcd B
    let y := A/g
    let v := B/g
    let e := (y-1)/2^j
    let C := (Finset.range (j+1)).image fun i : ℕ => 2^i*e+1
    let W := T ∪ C
    5 ≤ a → 0 < j → 2 ≤ e → c+1 < y → y = 2^j*e+1 →
    v = y+(2^(j+1)-1) → y ∣ 2^a+1 → ¬ e+1 ∣ 2^a+1 →
    Disjoint T C → 2*y-1 ∉ W → 4 ≤ W.card → W ⊆ Finset.Icc 3 u →
    (∀ s ∈ W, s.Prime ∧ ¬ s ∣ b) →
    (∃ t ∈ c.primeFactors, t ∣ e+2 ∧ j+3 ≤ t ∧ ∀ i ≤ j, ¬ t ∣ 2^(i+1)-1) →
    (T.filter fun s => K < s ∧ s ∣ v).card ≤ 1

/-- When a larger multiplier ends the chain, recover it as gcd(n+1,d) from the
remaining numerator and denominator. Only the quotient d/k supplies the children. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
  ∀ j : ℕ, ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let b := 2^a*c
    let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
    let A := u * ∏ s ∈ T, (1+s)
    let B := (2*b) * ∏ s ∈ T, s
    let g := A.gcd B
    let n := A/g
    let d := B/g
    let k := (n+1).gcd d
    let y := (n+1)/k
    let v := d/k
    let e := (y-1)/2^j
    let C := (Finset.range (j+1)).image fun i : ℕ => 2^i*e+1
    let W := insert n (T ∪ C)
    5 ≤ a → 4 ≤ k → Even k → 2 ≤ e → c+1 < y → y = 2^j*e+1 →
    v = y+(2^(j+1)-1) → ¬ y ∣ u → ¬ e+1 ∣ 2^a+1 →
    Disjoint T C → n ∉ T ∪ C → 2*y-1 ∉ W → 4 ≤ W.card → W ⊆ Finset.Icc 3 u →
    (∀ s ∈ W, s.Prime ∧ ¬ s ∣ b) →
    (∃ t ∈ c.primeFactors, t ∣ e+2 ∧ j+3 ≤ t ∧ ∀ i ≤ j, ¬ t ∣ 2^(i+1)-1) →
    (T.filter fun s => K < s ∧ s ∣ v).card ≤ 1

theorem pair_bound {T : Finset ℕ} {K v p r : ℕ}
    (hcard : (T.filter fun s => K < s ∧ s ∣ v).card ≤ 1)
    (hp : p ∈ T) (hr : r ∈ T) (hne : p ≠ r) (hpd : p ∣ v) (hrd : r ∣ v) :
    min p r ≤ K := by
  by_contra! h
  obtain ⟨hkp, hkr⟩ := lt_min_iff.mp h
  exact hne (Finset.card_le_one_iff.mp hcard
    (Finset.mem_filter.mpr ⟨hp,hkp,hpd⟩) (Finset.mem_filter.mpr ⟨hr,hkr,hrd⟩))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3.H2 := by
  classical
  intro first second c hc hpower
  choose K₁ seed_bound using first c hc hpower
  choose K₂ supplier_bound using second c hc hpower
  let K := (Finset.range c).sup fun j => max (K₁ j) (K₂ j)
  refine ⟨max (c+1) K, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hS hbal q hq hnseed p r hp hr hpS hrS hne hfork
  obtain ⟨t, ht, htc, hprt⟩ := hfork
  let b := 2^a*c
  let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
  change u * (∏ s ∈ S, (1+s)) = (2*b) * ∏ s ∈ S, s at hbal
  have lower {z : ℕ} (hz : z ∈ S) : 3 ≤ z := (Finset.mem_Icc.mp (hI hz)).1
  have htodd : Odd t := ht.odd_of_ne_two (fun h => hc.not_two_dvd_nat (h ▸ htc))
  have htfree (s : ℕ) (hs : s ∈ S) : ¬ t ∣ s := by
    intro hd
    have hts := (Nat.prime_dvd_prime_iff_eq ht (hS s hs).1).mp hd
    exact (hS s hs).2 (dvd_mul_of_dvd_right (hts ▸ htc) _)
  have hpr : p*r ∣ 1+q := (dvd_mul_right (p*r) t).trans hprt
  have hprle := Nat.le_of_dvd (by omega : 0 < 1+q) hpr
  have hpq : p < q := by
    have h := Nat.mul_le_mul_left p (lower hrS)
    have := hp.two_le
    omega
  have hrq : r < q := by
    have h := Nat.mul_le_mul_right r (lower hpS)
    have := hr.two_le
    omega
  let e := q-1
  have he2 : 2 ≤ e := by have := lower hq; dsimp [e]; omega
  have heq : e+1 = q := by dsimp [e]; have := lower hq; omega
  have heq' : e+2 = 1+q := by omega
  have htq : t ∣ e+2 := heq' ▸ (dvd_mul_left t (p*r)).trans hprt
  obtain ⟨j, hjt, hchain, hnext, hsieve⟩ := chain_exit ht htodd htq (heq ▸ hq) htfree
  let x := fun i : ℕ => 2^i*e+1
  let C := (Finset.range (j+1)).image x
  let T := S \ C
  let y := x j
  let v := 2^j*(e+2)
  have mono : StrictMono x := chain_strictMono (by omega)
  have hx0 : x 0 = q := by simpa [x] using heq
  have sub : C ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hchain _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have segment {s : ℕ} (hs : s ∈ C) : q ≤ s ∧ s ≤ y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨hx0 ▸ mono.monotone (Nat.zero_le i),
      mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  have hqy : q ≤ y := hx0 ▸ mono.monotone (Nat.zero_le j)
  by_cases hlarge : c+1 < y
  swap
  · exact (min_le_left p r).trans (by omega)
  have hyS : y ∈ S := hchain j le_rfl
  have hyp := (hS y hyS).1
  have hy3 := lower hyS
  have hT : T ∪ C = S := Finset.sdiff_union_of_subset sub
  have disj : Disjoint T C := Finset.sdiff_disjoint
  have hskip : 2*y-1 ∉ S := by
    have h : x (j+1)+1 = 2*y := by dsimp [x,y]; rw [pow_succ]; ring
    rwa [show 2*y-1 = x (j+1) by omega]
  have eback : (y-1)/2^j = e := by
    dsimp [y, x]
    simp [Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  have vgap : v = y + (2^(j+1)-1) := (chain_offset e j).symm
  have power_pos := Nat.two_pow_pos j
  have gap_small : 2^(j+1)-1 < y := by
    have h := Nat.mul_le_mul_left (2^j) he2
    dsimp [y,x]
    rw [pow_succ]
    omega
  have gap_pos : 0 < 2^(j+1)-1 := by rw [pow_succ]; omega
  have hcop : y.Coprime v := by
    rw [vgap, Nat.add_comm y _, Nat.coprime_add_self_right]
    exact hyp.coprime_iff_not_dvd.mpr (fun h => gap_small.not_ge (Nat.le_of_dvd gap_pos h))
  have hvpos : 0 < v := by omega
  have huv : 0 < u := Finset.prod_pos (fun _ _ => by omega)
  have pT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpS, fun h => hpq.not_ge (segment h).1⟩
  have rT : r ∈ T := Finset.mem_sdiff.mpr ⟨hrS, fun h => hrq.not_ge (segment h).1⟩
  have hpd : p ∣ v := dvd_mul_of_dvd_right (heq' ▸ (dvd_mul_right p r).trans hpr) _
  have hrd : r ∣ v := dvd_mul_of_dvd_right (heq' ▸ (dvd_mul_left r p).trans hpr) _
  have cert : ∃ t ∈ c.primeFactors, t ∣ e+2 ∧ j+3 ≤ t ∧ ∀ i ≤ j, ¬ t ∣ 2^(i+1)-1 :=
    ⟨t, Nat.mem_primeFactors.mpr ⟨ht,htc,hc.pos.ne'⟩, htq, hjt, hsieve⟩
  have jmem : j ∈ Finset.range c := Finset.mem_range.mpr (by
    have := Nat.le_of_dvd hc.pos htc
    omega)
  have Kbound : max (K₁ j) (K₂ j) ≤ K := Finset.le_sup (f := fun i => max (K₁ i) (K₂ i)) jmem
  have hcross : (u * ∏ s ∈ T, (1+s))*v = ((2*b) * ∏ s ∈ T, s)*y :=
    (remove_chain (u := u) (v := 2*b) (by omega : 0 < e) hchain).mp hbal
  by_cases huseed : y ∣ u
  · have hseed := large_prime_of_core_product hc hyp hlarge huseed
    have hjpos : 0 < j := by
      by_contra! hz
      have hyq : y = q := by simpa [y, show j=0 by omega] using hx0
      exact hnseed (hyq ▸ hseed)
    have hA := Nat.mul_pos huv (Finset.prod_pos (s := T) (f := fun s : ℕ => 1+s)
      (fun _ _ => by omega))
    obtain ⟨hnum, hden⟩ := reduced_ratio hA hyp.pos hcop hcross
    have bound := seed_bound j a T
    dsimp only at bound
    rw [hnum, hden, eback, hT] at bound
    have cards := bound ha hjpos he2 hlarge rfl vgap hseed (heq ▸ hnseed)
      disj hskip hcard hI hS cert
    exact (pair_bound cards pT rT hne hpd hrd).trans
      (((le_max_left (K₁ j) (K₂ j)).trans Kbound).trans (le_max_right _ _))
  · have hyd : y ∣ (2*b) * ∏ s ∈ S, s :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s : ℕ => s) hyS) _
    rw [← hbal] at hyd
    obtain ⟨w, hw, hedge'⟩ := (Prime.dvd_finsetProd_iff hyp.prime _).mp
      ((hyp.dvd_mul.mp hyd).resolve_left huseed)
    obtain ⟨m, hm⟩ := hedge'
    have hedge : w+1 = m*y := (Nat.add_comm w 1).trans (hm.trans (mul_comm _ _))
    have hmpos : 0 < m := by by_contra! hz; simp [show m=0 by omega] at hedge
    have hwo := (hS w hw).1.odd_of_ne_two (by have := lower hw; omega)
    have hyo := hyp.odd_of_ne_two (by omega)
    have hmeven : Even m := (Nat.even_mul.mp (hedge ▸ hwo.add_odd odd_one)).resolve_right
      (Nat.not_even_iff_odd.mpr hyo)
    have hm4 : 4 ≤ m := by
      have hm2 : m ≠ 2 := by
        intro hh
        rw [hh] at hedge
        exact hskip (show 2*y-1 ∈ S from (show 2*y-1=w by omega) ▸ hw)
      obtain ⟨k,hk⟩ := hmeven
      omega
    have hwbig := Nat.mul_le_mul_right y hm4
    have hwy : y < w := by omega
    have hvw : v < w := by omega
    have hmw : m < w := by
      have h := Nat.mul_le_mul_left m hy3
      omega
    have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨hw, fun h => hwy.not_ge (segment h).2⟩
    let U := T.erase w
    let A := u * ∏ s ∈ U, (1+s)
    let B := (2*b) * ∏ s ∈ U, s
    have split (f : ℕ → ℕ) : (∏ s ∈ T, f s) = (∏ s ∈ U, f s) * f w :=
      (Finset.prod_erase_mul T f hwT).symm
    have hrest : (A*(1+w))*v = (B*w)*y := by
      rw [split (fun s => 1+s), split (fun s => s)] at hcross
      simpa only [A,B,mul_assoc] using hcross
    have hA : 0 < A := Nat.mul_pos huv (Finset.prod_pos fun _ _ => by omega)
    obtain ⟨hnum, hden, hk, hchild, hquot⟩ :=
      remove_supplier hA hyp.pos hmpos (hS w hw).1 hcop hmw hvw hvpos hedge hrest
    rw [hnum, hden] at hk
    rw [hnum, hden, hk] at hchild
    rw [hnum, hden, hk] at hquot
    have hW : insert w (U ∪ C) = S := by
      rw [← Finset.insert_union, Finset.insert_erase hwT, hT]
    have hwout : w ∉ U ∪ C := by
      simp only [U, Finset.mem_union, Finset.notMem_erase, false_or]
      exact fun h => hwy.not_ge (segment h).2
    have bound := supplier_bound j a U
    dsimp only at bound
    rw [hnum, hden, hk, hchild, hquot, eback, hW] at bound
    have cards := bound ha hm4 hmeven he2 hlarge rfl vgap huseed (heq ▸ hnseed)
      (disj.mono_left (Finset.erase_subset _ _)) hwout hskip hcard hI hS cert
    have pU : p ∈ U := Finset.mem_erase.mpr ⟨by omega, pT⟩
    have rU : r ∈ U := Finset.mem_erase.mpr ⟨by omega, rT⟩
    exact (pair_bound cards pU rU hne hpd hrd).trans
      (((le_max_right (K₁ j) (K₂ j)).trans Kbound).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2
