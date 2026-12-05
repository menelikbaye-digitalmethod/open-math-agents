import OMAStatements.S_oeis_a095849

-- Credit: @minimumnz

/-! ## Deep records lie in lcm blocks
The least divisor belonging to only one of two integers decides their comparison at sufficiently negative powers. A deep record between consecutive distinct lcms must be a multiple of the earlier lcm.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849
open Filter
open scoped Topology

theorem reciprocal_sigma (k : ℝ) (n : ℕ) :
    sigmaR k n = (n:ℝ)^k * sigmaR (-k) n := by
  unfold sigmaR
  rw [← Nat.sum_div_divisors n (fun d => (d:ℝ)^k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hd := Nat.mem_divisors.mp hp
  rw [Nat.cast_div hd.1 (by exact_mod_cast (Nat.pos_of_mem_divisors hp).ne' : (p:ℝ)≠0),
    Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),div_eq_mul_inv]

theorem deep_no_loss {m n d : ℕ} (hm : 0 < m) (hmn : m<n)
    (hd : d∈m.divisors \ n.divisors) (hfirst : ∀ c ∈ n.divisors \ m.divisors, d<c) :
    ¬ A095848 n := by
  classical
  let u := n.divisors \ m.divisors
  let v := m.divisors \ n.divisors
  have hdpos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1
  have hlim : Tendsto (fun k : ℕ => ∑ c ∈ u, ((d:ℝ)/c)^k) atTop (𝓝 0) := by
    convert tendsto_finsetSum u (fun c hc => tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ d/c by positivity)
      ((div_lt_one (by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hc).1)).mpr
        (by exact_mod_cast hfirst c hc))) using 1
    simp
  intro ⟨K,hK⟩
  have hlarge : ∀ᶠ k : ℕ in atTop, -K < (k:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨k,hk,hsmall⟩ := (hlarge.and (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  let g := fun c : ℕ => (c:ℝ)^(-(k:ℝ))
  have hcomp : (∑ c ∈ v,g c) < ∑ c ∈ u,g c := by
    have h := (hK (-(k:ℝ)) (by linarith)).2 m hm hmn
    change (∑ c ∈ m.divisors,g c) < ∑ c ∈ n.divisors,g c at h
    rw [← Finset.sum_inter_add_sum_sdiff m.divisors n.divisors g,
      ← Finset.sum_inter_add_sum_sdiff n.divisors m.divisors g,
      Finset.inter_comm n.divisors m.divisors] at h
    exact lt_of_add_lt_add_left h
  have hsub : g d ≤ ∑ c ∈ v,g c := Finset.single_le_sum (fun c _ => Real.rpow_nonneg (by positivity) _) hd
  have he (c : ℕ) : (d:ℝ)^k*g c = ((d:ℝ)/c)^k := by
    simp [g,div_eq_mul_inv,mul_pow]
  have hd1 : (d:ℝ)^k * g d = 1 := by rw [he,div_self (by exact_mod_cast hdpos.ne'),one_pow]
  have hmul := mul_lt_mul_of_pos_left (hsub.trans_lt hcomp) (pow_pos (by exact_mod_cast hdpos : (0:ℝ)<d) k)
  rw [hd1, Finset.mul_sum] at hmul
  simp_rw [he] at hmul
  linarith

theorem lcm_divides_of_deep {j n : ℕ} (hle : Nat.lcmUpto j ≤ n) (hd : A095848 n) :
    Nat.lcmUpto j ∣ n := by
  rcases hle.eq_or_lt with h|h
  · simp [h]
  have hall (p : ℕ) (hp : p ∈ Finset.Icc 1 j) : p ∣ Nat.lcmUpto j :=
    Finset.dvd_lcm hp
  apply Finset.lcm_dvd
  intro p hp
  by_contra hh
  have hmem : p ∈ (Nat.lcmUpto j).divisors \ n.divisors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hall p hp,Nat.lcmUpto_ne_zero _⟩,
      fun hm => hh (Nat.dvd_of_mem_divisors hm)⟩
  apply deep_no_loss (Nat.lcmUpto_pos j) h hmem _ hd
  intro c hc
  have hc' := Finset.mem_sdiff.mp hc
  by_contra! hn
  apply hc'.2
  exact Nat.mem_divisors.mpr ⟨hall c (Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hc'.1, hn.trans (Finset.mem_Icc.mp hp).2⟩),Nat.lcmUpto_ne_zero _⟩

theorem deep_block {n : ℕ} (hn : 0 < n) (hd : A095848 n) :
    ∃ j s : ℕ, 0 < s ∧ s ≤ j ∧ n = Nat.lcmUpto j*s ∧ n < Nat.lcmUpto (j+1) := by
  classical
  let j := Nat.findGreatest (fun k => Nat.lcmUpto k ≤ n) n
  have hL : Nat.lcmUpto j ≤ n := Nat.findGreatest_spec (P:=fun k => Nat.lcmUpto k ≤ n) (m:=1) hn (by simpa [Nat.lcmUpto] using (show 1 ≤ n from hn))
  have hnext : n < Nat.lcmUpto (j+1) := by
    by_contra! h
    have hdiv : j+1 ∣ Nat.lcmUpto (j+1) := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have hh := Nat.le_findGreatest (P:=fun k => Nat.lcmUpto k ≤ n) ((Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv).trans h) h
    change j+1 ≤ j at hh
    omega
  obtain ⟨s,hs⟩ := lcm_divides_of_deep hL hd
  have hspos : 0 < s := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hs; omega
  have hdiv : Nat.lcmUpto (j+1) ∣ Nat.lcmUpto j*(j+1) := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨hx1,hxj⟩ := Finset.mem_Icc.mp hx
    rcases eq_or_lt_of_le hxj with rfl|hx'
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (show x ∣ Nat.lcmUpto j from Finset.dvd_lcm
        (Finset.mem_Icc.mpr ⟨hx1,by omega⟩)) _
  have hlt : Nat.lcmUpto j*s < Nat.lcmUpto j*(j+1) :=
    hs ▸ hnext.trans_le (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.succ_pos _)) hdiv)
  exact ⟨j,s,hspos,Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (Nat.lcmUpto_pos _)).mp hlt),hs,hnext⟩

end OMA.R_oeis_a095849_R1

/-! ## An exchange that increases the ordinary divisor count
Replace four prime factors by seven primes of current exponent one. The divisor-count multiplier is at least 2187/2048.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

private def fromExps (P : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ P,p^(e p)

private theorem from_pos {P : Finset ℕ} (hp : ∀p∈P,p.Prime) (e : ℕ → ℕ) :
    0 < fromExps P e := Finset.prod_pos fun p h => pow_pos (hp p h).pos _

private theorem divisor_product {P : Finset ℕ} (hp : ∀p∈P,p.Prime) (e : ℕ → ℕ) :
    (fromExps P e).divisors.card = ∏ p ∈ P,(e p+1) := by
  let m := fromExps P e
  have h (p : ℕ) : m.factorization p = if p∈P then e p else 0 := by
    rw [show m = ∏ p ∈ P,p^(e p) from rfl, Nat.factorization_prod_apply
      (S:=P) (g:=fun q => q^(e q)) (fun q hq => (pow_pos (hp q hq).pos _).ne')]
    calc
      _ = ∑ q ∈ P,if q=p then e p else 0 := Finset.sum_congr rfl fun q hq => by
        rw [(hp q hq).factorization_pow,Finsupp.single_apply]
        split <;> simp_all
      _ = _ := by simp
  have hmem (p : ℕ) : p ∈ m.primeFactors ↔ p∈P ∧ e p≠0 := by
    change p ∈ m.factorization.support ↔ _
    rw [Finsupp.mem_support_iff,h]
    by_cases hp : p∈P <;> simp [hp]
  change m.divisors.card = ∏ p∈P,(e p+1)
  rw [Nat.card_divisors (n:=m) (from_pos hp e).ne']
  calc
    _ = ∏ p ∈ m.primeFactors, (e p+1) := Finset.prod_congr rfl fun p hq => by rw [h,if_pos ((hmem p).mp hq).1]
    _ = _ := Finset.prod_subset (fun p hq => ((hmem p).mp hq).1) fun p hp hn => by
      have he : e p=0 := by simpa [hmem,hp] using hn
      simp [he]

private theorem indicator_prod (P U : Finset ℕ) (hu : U ⊆ P) (a : ℕ → ℕ) :
    (∏ p ∈ P,if p∈U then a p else 1) = ∏ p ∈ U,a p := by
  have h := Finset.prod_subset hu (f:=fun p => if p∈U then a p else 1) (fun p _ ho => by simp [ho])
  simpa using h.symm

theorem trade {n : ℕ} (hn : 0 < n) (U V : Finset ℕ)
    (hu : U ⊆ n.primeFactors) (hv : V ⊆ n.primeFactors) (hdis : Disjoint U V)
    (he : ∀ p∈U,n.factorization p=1) (hc : U.card=7) (hc' : V.card=4)
    (hcost : U.prod id < V.prod id) : ¬ A002182 n := by
  let P := n.primeFactors
  let e := fun p => n.factorization p
  let b := fun p => if p∈U then e p+1 else if p∈V then e p-1 else e p
  let m := fromExps P b
  have hp : ∀ p∈P,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hold : fromExps P e = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hpos : ∀ p∈P, 0 < e p := fun p hq => (hp p hq).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hsize : m*V.prod id = n*U.prod id := by
    rw [← hold, ← indicator_prod P V hv id, ← indicator_prod P U hu id]
    change (∏ p∈P,p^(b p)) * _ = (∏ p∈P,p^(e p)) * _
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hq
    by_cases h : p∈U
    · have h' := Finset.disjoint_left.mp hdis h
      simp [b,h,h',pow_succ]
    · by_cases h' : p∈V
      · simp [b,h,h']
        have hsucc : e p-1+1=e p := by have := hpos p hq; omega
        rw [← pow_succ,hsucc]
      · simp [b,h,h']
  have hlt : m<n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=V.prod id)
    rw [hsize]
    exact Nat.mul_lt_mul_of_pos_left hcost hn
  have hcount : 3^U.card * n.divisors.card ≤ 2^(U∪V).card * m.divisors.card := by
    have h₁ := indicator_prod P U hu (fun _ => 3)
    have huv : U∪V ⊆ P := Finset.union_subset hu hv
    have h₂ := indicator_prod P (U∪V) huv (fun _ => 2)
    rw [Finset.prod_const] at h₁ h₂
    have hncount := divisor_product hp e
    rw [hold] at hncount
    rw [← h₁,← h₂,hncount,divisor_product hp b,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hq
    by_cases h : p∈U
    · have hh : e p=1 := he p h
      simp [b,h,hh]
    · by_cases h' : p∈V
      · simp [b,h,h']
        have := hpos p hq
        omega
      · simp [b,h,h']
  rw [Finset.card_union_of_disjoint hdis,hc,hc'] at hcount
  intro hrec
  have hh := hrec.2 m (from_pos hp b) hlt
  norm_num at hcount
  omega

end OMA.R_oeis_a095849_R1

/-! ## Prime intervals at every sufficiently large index
Bertrand’s postulate supplies eight prime choices above the square root and four near the upper end. The comparison holds uniformly starting at 2^170.
-/

namespace OMA.R_oeis_a095849_R1

private def Window (j : ℕ) : Prop := ∃ W V : Finset ℕ,
  W.card=8 ∧ V.card=4 ∧ Disjoint W V ∧
  (∀ p∈W,p.Prime ∧ p≤j ∧ j<p^2) ∧ (∀ q∈V,q.Prime ∧ q≤j) ∧
  ∀ U ⊆ W,U.card=7 → U.prod id < V.prod id

private theorem bertrand_chain (r k : ℕ) (hr : 0 < r) :
    ∃ s : Finset ℕ, s.card=k ∧ ∀ p∈s,p.Prime ∧ r<p ∧ p≤2^k*r := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,hp⟩ := ih
    obtain ⟨q,hq,hgt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*r) (Nat.mul_pos (by positivity) hr).ne'
    have hn : q∉s := fun h => hgt.not_ge (hp q h).2.2
    refine ⟨insert q s,by simp [hn,hs],?_⟩
    have ha : r ≤ 2^k*r := Nat.le_mul_of_pos_left _ (by positivity)
    intro p hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact ⟨hq,ha.trans_lt hgt,by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hle⟩
    · exact ⟨(hp p hm).1,(hp p hm).2.1,(hp p hm).2.2.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))⟩

theorem large_window (j : ℕ) (h : 2^170 ≤ j) : Window j := by
  let r := j.sqrt
  let b := j/16
  have hr : 2^85 ≤ r := Nat.le_sqrt'.mpr ((by decide : (2^85)^2 ≤ 2^170).trans h)
  have h16 : 16*b ≤ j := Nat.mul_div_le j 16
  have hjb : j ≤ 32*b := by dsimp [b]; omega
  have hrsq : r^2 ≤ 32*b := (Nat.sqrt_le' j).trans hjb
  have hrlarge : 32*512 ≤ r := (by decide : 32*512≤2^85).trans hr
  have hrsmall : 512*r ≤ b := by
    have hh := Nat.mul_le_mul_right r hrlarge
    nlinarith only [hh,hrsq]
  have hprod : (512*r)^7 < b^4 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=32^4)
    have hh : 32^4*512^7 < r := (by decide : 32^4*512^7<2^85).trans_le hr
    calc
      _ = (32^4*512^7)*r^7 := by ring
      _ < r*r^7 := Nat.mul_lt_mul_of_pos_right hh (pow_pos (by omega) _)
      _ = (r^2)^4 := by ring
      _ ≤ (32*b)^4 := Nat.pow_le_pow_left hrsq 4
      _ = _ := by ring
  obtain ⟨W,hw,hW⟩ := bertrand_chain (r+1) 8 (Nat.succ_pos _)
  obtain ⟨V,hv,hV⟩ := bertrand_chain b 4 (by omega)
  have hw' (p : ℕ) (hp : p∈W) : p≤512*r := by
    have := (hW p hp).2.2
    norm_num at this
    omega
  have hv' (q : ℕ) (hq : q∈V) : b<q := (hV q hq).2.1
  refine ⟨W,V,hw,hv,Finset.disjoint_left.mpr (fun p hp hq => (hv' p hq).not_ge ((hw' p hp).trans hrsmall)),?_,?_,?_⟩
  · intro p hp
    have hlt := (hW p hp).2.1
    exact ⟨(hW p hp).1,(hw' p hp).trans (hrsmall.trans (by omega)),
      (Nat.lt_succ_sqrt' j).trans_le (Nat.pow_le_pow_left hlt.le 2)⟩
  · intro q hq
    exact ⟨(hV q hq).1,(hV q hq).2.2.trans h16⟩
  · intro U hU hc
    calc
      _ ≤ (512*r)^U.card := Finset.prod_le_pow_card U id _ (fun p hp => hw' p (hU hp))
      _ < b^V.card := by rwa [hc,hv]
      _ ≤ _ := Finset.pow_card_le_prod V id b (fun q hq => (hv' q hq).le)

end OMA.R_oeis_a095849_R1

/-! ## Excluding the intersection
The extra factor in an lcm block can spoil at most one of the eight prime choices. Thus an exchange is available at every index admitting a window.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

theorem window_excludes (j s : ℕ) (hs : 0 < s) (hsj : s≤j) (hw : Window j) :
    ¬ A002182 (Nat.lcmUpto j*s) := by
  classical
  obtain ⟨W,V,hW,hV,hdis,hp,hq,hcost⟩ := hw
  let D := W.filter (fun p => p∣s)
  have hcD : D.card≤1 := Finset.card_le_one.mpr (by
    intro p hp' q hq'
    obtain ⟨hpW,hps⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hqW,hqs⟩ := Finset.mem_filter.mp hq'
    by_contra hne
    have hd := ((Nat.coprime_primes (hp p hpW).1 (hp q hqW).1).mpr hne).mul_dvd_of_dvd_of_dvd hps hqs
    have ha := (Nat.le_of_dvd hs hd).trans hsj
    have hb := (hp p hpW).2.2
    have hc := (hp q hqW).2.2
    rcases le_total p q with h|h
    · nlinarith only [hb,ha,Nat.mul_le_mul_left p h]
    · nlinarith only [hc,ha,Nat.mul_le_mul_right q h])
  have hcard : 7 ≤ (W \ D).card := by
    rw [Finset.card_sdiff_of_subset (show D ⊆ W from Finset.filter_subset ..),hW]
    omega
  obtain ⟨U,hUD,hU⟩ := Finset.exists_subset_card_eq hcard
  have hu : U⊆W := hUD.trans Finset.sdiff_subset
  have hfac : ∀ p ∈ Nat.primesLE j, p∈(Nat.lcmUpto j*s).primeFactors := by
    intro p h
    rw [Nat.primeFactors_mul (Nat.lcmUpto_ne_zero _) hs.ne',Nat.primeFactors_lcmUpto]
    exact Finset.mem_union_left _ h
  apply trade (Nat.mul_pos (Nat.lcmUpto_pos _) hs) U V
    (fun p h => hfac p (Nat.mem_primesLE.mpr ⟨(hp p (hu h)).2.1,(hp p (hu h)).1⟩))
    (fun q h => hfac q (Nat.mem_primesLE.mpr ⟨(hq q h).2,(hq q h).1⟩))
    (hdis.mono_left hu) _ hU hV (hcost U hu hU)
  intro p hU
  obtain ⟨hW',hD⟩ := Finset.mem_sdiff.mp (hUD hU)
  have hp' := hp p hW'
  have hps : ¬p∣s := fun hh => hD (Finset.mem_filter.mpr ⟨hW',hh⟩)
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hs.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hps, Nat.add_zero,Nat.factorization_lcmUpto _ hp'.1]
  exact (Nat.log_eq_iff (Or.inl (by decide : (1:ℕ)≠0))).mpr ⟨by simpa using hp'.2.1,hp'.2.2⟩

theorem bounded_deep_highly {n : ℕ} (hn : 0 < n) (hh : A002182 n) (hd : A095848 n) :
    ∃ j s : ℕ, j < 2^170 ∧ 0<s ∧ s≤j ∧ n=Nat.lcmUpto j*s ∧ n<Nat.lcmUpto (j+1) := by
  obtain ⟨j,s,hs,hsj,rfl,hnext⟩ := deep_block hn hd
  exact ⟨j,s,lt_of_not_ge fun h => window_excludes j s hs hsj (large_window j h) hh,
    hs,hsj,rfl,hnext⟩

end OMA.R_oeis_a095849_R1

/-! ## Primality certificates
Trial division up to the square root handles small primes. For larger candidates a chain of modular squarings reaches minus one, forcing every prime divisor into a congruence class above the square root.
-/

namespace OMA.R_oeis_a095849_R1

private theorem proth_check {n a k e : ℕ} (hn : 2 < n) (hodd : n%2=1)
    (hg : n < (2^(e+1))^2)
    (hp : (a:ZMod n)^(k*2^e) = -1) : n.Prime := by
  by_contra hnot
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  have hd : q∣n := Nat.minFac_dvd n
  have hq2 : 2 < q := by
    have hh := hq.two_le
    by_contra! h
    have h2 : q=2 := by omega
    rw [h2] at hd
    have he := Nat.mod_eq_zero_of_dvd hd
    omega
  have hne : (-1:ZMod q) ≠ 1 := by
    intro he
    have hz : ((2:ℕ):ZMod q)=0 := by linear_combination -he
    have hh := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega
  let x : ZMod q := (a:ZMod q)^k
  have hx : x^(2^e) = -1 := by
    have he := congrArg (ZMod.castHom hd (ZMod q)) hp
    simpa only [map_pow,map_natCast,map_neg,map_one,x,pow_mul] using he
  have hx' : x^(2^(e+1))=1 := by rw [pow_succ, pow_mul,hx]; norm_num
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx')
  have hi' : i=e+1 := by
    by_contra! h
    have hdiv : orderOf x ∣ 2^e := ho ▸ pow_dvd_pow 2 (show i≤e by omega)
    exact hne (hx ▸ (orderOf_dvd_iff_pow_eq_one.mp hdiv))
  subst i
  have hx0 : x≠0 := by
    intro h
    rw [h,zero_pow (by positivity : 2^e≠0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  have ho' := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at ho'
  have hs := Nat.le_of_dvd (by omega : 0<q-1) ho'
  have hsq := Nat.minFac_sq_le_self (by omega : 0<n) hnot
  change q^2 ≤ n at hsq
  exact (Nat.pow_le_pow_left (by omega : 2^(e+1)≤q) 2).not_gt (hsq.trans_lt hg)

private structure Pcert where
  p : ℕ
  a : ℕ
  e : ℕ

private def sqResidue : ℕ → ℕ → ℕ → ℕ
  | 0,x,p => x%p
  | i+1,x,p => sqResidue i ((x*x)%p) p

private theorem sqResidue_cast (i x p : ℕ) :
    (sqResidue i x p : ZMod p) = (x:ZMod p)^(2^i) := by
  induction i generalizing x with
  | zero => simp [sqResidue]
  | succ i ih =>
    rw [sqResidue,ih,ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul,pow_succ,Nat.mul_comm 2]

private def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (k+1 < 2 || p%(k+1) != 0) && noDiv p k

private theorem noDiv_sound (p k : ℕ) (h : noDiv p k=true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ k → ¬ m ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [noDiv,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    intro m hm hmk hd
    rcases eq_or_lt_of_le hmk with rfl|hlt
    · have hne := h.1.resolve_left (by omega)
      exact hne (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 m hm (by omega) hd

private def Pcert.check (c : Pcert) : Bool :=
  if c.a=0 then decide (2≤c.p) && noDiv c.p c.p.sqrt else
  decide (2<c.p ∧ c.p%2=1 ∧ c.p<(2^(c.e+1))^2 ∧ 
    sqResidue c.e c.a c.p = c.p-1)

theorem Pcert.sound (c : Pcert) (hc : c.check=true) : c.p.Prime := by
  unfold check at hc
  split at hc
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact Nat.prime_def_le_sqrt.mpr ⟨hc.1,noDiv_sound _ _ hc.2⟩
  obtain ⟨h1,h2,h3,h5⟩ := of_decide_eq_true hc
  apply proth_check (a:=c.a) (k:=1) h1 h2 h3
  rw [one_mul]
  have he := sqResidue_cast c.e c.a c.p
  rw [h5,Nat.cast_sub (by omega : 1≤c.p),ZMod.natCast_self,Nat.cast_one,zero_sub] at he
  exact he.symm

end OMA.R_oeis_a095849_R1

/-! ## The finite cover down to index 1021
Each row validates an entire interval of indices. It checks all seven-element choices from its eight small primes, and the intervals cover the gap to the Bertrand bound.
-/

namespace OMA.R_oeis_a095849_R1

private structure Patch where
  lo : ℕ
  hi : ℕ
  w : List Pcert
  v : List Pcert

private def ps (l : List Pcert) := (l.map Pcert.p).toFinset

private def Patch.ok (r : Patch) : Bool :=
  r.w.all Pcert.check && r.v.all Pcert.check &&
  decide ((ps r.w).card=8 ∧ (ps r.v).card=4 ∧ Disjoint (ps r.w) (ps r.v) ∧
    (∀ p∈ps r.w,p≤r.lo ∧ r.hi<p^2) ∧ (∀ q∈ps r.v,q≤r.lo) ∧
    (∀ U∈(ps r.w).powersetCard 7,U.prod id < (ps r.v).prod id))

private theorem prime_at {l : List Pcert} (h : l.all Pcert.check=true) {p : ℕ} (hp : p∈ps l) : p.Prime := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact c.sound (List.all_eq_true.mp h _ hc)

private theorem patch_window (r : Patch) (h : r.ok=true) (j : ℕ) (hl : r.lo≤j) (hh : j≤r.hi) : Window j := by
  simp only [Patch.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hw,hv⟩,hc,hc',hd,hs,ht,hu⟩ := h
  exact ⟨ps r.w,ps r.v,hc,hc',hd,
    fun p hp => ⟨prime_at hw hp,(hs p hp).1.trans hl,hh.trans_lt (hs p hp).2⟩,
    fun q hq => ⟨prime_at hv hq,(ht q hq).trans hl⟩,
    fun U hU hc => hu U (Finset.mem_powersetCard.mpr ⟨hU,hc⟩)⟩

private def coveredUp : List Patch → ℕ → Bool
  | [], j => decide (2^170 ≤ j)
  | r::rs, j => decide (r.lo≤j ∧ j≤r.hi) && r.ok && coveredUp rs (r.hi+1)

private theorem cover_sound (l : List Patch) (a j : ℕ) (hc : coveredUp l a=true)
    (ha : a≤j) (hb : j<2^170) : Window j := by
  induction l generalizing a with
  | nil => simp only [coveredUp,decide_eq_true_eq] at hc; omega
  | cons r rs ih =>
    simp only [coveredUp,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : j≤r.hi
    · exact patch_window r hc.1.2 j (hc.1.1.1.trans ha) h
    · exact ih (r.hi+1) hc.2 (by omega)

private def block0 : List Patch := [
  ⟨1021,1368,[⟨37,0,0⟩,⟨41,0,0⟩,⟨43,0,0⟩,⟨47,0,0⟩,⟨53,0,0⟩,⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩],[⟨1009,0,0⟩,⟨1013,0,0⟩,⟨1019,0,0⟩,⟨1021,0,0⟩]⟩,
  ⟨1369,1680,[⟨41,0,0⟩,⟨43,0,0⟩,⟨47,0,0⟩,⟨53,0,0⟩,⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩],[⟨1321,0,0⟩,⟨1327,0,0⟩,⟨1361,0,0⟩,⟨1367,0,0⟩]⟩,
  ⟨1681,1848,[⟨43,0,0⟩,⟨47,0,0⟩,⟨53,0,0⟩,⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩,⟨73,0,0⟩],[⟨1657,0,0⟩,⟨1663,0,0⟩,⟨1667,0,0⟩,⟨1669,0,0⟩]⟩,
  ⟨1849,2208,[⟨47,0,0⟩,⟨53,0,0⟩,⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩,⟨73,0,0⟩,⟨79,0,0⟩],[⟨1811,0,0⟩,⟨1823,0,0⟩,⟨1831,0,0⟩,⟨1847,0,0⟩]⟩,
  ⟨2209,2808,[⟨53,0,0⟩,⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩,⟨73,0,0⟩,⟨79,0,0⟩,⟨83,0,0⟩],[⟨2161,0,0⟩,⟨2179,0,0⟩,⟨2203,0,0⟩,⟨2207,0,0⟩]⟩,
  ⟨2809,3480,[⟨59,0,0⟩,⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩,⟨73,0,0⟩,⟨79,0,0⟩,⟨83,0,0⟩,⟨89,0,0⟩],[⟨2791,0,0⟩,⟨2797,0,0⟩,⟨2801,0,0⟩,⟨2803,0,0⟩]⟩,
  ⟨3481,3720,[⟨61,0,0⟩,⟨67,0,0⟩,⟨71,0,0⟩,⟨73,0,0⟩,⟨79,0,0⟩,⟨83,0,0⟩,⟨89,0,0⟩,⟨97,0,0⟩],[⟨3461,0,0⟩,⟨3463,0,0⟩,⟨3467,0,0⟩,⟨3469,0,0⟩]⟩,
  ⟨3721,7920,[⟨89,0,0⟩,⟨97,0,0⟩,⟨101,0,0⟩,⟨103,0,0⟩,⟨107,0,0⟩,⟨109,0,0⟩,⟨113,0,0⟩,⟨127,0,0⟩],[⟨3697,0,0⟩,⟨3701,0,0⟩,⟨3709,0,0⟩,⟨3719,0,0⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked0 : block0.all Patch.ok = true := by decide +kernel

private def block1 : List Patch := [
  ⟨7921,16128,[⟨127,0,0⟩,⟨131,0,0⟩,⟨137,0,0⟩,⟨139,0,0⟩,⟨149,0,0⟩,⟨151,0,0⟩,⟨157,0,0⟩,⟨163,0,0⟩],[⟨7883,0,0⟩,⟨7901,0,0⟩,⟨7907,0,0⟩,⟨7919,0,0⟩]⟩,
  ⟨16129,32760,[⟨181,0,0⟩,⟨191,0,0⟩,⟨193,0,0⟩,⟨197,0,0⟩,⟨199,0,0⟩,⟨211,0,0⟩,⟨223,0,0⟩,⟨227,0,0⟩],[⟨16097,0,0⟩,⟨16103,0,0⟩,⟨16111,0,0⟩,⟨16127,0,0⟩]⟩,
  ⟨32761,66048,[⟨257,0,0⟩,⟨263,0,0⟩,⟨269,0,0⟩,⟨271,0,0⟩,⟨277,0,0⟩,⟨281,0,0⟩,⟨283,0,0⟩,⟨293,0,0⟩],[⟨32713,0,0⟩,⟨32717,0,0⟩,⟨32719,0,0⟩,⟨32749,0,0⟩]⟩,
  ⟨66049,271440,[⟨521,0,0⟩,⟨523,0,0⟩,⟨541,0,0⟩,⟨547,0,0⟩,⟨557,0,0⟩,⟨563,0,0⟩,⟨569,0,0⟩,⟨571,0,0⟩],[⟨66029,0,0⟩,⟨66037,0,0⟩,⟨66041,0,0⟩,⟨66047,0,0⟩]⟩,
  ⟨271441,1100400,[⟨1049,0,0⟩,⟨1051,0,0⟩,⟨1061,0,0⟩,⟨1063,0,0⟩,⟨1069,0,0⟩,⟨1087,0,0⟩,⟨1091,0,0⟩,⟨1093,0,0⟩],[⟨271367,0,0⟩,⟨271393,0,0⟩,⟨271409,0,0⟩,⟨271429,0,0⟩]⟩,
  ⟨1100401,4405800,[⟨2099,0,0⟩,⟨2111,0,0⟩,⟨2113,0,0⟩,⟨2129,0,0⟩,⟨2131,0,0⟩,⟨2137,0,0⟩,⟨2141,0,0⟩,⟨2143,0,0⟩],[⟨1100357,0,0⟩,⟨1100377,0,0⟩,⟨1100381,0,0⟩,⟨1100387,0,0⟩]⟩,
  ⟨4405801,17648400,[⟨4201,0,0⟩,⟨4211,0,0⟩,⟨4217,0,0⟩,⟨4219,0,0⟩,⟨4229,0,0⟩,⟨4231,0,0⟩,⟨4241,0,0⟩,⟨4243,0,0⟩],[⟨4405741,0,0⟩,⟨4405747,0,0⟩,⟨4405759,0,0⟩,⟨4405789,0,0⟩]⟩,
  ⟨17648401,70879560,[⟨8419,0,0⟩,⟨8423,0,0⟩,⟨8429,0,0⟩,⟨8431,0,0⟩,⟨8443,0,0⟩,⟨8447,0,0⟩,⟨8461,0,0⟩,⟨8467,0,0⟩],[⟨17648369,0,0⟩,⟨17648377,0,0⟩,⟨17648381,0,0⟩,⟨17648387,0,0⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked1 : block1.all Patch.ok = true := by decide +kernel

private def block2 : List Patch := [
  ⟨70879561,283686648,[⟨16843,0,0⟩,⟨16871,0,0⟩,⟨16879,0,0⟩,⟨16883,0,0⟩,⟨16889,0,0⟩,⟨16901,0,0⟩,⟨16903,0,0⟩,⟨16921,0,0⟩],[⟨70879469,0,0⟩,⟨70879483,0,0⟩,⟨70879489,0,0⟩,⟨70879493,0,0⟩]⟩,
  ⟨283686649,1135892208,[⟨33703,0,0⟩,⟨33713,0,0⟩,⟨33721,0,0⟩,⟨33739,0,0⟩,⟨33749,0,0⟩,⟨33751,0,0⟩,⟨33757,0,0⟩,⟨33767,0,0⟩],[⟨283686499,0,0⟩,⟨283686517,0,0⟩,⟨283686527,0,0⟩,⟨283686607,0,0⟩]⟩,
  ⟨1135892209,4543973280,[⟨67409,0,0⟩,⟨67411,0,0⟩,⟨67421,0,0⟩,⟨67427,0,0⟩,⟨67429,0,0⟩,⟨67433,0,0⟩,⟨67447,0,0⟩,⟨67453,0,0⟩],[⟨1133510657,1013219744,19⟩,⟨1134493697,445111443,15⟩,⟨1134886913,270721095,15⟩,⟨1135476737,727429030,16⟩]⟩,
  ⟨4543973281,18181016568,[⟨134837,0,0⟩,⟨134839,0,0⟩,⟨134851,0,0⟩,⟨134857,0,0⟩,⟨134867,0,0⟩,⟨134873,0,0⟩,⟨134887,0,0⟩,⟨134909,0,0⟩],[⟨4536401921,4259677261,17⟩,⟨4536926209,2010729401,17⟩,⟨4538499073,3714257146,17⟩,⟨4538761217,363990239,18⟩]⟩,
  ⟨18181016569,72728920488,[⟨269683,0,0⟩,⟨269701,0,0⟩,⟨269713,0,0⟩,⟨269719,0,0⟩,⟨269723,0,0⟩,⟨269741,0,0⟩,⟨269749,0,0⟩,⟨269761,0,0⟩],[⟨18158714881,9077750629,18⟩,⟨18161336321,11432761579,22⟩,⟨18165006337,16487969572,18⟩,⟨18165792769,13549917265,17⟩]⟩,
  ⟨72728920489,290940493320,[⟨539389,0,0⟩,⟨539401,0,0⟩,⟨539447,0,0⟩,⟨539449,0,0⟩,⟨539479,0,0⟩,⟨539501,0,0⟩,⟨539503,0,0⟩,⟨539507,0,0⟩],[⟨72698822657,37037274132,19⟩,⟨72712978433,45421265140,18⟩,⟨72719794177,30407449114,19⟩,⟨72723988481,29652428939,19⟩]⟩,
  ⟨290940493321,1163781391368,[⟨1078787,0,0⟩,⟨1078789,0,0⟩,⟨1078807,0,0⟩,⟨1078813,0,0⟩,⟨1078817,0,0⟩,⟨1078841,0,0⟩,⟨1078849,0,0⟩,⟨1078853,0,0⟩],[⟨290916925441,194217273940,25⟩,⟨290924265473,145589132429,19⟩,⟨290930556929,114556920659,19⟩,⟨290938945537,219503385221,19⟩]⟩,
  ⟨1163781391369,4655181662568,[⟨2157587,0,0⟩,⟨2157641,0,0⟩,⟨2157667,0,0⟩,⟨2157671,0,0⟩,⟨2157677,0,0⟩,⟨2157679,0,0⟩,⟨2157709,0,0⟩,⟨2157721,0,0⟩],[⟨1163699159041,976454315237,20⟩,⟨1163705450497,513554088856,21⟩,⟨1163728519169,1053080103998,20⟩,⟨1163772559361,307903735581,21⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked2 : block2.all Patch.ok = true := by decide +kernel

private def block3 : List Patch := [
  ⟨4655181662569,18620804323488,[⟨4315183,0,0⟩,⟨4315187,0,0⟩,⟨4315219,0,0⟩,⟨4315243,0,0⟩,⟨4315277,0,0⟩,⟨4315279,0,0⟩,⟨4315301,0,0⟩,⟨4315303,0,0⟩],[⟨4654859550721,2989407747306,21⟩,⟨4654901493761,3681097227912,21⟩,⟨4655035711489,3814080906541,21⟩,⟨4655161540609,1670924087671,21⟩]⟩,
  ⟨18620804323489,74483579769768,[⟨8630387,0,0⟩,⟨8630417,0,0⟩,⟨8630443,0,0⟩,⟨8630449,0,0⟩,⟨8630477,0,0⟩,⟨8630483,0,0⟩,⟨8630491,0,0⟩,⟨8630519,0,0⟩],[⟨18620084125697,3726118033332,22⟩,⟨18620209954817,3727879459048,23⟩,⟨18620444835841,10542673922640,23⟩,⟨18620797157377,5435030961229,24⟩]⟩,
  ⟨74483579769769,297934560729960,[⟨17260781,0,0⟩,⟨17260783,0,0⟩,⟨17260807,0,0⟩,⟨17260813,0,0⟩,⟨17260849,0,0⟩,⟨17260871,0,0⟩,⟨17260883,0,0⟩,⟨17260897,0,0⟩],[⟨74482551095297,18982072671858,24⟩,⟨74483138297857,40911125560922,23⟩,⟨74483155075073,45774937580151,24⟩,⟨74483406733313,48438812118496,23⟩]⟩,
  ⟨297934560729961,1191740107084920,[⟨34521589,0,0⟩,⟨34521593,0,0⟩,⟨34521649,0,0⟩,⟨34521653,0,0⟩,⟨34521659,0,0⟩,⟨34521673,0,0⟩,⟨34521701,0,0⟩,⟨34521737,0,0⟩],[⟨297932452528129,2353457986503,24⟩,⟨297933861814273,172824973342396,24⟩,⟨297934130249729,60201756992336,24⟩,⟨297934163804161,72171073529856,25⟩]⟩,
  ⟨1191740107084921,4766961947289720,[⟨69043189,0,0⟩,⟨69043199,0,0⟩,⟨69043211,0,0⟩,⟨69043223,0,0⟩,⟨69043267,0,0⟩,⟨69043279,0,0⟩,⟨69043291,0,0⟩,⟨69043319,0,0⟩],[⟨1191736520998913,70284539476154,26⟩,⟨1191736655216641,203444477533871,27⟩,⟨1191738869809153,70082956260895,25⟩,⟨1191739138244609,1116284994227615,25⟩]⟩,
  ⟨4766961947289721,19067855798169648,[⟨138086407,0,0⟩,⟨138086413,0,0⟩,⟨138086419,0,0⟩,⟨138086441,0,0⟩,⟨138086449,0,0⟩,⟨138086477,0,0⟩,⟨138086489,0,0⟩,⟨138086521,0,0⟩],[⟨4766952258011137,4355358911293811,27⟩,⟨4766957492502529,473283480260552,26⟩,⟨4766957895155713,3992548118099428,28⟩,⟨4766959371550721,1667011908669819,26⟩]⟩,
  ⟨19067855798169649,76271428163789328,[⟨276172823,0,0⟩,⟨276172849,0,0⟩,⟨276172873,0,0⟩,⟨276172901,0,0⟩,⟨276172907,0,0⟩,⟨276172909,0,0⟩,⟨276172913,0,0⟩,⟨276172931,0,0⟩],[⟨19067827554091009,8431964235303600,27⟩,⟨19067837486202881,17867853716225053,28⟩,⟨19067843660218369,14060980387419937,27⟩,⟨19067854129201153,5234503298855300,29⟩]⟩,
  ⟨76271428163789329,305656056009719808,[⟨552861697,0,0⟩,⟨552927233,0,0⟩,⟨553254913,0,0⟩,⟨554106881,0,0⟩,⟨554631169,0,0⟩,⟨555220993,0,0⟩,⟨555810817,0,0⟩,⟨556072961,0,0⟩],[⟨76271383767678977,46203211162608796,28⟩,⟨76271386988904449,32346516209950200,28⟩,⟨76271399873806337,9161997530006992,28⟩,⟨76271417590546433,15226012452142236,29⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked3 : block3.all Patch.ok = true := by decide +kernel

private def block4 : List Patch := [
  ⟨305656056009719809,1226105000766210048,[⟨1107296257,244800362,24⟩,⟨1108738049,461395284,16⟩,⟨1108934657,1008170496,15⟩,⟨1109065729,278293613,15⟩,⟨1110048769,538793748,16⟩,⟨1111031809,364857577,15⟩,⟨1111883777,1059370533,16⟩,⟨1112473601,98303796,15⟩],[⟨305655972225875969,120450621750793722,29⟩,⟨305655993700712449,294392388897288426,29⟩,⟨305656016249290753,278777649327535055,31⟩,⟨305656038797869057,137851788299844577,29⟩]⟩,
  ⟨1226105000766210049,4905581151634587648,[⟨2214854657,1638059108,17⟩,⟨2217738241,1524376451,19⟩,⟨2218524673,1733888721,17⟩,⟨2218917889,1310656866,16⟩,⟨2220883969,1525934149,20⟩,⟨2222325761,225890065,16⟩,⟨2224029697,1944997458,19⟩,⟨2225471489,1218055671,16⟩],[⟨1226104770918350849,838796739215171452,31⟩,⟨1226104899767369729,484269585929584298,31⟩,⟨1226104931979624449,423454963902845077,30⟩,⟨1226104966339362817,74906081753671318,30⟩]⟩,
  ⟨4905581151634587649,19626969759429427200,[⟨4430233601,1651428604,19⟩,⟨4430626817,654924039,16⟩,⟨4432723969,4424642298,16⟩,⟨4434296833,1279100560,16⟩,⟨4436918273,52134382,16⟩,⟨4440588289,2468052704,16⟩,⟨4442816513,3730740183,19⟩,⟨4443734017,2676061920,16⟩],[⟨4905580885211873281,2201858272261294438,31⟩,⟨4905580992586055681,161947158037190871,33⟩,⟨4905581001175990273,415161689088618478,32⟩,⟨4905581005470957569,234302083896840006,31⟩]⟩,
  ⟨19626969759429427201,78610111886036828160,[⟨8866234369,1959893509,18⟩,⟨8867020801,4774900223,17⟩,⟨8869642241,7511456061,17⟩,⟨8873574401,6752040419,18⟩,⟨8879865857,4295300587,18⟩,⟨8881438721,7196701287,20⟩,⟨8881963009,2964146803,18⟩,⟨8882225153,3179204160,17⟩],[⟨19626969243762819073,16096022407136710379,32⟩,⟨19626969475691053057,13602729344002465917,37⟩,⟨19626969656079679489,7674442906680494652,32⟩,⟨19626969733389090817,3926016914664629776,33⟩]⟩,
  ⟨78610111886036828161,314449744497971036160,[⟨17732730881,9307181263,17⟩,⟨17737449473,6299590932,17⟩,⟨17741381633,9635850130,18⟩,⟨17742954497,10634638851,19⟩,⟨17746886657,372737471,17⟩,⟨17752915969,16499195103,18⟩,⟨17759469569,8584585667,17⟩,⟨17762353153,7970539897,18⟩],[⟨78610110390835609601,56566924949316329643,34⟩,⟨78610111318548545537,10668012730449065537,37⟩,⟨78610111455987499009,31052090097068972201,36⟩,⟨78610111713685536769,33436253658351483724,33⟩]⟩,
  ⟨314449744497971036161,1257873355484527853568,[⟨35466510337,17484904944,18⟩,⟨35469131777,20311162537,20⟩,⟨35480666113,16009044299,19⟩,⟨35481714689,18585906433,20⟩,⟨35491676161,20670957667,18⟩,⟨35492724737,13452306255,18⟩,⟨35499016193,4361053671,18⟩,⟨35500589057,32972018368,25⟩],[⟨314449739858300633089,193091280179869448658,36⟩,⟨314449740476775923713,90091518705831046781,35⟩,⟨314449741060891475969,292181032516612945289,34⟩,⟨314449741782445981697,140144635904025463348,36⟩]⟩,
  ⟨1257873355484527853569,5032088468693113110528,[⟨70937214977,55344158166,19⟩,⟨70949797889,16049698347,19⟩,⟨70952943617,30713142218,20⟩,⟨70955040769,52686340512,21⟩,⟨70964477953,37720466858,19⟩,⟨70966050817,51967477361,18⟩,⟨70967099393,63157158392,18⟩,⟨70970769409,51912994425,19⟩],[⟨1257873350946828845057,58636664608605328075,35⟩,⟨1257873352802254716929,704153512022349998911,36⟩,⟨1257873353008413147137,686307290412398496588,35⟩,⟨1257873354382802681857,310295337145236617774,35⟩]⟩,
  ⟨5032088468693113110529,20128651407832740003840,[⟨141875478529,119139537568,19⟩,⟨141879672833,63114972848,19⟩,⟨141889110017,64823159253,21⟩,⟨141903790081,109191500219,20⟩,⟨141942587393,39692396866,19⟩,⟨141950976001,66484816296,19⟩,⟨141969850369,98689671519,19⟩,⟨141999210497,109455405172,19⟩],[⟨5032088450959052636161,1484580795818755187679,39⟩,⟨5032088451783686356993,3761889416845695435909,37⟩,⟨5032088454944782286849,4392683786105858925574,36⟩,⟨5032088466077337518081,1667009435757126009275,37⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked4 : block4.all Patch.ok = true := by decide +kernel

private def block5 : List Patch := [
  ⟨20128651407832740003841,80524127014431938838528,[⟨283767734273,61991159008,20⟩,⟨283774025729,263981045047,21⟩,⟨283799191553,92312568323,21⟩,⟨283820163073,149809207826,23⟩,⟨283857911809,139596947101,21⟩,⟨283861057537,1501692561,19⟩,⟨283884126209,207833382660,19⟩,⟨283889369089,173714804452,20⟩],[⟨20128651379786320445441,15345822238275830814150,37⟩,⟨20128651388857291374593,3568360989618941092589,44⟩,⟨20128651390231680909313,1298654417054796146399,37⟩,⟨20128651405349965791233,16087919369878138253346,39⟩]⟩,
  ⟨80524127014431938838529,322115551668354542469120,[⟨567552245761,441385803389,21⟩,⟨567589994497,274153696866,23⟩,⟨567613063169,545663248376,20⟩,⟨567678074881,480384449701,21⟩,⟨567694852097,209884961238,21⟩,⟨567709532161,8586114997,20⟩,⟨567740989441,10835886965,27⟩,⟨567785029633,149796653796,20⟩],[⟨80524126930301519659009,75980289450440971134218,42⟩,⟨80524126942945903378433,77703287074774736184923,38⟩,⟨80524126961087845236737,58324975414650906004628,41⟩,⟨80524127007817089417217,27904596606885836640388,38⟩]⟩,
  ⟨322115551668354542469121,1288486011647645146152960,[⟨1135114977281,88404642045,20⟩,⟨1135117074433,1034323699910,21⟩,⟨1135152726017,968429215264,20⟩,⟨1135154823169,54086697971,22⟩,⟨1135215640577,561503315899,20⟩,⟨1135228223489,795081685916,20⟩,⟨1135274360833,784991901660,20⟩,⟨1135305818113,672007255482,22⟩],[⟨322115551571561926361089,135243738452384743843554,39⟩,⟨322115551588054600777729,320195995299012936911379,42⟩,⟨322115551604547275194369,232270272633742143744463,39⟩,⟨322115551621039949611009,3253121442340354444178,40⟩]⟩,
  ⟨1288486011647645146152961,5154020223144149781577728,[⟨2270246731777,1189174198923,21⟩,⟨2270351589377,469629596728,22⟩,⟨2270427086849,1768810868806,28⟩,⟨2270439669761,226666273421,21⟩,⟨2270477418497,1814213502780,23⟩,⟨2270502584321,241219432813,22⟩,⟨2270510972929,57297713196,23⟩,⟨2270536138753,474778689307,22⟩],[⟨1288486011522229613887489,942646101736512910076317,41⟩,⟨1288486011588200311554049,1118842957508586031261769,43⟩,⟨1288486011592598358065153,451263926997705686974098,41⟩,⟨1288486011614588590620673,575237282424027543916435,42⟩]⟩,
  ⟨5154020223144149781577729,20616309423719590687408128,[⟨4540518629377,4392619402691,25⟩,⟨4540535406593,2146820776996,23⟩,⟨4540543795201,3575611029906,22⟩,⟨4540636069889,2627856306816,23⟩,⟨4540808036353,2100655056727,21⟩,⟨4540858368001,4355431364459,21⟩,⟨4540900311041,3881270387746,21⟩,⟨4541038723073,4287495955819,23⟩],[⟨5154020222167641009160193,5041427706168518895787399,41⟩,⟨5154020222479902311448577,5110323141918579891444380,42⟩,⟨5154020222866930404425729,3918817279331537528182141,42⟩,⟨5154020223051648357892097,1590604615103061134878401,45⟩]⟩,
  ⟨20616309423719590687408129,82471027268369244852584448,[⟨9081356025857,1018583678948,23⟩,⟨9081414746113,6793704436811,22⟩,⟨9081565741057,4217900894574,22⟩,⟨9081733513217,8082372338852,22⟩,⟨9081943228417,1972647659098,24⟩,⟨9082060668929,2718270898419,23⟩,⟨9082085834753,9072603108696,22⟩,⟨9082211663873,4600690279989,24⟩],[⟨20616309421854534022463489,13408501877688482705017765,42⟩,⟨20616309422021659789885441,11762694134568892788280261,48⟩,⟨20616309422197581650329601,11699871749586212211753735,44⟩,⟨20616309422382299603795969,9898272096121976420159539,42⟩]⟩,
  ⟨82471027268369244852584449,329886242115091384196136960,[⟨18162770771969,5195297355027,22⟩,⟨18162879823873,5495719684530,28⟩,⟨18163282477057,12241069526276,26⟩,⟨18163349585921,3100117481726,25⟩,⟨18163357974529,1368186757563,22⟩,⟨18163785793537,7881937298336,24⟩,⟨18163903234049,17291740647474,23⟩,⟨18163911622657,8980791326754,22⟩],[⟨82471027264058588745695233,75824229071992990401258403,45⟩,⟨82471027267541841582489601,63912155759401768333179864,44⟩,⟨82471027268245529024266241,82330533853581735923499595,44⟩,⟨82471027268333489954488321,68026124721998039882307079,43⟩]⟩,
  ⟨329886242115091384196136961,1319547406227245984026460160,[⟨36325575098369,13358606085721,23⟩,⟨36325960974337,32484791834857,25⟩,⟨36326028083201,17790413377057,27⟩,⟨36326078414849,15769887715810,23⟩,⟨36326162300929,21965112825492,26⟩,⟨36326229409793,35799285065180,25⟩,⟨36326413959169,17162845170467,23⟩,⟨36326715949057,24538318639943,23⟩],[⟨329886242111290330841088001,232483545733431316362993138,44⟩,⟨329886242111606990189887489,65152511741011982382891044,48⟩,⟨329886242112029202654953473,14111313911199327345643621,46⟩,⟨329886242114034711864016897,161259924752013845999724768,44⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked5 : block5.all Patch.ok = true := by decide +kernel

private def block6 : List Patch := [
  ⟨1319547406227245984026460161,5278250569286735449206816768,[⟨72651569627137,71076507002456,23⟩,⟨72652072943617,7057063039438,23⟩,⟨72652190384129,66869527420506,26⟩,⟨72652223938561,39790330994675,24⟩,⟨72652274270209,66123330584582,23⟩,⟨72652593037313,9959036443382,29⟩,⟨72652643368961,44483230651119,23⟩,⟨72652827918337,42056080293964,24⟩],[⟨1319547406215281015110238209,233896744095158980794267230,45⟩,⟨1319547406219292033528365057,239580265882362249517139648,47⟩,⟨1319547406220206827202674689,801803913242283202600639613,45⟩,⟨1319547406226891857899552769,663126247820163719999892987,50⟩]⟩,
  ⟨5278250569286735449206816769,21113119290852112633952206848,[⟨145303541907457,134508549531280,24⟩,⟨145303642570753,38062760774178,25⟩,⟨145304212996097,127677882254779,24⟩,⟨145304414322689,75742524418851,24⟩,⟨145304649203713,1719784887442,28⟩,⟨145304951193601,57308829060201,24⟩,⟨145305051856897,704829903249,26⟩,⟨145306729578497,13973745265345,25⟩],[⟨5278250569271671972301897729,499130883806960781859228421,49⟩,⟨5278250569280116221603217409,4440786685869945355976675162,48⟩,⟨5278250569280960646533349377,102617146916315470487138978,47⟩,⟨5278250569282368021416902657,2183367223869146377636182678,48⟩]⟩,
  ⟨21113119290852112633952206849,84452516168034903264463945728,[⟨290607150923777,156987641468658,29⟩,⟨290607251587073,98355645585372,24⟩,⟨290608358883329,35152982598877,26⟩,⟨290609097080833,15566590396060,25⟩,⟨290609768169473,224073207934107,25⟩,⟨290610204377089,190206016021776,24⟩,⟨290610707693569,114083137112512,25⟩,⟨290611009683457,201186045554001,24⟩],[⟨21113119290828178128824696833,2562640135123279250308964765,51⟩,⟨21113119290836059428172595201,4953849512870422607825315280,49⟩,⟨21113119290848725802124574721,361983768912050915005233172,47⟩,⟨21113119290851822026868391937,20957735271686852847604571960,49⟩]⟩,
  ⟨84452516168034903264463945729,337812716992289164680537047040,[⟨581216583548929,87497383377051,26⟩,⟨581216650657793,340647134485263,25⟩,⟨581220610080769,160289754831936,26⟩,⟨581224301068289,44616044338786,25⟩,⟨581225106374657,525102693246048,25⟩,⟨581228059164673,47496410219614,25⟩,⟨581229132906497,260069096709279,25⟩,⟨581233360764929,541526373124433,27⟩],[⟨84452516167938620558080475137,68878542185446135898699517655,49⟩,⟨84452516167989286053888393217,54551425364211213920067256156,52⟩,⟨84452516168000545052956819457,75122424415059828229242443938,50⟩,⟨84452516168009552252211560449,63516834784326666959817552542,50⟩]⟩,
  ⟨337812716992289164680537047041,1351254144373051855384608768000,[⟨1162434576384001,80770321056242,25⟩,⟨1162435180363777,717579880339537,26⟩,⟨1162436186996737,744463904401885,25⟩,⟨1162437193629697,1021517351771021,31⟩,⟨1162438468698113,770310077503488,25⟩,⟨1162439877984257,457081058428010,28⟩,⟨1162440213528577,760956095926034,25⟩,⟨1162440884617217,211132637675802,25⟩],[⟨337812716992241840351189401601,73010329043950230423739812446,49⟩,⟨337812716992250847550444142593,311168908789970916270667003922,49⟩,⟨337812716992258728849792040961,276686141272236682507675387040,50⟩,⟨337812716992277869148208365569,259278146156378474586326861890,49⟩]⟩,
  ⟨1351254144373051855384608768001,5405033427592736685837829275648,[⟨2324872776646657,2074526578322173,28⟩,⟨2324873984606209,410530126037541,26⟩,⟨2324876400525313,1262307982424077,26⟩,⟨2324877071613953,731491627885995,28⟩,⟨2324877474267137,1346338500511033,26⟩,⟨2324879219097601,1454366174810344,28⟩,⟨2324881500798977,19888948521064,26⟩,⟨2324882440323073,378501046239768,28⟩],[⟨1351254144372319947375821979649,1269691769421813115540021245710,51⟩,⟨1351254144372432537366506242049,1160839464713907099579675258094,54⟩,⟨1351254144372689242545266360321,822983808065892173355883059719,51⟩,⟨1351254144372824350534087475201,309344969074994507079882475176,51⟩]⟩,
  ⟨5405033427592736685837829275649,21620136206684145265979802255360,[⟨4649745821728769,3615426416995611,27⟩,⟨4649747566559233,988939202881149,26⟩,⟨4649751861526529,2545130835686394,26⟩,⟨4649753203703809,2892529503423515,26⟩,⟨4649761122549761,1711584985749451,28⟩,⟨4649762330509313,4194117049562292,26⟩,⟨4649762733162497,1072876356307699,29⟩,⟨4649764343775233,2290364098326221,28⟩],[⟨5405033427592191604136991522817,5296809781188924679005632989474,54⟩,⟨5405033427592313201326930526209,4287363008986509019191519318244,51⟩,⟨5405033427592344726524322119681,1445431412900833684838780489865,52⟩,⟨5405033427592560899306435903489,4188555745323193342311339127235,52⟩]⟩,
  ⟨21620136206684145265979802255361,86480729554017920409962576609280,[⟨9299501575569409,5619987178931331,27⟩,⟨9299502649311233,5028931986857366,27⟩,⟨9299510433939457,4530432050092937,31⟩,⟨9299510702374913,3006443686945411,27⟩,⟨9299518487003137,1592951745115293,28⟩,⟨9299519560744961,2924726239582043,28⟩,⟨9299522513534977,4504719673472517,27⟩,⟨9299528419115009,6923218626697598,27⟩],[⟨21620136206683901779307535532033,6605447325297477192391869692231,53⟩,⟨21620136206684009865698592423937,7161398217102066651462518348804,53⟩,⟨21620136206684027880097101905921,20250368975740844682810276568950,54⟩,⟨21620136206684144973687413538817,16962559331747082731725135948338,52⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked6 : block6.all Patch.ok = true := by decide +kernel

private def block7 : List Patch := [
  ⟨86480729554017920409962576609281,345923038039247429248631722475520,[⟨18599006372364289,13512804462705139,28⟩,⟨18599025162846209,16751464996613368,31⟩,⟨18599027310329857,15141690142688646,30⟩,⟨18599029189378049,7525178496067746,27⟩,⟨18599036974006273,12481227212662554,29⟩,⟨18599042074279937,1116572631866994,27⟩,⟨18599046637682689,11777168460614304,33⟩,⟨18599047711424513,8443220126049487,29⟩],[⟨86480729554017217263816065155073,56371652338385882955874894268685,54⟩,⟨86480729554017415422199669456897,18010272071430969597379816902766,53⟩,⟨86480729554017595566184764276737,50303314751345908484145084304557,53⟩,⟨86480729554017703652575821168641,65273898502537545851983305319997,53⟩]⟩,
  ⟨345923038039247429248631722475521,1383692391803372341092694779494400,[⟨37198015965954049,13883697212413897,32⟩,⟨37198023482146817,21432183344818879,29⟩,⟨37198028850855937,10794198367062757,31⟩,⟨37198030461468673,6064416775772335,28⟩,⟨37198046030725121,27089818377049446,31⟩,⟨37198058915627009,6763469694768022,35⟩,⟨37198070189916161,10710620195374877,28⟩,⟨37198086296043521,10104208533039060,28⟩],[⟨345923038039241123039937678016513,30760833276952179586685514510531,55⟩,⟨345923038039243500940540929638401,5783669834266016299493593321696,56⟩,⟨345923038039244113430090252025857,81109009636519673222078156775115,54⟩,⟨345923038039245518553173991620609,222091421899443648122183166283216,56⟩]⟩,
  ⟨1383692391803372341092694779494401,5534770206270555861756739948904448,[⟨74396036226875393,52062021500627849,31⟩,⟨74396042669326337,17776147909695021,30⟩,⟨74396045890551809,53195660448287518,29⟩,⟨74396065754775553,67479558855324280,28⟩,⟨74396066828517377,21079607185429998,28⟩,⟨74396076492193793,33813964054435448,28⟩,⟨74396081324032001,10127512757051889,30⟩,⟨74396114073157633,62685296345151452,28⟩],[⟨1383692391803363908015754447945729,893426521234022624861506693277391,57⟩,⟨1383692391803364916822070978936833,504577195455505774198849029953562,56⟩,⟨1383692391803366213858763661639681,980445646575543746506047573972619,57⟩,⟨1383692391803367078549892116774913,1364238681434734289906570565129842,58⟩]⟩,
  ⟨5534770206270555861756739948904449,22139084978953471097170705155883008,[⟨148792086412394497,130025042480537909,29⟩,⟨148792102518521857,118921449726897516,31⟩,⟨148792161574322177,1088333931177709,29⟩,⟨148792183049158657,135439508198798321,29⟩,⟨148792192712835073,147851995250777785,32⟩,⟨148792200229027841,105494218976000808,29⟩,⟨148792203450253313,110474363378324637,30⟩,⟨148792213113929729,115284350582950339,29⟩],[⟨5534770206270541013215483757854721,1571571574017308284359647934524525,57⟩,⟨5534770206270549660126768309207041,4798801309570547895567037741289292,57⟩,⟨5534770206270553695352034433171457,1091727291941238659211799156935479,57⟩,⟨5534770206270554127697598660739073,1908327320756741042577017364022571,56⟩]⟩,
  ⟨22139084978953471097170705155883009,88556388484163566475990279481458688,[⟨297584254429167617,97809005097551246,30⟩,⟨297584292010131457,284640666962942539,29⟩,⟨297584296305098753,110312656025370283,29⟩,⟨297584341402255361,164397402736660004,29⟩,⟨297584343549739009,88218142516453107,29⟩,⟨297584441260244993,168793425341232285,31⟩,⟨297584457366372353,10826063460477173,29⟩,⟨297584467030048769,223081919325034610,31⟩],[⟨22139084978953452064612082469830657,5591561940732298211353205184629349,57⟩,⟨22139084978953460711523367021182977,11457231235696167836839630800549850,57⟩,⟨22139084978953466764361266207129601,2533099061259273468399074860763611,58⟩,⟨22139084978953468205513146965688321,22070354431458950701884160566581910,57⟩]⟩,
  ⟨88556388484163566475990279481458689,354225566717800785783955174591561728,[⟨595168519595753473,371451073706601137,30⟩,⟨595168556102975489,393431029146772043,32⟩,⟨595168607642583041,172419157121387627,32⟩,⟨595168652739739649,354318509639574960,30⟩,⟨595168674214576129,305546000719731928,30⟩,⟨595168717164249089,94647522266712171,30⟩,⟨595168751523987457,274102605697001174,30⟩,⟨595168848160751617,427912553256906485,32⟩],[⟨88556388484163493823227732695187457,74262854515596547385195714943303666,58⟩,⟨88556388484163521493343843259514881,61645456811928341023464468574872950,58⟩,⟨88556388484163552622224467644383233,62442522418243140821433469008119793,58⟩,⟨88556388484163562998518009106006017,17062669311407950857577443050680907,58⟩]⟩,
  ⟨354225566717800785783955174591561729,1416902307770872672262992677191024640,[⟨1190337056371376129,199293643472394773,31⟩,⟨1190337101468532737,91136051681685515,30⟩,⟨1190337122943369217,220949275924242614,30⟩,⟨1190337127238336513,333667155175942306,30⟩,⟨1190337193810329601,323258596073963926,31⟩,⟨1190337268972257281,935621487083728063,30⟩,⟨1190337309774446593,52993730292321046,32⟩,⟨1190337333396766721,369414136173824585,30⟩],[⟨354225566717800570150218278526517249,183810876840881482751949296815946718,60⟩,⟨354225566717800616267078462800396289,338093684131833618471224954495116856,60⟩,⟨354225566717800637019665545723641857,229810198964353959532971969281012188,61⟩,⟨354225566717800711959563345168695297,306676912697000983932138404251191607,59⟩]⟩,
  ⟨1416902307770872672262992677191024641,5667609885478226800248573471951421440,[⟨2380674250181705729,1204787449112078426,32⟩,⟨2380674271656542209,978155226390017018,31⟩,⟨2380674400505561089,38138828732538248,31⟩,⟨2380674443455234049,2234020304913537046,31⟩,⟨2380674623843860481,710473363673657744,31⟩,⟨2380674993211047937,1442677061650993582,31⟩,⟨2380675083405361153,484326948654093594,36⟩,⟨2380675087700328449,1634604519133467712,31⟩],[⟨1416902307770872423157116578583019521,197176206614774409080061469324219058,60⟩,⟨1416902307770872573036912177473126401,989412981795668945174093084227689365,61⟩,⟨1416902307770872586871970232755290113,636620120032402746361859090913368149,62⟩,⟨1416902307770872662964789536807190529,281382625853993290806796561271424150,60⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked7 : block7.all Patch.ok = true := by decide +kernel

private def block8 : List Patch := [
  ⟨5667609885478226800248573471951421441,22670439950909630914535930714168229888,[⟨4761348543313084417,1399806665815340714,32⟩,⟨4761348547608051713,2479356400489425734,31⟩,⟨4761348697931907073,2340061139748642991,32⟩,⟨4761348839665827841,3551795378042181435,31⟩,⟨4761348955629944833,572225862129851998,32⟩,⟨4761348959924912129,1707257303090361867,31⟩,⟨4761349011464519681,1653226418306680940,31⟩,⟨4761349204738048001,3141693205513111818,36⟩],[⟨5667609885478226560291238031791226881,587676631812646139761703884060677801,61⟩,⟨5667609885478226698641818584612864001,2241085361554529692031365659800642170,61⟩,⟨5667609885478226763205422842596294657,2350759594787333271462706238229592346,61⟩,⟨5667609885478226777040480897878458369,2366969926197936118365660600521314763,63⟩]⟩,
  ⟨22670439950909630914535930714168229889,90681760130835904388437226786849292288,[⟨9522697103806038017,8180454669602032673,35⟩,⟨9522697490353094657,8146247899952561434,32⟩,⟨9522697833950478337,6533266627130689008,32⟩,⟨9522697859720282113,4948357014411830081,37⟩,⟨9522697928439758849,5161059221647623115,35⟩,⟨9522698014339104769,3053642627449655645,33⟩,⟨9522698186137796609,3943302209526431206,33⟩,⟨9522698572684853249,4320177344099916326,32⟩],[⟨22670439950909629816655333278678515713,13571631099021110292653563644824202647,63⟩,⟨22670439950909629955005913831500152833,5984236925594300857154263271628365599,62⟩,⟨22670439950909630508408236042786701313,21577399131745995232900460469148789996,62⟩,⟨22670439950909630766662653074720423937,20666923294527045250868514537249447228,62⟩]⟩,
  ⟨90681760130835904388437226786849292289,362727045104106966600720718238884823040,[⟨19045394327871160321,6496264743274076435,33⟩,⟨19045394396590637057,7218204157396849148,33⟩,⟨19045394508259786753,9614237009118145960,32⟩,⟨19045394714418216961,5905035226702124833,32⟩,⟨19045394757367889921,5235398078864657612,36⟩,⟨19045395015065927681,1507688308681682161,33⟩,⟨19045395023655862273,5331275125394257075,32⟩,⟨19045395049425666049,11746368038004703282,33⟩],[⟨90681760130835899591685117488463347713,31595111035278859911042326445958695411,63⟩,⟨90681760130835900477128833026521825281,21530527107111171211562272450093935498,63⟩,⟨90681760130835901805294406333609541633,45756981248897837944404794615391956371,63⟩,⟨90681760130835902432483704839734296577,74763421432667180098479187627916147401,63⟩]⟩,
  ⟨362727045104106966600720718238884823041,1450908213136166361846355983987722158080,[⟨38090789085239050241,33642779480130653289,33⟩,⟨38090789342937088001,9521018090245376562,34⟩,⟨38090789394476695553,15755663842895611161,33⟩,⟨38090789909872771073,5053039526450510483,33⟩,⟨38090790322189631489,5935496714139992283,33⟩,⟨38090790871945445377,635251265856603546,33⟩,⟨38090791404521390081,27218297433214151116,34⟩,⟨38090791662219427841,29967864819845645019,33⟩],[⟨362727045104106958446062537150939791361,184349426993392868276274124041180389372,66⟩,⟨362727045104106959368399740836417372161,303967761631545539180172552143272712868,64⟩,⟨362727045104106962983961579283489488897,313782981068820996425530753923122182285,64⟩,⟨362727045104106965308251332570892992513,348844948795691360849165441591506379586,65⟩]⟩,
  ⟨1450908213136166361846355983987722158081,5803632873485298221314267783094712926208,[⟨76181578307917053953,52922122680665500415,34⟩,⟨76181578565615091713,58277600961862021121,33⟩,⟨76181578806133260289,15437035297717537080,33⟩,⟨76181578823313129473,62376830803552727226,35⟩,⟨76181579063831298049,29908851013203154099,34⟩,⟨76181579630766981121,72441922597557348035,33⟩,⟨76181579785385803777,70821284502058694417,35⟩,⟨76181580146163056641,29591581826214372530,33⟩],[⟨1450908213136166350849701914181189500929,773954002481145781519054589218538450921,69⟩,⟨1450908213136166356826446994063084224513,401084696341882413445840261649016113868,65⟩,⟨1450908213136166358375973496254686560257,664803033542303929633585113199394097274,66⟩,⟨1450908213136166359040056282908230418433,1196191806793939811025474264098354654464,65⟩]⟩,
  ⟨5803632873485298221314267783094712926209,23214531535822458489783156620277609136128,[⟨152363156753273061377,44388309574013261137,35⟩,⟨152363159983088467969,113000697209584379140,37⟩,⟨152363161288758525953,98762687806444712415,35⟩,⟨152363161632355909633,22266464583610146366,37⟩,⟨152363162731867537409,49093305775894062573,37⟩,⟨152363164999610269697,110186266498749317713,35⟩,⟨152363165824243990529,65498576460220722917,35⟩,⟨152363168401224368129,46570372741142607677,34⟩],[⟨5803632873485298175118831418499837984769,2850483888355058362502801002948277463580,70⟩,⟨5803632873485298177332440707344984178689,2830645361248295985405454668285838266813,66⟩,⟨5803632873485298180431493711728188850177,5274328269921283488706951696130954933177,68⟩,⟨5803632873485298200796699169103533834241,2287268495447215908034470469652380031005,67⟩]⟩,
  ⟨23214531535822458489783156620277609136129,92858126603983756390852573338511658188800,[⟨304726314262460366849,289496505112324870099,35⟩,⟨304726314984014872577,101761881964377251627,34⟩,⟨304726315224533041153,155090370714981968392,35⟩,⟨304726316152245977089,219803377524439224057,34⟩,⟨304726316461483622401,41533587443658387359,35⟩,⟨304726316633282314241,219442351387829746154,34⟩,⟨304726317045599174657,75590359861164184162,34⟩,⟨304726317354836819969,131265161655659621944,36⟩],[⟨23214531535822458391194177882046572003329,7590515819706686073593766406269908717767,67⟩,⟨23214531535822458396211692270095570042881,17073521001030109471349225221177622070731,69⟩,⟨23214531535822458415986601917112209375233,7879495789367950489310670446958472322176,67⟩,⟨23214531535822458442549913383253963702273,16324550461620252282320737235330418188733,67⟩]⟩,
  ⟨92858126603983756390852573338511658188801,371432506834747682956373953724088349360128,[⟨609452628868518117377,462334463159504852231,35⟩,⟨609452632991686721537,558604529583279087435,35⟩,⟨609452635877904744449,9539498151960283268,35⟩,⟨609452636702538465281,212050021946349221143,35⟩,⟨609452637046135848961,356105334260699065526,36⟩,⟨609452641169304453121,146603608171221686217,36⟩,⟨609452645979667824641,237440763029804850804,38⟩,⟨609452647766374219777,182569936030581232578,36⟩],[⟨92858126603983756346561230743442519228417,41739847449595549984459763506409463273937,69⟩,⟨92858126603983756351283597226312164442113,5930638387531977127681127754541238448969,69⟩,⟨92858126603983756368992471537073333993473,77264418527031139284536012440559917749938,70⟩,⟨92858126603983756376666317071736507465729,69403072724283519932818439283958576253877,68⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked8 : block8.all Patch.ok = true := by decide +kernel

private def block9 : List Patch := [
  ⟨371432506834747682956373953724088349360129,1485730028679191236164462987919701709946880,[⟨1218905258286792048641,701729727011861558433,36⟩,⟨1218905261104290594817,724629820293389537377,35⟩,⟨1218905262409960652801,518757551513341314159,36⟩,⟨1218905262959716466689,805060066487887545845,36⟩,⟨1218905265502337105921,499779795453888716443,35⟩,⟨1218905265845934489601,615016955561980721509,37⟩,⟨1218905269007030419457,721977209657912043521,36⟩,⟨1218905269350627803137,361297804386147609703,35⟩],[⟨371432506834747682698966666770673060282369,16266049271280672873074025016941799557090,69⟩,⟨371432506834747682720217315943586463744001,346607326860714444918823845290109797828881,69⟩,⟨371432506834747682858346535567523586244609,296067795222894214218990310807784781046296,70⟩,⟨371432506834747682919737299844828974022657,73680920829771576634594845297803637040028,70⟩]⟩,
  ⟨1485730028679191236164462987919701709946881,5942920143531075829417782264451049013116928,[⟨2437810522483459096577,810671777528961516705,36⟩,⟨2437810524545043398657,580336097519042150419,41⟩,⟨2437810525507116072961,840800517107507932616,36⟩,⟨2437810526744066654209,491705636342419091152,40⟩,⟨2437810530317479444481,1200839796337803233445,37⟩,⟨2437810530454918397953,542343828034006037830,36⟩,⟨2437810533753453281281,1641332863644137602062,36⟩,⟨2437810535265281769473,324286784615219720762,37⟩],[⟨1485730028679191235666176696701815378411521,1089099269972239568540203946366692726843402,71⟩,⟨1485730028679191235687427345874728781873153,1240847499056567602383497771303719252724838,70⟩,⟨1485730028679191235829098340360818138284033,877874642401509101291624754885627794156599,70⟩,⟨1485730028679191235859793722499470832173057,1292883580146867246393162294610920922356022,73⟩]⟩,
  ⟨5942920143531075829417782264451049013116929,23771680579485105349534107585241803317575680,[⟨4875621045516674007041,2730942109270785807344,37⟩,⟨4875621047578258309121,4425538849771959243403,36⟩,⟨4875621048402892029953,683598463498672281047,36⟩,⟨4875621048952647843841,4707535509236446480144,36⟩,⟨4875621057061546098689,3478422235372224028630,37⟩,⟨4875621058298496679937,2097823668804564644939,36⟩,⟨4875621061322153656321,4266938617158246276115,36⟩,⟨4875621076440438538241,3320659544654325915997,36⟩],[⟨5942920143531075828586492508903894182526977,641354678147408306283269470432214604927731,71⟩,⟨5942920143531075828591214875386763827740673,3265826669758946675537806829941074637128107,72⟩,⟨5942920143531075829157898853331121253384193,3625817833393817245122020965532126975412493,72⟩,⟨5942920143531075829181510685745469479452673,882674784232951730995927995527420450580906,71⟩]⟩,
  ⟨23771680579485105349534107585241803317575681,95086722419795660036717579926022541476364288,[⟨9751242096256028246017,2649813321254544278075,37⟩,⟨9751242099004807315457,4467344483287971648389,37⟩,⟨9751242105326999175169,4792545425699476346519,38⟩,⟨9751242108900411965441,5390710089208669914016,37⟩,⟨9751242111374313127937,7509999183565838346815,41⟩,⟨9751242116322115452929,9005192376235836154664,38⟩,⟨9751242122094551498753,7123238531835036739739,37⟩,⟨9751242122644307312641,4603944446863072744974,37⟩],[⟨23771680579485105348872669768514758930071553,3534347397972750175672820897940310735083831,72⟩,⟨23771680579485105349250459087144330547167233,5518543136928154317936932764244111075829647,72⟩,⟨23771680579485105349420464280527637774860289,7990538431396885209861632814886440466276212,72⟩,⟨23771680579485105349467687945356334226997249,10124073604678728728976271260531267903985701,73⟩]⟩,
  ⟨95086722419795660036717579926022541476364289,380346890204541239762769430051107001356779520,[⟨19502484205981073932289,4843839578679117778620,37⟩,⟨19502484208180097187841,741838701172638555605,37⟩,⟨19502484215601800675329,6151051562267481152856,38⟩,⟨19502484225497405325313,3142090965357331196484,38⟩,⟨19502484239791056486401,5083278547595459471302,38⟩,⟨19502484245288614625281,18872995321768465349664,38⟩,⟨19502484246388126253057,6647474126706022778919,38⟩,⟨19502484260956655321089,10281710904036987098807,37⟩],[⟨95086722419795660033297973574163884866011137,22035259812534758160631417958984351114932378,77⟩,⟨95086722419795660034431341530052599717298177,14239037842726239629611266817591180972115591,75⟩,⟨95086722419795660034998025507996957142941697,40098705665476857584272521247942747168220233,74⟩,⟨95086722419795660036414735452857850707050497,57720462551350536065286724376581046090730975,73⟩]⟩,
  ⟨380346890204541239762769430051107001356779521,1521387560989710624295787265340775636548976640,[⟨39004968414161171120129,35601916406597310060716,38⟩,⟨39004968417459706003457,36538707404532897732807,38⟩,⟨39004968437800671117313,34329130880874933395487,39⟩,⟨39004968455942612975617,8294596099554933015630,38⟩,⟨39004968479032357158913,20133706323044198193439,38⟩,⟨39004968481781136228353,23962819919152803162897,39⟩,⟨39004968483430403670017,25971881665141967573705,38⟩,⟨39004968510368438550529,11882142529858561332310,39⟩],[⟨380346890204541239755627985892459092807516161,77164272984215813738840020329477535736756028,75⟩,⟨380346890204541239758234732191003136965476353,214861888488525026037918886985154470664292030,74⟩,⟨380346890204541239758461405782180879935733761,99228612941538981304681209632782346646706373,74⟩,⟨380346890204541239760577025966506480991469569,113843121158579483801027184468306142276119547,74⟩]⟩,
  ⟨1521387560989710624295787265340775636548976641,6085550249791395117067702072919304912639098880,[⟨78009936865705737584641,29078583213140602091810,39⟩,⟨78009936888245725954049,27008280000354735290732,38⟩,⟨78009936890444749209601,69277427814895436742643,38⟩,⟨78009936901989621301249,35955474551803735888211,40⟩,⟨78009936906387667812353,31322258470919044445494,40⟩,⟨78009936911885225951233,71338630195227409987190,39⟩,⟨78009936921231074787329,60693975926585098822719,38⟩,⟨78009936938273505017857,37530736193144726087004,39⟩],[⟨1521387560989710624288682374077437282128756737,675396687262598572352172944137909023112435407,75⟩,⟨1521387560989710624290646878534311054537654273,1159270402284066751916966458275188118102762138,75⟩,⟨1521387560989710624294500329584332685032030209,888210030678102565850710599298195754315570273,77⟩,⟨1521387560989710624295482581812769571236478977,345587676113218841244089565392238309397677507,75⟩]⟩,
  ⟨6085550249791395117067702072919304912639098881,24342201006713589743456145768381785876472004608,[⟨156019873755600730980353,52315905214818830119151,42⟩,⟨156019873767695358885889,134361841876606566451551,39⟩,⟨156019873869949940269057,19763852827270832214055,43⟩,⟨156019873913930405380097,58157850562212275230431,42⟩,⟨156019873923826010030081,119081107935095181744236,39⟩,⟨156019874019483521646593,105019876142239711859621,42⟩,⟨156019874072260079779841,84963258758388245778312,42⟩,⟨156019874090951777452033,85651084264003474995548,39⟩],[⟨6085550249791395117036718444645400457208922113,3999119212605766006522120256059958175025220240,78⟩,⟨6085550249791395117046087619747413833312894977,2934566724564752855620307399295586657604266855,77⟩,⟨6085550249791395117051678901663131493245911041,795161504243733804147186177383692229571279869,76⟩,⟨6085550249791395117055305679121975380770029569,3958601051664407809709453073640041128079403665,76⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked9 : block9.all Patch.ok = true := by decide +kernel

private def block10 : List Patch := [
  ⟨24342201006713589743456145768381785876472004609,97368804081062789234631664983200962239874990080,[⟨312039747598062880555009,37935044390388210666449,39⟩,⟨312039747602460927066113,101975855803803828415541,39⟩,⟨312039747612356531716097,239618634657271101717602,41⟩,⟨312039747684924299149313,239995531201589337410844,40⟩,⟨312039747691521368915969,234985402168711914638585,41⟩,⟨312039747723407206121473,161241778509412393232339,39⟩,⟨312039747756392554954753,34907129951779414254221,39⟩,⟨312039747773984740999169,31951977302129119282328,39⟩],[⟨24342201006713589743404756612755556592378707969,10262326324756373614602148959663993175408317678,77⟩,⟨24342201006713589743412916862037955339307974657,16188129853052842285385998951600771190789168620,78⟩,⟨24342201006713589743426517277508619917523419137,17536167262864022131578659674026463644959038497,77⟩,⟨24342201006713589743438606535704766209270480897,23384190031811591077564835880664567776987853539,77⟩]⟩,
  ⟨97368804081062789234631664983200962239874990081,389475216414827268278254084895683166887150092288,[⟨624079495268693528543233,35936005639125718984058,46⟩,⟨624079495332465202954241,145776619479476979467667,40⟩,⟨624079495605144086642689,228425744828206159875508,40⟩,⟨624079495682109900587009,289394271412606682971796,42⟩,⟨624079495737085481975809,204324605696331526877946,40⟩,⟨624079495761274737786881,469917043476521284910637,45⟩,⟨624079495767871807553537,584093692027943173176416,40⟩,⟨624079495855832737775617,274492300136239197163975,40⟩],[⟨97368804081062789234520424191211027544628264961,12976379523919774941659322858450815760673427116,78⟩,⟨97368804081062789234557900891619081049044156417,64123737077759651588850768278889885444401347522,78⟩,⟨97368804081062789234592959740387905295110635521,74940738126327633239337515538530598408065170788,78⟩,⟨97368804081062789234610489164772317418143875073,31861745300112435523052395780753959039761665044,83⟩]⟩,
  ⟨389475216414827268278254084895683166887150092289,1557900866350981196187927226271497261421363724288,[⟨1248158990814463987286017,163151017077169117220254,41⟩,⟨1248158990880434684952577,452409842053349205320068,42⟩,⟨1248158990906822964019201,935721323461098525086941,43⟩,⟨1248158990972793661685761,771542153241031931906301,41⟩,⟨1248158990983788777963521,434640516280283361791787,40⟩,⟨1248158990985987801219073,1110084047891242799098,42⟩,⟨1248158991051958498885633,348751920570707324210948,41⟩,⟨1248158991069550684930049,448139982283439776563365,41⟩],[⟨389475216414827268277850264438760957984915849217,214107062441176052651543821268354711318065909950,79⟩,⟨389475216414827268278043692569899298652868837377,217700332749747714182510699714033603440327107453,79⟩,⟨389475216414827268278227449294480722287424176129,119805772142179767661627582710702870917507234952,79⟩,⟨389475216414827268278250418885053400241743593473,226529390716976102413367288576354433763455182891,80⟩]⟩,
  ⟨1557900866350981196187927226271497261421363724289,6231603465623503236547823910667933893772682723328,[⟨2496317981672908439683073,2340751045940641988950131,44⟩,⟨2496317981725684997816321,2024839061911147623214564,43⟩,⟨2496317981945587323371521,512175991932303485546309,42⟩,⟨2496317981985169741971457,1578039019740336088012193,41⟩,⟨2496317982042344346615809,978526702832728225231172,43⟩,⟨2496317982143499416371201,1970155810177304548844536,41⟩,⟨2496317982592100160503809,725965187836916186187458,41⟩,⟨2496317982596498207014913,242843675688090484110764,42⟩],[⟨1557900866350981196187349281263379069006229012481,1293188322484738556131066902262975623792860292051,81⟩,⟨1557900866350981196187581395020745077807772598273,354300917929281885716227579279910580344671925829,81⟩,⟨1557900866350981196187755480338769584408930287617,632724542026250892987746545939500115307390382623,81⟩,⟨1557900866350981196187762733893687272183978524673,897020852738599319579207898195700933731604312806,80⟩]⟩,
  ⟨6231603465623503236547823910667933893772682723329,24926413863987146418440415050158583051439581429760,[⟨4992635963495350460743681,4779874929853082552120282,42⟩,⟨4992635963592107483987969,6264044709286466853455,44⟩,⟨4992635963706456693276673,2101197706288812179641052,42⟩,⟨4992635963772427390943233,3327067067497002852472988,41⟩,⟨4992635963948349251387393,3253516610285116252293263,41⟩,⟨4992635963957145344409601,1499247914929333769901744,41⟩,⟨4992635963996727763009537,241075717787006564086758,43⟩,⟨4992635964207833995542529,4036545915193876106776875,43⟩],[⟨6231603465623503236546107079071396233044419411969,4517460418387650578705946816515326235815379133988,82⟩,⟨6231603465623503236546397221268103744046348894209,2272009652619005571872635372763939278376381618054,82⟩,⟨6231603465623503236546527785256622123997217161217,3897546283037927864905496691695411360410675553232,81⟩,⟨6231603465623503236547195112309049399301654970369,3443181492308254795450541942329123018281957662174,81⟩]⟩,
  ⟨24926413863987146418440415050158583051439581429761,99705655457002562242426653607921246470914577530880,[⟨9985271927043477479620609,3947474473701173323912525,45⟩,⟨9985271927201807154020353,6072549259820343324447230,43⟩,⟨9985271927272175898198017,3682924538993155582145201,43⟩,⟨9985271927624019619086337,2710588489811004747437058,43⟩,⟨9985271927879106316730369,1031846453778962904827083,42⟩,⟨9985271928459648456196097,4786598707915799538260758,42⟩,⟨9985271928943433572417537,5509323806954068772384106,46⟩,⟨9985271929471199153750017,6675674852935272910005202,44⟩],[⟨24926413863987146418438625526080183326593492451329,3281685647051025273570464726814583411583844371021,86⟩,⟨24926413863987146418438635197486740243626890100737,998701064873550125349370540339560776712424630321,82⟩,⟨24926413863987146418439350881571952104098316156929,10541993110703960167798524115821079266397685754426,82⟩,⟨24926413863987146418439524966889976610699473846273,20060510033781186035522111002109217426522872689222,82⟩]⟩,
  ⟨99705655457002562242426653607921246470914577530881,398822621832226155244388910922627487329822722490368,[⟨19970543854192508075507713,8584904281978584908005086,44⟩,⟨19970543854210100261552129,9506032969345546336283077,43⟩,⟨19970543855080913470750721,14714224485362850708888020,42⟩,⟨19970543855318407982350337,19655743765196815463146339,44⟩,⟨19970543855687843889283073,13724598731412116062904253,43⟩,⟨19970543856004503238082561,3777992103085606279346210,43⟩,⟨19970543856013299331104769,2833224506626316640781736,42⟩,⟨19970543856057279796215809,4948814148992554602064224,46⟩],[⟨99705655457002562242420192480610485639716783783937,29671228628065934256736165302275081530544723313879,83⟩,⟨99705655457002562242420946850321925168321800437761,8527860149968835224252213376966802943195348134510,84⟩,⟨99705655457002562242421875305351389203527974780929,73006947550818920139668358429544859707627350277360,84⟩,⟨99705655457002562242424041700420138619009048248321,39453618292214754101898744834591635647092426968407,84⟩]⟩,
  ⟨398822621832226155244388910922627487329822722490369,1595290487341552339801661065771281395310811215298560,[⟨39941087708543345825415169,23492133577317233417058249,43⟩,⟨39941087708666491127726081,16668135934807361609464793,45⟩,⟨39941087708983150476525569,31713199707183321402662459,44⟩,⟨39941087709334994197413889,31045880820976687728229095,44⟩,⟨39941087709510916057858049,19180019472094677807754332,45⟩,⟨39941087710021089453146113,2489948567154632917090188,43⟩,⟨39941087710249787871723521,31454998312121058766124697,44⟩,⟨39941087710337748801945601,19075777960171299100416249,43⟩],[⟨398822621832226155244368212857134204161469192339457,122151831720979976299161403557967579820907223143054,85⟩,⟨398822621832226155244377149236792795500328620392449,357059390436470709802601011225073944631612466369945,84⟩,⟨398822621832226155244382023625697481685161035694081,91163162349804204664521234377528045807214096081282,84⟩,⟨398822621832226155244385234532674378140249055297537,167358956625821135319376023030097765426795773126146,85⟩]⟩
]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked10 : block10.all Patch.ok = true := by decide +kernel

private def blocks := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10]

private def links : List Patch → ℕ → Bool
  | [],j => decide (2^170 ≤ j)
  | r::rs,j => decide (r.lo≤j ∧ j≤r.hi) && links rs (r.hi+1)

private theorem stitch (l : List Patch) (j : ℕ) (h : l.all Patch.ok=true) (hq : links l j=true) :
    coveredUp l j=true := by
  induction l generalizing j with
  | nil => exact hq
  | cons r rs ih =>
    simp only [links,Bool.and_eq_true] at hq
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [coveredUp,Bool.and_eq_true]
    exact ⟨⟨hq.1,h.1⟩,ih _ h.2 hq.2⟩

theorem finite_window {j : ℕ} (h : 1021 ≤ j) (hj : j<2^170) : Window j := by
  apply cover_sound blocks.flatten 1021 j _ h hj
  apply stitch
  · simp only [blocks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,
    Bool.and_self]
  · decide +kernel

end OMA.R_oeis_a095849_R1

/-! ## The two remaining finite checks
The first check gives an earlier divisor-count or deep-order witness for every excluded small-block candidate. The second compares the listed terms to earlier integers at negative exponents. Reciprocity supplies positive exponents.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

private def listed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

/-- Finite lcm blocks. For each discarded cofactor there is an earlier integer
whose divisor count is at least as large, or whose least differing divisor wins. -/
def H1 : Prop := ∀ j s : ℕ, j<1021 → 0<s → s≤j →
  let n := Nat.lcmUpto j*s
  n<Nat.lcmUpto (j+1) → n∉listed →
    ∃ m : ℕ, 0 < m ∧ m<n ∧ (n.divisors.card ≤ m.divisors.card ∨
      ∃ d∈m.divisors \ n.divisors, ∀ c∈n.divisors \ m.divisors,d<c)

/-- Each of the 74 listed integers beats its earlier competitors at all negative exponents. -/
def H2 : Prop := ∀ n∈listed, ∀ m : ℕ, 0 < m → m<n →
  ∀ t : ℝ, 0<t → sigmaR (-t) m < sigmaR (-t) n

theorem cutoff {n : ℕ} (hn : 0 < n) (hh : A002182 n) (hd : A095848 n) :
    ∃ j s : ℕ, j < 1021 ∧ 0<s ∧ s≤j ∧ n=Nat.lcmUpto j*s ∧ n<Nat.lcmUpto (j+1) := by
  obtain ⟨j,s,hj,hs,hsj,rfl,hnext⟩ := bounded_deep_highly hn hh hd
  exact ⟨j,s,lt_of_not_ge fun h => window_excludes j s hs hsj (finite_window h hj) hh,
    hs,hsj,rfl,hnext⟩

private theorem at_zero_eq (n : ℕ) : sigmaR 0 n = n.divisors.card := by simp [sigmaR]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095849.main := by
  intro hfinite hnegative n hn
  constructor
  · intro h
    refine ⟨⟨hn,fun m hm hmn => ?_⟩,⟨0,fun k _ => h k⟩⟩
    have hlt := (h 0).2 m hm hmn
    rw [at_zero_eq,at_zero_eq] at hlt
    exact_mod_cast hlt
  · rintro ⟨hh,hd⟩
    obtain ⟨j,s,hj,hs,hsj,he,hnext⟩ := cutoff hn hh hd
    have hlisted : n∈listed := by
      by_contra hnot
      obtain ⟨m,hm,hmn,hbad⟩ := hfinite j s hj hs hsj (he ▸ hnext) (he ▸ hnot)
      rw [← he] at hmn hbad
      rcases hbad with h|⟨d,hmem,hfirst⟩
      · exact (hh.2 m hm hmn).not_ge h
      · exact deep_no_loss hm hmn hmem hfirst hd
    intro k
    refine ⟨hn,fun m hm hmn => ?_⟩
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · simpa using hnegative n hlisted m hm hmn (-k) (neg_pos.mpr hk)
    · rw [at_zero_eq,at_zero_eq]
      exact_mod_cast hh.2 m hm hmn
    · rw [reciprocal_sigma k m,reciprocal_sigma k n]
      have hmpos : (0:ℝ) ≤ sigmaR (-k) m := Finset.sum_nonneg (fun d _ => Real.rpow_nonneg (by positivity) _)
      have hp := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ m) (by exact_mod_cast hmn.le : (m:ℝ)≤n) hk.le
      exact (mul_le_mul_of_nonneg_right hp hmpos).trans_lt
        (mul_lt_mul_of_pos_left (hnegative n hlisted m hm hmn k hk) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

end OMA.R_oeis_a095849_R1




-- Credit: @minimumnz



namespace OMA.LowellFinite

private def listed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

end OMA.LowellFinite

namespace OMA.LowellFinite

private theorem primePowerCount {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  simp [Nat.divisors_prime_pow hp]

/-- Remove at most the indicated number of copies of p. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,0)
  | fuel+1,n =>
    if n%p=0 then
      let (r,e) := strip p fuel (n/p)
      (r,e+1)
    else (n,0)

theorem strip_sound (p f n : ℕ) :
    n = (strip p f n).1 * p^(strip p f n).2 := by
  induction f generalizing n with
  | zero => simp [strip]
  | succ f ih =>
    simp only [strip]
    split_ifs with h
    · rcases he : strip p f (n/p) with ⟨r,e⟩
      simp only
      have hr := ih (n/p)
      rw [he] at hr
      change n/p = r*p^e at hr
      rw [pow_succ,← Nat.mul_assoc,← hr,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    · simp

/-- Return the divisor count of n*p^k from a certified count of n.
Zero denotes failure of the supplied prime/valuation check. -/
def extend (n c p k : ℕ) : ℕ :=
  let (r,e) := strip p 20 n
  if p.Prime ∧ r%p≠0 then c/(e+1)*(e+k+1) else 0

theorem extend_sound {n c p k : ℕ} (hc : 0<c → n.divisors.card=c)
    (h : 0<extend n c p k) : (n*p^k).divisors.card=extend n c p k := by
  rcases he : strip p 20 n with ⟨r,e⟩
  simp only [extend,he] at h ⊢
  split_ifs at h ⊢ with hcheck
  · obtain ⟨hp,hr⟩ := hcheck
    have hco : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd => hr (Nat.mod_eq_zero_of_dvd hd))).symm
    have hn := strip_sound p 20 n
    rw [he] at hn
    change n=r*p^e at hn
    have hc' := hc (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h)
    rw [hn,(hco.pow_right e).card_divisors_mul,primePowerCount hp] at hc'
    rw [hn,Nat.mul_assoc,← pow_add,(hco.pow_right (e+k)).card_divisors_mul,primePowerCount hp,← hc',
      Nat.mul_div_cancel _ (by omega : 0<e+1)]
  · omega

def deepTest (m n d : ℕ) : Bool :=
  decide (0 < m ∧ m<n ∧ m%d=0 ∧ n%d≠0) &&
  (List.range (d+1)).all (fun c => n % c != 0 || m % c == 0)

theorem deepTest_sound {m n d : ℕ} (h : deepTest m n d=true) :
    0 < m ∧ m<n ∧ d∈m.divisors \ n.divisors ∧ ∀ c∈n.divisors \ m.divisors,d<c := by
  simp only [deepTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨hm,hmn,hd,hd'⟩,hall⟩ := h
  refine ⟨hm,hmn,Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd,hm.ne'⟩,
    fun hc => hd' (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc))⟩,?_⟩
  intro c hc
  obtain ⟨hc,hm'⟩ := Finset.mem_sdiff.mp hc
  by_contra! hn
  exact hm' (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero ((hall c (by omega)).resolve_left
    (not_ne_iff.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc)))),hm.ne'⟩)

end OMA.LowellFinite

namespace OMA.LowellFinite

/-- Compute the divisor count of the small multiple b*s by stripping prime
factors from s. Failure or exhaustion of the recursion budget returns zero. -/
def multipleCount (b c : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s=1 then c else 0
  | fuel+1,s =>
    if s=1 then c else
      let p := s.minFac
      let u := s/p
      extend (b*u) (multipleCount b c fuel u) p 1

theorem multipleCount_sound {b c : ℕ} (hb : b.divisors.card=c) (f s : ℕ)
    (h : 0 < multipleCount b c f s) : (b*s).divisors.card=multipleCount b c f s := by
  induction f generalizing s with
  | zero =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · omega
  | succ f ih =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd s)
      have hr := extend_sound (ih (s/s.minFac)) h
      simpa only [pow_one,Nat.mul_assoc,hd] using hr

end OMA.LowellFinite

namespace OMA.LowellFinite

private theorem prime_ratio {n p l k : ℕ} (hn : n≠0) (hp : p.Prime) (hl : p^l ∣ n) :
    (n*p^k).divisors.card*(l+1) ≤ n.divisors.card*(l+k+1) := by
  let e := n.factorization p
  let r := n / p^e
  have he : l ≤ e := (hp.pow_dvd_iff_le_factorization hn).mp hl
  have hz : r*p^e=n := Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
  have hco : r.Coprime p := (Nat.coprime_ordCompl hp hn).symm
  have ha : n.divisors.card=r.divisors.card*(e+1) := by
    conv_lhs => rw [← hz]
    rw [(hco.pow_right e).card_divisors_mul]
    simp [Nat.divisors_prime_pow hp]
  have hb : (n*p^k).divisors.card=r.divisors.card*(e+k+1) := by
    conv_lhs => rw [← hz,Nat.mul_assoc,← pow_add]
    rw [(hco.pow_right (e+k)).card_divisors_mul]
    simp [Nat.divisors_prime_pow hp]
  rw [ha,hb,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.mul_le_mul_right k he]

structure Calculation where
  multiple : ℕ
  threshold : ℕ
  num : ℕ
  den : ℕ

def factorBound : List (ℕ × ℕ × ℕ) → Calculation
  | [] => ⟨1,0,1,1⟩
  | (p,k,l)::xs =>
    let z := factorBound xs
    ⟨z.multiple*p^k,max z.threshold (p^l),z.num*(l+k+1),
      if p.Prime then z.den*(l+1) else 0⟩

theorem factorBound_sound (xs : List (ℕ × ℕ × ℕ)) (j : ℕ) (hh : (factorBound xs).threshold ≤ j)
    (hd : 0 < (factorBound xs).den) :
    0 < (factorBound xs).multiple ∧
    (Nat.lcmUpto j*(factorBound xs).multiple).divisors.card*(factorBound xs).den ≤
      (Nat.lcmUpto j).divisors.card*(factorBound xs).num := by
  induction xs with
  | nil => simp [factorBound]
  | cons x xs ih =>
    obtain ⟨p,k,l⟩ := x
    rcases he : factorBound xs with ⟨s,T,A,B⟩
    simp only [factorBound,he,max_le_iff] at hh hd ⊢
    split_ifs at hd ⊢ with hp
    · obtain ⟨hs,hb⟩ := ih (by simpa [he] using hh.1) (by simpa [he] using Nat.pos_of_mul_pos_right hd)
      simp only [he] at hs hb
      have hpow : p^l ∣ Nat.lcmUpto j := Finset.dvd_lcm (s:=Finset.Icc 1 j) (f:=id)
        (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hh.2⟩)
      have hr := prime_ratio (k:=k) (Nat.mul_pos (Nat.lcmUpto_pos j) hs).ne' hp (dvd_mul_of_dvd_left hpow s)
      refine ⟨Nat.mul_pos hs (pow_pos hp.pos _),?_⟩
      calc
        _ = ((Nat.lcmUpto j*s*p^k).divisors.card*(l+1))*B := by rw [Nat.mul_assoc (Nat.lcmUpto j)]; ring
        _ ≤ ((Nat.lcmUpto j*s).divisors.card*(l+k+1))*B := Nat.mul_le_mul_right _ hr
        _ = ((Nat.lcmUpto j*s).divisors.card*B)*(l+k+1) := by ring
        _ ≤ ((Nat.lcmUpto j).divisors.card*A)*(l+k+1) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    · omega

end OMA.LowellFinite

namespace OMA.LowellFinite

theorem weakenFrac {v c A B M D : ℕ} (h : v*B ≤ c*A) (h' : A*D ≤ M*B) (hp : 0 < B) :
    v*D ≤ c*M := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    v*D*B = v*B*D := by ring
    _ ≤ c*A*D := Nat.mul_le_mul_right _ h
    _ ≤ c*M*B := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c h'

def Uniform (J K A B : ℕ) : Prop :=
  ∀ j s : ℕ, J ≤ j → 0 < s → s ≤ j → s ≤ K →
    (Nat.lcmUpto j*s).divisors.card*B ≤ (Nat.lcmUpto j).divisors.card*A

structure Envelope where
  J : ℕ
  K : ℕ
  num : ℕ
  den : ℕ
  den_pos : 0 < den
  sound : Uniform J K num den

def emptyEnvelope (J : ℕ) : Envelope := ⟨J,0,0,1,by decide,fun _ _ _ _ _ _ => by omega⟩

abbrev FactorRow := List (ℕ × ℕ × ℕ)

def checkRows (J A B : ℕ) : ℕ → List FactorRow → Bool
  | _,[] => true
  | s,fs::rest =>
    let z := factorBound fs
    decide (z.multiple=s ∧ z.threshold ≤ max s J ∧ 0 < z.den ∧ z.num*B ≤ A*z.den) &&
      checkRows J A B (s+1) rest

theorem rows_sound {J A B lo : ℕ} (xs : List FactorRow) (h : checkRows J A B lo xs=true) :
    ∀ j s : ℕ, J ≤ j → s ≤ j → lo ≤ s → s < lo+xs.length →
    (Nat.lcmUpto j*s).divisors.card*B ≤ (Nat.lcmUpto j).divisors.card*A := by
  induction xs generalizing lo with
  | nil => simp only [List.length_nil,Nat.add_zero]; omega
  | cons fs rest ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨he,ht,hp,hr⟩,hrest⟩ := h
    intro j s hj hs hl hu
    rcases eq_or_lt_of_le hl with rfl|hlt
    · have hz := (factorBound_sound fs j (ht.trans (max_le hs hj)) hp).2
      rw [he] at hz
      exact weakenFrac hz hr hp
    · exact ih hrest j s hj hs hlt (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu)

def nextEnvelope (e : Envelope) (K A B : ℕ) (xs : List FactorRow)
    (hk : K=e.K+xs.length := by decide +kernel) (hb : 0 < B := by decide) (hr : e.num*B ≤ A*e.den := by decide +kernel)
    (hx : checkRows e.J A B (e.K+1) xs=true := by decide +kernel) : Envelope :=
  ⟨e.J,K,A,B,hb,by
    intro j s hj hs hsj hsk
    by_cases h : s ≤ e.K
    · exact weakenFrac (e.sound j s hj hs hsj h) hr e.den_pos
    · exact rows_sound xs hx j s hj hsj (by omega) (by omega)⟩

end OMA.LowellFinite

namespace OMA.LowellFinite

structure Value where
  n : ℕ
  count : ℕ
  sound : n.divisors.card=count

def unitValue : Value := ⟨1,1,by simp⟩

def primeValue (p e n c : ℕ) (hp : p.Prime := by decide +kernel) (hn : p^e=n := by decide +kernel) (hc : e+1=c := by decide +kernel) : Value :=
  ⟨n,c,by rw [← hn,← hc]; simp [Nat.divisors_prime_pow hp]⟩

def mulValue (x y : Value) (m c : ℕ) (hm : x.n*y.n=m) (hc : x.count*y.count=c)
    (hcop : Nat.gcd x.n y.n=1) : Value :=
  ⟨m,c,by rw [← hm,← hc,(show x.n.Coprime y.n from hcop).card_divisors_mul,x.sound,y.sound]⟩

def productValue (x y : Value) (hcop : Nat.gcd x.n y.n=1 := by decide +kernel) : Value :=
  ⟨x.n*y.n,x.count*y.count,by rw [(show x.n.Coprime y.n from hcop).card_divisors_mul,x.sound,y.sound]⟩

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def span (test : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (lo+k) && span test lo k

theorem span_sound {test : ℕ → Bool} {lo len : ℕ} (h : span test lo len=true) :
    ∀ s : ℕ, lo ≤ s → s < lo+len → test s=true := by
  induction len with
  | zero => omega
  | succ k ih =>
    obtain ⟨hx,hr⟩ := Bool.and_eq_true_iff.mp h
    intro s hl hu
    rcases eq_or_lt_of_le (show s ≤ lo+k by omega) with rfl|hs
    · exact hx
    · exact ih hr s hl hs

inductive Group where
  | count (width : ℕ) (v : Value)
  | fast (width : ℕ) (v : Value) (env : Envelope)
  | deep (m d : ℕ)
  | known

def Group.width : Group → ℕ
  | .count w _ => w
  | .fast w _ _ => w
  | _ => 1

def width (xs : List Group) := (xs.map Group.width).sum

def good (n : ℕ) : Prop := n∈listed ∨
  ∃ m : ℕ, 0 < m ∧ m < n ∧ (n.divisors.card ≤ m.divisors.card ∨
    ∃ d∈m.divisors \ n.divisors, ∀ c∈n.divisors \ m.divisors,d < c)

def checkGroup (j b c start : ℕ) : Group → Bool
  | .known => listed.contains (b*start)
  | .deep m d => deepTest m (b*start) d
  | .fast w v env =>
    decide (0 < v.n ∧ v.n < b*start ∧ env.J ≤ j ∧
      start+w ≤ env.K+1 ∧ c*env.num ≤ v.count*env.den)
  | .count w v =>
    decide (0 < v.n ∧ v.n < b*start) &&
    span (fun s => let z := multipleCount b c 10 s; decide (0 < z ∧ z ≤ v.count)) start w

theorem group_sound {j b c start s : ℕ} (hb : Nat.lcmUpto j=b) (hsj : s ≤ j)
    (hpos : 0 < s) (hc : b.divisors.card=c) {g : Group}
    (h : checkGroup j b c start g=true) (hs : start ≤ s) (ht : s < start+g.width) : good (b*s) := by
  cases g with
  | known =>
    have he : s=start := by simp only [Group.width] at ht; omega
    exact Or.inl (by simpa [checkGroup,he] using h)
  | deep m d =>
    have he : s=start := by simp only [Group.width] at ht; omega
    subst s
    obtain ⟨hm,hmn,hd,hfirst⟩ := deepTest_sound h
    exact Or.inr ⟨m,hm,hmn,Or.inr ⟨d,hd,hfirst⟩⟩
  | fast w v env =>
    obtain ⟨hm,hlt,hJ,hK,hmul⟩ := of_decide_eq_true h
    change s < start+w at ht
    have he := env.sound j s hJ hpos hsj (by omega)
    rw [hb,hc] at he
    have hz := Nat.le_of_mul_le_mul_right (he.trans hmul) env.den_pos
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl (hz.trans v.sound.ge)⟩
  | count w v =>
    simp only [checkGroup,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hlt⟩,hc'⟩ := h
    have hz := of_decide_eq_true (span_sound hc' s hs ht)
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl
      ((multipleCount_sound hc 10 s hz.1).le.trans (hz.2.trans v.sound.ge))⟩

def checkGroups (j b c : ℕ) : ℕ → List Group → Bool
  | _,[] => true
  | start,g::rest => checkGroup j b c start g && checkGroups j b c (start+g.width) rest

theorem groups_sound {j b c : ℕ} (hb : Nat.lcmUpto j=b) (hc : b.divisors.card=c) (xs : List Group) {start s : ℕ}
    (hsj : s ≤ j) (hpos : 0 < s) (h : checkGroups j b c start xs=true) (hs : start ≤ s) (ht : s < start+width xs) : good (b*s) := by
  induction xs generalizing start with
  | nil => simp [width] at ht; omega
  | cons g xs ih =>
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : s < start+g.width
    · exact group_sound hb hsj hpos hc hg hs he
    · apply ih hr (by omega)
      simp only [width,List.map_cons,List.sum_cons] at ht ⊢
      omega

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def RangeProof (a u b next : ℕ) : Prop := Nat.lcmUpto a=b →
  Nat.lcmUpto u=next ∧ ∀ j : ℕ, a ≤ j → j < u → ∀ s : ℕ, 0 < s → s ≤ j →
    Nat.lcmUpto j*s < Nat.lcmUpto (j+1) → good (Nat.lcmUpto j*s)

theorem combine {a b c x y z : ℕ} (hp : RangeProof a b x y) (hq : RangeProof b c y z) :
    RangeProof a c x z := by
  intro h
  obtain ⟨hy,h₁⟩ := hp h
  obtain ⟨hz,h₂⟩ := hq hy
  refine ⟨hz,fun j hl hu => ?_⟩
  by_cases hj : j < b
  · exact h₁ j hl hj
  · exact h₂ j (by omega) hu

private theorem lcmStep (j : ℕ) : Nat.lcmUpto (j+1)=Nat.lcm (j+1) (Nat.lcmUpto j) := by
  unfold Nat.lcmUpto
  have hi : insert (j+1) (Finset.Icc 1 j) = Finset.Icc 1 (j+1) := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [← hi,Finset.lcm_insert]
  rfl

theorem leaf {a u b next c : ℕ} (xs : List Group)
    (ha : a < u) (hp : span (fun j => b % j == 0) (a+1) (u-(a+1))=true)
    (hv : Nat.lcm u b=next) (hw : next=b*(1+width xs))
    (hc : b.divisors.card=c) (hx : checkGroups (u-1) b c 1 xs=true) :
    RangeProof a u b next := by
  intro hbase
  have flat (j : ℕ) (hl : a ≤ j) (hu : j < u) : Nat.lcmUpto j=b := by
    induction j,hl using Nat.le_induction with
    | base => exact hbase
    | succ j hj ih =>
      have hd : j+1 ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp
        (span_sound hp (j+1) (by omega) (by omega)))
      rw [lcmStep,ih (by omega),Nat.lcm_eq_right hd]
  have hnext : Nat.lcmUpto u=next := by
    have h := lcmStep (u-1)
    rw [show u-1+1=u by omega,flat (u-1) (by omega) (by omega),hv] at h
    exact h
  refine ⟨hnext,fun j hl hu s hs hsj hlt => ?_⟩
  rw [flat _ hl hu] at hlt ⊢
  by_cases h : j+1=u
  · rw [h,hnext,hw] at hlt
    have hj : u-1=j := by omega
    rw [hj] at hx
    exact groups_sound (flat _ hl hu) hc xs hsj hs hx hs (Nat.lt_of_mul_lt_mul_left hlt)
  · rw [flat (j+1) (by omega) (by omega)] at hlt
    exact False.elim ((Nat.le_mul_of_pos_right b hs).not_gt hlt)

theorem certifiedBlock (a u : ℕ) (b : Value) (next : ℕ) (xs : List Group)
    (ha : a < u := by decide +kernel)
    (hp : span (fun j => b.n % j == 0) (a+1) (u-(a+1))=true := by decide +kernel)
    (hv : Nat.lcm u b.n=next := by decide +kernel)
    (hw : next=b.n*(1+width xs) := by decide +kernel)
    (hx : checkGroups (u-1) b.n b.count 1 xs=true := by decide +kernel) :
    RangeProof a u b.n next := leaf xs ha hp hv hw b.sound hx

theorem to_H1 {z : ℕ} (h : RangeProof 0 1021 1 z) : H1 := by
  have hh := (h (by simp [Nat.lcmUpto])).2
  intro j s hj hs hsj
  dsimp only
  intro hnext hnot
  exact (hh j (Nat.zero_le _) hj s hs hsj hnext).resolve_left hnot

end OMA.LowellFinite

namespace OMA.LowellFinite
/-- Factor the small index and propose its divisor-count bound. The envelope
checker validates each generated row against its actual index and threshold. -/
private def factorRow (bound : ℕ) : ℕ → ℕ → FactorRow
  | 0,_ => []
  | fuel+1,n =>
    if n ≤ 1 then [] else
      let p := n.minFac
      let (rest,e) := strip p 10 n
      (p,e,Nat.log p bound) :: factorRow bound fuel rest

private def extendEnvelope (e : Envelope) (K A B : ℕ)
    (xs : List FactorRow := (List.range (K-e.K)).map (fun i =>
      let t := e.K+i+1
      factorRow (max e.J t) 10 t))
    (hk : K=e.K+xs.length := by decide +kernel) (hb : 0 < B := by decide)
    (hr : e.num*B ≤ A*e.den := by decide +kernel)
    (hx : checkRows e.J A B (e.K+1) xs=true := by decide +kernel) : Envelope :=
  nextEnvelope e K A B xs hk hb hr hx

def env0x1 : Envelope := extendEnvelope (emptyEnvelope 0) 1 1 1

def env0x3 : Envelope := extendEnvelope env0x1 3 3 2

def env0x5 : Envelope := extendEnvelope env0x3 5 5 3

def env0x19 : Envelope := extendEnvelope env0x5 19 2 1

def env0x23 : Envelope := extendEnvelope env0x19 23 21 10

def env0x31 : Envelope := extendEnvelope env0x23 31 32 15

def env32x1 : Envelope := extendEnvelope (emptyEnvelope 32) 1 1 1

def env32x2 : Envelope := extendEnvelope env32x1 2 7 6

def env32x3 : Envelope := extendEnvelope env32x2 3 5 4

def env32x5 : Envelope := extendEnvelope env32x3 5 4 3

def env32x6 : Envelope := extendEnvelope env32x5 6 35 24

def env32x9 : Envelope := extendEnvelope env32x6 9 3 2

def env32x11 : Envelope := extendEnvelope env32x9 11 14 9

def env32x13 : Envelope := extendEnvelope env32x11 13 5 3

def env32x19 : Envelope := extendEnvelope env32x13 19 7 4

def env32x20 : Envelope := extendEnvelope env32x19 20 16 9

def env32x27 : Envelope := extendEnvelope env32x20 27 15 8

def env32x41 : Envelope := extendEnvelope env32x27 41 2 1

def env32x59 : Envelope := extendEnvelope env32x41 59 35 16

def env32x63 : Envelope := extendEnvelope env32x59 63 20 9

def env64x1 : Envelope := extendEnvelope (emptyEnvelope 64) 1 1 1

def env64x2 : Envelope := extendEnvelope env64x1 2 8 7

def env64x3 : Envelope := extendEnvelope env64x2 3 5 4

def env64x4 : Envelope := extendEnvelope env64x3 4 9 7

def env64x5 : Envelope := extendEnvelope env64x4 5 4 3

def env64x8 : Envelope := extendEnvelope env64x5 8 10 7

def env64x9 : Envelope := extendEnvelope env64x8 9 3 2

def env64x11 : Envelope := extendEnvelope env64x9 11 32 21

def env64x14 : Envelope := extendEnvelope env64x11 14 45 28

def env64x17 : Envelope := extendEnvelope env64x14 17 5 3

def env64x23 : Envelope := extendEnvelope env64x17 23 12 7

def env64x29 : Envelope := extendEnvelope env64x23 29 25 14

def env64x35 : Envelope := extendEnvelope env64x29 35 40 21

def env64x44 : Envelope := extendEnvelope env64x35 44 27 14

def env64x59 : Envelope := extendEnvelope env64x44 59 2 1

def env64x91 : Envelope := extendEnvelope env64x59 91 15 7

def env64x109 : Envelope := extendEnvelope env64x91 109 15 7

def env64x127 : Envelope := extendEnvelope env64x109 127 16 7

def env128x1 : Envelope := extendEnvelope (emptyEnvelope 128) 1 1 1

def env128x2 : Envelope := extendEnvelope env128x1 2 9 8

def env128x3 : Envelope := extendEnvelope env128x2 3 6 5

def env128x5 : Envelope := extendEnvelope env128x3 5 5 4

def env128x7 : Envelope := extendEnvelope env128x5 7 27 20

def env128x8 : Envelope := extendEnvelope env128x7 8 11 8

def env128x9 : Envelope := extendEnvelope env128x8 9 7 5

def env128x11 : Envelope := extendEnvelope env128x9 11 45 32

def env128x17 : Envelope := extendEnvelope env128x11 17 3 2

def env128x20 : Envelope := extendEnvelope env128x17 20 63 40

def env128x23 : Envelope := extendEnvelope env128x20 23 8 5

def env128x25 : Envelope := extendEnvelope env128x23 25 33 20

def env128x35 : Envelope := extendEnvelope env128x25 35 27 16

def env128x38 : Envelope := extendEnvelope env128x35 38 7 4

def env128x51 : Envelope := extendEnvelope env128x38 51 9 5

def env128x71 : Envelope := extendEnvelope env128x51 71 15 8

def env128x77 : Envelope := extendEnvelope env128x71 77 77 40

def env128x103 : Envelope := extendEnvelope env128x77 103 81 40

def env128x116 : Envelope := extendEnvelope env128x103 116 33 16

def env128x129 : Envelope := extendEnvelope env128x116 129 21 10

def env128x155 : Envelope := extendEnvelope env128x129 155 135 64

def env128x187 : Envelope := extendEnvelope env128x155 187 9 4

def env128x219 : Envelope := extendEnvelope env128x187 219 9 4

def env128x251 : Envelope := extendEnvelope env128x219 251 9 4

def env128x255 : Envelope := extendEnvelope env128x251 255 9 4

def env256x1 : Envelope := extendEnvelope (emptyEnvelope 256) 1 1 1

def env256x2 : Envelope := extendEnvelope env256x1 2 10 9

def env256x3 : Envelope := extendEnvelope env256x2 3 7 6

def env256x4 : Envelope := extendEnvelope env256x3 4 11 9

def env256x5 : Envelope := extendEnvelope env256x4 5 5 4

def env256x6 : Envelope := extendEnvelope env256x5 6 35 27

def env256x9 : Envelope := extendEnvelope env256x6 9 4 3

def env256x11 : Envelope := extendEnvelope env256x9 11 25 18

def env256x13 : Envelope := extendEnvelope env256x11 13 77 54

def env256x16 : Envelope := extendEnvelope env256x13 16 40 27

def env256x19 : Envelope := extendEnvelope env256x16 19 3 2

def env256x20 : Envelope := extendEnvelope env256x19 20 55 36

def env256x27 : Envelope := extendEnvelope env256x20 27 14 9

def env256x33 : Envelope := extendEnvelope env256x27 33 44 27

def env256x41 : Envelope := extendEnvelope env256x33 41 5 3

def env256x50 : Envelope := extendEnvelope env256x41 50 140 81

def env256x55 : Envelope := extendEnvelope env256x50 55 7 4

def env256x59 : Envelope := extendEnvelope env256x55 59 16 9

def env256x67 : Envelope := extendEnvelope env256x59 67 385 216

def env256x69 : Envelope := extendEnvelope env256x67 69 11 6

def env256x83 : Envelope := extendEnvelope env256x69 83 50 27

def env256x101 : Envelope := extendEnvelope env256x83 101 154 81

def env256x118 : Envelope := extendEnvelope env256x101 118 35 18

def env256x139 : Envelope := extendEnvelope env256x118 139 2 1

def env256x167 : Envelope := extendEnvelope env256x139 167 55 27

def env256x169 : Envelope := extendEnvelope env256x167 169 56 27

def env256x201 : Envelope := extendEnvelope env256x169 201 25 12

def env256x203 : Envelope := extendEnvelope env256x201 203 25 12

def env256x209 : Envelope := extendEnvelope env256x203 209 77 36

def env256x237 : Envelope := extendEnvelope env256x209 237 175 81

def env256x269 : Envelope := extendEnvelope env256x237 269 20 9

def env256x301 : Envelope := extendEnvelope env256x269 301 20 9

def env256x333 : Envelope := extendEnvelope env256x301 333 20 9

def env256x335 : Envelope := extendEnvelope env256x333 335 20 9

def env256x367 : Envelope := extendEnvelope env256x335 367 182 81

def env256x399 : Envelope := extendEnvelope env256x367 399 182 81

def env256x431 : Envelope := extendEnvelope env256x399 431 182 81

def env256x459 : Envelope := extendEnvelope env256x431 459 182 81

def env256x491 : Envelope := extendEnvelope env256x459 491 55 24

def env256x511 : Envelope := extendEnvelope env256x491 511 55 24

def env512x1 : Envelope := extendEnvelope (emptyEnvelope 512) 1 1 1

def env512x2 : Envelope := extendEnvelope env512x1 2 11 10

def env512x3 : Envelope := extendEnvelope env512x2 3 7 6

def env512x4 : Envelope := extendEnvelope env512x3 4 6 5

def env512x5 : Envelope := extendEnvelope env512x4 5 5 4

def env512x7 : Envelope := extendEnvelope env512x5 7 77 60

def env512x8 : Envelope := extendEnvelope env512x7 8 13 10

def env512x9 : Envelope := extendEnvelope env512x8 9 4 3

def env512x11 : Envelope := extendEnvelope env512x9 11 11 8

def env512x14 : Envelope := extendEnvelope env512x11 14 7 5

def env512x17 : Envelope := extendEnvelope env512x14 17 35 24

def env512x19 : Envelope := extendEnvelope env512x17 19 22 15

def env512x23 : Envelope := extendEnvelope env512x19 23 3 2

def env512x29 : Envelope := extendEnvelope env512x23 29 91 60

def env512x39 : Envelope := extendEnvelope env512x29 39 77 48

def env512x44 : Envelope := extendEnvelope env512x39 44 13 8

def env512x59 : Envelope := extendEnvelope env512x44 59 5 3

def env512x89 : Envelope := extendEnvelope env512x59 89 7 4

def env512x114 : Envelope := extendEnvelope env512x89 114 11 6

def env512x119 : Envelope := extendEnvelope env512x114 119 15 8

def env512x137 : Envelope := extendEnvelope env512x119 137 91 48

def env512x164 : Envelope := extendEnvelope env512x137 164 77 40

def env512x179 : Envelope := extendEnvelope env512x164 179 35 18

def env512x209 : Envelope := extendEnvelope env512x179 209 2 1

def env512x229 : Envelope := extendEnvelope env512x209 229 385 192

def env512x261 : Envelope := extendEnvelope env512x229 261 33 16

def env512x275 : Envelope := extendEnvelope env512x261 275 33 16

def env512x307 : Envelope := extendEnvelope env512x275 307 21 10

def env512x329 : Envelope := extendEnvelope env512x307 329 21 10

def env512x344 : Envelope := extendEnvelope env512x329 344 77 36

def env512x376 : Envelope := extendEnvelope env512x344 376 35 16

def env512x408 : Envelope := extendEnvelope env512x376 408 35 16

def env512x413 : Envelope := extendEnvelope env512x408 413 35 16

def env512x445 : Envelope := extendEnvelope env512x413 445 11 5

def env512x459 : Envelope := extendEnvelope env512x445 459 11 5

def env512x491 : Envelope := extendEnvelope env512x459 491 9 4

def env512x523 : Envelope := extendEnvelope env512x491 523 9 4

def env512x555 : Envelope := extendEnvelope env512x523 555 9 4

def env512x587 : Envelope := extendEnvelope env512x555 587 9 4

def env512x599 : Envelope := extendEnvelope env512x587 599 9 4

def env512x631 : Envelope := extendEnvelope env512x599 631 91 40

def env512x663 : Envelope := extendEnvelope env512x631 663 91 40

def env512x695 : Envelope := extendEnvelope env512x663 695 91 40

def env512x727 : Envelope := extendEnvelope env512x695 727 91 40

def env512x759 : Envelope := extendEnvelope env512x727 759 91 40

def env512x791 : Envelope := extendEnvelope env512x759 791 91 40

def env512x823 : Envelope := extendEnvelope env512x791 823 91 40

def env512x855 : Envelope := extendEnvelope env512x823 855 91 40

def env512x887 : Envelope := extendEnvelope env512x855 887 91 40

def env512x919 : Envelope := extendEnvelope env512x887 919 91 40

def env512x923 : Envelope := extendEnvelope env512x919 923 91 40

def env512x955 : Envelope := extendEnvelope env512x923 955 16 7

def env512x987 : Envelope := extendEnvelope env512x955 987 16 7

def env512x1019 : Envelope := extendEnvelope env512x987 1019 16 7

def env512x1020 : Envelope := extendEnvelope env512x1019 1020 16 7

end OMA.LowellFinite

namespace OMA.LowellFinite
def v1 : Value := primeValue 2 1 2 2

def v2 : Value := primeValue 3 1 3 2

def v3 := productValue v1 v2

def v5 := productValue (primeValue 2 2 4 3) v2

def v6 : Value := primeValue 5 1 5 2

def v7 := productValue v5 v6

def v8 : Value := primeValue 2 4 16 5

def v11 : Value := primeValue 7 1 7 2

def v12 := productValue v6 v11

def v13 := productValue v5 v12

def v14 : Value := primeValue 2 3 8 4

def v15 : Value := primeValue 3 2 9 3

def v16 := productValue v14 v15

def v19 := productValue (productValue v14 v2) v12

def v20 := productValue v16 v12

def v21 : Value := primeValue 2 5 32 6

def v22 := productValue v21 v15

def v23 := productValue v22 v12

def v24 : Value := primeValue 3 3 27 4

def v25 := productValue v8 v24

def v26 := productValue v25 v12

def v27 : Value := primeValue 2 6 64 7

def v28 := productValue v27 v15

def v29 := productValue v28 v12

def v30 : Value := primeValue 11 1 11 2

def v31 := productValue v20 v30

def v35 : Value := primeValue 5 2 25 3

def v36 := productValue v8 v15

def v37 := productValue v35 v11

def v38 := productValue v36 v37

def v40 : Value := primeValue 13 1 13 2

def v41 := productValue v30 v40

def v42 := productValue v20 v41

def v43 := productValue v21 v24

def v44 := productValue v43 v12

def v46 := productValue v36 v12

def v47 := productValue v46 v41

def v48 := productValue v44 v41

def v49 := productValue v22 v37

def v51 := productValue v27 v24

def v52 := productValue v51 v12

def v53 := productValue v52 v41

def v54 := productValue v25 v37

def v55 := productValue v54 v41

def v56 : Value := primeValue 17 1 17 2

def v57 := productValue v41 v56

def v58 := productValue v46 v57

def v59 := productValue v43 v37

def v61 := productValue v51 v37

def v63 := productValue v44 v57

def v65 := productValue v52 v57

def v66 := productValue v54 v57

def v67 : Value := primeValue 19 1 19 2

def v69 := productValue v41 (productValue v56 v67)

def v70 := productValue v46 v69

def v73 : Value := primeValue 3 4 81 5

def v74 := productValue v21 v73

def v75 := productValue v74 v37

def v77 := productValue v44 v69

def v79 := productValue v52 v69

def v82 := productValue (productValue v28 v37) v69

def v83 : Value := primeValue 23 1 23 2

def v84 := productValue v67 v83

def v85 := productValue v56 v84

def v86 := productValue v41 v85

def v87 := productValue v46 v86

def v88 := productValue v8 v73

def v92 := productValue v75 v69

def v93 := productValue v38 v86

def v94 : Value := primeValue 7 2 49 3

def v95 := productValue v35 v94

def v96 := productValue v43 v95

def v98 := productValue v54 v86

def v99 := productValue v61 v86

def v101 : Value := primeValue 2 7 128 8

def v102 := productValue v101 v24

def v104 := productValue (productValue v102 v37) v86

def v105 := productValue v27 v73

def v107 := productValue (productValue v105 v37) v86

def v108 := productValue v96 v86

def v110 := productValue (productValue v88 v95) v86

def v111 := productValue v101 v73

def v113 := productValue (productValue v111 v37) v86

def v114 : Value := primeValue 29 1 29 2

def v115 := productValue v98 v114

def v117 := productValue (productValue v51 v95) v86

def v119 := productValue (productValue v102 v95) v86

def v120 := productValue v105 v95

def v121 := productValue v120 v86

def v124 := productValue (productValue v111 v95) v86

def v125 := productValue v104 v114

def v127 := productValue v108 v114

def v128 := productValue v110 v114

def v129 := productValue v113 v114

def v130 := productValue v117 v114

def v131 : Value := primeValue 31 1 31 2

def v132 := productValue v114 v131

def v133 := productValue v98 v132

def v134 := productValue v59 v86

def v135 := productValue v134 v132

def v144 := productValue (productValue v74 v95) v86

def v146 := productValue v119 v132

def v147 : Value := primeValue 37 1 37 2

def v148 := productValue v132 v147

def v149 := productValue v134 v148

def v150 : Value := primeValue 5 3 125 4

def v151 := productValue v150 v94

def v153 := productValue (productValue v51 v151) v86

def v157 := productValue (productValue v102 v151) v86

def v159 := productValue v105 v151

def v160 := productValue v159 v86

def v162 : Value := primeValue 3 5 243 6

def v163 := productValue v101 v162

def v165 := productValue (productValue v163 v95) v86

def v167 : Value := primeValue 2 9 512 10

def v168 := productValue v167 v73

def v169 := productValue v168 v95

def v170 := productValue v169 v86

def v172 := productValue v111 v151

def v173 := productValue v172 v86

def v177 := productValue v119 v148

def v178 : Value := primeValue 41 1 41 2

def v179 := productValue v147 v178

def v180 := productValue v132 v179

def v181 := productValue v134 v180

def v190 : Value := primeValue 2 8 256 9

def v191 := productValue v190 v73

def v192 := productValue v191 v151

def v193 := productValue v192 v86

def v196 : Value := primeValue 43 1 43 2

def v197 := productValue v180 v196

def v198 := productValue v134 v197

def v201 := productValue v191 v95

def v202 := productValue v201 v86

def v209 := productValue v121 v197

def v210 : Value := primeValue 47 1 47 2

def v211 := productValue v196 v210

def v212 := productValue v180 v211

def v213 := productValue v134 v212

def v216 := productValue v165 v197

def v217 := productValue v108 v212

def v218 := productValue v27 v162

def v219 := productValue v218 v151

def v220 := productValue v219 v86

def v223 := productValue v163 v151

def v224 := productValue v223 v86

def v227 := productValue v190 v162

def v228 := productValue v227 v151

def v229 := productValue v228 v86

def v232 := productValue v124 v212

def v233 : Value := primeValue 11 2 121 3

def v234 := productValue v227 v95

def v236 := productValue (productValue v233 v40) v85

def v237 := productValue v234 v236

def v240 := productValue (productValue v218 v95) v86

def v242 := productValue v157 v212

def v243 := productValue v202 v212

def v244 := productValue v160 v212

def v245 := productValue v165 v212

def v246 := productValue v170 v212

def v247 : Value := primeValue 53 1 53 2

def v249 := productValue v180 (productValue v211 v247)

def v250 := productValue v108 v249

def v255 := productValue v169 v236

def v257 := productValue v124 v249

def v258 := productValue v237 v212

def v260 := productValue v157 v249

def v261 := productValue v202 v249

def v262 := productValue v160 v249

def v263 := productValue v165 v249

def v264 := productValue v170 v249

def v265 : Value := primeValue 59 1 59 2

def v268 := productValue v180 (productValue v211 (productValue v247 v265))

def v269 := productValue v108 v268

def v273 := productValue v159 v236

def v277 := productValue v172 v236

def v279 := productValue v237 v249

def v280 := productValue v219 v236

def v282 := productValue v157 v268

def v283 := productValue v192 v236

def v284 := productValue v283 v249

def v285 := productValue v160 v268

def v286 := productValue v223 v236

def v287 := productValue v286 v249

def v288 := productValue v168 v151

def v289 := productValue v288 v236

def v290 := productValue v289 v249

def v291 : Value := primeValue 13 2 169 3

def v292 := productValue v233 v291

def v293 := productValue v292 v85

def v294 := productValue v201 v293

def v296 : Value := primeValue 61 1 61 2

def v297 := productValue v265 v296

def v298 := productValue v247 v297

def v299 := productValue v211 v298

def v300 := productValue v180 v299

def v301 := productValue v108 v300

def v303 := productValue v117 v300

def v316 := productValue v228 v236

def v319 := productValue v193 v300

def v320 : Value := primeValue 67 1 67 2

def v321 := productValue v303 v320

def v324 := productValue v229 v300

def v325 := productValue v277 v300

def v327 := productValue v283 v300

def v328 := productValue v286 v300

def v329 := productValue v289 v300

def v330 : Value := mulValue v316 v300 2340888430523588089672495968000 15925248 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v331 : Value := primeValue 3 6 729 7

def v333 := productValue (productValue v101 v331) v151

def v335 := productValue (productValue v333 v236) v300

def v336 := productValue v167 v162

def v337 := productValue v336 v151

def v339 := productValue (productValue v337 v236) v300

def v341 := productValue v320 (primeValue 71 1 71 2)

def v342 := productValue v303 v341

def v344 := productValue (productValue v192 v293) v300

def v347 : Value := primeValue 7 3 343 4

def v348 := productValue v150 v347

def v349 := productValue v163 v348

def v351 := productValue (productValue v349 v86) v300

def v360 := productValue v341 (primeValue 73 1 73 2)

def v361 := productValue v303 v360

def v363 := productValue (productValue v234 v293) v300

def v368 := productValue (productValue v228 v293) v300

def v379 := productValue v360 (primeValue 79 1 79 2)

def v380 := productValue v303 v379

def v383 := productValue v121 v300

def v384 := productValue v383 v379

def v386 := productValue (productValue v288 v293) v300

def v388 : Value := primeValue 2 10 1024 11

def v389 := productValue v388 v73

def v390 := productValue v389 v151

def v392 := productValue (productValue v390 v293) v300

def v402 : Value := primeValue 5 4 625 5

def v403 := productValue v402 v94

def v404 := productValue v191 v403

def v407 := productValue (productValue (productValue v404 v236) v300) v360

def v409 := productValue v363 v360

def v410 := productValue v190 v331

def v411 := productValue v410 v151

def v413 := productValue (productValue v411 v236) v300

def v416 := productValue (productValue v349 v236) v300

def v417 := productValue v416 v360

def v418 := productValue v388 v162

def v419 := productValue v418 v151

def v421 := productValue (productValue v419 v236) v300

def v422 := productValue v421 v360

def v423 := productValue v344 v360

def v424 := productValue v167 v331

def v425 := productValue v424 v151

def v427 := productValue (productValue v425 v236) v300

def v430 := productValue (productValue v223 v293) v300

def v431 := productValue v430 v360

def v432 := productValue v386 v360

def v434 := productValue v379 (primeValue 83 1 83 2)

def v435 := productValue v383 v434

def v440 := productValue (productValue v337 v293) v300

def v445 := productValue v335 v379

def v446 := productValue v336 v403

def v448 := productValue (productValue v446 v293) v300

def v449 := productValue v448 v360

def v452 := productValue v416 v379

def v453 := productValue v421 v379

def v454 := productValue v344 v379

def v456 := productValue v430 v379

def v457 := productValue v386 v379

def v459 := productValue v434 (primeValue 89 1 89 2)

def v460 := productValue v383 v459

def v470 := productValue v421 v434

def v473 := productValue v430 v434

def v476 := productValue v459 (primeValue 97 1 97 2)

def v477 := productValue v383 v476

def v480 : Value := mulValue (productValue v411 v293) v300 91294648790419935497227342752000 27869184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v483 := productValue (productValue v425 v293) v300

def v492 := productValue v476 (primeValue 101 1 101 2)

def v493 := productValue v383 v492

def v498 : Value := primeValue 17 2 289 3

def v500 := productValue v292 (productValue v498 v84)

def v502 := productValue (productValue v228 v500) v300

def v509 := productValue v492 (primeValue 103 1 103 2)

def v510 : Value := mulValue v383 v509 725301063514698899942645214354053893901390400 2642411520 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v513 := productValue (productValue v349 v293) v300

def v515 := productValue v227 v348

def v517 := productValue (productValue v515 v293) v300

def v519 := productValue v336 v348

def v521 := productValue (productValue v519 v293) v300

def v523 := productValue v418 v348

def v525 := productValue (productValue v523 v293) v300

def v531 := productValue v509 (primeValue 107 1 107 2)

def v532 := productValue v383 v531

def v539 := productValue (productValue v337 v500) v300

def v544 := productValue v531 (primeValue 109 1 109 2)

def v545 := productValue v383 v544

def v548 := productValue (productValue v419 v293) v300

def v554 := productValue v388 v331

def v557 := productValue (productValue (productValue v554 v403) v293) v300

def v559 := productValue v402 v347

def v560 := productValue v336 v559

def v562 := productValue (productValue v560 v293) v300

def v564 := productValue v418 v559

def v566 := productValue (productValue v564 v293) v300

def v567 := productValue v566 v509

def v569 := productValue v544 (primeValue 113 1 113 2)

def v570 : Value := mulValue v383 v569 955888052326228459513511038256280353796626534577600 21139292160 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v575 := productValue (productValue (productValue v120 v236) v300) v569

def v577 := productValue v424 v348

def v579 := productValue (productValue v577 v293) v300

def v581 := productValue v273 v300

def v582 := productValue v581 v569

def v593 := productValue v517 v544

def v596 := productValue (productValue (productValue v389 v348) v293) v300

def v598 := productValue v448 v544

def v602 := productValue (productValue (productValue (productValue v554 v151) v293) v300) v544

def v604 := productValue v502 v544

def v612 := productValue (productValue (productValue (productValue v410 v348) v293) v300) v544

def v613 := productValue v525 v544

def v614 := productValue v539 v544

def v615 := productValue v579 v544

def v618 := productValue (productValue (productValue v411 v500) v300) v544

def v619 : Value := primeValue 2 11 2048 12

def v620 := productValue v619 v162

def v624 := productValue (productValue (productValue (productValue v620 v348) v293) v300) v544

def v625 := productValue v557 v544

def v627 := productValue (productValue v419 v500) v300

def v628 := productValue v627 v544

def v629 := productValue v562 v544

def v630 := productValue v554 v348

def v632 := productValue (productValue v630 v293) v300

def v633 := productValue v632 v544

def v635 := productValue v569 (primeValue 127 1 127 2)

def v636 := productValue v581 v635

def v637 := productValue v325 v635

def v639 := productValue (productValue v446 v500) v300

def v653 := productValue (productValue v515 v500) v300

def v655 := productValue v619 v331

def v656 := productValue v655 v348

def v660 := productValue v424 v559

def v662 := productValue (productValue v660 v293) v300

def v663 := productValue v662 v569

def v665 := productValue v635 (primeValue 131 1 131 2)

def v666 := productValue v325 v665

def v667 := productValue v554 v559

def v669 := productValue (productValue v667 v293) v300

def v672 := productValue (productValue v577 v500) v300

def v678 := productValue (productValue v564 v500) v300

def v683 := productValue (productValue v667 v500) v300

def v689 := productValue v665 (primeValue 137 1 137 2)

def v690 : Value := mulValue v325 v689 239659860565130545615559086972088925228945148132416695184000 386547056640 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v702 := productValue v689 (primeValue 139 1 139 2)

def v703 := productValue v325 v702

def v705 := productValue (productValue v519 v500) v300

def v709 := productValue (productValue v630 v500) v300

def v712 := productValue (productValue v656 v500) v300

def v714 : Value := primeValue 19 2 361 3

def v716 := productValue v498 (productValue v714 v83)

def v717 := productValue v292 v716

def v719 := productValue (productValue v519 v717) v300

def v725 := productValue (productValue v560 v717) v300

def v728 := productValue v702 (primeValue 149 1 149 2)

def v729 := productValue v325 v728

def v736 := productValue (productValue v523 v717) v300

def v739 := productValue (productValue v577 v717) v300

def v744 := productValue v728 (primeValue 151 1 151 2)

def v745 := productValue v325 v744

def v752 : Value := primeValue 2 12 4096 13

def v753 := productValue v752 v331

def v754 := productValue v753 v348

def v756 := productValue (productValue v754 v500) v300

def v764 := productValue v744 (primeValue 157 1 157 2)

def v765 := productValue v325 v764

def v767 := productValue (productValue v564 v717) v300

def v770 := productValue (productValue v667 v717) v300

def v778 := productValue (productValue (productValue v410 v559) v717) v300

def v780 : Value := mulValue v767 v728 17507395052883451168566877685813843896576507479670965904690024179840000 14350559477760 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v782 := productValue v764 (primeValue 163 1 163 2)

def v783 := productValue v325 v782

def v794 := productValue v782 (primeValue 167 1 167 2)

def v795 := productValue v325 v794

def v797 := productValue (productValue v656 v717) v300

def v802 := productValue (productValue v172 v293) v300

def v803 := productValue v802 v794

def v807 := productValue (productValue v630 v717) v300

def v810 := productValue v620 v559

def v812 := productValue (productValue v810 v717) v300

def v816 : Value := primeValue 3 7 2187 8

def v817 := productValue v167 v816

def v820 := productValue (productValue (productValue v817 v348) v500) v300

def v821 := productValue v820 v782

def v823 := productValue (productValue v515 v717) v300

def v827 := productValue (productValue v660 v500) v300

def v829 := productValue v388 v816

def v830 := productValue v829 v348

def v832 := productValue (productValue v830 v500) v300

def v833 := productValue v832 v782

def v834 := productValue v719 v782

def v836 := productValue v794 (primeValue 173 1 173 2)

def v837 := productValue v802 v836

def v849 := productValue v719 v794

def v851 := productValue v836 (primeValue 179 1 179 2)

def v852 := productValue v802 v851

def v860 := productValue (productValue (productValue (productValue v752 v162) v559) v717) v300

def v865 := productValue v714 (primeValue 23 2 529 3)

def v866 := productValue v498 v865

def v867 := productValue v292 v866

def v869 := productValue (productValue v560 v867) v300

def v871 := productValue v719 v836

def v873 := productValue v851 (primeValue 181 1 181 2)

def v874 := productValue v802 v873

def v879 := productValue (productValue v754 v717) v300

def v882 := productValue v655 v559

def v884 := productValue (productValue v882 v717) v300

def v886 := productValue v829 v559

def v888 := productValue (productValue v886 v717) v300

def v891 := productValue (productValue v630 v867) v300

def v895 := productValue v873 (primeValue 191 1 191 2)

def v896 := productValue v802 v895

def v907 := productValue v619 v816

def v908 := productValue v907 v559

def v910 := productValue (productValue v908 v717) v300

def v913 := productValue v895 (primeValue 193 1 193 2)

def v914 := productValue v802 v913

def v916 := productValue (productValue v564 v867) v300

def v918 := productValue v667 v867

def v919 := productValue v918 v300

def v923 := productValue v817 v559

def v925 := productValue (productValue v923 v717) v300

def v929 : Value := primeValue 7 4 2401 5

def v930 := productValue v402 v929

def v931 := productValue v554 v930

def v933 := productValue (productValue v931 v717) v300

def v936 := productValue v913 (primeValue 197 1 197 2)

def v937 := productValue v802 v936

def v947 := productValue v936 (primeValue 199 1 199 2)

def v948 := productValue v802 v947

def v950 := productValue (productValue v656 v867) v300

def v960 : Value := mulValue v947 (primeValue 211 1 211 2) 14031940177876897042226191132999753517947459302832772843824933 536870912 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v961 := productValue v802 v960

def v967 := productValue v753 v559

def v969 := productValue (productValue v967 v717) v300

def v973 := productValue v960 (primeValue 223 1 223 2)

def v974 := productValue v802 v973

def v975 := productValue v660 v867

def v976 := productValue v975 v300

def v978 := productValue v882 v867

def v979 := productValue v978 v300

def v986 := productValue v973 (primeValue 227 1 227 2)

def v987 := productValue v802 v986

def v990 := productValue v908 v867

def v991 := productValue v990 v300

def v997 := productValue v986 (primeValue 229 1 229 2)

def v998 := productValue v802 v997

def v1000 := productValue (productValue v830 v867) v300

def v1004 := productValue (productValue v931 v867) v300

def v1010 := productValue v997 (primeValue 233 1 233 2)

def v1011 := productValue v802 v1010

def v1019 := productValue v1010 (primeValue 239 1 239 2)

def v1020 : Value := mulValue v802 v1019 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 303992974847508480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1022 := productValue (productValue v810 v867) v300

def v1024 := productValue v967 v867

def v1025 := productValue v1024 v300

def v1028 := productValue (productValue v655 v930) v867

def v1034 := productValue v1019 (primeValue 241 1 241 2)

def v1035 := productValue v802 v1034

def v1037 := productValue v430 v1034

def v1039 : Value := primeValue 2 13 8192 14

def v1040 := productValue v1039 v331

def v1041 := productValue v1040 v559

def v1042 := productValue v1041 v867

def v1047 : Value := primeValue 11 3 1331 4

def v1048 := productValue v1047 v291

def v1049 := productValue v1048 v716

def v1051 := productValue (productValue v667 v1049) v300

def v1058 := productValue v1034 (primeValue 251 1 251 2)

def v1059 := productValue v430 v1058

def v1061 := productValue v368 v1058

def v1063 : Value := primeValue 3 8 6561 9

def v1064 := productValue v619 v1063

def v1065 := productValue v1064 v559

def v1066 := productValue v1065 v867

def v1067 := productValue v1066 v300

def v1073 := productValue v1025 v1019

def v1075 := productValue v1058 (primeValue 257 1 257 2)

def v1076 := productValue v368 v1075

def v1078 : Value := primeValue 29 2 841 3

def v1081 := productValue (productValue (productValue v1078 v131) v179) v299

def v1082 := productValue v978 v1081

def v1086 := productValue (productValue v923 v867) v300

def v1090 := productValue v1075 (primeValue 263 1 263 2)

def v1091 := productValue v368 v1090

def v1092 : Value := primeValue 5 5 3125 6

def v1093 := productValue v1092 v347

def v1094 := productValue v554 v1093

def v1096 := productValue (productValue v1094 v867) v300

def v1098 := productValue v829 v930

def v1099 := productValue v1098 v867

def v1100 := productValue v1099 v300

def v1109 := productValue v1090 (primeValue 269 1 269 2)

def v1110 : Value := mulValue v368 v1109 303175241686673266643407992285614451134522684544180602833201209955032564316482964300599638253995866748475105980064000 13132496513412366336 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1111 := productValue v1048 v866

def v1113 := productValue (productValue v660 v1111) v300

def v1115 := productValue v882 v1111

def v1116 := productValue v1115 v300

def v1119 := productValue (productValue v931 v1111) v300

def v1121 := productValue v1042 v1081

def v1126 := productValue v1109 (primeValue 271 1 271 2)

def v1127 := productValue v368 v1126

def v1129 := productValue v886 v1111

def v1130 := productValue v1129 v300

def v1136 := productValue v1126 (primeValue 277 1 277 2)

def v1137 := productValue v368 v1136

def v1144 := productValue v1136 (primeValue 281 1 281 2)

def v1145 := productValue v368 v1144

def v1147 := productValue v1040 v1093

def v1148 := productValue v1147 v867

def v1155 := productValue v1144 (primeValue 283 1 283 2)

def v1156 := productValue v368 v1155

def v1158 := productValue v907 v930

def v1159 := productValue v1158 v867

def v1162 := productValue v502 v1155

def v1163 := productValue v1024 v1081

def v1167 := productValue v752 v816

def v1168 := productValue v1167 v559

def v1169 := productValue v1168 v867

def v1170 : Value := mulValue v1169 v300 1139422949051569897358955241231741440000 258785280 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1172 := productValue v918 v1081

def v1175 := productValue v886 v867

def v1176 := productValue v1175 v1081

def v1179 := productValue v1155 (primeValue 293 1 293 2)

def v1180 := productValue v502 v1179

def v1189 := productValue v1179 (primeValue 307 1 307 2)

def v1190 := productValue v502 v1189

def v1191 := productValue v1168 v1111

def v1201 := productValue v1189 (primeValue 311 1 311 2)

def v1202 := productValue v502 v1201

def v1207 := productValue v967 v1111

def v1208 := productValue v1207 v300

def v1212 := productValue v1201 (primeValue 313 1 313 2)

def v1213 := productValue v502 v1212

def v1221 := productValue v1212 (primeValue 317 1 317 2)

def v1222 := productValue v502 v1221

def v1223 := productValue v829 v1093

def v1224 := productValue v1223 v1111

def v1227 := productValue v753 v930

def v1236 := productValue v1221 (primeValue 331 1 331 2)

def v1237 := productValue v502 v1236

def v1238 := productValue v990 v1081

def v1240 := productValue v1175 v300

def v1246 := productValue v1236 (primeValue 337 1 337 2)

def v1247 := productValue v502 v1246

def v1250 := productValue v653 v1246

def v1253 := productValue v1078 (primeValue 31 2 961 3)

def v1255 := productValue (productValue v1253 v179) v299

def v1256 := productValue v990 v1255

def v1258 := productValue v1066 v1255

def v1264 := productValue v1115 v1081

def v1266 := productValue v1129 v1081

def v1269 := productValue v1246 (primeValue 347 1 347 2)

def v1270 := productValue v653 v1269

def v1271 := productValue v1207 v1081

def v1283 := productValue v1269 (primeValue 349 1 349 2)

def v1284 := productValue v653 v1283

def v1287 := productValue v1094 v1111

def v1292 := productValue v1158 v1111

def v1293 := productValue v1292 v300

def v1295 := productValue v1167 v930

def v1296 := productValue v1295 v1111

def v1300 := productValue v1283 (primeValue 353 1 353 2)

def v1301 := productValue v653 v1300

def v1302 := productValue v1287 v1081

def v1304 := productValue v753 v1093

def v1305 := productValue v1304 v1111

def v1306 := productValue v1305 v1081

def v1308 := productValue v1167 v1093

def v1309 := productValue v1308 v1111

def v1310 := productValue v1309 v1081

def v1312 := productValue v1207 v1255

def v1314 := productValue v388 v1063

def v1322 := productValue v1300 (primeValue 359 1 359 2)

def v1323 := productValue v653 v1322

def v1325 := productValue v1098 v1111

def v1326 := productValue v1325 v1081

def v1328 := productValue v908 v1111

def v1329 := productValue v1328 v300

def v1331 := productValue v823 v1322

def v1332 := productValue v1129 v1255

def v1334 := productValue v1039 v816

def v1336 := productValue (productValue v1334 v559) v1111

def v1342 := productValue (productValue v1041 v1111) v1081

def v1344 := productValue v1191 v1081

def v1347 := productValue v1336 v1081

def v1349 := productValue v1169 v1255

def v1351 := productValue v1028 v1255

def v1353 := productValue v1292 v1081

def v1356 := productValue (productValue v1304 v867) v1255

def v1357 := productValue v1356 v1283

def v1361 := productValue v1115 v1255

def v1362 := productValue v1361 v1283

def v1364 := productValue v1332 v1283

def v1366 := productValue v1322 (primeValue 367 1 367 2)

def v1367 := productValue v823 v1366

def v1370 := productValue (productValue (productValue v655 v1093) v1111) v1255

def v1382 := productValue v1361 v1300

def v1384 := productValue v1332 v1300

def v1386 := productValue v1366 (primeValue 373 1 373 2)

def v1387 := productValue v823 v1386

def v1391 := productValue v1175 v1255

def v1396 := productValue (productValue v667 v1111) v1255

def v1399 := productValue v1361 v1322

def v1403 := productValue v1386 (primeValue 379 1 379 2)

def v1404 := productValue v823 v1403

def v1405 := productValue v1148 v1255

def v1415 := productValue v1361 v1366

def v1419 := productValue v1403 (primeValue 383 1 383 2)

def v1420 := productValue v823 v1419

def v1423 := productValue v1224 v1255

def v1434 := productValue v1047 (primeValue 13 3 2197 4)

def v1435 := productValue v1434 v866

def v1436 := productValue v908 v1435

def v1437 := productValue v1436 v1081

def v1441 := productValue v1419 (primeValue 389 1 389 2)

def v1442 := productValue v823 v1441

def v1445 := productValue v1147 v1111

def v1446 := productValue v1445 v1255

def v1450 := productValue v1334 v930

def v1452 := productValue (productValue v1450 v1111) v1255

def v1462 := productValue v1441 (primeValue 397 1 397 2)

def v1463 := productValue v823 v1462

def v1466 := productValue v1292 v1255

def v1469 := productValue (productValue v1334 v1093) v1111

def v1470 : Value := mulValue v1469 v1255 112677535431709747149827083805406911001600000 1003290624 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1482 := productValue v1462 (primeValue 401 1 401 2)

def v1483 := productValue v823 v1482

def v1486 := productValue (productValue v1065 v1111) v1255

def v1489 := productValue v1064 v930

def v1491 := productValue (productValue v1489 v1111) v1255

def v1493 := productValue v752 v1063

def v1494 := productValue v1493 v930

def v1495 := productValue v1494 v1111

def v1496 := productValue v1495 v1255

def v1498 := productValue v1092 v929

def v1499 := productValue v1167 v1498

def v1500 := productValue v1499 v1111

def v1501 := productValue v1500 v1255

def v1503 := productValue v1064 v1498

def v1504 := productValue v1503 v1111

def v1505 := productValue v1504 v1255

def v1508 := productValue v1296 v1081

def v1511 := productValue v1482 (primeValue 409 1 409 2)

def v1512 := productValue v823 v1511

def v1515 := productValue v1040 v930

def v1516 := productValue v1515 v1111

def v1526 := productValue v1511 (primeValue 419 1 419 2)

def v1527 := productValue v823 v1526

def v1528 := productValue v1168 v1435

def v1529 := productValue v1528 v1081

def v1535 := productValue v753 v1498

def v1537 := productValue (productValue v1535 v1111) v1255

def v1539 := productValue v1040 v1498

def v1540 := productValue v1539 v1111

def v1543 := productValue v1039 v1063

def v1544 := productValue v1543 v930

def v1546 := productValue (productValue v1544 v1111) v1255

def v1551 := productValue v1526 (primeValue 421 1 421 2)

def v1552 := productValue v823 v1551

def v1554 := productValue v1325 v1255

def v1558 := productValue (productValue (productValue v655 v1498) v1111) v1255

def v1561 : Value := primeValue 2 14 16384 15

def v1562 := productValue v1561 v816

def v1563 := productValue v1562 v930

def v1565 := productValue (productValue v1563 v1111) v1255

def v1567 := productValue v1158 v1435

def v1568 := productValue v1567 v1255

def v1573 := productValue v1551 (primeValue 431 1 431 2)

def v1574 := productValue v823 v1573

def v1575 : Value := primeValue 37 2 1369 3

def v1578 := productValue (productValue v1253 (productValue v1575 v178)) v299

def v1579 := productValue v1309 v1578

def v1583 := productValue v1493 v1093

def v1588 := productValue (productValue v1227 v1435) v1255

def v1591 := productValue v1295 v1435

def v1592 := productValue v1591 v1255

def v1595 := productValue v1573 (primeValue 433 1 433 2)

def v1596 := productValue v823 v1595

def v1601 := productValue v907 v1498

def v1602 := productValue v1601 v1111

def v1603 := productValue v1602 v1255

def v1606 := productValue v1308 v1435

def v1607 := productValue v1606 v1255

def v1611 := productValue v1595 (primeValue 439 1 439 2)

def v1612 := productValue v823 v1611

def v1613 := productValue v1328 v1255

def v1617 := productValue (productValue (productValue v1493 v559) v1111) v1255

def v1624 := productValue v1611 (primeValue 443 1 443 2)

def v1625 := productValue v823 v1624

def v1630 := productValue v1515 v1435

def v1631 := productValue v1630 v1255

def v1635 := productValue v1624 (primeValue 449 1 449 2)

def v1636 := productValue v823 v1635

def v1638 := productValue v1500 v1578

def v1644 := productValue v1493 v1498

def v1645 := productValue v1644 v1111

def v1649 := productValue v1635 (primeValue 457 1 457 2)

def v1650 : Value := mulValue v823 v1649 12855849710382371987265182037640023099097846684724507826090139502000545453745079036506292582763198879396555057018370107587844464831697056781873906840016507798575990527144480157817285111371139462304000 84605464559910208162637021184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1658 := productValue v1292 v1578

def v1661 := productValue v1649 (primeValue 461 1 461 2)

def v1662 := productValue v823 v1661

def v1670 := productValue v1661 (primeValue 463 1 463 2)

def v1671 := productValue v823 v1670

def v1672 := productValue v1296 v1578

def v1675 := productValue v1223 v1435

def v1679 := productValue v1334 v1498

def v1680 := productValue v1679 v1111

def v1685 := productValue v1670 (primeValue 467 1 467 2)

def v1686 := productValue v823 v1685

def v1689 := productValue v1543 v1498

def v1691 := productValue (productValue v1689 v1111) v1578

def v1695 := productValue v1672 v1649

def v1697 := productValue v1685 (primeValue 479 1 479 2)

def v1698 := productValue v823 v1697

def v1705 := productValue v1697 (primeValue 487 1 487 2)

def v1706 := productValue v823 v1705

def v1707 := productValue v1539 v1435

def v1715 := productValue v1705 (primeValue 491 1 491 2)

def v1716 := productValue v823 v1715

def v1717 := productValue v829 v1498

def v1719 := productValue (productValue v1717 v1111) v1578

def v1721 := productValue v1504 v1578

def v1727 := productValue v1715 (primeValue 499 1 499 2)

def v1728 := productValue v823 v1727

def v1735 := productValue v1727 (primeValue 503 1 503 2)

def v1736 := productValue v823 v1735

def v1737 := productValue v1563 v1435

def v1740 : Value := mulValue v1606 v1578 27098947271326194189533413655200362095884800000 1863254016 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1742 := productValue v1494 v1435

def v1743 := productValue v1742 v1578

def v1745 := productValue v1679 v1435

def v1746 := productValue v1745 v1578

def v1751 := productValue v1735 (primeValue 509 1 509 2)

def v1752 := productValue v823 v1751

def v1755 := productValue v719 v1751

def v1756 := productValue v1602 v1578

def v1758 := productValue v1717 v1435

def v1759 := productValue v1758 v1578

def v1766 := productValue v1751 (primeValue 521 1 521 2)

def v1767 := productValue v719 v1766

def v1768 := productValue v1495 v1578

def v1775 := productValue v1766 (primeValue 523 1 523 2)

def v1776 := productValue v719 v1775

def v1780 := productValue v1450 v1435

def v1781 := productValue v1780 v1578

def v1784 := productValue (productValue v519 v867) v300

def v1785 := productValue v1784 v1775

def v1786 := productValue v1499 v1435

def v1787 := productValue v1786 v1578

def v1798 := productValue (productValue (productValue v1314 v1498) v1435) v1578

def v1801 := productValue v1775 (primeValue 541 1 541 2)

def v1802 := productValue v1784 v1801

def v1803 := productValue v1544 v1435

def v1804 := productValue v1803 v1578

def v1806 := productValue v1689 v1435

def v1807 := productValue v1806 v1578

def v1811 := productValue v1583 v1435

def v1816 := productValue v1801 (primeValue 547 1 547 2)

def v1817 := productValue v1784 v1816

def v1827 := productValue v1816 (primeValue 557 1 557 2)

def v1828 := productValue v1784 v1827

def v1836 := productValue v1827 (primeValue 563 1 563 2)

def v1837 := productValue v1784 v1836

def v1838 := productValue v1503 v1435

def v1839 := productValue v1838 v1578

def v1843 := productValue v1253 (productValue v1575 (primeValue 41 2 1681 3))

def v1844 := productValue v1843 v299

def v1847 := productValue v1786 v1844

def v1852 := productValue v1836 (primeValue 569 1 569 2)

def v1853 := productValue v1784 v1852

def v1855 := productValue v1645 v1844

def v1862 := productValue v1852 (primeValue 571 1 571 2)

def v1863 := productValue v1784 v1862

def v1866 := productValue v1803 v1844

def v1868 := productValue v1535 v1435

def v1869 := productValue v1868 v1578

def v1873 := productValue v1862 (primeValue 577 1 577 2)

def v1874 := productValue v1784 v1873

def v1876 := productValue v1758 v1844

def v1882 := productValue v1873 (primeValue 587 1 587 2)

def v1883 := productValue v1784 v1882

def v1884 : Value := primeValue 3 9 19683 10

def v1885 := productValue v752 v1884

def v1887 := productValue (productValue v1885 v930) v1435

def v1892 : Value := primeValue 43 2 1849 3

def v1895 := productValue v1843 (productValue (productValue v1892 v210) v298)

def v1900 := productValue v1882 (primeValue 593 1 593 2)

def v1901 := productValue v1784 v1900

def v1902 := productValue v1742 v1895

def v1904 := productValue v1868 v1844

def v1912 := productValue v1900 (primeValue 599 1 599 2)

def v1913 := productValue v1784 v1912

def v1917 := productValue v1745 v1844

def v1921 := productValue v1912 (primeValue 601 1 601 2)

def v1922 := productValue v1784 v1921

def v1924 := productValue v1806 v1895

def v1929 := productValue v1921 (primeValue 607 1 607 2)

def v1930 := productValue v1784 v1929

def v1934 := productValue v1591 v1895

def v1937 := productValue v1929 (primeValue 613 1 613 2)

def v1938 := productValue v1784 v1937

def v1941 := productValue v1561 v1063

def v1943 := productValue (productValue v1941 v930) v1435

def v1949 := productValue v1937 (primeValue 617 1 617 2)

def v1950 : Value := mulValue v1784 v1949 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 4731480512339861676498414780001812480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1952 := productValue v1601 v1435

def v1953 := productValue v1952 v1844

def v1955 := productValue v1644 v1435

def v1956 := productValue v1955 v1844

def v1958 := productValue v1941 v1498

def v1959 := productValue v1958 v1435

def v1963 := productValue v1949 (primeValue 619 1 619 2)

def v1964 := productValue v1784 v1963

def v1967 := productValue v869 v1963

def v1969 := productValue (productValue v1562 v1498) v1435

def v1970 := productValue v1969 v1895

def v1976 := productValue v1838 v1895

def v1979 := productValue v1963 (primeValue 631 1 631 2)

def v1980 : Value := mulValue v869 v1979 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000 23657402561699308382492073900009062400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1982 := productValue v1887 v1844

def v1988 := productValue v1979 (primeValue 641 1 641 2)

def v1989 := productValue v869 v1988

def v1996 := productValue v1988 (primeValue 643 1 643 2)

def v1997 := productValue v869 v1996

def v2000 := productValue v1892 (primeValue 47 2 2209 3)

def v2002 := productValue v1843 (productValue v2000 v298)

def v2003 := productValue v1742 v2002

def v2005 := productValue v1955 v2002

def v2011 := productValue v1943 v1895

def v2014 := productValue v1996 (primeValue 647 1 647 2)

def v2015 := productValue v869 v2014

def v2019 := productValue v1959 v2002

def v2023 := productValue v2014 (primeValue 653 1 653 2)

def v2024 := productValue v869 v2023

def v2031 := productValue v2023 (primeValue 659 1 659 2)

def v2032 := productValue v869 v2031

def v2033 := productValue v1504 v2002

def v2036 := productValue v1758 v1895

def v2041 := productValue v2031 (primeValue 661 1 661 2)

def v2042 := productValue v869 v2041

def v2046 := productValue v1786 v1895

def v2048 := productValue v1955 v1895

def v2051 := productValue v2041 (primeValue 673 1 673 2)

def v2052 := productValue v869 v2051

def v2059 := productValue v2051 (primeValue 677 1 677 2)

def v2060 := productValue v869 v2059

def v2067 := productValue v2059 (primeValue 683 1 683 2)

def v2068 := productValue v869 v2067

def v2070 : Value := mulValue v1803 v2002 18861745306734622124606996786621880510467727467520000 7936185600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2072 := productValue v1806 v2002

def v2076 := productValue v2067 (primeValue 691 1 691 2)

def v2077 := productValue v869 v2076

def v2081 := productValue v1887 v1895

def v2084 := productValue v2076 (primeValue 701 1 701 2)

def v2085 := productValue v869 v2084

def v2087 := productValue v1969 v1844

def v2092 := productValue v2084 (primeValue 709 1 709 2)

def v2093 := productValue v869 v2092

def v2099 := productValue v2092 (primeValue 719 1 719 2)

def v2100 : Value := mulValue v869 v2099 1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000 193801441785440734269375069388874239180800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2108 := productValue v2099 (primeValue 727 1 727 2)

def v2109 := productValue v869 v2108

def v2110 : Value := primeValue 2 15 32768 16

def v2112 := productValue (productValue v2110 v816) v1498

def v2113 := productValue v2112 v1435

def v2116 := productValue v976 v2108

def v2117 := productValue v1952 v2002

def v2119 := productValue v1969 v2002

def v2124 := productValue v2108 (primeValue 733 1 733 2)

def v2125 := productValue v976 v2124

def v2132 := productValue v2124 (primeValue 739 1 739 2)

def v2133 := productValue v976 v2132

def v2136 := productValue (primeValue 5 6 15625 7) v929

def v2139 := productValue (productValue (productValue v1167 v2136) v1435) v2002

def v2144 := productValue v2132 (primeValue 743 1 743 2)

def v2145 := productValue v976 v2144

def v2151 := productValue v2144 (primeValue 751 1 751 2)

def v2152 := productValue v976 v2151

def v2153 := productValue v1543 v2136

def v2155 := productValue (productValue v2153 v1435) v1895

def v2161 := productValue v2151 (primeValue 757 1 757 2)

def v2162 := productValue v976 v2161

def v2167 := productValue (productValue (productValue v1561 v1884) v1498) v1435

def v2168 := productValue v2167 v2002

def v2171 := productValue (productValue v1334 v2136) v1435

def v2175 := productValue v2161 (primeValue 761 1 761 2)

def v2176 := productValue v976 v2175

def v2180 := productValue v1092 (primeValue 7 5 16807 6)

def v2182 := productValue (productValue v1543 v2180) v1435

def v2183 := productValue v2182 v2002

def v2185 : Value := primeValue 53 2 2809 3

def v2188 := productValue v1843 (productValue v2000 (productValue v2185 v297))

def v2189 := productValue v1955 v2188

def v2192 := productValue v2175 (primeValue 769 1 769 2)

def v2193 := productValue v976 v2192

def v2196 := productValue v1434 (productValue (primeValue 17 3 4913 4) v865)

def v2197 := productValue v1679 v2196

def v2204 := productValue v2192 (primeValue 773 1 773 2)

def v2205 := productValue v976 v2204

def v2206 := productValue v2167 v1895

def v2210 := productValue (productValue v1885 v2136) v1435

def v2215 := productValue v2204 (primeValue 787 1 787 2)

def v2216 := productValue v976 v2215

def v2218 := productValue v2113 v2002

def v2222 := productValue (productValue v1493 v2136) v1435

def v2226 := productValue v2215 (primeValue 797 1 797 2)

def v2227 := productValue v976 v2226

def v2228 := productValue v1959 v2188

def v2232 := productValue v1499 v2196

def v2236 := productValue v2226 (primeValue 809 1 809 2)

def v2237 := productValue v976 v2236

def v2239 := productValue v1885 v1498

def v2240 := productValue v2239 v1435

def v2241 := productValue v2240 v2002

def v2243 := productValue v1838 v2188

def v2245 := productValue v1806 v2188

def v2248 := productValue v2236 (primeValue 811 1 811 2)

def v2249 := productValue v976 v2248

def v2255 := productValue v2248 (primeValue 821 1 821 2)

def v2256 := productValue v976 v2255

def v2257 := productValue v1786 v2002

def v2259 := productValue v2222 v2002

def v2263 := productValue v2255 (primeValue 823 1 823 2)

def v2264 := productValue v976 v2263

def v2269 := productValue v2263 (primeValue 827 1 827 2)

def v2270 := productValue v976 v2269

def v2276 := productValue v2269 (primeValue 829 1 829 2)

def v2277 := productValue v976 v2276

def v2279 := productValue v2232 v2002

def v2281 := productValue v2112 v2196

def v2282 := productValue v2281 v2002

def v2285 := productValue v2276 (primeValue 839 1 839 2)

def v2286 := productValue v976 v2285

def v2289 := productValue v975 v1081

def v2290 := productValue v2289 v2285

def v2291 := productValue v2197 v2002

def v2294 := productValue v2167 v2188

def v2298 := productValue v2285 (primeValue 853 1 853 2)

def v2299 := productValue v2289 v2298

def v2305 := productValue v2298 (primeValue 857 1 857 2)

def v2306 := productValue v2289 v2305

def v2310 : Value := mulValue v2171 v2002 157181210889455184371724973221849004253897728896000000 9876142080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2313 := productValue v2305 (primeValue 859 1 859 2)

def v2314 := productValue v2289 v2313

def v2317 := productValue v2182 v2188

def v2321 := productValue v2313 (primeValue 863 1 863 2)

def v2322 := productValue v2289 v2321

def v2329 := productValue v2321 (primeValue 877 1 877 2)

def v2330 := productValue v2289 v2329

def v2333 := productValue (productValue v2110 v1063) v1498

def v2334 := productValue v2333 v2196

def v2335 := productValue v2334 v2002

def v2339 : Value := primeValue 59 2 3481 3

def v2343 := productValue v1843 (productValue v2000 (productValue v2185 (productValue v2339 v296)))

def v2347 := productValue v2329 (primeValue 881 1 881 2)

def v2348 := productValue v2289 v2347

def v2354 := productValue v2347 (primeValue 883 1 883 2)

def v2355 := productValue v2289 v2354

def v2356 := productValue v1959 v2343

def v2362 := productValue v2354 (primeValue 887 1 887 2)

def v2363 := productValue v2289 v2362

def v2369 := productValue v2362 (primeValue 907 1 907 2)

def v2370 : Value := mulValue v2289 v2369 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 45520281099240707956502708138129835506007225139200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2374 := productValue (productValue (productValue (primeValue 2 16 65536 17) v1063) v1498) v1435

def v2375 := productValue v2374 v2002

def v2377 := productValue v2153 v2196

def v2378 := productValue v2377 v2002

def v2383 := productValue (productValue (productValue v1039 v1884) v1498) v1435

def v2387 := productValue v2369 (primeValue 911 1 911 2)

def v2388 := productValue v2289 v2387

def v2393 := productValue (productValue (productValue v1941 v2180) v1435) v2188

def v2395 := productValue v1806 v2343

def v2398 := productValue v2387 (primeValue 919 1 919 2)

def v2399 := productValue v2289 v2398

def v2400 := productValue v1644 v2196

def v2401 := productValue v2400 v2002

def v2409 := productValue v2398 (primeValue 929 1 929 2)

def v2410 := productValue v2289 v2409

def v2412 := productValue v2222 v2188

def v2415 := productValue v2401 v2362

def v2417 := productValue v2409 (primeValue 937 1 937 2)

def v2418 := productValue v2289 v2417

def v2425 := productValue v2417 (primeValue 941 1 941 2)

def v2426 := productValue v2289 v2425

def v2429 := productValue (productValue (productValue v1941 v2136) v2196) v2188

def v2431 := productValue v2232 v2188

def v2433 := productValue v2281 v2188

def v2436 := productValue v2425 (primeValue 947 1 947 2)

def v2437 := productValue v2289 v2436

def v2442 := productValue v2436 (primeValue 953 1 953 2)

def v2443 := productValue v2289 v2442

def v2445 := productValue v2383 v2188

def v2447 := productValue v975 v1255

def v2448 := productValue v2447 v2442

def v2451 := productValue v2167 v2343

def v2456 := productValue v2442 (primeValue 967 1 967 2)

def v2457 := productValue v2447 v2456

def v2463 := productValue v2456 (primeValue 971 1 971 2)

def v2464 := productValue v2447 v2463

def v2466 := productValue v2334 v2188

def v2471 := productValue v2463 (primeValue 977 1 977 2)

def v2472 := productValue v2447 v2471

def v2478 := productValue v2471 (primeValue 983 1 983 2)

def v2479 := productValue v2447 v2478

def v2485 := productValue v2478 (primeValue 991 1 991 2)

def v2486 := productValue v2447 v2485

def v2492 := productValue v1959 (productValue v1843 (productValue v2000 (productValue v2185 (productValue v2339 (primeValue 61 2 3721 3)))))

def v2498 := productValue v2485 (primeValue 997 1 997 2)

def v2499 := productValue v2447 v2498

def v2507 := productValue v2498 (primeValue 1009 1 1009 2)

def v2508 := productValue v2447 v2507

def v2509 := productValue v2374 v2188

def v2511 := productValue v2377 v2188

def v2514 := productValue (productValue v1958 v2196) v2002

def v2518 := productValue v2507 (primeValue 1013 1 1013 2)

def v2519 := productValue v2447 v2518

def v2526 := productValue v2447 (productValue v2518 (primeValue 1019 1 1019 2))

def v2531 := productValue v2445 v2485
end OMA.LowellFinite

namespace OMA.LowellFinite
private def data2 : List Group := [
.known
]

theorem cover2 : RangeProof 0 2 unitValue.n v1.n :=
  certifiedBlock 0 2 unitValue v1.n data2

private def data3 : List Group := [
.known,
.known
]

theorem cover3 : RangeProof 2 3 v1.n v3.n :=
  certifiedBlock 2 3 v1 v3.n data3

private def data4 : List Group := [
.known
]

theorem cover4 : RangeProof 3 4 v3.n v5.n :=
  certifiedBlock 3 4 v3 v5.n data4

private def data5 : List Group := [
.known,
.known,
.deep 24 8,
.known
]

theorem cover5 : RangeProof 4 5 v5.n v7.n :=
  certifiedBlock 4 5 v5 v7.n data5

private def data7 : List Group := [
.known,
.known,
.deep 120 8,
.known,
.fast 1 (productValue (productValue v8 v2) v6) env0x5,
.known
]

theorem cover7 : RangeProof 5 7 v7.n v13.n :=
  certifiedBlock 5 7 v7 v13.n data7

private def data8 : List Group := [
.fast 1 (productValue v16 v6) env0x1
]

theorem cover8 : RangeProof 7 8 v13.n v19.n :=
  certifiedBlock 7 8 v13 v19.n data8

private def data9 : List Group := [
.known,
.known
]

theorem cover9 : RangeProof 8 9 v19.n v20.n :=
  certifiedBlock 8 9 v19 v20.n data9

private def data11 : List Group := [
.known,
.known,
.deep 5040 16,
.known,
.count 1 v23,
.known,
.count 1 v26,
.deep 15120 27,
.count 1 v29,
.known
]

theorem cover11 : RangeProof 9 11 v20.n v31.n :=
  certifiedBlock 9 11 v20 v31.n data11

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data13 : List Group := [
.known,
.known,
.deep 55440 16,
.known,
.count 1 (productValue v23 v30),
.known,
.count 1 (productValue v26 v30),
.deep 166320 27,
.count 1 (productValue v29 v30),
.known,
.count 1 (productValue v38 v30),
.deep 277200 25
]

theorem cover13 : RangeProof 11 13 v31.n v42.n :=
  certifiedBlock 11 13 v31 v42.n data13

private def data16 : List Group := [
.fast 1 (productValue v44 v30) env0x1
]

theorem cover16 : RangeProof 13 16 v42.n v47.n :=
  certifiedBlock 13 16 v42 v47.n data16

private def data17 : List Group := [
.known,
.known,
.known,
.deep 2162160 27,
.known,
.deep 3603600 25,
.count 1 v48,
.count 1 v48,
.deep 3603600 25,
.known,
.count 1 (productValue v49 v41),
.deep 3603600 25,
.count 1 v53,
.count 1 v53,
.known,
.fast 1 v55 env0x19
]

theorem cover17 : RangeProof 16 17 v47.n v58.n :=
  certifiedBlock 16 17 v47 v58.n data17

private def data19 : List Group := [
.fast 1 v55 env0x1,
.count 1 (productValue v59 v41),
.known,
.count 1 (productValue v61 v41),
.known,
.deep 61261200 25,
.count 1 v63,
.count 1 v63,
.deep 61261200 25,
.known,
.count 1 (productValue v49 v57),
.deep 61261200 25,
.count 1 v65,
.count 1 v65,
.known,
.fast 3 v66 env0x19
]

theorem cover19 : RangeProof 17 19 v58.n v70.n :=
  certifiedBlock 17 19 v58 v70.n data19

private def data23 : List Group := [
.fast 1 v66 env0x1,
.count 1 (productValue v59 v57),
.known,
.count 1 (productValue v61 v57),
.count 1 (productValue v75 v57),
.deep 1163962800 25,
.count 1 v77,
.count 1 v77,
.deep 1163962800 25,
.known,
.count 1 (productValue v49 v69),
.deep 1163962800 25,
.count 1 v79,
.count 1 v79,
.known,
.fast 4 (productValue v54 v69) env0x19,
.deep 3491888400 27,
.fast 2 v82 env0x23
]

theorem cover23 : RangeProof 19 23 v70.n v87.n :=
  certifiedBlock 19 23 v70 v87.n data23

private def data25 : List Group := [
.fast 1 v82 env0x1,
.count 1 (productValue (productValue v88 v37) v69),
.count 1 (productValue v61 v69),
.count 1 v92
]

theorem cover25 : RangeProof 23 25 v87.n v93.n :=
  certifiedBlock 23 25 v87 v93.n data25

private def data27 : List Group := [
.fast 1 v92 env0x1,
.count 1 (productValue v96 v69)
]

theorem cover27 : RangeProof 25 27 v93.n v98.n :=
  certifiedBlock 25 27 v93 v98.n data27

private def data29 : List Group := [
.known,
.known,
.deep 160626866400 32,
.known,
.count 1 v99,
.deep 321253732800 64,
.count 1 (productValue v75 v86),
.known,
.count 1 v104,
.count 1 v104,
.count 1 v104,
.known,
.count 1 v107,
.known,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.deep 963761198400 81,
.deep 160626866400 32,
.count 1 v110,
.count 1 v110,
.deep 1124388064800 49,
.count 1 v113,
.count 1 v113,
.count 1 v113,
.known
]

theorem cover29 : RangeProof 27 29 v98.n v115.n :=
  certifiedBlock 27 29 v98 v115.n data29

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data31 : List Group := [
.fast 1 v117 env0x1,
.count 1 v119,
.count 1 v121,
.known,
.count 1 (productValue v99 v114),
.count 1 v124,
.count 1 v124,
.known,
.count 1 v125,
.count 1 v125,
.count 1 v125,
.known,
.count 1 (productValue v107 v114),
.known,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.deep 27949074753600 81,
.deep 4658179125600 32,
.count 1 v128,
.count 1 v128,
.deep 32607253879200 49,
.count 1 v129,
.count 1 v129,
.count 1 v129,
.known,
.count 1 v130,
.count 1 v130
]

theorem cover31 : RangeProof 29 31 v115.n v133.n :=
  certifiedBlock 29 31 v115 v133.n data31

private def data32 : List Group := [
.fast 1 v130 env0x1
]

theorem cover32 : RangeProof 31 32 v133.n v135.n :=
  certifiedBlock 31 32 v133 v135.n data32

private def data37 : List Group := [
.fast 1 (productValue v119 v114) env32x1,
.known,
.fast 1 (productValue v124 v114) env32x3,
.known,
.fast 1 (productValue v104 v132) env32x5,
.known,
.known,
.fast 2 (productValue v108 v132) env32x9,
.deep 866421317361600 81,
.fast 1 (productValue v110 v132) env32x11,
.deep 1010824870255200 49,
.fast 1 (productValue v113 v132) env32x13,
.known,
.fast 5 (productValue v117 v132) env32x19,
.deep 866421317361600 81,
.deep 2021649740510400 64,
.fast 6 (productValue v144 v132) env32x27,
.known,
.fast 8 v146 env32x41
]

theorem cover37 : RangeProof 32 37 v135.n v149.n :=
  certifiedBlock 32 37 v135 v149.n data37

private def data41 : List Group := [
.fast 1 v146 env32x1,
.fast 1 (productValue v153 v132) env32x2,
.fast 1 (productValue v124 v132) env32x3,
.fast 2 (productValue v157 v132) env32x5,
.fast 1 (productValue v160 v132) env32x6,
.fast 3 (productValue v165 v132) env32x9,
.fast 2 (productValue v170 v132) env32x11,
.fast 2 (productValue v173 v132) env32x13,
.known,
.fast 5 (productValue v117 v148) env32x19,
.deep 32057588742379200 81,
.deep 74801040398884800 64,
.fast 6 (productValue v144 v148) env32x27,
.known,
.fast 12 v177 env32x41
]

theorem cover41 : RangeProof 37 41 v149.n v181.n :=
  certifiedBlock 37 41 v149 v181.n data41

private def data43 : List Group := [
.fast 1 v177 env32x1,
.fast 1 (productValue v153 v148) env32x2,
.fast 1 (productValue v124 v148) env32x3,
.fast 2 (productValue v157 v148) env32x5,
.fast 1 (productValue v160 v148) env32x6,
.fast 3 (productValue v165 v148) env32x9,
.fast 2 (productValue v170 v148) env32x11,
.fast 2 (productValue v173 v148) env32x13,
.known,
.fast 5 (productValue v117 v180) env32x19,
.deep 1314361138437547200 81,
.fast 7 (productValue v193 v148) env32x27,
.known,
.fast 13 (productValue v119 v180) env32x41,
.known
]

theorem cover43 : RangeProof 41 43 v181.n v198.n :=
  certifiedBlock 41 43 v181 v198.n data43

private def data47 : List Group := [
.fast 1 (productValue v121 v180) env32x1,
.fast 2 (productValue v124 v180) env32x3,
.fast 2 (productValue v202 v180) env32x5,
.fast 4 (productValue v165 v180) env32x9,
.fast 4 (productValue v173 v180) env32x13,
.known,
.fast 5 (productValue v117 v197) env32x19,
.fast 8 (productValue v193 v180) env32x27,
.known,
.fast 13 (productValue v119 v197) env32x41,
.known,
.fast 4 v209 env32x59
]

theorem cover47 : RangeProof 43 47 v198.n v213.n :=
  certifiedBlock 43 47 v198 v213.n data47

private def data49 : List Group := [
.fast 1 v209 env32x1,
.fast 2 (productValue v124 v197) env32x3,
.fast 2 (productValue v202 v197) env32x5,
.fast 1 v216 env32x6
]

theorem cover49 : RangeProof 47 49 v213.n v217.n :=
  certifiedBlock 47 49 v213 v217.n data49

private def data53 : List Group := [
.fast 1 v216 env32x1,
.fast 1 (productValue v220 v197) env32x2,
.fast 1 (productValue v193 v197) env32x3,
.fast 2 (productValue v224 v197) env32x5,
.known,
.count 1 (productValue v121 v212),
.fast 2 (productValue v229 v197) env32x9,
.deep 18594267025475980238400 81,
.fast 1 (productValue v153 v212) env32x11,
.known,
.fast 1 v232 env32x13,
.count 1 v232,
.count 1 v232,
.count 1 v232,
.count 1 (productValue v237 v197),
.deep 37188534050951960476800 128,
.fast 1 (productValue v240 v212) env32x19,
.deep 18594267025475980238400 81,
.count 1 v242,
.count 1 v242,
.count 1 v242,
.known,
.fast 3 v243 env32x27,
.count 1 v243,
.count 1 v243,
.known,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.deep 92971335127379901192000 125,
.fast 5 v245 env32x41,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.deep 92971335127379901192000 125,
.count 1 v246,
.count 1 v246,
.count 1 v246,
.count 1 v246
]

theorem cover53 : RangeProof 49 53 v217.n v250.n :=
  certifiedBlock 49 53 v217 v250.n data53

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data59 : List Group := [
.fast 1 v246 env32x1,
.fast 1 (productValue v220 v212) env32x2,
.fast 1 (productValue v193 v212) env32x3,
.fast 2 (productValue v224 v212) env32x5,
.known,
.fast 3 (productValue v229 v212) env32x9,
.fast 2 (productValue v255 v212) env32x11,
.known,
.fast 1 v257 env32x13,
.count 1 v257,
.count 1 v258,
.count 1 v258,
.count 1 v258,
.deep 1970992304700453905270400 128,
.fast 1 (productValue v240 v249) env32x19,
.deep 985496152350226952635200 81,
.count 1 v260,
.count 1 v260,
.count 1 v260,
.known,
.fast 3 v261 env32x27,
.count 1 v261,
.count 1 v261,
.known,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.deep 4927480761751134763176000 125,
.fast 5 v263 env32x41,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.deep 4927480761751134763176000 125,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264
]

theorem cover59 : RangeProof 53 59 v250.n v269.n :=
  certifiedBlock 53 59 v250 v269.n data59

private def data61 : List Group := [
.fast 1 v264 env32x1,
.fast 1 (productValue v220 v249) env32x2,
.fast 1 (productValue v193 v249) env32x3,
.fast 2 (productValue v224 v249) env32x5,
.fast 1 (productValue v273 v249) env32x6,
.fast 3 (productValue v229 v249) env32x9,
.fast 2 (productValue v255 v249) env32x11,
.fast 2 (productValue v277 v249) env32x13,
.count 1 v279,
.count 1 v279,
.count 1 v279,
.fast 3 (productValue v280 v249) env32x19,
.deep 58144272988663390205476800 81,
.count 1 v282,
.count 1 v282,
.fast 5 v284 env32x27,
.count 1 v284,
.count 1 v284,
.known,
.count 1 v285,
.count 1 v285,
.count 1 v285,
.fast 8 v287 env32x41,
.count 1 v287,
.count 1 v287,
.count 1 v287,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 (productValue v294 v249),
.known
]

theorem cover61 : RangeProof 59 61 v269.n v301.n :=
  certifiedBlock 59 61 v269 v301.n data61

private def data64 : List Group := [
.fast 1 (productValue v173 v268) env32x1
]

theorem cover64 : RangeProof 61 64 v301.n v303.n :=
  certifiedBlock 61 64 v301 v303.n data64

private def data67 : List Group := [
.fast 1 (productValue v193 v268) env64x1,
.fast 1 (productValue (productValue v288 v86) v268) env64x2,
.fast 2 (productValue v229 v268) env64x4,
.fast 1 (productValue v255 v268) env64x5,
.fast 3 (productValue v277 v268) env64x8,
.fast 1 (productValue v280 v268) env64x9,
.deep 3546800652308466802534084800 81,
.fast 4 (productValue v283 v268) env64x14,
.known,
.fast 2 (productValue v160 v300) env64x17,
.fast 6 (productValue v286 v268) env64x23,
.fast 6 (productValue v289 v268) env64x29,
.known,
.fast 5 (productValue v173 v300) env64x35,
.fast 9 (productValue v316 v268) env64x44,
.deep 35468006523084668025340848000 128,
.fast 14 (productValue v220 v300) env64x59,
.deep 39014807175393134827874932800 121,
.fast 6 v319 env64x91
]

theorem cover67 : RangeProof 64 67 v303.n v321.n :=
  certifiedBlock 64 67 v303 v321.n data67

private def data71 : List Group := [
.fast 1 v319 env64x1,
.fast 1 (productValue (productValue v201 v236) v300) env64x2,
.fast 2 v324 env64x4,
.fast 4 v325 env64x8,
.fast 1 (productValue v280 v300) env64x9,
.fast 5 v327 env64x14,
.fast 9 v328 env64x23,
.fast 6 v329 env64x29,
.fast 15 v330 env64x44,
.fast 15 v335 env64x59,
.fast 11 v339 env64x91
]

theorem cover71 : RangeProof 67 71 v321.n v342.n :=
  certifiedBlock 67 71 v321 v342.n data71

private def data73 : List Group := [
.fast 1 v339 env64x1,
.fast 1 v344 env64x2,
.fast 2 (productValue v324 v320) env64x4,
.fast 4 (productValue v325 v320) env64x8,
.fast 3 (productValue v351 v320) env64x11,
.fast 3 (productValue v327 v320) env64x14,
.fast 9 (productValue v328 v320) env64x23,
.fast 6 (productValue v329 v320) env64x29,
.fast 15 (productValue v330 v320) env64x44,
.fast 15 (productValue v335 v320) env64x59,
.fast 13 (productValue v339 v320) env64x91
]

theorem cover73 : RangeProof 71 73 v342.n v361.n :=
  certifiedBlock 71 73 v342 v361.n data73

private def data79 : List Group := [
.fast 1 (productValue v363 v320) env64x1,
.fast 1 (productValue v344 v320) env64x2,
.fast 2 (productValue v324 v341) env64x4,
.fast 4 (productValue v368 v320) env64x8,
.fast 3 (productValue v351 v341) env64x11,
.fast 3 (productValue v327 v341) env64x14,
.fast 9 (productValue v328 v341) env64x23,
.fast 6 (productValue (productValue v294 v300) v341) env64x29,
.fast 15 (productValue v330 v341) env64x44,
.fast 15 (productValue v335 v341) env64x59,
.fast 19 (productValue v339 v341) env64x91
]

theorem cover79 : RangeProof 73 79 v361.n v380.n :=
  certifiedBlock 73 79 v361 v380.n data79

private def data81 : List Group := [
.fast 1 (productValue v363 v341) env64x1,
.fast 1 (productValue v344 v341) env64x2
]

theorem cover81 : RangeProof 79 81 v380.n v384.n :=
  certifiedBlock 79 81 v380 v384.n data81

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data83 : List Group := [
.fast 1 (productValue v386 v341) env64x1,
.fast 1 (productValue v392 v341) env64x2,
.fast 2 (productValue v327 v360) env64x4,
.fast 1 (productValue v328 v360) env64x5,
.fast 3 (productValue v329 v360) env64x8,
.fast 3 (productValue v330 v360) env64x11,
.count 1 (productValue (productValue (productValue v390 v236) v300) v360),
.count 1 (productValue v335 v360),
.fast 1 v407 env64x14,
.count 1 v407,
.count 1 v407,
.fast 7 (productValue v339 v360) env64x23,
.count 1 v409,
.count 1 v409,
.fast 4 (productValue v413 v360) env64x29,
.count 1 v417,
.count 1 v417,
.count 1 v417,
.count 1 v417,
.count 1 v422,
.count 1 v422,
.count 1 v422,
.fast 8 v423 env64x44,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.fast 9 (productValue v427 v360) env64x59,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.fast 10 v432 env64x91
]

theorem cover83 : RangeProof 81 83 v384.n v435.n :=
  certifiedBlock 81 83 v384 v435.n data83

private def data89 : List Group := [
.fast 1 v432 env64x1,
.fast 1 (productValue (productValue (productValue v333 v293) v300) v360) env64x2,
.fast 2 (productValue v440 v360) env64x4,
.fast 1 (productValue v328 v379) env64x5,
.fast 3 (productValue v329 v379) env64x8,
.fast 3 (productValue v330 v379) env64x11,
.count 1 v445,
.count 1 v445,
.fast 1 v449 env64x14,
.count 1 v449,
.fast 8 (mulValue v339 v379 128438082648984172330026178330296384000 283115520 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env64x23,
.fast 6 (productValue v413 v379) env64x29,
.count 1 v452,
.count 1 v452,
.count 1 v453,
.count 1 v453,
.count 1 v453,
.fast 10 v454 env64x44,
.count 1 v454,
.count 1 v454,
.count 1 v454,
.fast 12 (productValue v427 v379) env64x59,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.fast 20 v457 env64x91
]

theorem cover89 : RangeProof 83 89 v435.n v460.n :=
  certifiedBlock 83 89 v435 v460.n data89

private def data97 : List Group := [
.fast 1 v457 env64x1,
.fast 1 (productValue (productValue (productValue v404 v293) v300) v379) env64x2,
.fast 2 (productValue v440 v379) env64x4,
.fast 4 (productValue v329 v434) env64x8,
.fast 3 (productValue v330 v434) env64x11,
.fast 3 (productValue v448 v379) env64x14,
.fast 9 (productValue v339 v434) env64x23,
.fast 6 (productValue v413 v434) env64x29,
.count 1 v470,
.count 1 v470,
.count 1 v470,
.fast 12 (productValue v344 v434) env64x44,
.fast 15 (productValue v427 v434) env64x59,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.fast 32 (productValue v386 v434) env64x109
]

theorem cover97 : RangeProof 89 97 v460.n v477.n :=
  certifiedBlock 89 97 v460 v477.n data97

private def data101 : List Group := [
.fast 2 (productValue v368 v434) env64x2,
.fast 3 (productValue v480 v434) env64x5,
.fast 4 (productValue v483 v434) env64x9,
.fast 5 (productValue v448 v434) env64x14,
.fast 9 (productValue v339 v459) env64x23,
.fast 6 (productValue v416 v459) env64x29,
.fast 15 (productValue v344 v459) env64x44,
.fast 15 (productValue v430 v459) env64x59,
.fast 41 (productValue v386 v459) env64x109
]

theorem cover101 : RangeProof 97 101 v477.n v493.n :=
  certifiedBlock 97 101 v477 v493.n data101

private def data103 : List Group := [
.fast 2 (productValue v368 v459) env64x2,
.fast 3 (productValue v480 v459) env64x5,
.fast 4 (productValue v483 v459) env64x9,
.fast 5 (productValue v448 v459) env64x14,
.fast 9 (productValue v502 v459) env64x23,
.fast 6 (productValue v416 v476) env64x29,
.fast 15 (productValue v344 v476) env64x44,
.fast 15 (productValue v430 v476) env64x59,
.fast 43 (productValue v386 v476) env64x109
]

theorem cover103 : RangeProof 101 103 v493.n v510.n :=
  certifiedBlock 101 103 v493 v510.n data103

private def data107 : List Group := [
.fast 2 (productValue v368 v476) env64x2,
.fast 3 (productValue v513 v476) env64x5,
.fast 6 (productValue v517 v476) env64x11,
.fast 12 (productValue v521 v476) env64x23,
.fast 6 (productValue v525 v476) env64x29,
.fast 15 (productValue v344 v492) env64x44,
.fast 15 (productValue v430 v492) env64x59,
.fast 47 (productValue v386 v492) env64x109
]

theorem cover107 : RangeProof 103 107 v510.n v532.n :=
  certifiedBlock 103 107 v510 v532.n data107

private def data109 : List Group := [
.fast 2 (productValue v368 v492) env64x2,
.fast 3 (productValue v513 v492) env64x5,
.fast 6 (productValue v517 v492) env64x11,
.fast 12 (productValue v521 v492) env64x23,
.fast 6 (productValue v525 v492) env64x29,
.fast 15 (mulValue v539 v492 2054221614063184107682218077003539824552559296000 10192158720 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env64x44,
.fast 15 (productValue v430 v509) env64x59,
.fast 49 (productValue v386 v509) env64x109
]

theorem cover109 : RangeProof 107 109 v532.n v545.n :=
  certifiedBlock 107 109 v532 v545.n data109

private def data113 : List Group := [
.fast 2 (productValue v392 v509) env64x2,
.fast 3 (productValue v548 v509) env64x5,
.fast 6 (productValue v517 v509) env64x11,
.fast 12 (productValue v521 v509) env64x23,
.fast 6 (productValue v525 v509) env64x29,
.fast 15 (productValue v539 v509) env64x44,
.fast 15 (productValue v557 v509) env64x59,
.fast 50 (productValue v562 v509) env64x109,
.fast 3 v567 env64x127
]

theorem cover113 : RangeProof 109 113 v545.n v570.n :=
  certifiedBlock 109 113 v545 v570.n data113

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data121 : List Group := [
.fast 2 v567 env64x2,
.fast 3 (productValue v548 v531) env64x5,
.fast 5 (productValue v517 v531) env64x11
]

theorem cover121 : RangeProof 113 121 v570.n v575.n :=
  certifiedBlock 113 121 v570 v575.n data121

private def data125 : List Group := [
.fast 2 (productValue v521 v531) env64x2,
.fast 2 (productValue v579 v531) env64x4
]

theorem cover125 : RangeProof 121 125 v575.n v582.n :=
  certifiedBlock 121 125 v575 v582.n data125

private def data127 : List Group := [
.fast 1 (productValue v562 v531) env64x1,
.fast 1 (productValue v566 v531) env64x2,
.fast 2 (productValue v440 v544) env64x4,
.fast 1 (productValue v513 v544) env64x5,
.count 1 (productValue v548 v544),
.fast 2 (productValue (productValue (productValue (productValue v227 v403) v293) v300) v544) env64x8,
.fast 1 (productValue v483 v544) env64x9,
.fast 2 v593 env64x11,
.count 1 v593,
.count 1 (productValue v596 v544),
.fast 1 v598 env64x14,
.count 1 v598,
.count 1 v598,
.count 1 v602,
.count 1 v602,
.count 1 v602,
.fast 4 (productValue v521 v544) env64x23,
.count 1 v604,
.count 1 v604,
.count 1 v604,
.count 1 v604,
.count 1 (productValue (productValue (productValue (productValue v418 v403) v293) v300) v544),
.fast 1 v612 env64x29,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.fast 2 v615 env64x59,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v628,
.count 1 v628,
.count 1 v628,
.fast 13 v629 env64x109,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633
]

theorem cover127 : RangeProof 125 127 v582.n v636.n :=
  certifiedBlock 125 127 v582 v636.n data127

private def data128 : List Group := [
.fast 1 v633 env64x1
]

theorem cover128 : RangeProof 127 128 v636.n v637.n :=
  certifiedBlock 127 128 v636 v637.n data128

private def data131 : List Group := [
.fast 1 (productValue v639 v544) env128x1,
.fast 1 (productValue v480 v569) env128x2,
.fast 3 (productValue (productValue (productValue (productValue v168 v348) v293) v300) v569) env128x5,
.fast 3 (productValue v596 v569) env128x8,
.fast 9 (productValue v521 v569) env128x17,
.fast 8 (productValue v525 v569) env128x25,
.fast 13 (productValue v579 v569) env128x38,
.fast 13 (productValue v557 v569) env128x51,
.fast 26 (productValue v632 v569) env128x77,
.fast 26 (productValue v653 v569) env128x103,
.fast 26 (productValue (productValue (productValue v656 v293) v300) v569) env128x129,
.fast 1 v663 env128x155
]

theorem cover131 : RangeProof 128 131 v637.n v666.n :=
  certifiedBlock 128 131 v637 v666.n data131

private def data137 : List Group := [
.fast 1 v663 env128x1,
.fast 2 (productValue v669 v569) env128x3,
.fast 2 (productValue v672 v569) env128x5,
.fast 6 (productValue (productValue (productValue v560 v500) v300) v569) env128x11,
.fast 6 (productValue v678 v569) env128x17,
.fast 8 (productValue v525 v635) env128x25,
.fast 13 (productValue v579 v635) env128x38,
.fast 13 (productValue v683 v569) env128x51,
.fast 26 (productValue v632 v635) env128x77,
.fast 26 (productValue v653 v635) env128x103,
.fast 33 (productValue v639 v635) env128x155
]

theorem cover137 : RangeProof 131 137 v666.n v690.n :=
  certifiedBlock 131 137 v666 v690.n data137

private def data139 : List Group := [
.fast 1 (productValue v662 v635) env128x1,
.fast 2 (productValue v669 v635) env128x3,
.fast 4 (productValue v517 v665) env128x7,
.fast 10 (productValue v521 v665) env128x17,
.fast 8 (productValue v525 v665) env128x25,
.fast 13 (productValue v579 v665) env128x38,
.fast 13 (productValue v627 v665) env128x51,
.fast 26 (productValue v632 v665) env128x77,
.fast 26 (productValue v653 v665) env128x103,
.fast 35 (productValue v639 v665) env128x155
]

theorem cover139 : RangeProof 137 139 v690.n v703.n :=
  certifiedBlock 137 139 v690 v703.n data139

private def data149 : List Group := [
.fast 2 (productValue v705 v665) env128x2,
.fast 3 (productValue v672 v665) env128x5,
.fast 6 (productValue v709 v665) env128x11,
.fast 9 (productValue v712 v665) env128x20,
.fast 15 (mulValue v719 v665 617020929774383835965967437375527863876296473493967058821312000 1304596316160 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env128x35,
.fast 16 (productValue v683 v665) env128x51,
.fast 26 (productValue v632 v689) env128x77,
.fast 26 (productValue v653 v689) env128x103,
.fast 45 (productValue v725 v665) env128x155
]

theorem cover149 : RangeProof 139 149 v703.n v729.n :=
  certifiedBlock 139 149 v703 v729.n data149

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data151 : List Group := [
.fast 2 (productValue v705 v689) env128x2,
.fast 3 (productValue v672 v689) env128x5,
.fast 6 (productValue v709 v689) env128x11,
.fast 9 (productValue v712 v689) env128x20,
.fast 15 (productValue v719 v689) env128x35,
.fast 16 (productValue v736 v689) env128x51,
.fast 26 (productValue v739 v689) env128x77,
.fast 39 (productValue v566 v702) env128x116,
.fast 34 (productValue v662 v702) env128x155
]

theorem cover151 : RangeProof 149 151 v729.n v745.n :=
  certifiedBlock 149 151 v729 v745.n data151

private def data157 : List Group := [
.fast 2 (productValue v705 v702) env128x2,
.fast 3 (productValue v672 v702) env128x5,
.fast 6 (productValue v709 v702) env128x11,
.fast 9 (productValue (mulValue (productValue v446 v717) v300 98293905197685463885348105696320000 74649600 (by decide +kernel) (by decide +kernel) (by decide +kernel)) v702) env128x20,
.fast 15 (productValue v756 v702) env128x35,
.fast 16 (productValue v736 v702) env128x51,
.fast 26 (productValue v739 v702) env128x77,
.fast 39 (productValue v566 v728) env128x116,
.fast 39 (productValue v662 v728) env128x155,
.fast 1 (productValue v705 v728) env128x187
]

theorem cover157 : RangeProof 151 157 v745.n v765.n :=
  certifiedBlock 151 157 v745 v765.n data157

private def data163 : List Group := [
.fast 2 (productValue v767 v702) env128x2,
.fast 5 (productValue v770 v702) env128x7,
.fast 10 (productValue v678 v728) env128x17,
.fast 18 (productValue v719 v728) env128x35,
.fast 36 (productValue v562 v744) env128x71,
.fast 45 (productValue v566 v744) env128x116,
.fast 39 (productValue v778 v728) env128x155,
.fast 7 v780 env128x187
]

theorem cover163 : RangeProof 157 163 v765.n v783.n :=
  certifiedBlock 157 163 v765 v783.n data163

private def data167 : List Group := [
.fast 2 v780 env128x2,
.fast 5 (productValue v770 v728) env128x7,
.fast 10 (productValue v678 v744) env128x17,
.fast 18 (productValue v756 v744) env128x35,
.fast 36 (productValue (productValue (productValue (productValue v227 v559) v717) v300) v744) env128x71,
.fast 84 (productValue v725 v744) env128x155,
.fast 11 (productValue v767 v744) env128x187
]

theorem cover167 : RangeProof 163 167 v783.n v795.n :=
  certifiedBlock 163 167 v783 v795.n data167

private def data169 : List Group := [
.fast 2 (productValue v797 v744) env128x2,
.fast 5 (productValue v770 v744) env128x7,
.fast 5 (productValue v678 v764) env128x17
]

theorem cover169 : RangeProof 167 169 v795.n v803.n :=
  certifiedBlock 167 169 v795 v803.n data169

private def data173 : List Group := [
.fast 2 (productValue v719 v764) env128x2,
.fast 3 (productValue v739 v764) env128x5,
.fast 6 (productValue v807 v764) env128x11,
.fast 9 (productValue v797 v764) env128x20,
.fast 15 (productValue v812 v764) env128x35,
.fast 16 (productValue v770 v764) env128x51,
.fast 26 (productValue v709 v782) env128x77,
.count 1 v821,
.count 1 v821,
.count 1 v821,
.count 1 v821,
.fast 22 (productValue v823 v782) env128x103,
.fast 26 (productValue v712 v782) env128x129,
.fast 26 (productValue v827 v782) env128x155,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.fast 10 v834 env128x187
]

theorem cover173 : RangeProof 169 173 v803.n v837.n :=
  certifiedBlock 169 173 v803 v837.n data173

private def data179 : List Group := [
.fast 2 v834 env128x2,
.fast 3 (productValue v739 v782) env128x5,
.fast 6 (productValue v807 v782) env128x11,
.fast 9 (mulValue v797 v782 81183352519859280272488847994608368743300839807701455550206340472074921728000 116891829927936 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env128x20,
.fast 15 (productValue v812 v782) env128x35,
.fast 16 (productValue v770 v782) env128x51,
.fast 26 (productValue v709 v794) env128x77,
.count 1 (productValue v820 v794),
.fast 25 (productValue v823 v794) env128x103,
.fast 26 (productValue v712 v794) env128x129,
.fast 26 (productValue v827 v794) env128x155,
.count 1 (productValue v832 v794),
.fast 22 v849 env128x187
]

theorem cover179 : RangeProof 173 179 v837.n v852.n :=
  certifiedBlock 173 179 v837 v852.n data179

private def data181 : List Group := [
.fast 2 v849 env128x2,
.fast 3 (productValue v739 v794) env128x5,
.fast 6 (productValue v807 v794) env128x11,
.fast 9 (productValue v797 v794) env128x20,
.fast 15 (productValue v812 v794) env128x35,
.fast 16 (productValue v860 v794) env128x51,
.fast 26 (productValue v709 v836) env128x77,
.fast 26 (productValue v823 v836) env128x103,
.fast 52 (mulValue v869 v794 129927190428658123136095693811371143476257719042242204486809397397183239315520000 313103115878400 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env128x155,
.fast 25 v871 env128x187
]

theorem cover181 : RangeProof 179 181 v852.n v874.n :=
  certifiedBlock 179 181 v852 v874.n data181

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data191 : List Group := [
.fast 2 v871 env128x2,
.fast 3 (productValue v739 v836) env128x5,
.fast 6 (productValue v807 v836) env128x11,
.fast 9 (productValue v797 v836) env128x20,
.fast 15 (productValue v879 v836) env128x35,
.fast 16 (productValue v860 v836) env128x51,
.fast 26 (productValue v884 v836) env128x77,
.fast 39 (productValue v888 v836) env128x116,
.fast 39 (productValue v891 v836) env128x155,
.fast 35 (productValue v719 v851) env128x219
]

theorem cover191 : RangeProof 181 191 v874.n v896.n :=
  certifiedBlock 181 191 v874 v896.n data191

private def data193 : List Group := [
.fast 2 (productValue v756 v851) env128x2,
.fast 3 (productValue v739 v851) env128x5,
.fast 6 (productValue v778 v851) env128x11,
.fast 12 (productValue (productValue (productValue v660 v717) v300) v851) env128x23,
.fast 28 (productValue v770 v851) env128x51,
.fast 26 (productValue v884 v851) env128x77,
.fast 39 (productValue v888 v851) env128x116,
.fast 39 (productValue v827 v873) env128x155,
.fast 37 (productValue v910 v851) env128x219
]

theorem cover193 : RangeProof 191 193 v896.n v914.n :=
  certifiedBlock 191 193 v896 v914.n data193

private def data197 : List Group := [
.fast 2 (productValue v916 v851) env128x2,
.fast 5 (productValue v919 v851) env128x7,
.fast 10 (productValue v767 v873) env128x17,
.fast 18 (productValue v879 v873) env128x35,
.fast 36 (productValue v925 v873) env128x71,
.fast 45 (productValue v888 v873) env128x116,
.fast 39 (productValue v827 v895) env128x155,
.fast 41 (productValue v933 v873) env128x219
]

theorem cover197 : RangeProof 193 197 v914.n v937.n :=
  certifiedBlock 193 197 v914 v937.n data197

private def data199 : List Group := [
.fast 2 (productValue v916 v873) env128x2,
.fast 5 (productValue v919 v873) env128x7,
.fast 10 (productValue v767 v895) env128x17,
.fast 18 (productValue v879 v895) env128x35,
.fast 36 (productValue v925 v895) env128x71,
.fast 45 (productValue v888 v895) env128x116,
.fast 39 (productValue v827 v913) env128x155,
.fast 43 (productValue v933 v895) env128x219
]

theorem cover199 : RangeProof 197 199 v937.n v948.n :=
  certifiedBlock 197 199 v937 v948.n data199

private def data211 : List Group := [
.fast 2 (productValue v950 v895) env128x2,
.fast 5 (productValue v919 v895) env128x7,
.fast 10 (productValue v767 v913) env128x17,
.fast 18 (productValue v879 v913) env128x35,
.fast 36 (productValue v925 v913) env128x71,
.fast 45 (productValue v888 v913) env128x116,
.fast 39 (productValue v827 v936) env128x155,
.fast 55 (productValue v933 v913) env128x219
]

theorem cover211 : RangeProof 199 211 v948.n v961.n :=
  certifiedBlock 199 211 v948 v961.n data211

private def data223 : List Group := [
.fast 2 (productValue v950 v913) env128x2,
.fast 5 (productValue v919 v913) env128x7,
.fast 13 (productValue v797 v936) env128x20,
.fast 31 (productValue v770 v936) env128x51,
.fast 26 (productValue v884 v936) env128x77,
.fast 78 (productValue v969 v936) env128x155,
.fast 67 (productValue v916 v936) env128x251
]

theorem cover223 : RangeProof 211 223 v961.n v974.n :=
  certifiedBlock 211 223 v961 v974.n data223

private def data227 : List Group := [
.fast 3 (productValue v976 v936) env128x3,
.fast 8 (productValue v979 v936) env128x11,
.fast 24 (productValue v812 v947) env128x35,
.fast 42 (productValue v884 v947) env128x77,
.fast 78 (productValue v969 v947) env128x155,
.fast 71 (productValue v916 v947) env128x251
]

theorem cover227 : RangeProof 223 227 v974.n v987.n :=
  certifiedBlock 223 227 v974 v987.n data227

private def data229 : List Group := [
.fast 3 (productValue v976 v947) env128x3,
.fast 8 (productValue v979 v947) env128x11,
.fast 24 (productValue v991 v947) env128x35,
.fast 42 (productValue v884 v960) env128x77,
.fast 78 (productValue v891 v960) env128x155,
.fast 73 (productValue v950 v960) env128x251
]

theorem cover229 : RangeProof 227 229 v987.n v998.n :=
  certifiedBlock 227 229 v987 v998.n data229

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data233 : List Group := [
.fast 3 (productValue v1000 v960) env128x3,
.fast 8 (productValue v979 v960) env128x11,
.fast 24 (productValue v1004 v960) env128x35,
.fast 42 (productValue v884 v973) env128x77,
.fast 78 (productValue v891 v973) env128x155,
.fast 77 (productValue v950 v973) env128x251
]

theorem cover233 : RangeProof 229 233 v998.n v1011.n :=
  certifiedBlock 229 233 v998 v1011.n data233

private def data239 : List Group := [
.fast 3 (productValue v1000 v973) env128x3,
.fast 8 (productValue v979 v973) env128x11,
.fast 24 (productValue v1004 v973) env128x35,
.fast 42 (productValue v884 v986) env128x77,
.fast 78 (productValue v891 v986) env128x155,
.fast 83 (productValue v950 v986) env128x251
]

theorem cover239 : RangeProof 233 239 v1011.n v1020.n :=
  certifiedBlock 233 239 v1011 v1020.n data239

private def data241 : List Group := [
.fast 5 (productValue v1022 v986) env128x5,
.fast 15 (productValue v1025 v986) env128x20,
.fast 31 (productValue (productValue v1028 v300) v986) env128x51,
.fast 65 (productValue v888 v997) env128x116,
.fast 124 (productValue v916 v997) env128x251
]

theorem cover241 : RangeProof 239 241 v1020.n v1035.n :=
  certifiedBlock 239 241 v1020 v1035.n data241

private def data243 : List Group := [
.fast 2 (productValue v1022 v997) env128x2
]

theorem cover243 : RangeProof 241 243 v1035.n v1037.n :=
  certifiedBlock 241 243 v1035 v1037.n data243

private def data251 : List Group := [
.fast 3 (productValue v979 v997) env128x3,
.fast 8 (productValue (productValue v1042 v300) v997) env128x11,
.fast 12 (productValue v884 v1010) env128x23,
.fast 28 (productValue v891 v1010) env128x51,
.fast 26 (productValue v1051 v1010) env128x77,
.fast 78 (productValue v1022 v1010) env128x155,
.fast 95 (productValue (productValue (productValue v886 v1049) v300) v1010) env128x251
]

theorem cover251 : RangeProof 243 251 v1037.n v1059.n :=
  certifiedBlock 243 251 v1037 v1059.n data251

private def data256 : List Group := [
.fast 1 (productValue v979 v1010) env128x1
]

theorem cover256 : RangeProof 251 256 v1059.n v1061.n :=
  certifiedBlock 251 256 v1059 v1061.n data256

private def data257 : List Group := [
.fast 3 (productValue v1025 v1010) env256x3,
.fast 8 (productValue v1067 v1010) env256x11,
.fast 16 (productValue v891 v1019) env256x27,
.fast 40 (productValue v976 v1019) env256x67,
.fast 72 (productValue v919 v1019) env256x139,
.fast 98 (productValue v979 v1019) env256x237,
.fast 19 v1073 env256x269
]

theorem cover257 : RangeProof 256 257 v1061.n v1076.n :=
  certifiedBlock 256 257 v1061 v1076.n data257

private def data263 : List Group := [
.fast 3 v1073 env256x3,
.fast 8 (productValue v1067 v1019) env256x11,
.fast 22 (productValue v1082 v1019) env256x33,
.fast 50 (productValue v1022 v1034) env256x83,
.fast 120 (productValue v1086 v1034) env256x203,
.fast 59 (productValue v1025 v1034) env256x269
]

theorem cover263 : RangeProof 257 263 v1076.n v1091.n :=
  certifiedBlock 257 263 v1076 v1091.n data263

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data269 : List Group := [
.fast 3 (productValue v1096 v1034) env256x3,
.fast 10 (productValue v1100 v1034) env256x13,
.fast 28 (productValue v910 v1058) env256x41,
.fast 42 (productValue (productValue (productValue v754 v867) v300) v1058) env256x83,
.fast 120 (productValue v1086 v1058) env256x203,
.fast 65 (productValue v1025 v1058) env256x269
]

theorem cover269 : RangeProof 263 269 v1091.n v1110.n :=
  certifiedBlock 263 269 v1091 v1110.n data269

private def data271 : List Group := [
.fast 3 (productValue v1113 v1058) env256x3,
.fast 10 (productValue v1116 v1058) env256x13,
.fast 28 (productValue v1119 v1058) env256x41,
.fast 60 (productValue v1121 v1058) env256x101,
.fast 136 (productValue v979 v1075) env256x237,
.fast 33 (productValue v1096 v1075) env256x301
]

theorem cover271 : RangeProof 269 271 v1110.n v1127.n :=
  certifiedBlock 269 271 v1110 v1127.n data271

private def data277 : List Group := [
.fast 5 (productValue v991 v1075) env256x5,
.fast 15 (productValue v1130 v1075) env256x20,
.fast 47 (productValue v1051 v1090) env256x67,
.fast 136 (productValue v1086 v1090) env256x203,
.fast 73 (productValue v1025 v1090) env256x301
]

theorem cover277 : RangeProof 271 277 v1127.n v1137.n :=
  certifiedBlock 271 277 v1127 v1137.n data277

private def data281 : List Group := [
.fast 5 (productValue v991 v1090) env256x5,
.fast 15 (productValue v1130 v1090) env256x20,
.fast 47 (mulValue v976 v1109 472980662802962096557714374684864249070457494930530716674048875638746753264501907775722489643676411755628528088438045760000 95757787076965171200 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x67,
.fast 136 (productValue v1086 v1109) env256x203,
.fast 77 (productValue v1025 v1109) env256x301
]

theorem cover281 : RangeProof 277 281 v1137.n v1145.n :=
  certifiedBlock 277 281 v1137 v1145.n data281

private def data283 : List Group := [
.fast 5 (productValue v991 v1109) env256x5,
.fast 15 (productValue (productValue v1148 v300) v1109) env256x20,
.fast 47 (productValue v976 v1126) env256x67,
.fast 136 (productValue v1086 v1126) env256x203,
.fast 79 (productValue v1096 v1126) env256x301
]

theorem cover283 : RangeProof 281 283 v1145.n v1156.n :=
  certifiedBlock 281 283 v1145 v1156.n data283

private def data289 : List Group := [
.fast 5 (productValue v1004 v1126) env256x5,
.fast 11 (productValue (productValue v1159 v300) v1126) env256x16
]

theorem cover289 : RangeProof 283 289 v1156.n v1162.n :=
  certifiedBlock 283 289 v1156 v1162.n data289

private def data293 : List Group := [
.fast 3 (productValue v1163 v1126) env256x3,
.fast 8 (productValue v1086 v1136) env256x11,
.fast 16 (productValue v1096 v1136) env256x27,
.fast 40 (productValue v1170 v1136) env256x67,
.fast 72 (productValue v1172 v1136) env256x139,
.fast 98 (productValue v1082 v1136) env256x237,
.fast 55 (productValue v1176 v1136) env256x301
]

theorem cover293 : RangeProof 289 293 v1162.n v1180.n :=
  certifiedBlock 289 293 v1162 v1180.n data293

private def data307 : List Group := [
.fast 3 (productValue v1163 v1136) env256x3,
.fast 8 (productValue v1086 v1144) env256x11,
.fast 16 (productValue v1096 v1144) env256x27,
.fast 40 (productValue v1170 v1144) env256x67,
.fast 72 (productValue v1172 v1144) env256x139,
.fast 98 (productValue v1082 v1144) env256x237,
.fast 69 (productValue v1176 v1144) env256x333
]

theorem cover307 : RangeProof 293 307 v1180.n v1190.n :=
  certifiedBlock 293 307 v1180 v1190.n data307

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data311 : List Group := [
.fast 3 (productValue (productValue v1191 v300) v1144) env256x3,
.fast 8 (productValue (productValue v1066 v1081) v1144) env256x11,
.fast 16 (productValue v1113 v1155) env256x27,
.fast 40 (productValue v1170 v1155) env256x67,
.fast 100 (productValue v1130 v1155) env256x167,
.fast 143 (productValue v1119 v1155) env256x333
]

theorem cover311 : RangeProof 307 311 v1190.n v1202.n :=
  certifiedBlock 307 311 v1190 v1202.n data311

private def data313 : List Group := [
.fast 3 (productValue v976 v1179) env256x3,
.fast 10 (productValue v979 v1179) env256x13,
.fast 28 (productValue v1004 v1179) env256x41,
.fast 60 (productValue v1100 v1179) env256x101,
.fast 102 (productValue v1208 v1179) env256x203,
.fast 109 (productValue v1176 v1179) env256x333
]

theorem cover313 : RangeProof 311 313 v1202.n v1213.n :=
  certifiedBlock 311 313 v1202 v1213.n data313

private def data317 : List Group := [
.fast 3 (productValue v976 v1189) env256x3,
.fast 10 (productValue v979 v1189) env256x13,
.fast 28 (productValue v1004 v1189) env256x41,
.fast 77 (productValue v1116 v1189) env256x118,
.fast 119 (productValue v1082 v1189) env256x237,
.fast 79 (productValue v1163 v1189) env256x333
]

theorem cover317 : RangeProof 313 317 v1213.n v1222.n :=
  certifiedBlock 313 317 v1213 v1222.n data317

private def data331 : List Group := [
.fast 4 (productValue (productValue v1224 v300) v1189) env256x4,
.fast 9 (mulValue (productValue (productValue v1227 v867) v1081) v1189 412455616288739075783223811927910117215936536296971435451527756809704684893677301385784773481370117761722016517835741955462764054839011840000 14938214784006566707200 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x13,
.fast 28 (productValue v1004 v1201) env256x41,
.fast 77 (productValue v1116 v1201) env256x118,
.fast 119 (productValue v1082 v1201) env256x237,
.fast 93 (productValue v1163 v1201) env256x333
]

theorem cover331 : RangeProof 317 331 v1222.n v1237.n :=
  certifiedBlock 317 331 v1222 v1237.n data331

private def data337 : List Group := [
.fast 5 (productValue v1238 v1201) env256x5,
.fast 15 (productValue v1240 v1212) env256x20,
.fast 47 (productValue v1170 v1212) env256x67,
.fast 100 (productValue v1130 v1212) env256x167,
.fast 169 (productValue v1176 v1212) env256x367
]

theorem cover337 : RangeProof 331 337 v1237.n v1247.n :=
  certifiedBlock 331 337 v1237 v1247.n data337

private def data343 : List Group := [
.fast 5 (productValue v1238 v1212) env256x5,
.fast 1 (productValue v1240 v1221) env256x6
]

theorem cover343 : RangeProof 337 343 v1247.n v1250.n :=
  certifiedBlock 337 343 v1247 v1250.n data343

private def data347 : List Group := [
.fast 3 (productValue v1025 v1221) env256x3,
.fast 8 (productValue v1256 v1212) env256x11,
.fast 16 (productValue v1258 v1212) env256x27,
.fast 28 (mulValue v1163 v1221 1818206350982446961386762100180863112746834078589097238549586722666755050841265395281210537712007515047077154640704575349583421960098782237790720000 95604574617642026926080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x55,
.fast 46 (productValue v1121 v1221) env256x101,
.fast 66 (productValue (productValue v1028 v1081) v1221) env256x167,
.fast 70 (productValue v1264 v1221) env256x237,
.fast 109 (productValue v1266 v1221) env256x367
]

theorem cover347 : RangeProof 343 347 v1250.n v1270.n :=
  certifiedBlock 343 347 v1250 v1270.n data347

private def data349 : List Group := [
.fast 3 (productValue v1271 v1221) env256x3,
.fast 8 (productValue v1256 v1221) env256x11,
.fast 16 (productValue v1258 v1221) env256x27,
.fast 28 (productValue v1163 v1236) env256x55,
.fast 46 (productValue v1121 v1236) env256x101,
.fast 66 (productValue (productValue (productValue v1223 v867) v1081) v1236) env256x167,
.fast 70 (productValue v1264 v1236) env256x237,
.fast 111 (productValue v1266 v1236) env256x367
]

theorem cover349 : RangeProof 347 349 v1270.n v1284.n :=
  certifiedBlock 347 349 v1270 v1284.n data349

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data353 : List Group := [
.fast 3 (productValue v1271 v1236) env256x3,
.fast 8 (productValue v1256 v1236) env256x11,
.fast 16 (productValue (productValue v1287 v300) v1246) env256x27,
.fast 28 (mulValue v1163 v1246 202815463833039011201809151988874737637571100964378029668490750153308525656190631047433191850161302280956315368706673266519981969383138862278841443840000 382418298470568107704320 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x55,
.fast 46 (productValue v1121 v1246) env256x101,
.fast 102 (productValue v1293 v1246) env256x203,
.fast 149 (productValue (productValue v1296 v300) v1246) env256x367
]

theorem cover353 : RangeProof 349 353 v1284.n v1301.n :=
  certifiedBlock 349 353 v1284 v1301.n data353

private def data359 : List Group := [
.fast 3 (productValue v1302 v1246) env256x3,
.fast 8 (productValue v1306 v1246) env256x11,
.fast 16 (productValue v1310 v1246) env256x27,
.fast 28 (productValue v1312 v1246) env256x55,
.fast 46 (productValue (productValue (productValue (productValue v1314 v559) v1111) v1255) v1246) env256x101,
.fast 102 (productValue v1293 v1269) env256x203,
.fast 155 (mulValue v1266 v1269 580609969088032429317979149856151155171956669285773204433471895001383981822259729031039369969049268104807691821765028893730078382851580777988753343352960000 986162938180512629391360 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x367
]

theorem cover359 : RangeProof 353 359 v1301.n v1323.n :=
  certifiedBlock 353 359 v1301 v1323.n data359

private def data361 : List Group := [
.fast 3 (productValue v1302 v1269) env256x3,
.fast 10 (productValue v1326 v1269) env256x13,
.fast 5 (productValue v1329 v1283) env256x19
]

theorem cover361 : RangeProof 359 361 v1323.n v1331.n :=
  certifiedBlock 359 361 v1323 v1331.n data361

private def data367 : List Group := [
.fast 2 (productValue v1332 v1269) env256x2,
.fast 4 (productValue (productValue v1336 v300) v1283) env256x6,
.fast 7 (productValue v1264 v1283) env256x13,
.fast 14 (productValue v1271 v1283) env256x27,
.fast 14 (productValue v1342 v1283) env256x41,
.fast 26 (productValue v1344 v1283) env256x67,
.fast 16 (productValue v1256 v1283) env256x83,
.fast 35 (productValue v1347 v1283) env256x118,
.fast 21 (mulValue v1349 v1283 2284225183841244673742260517197708853747417892728283745005720884370899381576373821231569070434597829682150697388973035491369352008753182704385571789722063360000 2622296903798181309972480 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x139,
.fast 28 (productValue v1351 v1283) env256x167,
.fast 36 (productValue v1353 v1283) env256x203,
.count 1 v1357,
.count 1 v1357,
.fast 4 (productValue (productValue v1099 v1255) v1283) env256x209,
.fast 28 (productValue v1310 v1283) env256x237,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.fast 82 (productValue v1329 v1300) env256x335,
.fast 31 v1364 env256x367
]

theorem cover367 : RangeProof 361 367 v1331.n v1367.n :=
  certifiedBlock 361 367 v1331 v1367.n data367

private def data373 : List Group := [
.fast 2 v1364 env256x2,
.fast 4 (productValue v1370 v1283) env256x6,
.fast 7 (productValue v1264 v1300) env256x13,
.fast 14 (productValue v1271 v1300) env256x27,
.fast 14 (productValue v1342 v1300) env256x41,
.fast 26 (productValue v1344 v1300) env256x67,
.fast 16 (productValue v1306 v1300) env256x83,
.fast 35 (productValue v1347 v1300) env256x118,
.fast 21 (productValue v1349 v1300) env256x139,
.fast 28 (productValue v1351 v1300) env256x167,
.fast 36 (mulValue v1208 v1322 1180646293510991305696214287798314626991968594812587821908320317260059556996410966879993915268304809337571014352293750298799556022301042057977520918856947407360000 5438838022692524198461440 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x203,
.fast 34 (productValue v1310 v1300) env256x237,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.fast 87 (productValue v1329 v1322) env256x335,
.fast 37 v1384 env256x399
]

theorem cover373 : RangeProof 367 373 v1367.n v1387.n :=
  certifiedBlock 367 373 v1367 v1387.n data373

private def data379 : List Group := [
.fast 2 v1384 env256x2,
.fast 4 (productValue v1370 v1300) env256x6,
.fast 7 (productValue v1264 v1322) env256x13,
.fast 14 (productValue v1271 v1322) env256x27,
.fast 14 (productValue v1391 v1322) env256x41,
.fast 26 (productValue v1344 v1322) env256x67,
.fast 34 (productValue v1326 v1322) env256x101,
.fast 38 (productValue v1396 v1322) env256x139,
.fast 64 (productValue v1353 v1322) env256x203,
.fast 34 v1399 env256x237,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.fast 91 (productValue v1329 v1366) env256x335,
.fast 43 (productValue v1332 v1322) env256x399
]

theorem cover379 : RangeProof 373 379 v1387.n v1404.n :=
  certifiedBlock 373 379 v1387 v1404.n data379

private def data383 : List Group := [
.fast 2 (productValue v1405 v1322) env256x2,
.fast 4 (productValue v1370 v1322) env256x6,
.fast 7 (productValue v1264 v1366) env256x13,
.fast 14 (productValue v1271 v1366) env256x27,
.fast 14 (mulValue v1391 v1366 26559148197065583713336527405647364079136898254020559398568944129629311123988422241064797666787564363125419373520136403454579585257217025635093005180992901974034560000 17750932887249227329044480 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x41,
.fast 26 (productValue v1344 v1366) env256x67,
.fast 34 (productValue v1326 v1366) env256x101,
.fast 38 (productValue v1396 v1366) env256x139,
.fast 64 (productValue v1353 v1366) env256x203,
.fast 34 v1415 env256x237,
.count 1 v1415,
.count 1 v1415,
.count 1 v1415,
.fast 95 (productValue v1329 v1386) env256x335,
.fast 47 (productValue v1332 v1366) env256x399
]

theorem cover383 : RangeProof 379 383 v1404.n v1420.n :=
  certifiedBlock 379 383 v1404 v1420.n data383

private def data389 : List Group := [
.fast 3 (productValue (productValue v1159 v1255) v1366) env256x3,
.fast 6 (productValue v1423 v1366) env256x9,
.fast 11 (productValue v1266 v1386) env256x20,
.fast 21 (productValue (productValue v1328 v1081) v1386) env256x41,
.fast 26 (productValue v1344 v1386) env256x67,
.fast 34 (productValue v1326 v1386) env256x101,
.fast 38 (productValue v1396 v1386) env256x139,
.fast 64 (productValue v1353 v1386) env256x203,
.fast 34 (productValue v1361 v1386) env256x237,
.fast 98 (productValue v1437 v1386) env256x335,
.fast 53 (productValue v1332 v1386) env256x399
]

theorem cover389 : RangeProof 383 389 v1420.n v1442.n :=
  certifiedBlock 383 389 v1420 v1442.n data389

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data397 : List Group := [
.fast 3 (productValue v1312 v1386) env256x3,
.fast 6 (productValue v1423 v1386) env256x9,
.fast 11 (productValue v1446 v1386) env256x20,
.fast 21 (productValue (productValue v1296 v1255) v1386) env256x41,
.fast 26 (productValue v1452 v1386) env256x67,
.fast 34 (productValue (productValue v1042 v1255) v1403) env256x101,
.fast 38 (productValue v1349 v1403) env256x139,
.fast 64 (productValue v1353 v1403) env256x203,
.fast 34 (productValue v1361 v1403) env256x237,
.fast 98 (productValue v1437 v1403) env256x335,
.fast 61 (productValue v1405 v1403) env256x399
]

theorem cover397 : RangeProof 389 397 v1442.n v1463.n :=
  certifiedBlock 389 397 v1442 v1463.n data397

private def data401 : List Group := [
.fast 3 (productValue v1312 v1403) env256x3,
.fast 6 (productValue v1423 v1403) env256x9,
.fast 18 (productValue v1466 v1403) env256x27,
.fast 28 (productValue v1470 v1403) env256x55,
.fast 28 (productValue v1256 v1419) env256x83,
.fast 35 (productValue (productValue (productValue v1227 v1111) v1081) v1419) env256x118,
.fast 49 (productValue v1351 v1419) env256x167,
.fast 36 (productValue v1356 v1419) env256x203,
.fast 34 (productValue v1361 v1419) env256x237,
.fast 98 (productValue v1437 v1419) env256x335,
.fast 65 (productValue v1405 v1419) env256x431
]

theorem cover401 : RangeProof 397 401 v1463.n v1483.n :=
  certifiedBlock 397 401 v1463 v1483.n data401

private def data409 : List Group := [
.fast 3 (productValue v1312 v1419) env256x3,
.fast 8 (productValue v1486 v1419) env256x11,
.fast 16 (productValue v1271 v1441) env256x27,
.fast 28 (productValue v1491 v1419) env256x55,
.fast 46 (productValue v1496 v1419) env256x101,
.fast 38 (productValue v1501 v1419) env256x139,
.fast 64 (productValue v1505 v1419) env256x203,
.fast 34 (productValue v1361 v1441) env256x237,
.fast 171 (productValue v1508 v1441) env256x431
]

theorem cover409 : RangeProof 401 409 v1483.n v1512.n :=
  certifiedBlock 401 409 v1483 v1512.n data409

private def data419 : List Group := [
.fast 3 (productValue v1312 v1441) env256x3,
.fast 8 (productValue v1486 v1441) env256x11,
.fast 16 (productValue (productValue v1516 v1255) v1441) env256x27,
.fast 28 (productValue v1491 v1441) env256x55,
.fast 46 (productValue v1496 v1441) env256x101,
.fast 38 (productValue v1501 v1441) env256x139,
.fast 64 (productValue v1505 v1441) env256x203,
.fast 34 (productValue v1361 v1462) env256x237,
.fast 181 (productValue v1508 v1462) env256x431
]

theorem cover419 : RangeProof 409 419 v1512.n v1527.n :=
  certifiedBlock 409 419 v1512 v1527.n data419

private def data421 : List Group := [
.fast 3 (mulValue v1529 v1462 4097655100526007800590618295668724102384233651467789275633580517060079470703205561497364239110325077791849580756662508388097941552189251036731428776002542857488808074966321615360000 795624305033877825603502080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x3,
.fast 8 (productValue (productValue v1305 v1255) v1462) env256x11,
.fast 16 (productValue (productValue v1309 v1255) v1462) env256x27,
.fast 28 (productValue v1537 v1462) env256x55,
.fast 46 (productValue (productValue v1540 v1255) v1462) env256x101,
.fast 66 (productValue v1546 v1462) env256x167,
.fast 70 (productValue v1361 v1482) env256x237,
.fast 183 (productValue v1508 v1482) env256x431
]

theorem cover421 : RangeProof 419 421 v1527.n v1552.n :=
  certifiedBlock 419 421 v1527 v1552.n data421

private def data431 : List Group := [
.fast 3 (productValue v1529 v1482) env256x3,
.fast 10 (productValue v1554 v1482) env256x13,
.fast 20 (productValue v1558 v1482) env256x33,
.fast 34 (mulValue v1452 v1482 54856254443457172428306743420646979264179824561503479907354965515848759277258590514587099076102024199109749995185000229601095166161054162686655190430986657204631324962976062769812480000 2409823616208379952549068800 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x67,
.fast 51 (productValue v1565 v1482) env256x118,
.fast 85 (productValue v1568 v1482) env256x203,
.fast 132 (productValue v1437 v1511) env256x335,
.fast 95 (productValue v1312 v1511) env256x431
]

theorem cover431 : RangeProof 421 431 v1552.n v1574.n :=
  certifiedBlock 421 431 v1552 v1574.n data431

private def data433 : List Group := [
.fast 3 (productValue v1579 v1482) env256x3,
.fast 10 (productValue v1554 v1511) env256x13,
.fast 20 (productValue v1558 v1511) env256x33,
.fast 34 (productValue (productValue (productValue v1583 v1111) v1255) v1511) env256x67,
.fast 51 (productValue v1588 v1511) env256x118,
.fast 85 (mulValue v1505 v1511 84135780252652438211915467721417304446435805921205962307905678359933034541495363201747963207971479615384579055114994102150679711099516822020657398323525785487603294661964536273199891200000 5577020368939393604470702080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x203,
.fast 229 (productValue v1592 v1511) env256x459
]

theorem cover433 : RangeProof 431 433 v1574.n v1596.n :=
  certifiedBlock 431 433 v1574 v1596.n data433

private def data439 : List Group := [
.fast 3 (productValue v1579 v1511) env256x3,
.fast 10 (productValue v1554 v1526) env256x13,
.fast 28 (productValue (productValue v1436 v1255) v1526) env256x41,
.fast 42 (productValue v1603 v1526) env256x83,
.fast 56 (productValue v1501 v1526) env256x139,
.fast 98 (productValue v1607 v1526) env256x237,
.fast 201 (productValue v1332 v1551) env256x459
]

theorem cover439 : RangeProof 433 439 v1596.n v1612.n :=
  certifiedBlock 433 439 v1596 v1612.n data439

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data443 : List Group := [
.fast 5 (productValue v1613 v1551) env256x5,
.fast 14 (productValue v1617 v1551) env256x19,
.fast 36 (productValue v1470 v1551) env256x55,
.fast 63 (mulValue v1565 v1551 7915449333753406639009960848314821913091642521970565624081202003740707925378794972493407446358912550759586325729722583800148133524396622873398370350331533351588124573373803858163300057487360000 20655630996071828164706304000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x118,
.fast 85 (productValue v1505 v1551) env256x203,
.fast 239 (productValue v1592 v1551) env256x459
]

theorem cover443 : RangeProof 439 443 v1612.n v1625.n :=
  certifiedBlock 439 443 v1612 v1625.n data443

private def data449 : List Group := [
.fast 5 (productValue v1613 v1573) env256x5,
.fast 14 (productValue v1617 v1573) env256x19,
.fast 36 (productValue v1470 v1573) env256x55,
.fast 63 (productValue v1565 v1573) env256x118,
.fast 85 (productValue v1631 v1573) env256x203,
.fast 245 (productValue v1592 v1573) env256x459
]

theorem cover449 : RangeProof 443 449 v1625.n v1636.n :=
  certifiedBlock 443 449 v1625 v1636.n data449

private def data457 : List Group := [
.fast 5 (productValue v1613 v1595) env256x5,
.fast 14 (productValue v1638 v1573) env256x19,
.fast 36 (productValue v1491 v1595) env256x55,
.fast 63 (productValue v1565 v1595) env256x118,
.fast 85 (productValue (productValue v1305 v1578) v1595) env256x203,
.fast 253 (productValue (productValue v1645 v1255) v1595) env256x459
]

theorem cover457 : RangeProof 449 457 v1636.n v1650.n :=
  certifiedBlock 449 457 v1636 v1650.n data457

private def data461 : List Group := [
.fast 5 (productValue v1613 v1611) env256x5,
.fast 15 (productValue (productValue (productValue v886 v1435) v1255) v1611) env256x20,
.fast 35 (productValue v1491 v1611) env256x55,
.fast 63 (productValue v1588 v1611) env256x118,
.fast 119 (productValue v1607 v1611) env256x237,
.fast 223 (productValue v1658 v1611) env256x491
]

theorem cover461 : RangeProof 457 461 v1650.n v1662.n :=
  certifiedBlock 457 461 v1650 v1662.n data461

private def data463 : List Group := [
.fast 5 (productValue v1613 v1624) env256x5,
.fast 15 (productValue v1446 v1624) env256x20,
.fast 35 (productValue v1537 v1624) env256x55,
.fast 63 (productValue v1588 v1624) env256x118,
.fast 119 (productValue v1607 v1624) env256x237,
.fast 225 (productValue v1658 v1624) env256x491
]

theorem cover463 : RangeProof 461 463 v1662.n v1671.n :=
  certifiedBlock 461 463 v1662 v1671.n data463

private def data467 : List Group := [
.fast 5 (productValue v1672 v1624) env256x5,
.fast 22 (productValue v1466 v1635) env256x27,
.fast 42 (productValue (productValue v1675 v1255) v1635) env256x69,
.fast 70 (productValue v1501 v1635) env256x139,
.fast 98 (productValue (productValue v1680 v1255) v1635) env256x237,
.fast 229 (productValue v1658 v1635) env256x491
]

theorem cover467 : RangeProof 463 467 v1671.n v1686.n :=
  certifiedBlock 463 467 v1671 v1686.n data467

private def data479 : List Group := [
.fast 5 (productValue v1672 v1635) env256x5,
.fast 22 (productValue v1466 v1649) env256x27,
.fast 42 (productValue v1691 v1635) env256x69,
.fast 98 (productValue v1546 v1649) env256x167,
.fast 292 (productValue v1592 v1649) env256x459,
.fast 19 v1695 env256x491
]

theorem cover479 : RangeProof 467 479 v1686.n v1698.n :=
  certifiedBlock 467 479 v1686 v1698.n data479

private def data487 : List Group := [
.fast 5 v1695 env256x5,
.fast 22 (productValue v1466 v1661) env256x27,
.fast 56 (productValue v1603 v1661) env256x83,
.fast 120 (productValue v1505 v1661) env256x203,
.fast 283 (productValue (productValue v1445 v1578) v1661) env256x491
]

theorem cover487 : RangeProof 479 487 v1698.n v1706.n :=
  certifiedBlock 479 487 v1698 v1706.n data487

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data491 : List Group := [
.fast 5 (productValue (productValue v1707 v1255) v1661) env256x5,
.fast 22 (mulValue v1466 v1670 1572763627220724654187835125119213095353759701375416798594488267799267441164897689287097307495014386897115889367841833333561067242651868281881789574742359183051304922901390923692106424525307771276327515922727680000 4230273227995510408131851059200 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env256x27,
.fast 56 (productValue v1603 v1670) env256x83,
.fast 120 (productValue v1505 v1670) env256x203,
.fast 287 (productValue v1658 v1670) env256x491
]

theorem cover491 : RangeProof 487 491 v1706.n v1716.n :=
  certifiedBlock 487 491 v1706 v1716.n data491

private def data499 : List Group := [
.fast 5 (productValue v1719 v1670) env256x5,
.fast 22 (productValue v1721 v1670) env256x27,
.fast 56 (productValue v1603 v1685) env256x83,
.fast 120 (productValue v1505 v1685) env256x203,
.fast 295 (productValue v1658 v1685) env256x511
]

theorem cover499 : RangeProof 491 499 v1716.n v1728.n :=
  certifiedBlock 491 499 v1716 v1728.n data499

private def data503 : List Group := [
.fast 5 (productValue v1719 v1685) env256x5,
.fast 22 (productValue v1721 v1685) env256x27,
.fast 56 (productValue v1603 v1697) env256x83,
.fast 120 (productValue v1631 v1697) env256x203,
.fast 299 (productValue v1658 v1697) env256x511
]

theorem cover503 : RangeProof 499 503 v1728.n v1736.n :=
  certifiedBlock 499 503 v1728 v1736.n data503

private def data509 : List Group := [
.fast 6 (productValue (productValue v1737 v1255) v1697) env256x6,
.fast 21 (productValue v1740 v1697) env256x27,
.fast 74 (productValue v1743 v1697) env256x101,
.fast 136 (productValue v1746 v1697) env256x237,
.fast 271 (productValue (productValue v1516 v1578) v1705) env256x511
]

theorem cover509 : RangeProof 503 509 v1736.n v1752.n :=
  certifiedBlock 503 509 v1736 v1752.n data509

private def data512 : List Group := [
.fast 1 (productValue (productValue v1469 v1578) v1705) env256x1
]

theorem cover512 : RangeProof 509 512 v1752.n v1755.n :=
  certifiedBlock 509 512 v1752 v1755.n data512

private def data521 : List Group := [
.fast 5 (productValue v1756 v1705) env512x5,
.fast 24 (productValue v1759 v1705) env512x29,
.fast 90 (productValue v1568 v1715) env512x119,
.fast 294 (productValue v1579 v1715) env512x413,
.fast 107 (productValue (productValue v1675 v1578) v1715) env512x523
]

theorem cover521 : RangeProof 512 521 v1755.n v1767.n :=
  certifiedBlock 512 521 v1755 v1767.n data521

private def data523 : List Group := [
.fast 7 (productValue v1768 v1715) env512x7,
.fast 37 (productValue (mulValue v1528 v1255 146480796061222671294775208947028984302080000 1035141120 (by decide +kernel) (by decide +kernel) (by decide +kernel)) v1727) env512x44,
.fast 135 (productValue v1746 v1715) env512x179,
.fast 343 (productValue v1672 v1727) env512x523
]

theorem cover523 : RangeProof 521 523 v1767.n v1776.n :=
  certifiedBlock 521 523 v1767 v1776.n data523

private def data529 : List Group := [
.fast 7 (productValue (productValue (productValue v1098 v1435) v1578) v1727) env512x7,
.fast 15 (productValue v1781 v1727) env512x23
]

theorem cover529 : RangeProof 523 529 v1776.n v1785.n :=
  certifiedBlock 523 529 v1776 v1785.n data529

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data541 : List Group := [
.fast 4 (productValue v1787 v1727) env512x4,
.fast 13 (productValue v1579 v1735) env512x17,
.fast 42 (productValue v1756 v1735) env512x59,
.fast 78 (productValue (productValue v1630 v1578) v1735) env512x137,
.fast 192 (productValue (productValue (productValue v1489 v1435) v1578) v1735) env512x329,
.fast 211 (productValue v1798 v1735) env512x555
]

theorem cover541 : RangeProof 529 541 v1785.n v1802.n :=
  certifiedBlock 529 541 v1785 v1802.n data541

private def data547 : List Group := [
.fast 4 (productValue v1804 v1735) env512x4,
.fast 15 (productValue v1807 v1735) env512x19,
.fast 40 (productValue v1768 v1751) env512x59,
.fast 120 (productValue v1740 v1751) env512x179,
.fast 234 (productValue (productValue v1811 v1578) v1751) env512x413,
.fast 133 (productValue v1787 v1751) env512x555
]

theorem cover547 : RangeProof 541 547 v1802.n v1817.n :=
  certifiedBlock 541 547 v1802 v1817.n data547

private def data557 : List Group := [
.fast 4 (productValue v1804 v1751) env512x4,
.fast 15 (productValue v1807 v1751) env512x19,
.fast 40 (productValue (productValue v1540 v1578) v1766) env512x59,
.fast 120 (productValue (productValue v1680 v1578) v1766) env512x179,
.fast 280 (productValue v1691 v1766) env512x459,
.fast 97 (productValue v1787 v1766) env512x587
]

theorem cover557 : RangeProof 547 557 v1817.n v1828.n :=
  certifiedBlock 547 557 v1817 v1828.n data557

private def data563 : List Group := [
.fast 5 (productValue v1568 v1775) env512x5,
.fast 24 (mulValue v1672 v1775 216712393642761185995726598242977238617820828958142382020559614115239289426107980495642371059081663079839038070118115192413614568935226888788099200214788542225134058432349174850008336832499866373394273851969452577461692033574093752609280000 3519587325692264659565700081254400 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x29,
.fast 60 (productValue v1638 v1775) env512x89,
.fast 140 (productValue (productValue v1645 v1578) v1775) env512x229,
.fast 333 (productValue v1743 v1775) env512x587
]

theorem cover563 : RangeProof 557 563 v1828.n v1837.n :=
  certifiedBlock 557 563 v1828 v1837.n data563

private def data569 : List Group := [
.fast 5 (productValue v1839 v1775) env512x5,
.fast 24 (productValue (productValue v1591 v1844) v1775) env512x29,
.fast 60 (productValue v1847 v1775) env512x89,
.fast 186 (productValue v1759 v1801) env512x275,
.fast 293 (productValue v1798 v1801) env512x587
]

theorem cover569 : RangeProof 563 569 v1837.n v1853.n :=
  certifiedBlock 563 569 v1837 v1853.n data569

private def data571 : List Group := [
.fast 5 (productValue v1839 v1801) env512x5,
.fast 24 (productValue v1855 v1801) env512x29,
.fast 60 (productValue v1847 v1801) env512x89,
.fast 186 (productValue v1759 v1816) env512x275,
.fast 295 (mulValue (productValue v1737 v1578) v1816 3334814522703112253384184021988975315207704951457002435578303536166581694503992529894965916900844684131831404986743860676359953364147334150956583265142009904622976818504909301823597688879221773726531258465971738030306319197813003780277132933120000 21658998927337013289635077423104000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x587
]

theorem cover571 : RangeProof 569 571 v1853.n v1863.n :=
  certifiedBlock 569 571 v1853 v1863.n data571

private def data577 : List Group := [
.fast 5 (productValue v1839 v1816) env512x5,
.fast 24 (productValue v1855 v1816) env512x29,
.fast 85 (productValue v1866 v1816) env512x114,
.fast 215 (productValue v1869 v1827) env512x329,
.fast 247 (productValue v1787 v1827) env512x587
]

theorem cover577 : RangeProof 571 577 v1863.n v1874.n :=
  certifiedBlock 571 577 v1863 v1874.n data577

private def data587 : List Group := [
.fast 5 (productValue v1839 v1827) env512x5,
.fast 24 (productValue v1876 v1827) env512x29,
.fast 85 (productValue v1866 v1827) env512x114,
.fast 215 (productValue v1869 v1836) env512x329,
.fast 257 (productValue v1787 v1836) env512x587
]

theorem cover587 : RangeProof 577 587 v1874.n v1883.n :=
  certifiedBlock 577 587 v1874 v1883.n data587

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data593 : List Group := [
.fast 5 (productValue (productValue v1887 v1578) v1836) env512x5,
.fast 24 (mulValue v1876 v1836 13398900206421455831465933036631667212788523606477020900560270985190811039565394493479369540850301312189059633427849298296180049860021685379074269378332834108757994019738341727373348980308214201572419755880532586039729170839380151377155106918384809600000 114359514336339430169273208793989120 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x29,
.fast 85 (productValue v1866 v1836) env512x114,
.fast 215 (productValue (productValue v1504 v1895) v1836) env512x329,
.fast 263 (productValue v1787 v1852) env512x599
]

theorem cover593 : RangeProof 587 593 v1883.n v1901.n :=
  certifiedBlock 587 593 v1883 v1901.n data593

private def data599 : List Group := [
.fast 7 (productValue v1902 v1836) env512x7,
.fast 22 (productValue v1904 v1852) env512x29,
.fast 90 (productValue (productValue v1567 v1578) v1862) env512x119,
.fast 294 (productValue v1781 v1862) env512x413,
.fast 185 (productValue (productValue v1811 v1895) v1852) env512x599
]

theorem cover599 : RangeProof 593 599 v1901.n v1913.n :=
  certifiedBlock 593 599 v1901 v1913.n data599

private def data601 : List Group := [
.fast 8 (productValue v1746 v1862) env512x8,
.fast 36 (productValue (productValue v1811 v1844) v1862) env512x44,
.fast 135 (productValue v1917 v1862) env512x179,
.fast 421 (productValue v1743 v1873) env512x631
]

theorem cover601 : RangeProof 599 601 v1913.n v1922.n :=
  certifiedBlock 599 601 v1913 v1922.n data601

private def data607 : List Group := [
.fast 8 (productValue v1746 v1873) env512x8,
.fast 36 (productValue v1924 v1862) env512x44,
.fast 135 (productValue v1917 v1873) env512x179,
.fast 427 (productValue v1743 v1882) env512x631
]

theorem cover607 : RangeProof 601 607 v1922.n v1930.n :=
  certifiedBlock 601 607 v1922 v1930.n data607

private def data613 : List Group := [
.fast 8 (productValue v1746 v1882) env512x8,
.fast 36 (productValue v1924 v1873) env512x44,
.fast 135 (productValue v1917 v1882) env512x179,
.fast 433 (productValue v1934 v1882) env512x631
]

theorem cover613 : RangeProof 607 613 v1930.n v1938.n :=
  certifiedBlock 607 613 v1930 v1938.n data613

private def data617 : List Group := [
.fast 8 (productValue v1746 v1900) env512x8,
.fast 36 (productValue v1924 v1882) env512x44,
.fast 135 (productValue (productValue v1943 v1844) v1900) env512x179,
.fast 437 (productValue (productValue v1707 v1578) v1912) env512x631
]

theorem cover617 : RangeProof 613 617 v1938.n v1950.n :=
  certifiedBlock 613 617 v1938 v1950.n data617

private def data619 : List Group := [
.fast 8 (productValue v1746 v1912) env512x8,
.fast 51 (productValue v1953 v1912) env512x59,
.fast 170 (productValue v1956 v1912) env512x229,
.fast 389 (productValue (productValue v1959 v1844) v1912) env512x631
]

theorem cover619 : RangeProof 617 619 v1950.n v1964.n :=
  certifiedBlock 617 619 v1950 v1964.n data619

private def data625 : List Group := [
.fast 4 (productValue (productValue v1737 v1895) v1912) env512x4
]

theorem cover625 : RangeProof 619 625 v1964.n v1967.n :=
  certifiedBlock 619 625 v1964 v1967.n data625

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data631 : List Group := [
.fast 5 (productValue v1970 v1912) env512x5,
.fast 24 (productValue (productValue v1838 v1844) v1921) env512x29,
.fast 60 (productValue v1934 v1921) env512x89,
.fast 140 (productValue v1902 v1921) env512x229,
.fast 401 (productValue v1976 v1921) env512x631
]

theorem cover631 : RangeProof 625 631 v1967.n v1980.n :=
  certifiedBlock 625 631 v1967 v1980.n data631

private def data641 : List Group := [
.fast 5 (productValue v1970 v1921) env512x5,
.fast 24 (productValue v1982 v1929) env512x29,
.fast 60 (productValue v1934 v1929) env512x89,
.fast 140 (productValue v1902 v1929) env512x229,
.fast 411 (productValue v1976 v1929) env512x663
]

theorem cover641 : RangeProof 631 641 v1980.n v1989.n :=
  certifiedBlock 631 641 v1980 v1989.n data641

private def data643 : List Group := [
.fast 5 (productValue v1970 v1929) env512x5,
.fast 24 (productValue v1982 v1937) env512x29,
.fast 60 (productValue v1934 v1937) env512x89,
.fast 140 (productValue v1902 v1937) env512x229,
.fast 413 (productValue v1976 v1937) env512x663
]

theorem cover643 : RangeProof 641 643 v1989.n v1997.n :=
  certifiedBlock 641 643 v1989 v1997.n data643

private def data647 : List Group := [
.fast 5 (productValue v1970 v1937) env512x5,
.fast 24 (productValue v2003 v1937) env512x29,
.fast 85 (productValue v2005 v1937) env512x114,
.fast 215 (mulValue (productValue (productValue (productValue v1543 v1093) v1435) v1895) v1949 10653772441289497851701536353196861284741835642118481027105708977328863510489897695959726905128354517399253649664123453578009916990363976451910316991155540676171917097407218904728935001305376236344957602654812735931473282358785819432153829763979128700888365534662566859438746598400000 201206208787252617793095088519577075712 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x329,
.fast 317 (productValue v2011 v1949) env512x663
]

theorem cover647 : RangeProof 643 647 v1997.n v2015.n :=
  certifiedBlock 643 647 v1997 v2015.n data647

private def data653 : List Group := [
.fast 5 (productValue v1904 v1963) env512x5,
.fast 24 (productValue v1917 v1963) env512x29,
.fast 85 (productValue v2005 v1949) env512x114,
.fast 215 (productValue v2019 v1949) env512x329,
.fast 323 (productValue v2011 v1963) env512x663
]

theorem cover653 : RangeProof 647 653 v2015.n v2024.n :=
  certifiedBlock 647 653 v2015 v2024.n data653

private def data659 : List Group := [
.fast 5 (productValue v1904 v1979) env512x5,
.fast 24 (productValue v1917 v1979) env512x29,
.fast 85 (productValue v2005 v1963) env512x114,
.fast 215 (productValue v2019 v1963) env512x329,
.fast 329 (productValue v2011 v1979) env512x663
]

theorem cover659 : RangeProof 653 659 v2024.n v2032.n :=
  certifiedBlock 653 659 v2024 v2032.n data659

private def data661 : List Group := [
.fast 5 (productValue v2033 v1979) env512x5,
.fast 24 (productValue v1917 v1988) env512x29,
.fast 85 (productValue v2036 v1988) env512x114,
.fast 215 (productValue v2019 v1979) env512x329,
.fast 331 (productValue v2011 v1988) env512x663
]

theorem cover661 : RangeProof 659 661 v2032.n v2042.n :=
  certifiedBlock 659 661 v2032 v2042.n data661

private def data673 : List Group := [
.fast 5 (productValue v2033 v1988) env512x5,
.fast 24 (productValue v1917 v1996) env512x29,
.fast 85 (productValue v2036 v1996) env512x114,
.fast 299 (productValue v2046 v1996) env512x413,
.fast 259 (productValue v2048 v1996) env512x695
]

theorem cover673 : RangeProof 661 673 v2042.n v2052.n :=
  certifiedBlock 661 673 v2042 v2052.n data673

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data677 : List Group := [
.fast 5 (productValue v2033 v1996) env512x5,
.fast 24 (productValue v1917 v2014) env512x29,
.fast 85 (productValue v2036 v2014) env512x114,
.fast 299 (productValue v2046 v2014) env512x413,
.fast 263 (productValue v2048 v2014) env512x695
]

theorem cover677 : RangeProof 673 677 v2052.n v2060.n :=
  certifiedBlock 673 677 v2052 v2060.n data677

private def data683 : List Group := [
.fast 8 (productValue v1924 v2014) env512x8,
.fast 36 (productValue v1956 v2023) env512x44,
.fast 135 (productValue (productValue v1780 v1895) v2023) env512x179,
.fast 503 (productValue v1976 v2023) env512x695
]

theorem cover683 : RangeProof 677 683 v2060.n v2068.n :=
  certifiedBlock 677 683 v2060 v2068.n data683

private def data691 : List Group := [
.fast 8 (productValue v1924 v2023) env512x8,
.fast 36 (productValue v2070 v2023) env512x44,
.fast 135 (productValue v2072 v2023) env512x179,
.fast 511 (productValue v1976 v2031) env512x695
]

theorem cover691 : RangeProof 683 691 v2068.n v2077.n :=
  certifiedBlock 683 691 v2068 v2077.n data691

private def data701 : List Group := [
.fast 8 (productValue v1924 v2031) env512x8,
.fast 36 (productValue v2070 v2031) env512x44,
.fast 135 (productValue v2072 v2031) env512x179,
.fast 521 (productValue v2081 v2041) env512x727
]

theorem cover701 : RangeProof 691 701 v2077.n v2085.n :=
  certifiedBlock 691 701 v2077 v2085.n data701

private def data709 : List Group := [
.fast 8 (productValue v1924 v2041) env512x8,
.fast 51 (productValue v2087 v2051) env512x59,
.fast 170 (productValue v1902 v2051) env512x229,
.fast 479 (productValue v2011 v2051) env512x727
]

theorem cover709 : RangeProof 701 709 v2085.n v2093.n :=
  certifiedBlock 701 709 v2085 v2093.n data709

private def data719 : List Group := [
.fast 8 (productValue v1924 v2051) env512x8,
.fast 51 (productValue v2087 v2059) env512x59,
.fast 170 (productValue v1902 v2059) env512x229,
.fast 489 (productValue v2011 v2059) env512x727
]

theorem cover719 : RangeProof 709 719 v2093.n v2100.n :=
  certifiedBlock 709 719 v2093 v2100.n data719

private def data727 : List Group := [
.fast 9 (productValue v1953 v2067) env512x9,
.fast 50 (productValue (productValue v1838 v2002) v2059) env512x59,
.fast 216 (productValue (productValue v1707 v1895) v2067) env512x275,
.fast 451 (productValue v2048 v2067) env512x727
]

theorem cover727 : RangeProof 719 727 v2100.n v2109.n :=
  certifiedBlock 719 727 v2100 v2109.n data727

private def data729 : List Group := [
.fast 2 (productValue (productValue v2113 v1895) v2067) env512x2
]

theorem cover729 : RangeProof 727 729 v2109.n v2116.n :=
  certifiedBlock 727 729 v2109 v2116.n data729

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data733 : List Group := [
.fast 8 (productValue v2117 v2067) env512x8,
.fast 36 (productValue v2119 v2067) env512x44,
.fast 135 (productValue v1976 v2076) env512x179,
.fast 553 (productValue v1924 v2076) env512x759
]

theorem cover733 : RangeProof 729 733 v2116.n v2125.n :=
  certifiedBlock 729 733 v2116 v2125.n data733

private def data739 : List Group := [
.fast 8 (productValue v2117 v2076) env512x8,
.fast 36 (productValue (productValue v1868 v1895) v2084) env512x44,
.fast 135 (productValue v1976 v2084) env512x179,
.fast 559 (mulValue v1924 v2084 333054499246118267555953807858217546496117379468844330697278048948767085378249712202992365614044655586888469636285217463876436303071813564613931275940861612130396891238674149742332116073832303569387018955165855063718857244062956546117091152995778154592282294712255107136318523254542407393203560480408336734313318067200000 2060351577981466806201293706440469255290880 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x759
]

theorem cover739 : RangeProof 733 739 v2125.n v2133.n :=
  certifiedBlock 733 739 v2125 v2133.n data739

private def data743 : List Group := [
.fast 8 (productValue v2003 v2084) env512x8,
.fast 36 (productValue v2139 v2084) env512x44,
.fast 135 (productValue v2081 v2092) env512x179,
.fast 563 (productValue v1924 v2092) env512x759
]

theorem cover743 : RangeProof 739 743 v2133.n v2145.n :=
  certifiedBlock 739 743 v2133 v2145.n data743

private def data751 : List Group := [
.fast 8 (productValue v2003 v2092) env512x8,
.fast 36 (productValue v2139 v2092) env512x44,
.fast 135 (productValue v2081 v2099) env512x179,
.fast 571 (productValue v1924 v2099) env512x759
]

theorem cover751 : RangeProof 743 751 v2145.n v2152.n :=
  certifiedBlock 743 751 v2145 v2152.n data751

private def data757 : List Group := [
.fast 8 (productValue v2155 v2099) env512x8,
.fast 36 (productValue v2139 v2099) env512x44,
.fast 135 (productValue v2081 v2108) env512x179,
.fast 577 (productValue v1924 v2108) env512x759
]

theorem cover757 : RangeProof 751 757 v2152.n v2162.n :=
  certifiedBlock 751 757 v2152 v2162.n data757

private def data761 : List Group := [
.fast 8 (productValue v2155 v2108) env512x8,
.fast 51 (productValue v2072 v2108) env512x59,
.fast 170 (productValue v2168 v2108) env512x229,
.fast 531 (productValue (productValue v2171 v1895) v2124) env512x791
]

theorem cover761 : RangeProof 757 761 v2162.n v2176.n :=
  certifiedBlock 757 761 v2162 v2176.n data761

private def data769 : List Group := [
.fast 8 (productValue v2155 v2124) env512x8,
.fast 51 (productValue v2072 v2124) env512x59,
.fast 170 (productValue v2183 v2124) env512x229,
.fast 539 (mulValue v2189 v2124 112686670678323954983959635216320396468874347819974990806102293303152692645151230421402414671464520472944474301253129509692326245580140178428276905929376559017611957780413964744766934030189271115303683974489401678734425979525608999753896829791523263039663453310981876505598669921303874880716951758199453645688559708105538886437593600000 68874609892523318950157532472438543676866560 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x791
]

theorem cover769 : RangeProof 761 769 v2176.n v2193.n :=
  certifiedBlock 761 769 v2176 v2193.n data769

private def data773 : List Group := [
.fast 9 (productValue (productValue v2197 v1895) v2132) env512x9,
.fast 50 (productValue v2072 v2132) env512x59,
.fast 170 (productValue v2183 v2132) env512x229,
.fast 543 (productValue v2189 v2132) env512x791
]

theorem cover773 : RangeProof 769 773 v2193.n v2205.n :=
  certifiedBlock 769 773 v2193 v2205.n data773

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data787 : List Group := [
.fast 9 (productValue v2206 v2144) env512x9,
.fast 50 (productValue v2072 v2144) env512x59,
.fast 170 (productValue (productValue v2210 v2002) v2144) env512x229,
.fast 557 (productValue v2189 v2144) env512x791
]

theorem cover787 : RangeProof 773 787 v2205.n v2216.n :=
  certifiedBlock 773 787 v2205 v2216.n data787

private def data797 : List Group := [
.fast 9 (productValue v2206 v2151) env512x9,
.fast 50 (productValue v2218 v2151) env512x59,
.fast 270 (mulValue v2048 v2161 14121079205276377375650043485719252644957158554337862546012041358996758262061511168995799703442778534207965289813798247525753754088848165110906009951367446568150659553948303971586496199439513338112356221077606325322421021013948273357101016843424746853672240683930390226302034546357321798596309275020979863276425351487706050030808995913894400000 489775003680165823645564675359562977257717760 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x329,
.fast 467 (productValue (productValue v2222 v1895) v2161) env512x823
]

theorem cover797 : RangeProof 787 797 v2216.n v2227.n :=
  certifiedBlock 787 797 v2216 v2227.n data797

private def data809 : List Group := [
.fast 9 (productValue v2228 v2151) env512x9,
.fast 50 (productValue v2218 v2161) env512x59,
.fast 270 (productValue v2048 v2175) env512x329,
.fast 479 (productValue (productValue v2232 v1895) v2175) env512x823
]

theorem cover809 : RangeProof 797 809 v2227.n v2237.n :=
  certifiedBlock 797 809 v2227 v2237.n data809

private def data811 : List Group := [
.fast 9 (productValue v2228 v2161) env512x9,
.fast 80 (productValue v2241 v2175) env512x89,
.fast 324 (productValue v2243 v2175) env512x413,
.fast 397 (productValue v2245 v2175) env512x823
]

theorem cover811 : RangeProof 809 811 v2237.n v2249.n :=
  certifiedBlock 809 811 v2237 v2249.n data811

private def data821 : List Group := [
.fast 9 (mulValue v2228 v2175 107074551666245480194113522334988747982662730282756493892841088856894255184940662836072226814524026284599454438403265846881770518769116452162616354681278605817445463736406625488167652427854851595624104731367942032815090923624448233350647598721019859191642546898933312651518712359347213699323569094011181995199275975892085845787812415652679333017600000 2543062519108553315082739660520807766530457600 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x9,
.fast 80 (productValue v2241 v2192) env512x89,
.fast 324 (productValue v2243 v2192) env512x413,
.fast 407 (productValue v2117 v2204) env512x823
]

theorem cover821 : RangeProof 811 821 v2249.n v2256.n :=
  certifiedBlock 811 821 v2249 v2256.n data821

private def data823 : List Group := [
.fast 14 (productValue v2257 v2204) env512x14,
.fast 100 (productValue v2259 v2204) env512x114,
.fast 708 (productValue v1924 v2215) env512x823
]

theorem cover823 : RangeProof 821 823 v2256.n v2264.n :=
  certifiedBlock 821 823 v2256 v2264.n data823

private def data827 : List Group := [
.fast 14 (productValue v2257 v2215) env512x14,
.fast 100 (productValue v2259 v2215) env512x114,
.fast 712 (productValue v1924 v2226) env512x855
]

theorem cover827 : RangeProof 823 827 v2264.n v2270.n :=
  certifiedBlock 823 827 v2264 v2270.n data827

private def data829 : List Group := [
.fast 14 (productValue v2257 v2226) env512x14,
.fast 100 (productValue v2259 v2226) env512x114,
.fast 714 (productValue (productValue v1943 v2188) v2226) env512x855
]

theorem cover829 : RangeProof 827 829 v2270.n v2277.n :=
  certifiedBlock 827 829 v2270 v2277.n data829

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data839 : List Group := [
.fast 14 (productValue v2257 v2236) env512x14,
.fast 105 (mulValue v2279 v2236 863307431575397654217580664827380354129761000431910582701070867888212528447796376782566733448987866748340347755934480214748371777246995516107754618073740660400529782170901829488217440091088978500146707152313059575482332593868231857364646199363313321931606263652584461626431725126092261452212993801971392387686515746568584281646849767130038628643850976652326400000 55725511529832200379228691952021387634655887360 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x119,
.fast 719 (productValue v2282 v2236) env512x855
]

theorem cover839 : RangeProof 829 839 v2277.n v2286.n :=
  certifiedBlock 829 839 v2277 v2286.n data839

private def data841 : List Group := [
.fast 14 (productValue v2257 v2248) env512x14,
.fast 14 (productValue v2279 v2248) env512x29
]

theorem cover841 : RangeProof 839 841 v2286.n v2290.n :=
  certifiedBlock 839 841 v2286 v2290.n data841

private def data853 : List Group := [
.fast 9 (productValue v2291 v2248) env512x9,
.fast 50 (productValue v2245 v2248) env512x59,
.fast 170 (productValue v2294 v2248) env512x229,
.fast 623 (productValue v2241 v2255) env512x855
]

theorem cover853 : RangeProof 841 853 v2290.n v2299.n :=
  certifiedBlock 841 853 v2290 v2299.n data853

private def data857 : List Group := [
.fast 9 (productValue v2291 v2255) env512x9,
.fast 50 (productValue v2245 v2255) env512x59,
.fast 170 (productValue v2294 v2255) env512x229,
.fast 627 (productValue v2241 v2263) env512x887
]

theorem cover857 : RangeProof 853 857 v2299.n v2306.n :=
  certifiedBlock 853 857 v2299 v2306.n data857

private def data859 : List Group := [
.fast 9 (productValue v2168 v2263) env512x9,
.fast 50 (productValue v2245 v2263) env512x59,
.fast 170 (productValue v2294 v2263) env512x229,
.fast 629 (productValue v2310 v2269) env512x887
]

theorem cover859 : RangeProof 857 859 v2306.n v2314.n :=
  certifiedBlock 857 859 v2306 v2314.n data859

private def data863 : List Group := [
.fast 9 (productValue v2168 v2269) env512x9,
.fast 50 (productValue v2245 v2269) env512x59,
.fast 170 (productValue v2317 v2269) env512x229,
.fast 633 (productValue v2310 v2276) env512x887
]

theorem cover863 : RangeProof 859 863 v2314.n v2322.n :=
  certifiedBlock 859 863 v2314 v2322.n data863

private def data877 : List Group := [
.fast 9 (productValue v2168 v2276) env512x9,
.fast 50 (productValue v2245 v2276) env512x59,
.fast 170 (productValue (productValue v2210 v2188) v2276) env512x229,
.fast 647 (productValue v2310 v2285) env512x887
]

theorem cover877 : RangeProof 863 877 v2322.n v2330.n :=
  certifiedBlock 863 877 v2322 v2330.n data877

private def data881 : List Group := [
.fast 9 (productValue v2168 v2285) env512x9,
.fast 50 (productValue v2335 v2285) env512x59,
.fast 170 (productValue (productValue v2281 v1895) v2298) env512x229,
.fast 651 (productValue (productValue v1955 v2343) v2285) env512x887
]

theorem cover881 : RangeProof 877 881 v2330.n v2348.n :=
  certifiedBlock 877 881 v2330 v2348.n data881

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data883 : List Group := [
.fast 9 (productValue v2183 v2298) env512x9,
.fast 50 (productValue v2335 v2298) env512x59,
.fast 270 (productValue v2005 v2305) env512x329,
.fast 553 (productValue v2259 v2305) env512x887
]

theorem cover883 : RangeProof 881 883 v2348.n v2355.n :=
  certifiedBlock 881 883 v2348 v2355.n data883

private def data887 : List Group := [
.fast 9 (productValue v2356 v2298) env512x9,
.fast 50 (productValue v2335 v2305) env512x59,
.fast 270 (productValue v2005 v2313) env512x329,
.fast 557 (productValue v2279 v2313) env512x887
]

theorem cover887 : RangeProof 883 887 v2355.n v2363.n :=
  certifiedBlock 883 887 v2355 v2363.n data887

private def data907 : List Group := [
.fast 9 (productValue v2356 v2305) env512x9,
.fast 50 (productValue v2335 v2313) env512x59,
.fast 270 (productValue v2005 v2321) env512x329,
.fast 577 (productValue v2279 v2321) env512x919
]

theorem cover907 : RangeProof 887 907 v2363.n v2370.n :=
  certifiedBlock 887 907 v2363 v2370.n data907

private def data911 : List Group := [
.fast 11 (productValue v2375 v2321) env512x11,
.fast 78 (productValue v2378 v2321) env512x89,
.fast 255 (productValue v2119 v2329) env512x344,
.fast 566 (productValue (productValue v2383 v2002) v2329) env512x919
]

theorem cover911 : RangeProof 907 911 v2370.n v2388.n :=
  certifiedBlock 907 911 v2370 v2388.n data911

private def data919 : List Group := [
.fast 11 (productValue v2375 v2329) env512x11,
.fast 78 (productValue v2378 v2329) env512x89,
.fast 324 (productValue v2393 v2329) env512x413,
.fast 505 (productValue v2395 v2329) env512x919
]

theorem cover919 : RangeProof 911 919 v2388.n v2399.n :=
  certifiedBlock 911 919 v2388 v2399.n data919

private def data929 : List Group := [
.fast 14 (productValue v2401 v2347) env512x14,
.fast 75 (productValue v2228 v2347) env512x89,
.fast 324 (productValue v2393 v2347) env512x413,
.fast 515 (productValue (productValue (productValue v2333 v1435) v2002) v2354) env512x955
]

theorem cover929 : RangeProof 919 929 v2399.n v2410.n :=
  certifiedBlock 919 929 v2399 v2410.n data929

private def data937 : List Group := [
.fast 14 (productValue v2401 v2354) env512x14,
.fast 100 (productValue v2412 v2354) env512x114,
.fast 809 (productValue v2072 v2362) env512x923,
.fast 13 v2415 env512x955
]

theorem cover937 : RangeProof 929 937 v2410.n v2418.n :=
  certifiedBlock 929 937 v2410 v2418.n data937

private def data941 : List Group := [
.fast 14 v2415 env512x14,
.fast 100 (productValue v2412 v2362) env512x114,
.fast 809 (productValue (productValue (productValue v1689 v2196) v2188) v2362) env512x923,
.fast 17 (productValue v2401 v2369) env512x955
]

theorem cover941 : RangeProof 937 941 v2418.n v2426.n :=
  certifiedBlock 937 941 v2418 v2426.n data941

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data947 : List Group := [
.fast 14 (mulValue v2429 v2362 283773662057973585391162518836083183362700068952053591727596919552153429336772627580553715743537233017965868657614295046481978171125870209727263324505629811197881730893542049284286500879530300799261685547535501171480294549764372480246848261994169584822330399170838801148144961016236801145784045971936559267148419054426433788353259497809243536661300501957033911537688877059571875161679184492645074752768000000 2074017807584154756268154639543540630242454195404800 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x14,
.fast 105 (productValue v2431 v2369) env512x119,
.fast 827 (productValue v2433 v2369) env512x955
]

theorem cover947 : RangeProof 941 947 v2426.n v2437.n :=
  certifiedBlock 941 947 v2426 v2437.n data947

private def data953 : List Group := [
.fast 14 (productValue v2429 v2369) env512x14,
.fast 105 (productValue v2431 v2387) env512x119,
.fast 833 (productValue v2433 v2387) env512x955
]

theorem cover953 : RangeProof 947 953 v2437.n v2443.n :=
  certifiedBlock 947 953 v2437 v2443.n data953

private def data961 : List Group := [
.fast 14 (productValue v2429 v2387) env512x14,
.fast 16 (productValue v2445 v2398) env512x39
]

theorem cover961 : RangeProof 953 961 v2443.n v2448.n :=
  certifiedBlock 953 961 v2443 v2448.n data961

private def data967 : List Group := [
.fast 9 (productValue v2294 v2398) env512x9,
.fast 50 (productValue v2395 v2398) env512x59,
.fast 170 (productValue v2451 v2398) env512x229,
.fast 737 (productValue (productValue v2240 v2188) v2409) env512x987
]

theorem cover967 : RangeProof 961 967 v2448.n v2457.n :=
  certifiedBlock 961 967 v2448 v2457.n data967

private def data971 : List Group := [
.fast 9 (productValue v2294 v2409) env512x9,
.fast 50 (productValue v2395 v2409) env512x59,
.fast 170 (mulValue v2451 v2409 416853368025905620845569524730189537065780488443147724759414716774605160898313585262125957816200134786055981950566853091258881705505761301891823774131227734689471645723508136152119626952418140096817461414396804126794740948793713216772548668881506371461470301509109113685724299016056360888275576155350934213754602096404923070785003212896685280055722198309130317565018619300990753016057086446323476136260262176650803200000 35554590987156938678882650963603553661299214778368000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x229,
.fast 741 (productValue v2378 v2417) env512x987
]

theorem cover971 : RangeProof 967 971 v2457.n v2464.n :=
  certifiedBlock 967 971 v2457 v2464.n data971

private def data977 : List Group := [
.fast 9 (productValue v2294 v2417) env512x9,
.fast 50 (productValue v2466 v2417) env512x59,
.fast 170 (productValue v2282 v2425) env512x229,
.fast 747 (productValue v2378 v2425) env512x987
]

theorem cover977 : RangeProof 971 977 v2464.n v2472.n :=
  certifiedBlock 971 977 v2464 v2472.n data977

private def data983 : List Group := [
.fast 9 (productValue v2317 v2425) env512x9,
.fast 50 (productValue v2466 v2425) env512x59,
.fast 170 (productValue v2282 v2436) env512x229,
.fast 753 (productValue v2378 v2436) env512x987
]

theorem cover983 : RangeProof 977 983 v2472.n v2479.n :=
  certifiedBlock 977 983 v2472 v2479.n data983

private def data991 : List Group := [
.fast 9 (productValue v2317 v2436) env512x9,
.fast 50 (productValue v2466 v2436) env512x59,
.fast 170 (productValue v2282 v2442) env512x229,
.fast 761 (productValue v2378 v2442) env512x1019
]

theorem cover991 : RangeProof 983 991 v2479.n v2486.n :=
  certifiedBlock 983 991 v2479 v2486.n data991

end OMA.LowellFinite

namespace OMA.LowellFinite
private def data997 : List Group := [
.fast 9 (productValue v2492 v2436) env512x9,
.fast 50 (productValue v2466 v2442) env512x59,
.fast 170 (productValue v2282 v2456) env512x229,
.fast 767 (productValue v2378 v2456) env512x1019
]

theorem cover997 : RangeProof 991 997 v2486.n v2499.n :=
  certifiedBlock 991 997 v2486 v2499.n data997

private def data1009 : List Group := [
.fast 9 (productValue v2492 v2442) env512x9,
.fast 50 (productValue v2466 v2456) env512x59,
.fast 216 (productValue (productValue (productValue v2239 v2196) v2002) v2463) env512x275,
.fast 733 (productValue v2228 v2463) env512x1019
]

theorem cover1009 : RangeProof 997 1009 v2499.n v2508.n :=
  certifiedBlock 997 1009 v2499 v2508.n data1009

private def data1013 : List Group := [
.fast 11 (productValue v2509 v2463) env512x11,
.fast 78 (productValue v2511 v2463) env512x89,
.fast 255 (productValue v2514 v2471) env512x344,
.fast 668 (productValue v2431 v2471) env512x1019
]

theorem cover1013 : RangeProof 1009 1013 v2508.n v2519.n :=
  certifiedBlock 1009 1013 v2508 v2519.n data1013

private def data1019 : List Group := [
.fast 11 (mulValue v2509 v2471 6876736783158369278575014781962554310842170804737343236219720909801371075113991217963463297906784456852673421420468873026243726445917877319499621280750935131027208379928216613392997503616345711887005550478708072990040571095768816428923367372781351136593948892843877650958688074318417772414701636125461638852133397055547212033541452748841609201858795117079636641346420016477537521766002086120704078992895963305201532798881472865417011200000 3094671599522139942609945939872053310679483654309150720 (by decide +kernel) (by decide +kernel) (by decide +kernel)) env512x11,
.fast 78 (productValue v2511 v2471) env512x89,
.fast 255 (productValue v2514 v2478) env512x344,
.fast 674 (productValue v2431 v2478) env512x1019
]

theorem cover1019 : RangeProof 1013 1019 v2519.n v2526.n :=
  certifiedBlock 1013 1019 v2519 v2526.n data1019

private def data1021 : List Group := [
.fast 14 (productValue (productValue v2400 v2188) v2478) env512x14,
.fast 75 (productValue v2356 v2478) env512x89,
.fast 255 (productValue v2514 v2485) env512x344,
.fast 676 v2531 env512x1020
]

theorem cover1021 : RangeProof 1019 1021 v2526.n (v2526.n*1021) :=
  certifiedBlock 1019 1021 v2526 (v2526.n*1021) data1021

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteClassification : OMA.R_oeis_a095849_R1.H1 :=
  to_H1 (combine (combine (combine (combine (combine (combine (combine cover2 (combine cover3 cover4)) (combine cover5 (combine cover7 cover8))) (combine (combine cover9 (combine cover11 cover13)) (combine cover16 (combine cover17 cover19)))) (combine (combine (combine cover23 (combine cover25 cover27)) (combine cover29 (combine cover31 cover32))) (combine (combine cover37 (combine cover41 cover43)) (combine cover47 (combine cover49 cover53))))) (combine (combine (combine (combine cover59 (combine cover61 cover64)) (combine cover67 (combine cover71 cover73))) (combine (combine cover79 (combine cover81 cover83)) (combine cover89 (combine cover97 cover101)))) (combine (combine (combine cover103 (combine cover107 cover109)) (combine cover113 (combine cover121 cover125))) (combine (combine cover127 (combine cover128 cover131)) (combine (combine cover137 cover139) (combine cover149 cover151)))))) (combine (combine (combine (combine (combine cover157 (combine cover163 cover167)) (combine cover169 (combine cover173 cover179))) (combine (combine cover181 (combine cover191 cover193)) (combine cover197 (combine cover199 cover211)))) (combine (combine (combine cover223 (combine cover227 cover229)) (combine cover233 (combine cover239 cover241))) (combine (combine cover243 (combine cover251 cover256)) (combine cover257 (combine cover263 cover269))))) (combine (combine (combine (combine cover271 (combine cover277 cover281)) (combine cover283 (combine cover289 cover293))) (combine (combine cover307 (combine cover311 cover313)) (combine cover317 (combine cover331 cover337)))) (combine (combine (combine cover343 (combine cover347 cover349)) (combine cover353 (combine cover359 cover361))) (combine (combine cover367 (combine cover373 cover379)) (combine (combine cover383 cover389) (combine cover397 cover401))))))) (combine (combine (combine (combine (combine (combine cover409 (combine cover419 cover421)) (combine cover431 (combine cover433 cover439))) (combine (combine cover443 (combine cover449 cover457)) (combine cover461 (combine cover463 cover467)))) (combine (combine (combine cover479 (combine cover487 cover491)) (combine cover499 (combine cover503 cover509))) (combine (combine cover512 (combine cover521 cover523)) (combine cover529 (combine cover541 cover547))))) (combine (combine (combine (combine cover557 (combine cover563 cover569)) (combine cover571 (combine cover577 cover587))) (combine (combine cover593 (combine cover599 cover601)) (combine cover607 (combine cover613 cover617)))) (combine (combine (combine cover619 (combine cover625 cover631)) (combine cover641 (combine cover643 cover647))) (combine (combine cover653 (combine cover659 cover661)) (combine (combine cover673 cover677) (combine cover683 cover691)))))) (combine (combine (combine (combine (combine cover701 (combine cover709 cover719)) (combine cover727 (combine cover729 cover733))) (combine (combine cover739 (combine cover743 cover751)) (combine cover757 (combine cover761 cover769)))) (combine (combine (combine cover773 (combine cover787 cover797)) (combine cover809 (combine cover811 cover821))) (combine (combine cover823 (combine cover827 cover829)) (combine (combine cover839 cover841) (combine cover853 cover857))))) (combine (combine (combine (combine cover859 (combine cover863 cover877)) (combine cover881 (combine cover883 cover887))) (combine (combine cover907 (combine cover911 cover919)) (combine cover929 (combine cover937 cover941)))) (combine (combine (combine cover947 (combine cover953 cover961)) (combine cover967 (combine cover971 cover977))) (combine (combine cover983 (combine cover991 cover997)) (combine (combine cover1009 cover1013) (combine cover1019 cover1021))))))))
end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1 OMA.S_oeis_a095849

theorem intersection_in_list {n : ℕ} (hh : A002182 n) (hd : A095848 n) : n∈listed := by
  obtain ⟨j,s,hj,hs,hsj,he,hnext⟩ := cutoff hh.1 hh hd
  by_contra hnot
  obtain ⟨m,hm,hmn,hbad⟩ := finiteClassification j s hj hs hsj (he ▸ hnext) (he ▸ hnot)
  rw [← he] at hmn hbad
  rcases hbad with h|⟨d,hd',hfirst⟩
  · exact (hh.2 m hm hmn).not_ge h
  · exact deep_no_loss hm hmn hd' hfirst hd

theorem universal_in_list {n : ℕ} (h : A095849 n) : n∈listed := by
  apply intersection_in_list
  · refine ⟨(h 0).1,fun m hm hmn => ?_⟩
    have hh := (h 0).2 m hm hmn
    simpa [sigmaR] using hh
  · exact ⟨0,fun k _ => h k⟩

theorem universal_finite : Set.Finite {n : ℕ | A095849 n} :=
  listed.finite_toSet.subset (fun _ hn => universal_in_list hn)

theorem universal_card_le : Set.ncard {n : ℕ | A095849 n} ≤ 74 := by
  have h := Set.ncard_le_ncard (s:={n : ℕ | A095849 n}) (t:={n : ℕ | n∈listed})
    (fun _ hn => universal_in_list hn) listed.finite_toSet
  have he : ({n : ℕ | n∈listed} : Set ℕ) = (listed.toFinset : Set ℕ) := by ext; simp
  rw [he,Set.ncard_coe_finset] at h
  exact h.trans (by decide +kernel)

theorem universal_size_le {n : ℕ} (h : A095849 n) : n ≤ 35468006523084668025340848000 := by
  have hh : listed.all (fun k => decide (k ≤ 35468006523084668025340848000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh n (universal_in_list h))

end OMA.LowellFinite





-- Credit: @minimumnz

/-! Exact comparisons at all negative exponents. The search verifies rectangular bounds on the ordered prime exponents. The ordinary leaves use sorted log thresholds. The exceptional leaves use exact integer-polynomial positivity certificates. -/

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
open ArithmeticFunction
open scoped zeta

private noncomputable def realPower (k : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else (n:ℝ)^k,by simp⟩

private theorem power_mult (k : ℝ) : (realPower k).IsMultiplicative := by
  refine ⟨by simp [realPower],?_⟩
  intro a b _
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  simp [realPower,ha,hb,Real.mul_rpow]

private noncomputable def sigmaAF (k : ℝ) : ArithmeticFunction ℝ := realPower k * (ζ:ArithmeticFunction ℝ)

private theorem sigma_eq (k : ℝ) (n : ℕ) : sigmaAF k n=sigmaR k n := by
  rw [sigmaAF,coe_mul_zeta_apply,sigmaR]
  exact Finset.sum_congr rfl (fun d hd => by simp [realPower,(Nat.pos_of_mem_divisors hd).ne'])

theorem euler_product (k : ℝ) {n : ℕ} (hn : n≠0) :
    sigmaR k n = ∏ p∈n.primeFactors, ∑ i∈Finset.range (n.factorization p+1), ((p:ℝ)^k)^i := by
  rw [← sigma_eq]
  have hf : (sigmaAF k).IsMultiplicative := (power_mult k).mul isMultiplicative_zeta.natCast
  rw [hf.multiplicative_factorization _ hn]
  apply Finset.prod_congr n.support_factorization
  intro p hp
  dsimp only
  rw [sigma_eq,sigmaR,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ) k,Real.rpow_mul_natCast (by positivity)]

noncomputable def geom (x : ℝ) (e : ℕ) := ∑ i∈Finset.range (e+1),x^i

theorem sigma_mul (k : ℝ) {a b : ℕ} (h : a.Coprime b) :
    sigmaR k (a*b)=sigmaR k a*sigmaR k b := by
  simp only [← sigma_eq]
  exact ((power_mult k).mul isMultiplicative_zeta.natCast).map_mul_of_coprime h

theorem sigma_prime (k : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaR k (p^e)=geom ((p:ℝ)^k) e := by
  rw [sigmaR,Nat.sum_divisors_prime_pow hp,geom]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ) k,Real.rpow_mul_natCast (by positivity)]

theorem geom_swap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (a k : ℕ) :
    geom x a*geom y (a+k) ≤ geom x (a+k)*geom y a := by
  have hx := hy.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have last (z : ℝ) : geom z (a+(k+1))=geom z (a+k)+z^(a+k+1) := by
      simp only [geom,Nat.add_succ,Finset.sum_range_succ]
    have hterm : geom x a*y^(a+k+1) ≤ x^(a+k+1)*geom y a := by
      unfold geom
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ a+k+1 := by have := Finset.mem_range.mp hi; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
      rw [hr,pow_add,pow_add]
      calc
        _ = (x^i*y^i)*y^r := by ring
        _ ≤ (x^i*y^i)*x^r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy r) (by positivity)
        _ = _ := by ring
    rw [last,last,mul_add,add_mul]
    exact add_le_add ih hterm

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def Canonical (n : ℕ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  n.factorization q ≤ n.factorization p

private theorem twoFactors {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    ∃ r : ℕ, 0 < r ∧ r.Coprime p ∧ r.Coprime q ∧
      n=r*p^(n.factorization p)*q^(n.factorization q) := by
  let b := n.factorization q
  let s := n / q^b
  have hs : s*q^b=n := Nat.div_mul_cancel ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hspos : 0 < s := Nat.pos_of_mul_pos_right (by simpa only [hs] using hn : 0 < s*q^b)
  have hsq : s.Coprime q := (Nat.coprime_ordCompl hq hn.ne').symm
  have he : s.factorization p=n.factorization p := by
    conv_rhs => rw [← hs]
    rw [Nat.factorization_mul hspos.ne' (pow_pos hq.pos _).ne',Finsupp.add_apply,hq.factorization_pow]
    simp [hpq.ne]
  let a := s.factorization p
  let r := s / p^a
  have hr : r*p^a=s := Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hspos.ne').mpr le_rfl)
  have hrp : r.Coprime p := (Nat.coprime_ordCompl hp hspos.ne').symm
  have hrq : r.Coprime q := hsq.coprime_dvd_left (hr ▸ dvd_mul_right r (p^a))
  have hrpos : 0 < r := Nat.pos_of_mul_pos_right (by simpa only [hr] using hspos : 0 < r*p^a)
  refine ⟨r,hrpos,hrp,hrq,?_⟩
  rw [← he]
  exact (by rw [← hs,← hr] : n=r*p^a*q^b)

theorem improve {n p q : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hinv : n.factorization p < n.factorization q) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  obtain ⟨r,hr,hrp,hrq,he⟩ := twoFactors hn hp hq hpq
  let a := n.factorization p
  let b := n.factorization q
  have hrel : a < b := hinv
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hrel.le
  have hkpos : k≠0 := by omega
  have pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨r*p^b*q^a,Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos _)) (pow_pos hq.pos _),?_,?_⟩
  · conv_rhs => rw [he]
    change r*p^b*q^a < r*p^a*q^b
    rw [hk,pow_add,pow_add]
    have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq hkpos)
      (Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos a)) (pow_pos hq.pos a))
    convert h using 1 <;> ring
  · have f (i j : ℕ) : sigmaR (-t) (r*p^i*q^j)=
        sigmaR (-t) r*(geom ((p:ℝ)^(-t)) i*geom ((q:ℝ)^(-t)) j) := by
      rw [sigma_mul _ ((hrq.mul_left (pq.pow_left i)).pow_right j),sigma_mul _ (hrp.pow_right i),
        sigma_prime _ hp,sigma_prime _ hq,mul_assoc]
    conv_lhs => rw [he]
    change sigmaR (-t) (r*p^a*q^b) ≤ sigmaR (-t) (r*p^b*q^a)
    rw [f,f,hk]
    apply mul_le_mul_of_nonneg_left (geom_swap (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le) (by linarith)) a k)
    exact Finset.sum_nonneg fun d _ => Real.rpow_nonneg (by positivity) _

theorem canonical_competitor (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Canonical m ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Canonical n
    · exact ⟨n,hn,le_rfl,h,le_rfl⟩
    simp only [Canonical,not_forall,not_le] at h
    obtain ⟨p,q,hp,hq,hpq,hinv⟩ := h
    obtain ⟨m,hm,hlt,hs⟩ := improve hn ht hp hq hpq hinv
    obtain ⟨w,hw,hwle,hwc,hws⟩ := ih m hlt hm
    exact ⟨w,hw,hwle.trans hlt.le,hwc,hs.trans hws⟩

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

noncomputable def g (t u : ℝ) := log (1-exp (-(t*exp u)))
noncomputable def weight (t u : ℝ) := (t*exp u)/(exp (t*exp u)-1)

theorem weight_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < weight t u := by
  exact div_pos (mul_pos ht (exp_pos _)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (exp_pos _))))

theorem weight_anti {t : ℝ} (ht : 0 < t) : Antitone (weight t) := by
  intro x y h
  let a := t*exp x
  let b := t*exp y
  have ha : 0 < a := mul_pos ht (exp_pos _)
  have hb : 0 < b := mul_pos ht (exp_pos _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) ht.le
  have hs := convexOn_exp.monotoneOn_slope_gt (Set.mem_univ (0:ℝ))
    (show a ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,ha⟩)
    (show b ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,hb⟩) hab
  rw [slope_def_field,slope_def_field,exp_zero,sub_zero,sub_zero] at hs
  change b/(exp b-1) ≤ a/(exp a-1)
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hb)) (sub_pos.mpr (one_lt_exp_iff.mpr ha))]
  simpa [mul_comm] using (div_le_div_iff₀ ha hb).mp hs

theorem g_deriv {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (g t) (weight t u) u := by
  have hw := mul_pos ht (exp_pos u)
  have hpos : 0 < 1-exp (-(t*exp u)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he₁ := ((Real.hasDerivAt_exp u).const_mul t).neg.exp
  have h := (he₁.const_sub 1).log hpos.ne'
  have hd : HasDerivAt (g t) (-(exp (-(t*exp u)) * -(t*exp u))/(1-exp (-(t*exp u)))) u := h
  apply hd.congr_deriv
  symm
  unfold weight
  rw [Real.exp_neg]
  have he := exp_pos (t*exp u)
  have hx := (Real.one_lt_exp_iff.mpr hw).ne'
  field_simp

theorem g_tangent {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    weight t x*(x-y) ≤ g t x-g t y := by
  have cont : Continuous (g t) := continuous_iff_continuousAt.mpr (fun u => (g_deriv ht u).continuousAt)
  have mv (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope (g t) (weight t) h cont.continuousOn (fun u _ => g_deriv ht u)
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨u,hu,he⟩ := mv x y h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.1.le) (sub_nonneg.mpr h.le)
    rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] at hw
    linarith
  · simp
  · obtain ⟨u,hu,he⟩ := mv y x h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.2.le) (sub_nonneg.mpr h.le)
    simpa only [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] using hw

private theorem abel (w d : ℕ → ℝ) (k : ℕ) (hw : ∀ i < k,w (i+1) ≤ w i)
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,d j) :
    w k*(∑ j∈Finset.range k,d j) ≤ ∑ j∈Finset.range k,w j*d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega))
    have h₂ := mul_le_mul_of_nonneg_right (hw k (by omega)) (hp _ (by omega) : 0 ≤ ∑ j∈Finset.range (k+1),d j)
    rw [Finset.sum_range_succ,mul_add,mul_add] at h₂
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
    exact h₂.trans (add_le_add_left h₁ _)

theorem prefix_dominates {t : ℝ} (ht : 0 < t) (x y : ℕ → ℝ) (k : ℕ)
    (hx : ∀ i < k,x i ≤ x (i+1))
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,(x j-y j))
    (hs : 0 < ∑ j∈Finset.range k,(x j-y j)) :
    (∑ j∈Finset.range k,g t (y j)) < ∑ j∈Finset.range k,g t (x j) := by
  have h := abel (fun i => weight t (x i)) (fun i => x i-y i) k
    (fun i hi => weight_anti ht (hx i hi)) hp
  have h' := (mul_pos (weight_pos ht _) hs).trans_le h
  have hg := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => g_tangent ht (x i) (y i))
  simpa only [Finset.sum_sub_distrib,sub_pos] using h'.trans_le hg

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

noncomputable def entry (p e : ℕ) := log (((e:ℝ)+1)*log p)

theorem entry_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
    entry p e=log (log ((p:ℝ)^(e+1))) := by
  rw [entry,Real.log_pow]
  push_cast
  rfl

theorem g_entry {p : ℕ} (hp : 1 < p) (t : ℝ) (e : ℕ) :
    g t (entry p e)=log (1-((p:ℝ)^(-t))^(e+1)) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast zero_lt_one.trans hp
  have hlog := log_pos (by exact_mod_cast hp : 1 < (p:ℝ))
  unfold g entry
  rw [exp_log (mul_pos (by positivity) hlog),← Real.rpow_mul_natCast hpos.le,Real.rpow_def_of_pos hpos]
  push_cast
  congr 3 <;> ring

theorem geom_pos {z : ℝ} (hz : 0 ≤ z) (e : ℕ) : 0 < geom z e := by
  unfold geom
  exact Finset.sum_pos' (fun i _ => pow_nonneg hz i) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem geom_log {p : ℕ} (hp : 1 < p) {t : ℝ} (ht : 0 < t) (e : ℕ) :
    log (geom ((p:ℝ)^(-t)) e)=g t (entry p e)-g t (entry p 0) := by
  let z := (p:ℝ)^(-t)
  have hz : 0 < z := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans hp) _
  have h1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_neg_of_pos ht)
  rw [g_entry hp,g_entry hp]
  change log (geom z e) = log (1-z^(e+1))-log (1-z^(0+1))
  simp only [Nat.zero_add,pow_one]
  apply eq_sub_iff_add_eq.mpr
  rw [← Real.log_mul (geom_pos hz.le e).ne' (sub_pos.mpr h1).ne',geom,geom_sum_mul_neg]

theorem log_product (P : Finset ℕ) (pPrime : ∀ p∈P,p.Prime) (e : ℕ → ℕ) {t : ℝ} (ht : 0 < t) :
    log (∏ p∈P,geom ((p:ℝ)^(-t)) (e p)) =
      (∑ p∈P,g t (entry p (e p)))-(∑ p∈P,g t (entry p 0)) := by
  rw [← Finset.sum_sub_distrib,Real.log_prod]
  · exact Finset.sum_congr rfl fun p hp => geom_log (pPrime p hp).one_lt ht _
  · intro p _
    exact (geom_pos (Real.rpow_nonneg (by positivity) _) _).ne'

theorem compare_geoms (P : Finset ℕ) (pPrime : ∀ p∈P,p.Prime) (a b : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t) (h : (∑ p∈P,g t (entry p (b p))) < ∑ p∈P,g t (entry p (a p))) :
    (∏ p∈P,geom ((p:ℝ)^(-t)) (b p)) < ∏ p∈P,geom ((p:ℝ)^(-t)) (a p) := by
  have hpos (e : ℕ → ℕ) : 0 < ∏ p∈P,geom ((p:ℝ)^(-t)) (e p) :=
    Finset.prod_pos fun p _ => geom_pos (Real.rpow_nonneg (by positivity) _) _
  apply (Real.log_lt_log_iff (hpos _) (hpos _)).mp
  rw [log_product P pPrime b ht, log_product P pPrime a ht]
  linarith

theorem sufficient_canonical {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ m : ℕ,0 < m → m < n → Canonical m → sigmaR (-t) m < sigmaR (-t) n) :
    ∀ m : ℕ,0 < m → m < n → sigmaR (-t) m < sigmaR (-t) n := by
  intro m hm hmn
  obtain ⟨r,hr,hrm,hrc,hs⟩ := canonical_competitor m hm ht
  exact hs.trans_lt (h r hr (hrm.trans_lt hmn) hrc)

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

noncomputable def horner (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::xs => (a:ℝ)+z*horner z xs

def subtractCoeffs : List ℤ → List ℤ → List ℤ
  | [],ys => ys.map (-·)
  | xs,[] => xs
  | a::xs,b::ys => (a-b)::subtractCoeffs xs ys

private theorem neg_eval (z : ℝ) (xs : List ℤ) : horner z (xs.map (-·)) = -(horner z xs) := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => simp [horner,ih]; ring

theorem subtract_eval (z : ℝ) (xs ys : List ℤ) :
    horner z (subtractCoeffs xs ys)=horner z xs-horner z ys := by
  induction xs generalizing ys with
  | nil => simp [subtractCoeffs,neg_eval,horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subtractCoeffs,horner]
    | cons y ys => simp only [subtractCoeffs,horner,Int.cast_sub,ih]; ring

private theorem shift_eval (z : ℝ) (k : ℕ) (xs : List ℤ) :
    horner z (List.replicate k 0 ++ xs)=z^k*horner z xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,horner,ih,pow_succ]; ring

def powerFactors : List ℕ → List ℤ
  | [] => [1]
  | k::ks =>
    let p := powerFactors ks
    subtractCoeffs p (List.replicate k 0 ++ p)

theorem powerFactors_eval (z : ℝ) (ks : List ℕ) :
    horner z (powerFactors ks)=(ks.map (fun k => 1-z^k)).prod := by
  induction ks with
  | nil => simp [powerFactors,horner]
  | cons x xs ih => simp only [powerFactors,subtract_eval,shift_eval,ih,List.map_cons,List.prod_cons]; ring

def running : ℤ → List ℤ → List ℤ
  | _, [] => []
  | a,x::xs => (a+x)::running (a+x) xs

theorem running_identity (z : ℝ) (a : ℤ) (xs : List ℤ) :
    horner z xs+a = (1-z)*horner z (running a xs)+
      ((a+xs.sum:ℤ):ℝ)*z^xs.length := by
  induction xs generalizing a with
  | nil => simp [horner,running]
  | cons x xs ih =>
    have h := ih (a+x)
    simp only [Int.cast_add] at h
    simp only [horner,running,List.length_cons,List.sum_cons,Int.cast_add,pow_succ]
    linear_combination z*h

private theorem nonnegative_eval (z : ℝ) (hz : 0 ≤ z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true) : 0 ≤ horner z xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

private theorem positive_eval (z : ℝ) (hz : 0 < z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true)
    (hp : xs.any (fun a => decide (0 < a))=true) : 0 < horner z xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hp
    rcases hp with h'|h'
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h') (mul_nonneg hz.le (nonnegative_eval _ hz.le _ h.2))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast h.1) (mul_pos hz (ih h.2 h'))

def polynomialCheck : ℕ → List ℤ → Bool
  | 0,xs => xs.all (fun a => decide (0 ≤ a)) && xs.any (fun a => decide (0 < a))
  | k+1,xs => decide (0 ≤ xs.sum) && polynomialCheck k (running 0 xs)

theorem polynomialCheck_sound {z : ℝ} (hz : 0 < z) (h1 : z < 1) (k : ℕ) (xs : List ℤ)
    (h : polynomialCheck k xs=true) : 0 < horner z xs := by
  induction k generalizing xs with
  | zero => exact positive_eval _ hz xs (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  | succ k ih =>
    simp only [polynomialCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hr := running_identity z 0 xs
    simp only [Int.cast_zero,add_zero,zero_add] at hr
    rw [hr]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) (ih _ h.2))
      (mul_nonneg (by exact_mod_cast h.1) (pow_nonneg hz.le _))

theorem compare_polynomial {z : ℝ} (hz : 0 < z) (h1 : z < 1) (a b : List ℕ) (rounds : ℕ)
    (h : polynomialCheck rounds (subtractCoeffs (powerFactors a) (powerFactors b))=true) :
    (b.map (fun e => 1-z^e)).prod < (a.map (fun e => 1-z^e)).prod := by
  have hh := polynomialCheck_sound hz h1 _ _ h
  simpa only [subtract_eval,powerFactors_eval,sub_pos] using hh

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

theorem transpose_rpow {x : ℝ} (hx : 0 < x) (e : ℕ) (v : ℝ) :
    (x^v)^e=(x^e)^v := by
  rw [← rpow_mul_natCast hx.le,← rpow_natCast_mul hx.le,mul_comm v]

private theorem undo_scale {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (t : ℝ) :
    (x^K)^(-t/(K:ℝ))=x^(-t) := by
  rw [← rpow_natCast_mul hx.le]
  congr 1
  field_simp

noncomputable def grid (t : ℝ) (K : ℕ) := (2:ℝ)^(-t/(K:ℝ))

theorem grid_mem {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) :
    0 < grid t K ∧ grid t K < 1 :=
  ⟨rpow_pos_of_pos (by norm_num) _,rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos ht) (by exact_mod_cast hK))⟩

theorem grid_lower {t : ℝ} (ht : 0 < t) {A K c : ℕ} (ha : 0 < A) (hK : 0 < K)
    (h : 2^c ≤ A^K) : 1-(grid t K)^c ≤ 1-(A:ℝ)^(-t) := by
  have hc : (2:ℝ)^c ≤ (A:ℝ)^K := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (by positivity : 0 < (2:ℝ)^c) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast ha) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

theorem grid_upper {t : ℝ} (ht : 0 < t) {B K d : ℕ} (hb : 0 < B) (hK : 0 < K)
    (h : B^K ≤ 2^d) : 1-(B:ℝ)^(-t) ≤ 1-(grid t K)^d := by
  have hc : (B:ℝ)^K ≤ (2:ℝ)^d := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (pow_pos (by exact_mod_cast hb : 0 < (B:ℝ)) K) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast hb) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

noncomputable def realFactors (t : ℝ) (as : List ℕ) : ℝ := (as.map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod

private theorem realFactors_nonneg {t : ℝ} (ht : 0 < t) (bs : List ℕ)
    (h : ∀ b∈bs,0 < b) : 0 ≤ realFactors t bs := by
  induction bs with
  | nil => simp [realFactors]
  | cons b bs ih =>
    have hb : (1:ℝ) ≤ b := by exact_mod_cast h b (by simp)
    have hr : (b:ℝ)^(-t) ≤ 1 := by simpa using rpow_le_rpow_of_nonpos one_pos hb (neg_nonpos.mpr ht.le)
    exact mul_nonneg (sub_nonneg.mpr hr) (ih (fun k hk => h k (by simp [hk])))

private theorem prod_grid_lower {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {cs as_ : List ℕ}
    (h : List.Forall₂ (fun c a : ℕ => 0 < a ∧ 2^c ≤ a^K) cs as_) :
    (cs.map (fun c => 1-grid t K^c)).prod ≤ realFactors t as_ := by
  induction h with
  | nil => simp [realFactors]
  | @cons c a cs as_ hp h ih =>
    have hz := grid_mem ht hK
    apply mul_le_mul (grid_lower ht hp.1 hK hp.2) ih
    · exact List.prod_nonneg fun _ hm => by
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
        exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)
    · have ha : (1:ℝ) ≤ a := by exact_mod_cast hp.1
      exact sub_nonneg.mpr (by simpa using rpow_le_rpow_of_nonpos one_pos ha (neg_nonpos.mpr ht.le))

private theorem left_positive {K : ℕ} {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    ∀ b∈bs,0 < b := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hp.1
    · exact ih b hb

private theorem prod_grid_upper {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    realFactors t bs ≤ (ds.map (fun d => 1-grid t K^d)).prod := by
  induction h with
  | nil => simp [realFactors]
  | @cons b d bs ds hp h ih =>
    apply mul_le_mul (grid_upper ht hp.1 hK hp.2) ih
    · exact realFactors_nonneg ht bs (left_positive h)
    · have hz := grid_mem ht hK
      exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)

theorem exceptional_comparison {a b c d : List ℕ} {K : ℕ} (hK : 0 < K)
    (hl : List.Forall₂ (fun v p : ℕ => 0 < p ∧ 2^v ≤ p^K) c a)
    (hu : List.Forall₂ (fun p v : ℕ => 0 < p ∧ p^K ≤ 2^v) b d)
    {r : ℕ} (h : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true)
    {t : ℝ} (ht : 0 < t) : realFactors t b < realFactors t a := by
  have hz := grid_mem ht hK
  exact (prod_grid_upper ht hK hu).trans_lt ((compare_polynomial hz.1 hz.2 c d r h).trans_le
    (prod_grid_lower ht hK hl))

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

abbrev Signature := List (ℕ × ℕ × ℕ)

def number (left : Bool) : Signature → ℕ
  | [] => 1
  | (p,a,b)::xs => p^(if left then a else b)*number left xs

def thresholds (left : Bool) : Signature → List ℕ
  | [] => []
  | (p,a,b)::xs =>
    if a=b then thresholds left xs else p^((if left then a else b)+1)::thresholds left xs

def factorChecks : Signature → Bool
  | [] => true
  | (p,_,_)::xs =>
    decide (p.Prime ∧ number true xs % p ≠ 0 ∧ number false xs % p ≠ 0) && factorChecks xs

private theorem primeFactor_ratio {p : ℕ} (hp : p.Prime) (a b : ℕ) {t : ℝ} :
    geom ((p:ℝ)^(-t)) a*(1-((p^(b+1):ℕ):ℝ)^(-t)) =
    geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)) := by
  let z := (p:ℝ)^(-t)
  have hz : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [Nat.cast_pow,← transpose_rpow hz]
  change geom z a*(1-z^(b+1))=geom z b*(1-z^(a+1))
  rw [← geom_sum_mul_neg z (a+1),← geom_sum_mul_neg z (b+1)]
  unfold geom
  ring

theorem signature_identity (xs : Signature) (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number true xs)*realFactors t (thresholds false xs) =
    sigmaR (-t) (number false xs)*realFactors t (thresholds true xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hna,hnb⟩,hr⟩ := h
    have hc (v : ℕ) (hv : v%p≠0) : p.Coprime v :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hv (Nat.mod_eq_zero_of_dvd hd))
    simp only [number,Bool.false_eq_true,if_true,if_false]
    rw [sigma_mul _ ((hc _ hna).pow_left a),sigma_mul _ ((hc _ hnb).pow_left b),sigma_prime _ hp,sigma_prime _ hp]
    by_cases he : a=b
    · subst a
      simp only [thresholds,if_true]
      simpa only [mul_assoc] using congrArg (fun v => geom ((p:ℝ)^(-t)) b*v) (ih hr)
    · simp only [thresholds,if_neg he,if_true,Bool.false_eq_true,if_false]
      have hxy := primeFactor_ratio (t:=t) hp a b
      change _ * ((1-((p^(b+1):ℕ):ℝ)^(-t))*realFactors t (thresholds false xs)) =
        _ * ((1-((p^(a+1):ℕ):ℝ)^(-t))*realFactors t (thresholds true xs))
      linear_combination
        (sigmaR (-t) (number true xs)*realFactors t (thresholds false xs))*hxy +
        (geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)))*(ih hr)

private theorem threshold_pos (xs : Signature) (h : factorChecks xs=true) (side : Bool) :
    ∀ k∈thresholds side xs,1 < k := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : a=b
    · simpa [thresholds,he] using ih h.2
    · simp only [thresholds,if_neg he]
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact Nat.one_lt_pow (by omega) h.1.1.one_lt
      · exact ih h.2 k hk

theorem signature_compare {xs : Signature} (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t)
    (hlt : realFactors t (thresholds false xs) < realFactors t (thresholds true xs)) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  have hb : 0 < realFactors t (thresholds false xs) := by
    unfold realFactors
    apply List.prod_pos
    exact (fun x hx => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      exact sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast threshold_pos xs h false k hk) (neg_neg_of_pos ht)))
  have hn : 0 < number false xs := by
    clear hlt hb
    induction xs with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨p,a,b⟩ := x
      simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.mul_pos (pow_pos h.1.1.pos _) (ih h.2)
  have hsig : 0 < sigmaR (-t) (number false xs) :=
    Finset.sum_pos' (fun d _ => rpow_nonneg (by positivity) _)
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,by simp⟩
  apply lt_of_mul_lt_mul_right (a:=realFactors t (thresholds false xs)) _ hb.le
  rw [signature_identity xs h ht]
  exact mul_lt_mul_of_pos_left hlt hsig

theorem sortedFactors (t : ℝ) (xs : List ℕ) :
    realFactors t (List.insertionSort (· ≤ ·) xs)=realFactors t xs := by
  unfold realFactors
  exact ((List.perm_insertionSort (· ≤ ·) xs).map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod_eq

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def pairChecks (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::as_,b::bs => f a b && pairChecks f as_ bs
  | _,_ => false

theorem pairChecks_sound {f : ℕ → ℕ → Prop} [DecidableRel f] (as_ bs : List ℕ)
    (h : pairChecks (fun a b => decide (f a b)) as_ bs=true) : List.Forall₂ f as_ bs := by
  induction as_ generalizing bs with
  | nil => cases bs <;> simp_all [pairChecks]
  | cons a as_ ih =>
    cases bs with
    | nil => simp [pairChecks] at h
    | cons b bs =>
      simp only [pairChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons h.1 (ih _ h.2)

theorem exceptionalSignature (xs : Signature) (c d : List ℕ) (K r : ℕ) (hK : 0 < K)
    (h : factorChecks xs=true)
    (hl : pairChecks (fun v p => decide (0 < p ∧ 2^v ≤ p^K)) c (List.insertionSort (· ≤ ·) (thresholds true xs))=true)
    (hu : pairChecks (fun p v => decide (0 < p ∧ p^K ≤ 2^v)) (List.insertionSort (· ≤ ·) (thresholds false xs)) d=true)
    (hp : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  apply signature_compare h ht
  rw [← sortedFactors t (thresholds false xs),← sortedFactors t (thresholds true xs)]
  exact exceptional_comparison hK (pairChecks_sound _ _ hl) (pairChecks_sound _ _ hu) hp ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

open OMA.S_oeis_a095849

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair0 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 720 < sigmaR (-t) 840 :=
  exceptionalSignature [(2,3,4),(3,1,2),(5,1,1),(7,1,0)] [19, 24, 33] [17, 29, 30] 6 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair1 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 36756720 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [23, 25, 40] [21, 30, 35] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair2 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,5),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [19, 20, 32] [17, 24, 26] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair3 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 43243200 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,6),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [38, 40, 65] [33, 51, 56] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair4 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 551350800 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 50, 67] [34, 56, 64] 8 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair5 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 367567200 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 40, 67] [34, 48, 56] 8 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair6 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2205403200 < sigmaR (-t) 2327925600 :=
  exceptionalSignature [(2,5,6),(3,2,4),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [38, 48, 67] [34, 56, 64] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair7 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 73329656400 < sigmaR (-t) 80313433200 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair8 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 146659312800 < sigmaR (-t) 160626866400 :=
  exceptionalSignature [(2,5,5),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair9 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 293318625600 < sigmaR (-t) 321253732800 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair10 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 586637251200 < sigmaR (-t) 642507465600 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair11 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 963761198400 < sigmaR (-t) 1124388064800 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair12 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1927522396800 < sigmaR (-t) 2248776129600 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair13 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6746328388800 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair14 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8995104518400 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair15 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 18632716502400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair16 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 27949074753600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair17 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 27949074753600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair18 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair19 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair20 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 55898149507200 < sigmaR (-t) 65214507758400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair21 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 195643523275200 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair22 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 130429015516800 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair23 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 279490747536000 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair24 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260858031033600 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair25 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 489108808188000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,5),(3,3,4),(5,2,3),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [50, 57, 62, 72, 89] [45, 54, 72, 76, 84] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair26 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair27 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 558981495072000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair28 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair29 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair30 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 866421317361600 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair31 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 978217616376000 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [90, 95, 104, 148] [75, 105, 119, 140] 15 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair32 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair33 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair34 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1732842634723200 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair35 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1956435232752000 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair36 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3912870465504000 < sigmaR (-t) 4043299481020800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair37 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 64115177484758400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair38 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 60649492215312000 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 63, 93] [47, 72, 72, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair39 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 72779390658374400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 63, 93] [47, 81, 86] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair40 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 121298984430624000 < sigmaR (-t) 149602080797769600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 72, 93] [47, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair41 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2628722276875094400 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair42 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2244031211966544000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [63, 69, 70, 107] [54, 80, 80, 93] 10 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair43 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2692837454359852800 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair44 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2992041615955392000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair45 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4488062423933088000 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [57, 62, 72, 96] [49, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair46 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 5385674908719705600 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [31, 40, 53] [27, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair47 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6732093635899632000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [34, 35, 39, 53] [27, 40, 47, 48] 5 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair48 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8976124847866176000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair49 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 113035057905629059200 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair50 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 92005279690628304000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [57, 62, 63, 97] [49, 72, 72, 84] 9 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair51 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 74053029994895952000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [31, 34, 34, 35, 53, 54] [27, 28, 40, 47, 48, 52] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair52 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 61336853127085536000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair53 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 110406335628753964800 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair54 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 122673706254171072000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair55 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 98737373326527936000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,4),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [38, 41, 41, 42, 64, 65] [33, 33, 48, 56, 60, 63] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair56 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [38, 41, 48, 65] [33, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair57 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 220812671257507929600 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [25, 32, 43] [22, 39, 40] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair58 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 276015839071884912000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 47, 65] [33, 48, 56, 58] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair59 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair60 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 368021118762513216000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair61 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11868681080091051216000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 35, 39, 55] [28, 40, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair62 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17407398917466875116800 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair63 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 7912454053394034144000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [20, 21, 33] [17, 27, 28] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair64 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15824908106788068288000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair65 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 23737362160182102432000 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 39, 40, 55] [28, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair66 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 34814797834933750233600 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 40, 55] [28, 50, 52] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair67 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 87036994587334375584000 < sigmaR (-t) 92971335127379901192000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair68 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 681789790934119275408000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,3),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 55, 56, 63, 91] [46, 51, 64, 75, 84] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair69 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 557828010764279407152000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 63, 91] [46, 64, 75, 77] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair70 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 818147749120943130489600 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair71 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 371885340509519604768000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [27, 28, 45] [23, 36, 38] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair72 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 743770681019039209536000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 63, 103] [52, 84, 90] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair73 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 522221967524006253504000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0),(53,1,0)] [34, 34, 35, 39, 55, 57] [28, 29, 47, 48, 50, 52] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair74 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1115656021528558814304000 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 40, 57] [29, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair75 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1636295498241886260979200 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 40, 57] [29, 50, 52] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair76 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3068054059203536739336000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,6),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 62, 71, 81, 103] [52, 63, 84, 86, 94] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair77 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2231312043057117628608000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,9),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 45, 57] [29, 47, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair78 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4090738745604715652448000 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair79 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4908886494725658782937600 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [83, 84, 95, 111, 137] [69, 84, 115, 120, 125] 12 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair80 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 162606865137787447184808000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair81 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 281851899572164908453667200 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 81, 102, 129] [65, 77, 88, 115, 123] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair82 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 216809153517049929579744000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [69, 70, 117] [59, 90, 104] 10 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair83 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 159538811078583910445472000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0),(59,1,0)] [34, 35, 37, 39, 57, 58] [29, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair84 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260170984220459915495692800 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 87, 102, 129] [65, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair85 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 118259538282027234316224000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair86 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 289078871356066572772992000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [55, 56, 63, 94] [48, 51, 84, 88] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair87 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 236519076564054468632448000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [49, 55, 82] [42, 67, 77] 7 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair88 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 325213730275574894369616000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair89 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 563703799144329816907334400 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [62, 66, 72, 83, 105] [53, 63, 81, 94, 100] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair90 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 433618307034099859159488000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair91 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9593805043129459383903672000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair92 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 14797224727538657693817528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair93 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16629262074757729598766364800 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 111, 139, 177] [89, 105, 120, 156, 167] 15 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair94 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12683335480747420880415024000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 40, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair95 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12791740057505945845204896000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 177] [89, 135, 156] 15 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair96 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8455556987164947253610016000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair97 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13658976671574145563523872000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,6),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [41, 42, 47, 50, 70, 71] [36, 36, 54, 63, 67, 68] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair98 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16280396436825749257533504000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,3,3),(7,2,3),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [21, 25, 35] [18, 30, 34] 3 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair99 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15350088069007135014245875200 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [76, 77, 87, 102, 130] [66, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair100 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6977312758639606824657216000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair101 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [124, 126, 133, 142, 211, 213] [106, 107, 172, 180, 187, 200] 18 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair102 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9105984447716097042349248000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 31, 33, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair103 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17055653410007927793606528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 49, 55, 83] [42, 45, 73, 77] 7 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair104 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11274075982886596338146688000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 29, 47, 47] [24, 24, 42, 44, 45] 4 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair105 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13954625517279213649314432000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [35, 39, 59] [30, 48, 55] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair106 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 19187610086258918767807344000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair107 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 29594449455077315387635056000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair108 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33258524149515459197532729600 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 51, 56, 65, 83] [42, 49, 63, 73, 78] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair109 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25366670961494841760830048000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 37, 39, 40, 58, 59] [30, 30, 45, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair110 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25583480115011891690409792000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair111 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 29, 31, 32, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair112 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 30700176138014270028491750400 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 55, 56, 65, 83] [42, 49, 67, 73, 77] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair113 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33822227948659789014440064000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [62, 66, 71, 72, 105, 106] [53, 54, 86, 94, 99, 100] 9 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

structure Atom where
  prime : ℕ
  exponent : ℕ
  low : ℕ
  high : ℕ

noncomputable def scale : ℝ := 4096/log 2

theorem scale_pos : 0 < scale := div_pos (by norm_num) (log_pos (by norm_num))

def Atom.valid (v : Atom) : Bool := decide (1 < v.prime ∧ 2^v.low ≤ v.prime^4096 ∧ v.prime^4096 ≤ 2^v.high)

def Atom.limit (v : Atom) := v.prime^(v.exponent+1)
def Atom.lower (v : Atom) := v.low*(v.exponent+1)
def Atom.upper (v : Atom) := v.high*(v.exponent+1)
noncomputable def Atom.value (v : Atom) : ℝ := scale*((v.exponent:ℝ)+1)*log v.prime

theorem Atom.positive {v : Atom} (h : v.valid=true) : 0 < v.value :=
  mul_pos (mul_pos scale_pos (by positivity)) (log_pos (by exact_mod_cast (of_decide_eq_true h).1))

theorem Atom.bounds {v : Atom} (h : v.valid=true) : (v.lower:ℝ) ≤ v.value ∧ v.value ≤ v.upper := by
  obtain ⟨hp,hl,hu⟩ := of_decide_eq_true h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp' : 0 < (v.prime:ℝ) := by exact_mod_cast zero_lt_one.trans hp
  have h₁ := log_le_log (by positivity : 0 < (2:ℝ)^v.low) (by exact_mod_cast hl : (2:ℝ)^v.low ≤ (v.prime:ℝ)^4096)
  have h₂ := log_le_log (pow_pos hp' 4096) (by exact_mod_cast hu : (v.prime:ℝ)^4096 ≤ (2:ℝ)^v.high)
  rw [log_pow,log_pow] at h₁ h₂
  push_cast at h₁ h₂
  have hl' : (v.low:ℝ) ≤ 4096*log v.prime/log 2 := (le_div_iff₀ h2).mpr h₁
  have hu' : 4096*log v.prime/log 2 ≤ (v.high:ℝ) := (div_le_iff₀ h2).mpr h₂
  have he : 0 ≤ (v.exponent:ℝ)+1 := by positivity
  have hv : v.value=(4096*log v.prime/log 2)*((v.exponent:ℝ)+1) := by unfold Atom.value scale; ring
  rw [hv]
  unfold Atom.lower Atom.upper
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right hl' he,mul_le_mul_of_nonneg_right hu' he⟩

theorem Atom.log_value {v : Atom} (h : v.valid=true) : log v.value=entry v.prime v.exponent+log scale := by
  obtain ⟨hp,_,_⟩ := of_decide_eq_true h
  have hlog := log_pos (by exact_mod_cast hp : 1 < (v.prime:ℝ))
  rw [Atom.value,mul_assoc,log_mul scale_pos.ne' (mul_pos (by positivity) hlog).ne',entry,add_comm]

def coeffProduct (xs : List Atom) := (xs.map (fun a => a.exponent+1)).prod
def primesSorted (xs : List Atom) := List.insertionSort (· ≤ ·) (xs.map Atom.prime)

private theorem prime_product (xs : List Atom) :
    (xs.map Atom.value).prod =
    (coeffProduct xs : ℝ)*((primesSorted xs).map (fun p : ℕ => scale*log p)).prod := by
  have perm := ((List.perm_insertionSort (· ≤ ·) (xs.map Atom.prime)).map
    (fun p : ℕ => scale*log p)).prod_eq
  unfold primesSorted
  rw [perm,List.map_map]
  clear perm
  induction xs with
  | nil => simp [coeffProduct]
  | cons a xs ih =>
    simp only [coeffProduct,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]
    simp [Atom.value,Function.comp_def]
    ring

def prefixOK (strict : Bool) (xs ys : List Atom) : Bool :=
  let cmp := fun a b : ℕ => if strict then decide (b<a) else decide (b≤a)
  cmp (xs.map Atom.lower).prod (ys.map Atom.upper).prod ||
    (primesSorted xs == primesSorted ys && cmp (coeffProduct xs) (coeffProduct ys))

private theorem product_bounds (xs : List Atom) (h : ∀ a∈xs,a.valid=true) :
    ((xs.map Atom.lower).prod:ℝ) ≤ (xs.map Atom.value).prod ∧
    (xs.map Atom.value).prod ≤ ((xs.map Atom.upper).prod:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hh := x.bounds (h x (by simp))
    have hv := x.positive (h x (by simp))
    have htail : 0 ≤ (xs.map Atom.value).prod := ht.1.trans' (by positivity)
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
    exact ⟨mul_le_mul hh.1 ht.1 (by positivity) hv.le,mul_le_mul hh.2 ht.2 htail (by positivity)⟩

theorem prefixOK_sound {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (strict : Bool) (h : prefixOK strict xs ys=true) :
    if strict then (ys.map Atom.value).prod < (xs.map Atom.value).prod
    else (ys.map Atom.value).prod ≤ (xs.map Atom.value).prod := by
  have pos : 0 < ((primesSorted xs).map (fun p : ℕ => scale*log p)).prod := by
    apply List.prod_pos
    intro x hx'
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((List.perm_insertionSort _ _).mem_iff.mp hp)
    exact mul_pos scale_pos (log_pos (by exact_mod_cast (of_decide_eq_true (hx v hv)).1))
  have ha := (product_bounds xs hx).1
  have hb := (product_bounds ys hy).2
  cases strict <;>
    simp only [prefixOK,Bool.false_eq_true,if_false,if_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h ⊢
  · rcases h with h|⟨he,h⟩
    · exact hb.trans ((by exact_mod_cast h : ((_ : ℕ):ℝ) ≤ ((_ : ℕ):ℝ)).trans ha)
    · rw [prime_product xs,prime_product ys,← he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos.le
  · rcases h with h|⟨he,h⟩
    · exact hb.trans_lt ((by exact_mod_cast h : ((_ : ℕ):ℝ) < ((_ : ℕ):ℝ)).trans_le ha)
    · rw [prime_product xs,prime_product ys,← he]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) pos

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

noncomputable def Atom.point (a : Atom) := entry a.prime a.exponent

private theorem sum_logValues (xs : List Atom) (h : ∀ a∈xs,a.valid=true) :
    log (xs.map Atom.value).prod = (xs.map Atom.point).sum + xs.length*log scale := by
  induction xs with
  | nil => simp
  | cons a as_ ih =>
    have ha := h a (by simp)
    have ht : ∀ b∈as_,b.valid=true := fun b hb => h b (by simp [hb])
    have hprod : 0 < (as_.map Atom.value).prod := List.prod_pos fun x hx => by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact b.positive (ht b hb)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      Real.log_mul (a.positive ha).ne' hprod.ne',a.log_value ha,ih ht,Atom.point]
    ring

theorem pointSums {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (he : xs.length=ys.length) (s : Bool) (h : prefixOK s xs ys=true) :
    if s then (ys.map Atom.point).sum < (xs.map Atom.point).sum
    else (ys.map Atom.point).sum ≤ (xs.map Atom.point).sum := by
  have hh := prefixOK_sound hx hy s h
  have hpos : 0 < (ys.map Atom.value).prod := List.prod_pos fun v hv => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact a.positive (hy a ha)
  cases s with
  | false =>
    have hl := log_le_log hpos hh
    rwa [sum_logValues _ hy,sum_logValues _ hx,he,add_le_add_iff_right] at hl
  | true =>
    have hl := log_lt_log hpos hh
    rwa [sum_logValues _ hy,sum_logValues _ hx,he,add_lt_add_iff_right] at hl

def finalAtom : Atom := ⟨2,256,4096,4096⟩

private theorem final_valid : finalAtom.valid=true := by decide +kernel

private theorem get_valid (xs : List Atom) (h : ∀ a∈xs,a.valid=true) (i : ℕ) :
    (xs.getD i finalAtom).valid=true := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact final_valid

private theorem take_sum {α : Type} (xs : List α) (d : α) (f : α → ℝ) (i : ℕ) (hi : i ≤ xs.length) :
    ((xs.take i).map f).sum = ∑ j∈Finset.range i,f (xs.getD j d) := by
  induction xs generalizing i with
  | nil =>
    have hz : i=0 := by simpa using hi
    subst i
    simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h : i ≤ xs.length := by simpa using hi
      rw [Finset.sum_range_succ']
      simp [add_comm]
      simpa using ih i h

def prefixChecks (xs ys : List Atom) : Bool :=
  decide (xs.length=ys.length) &&
  (List.range xs.length).all (fun k => decide ((xs.getD k finalAtom).limit ≤ (xs.getD (k+1) finalAtom).limit)) &&
  (List.range (xs.length+1)).all (fun k => prefixOK false (xs.take k) (ys.take k)) &&
  prefixOK true xs ys

theorem prefixChecks_sound {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (hc : prefixChecks xs ys=true) {t : ℝ} (ht : 0 < t) :
    (ys.map (fun a => g t a.point)).sum < (xs.map (fun a => g t a.point)).sum := by
  simp only [prefixChecks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨he,hord⟩,hweak⟩,hstrict⟩ := hc
  let x (i : ℕ) := (xs.getD i finalAtom).point
  let y (i : ℕ) := (ys.getD i finalAtom).point
  have sorted (i : ℕ) (hi : i < xs.length) : x i ≤ x (i+1) := by
    have h1 := (of_decide_eq_true (get_valid xs hx i)).1
    have h2 := (of_decide_eq_true (get_valid xs hx (i+1))).1
    change entry _ _ ≤ entry _ _
    rw [entry_eq h1,entry_eq h2]
    have ha : (1:ℝ) < ((xs.getD i finalAtom).prime:ℝ)^((xs.getD i finalAtom).exponent+1) :=
      one_lt_pow₀ (by exact_mod_cast h1) (by omega)
    exact log_le_log (log_pos ha) (log_le_log (zero_lt_one.trans ha) (by exact_mod_cast hord i hi))
  have weak (i : ℕ) (hi : i ≤ xs.length) : 0 ≤ ∑ j∈Finset.range i,(x j-y j) := by
    have ht' := pointSums (xs:=(xs.take i)) (ys:=(ys.take i))
      (fun a ha => hx a (List.mem_of_mem_take ha)) (fun a ha => hy a (List.mem_of_mem_take ha))
      (by simp [he]) false (hweak i (by omega))
    change ((ys.take i).map Atom.point).sum ≤ ((xs.take i).map Atom.point).sum at ht'
    rw [take_sum _ finalAtom _ i hi,take_sum _ finalAtom _ i (he ▸ hi)] at ht'
    exact (by simpa only [Finset.sum_sub_distrib,sub_nonneg,x,y] using ht')
  have strict := pointSums hx hy he true hstrict
  change (ys.map Atom.point).sum < (xs.map Atom.point).sum at strict
  have ly (f : Atom → ℝ) : (ys.map f).sum=∑ j∈Finset.range xs.length,f (ys.getD j finalAtom) := by
    simpa [he] using take_sum ys finalAtom f xs.length he.le
  have lx (f : Atom → ℝ) : (xs.map f).sum=∑ j∈Finset.range xs.length,f (xs.getD j finalAtom) := by
    simpa using take_sum xs finalAtom f xs.length le_rfl
  rw [ly,lx] at strict
  rw [ly,lx]
  apply prefix_dominates ht x y _ sorted weak
  simpa only [x,y,Finset.sum_sub_distrib,sub_pos] using strict

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

private theorem log_thresholds (t : ℝ) (ht : 0 < t) (xs : List Atom) (hx : ∀ a∈xs,a.valid=true) :
    0 < realFactors t (xs.map Atom.limit) ∧
    log (realFactors t (xs.map Atom.limit))=(xs.map (fun a => g t a.point)).sum := by
  induction xs with
  | nil => simp [realFactors]
  | cons a xs ih =>
    have hp := (of_decide_eq_true (hx a (by simp))).1
    have ha : 1 < a.limit := Nat.one_lt_pow (by omega) hp
    have hv := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast ha : 1 < (a.limit:ℝ)) (neg_neg_of_pos ht))
    have ha' : 0 < (a.prime:ℝ) := by exact_mod_cast zero_lt_one.trans hp
    obtain ⟨hpos,hs⟩ := ih (fun b hb => hx b (by simp [hb]))
    change 0 < (1-(a.limit:ℝ)^(-t))*realFactors t (xs.map Atom.limit) ∧ _
    refine ⟨mul_pos hv hpos,?_⟩
    change log ((1-(a.limit:ℝ)^(-t))*realFactors t (xs.map Atom.limit)) = g t a.point+_
    rw [log_mul hv.ne' hpos.ne',hs,Atom.point,g_entry hp,Atom.limit,Nat.cast_pow,← transpose_rpow ha']
    rfl

theorem ordinary_factors {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (hc : prefixChecks xs ys=true) {t : ℝ} (ht : 0 < t) :
    realFactors t (ys.map Atom.limit) < realFactors t (xs.map Atom.limit) := by
  obtain ⟨h1,h2⟩ := log_thresholds t ht xs hx
  obtain ⟨h3,h4⟩ := log_thresholds t ht ys hy
  apply (Real.log_lt_log_iff h3 h1).mp
  rw [h2,h4]
  exact prefixChecks_sound hx hy hc ht

def atomsOf (logs : ℕ → ℕ × ℕ) (side : Bool) : Signature → List Atom
  | [] => []
  | (p,a,b)::rest =>
    if a=b then atomsOf logs side rest
    else ⟨p,if side then a else b,(logs p).1,(logs p).2⟩ :: atomsOf logs side rest

theorem limits_atomsOf (logs : ℕ → ℕ × ℕ) (side : Bool) (xs : Signature) :
    (atomsOf logs side xs).map Atom.limit=thresholds side xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    by_cases he : a=b <;> simp [atomsOf,thresholds,he,Atom.limit,ih]

def orderAtoms (xs : List Atom) := List.insertionSort (fun a b : Atom => a.limit ≤ b.limit) xs

theorem ordinarySignature (xs : Signature) (logs : ℕ → ℕ × ℕ) (h : factorChecks xs=true)
    (hx : ∀ side a,a∈atomsOf logs side xs → a.valid=true)
    (hc : prefixChecks (orderAtoms (atomsOf logs true xs)) (orderAtoms (atomsOf logs false xs))=true)
    {t : ℝ} (ht : 0 < t) : sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  have perm (side : Bool) : (orderAtoms (atomsOf logs side xs)).Perm (atomsOf logs side xs) :=
    List.perm_insertionSort _ _
  have hv (side : Bool) : ∀ a∈orderAtoms (atomsOf logs side xs),a.valid=true :=
    fun a ha => hx side a ((perm side).mem_iff.mp ha)
  have he (side : Bool) : realFactors t ((orderAtoms (atomsOf logs side xs)).map Atom.limit) =
      realFactors t (thresholds side xs) := by
    rw [← limits_atomsOf logs side xs]
    unfold realFactors
    exact (((perm side).map Atom.limit).map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod_eq
  apply signature_compare h ht
  rw [← he true,← he false]
  exact ordinary_factors (hv _) (hv _) hc ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def basis : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

theorem primes_complete {m : ℕ} (hm : 0 < m) (hmax : m ≤ 35468006523084668025340848000)
    (hc : Canonical m) : m.primeFactors ⊆ basis.toFinset := by
  intro q hq
  by_contra hnot
  have hsmall : (List.range 74).all (fun p => decide (p.Prime → p∈basis))=true := by decide +kernel
  have hqmax : 73 < q := by
    by_contra! h
    apply hnot
    exact List.mem_toFinset.mpr ((of_decide_eq_true (List.all_eq_true.mp hsmall q (List.mem_range.mpr (by omega))))
      (Nat.prime_of_mem_primeFactors hq))
  have hbase : basis.all (fun p => decide (p.Prime ∧ p≤73))=true := by decide +kernel
  have hpr {p : ℕ} (hp : p∈basis.toFinset) : p.Prime ∧ p≤73 :=
    of_decide_eq_true (List.all_eq_true.mp hbase p (List.mem_toFinset.mp hp))
  have heq := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : (∏ p∈basis.toFinset,p) ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hpr hp).1.prime
    · intro p hp
      apply ((hpr hp).1.dvd_iff_one_le_factorization hm.ne').mpr
      exact heq.trans_le (hc p q (hpr hp).1 (Nat.prime_of_mem_primeFactors hq) ((hpr hp).2.trans_lt hqmax))
  have hnum : (∏ p∈basis.toFinset,p) = 40729680599249024150621323470 := by decide +kernel
  rw [hnum] at hdvd
  have := Nat.le_of_dvd hm hdvd
  omega

def cost (rows : List ℕ) (e : ℕ → ℕ) := (rows.map (fun p => p^(e p))).prod

theorem cost_basis {m : ℕ} (hm : 0 < m) (hmax : m ≤ 35468006523084668025340848000) (hc : Canonical m) :
    cost basis m.factorization=m := by
  have hs := primes_complete hm hmax hc
  have hd : basis.Nodup := by decide +kernel
  rw [cost,← List.prod_toFinset _ hd]
  refine Eq.trans (Finset.prod_subset hs (fun p hp hnot => ?_)).symm (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have he : m.factorization p=0 := by
    apply not_ne_iff.mp
    intro h
    exact hnot (Finsupp.mem_support_iff.mpr h)
  simp [he]

theorem divisor_monotone {a b : ℕ} (hb : 0 < b) (hd : a ∣ b) (k : ℝ) :
    sigmaR k a ≤ sigmaR k b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hx).trans hd,hb.ne'⟩)
  exact fun i _ _ => Real.rpow_nonneg (by positivity) _

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def primeLogs : ℕ → ℕ × ℕ
  | 2 => (4096,4096)
  | 3 => (6492,6493)
  | 5 => (9510,9511)
  | 7 => (11498,11499)
  | 11 => (14169,14170)
  | 13 => (15157,15158)
  | 17 => (16742,16743)
  | 19 => (17399,17400)
  | 23 => (18528,18529)
  | 29 => (19898,19899)
  | 31 => (20292,20293)
  | 37 => (21337,21338)
  | 41 => (21944,21945)
  | 43 => (22225,22226)
  | 47 => (22751,22752)
  | 53 => (23461,23462)
  | 59 => (24095,24096)
  | 61 => (24292,24293)
  | 67 => (24846,24847)
  | 71 => (25189,25190)
  | 73 => (25353,25354)
  | _ => (0,0)

private theorem certifiedLogs :
    basis.all (fun p => decide (1 < p ∧ 2^(primeLogs p).1 ≤ p^4096 ∧ p^4096 ≤ 2^(primeLogs p).2))=true := by decide +kernel

private theorem validLogs (xs : Signature) (h : ∀ r∈xs,r.1∈basis) (side : Bool) :
    ∀ a∈atomsOf primeLogs side xs,a.valid=true := by
  induction xs with
  | nil => simp [atomsOf]
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    have hb := h (p,a,b) (by simp)
    have hr := ih (fun r hm => h r (by simp [hm]))
    by_cases he : a=b
    · simpa [atomsOf,he] using hr
    · intro v hv
      rw [atomsOf,if_neg he] at hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact List.all_eq_true.mp certifiedLogs _ hb
      · exact hr v hv

def difficultPairs : List (ℕ × ℕ) := [(840,720),
(36756720,21621600),
(61261200,21621600),
(61261200,43243200),
(698377680,551350800),
(698377680,367567200),
(2327925600,2205403200),
(80313433200,73329656400),
(160626866400,146659312800),
(321253732800,293318625600),
(642507465600,586637251200),
(1124388064800,963761198400),
(2248776129600,1927522396800),
(9316358251200,6746328388800),
(9316358251200,8995104518400),
(18632716502400,13492656777600),
(27949074753600,26985313555200),
(32607253879200,27949074753600),
(32607253879200,13492656777600),
(32607253879200,26985313555200),
(65214507758400,55898149507200),
(288807105787200,195643523275200),
(288807105787200,130429015516800),
(288807105787200,279490747536000),
(288807105787200,260858031033600),
(577614211574400,489108808188000),
(577614211574400,391287046550400),
(577614211574400,558981495072000),
(866421317361600,391287046550400),
(866421317361600,782574093100800),
(1010824870255200,866421317361600),
(1010824870255200,978217616376000),
(1010824870255200,391287046550400),
(1010824870255200,782574093100800),
(2021649740510400,1732842634723200),
(2021649740510400,1956435232752000),
(4043299481020800,3912870465504000),
(74801040398884800,64115177484758400),
(74801040398884800,60649492215312000),
(74801040398884800,72779390658374400),
(149602080797769600,121298984430624000),
(3066842656354276800,2628722276875094400),
(3066842656354276800,2244031211966544000),
(3066842656354276800,2692837454359852800),
(3066842656354276800,2992041615955392000),
(6133685312708553600,4488062423933088000),
(6133685312708553600,5385674908719705600),
(9200527969062830400,6732093635899632000),
(9200527969062830400,8976124847866176000),
(131874234223233902400,113035057905629059200),
(131874234223233902400,92005279690628304000),
(131874234223233902400,74053029994895952000),
(131874234223233902400,61336853127085536000),
(131874234223233902400,110406335628753964800),
(131874234223233902400,122673706254171072000),
(131874234223233902400,98737373326527936000),
(263748468446467804800,184010559381256608000),
(263748468446467804800,220812671257507929600),
(395622702669701707200,276015839071884912000),
(395622702669701707200,184010559381256608000),
(395622702669701707200,368021118762513216000),
(18594267025475980238400,11868681080091051216000),
(18594267025475980238400,17407398917466875116800),
(18594267025475980238400,7912454053394034144000),
(18594267025475980238400,15824908106788068288000),
(37188534050951960476800,23737362160182102432000),
(37188534050951960476800,34814797834933750233600),
(92971335127379901192000,87036994587334375584000),
(985496152350226952635200,681789790934119275408000),
(985496152350226952635200,557828010764279407152000),
(985496152350226952635200,818147749120943130489600),
(985496152350226952635200,371885340509519604768000),
(985496152350226952635200,743770681019039209536000),
(985496152350226952635200,522221967524006253504000),
(1970992304700453905270400,1115656021528558814304000),
(1970992304700453905270400,1636295498241886260979200),
(3941984609400907810540800,3068054059203536739336000),
(3941984609400907810540800,2231312043057117628608000),
(4927480761751134763176000,4090738745604715652448000),
(4927480761751134763176000,4908886494725658782937600),
(290721364943316951027384000,162606865137787447184808000),
(290721364943316951027384000,281851899572164908453667200),
(290721364943316951027384000,216809153517049929579744000),
(290721364943316951027384000,159538811078583910445472000),
(290721364943316951027384000,260170984220459915495692800),
(290721364943316951027384000,118259538282027234316224000),
(290721364943316951027384000,289078871356066572772992000),
(290721364943316951027384000,236519076564054468632448000),
(581442729886633902054768000,325213730275574894369616000),
(581442729886633902054768000,563703799144329816907334400),
(581442729886633902054768000,433618307034099859159488000),
(17734003261542334012670424000,9593805043129459383903672000),
(17734003261542334012670424000,14797224727538657693817528000),
(17734003261542334012670424000,16629262074757729598766364800),
(17734003261542334012670424000,12683335480747420880415024000),
(17734003261542334012670424000,12791740057505945845204896000),
(17734003261542334012670424000,8455556987164947253610016000),
(17734003261542334012670424000,13658976671574145563523872000),
(17734003261542334012670424000,16280396436825749257533504000),
(17734003261542334012670424000,15350088069007135014245875200),
(17734003261542334012670424000,6977312758639606824657216000),
(17734003261542334012670424000,16911113974329894507220032000),
(17734003261542334012670424000,9105984447716097042349248000),
(17734003261542334012670424000,17055653410007927793606528000),
(17734003261542334012670424000,11274075982886596338146688000),
(17734003261542334012670424000,13954625517279213649314432000),
(35468006523084668025340848000,19187610086258918767807344000),
(35468006523084668025340848000,29594449455077315387635056000),
(35468006523084668025340848000,33258524149515459197532729600),
(35468006523084668025340848000,25366670961494841760830048000),
(35468006523084668025340848000,25583480115011891690409792000),
(35468006523084668025340848000,16911113974329894507220032000),
(35468006523084668025340848000,30700176138014270028491750400),
(35468006523084668025340848000,33822227948659789014440064000)]
private def comparisonList : List (ℕ × ℕ) → Prop
  | [] => True
  | (n,m)::xs => (∀ t : ℝ, 0 < t → sigmaR (-t) m < sigmaR (-t) n) ∧ comparisonList xs

set_option maxRecDepth 100000 in
private theorem verifiedDifficult : comparisonList difficultPairs :=
  ⟨exceptionalPair0,⟨exceptionalPair1,⟨exceptionalPair2,⟨exceptionalPair3,⟨exceptionalPair4,⟨exceptionalPair5,⟨exceptionalPair6,⟨exceptionalPair7,⟨exceptionalPair8,⟨exceptionalPair9,⟨exceptionalPair10,⟨exceptionalPair11,⟨exceptionalPair12,⟨exceptionalPair13,⟨exceptionalPair14,⟨exceptionalPair15,⟨exceptionalPair16,⟨exceptionalPair17,⟨exceptionalPair18,⟨exceptionalPair19,⟨exceptionalPair20,⟨exceptionalPair21,⟨exceptionalPair22,⟨exceptionalPair23,⟨exceptionalPair24,⟨exceptionalPair25,⟨exceptionalPair26,⟨exceptionalPair27,⟨exceptionalPair28,⟨exceptionalPair29,⟨exceptionalPair30,⟨exceptionalPair31,⟨exceptionalPair32,⟨exceptionalPair33,⟨exceptionalPair34,⟨exceptionalPair35,⟨exceptionalPair36,⟨exceptionalPair37,⟨exceptionalPair38,⟨exceptionalPair39,⟨exceptionalPair40,⟨exceptionalPair41,⟨exceptionalPair42,⟨exceptionalPair43,⟨exceptionalPair44,⟨exceptionalPair45,⟨exceptionalPair46,⟨exceptionalPair47,⟨exceptionalPair48,⟨exceptionalPair49,⟨exceptionalPair50,⟨exceptionalPair51,⟨exceptionalPair52,⟨exceptionalPair53,⟨exceptionalPair54,⟨exceptionalPair55,⟨exceptionalPair56,⟨exceptionalPair57,⟨exceptionalPair58,⟨exceptionalPair59,⟨exceptionalPair60,⟨exceptionalPair61,⟨exceptionalPair62,⟨exceptionalPair63,⟨exceptionalPair64,⟨exceptionalPair65,⟨exceptionalPair66,⟨exceptionalPair67,⟨exceptionalPair68,⟨exceptionalPair69,⟨exceptionalPair70,⟨exceptionalPair71,⟨exceptionalPair72,⟨exceptionalPair73,⟨exceptionalPair74,⟨exceptionalPair75,⟨exceptionalPair76,⟨exceptionalPair77,⟨exceptionalPair78,⟨exceptionalPair79,⟨exceptionalPair80,⟨exceptionalPair81,⟨exceptionalPair82,⟨exceptionalPair83,⟨exceptionalPair84,⟨exceptionalPair85,⟨exceptionalPair86,⟨exceptionalPair87,⟨exceptionalPair88,⟨exceptionalPair89,⟨exceptionalPair90,⟨exceptionalPair91,⟨exceptionalPair92,⟨exceptionalPair93,⟨exceptionalPair94,⟨exceptionalPair95,⟨exceptionalPair96,⟨exceptionalPair97,⟨exceptionalPair98,⟨exceptionalPair99,⟨exceptionalPair100,⟨exceptionalPair101,⟨exceptionalPair102,⟨exceptionalPair103,⟨exceptionalPair104,⟨exceptionalPair105,⟨exceptionalPair106,⟨exceptionalPair107,⟨exceptionalPair108,⟨exceptionalPair109,⟨exceptionalPair110,⟨exceptionalPair111,⟨exceptionalPair112,⟨exceptionalPair113,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem difficult_sound (xs : List (ℕ × ℕ)) (h : comparisonList xs) {n m : ℕ} (hm : (n,m)∈xs)
    {t : ℝ} (ht : 0 < t) : sigmaR (-t) m < sigmaR (-t) n := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rcases List.mem_cons.mp hm with he|he
    · cases he
      exact h.1 t ht
    · exact ih h.2 he

def verifyPair (xs : Signature) : Bool :=
  (factorChecks xs && xs.all (fun r => basis.contains r.1) &&
    prefixChecks (orderAtoms (atomsOf primeLogs true xs)) (orderAtoms (atomsOf primeLogs false xs))) ||
    difficultPairs.contains (number true xs,number false xs)

theorem verifyPair_sound (xs : Signature) (h : verifyPair xs=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  simp only [verifyPair,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  rcases h with ⟨⟨hf,hm⟩,hc⟩|he
  · exact ordinarySignature xs primeLogs hf (validLogs xs hm) hc ht
  · exact difficult_sound _ verifiedDifficult he ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

def firstProduct : ℕ → ℕ
  | 2 => 2
  | 3 => 6
  | 5 => 30
  | 7 => 210
  | 11 => 2310
  | 13 => 30030
  | 17 => 510510
  | 19 => 9699690
  | 23 => 223092870
  | 29 => 6469693230
  | 31 => 200560490130
  | 37 => 7420738134810
  | 41 => 304250263527210
  | 43 => 13082761331670030
  | 47 => 614889782588491410
  | 53 => 32589158477190044730
  | 59 => 1922760350154212639070
  | 61 => 117288381359406970983270
  | 67 => 7858321551080267055879090
  | 71 => 557940830126698960967415390
  | 73 => 40729680599249024150621323470
  | p => (basis.filter (fun q => q≤p)).prod

private theorem firstProduct_eq (p : ℕ) : firstProduct p=(basis.filter (fun q => q≤p)).prod := by
  unfold firstProduct
  split <;> rfl

theorem basis_prime {p : ℕ} (h : p∈basis) : p.Prime :=
  of_decide_eq_true (List.all_eq_true.mp (show basis.all (fun q => decide q.Prime)=true by decide +kernel) p h)

theorem firstProduct_ge {p : ℕ} (h : p∈basis) : 1 < firstProduct p :=
  of_decide_eq_true (List.all_eq_true.mp (show basis.all (fun q => decide (1 < firstProduct q))=true by decide +kernel) p h)

theorem cost_pos (f : ℕ → ℕ) : 0 < cost basis f := by
  apply List.prod_pos
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact pow_pos (basis_prime hp).pos _

theorem cost_le (ps : List ℕ) (f g : ℕ → ℕ) (hp : ∀ p∈ps,0 < p)
    (h : ∀ p∈ps,f p ≤ g p) : cost ps f ≤ cost ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (hp _ (by simp)) (h _ (by simp)))
      (ih (fun q hq => hp q (by simp [hq])) (fun q hq => h q (by simp [hq])))

theorem cost_dvd (ps : List ℕ) (f g : ℕ → ℕ) (h : ∀ p∈ps,f p ≤ g p) : cost ps f ∣ cost ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (h _ (by simp))) (ih (fun q hq => h q (by simp [hq])))

theorem cost_eq (ps : List ℕ) (f g : ℕ → ℕ) (h : ∀ p∈ps,f p=g p) : cost ps f=cost ps g := by
  unfold cost
  congr 1
  exact List.map_congr_left (fun x hx => by rw [h x hx])

theorem cost_add (ps : List ℕ) (f g : ℕ → ℕ) :
    cost ps (fun p => f p+g p)=cost ps f*cost ps g := by
  induction ps with
  | nil => simp [cost]
  | cons p ps ih =>
    change p^(f p+g p)*cost ps (fun q => f q+g q)=(p^f p*cost ps f)*(p^g p*cost ps g)
    rw [ih,pow_add]; ring

theorem cost_first (ps : List ℕ) (p e : ℕ) :
    cost ps (fun q => if q≤p then e else 0)=(ps.filter (fun q => q≤p)).prod^e := by
  induction ps with
  | nil => simp [cost]
  | cons z ps ih =>
    change z^(if z≤p then e else 0)*cost ps _=_
    rw [ih]
    by_cases h : z≤p <;> simp [h,mul_pow]

def Desc (f : ℕ → ℕ) : Prop := ∀ p∈basis,∀ q∈basis,p≤q → f q ≤ f p

theorem residual_cap {b : ℕ → ℕ} (hb : Desc b) {p : ℕ} (hp : p∈basis) {slack : ℕ}
    (h : cost basis b ≤ slack) : b p ≤ Nat.log (firstProduct p) slack := by
  apply Nat.le_log_of_pow_le (firstProduct_ge hp)
  rw [firstProduct_eq,← cost_first]
  apply (cost_le basis _ b (fun q hq => (basis_prime hq).pos) _).trans h
  intro q hq
  split_ifs with he
  · exact hb q hq p hp he
  · exact Nat.zero_le _

theorem bump_cost (fix : ℕ → ℕ) (p : ℕ) :
    cost basis (fun q => fix q + if q≤p then 1 else 0)=cost basis fix * firstProduct p := by
  rw [cost_add,cost_first,pow_one,firstProduct_eq]

theorem residual_split (b : ℕ → ℕ) {p : ℕ} (hp : p∈basis) (hpos : 0 < b p) (hb : Desc b)
    (hzero : ∀ q∈basis,p < q → b q=0) :
    cost basis b = firstProduct p*cost basis (fun q => b q-1) := by
  rw [firstProduct_eq,← pow_one (basis.filter (fun q => q≤p)).prod,← cost_first,← cost_add]
  apply cost_eq
  intro q hq
  by_cases h : q≤p
  · have hv := hb q hq p hp h
    simp only [if_pos h]
    omega
  · simp [h,hzero q hq (by omega)]

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

inductive SearchTree where
  | leaf
  | fork (p : ℕ) (lo hi : SearchTree)

def boundExponent (top slack q : ℕ) := if q≤top then Nat.log (firstProduct q) slack else 0

def signatureFor (a f : ℕ → ℕ) : Signature := basis.map (fun p => (p,a p,f p))

private theorem num_map (ps : List ℕ) (a b : ℕ → ℕ) (side : Bool) :
    number side (ps.map fun p => (p,a p,b p)) = cost ps (if side then a else b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases side <;> simp [cost,number,ih]

def splitOK (top slack p : ℕ) : Bool := basis.contains p && decide (p ≤ top) &&
  basis.all (fun q => decide (p < q → q ≤ top → slack < firstProduct q))

def divisorCount (side : Bool) : Signature → ℕ
  | [] => 1
  | (_,a,b)::xs => ((if side then a else b)+1)*divisorCount side xs

private theorem count_eq (xs : Signature) (hc : factorChecks xs=true) (side : Bool) :
    (number side xs).divisors.card=divisorCount side xs := by
  induction xs with
  | nil => simp [number,divisorCount]
  | cons row xs ih =>
    obtain ⟨p,a,b⟩ := row
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,ha,hb⟩,hr⟩ := hc
    have hco (n : ℕ) (h : n%p≠0) : p.Coprime n := hp.coprime_iff_not_dvd.mpr (fun hd => h (Nat.mod_eq_zero_of_dvd hd))
    cases side with
    | false =>
      simp only [number,divisorCount,Bool.false_eq_true,if_false,(hco _ hb).pow_left b |>.card_divisors_mul]
      rw [ih hr]
      simp [Nat.divisors_prime_pow hp]
    | true =>
      simp only [number,divisorCount,if_true,(hco _ ha).pow_left a |>.card_divisors_mul]
      rw [ih hr]
      simp [Nat.divisors_prime_pow hp]

def zeroCheck (xs : Signature) := factorChecks xs && decide (divisorCount false xs < divisorCount true xs)

theorem zeroCheck_sound (xs : Signature) (h : zeroCheck xs=true) :
    sigmaR 0 (number false xs) < sigmaR 0 (number true xs) := by
  simp only [zeroCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa [sigmaR,count_eq _ h.1] using h.2


/-- One certificate proves strict comparison at zero and at every negative exponent. -/
def fullPair (xs : Signature) := zeroCheck xs && verifyPair xs

theorem fullPair_sound (xs : Signature) (h : fullPair xs=true) {t : ℝ} (ht : 0 ≤ t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  obtain ⟨hz,hr⟩ := Bool.and_eq_true_iff.mp h
  rcases ht.eq_or_lt with he|hp
  · subst t
    simpa using zeroCheck_sound xs hz
  · exact verifyPair_sound xs hr hp


private theorem coprime_number {p : ℕ} (ps : List ℕ) (a b : ℕ → ℕ) (side : Bool)
    (hc : ∀ q ∈ ps, p.Coprime q) :
    p.Coprime (number side (ps.map fun q => (q,a q,b q))) := by
  induction ps with
  | nil => simp [number]
  | cons q qs ih =>
    simp only [List.map_cons, number, Nat.coprime_mul_iff_right]
    exact ⟨(hc q (by simp)).pow_right _, ih (fun r hr => hc r (by simp [hr]))⟩

private theorem checks_of_distinct_primes (ps : List ℕ) (a b : ℕ → ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Pairwise Nat.Coprime) :
    factorChecks (ps.map fun q => (q,a q,b q)) = true := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    have pp := hp p (by simp)
    obtain ⟨hcop,hr⟩ := List.pairwise_cons.mp hd
    have hv (side : Bool) : number side (qs.map fun q => (q,a q,b q)) % p ≠ 0 := by
      intro hz
      exact pp.coprime_iff_not_dvd.mp (coprime_number qs a b side hcop) (Nat.dvd_of_mod_eq_zero hz)
    simp only [List.map_cons,factorChecks,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨pp,hv true,hv false⟩,ih (fun q hq => hp q (by simp [hq])) hr⟩

private theorem basisChecks (a b : ℕ → ℕ) : factorChecks (signatureFor a b) = true := by
  apply checks_of_distinct_primes
  · have h : basis.all (fun p => decide p.Prime) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · decide +kernel

/-- At a tree leaf the primes come from the fixed certified basis. -/
def canonicalPair (a b : ℕ → ℕ) :=
  let xs := signatureFor a b
  decide (divisorCount false xs < divisorCount true xs) &&
    (prefixChecks (orderAtoms (atomsOf primeLogs true xs)) (orderAtoms (atomsOf primeLogs false xs)) ||
      difficultPairs.contains (number true xs, number false xs))

theorem canonicalPair_sound {a b : ℕ → ℕ} (hc : canonicalPair a b = true) {t : ℝ} (ht : 0 ≤ t) :
    sigmaR (-t) (number false (signatureFor a b)) < sigmaR (-t) (number true (signatureFor a b)) := by
  have hb : (signatureFor a b).all (fun r => basis.contains r.1) = true := by
    simp [signatureFor,List.all_eq_true]
  apply fullPair_sound _ _ ht
  simpa only [canonicalPair,fullPair,zeroCheck,verifyPair,basisChecks,hb,Bool.true_and] using hc


def checkTree (n previous : ℕ) (a : ℕ → ℕ) : SearchTree → ℕ → ℕ → (ℕ → ℕ) → Bool
  | .leaf,top,m,f =>
    let high := fun q => f q+boundExponent top ((n-1)/m) q
    decide (cost basis high < previous) || canonicalPair a high
  | .fork p l r,top,m,f =>
    splitOK top ((n-1)/m) p && checkTree n previous a l (p-1) m f &&
      checkTree n previous a r p (m*firstProduct p) (fun q => f q+if q≤p then 1 else 0)

theorem checkTree_sound {n previous : ℕ} {a : ℕ → ℕ} (ha : cost basis a=n)
    (tree : SearchTree) {top m : ℕ} {f b : ℕ → ℕ} (hm : m=cost basis f)
    (hc : checkTree n previous a tree top m f=true) (hs : Desc b)
    (outside : ∀ q∈basis,top < q → b q=0) (hlt : m*cost basis b < n)
    {t : ℝ} (ht : 0 ≤ t) (hprev : ∀ v : ℕ,0 < v → v < previous → sigmaR (-t) v < sigmaR (-t) n) :
    sigmaR (-t) (m*cost basis b) < sigmaR (-t) n := by
  have hpos : 0 < m := hm ▸ cost_pos f
  have hsl : cost basis b ≤ (n-1)/m := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; omega)
  induction tree generalizing top m f b with
  | leaf =>
    let e := fun q => boundExponent top ((n-1)/m) q
    have hcap : ∀ q∈basis,b q ≤ e q := by
      intro q hq
      by_cases h : q≤top
      · simpa [e,boundExponent,h] using residual_cap hs hq hsl
      · simp [e,boundExponent,h,outside q hq (by omega)]
    have hd := cost_dvd basis b e hcap
    have hd' : m*cost basis b ∣ cost basis (fun q => f q+e q) := by
      rw [cost_add,← hm]
      exact Nat.mul_dvd_mul_left _ hd
    have hu := cost_pos (fun q => f q+e q)
    rcases Bool.or_eq_true_iff.mp hc with hsmall|hwin
    · exact hprev _ (Nat.mul_pos hpos (cost_pos b)) ((Nat.le_of_dvd hu hd').trans_lt (of_decide_eq_true hsmall))
    · have h := canonicalPair_sound hwin ht
      change sigmaR (-t) (number false (signatureFor a (fun q => f q+e q))) <
        sigmaR (-t) (number true (signatureFor a (fun q => f q+e q))) at h
      simp only [signatureFor,num_map,Bool.false_eq_true,if_false,if_true,ha] at h
      exact (divisor_monotone hu hd' (-t)).trans_lt h
  | fork p l r il ir =>
    simp only [checkTree,Bool.and_eq_true,splitOK,List.contains_iff_mem,decide_eq_true_eq,
      List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hp,hpt⟩,hnxt⟩,hl⟩,hr⟩ := hc
    have hz (q : ℕ) (hq : q∈basis) (h : p < q) : b q=0 := by
      by_cases hh : top < q
      · exact outside q hq hh
      · have hk := hnxt q hq h (by omega)
        have hx := residual_cap hs hq hsl
        have hy := Nat.log_of_lt hk
        omega
    by_cases hbp : b p=0
    · apply il hm hl hs _ hlt hpos hsl
      intro q hq hq'
      rcases eq_or_lt_of_le (show p ≤ q by omega) with rfl|hh
      · exact hbp
      · exact hz q hq hh
    · let b' := fun q => b q-1
      have split := residual_split b hp (Nat.pos_of_ne_zero hbp) hs hz
      have he : m*cost basis b=m*firstProduct p*cost basis b' := by rw [split,Nat.mul_assoc]
      rw [he]
      apply ir (by rw [bump_cost,← hm]) hr (fun j hj k hk h => Nat.sub_le_sub_right (hs j hj k hk h) 1)
        (fun q hq hh => by simp [hz q hq hh]) (he ▸ hlt)
      · exact Nat.mul_pos hpos (zero_lt_one.trans (firstProduct_ge hp))
      · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hpos (zero_lt_one.trans (firstProduct_ge hp)))).mpr
        rw [Nat.mul_comm]
        change m*firstProduct p*cost basis b' ≤ n-1
        omega

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def Nonpositive (n : ℕ) : Prop := ∀ t : ℝ,0 ≤ t → ∀ m : ℕ,0 < m → m < n → sigmaR (-t) m < sigmaR (-t) n

theorem one_nonpositive : Nonpositive 1 := fun _ _ _ _ _ => by omega

theorem tree_record {n previous : ℕ} (a : ℕ → ℕ) (tree : SearchTree)
    (ha : cost basis a=n) (hmax : n ≤ 35468006523084668025340848000)
    (h : checkTree n previous a tree 73 1 (fun _ => 0)=true) (prev : Nonpositive previous)
    (cross : ∀ t : ℝ,0 ≤ t → sigmaR (-t) previous < sigmaR (-t) n) : Nonpositive n := by
  intro t ht
  apply sufficient_canonical ht
  intro m hm hmn hc
  have he := cost_basis hm (hmn.le.trans hmax) hc
  have hs : Desc m.factorization := by
    intro p hp q hq hle
    rcases hle.eq_or_lt with rfl|hlt
    · rfl
    · exact hc p q (basis_prime hp) (basis_prime hq) hlt
  have htop : ∀ q∈basis,73 < q → m.factorization q=0 := by
    intro q hq hgt
    have hh : basis.all (fun p => decide (p≤73))=true := by decide +kernel
    exact False.elim (hgt.not_ge (of_decide_eq_true (List.all_eq_true.mp hh q hq)))
  have hh := checkTree_sound ha tree (m:=1) (f:=fun _ => 0) (by decide +kernel) h hs htop
    (by simpa only [one_mul,he] using hmn) ht (fun v hv hvp => (prev t ht v hv hvp).trans (cross t ht))
  simpa only [one_mul,he] using hh

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
/-- Each 31-bit word stores a splitting prime and two child indices.
The bounded decoder also defines a tree on unused indices. -/
private def nodeChunk : ℕ → ℕ
  | 0 => 0x101e1600603a1c070000280d801050000000a0020322c00c0603801800850010161600602a1c01c00428000098b0030120e00e0041400004058008078700e0010a000002140000305800805870030020a0020121c00c0102800003870010020a00000a1c0040102801000030000020a0020000c000000180000000
  | 1 => 0x3e03c1600007a1c038010281d8188700e0090e0000724400c0e0680301b8b0360310e01c0161c0000d088008198d006032160140621c0c0000280d8000500102e1a00605a2c02808438000158d00302a1600c0521c0a0000280d800850000261a00604a2c02007438000118d0010221600c0421c080000280700105
  | 2 => 0x5e260060ba4417016c68000048705a057160000b22c0381603803802050560540e0aa0621c000038381880005000052260020a24401814068240278b04e0310e09a0981c00000c380e0010500104a2200c0923412011c58000050b0460310e01c08a1c03c0042800821910030421a01406e2c000100880181f8d
  | 3 => 0x607e220fa0f6340001f0580082c0707a079160360e02c1e00c4383b818870000300e0020ea4c0181d088398390d000069160e20dc2c0001c05826837870200040a0da0621c1840c438008359300306a220d20cc340041a0380183385004000060ca0c62c0001905801804870620540e0c20c01c0000a0381400085
  | 4 => 0x770290e11e0601c004270b80304d9307309a2213212634000260680704b8b0960940e00012a1c000010281e80205092090160aa1222c1840a438478188708e0310e11a0601c00000038000459700308a260d21124422021468008438b0030860e00a008142101e458070418b0820810e0000401c080008280083f93
  | 5 => 0xbe0bb2600017a2c00c2f03802833850ba0b722000172340382e0580304a070b60b01a03616a342d02cc5800007870b20b10e0360401c03c00028578560b0ae08f1600015a2c00006c385580d8708e0300e0021525c0182a09853852910000a61601c10c1c29028468000518d00e0a2160100de1c280278582a84f8b
  | 6 => 0x3d0020a1ba1b2342b4370686606d8b0da0310e15a0401c360310586b8630b00008e160021aa74018350b85f069930d20cf220001a234038340582e04a070ce0c91a03619a3433032c58000308b0ca0310e0360381c32031058638630b0000771618a0621c2b40c03861800070c20300e11a0361c004300e80305f97
  | 7 => 0xfe1600c1fa1c02419c287d87b110000fa2201c1f2341343e0584107b8704c0010a1ea1de342b43d068798788b0000f2160360501c3c00c43856814070d80ee161da0001c30806c38000759f0030ea3a0d21d25c3a039098000738d0000e6160061ca1c02c19c287186f110000e2220001c234134380581f06f87
  | 8 => 0xe11e1a23a2382c000070388d88d0700e03d0e212002144603bc683b8830d0001163e00622a741cc450b889887930001121a01c2222c01844038048020510e1082200021a4406c43068268858b03b10a0e212004140a000828838778d0ad1061a1e620a2c31415038000819f0031023a0e62025c4003f0980007f8d
  | 9 => 0x8d0000e00027a7c0184f0e85f09d9713a136260002723400c4e0589b8880700000b0e26a25e440004d088070998d11d132162622601c06c0f438300000512e12c1a18e25a3431c41458958948b12a08f1600018a2c4a00003861000070001263e00624a741cc490b891890930001221a0061fc2c480464880008f91
  | 10 => 0xe15e3e0d22ba74570560b8000ad8d00115a1600e2b21c1a019c28ab8a893000156220362aa34134550581f0a9871520020a0380081454052888000a79105514e1a29a2982c0002c858a582a070551090e29228a3431c52068950a38b1460310e15a0621c51050458950a18b1420300e15a0361c500000389f80007
  | 11 => 0x17e141162fa1562c23430858000bda500317a3e0e62f2745e05ccb8000bb8d0031761600c2ea1c0245d028338000317216c260002e2440385c068268b78b16e16d0e01c0d01c1bc00828b58b31101b16a220c22d2345345a058b382a070ad00f0e2ca2c6342b859068950630b162141162c21562c23423858000afa5
  | 12 => 0x19e1982203633a4418467068cd8cd0b0000ca163320a81c15418038c08cb8d1961411632a1562c65030858000468b0001924a0063227c1cc640e8c78c61700018e1a00631a2c01856438c58c39300018a2201c31234208620581d8a9871861822203630a4447461068798c18b09f0540e3022fe3460059068000638d
  | 13 => 0x1be2209a37a346f06ec580001f0b1ba1b90e01c2a41c42400028db8d8910ad1b62219836a346d06c858000d98b0550200e28c0a81c6c06b068d78d70d0000d71a35a18c2c23431458d58a00b1aa0c3163521842c00000058000d3a50031a63e0e634a7448c690b8d18cf930001a22201c3423417068058b70a987
  | 14 => 0x1de260363ba4418477068ed8ec8b0001da160360121c76075c382a826070290000a3aa3a2441dc75088798e98d1d21471600028c2c74073068e78e70d00012a1a39a18c2c2b431458e58a08b1aa0ed1600039294018720f85f0e39d1c61c02e00038a3400c71058e18e1070000680e3820ce1425419c28df8dc13
  | 15 => 0x1fe1f8260003fa4c06c7f088410fd8d14d1fa163f23ae1c47420438fb8fa110ad1f6223003ea346b46c858f98f70d1f21f11a00035a347c07bc58ca0628b0c50300e3da2822c6544a058070f5a50691ea3e3d23cc740007a068008f38b0081590e3ca3c05c00079088070f18d0081e2160b83c21c25001028ef8eb13
  | 16 => 0xa21e1643a2da1c038704390d9091300021a260364324486085c680008e8b2162141600042a2c06c424390982a0706104c0e42241a442b884088e79078d1cd20e160f00a81c83082c68e78f88d20a1401632a2802c0008214801903a50732063e2f040a748107fcb8001019100e2021a1044022c800784380183407
  | 17 => 0x23e1401632827e2c0008f1480191da507323a3e246472748e08d0b80011b9100e2361a0b846a2c80054c39199169300023226036462448608c0691790a0b00022e1615a0981c8b083488571159122a2281a000452340003c059139070b08d1461600044aa400c89128399119f18f2223a4424385c000880880710f8d
  | 18 => 0x25e2401a4ba4b83400058468f80a18b00025a520104b2942f8960f8e312b9d2562502e0004aa4413495068de1298b2522510e01c1281c25000029279239300024e2615a49a4493092868001258b01b00f0e4924902c06c52c584882a072462412218e48a4473c91069139218b2420310e0ee0601c7cc900691f8a00b
  | 19 => 0x19408e164fa2802c9f050058d489f8b00027a520104f2949e09dcf80085e8b2762723a0004ea440009d068041398b05c1590e4e24d25c0009c0980d9379104d26e1a4da4d82c0005b859359350704d0940e098000149a098c980d933930ad266223364ca34990920580d8b38b26225f2215c4c24473c98068e68a38b
  | 20 => 0x29e2e00053a4c154a70894d94d0d000131165325302c06c760594b82a070f22960e04000214a50a24985694993292290220005222c06c0c039479460d00028e1a00051a2c2b40a439459450b0ad0781611e0a81ca20a0888e7943912862851a00039a34a107bc58571418b0c20310e5024fc34a0082868d493f8d
  | 21 => 0x1cf2257a57834000aec695d8f78b0ae0c51657256834ae0adc68d48ca8d2b61401632856a2c4fc06c395989f8b23e13f16000562ac020ac1485f157a52ae2aa3e00055a3400cab05834955871c11740a55254074000aa098001539104d2a61a54a5482c00017059519508704d2a20e07a0ce14250008294f94a97
  | 22 => 0x1941a5ba11a2c9f04fc580016dab0082da524f05b294b60b50f80016b910002d61a00c5aa2c1a456439699689d0002d22601c4de44b40b20b8001679701b2ce2623a59a44534b3069659650b01b1f9165920a81c3281803963960930ad2c62630058a44a18b1069619610b0ae0781618c0a81cb00ae8895f95f11
  | 23 => 0x2fe0020a05000814bf0bccb80017d970612fa261e65f244be0bd4680017b8d0002f6160c22121cb0cbd0588282a072f22eb263005e24cbc0bbc88000f9112ee2ed1a11a58634a10bb05941818872ea2e2225d25ce44000ba088000f80d2e62e51a35257634b90b8c58570618b2b50000e5c25bc34b808fc696f91f0d
  | 24 => 0x31e23f1a63a47c340006a4698d89f8b31a13f1635211a2c000c61782698bab0be3165255c62a94c50c28f800189930003122201062234c40c3458001878b01b30e0e12a00814c30c2c384b151072a20020a6125fa74000c20b80d983930613062260a608340000ec59819808b01b3021623a0de1cc0075c389897f87
  | 25 => 0x2c933e0e0a800014cf0cc4b80019d970ae33a2667266c44000ce0680019b8b0ad01c0e66a66634000cd0685682b0b3322c21615c18c2ccc0ca498d79979332e32c2200065a4400089c695e9958d0af32a162860601cca0c808993992110003262200064a3465050859919910d1a91f01a6422822c2b83b4598f98e0d
  | 26 => 0x1940ed165c26ba34c6c23458001adaf00835a564f06b2a4d60d4928001ab910003561a00c6aa2c1a4d5039a98338501c0670a6a26947c000d4098071a79108234e1a69a6982c00080059519a58710a0000a69267a74000d20b80d9a39311d3462268a68434000d1068001a18b00e1090e68267e2c06cd00584103787
  | 27 => 0x37e37b1a0006fa34000df058268a90737a378160aa6f22c1841bc39bb99f070f20290e6ea6de5c000dd0b8571b99322a372226e26e034000a2c68579610b36e3662635e6da4ccb8db089b59b48d08d36a1a15c28c2cda0d9c58570558b0c30300e6ca6bc44d90d8888001b19100027f1a6c26c0346a4c9469af8a08b
  | 28 => 0x39e39d1a63c56634e70000598d0468b00039a5e00c732ace60e5548001cb8d001396160065441ce50e3928001c99100e3921a00c7222ce4078438009c7870070670a71a7067c000e3098071c59105c38a1a7127102c00087459c39c28711d3860e01600814e100002804801053823763a0007025c06ce00990c1bf91
  | 29 => 0x1b0600e77a77434000ef0682a9dd8b11d1090e7725e82c2b8ee0585a058873b63ae2e15c76a5c73ced099971d9913b23b11a11a15e34ec0ebc586b8478b0c60310e75a74a4ceb0eac98000d7913aa3a92200057a44ea0e9c68ca1b40d2e43a6161da0361ce90e7c89d19d1110003612274274034b7c654691f0a08b
  | 30 => 0xbe3de567ba7b2a4000f7068039ed8b0693da0e1782e814f60f4528001eb9301b3d62200c7aa342f8f5059e9985870963d20e07a2e814f40f18f8001e79700e3ce2616879a44c14f3069e59e48b01b3ca1607c5441cf2075c38989e3871520040a78a76e74000f10e80d9e1970613c22678277c44000f0068001df8b
  | 31 => 0x3fe3f32e15c7fa5c6bcff099fd9fc110003fa220007f2342b451859fb9fb0d0ad2c31a7ea75e2cfd031858000610b3f23ea265e07e24cfc0fb888001f79108d1f01a7da7d834b7caec69721f58b2b501b0e7d27cc44fa0b8488001f39131d1951a7ca7c834c78b7469f18000b3e208d163520002c000f81a8269efaf
  | 32 => 0x41e1600671e1ca8d07039e38008541a40d3e0008325c06d06098de20b914164141a00082a340009485a09a088b0554121607c1281d040cf838652078740e0010a06000415030ffce8002059d00040a2e1988124d02101488002038d0004061615a2121d01100868002018d0ad199168028002c31c3c458a382a07
  | 33 => 0x43e43d1a15a66434ec10f058558188743a432268728704c0009748a1ba1a9100043622328576350d10cc696f9720d35f2e31686285e450c0b8488001d09139e3e41a00085ad40210b1793c215ab42a42452000852440010a068032138b0694260e84a0ce1408019c2a11a0da50004222601c842440f90806a0fa0e8b
  | 34 => 0x821590e78e00015171140f80022d9701b45a268b28b0440002085a2ba2a0d0004561a0008aa2c1350943a29a290b055340168a267c1c59c4683a27a219d00044e3a15a89a5c2b91309a25a239100044a1a0008922c2b51203818000854464441a00088a342b418859992000b44243b2e15c8825c6bd10099fda1f91
  | 35 => 0x3a3268fa8f6440011f0896f95b0d47a27e1a5be8f2351e0ad4580009f8b476474228ea5c244c74b808a39a388d47239c1a63a63434f880005800237b500646e5e7308daad1b119d48002359100e46a1a00c8d22ce411a038880020546645d4a0008ca4c0391908834a318d462460160008c22c00c7043a2fa2f07
  | 36 => 0xad0600e93a932340012706830a4d8b0ca49a0e03800215261000586624b8b0f00540e92a91874235250e857249971cf4922692291e4400124088001b50d48e48d1a15c19034590ebc5a45a40971cf48a2e5d29124d2212188800243911942e41a90a90635210a1068000570d4820ee167e81862d2011dc9a3fa3f13
  | 37 => 0xe0bc0e2ea008152f12d5480025d9300e4ba220d2972351892e05a5ba0e0703e4b60e0d02e8152d12992800259970554b226378962452c12b868002578d00e2a31695a9542c1552b05841255871090040a95267c1d2a129c382a8048704c0020a94a92c7c001290e856a519714d4a22694293c44001280680da4f8b
  | 38 => 0x3f41a9ba9b84c000ba49a6da6c110004da223289b2342b89085a6ba6b0d4843681a9045c62d3513349a3fa69934304d2229a299e34b7d34068ca0a00b4ce140166342802d3313248a65a651131d31e225c0566353211c46a391f18d0004c67601098ad4e613117a61a5eab0004c22201c982340193005a5fa5f07
  | 39 => 0x4fe1a01c6f82d3f13e4582aa7d8b1314fa0e5fc008153e0cf8386d24d074f64ea3e0009ea742b53d0b879a79934f24f122000492353c13b468002778d4ee06d160000aa2d3b13ac5863a4b8b1b20540e9d29c4742353a0e857273972f04e6269ca9c844000ec88a472718d0d83af169c29aa5d381378b80026f91
  | 40 => 0x51e4711a8e48e234001471d89ba8db551a5185e000a32340046345a8ba882b0005162201ca2a341714505a89a88870035120e00a2e814a8819c2a87a82a900050e2609aa1a441214306a85a838b00050a16010a121d4205d028070338550634b0e07c1fa1d4113dd28002819705550226a02a004400046c5a7fa7e8d
  | 41 => 0xad53e3a35ea7a5ccb94f09a9da9d110002ee22a72a70342b8cc8686c29b8b0c60300ea6aa5e5ceb14d0ba99a99130003f02686ea624535d4c068d58a08b52e52626a5aa564c0014b0980015c1152a529223528f8454a149c696f98d8d4d014016a4aa3e454914888a919701100031d225c0a42354804fc58ca0468b
  | 42 => 0x2fe0670aaba000141800042aadaa72500055a3a036ab25c1855609a80aab915565531a000aaa3406d550588e951075525501623aaa22c4c44283aa799f074491d70ea9aa807c001530f8002a59d0ad54a2ea92a904c0003cc6aa3aa31100040422a8aa84342b551068572a18b3370290ea829d62c35c4145a9fa9b1d
  | 43 => 0x1aa0ab16afaaf24d5f15ec98002181357a5292263a742455e147c8abba91115762e022000aea4400000068072b9bb00a5726a31eae2bd5c15ad58002b79100756e1a0e6ada2ce595b039510020556a55c52000ad25c0015a09826ab3915665641a000aca2c038e3c3ab1ab08b00e562160105441d581578381f2af87
  | 44 => 0x59e0540e2962601d671638f8002cd9f00059a3a0eeb325d66165898002cb8d00016716b2ab244400165088002c98d0ad06d16b22b20342b50046ac797a0b0d714716b1ab0e742b5630e8d7ac59732e58a269cab12456214e068571fa8d58657e2e57eb0a5d4cd6109ac1ac09108d5822215c5c8356007306a422bf8d
  | 45 => 0x485be6a31eb7abd6f16d958002dd910965ba1a0e6b722d6e16dc380187e871590040ab6ab56a40016d0b80dad99304d5b2228c4b62356c16bc58071860b5ae34b0eb5ab581c06c02c39a9802055aa59d4a000b527406d6a0b830ad3931db5a622b4ab4434001690680dad18b0820940eb42b3e2c331680585904087
  | 46 => 0x1a908e161860361d771740ba6eaed975da5d726000bb24c00176088ca0f80d5d65d422352baa45210b906ae9ae88d2df5d21a35456a2c9f45045ae7ae4935ce5cc26000b9a4c000b808ae5ae5112df2e0229a247e3572170c8ae3ae2915235c62263a4f835710e70696fa900d5c24711ab828e234c74f8868072dfbb
  | 47 => 0x610810ebfabf63406d7f06830ad00b5fa4eb16198bf22c6657e03a24000055f65eb3e000bea7c2357d0e863af9973fa5f226be2bde440017c088568578d5ee5ed1a15c1b0357b0ebc58950828b5ea5dd3a15cbd274bc17a0baf3af31300053b26bcabc64400179088570578d5e25e11a9081b0357817785aef8630b
  | 48 => 0x61e6195e000c3a4400d870680330d8b0bd61a0e96c00815861845580030b9300e616220e6c2a3585184c58002dc0b61241c0e0b896c1d84181948003079705560e26536c1a452c18306b05b048b05560a1626eb581d820cf83b03a53870551520ec0abee94001810e856b019714d60226c02bfc44001800680daff8b
  | 49 => 0x4843b01ac7a1dc2d77c30c5b1db171763a6392e0006c84d8e18d4980031b93000636225be3e0358d18c8896fb19912df35f1ac62c5e34b7d8c0691f15a8b4ce14116c5ac4e4d8b18a89800315935752e022a48c5244b818a0698d8a00b62662422c4a8e64548cc788b11a388d5c13e21a000c42f4021881d9cc30fb5
  | 50 => 0x65e6504a000cba7c001970e83bb2d9719b65a26cb2cac44001960880032b8d0ad21316caaca4342b59506a773298b0b411a0eca29d62cce125c5b27b241f00064e3e15ac9a74601930b997325934e564a22c9291a342b963c6b23b1e1d4846463a57ec8a5d91190898003219300036b22c82c80442357908b1fb1f0d
  | 51 => 0x52367e2263aa40340019f1e84133dbb51a67a6acf2cecbc0019e08801b3b8d06951416ceacd8ac0019d0984b339910736721ace2cde2c0019c058032848766e66d0e07c2ea1d3e80002b35b2fa900066a3a000cd25c1559a09982b33916666641a000cca34038e1c5b31b308b061662163b478e1d980cf83a0308d07
  | 52 => 0x69e26000d3a442b4a106b4db4c1119469a22908d3234fd023c5b4bb4a8d4846961abbe1562da50b8c58ca8618b6926862ed22d1e5c001a4098001401168e68c26000d1a4c6a58d88b45b44112df68a225bed12351e03b45b4393f0d2df27d1ad0ad024da11a0c980023a93524682225c063835a018908b3fa3991
  | 53 => 0x6be33e0e2962341daf1abd280035d9f0006ba3a198d725dae1adc98000da0d6b66b52200088c45ad1ac46856b598d0c76b2161b40c01dac13ac586b8d90b6ae6a33e000d5a7c2b9ab0e8d7b559732e6aa26d52d4a44001aa08856b538d0ae6a61611c0a81c595a9068d729b8b6a26933a908d4274bc1a80bb4fb4e13
  | 54 => 0x6de22010dba341cdb7059cb36d870fd0040adb2d94ac001b60b80db6b930066d622daada8340012fc5b69b688b00e6d21600c5441db41b3038ed367876ce0670ad9a0ce1406c0102b65800052fe0010ad92d7aa4001b20e80db63970826c62660ad8a45b11b0468003618d01b6c2161041fa1db01afc590c1e40b
  | 55 => 0x6fe6fa22328dfa45211bf069fa37d8b1420310edf2dee35211be068d50478b6f62e31632a1da2dbd1bacbb48b79976f26f026000de24c6a50d08b77b77112df47a22ddaba234b7dbb0693e15a8b6ea6e626d08dd24dba1a088b73970110002df22dcab8645b911cc8a91a391101b6e27a014dc2ec63db81ab6fb6d2f
  | 56 => 0x71e71c26000e3a3400052c5b8db8b9100071a22000e32342b5c605830822877167141a15ae2a3433150c5b89b890b12a1b21641c0a81dc41c1cf8003879f0ae70e3a39ee1a5cfedc309b85b851100043e222cae1235c20ebc58b08a38b7066f53a908e0a75c11c0cb800143117026ff26000e024c001c0088ca1420d
  | 57 => 0x73e5b70e00e1fa1dcf1ccd580039d9700e73a2609ae7245189ce06ad839b8b7367340e2dce6a1d0945d02a538000573272352000e627406dcc0b88eb979372e72c22000e5a340006e85b95b948d00072a1a09a7942dca1c9458663938b2157260e10200415c90cf838a5aae877227114a000e427c001c80e863b8f97
  | 58 => 0x4841ab1aebaba23537d8c06badba89775a7592e000af85dd61d5898003ab932df4d122eaaea845b9d3448ba9b140d75227d1aaea32835d41d2c9ba7ba71357552426e9ae984548d4a089701ce0d74a74922dc8b8445d20f886ba39f10d5751a91a01ce8af4121d11d8c7ba1b574273d5e000e8244019d006839b9f8b
  | 59 => 0x77e77d1a300bd835df0ebc58f81760b77a7693e15cef27d37dde0e9d53bb9777677226000eea4c001dd088573b98d0c708f16ee2ee0446517888bb7bb68d18076e1a3e018c2ddb03b85992bb58b76a0300e27e0601dda1d70e993bb39d7667642e000eca4c000b988bb1bb0930007622632886845d81d78896fbaf91
  | 60 => 0x45979e16c0ead81de70cf8390988d0779a78952000f327c06de60e8663cb977967952600053235e51e4088003c9910007921a15af222c2c84283bc7bc60d0ad78e1a336f1a2c3684c03bc5bc50b22919a1641c67c1de21ded28003c3a50007863e15cf0a7473de10bbc1bc11300037122f02efe44001e0088570968d
  | 61 => 0x67e39c1af7ae9245ef17088a91ae09100e7ba86090f72f463dee1dbdbbd9350017b62200cf6a341cded05bd9b0d070074b60ef62f50bc001ec0b8073d79311d7ae2217cf5a35eb1eac58073370b7aa7340e2dcf521ca885d02bd3bcdab0007a63a036f4a5c209e909a0b3d1917a27a01a000f42341354185bcfbce8b
  | 62 => 0x7de26000fba44001f7068d48a10b7da7d92e000bb45df61f5498003eb931a97d6225be64235f51f48896fbe9912df1cb1afa2ba235f41bb0680023c0d7ce7c32ef9af985c001738bbe5be4930007ca26dcea5045f21f148b73be3912df7c61a8f02802df10c70696fa670d7c27be26f82f804d5d94909a923df91
  | 63 => 0x7fe1a0aaffa2c3282043bfdbfc0d0557fa1a198ff22d0184c03bfba758b2291b216feafd894001fd12846bf99f0ae7f23a39efe25d4edfc09bf7bf71108d5ee22efcfda35db8ebc5bf5bf09f0ae7ea3e39efd275fa1f9cb8001d5137e67e526000bca4ddc5f908bf1bf10d4845e01ad282822df81f3cebefbed9d
  | 64 => 0x81e81c1601d03a2c70d2d83c0dc0d0703b3540e23400016062021580040b9d01b8162e8b302a4e05204888004098d00e26b1702301c3406e040682ac078b5ad3c70f01b0142c5360305c05a7d070552fe0f01267c1d0181503c03bfb290008063e15b00a743ce010bc01c00930008021a03680c2e001ff088003ff91
  | 65 => 0x83e08d167c427e2e0f20e09c1dc1c9383a5c726000a464db914788c1bc1b117bc6232306a35235d1c6a46800419c700e83286091062f60c20b1d800c178d00382e160d305a1c2f019c2c15c133500082a2601d0524401a0a0685f4138b6706db0f04b032bc002090b8074119305c8222304303e3400208068001cb0b
  | 66 => 0x85e85c229090ba46169a586c2dc2c8d85a6f61a000354348fc5045c2bc241d8568553a000a5a5e152148b8004299700052a270a309e4c6a61409b73b439184e84b22dcf09a461309f4680013e0d84a27e1b09247e355d49f06c23c1e978468452e000e9e5e11210c9a91b74137ca8422308307e36100c6c680018d0d
  | 67 => 0x87e87c163e10fa2ca0c15039760188787a86a4a11b0f2942ba1e0f8e7c3b9d5e78762f0eb0e64c0021d09800247118728702215d0e2452105906c37c370d1af76e1b0db0d62c7c21b05861818873eb0000f0d30b07d37e1a0fa6ec339d8668642e0010ca5c0012209c31c2f93000862263290c24521218069fa0558b
  | 68 => 0x1b89e3a19913a5de5a2709c4dc4c1100089a22037132341853ec5c4bc498d0618961a29b12a2d01a2503a4d0008589278a171223342c00127c5c47c3da900088e4a15b11a7c31e230e947c459788a8882600111244000b0c6c43c411108d8862215d10a3621125c58004418b08d0280f1030fe346be20068d69070b
  | 69 => 0x8be2e01d17a4c0fa2f0885f45d8d8ba8b7160071722c1722e039c78ba058b68b40e2dd16a1cf485d028a9800058b28a15e0011627403a2c0b8de457938ae8ac2200115a34000a8c5c55c540d0008aa1a09b1522c170d503c53c520b4598a61714aa221c1550943c5199f078a211a0e23a2a41e282241580044f9f
  | 70 => 0x8de2e0011ba4cb7e370896fc6d8d4780c2171b31b04cb7e1409c2846b918d68d51b09847e34b745005c69c66178d28d02e0011a25cc754909c22467937ca8ce2308319a34f8c2345c65c64938ca74a27074dc84e3220d88c63c63115765c12318a7c4355d4f88680dc61c700a8c28631f182f5ede301dc5fc59b5
  | 71 => 0x8fe8f14a0011fa942ba3f0f97847d9d7e88fa2f1f31ee4c0023e09846ac4118f68f32215d1ea4537e3d068b08630b86f8f21a4b81dc2e3c2388fa704779f4dd8ee3b1db1d65c0023b0b80021b938ea8e8260011d24cb7e1848c73c72916e78e6229bedec363921646c71b7b0d0001951b1c31a87615a380ec6fc6d17
  | 72 => 0x2cb1b23b23444002470880dc8d8d0617fd1723322c353ba4606c8bbfc8b0000b41722b2262e4506c858468780b2c20540f2231fea40024412846c879f0c790e3ae0921a5e43242098004859300090a2211b212342b83c45c83c829108d9062215cd603641240868d7c818d1d21b2172032002caec8385c3601887
  | 73 => 0x93e2e01d27a4c70e4f08c9dc9d0d0006141b2732702c00e0745c0dc9b879360000b24a002164d249178004999d0559322e8b32624d2c24c08c97c960d01b92e1a09b25a2c5b90983c95c940b29b92a1725278e1c154d4c3c9399f079261300e15b24a1c03c0082c91c892b0009223e15b242743ce480bc8fc8f13
  | 74 => 0x1b94a8e0912930e0c2521eca3ca03b0009462601d28a4401a5106ca1ca10b00051317282db61c0192d83c9fc9ab5
  | _ => 0

def indexedTree : ℕ → ℕ → SearchTree
  | 0,_ => .leaf
  | d+1,i =>
    if i = 0 then .leaf else
      let w := nodeChunk (i/32) >>> (31*(i%32))
      .fork (w%128) (indexedTree d ((w >>> 7)%4096)) (indexedTree d ((w >>> 19)%4096))

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
/-- A node records the residual search region and its accumulated prime exponents. -/
structure ComparisonJob where
  n : ℕ
  previous : ℕ
  exponents : ℕ → ℕ
  tree : SearchTree
  top : ℕ
  multiple : ℕ
  used : ℕ → ℕ

namespace ComparisonJob

abbrev valid (x : ComparisonJob) : Prop :=
  checkTree x.n x.previous x.exponents x.tree x.top x.multiple x.used = true

def splitValid (x : ComparisonJob) : Bool :=
  match x.tree with
  | .leaf => false
  | .fork p _ _ => splitOK x.top ((x.n-1)/x.multiple) p

def child (x : ComparisonJob) (right : Bool) : ComparisonJob :=
  match x.tree with
  | .leaf => x
  | .fork p l r => if right then
      {x with tree := r, top := p, multiple := x.multiple * firstProduct p,
              used := fun q => x.used q + if q ≤ p then 1 else 0}
    else {x with tree := l, top := p-1}

def descend (root : ComparisonJob) : ℕ → ℕ → ComparisonJob
  | 0,_ => root
  | d+1,i => (descend root d (i/2)).child (i%2 == 1)

abbrev Covers (root : ComparisonJob) (d i : ℕ) : Prop := (descend root d i).valid

theorem combine {root : ComparisonJob} {d i : ℕ}
    (hl : Covers root (d+1) (2*i)) (hr : Covers root (d+1) (2*i+1))
    (hs : (descend root d i).splitValid = true := by decide +kernel) : Covers root d i := by
  unfold Covers at *
  have h0 : 2*i/2 = i := by omega
  have h1 : (2*i+1)/2 = i := by omega
  have e0 : 2*i%2 = 0 := by omega
  have e1 : (2*i+1)%2 = 1 := by omega
  simp only [descend,h0,h1,e0,e1] at hl hr
  generalize descend root d i = x at *
  cases x with
  | mk n prev a tree top m f =>
    cases tree with
    | leaf => simp [splitValid] at hs
    | fork p l r =>
      simpa only [valid,checkTree,Bool.and_eq_true] using
        (show (splitOK top ((n-1)/m) p = true ∧ checkTree n prev a l (p-1) m f = true) ∧
          checkTree n prev a r p (m*firstProduct p) (fun q => f q + if q≤p then 1 else 0) = true
          from ⟨⟨hs,hl⟩,hr⟩)

theorem segment {root : ComparisonJob} {d i : ℕ}
    (h : Covers root d i := by as_aux_lemma => decide +kernel) : Covers root d i := h

end ComparisonJob

def ex1 : ℕ → ℕ
  | 2 => 1
  | _ => 0
def treeFor1 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert1 : checkTree 2 1 ex1 treeFor1 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass1 : Nonpositive 1 → Nonpositive 2 := fun h => tree_record ex1 treeFor1 (by decide +kernel) (by decide) cert1 h (fun t ht => fullPair_sound [(2,1,0)] (by decide +kernel) ht)

def ex2 : ℕ → ℕ
  | 2 => 2
  | _ => 0
def treeFor2 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert2 : checkTree 4 2 ex2 treeFor2 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass2 : Nonpositive 2 → Nonpositive 4 := fun h => tree_record ex2 treeFor2 (by decide +kernel) (by decide) cert2 h (fun t ht => fullPair_sound [(2,2,1)] (by decide +kernel) ht)

def ex3 : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | _ => 0
def treeFor3 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert3 : checkTree 6 4 ex3 treeFor3 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass3 : Nonpositive 4 → Nonpositive 6 := fun h => tree_record ex3 treeFor3 (by decide +kernel) (by decide) cert3 h (fun t ht => fullPair_sound [(2,1,2),(3,1,0)] (by decide +kernel) ht)

def ex4 : ℕ → ℕ
  | 2 => 2
  | 3 => 1
  | _ => 0
def treeFor4 := indexedTree 100 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert4 : checkTree 12 6 ex4 treeFor4 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass4 : Nonpositive 6 → Nonpositive 12 := fun h => tree_record ex4 treeFor4 (by decide +kernel) (by decide) cert4 h (fun t ht => fullPair_sound [(2,2,1),(3,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex5 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | _ => 0
def treeFor5 := indexedTree 100 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert5 : checkTree 24 12 ex5 treeFor5 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass5 : Nonpositive 12 → Nonpositive 24 := fun h => tree_record ex5 treeFor5 (by decide +kernel) (by decide) cert5 h (fun t ht => fullPair_sound [(2,3,2),(3,1,1)] (by decide +kernel) ht)

def ex6 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | _ => 0
def treeFor6 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert6 : checkTree 48 24 ex6 treeFor6 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass6 : Nonpositive 24 → Nonpositive 48 := fun h => tree_record ex6 treeFor6 (by decide +kernel) (by decide) cert6 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1)] (by decide +kernel) ht)

def ex7 : ℕ → ℕ
  | 2 => 2
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor7 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert7 : checkTree 60 48 ex7 treeFor7 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass7 : Nonpositive 48 → Nonpositive 60 := fun h => tree_record ex7 treeFor7 (by decide +kernel) (by decide) cert7 h (fun t ht => fullPair_sound [(2,2,4),(3,1,1),(5,1,0)] (by decide +kernel) ht)

def ex8 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor8 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert8 : checkTree 120 60 ex8 treeFor8 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass8 : Nonpositive 60 → Nonpositive 120 := fun h => tree_record ex8 treeFor8 (by decide +kernel) (by decide) cert8 h (fun t ht => fullPair_sound [(2,3,2),(3,1,1),(5,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex9 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor9 := indexedTree 100 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert9 : checkTree 240 120 ex9 treeFor9 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass9 : Nonpositive 120 → Nonpositive 240 := fun h => tree_record ex9 treeFor9 (by decide +kernel) (by decide) cert9 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1),(5,1,1)] (by decide +kernel) ht)

def ex10 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | _ => 0
def treeFor10 := indexedTree 100 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert10 : checkTree 360 240 ex10 treeFor10 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass10 : Nonpositive 240 → Nonpositive 360 := fun h => tree_record ex10 treeFor10 (by decide +kernel) (by decide) cert10 h (fun t ht => fullPair_sound [(2,3,4),(3,2,1),(5,1,1)] (by decide +kernel) ht)

def ex11 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor11 := indexedTree 100 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert11 : checkTree 840 360 ex11 treeFor11 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass11 : Nonpositive 360 → Nonpositive 840 := fun h => tree_record ex11 treeFor11 (by decide +kernel) (by decide) cert11 h (fun t ht => fullPair_sound [(2,3,3),(3,1,2),(5,1,1),(7,1,0)] (by decide +kernel) ht)

def ex12 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor12 := indexedTree 100 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert12 : checkTree 1680 840 ex12 treeFor12 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass12 : Nonpositive 840 → Nonpositive 1680 := fun h => tree_record ex12 treeFor12 (by decide +kernel) (by decide) cert12 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1),(5,1,1),(7,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex13 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor13 := indexedTree 100 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert13 : checkTree 2520 1680 ex13 treeFor13 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass13 : Nonpositive 1680 → Nonpositive 2520 := fun h => tree_record ex13 treeFor13 (by decide +kernel) (by decide) cert13 h (fun t ht => fullPair_sound [(2,3,4),(3,2,1),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex14 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor14 := indexedTree 100 17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert14 : checkTree 5040 2520 ex14 treeFor14 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass14 : Nonpositive 2520 → Nonpositive 5040 := fun h => tree_record ex14 treeFor14 (by decide +kernel) (by decide) cert14 h (fun t ht => fullPair_sound [(2,4,3),(3,2,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex15 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor15 := indexedTree 100 20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert15 : checkTree 10080 5040 ex15 treeFor15 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass15 : Nonpositive 5040 → Nonpositive 10080 := fun h => tree_record ex15 treeFor15 (by decide +kernel) (by decide) cert15 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex16 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor16 := indexedTree 100 23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert16 : checkTree 15120 10080 ex16 treeFor16 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass16 : Nonpositive 10080 → Nonpositive 15120 := fun h => tree_record ex16 treeFor16 (by decide +kernel) (by decide) cert16 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex17 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | _ => 0
def treeFor17 := indexedTree 100 26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert17 : checkTree 25200 15120 ex17 treeFor17 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass17 : Nonpositive 15120 → Nonpositive 25200 := fun h => tree_record ex17 treeFor17 (by decide +kernel) (by decide) cert17 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1)] (by decide +kernel) ht)

def ex18 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor18 := indexedTree 100 31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert18 : checkTree 27720 25200 ex18 treeFor18 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass18 : Nonpositive 25200 → Nonpositive 27720 := fun h => tree_record ex18 treeFor18 (by decide +kernel) (by decide) cert18 h (fun t ht => fullPair_sound [(2,3,4),(3,2,2),(5,1,2),(7,1,1),(11,1,0)] (by decide +kernel) ht)

def ex19 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor19 := indexedTree 100 36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert19 : checkTree 55440 27720 ex19 treeFor19 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass19 : Nonpositive 27720 → Nonpositive 55440 := fun h => tree_record ex19 treeFor19 (by decide +kernel) (by decide) cert19 h (fun t ht => fullPair_sound [(2,4,3),(3,2,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex20 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor20 := indexedTree 100 39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert20 : checkTree 110880 55440 ex20 treeFor20 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass20 : Nonpositive 55440 → Nonpositive 110880 := fun h => tree_record ex20 treeFor20 (by decide +kernel) (by decide) cert20 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex21 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor21 := indexedTree 100 44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert21 : checkTree 166320 110880 ex21 treeFor21 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass21 : Nonpositive 110880 → Nonpositive 166320 := fun h => tree_record ex21 treeFor21 (by decide +kernel) (by decide) cert21 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex22 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor22 := indexedTree 100 47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert22 : checkTree 277200 166320 ex22 treeFor22 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass22 : Nonpositive 166320 → Nonpositive 277200 := fun h => tree_record ex22 treeFor22 (by decide +kernel) (by decide) cert22 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex23 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor23 := indexedTree 100 53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert23 : checkTree 720720 277200 ex23 treeFor23 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass23 : Nonpositive 277200 → Nonpositive 720720 := fun h => tree_record ex23 treeFor23 (by decide +kernel) (by decide) cert23 h (fun t ht => fullPair_sound [(2,4,4),(3,2,2),(5,1,2),(7,1,1),(11,1,1),(13,1,0)] (by decide +kernel) ht)

def ex24 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor24 := indexedTree 100 58

open ComparisonJob in
private def job24 : ComparisonJob := ⟨1441440,720720,ex24,treeFor24,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert24 : ComparisonJob.Covers job24 0 0 :=
  (combine (combine segment segment) segment)

theorem pass24 : Nonpositive 720720 → Nonpositive 1441440 := fun h => tree_record ex24 treeFor24 (by decide +kernel) (by decide) cert24 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex25 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor25 := indexedTree 100 65

open ComparisonJob in
private def job25 : ComparisonJob := ⟨2162160,1441440,ex25,treeFor25,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert25 : ComparisonJob.Covers job25 0 0 :=
  (combine (combine segment segment) segment)

theorem pass25 : Nonpositive 1441440 → Nonpositive 2162160 := fun h => tree_record ex25 treeFor25 (by decide +kernel) (by decide) cert25 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex26 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor26 := indexedTree 100 68

open ComparisonJob in
private def job26 : ComparisonJob := ⟨3603600,2162160,ex26,treeFor26,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert26 : ComparisonJob.Covers job26 0 0 :=
  (combine (combine segment segment) segment)

theorem pass26 : Nonpositive 2162160 → Nonpositive 3603600 := fun h => tree_record ex26 treeFor26 (by decide +kernel) (by decide) cert26 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex27 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor27 := indexedTree 100 75

open ComparisonJob in
private def job27 : ComparisonJob := ⟨7207200,3603600,ex27,treeFor27,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert27 : ComparisonJob.Covers job27 0 0 :=
  (combine (combine (combine segment segment) segment) segment)

theorem pass27 : Nonpositive 3603600 → Nonpositive 7207200 := fun h => tree_record ex27 treeFor27 (by decide +kernel) (by decide) cert27 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex28 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor28 := indexedTree 100 83

open ComparisonJob in
private def job28 : ComparisonJob := ⟨10810800,7207200,ex28,treeFor28,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert28 : ComparisonJob.Covers job28 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass28 : Nonpositive 7207200 → Nonpositive 10810800 := fun h => tree_record ex28 treeFor28 (by decide +kernel) (by decide) cert28 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex29 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor29 := indexedTree 100 95

open ComparisonJob in
private def job29 : ComparisonJob := ⟨36756720,10810800,ex29,treeFor29,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert29 : ComparisonJob.Covers job29 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass29 : Nonpositive 10810800 → Nonpositive 36756720 := fun h => tree_record ex29 treeFor29 (by decide +kernel) (by decide) cert29 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] (by decide +kernel) ht)

def ex30 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor30 := indexedTree 100 108

open ComparisonJob in
private def job30 : ComparisonJob := ⟨61261200,36756720,ex30,treeFor30,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert30 : ComparisonJob.Covers job30 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass30 : Nonpositive 36756720 → Nonpositive 61261200 := fun h => tree_record ex30 treeFor30 (by decide +kernel) (by decide) cert30 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)

def ex31 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor31 := indexedTree 100 118

open ComparisonJob in
private def job31 : ComparisonJob := ⟨122522400,61261200,ex31,treeFor31,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert31 : ComparisonJob.Covers job31 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass31 : Nonpositive 61261200 → Nonpositive 122522400 := fun h => tree_record ex31 treeFor31 (by decide +kernel) (by decide) cert31 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)

def ex32 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor32 := indexedTree 100 128

open ComparisonJob in
private def job32 : ComparisonJob := ⟨183783600,122522400,ex32,treeFor32,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert32 : ComparisonJob.Covers job32 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass32 : Nonpositive 122522400 → Nonpositive 183783600 := fun h => tree_record ex32 treeFor32 (by decide +kernel) (by decide) cert32 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex33 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor33 := indexedTree 100 140

open ComparisonJob in
private def job33 : ComparisonJob := ⟨698377680,183783600,ex33,treeFor33,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert33 : ComparisonJob.Covers job33 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass33 : Nonpositive 183783600 → Nonpositive 698377680 := fun h => tree_record ex33 treeFor33 (by decide +kernel) (by decide) cert33 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] (by decide +kernel) ht)

def ex34 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor34 := indexedTree 100 157

open ComparisonJob in
private def job34 : ComparisonJob := ⟨2327925600,698377680,ex34,treeFor34,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert34 : ComparisonJob.Covers job34 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass34 : Nonpositive 698377680 → Nonpositive 2327925600 := fun h => tree_record ex34 treeFor34 (by decide +kernel) (by decide) cert34 h (fun t ht => fullPair_sound [(2,5,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1)] (by decide +kernel) ht)

def ex35 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor35 := indexedTree 100 170

open ComparisonJob in
private def job35 : ComparisonJob := ⟨3491888400,2327925600,ex35,treeFor35,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert35 : ComparisonJob.Covers job35 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass35 : Nonpositive 2327925600 → Nonpositive 3491888400 := fun h => tree_record ex35 treeFor35 (by decide +kernel) (by decide) cert35 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1)] (by decide +kernel) ht)

def ex36 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor36 := indexedTree 100 193

open ComparisonJob in
private def job36 : ComparisonJob := ⟨80313433200,3491888400,ex36,treeFor36,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert36 : ComparisonJob.Covers job36 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass36 : Nonpositive 3491888400 → Nonpositive 80313433200 := fun h => tree_record ex36 treeFor36 (by decide +kernel) (by decide) cert36 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex37 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor37 := indexedTree 100 214

open ComparisonJob in
private def job37 : ComparisonJob := ⟨160626866400,80313433200,ex37,treeFor37,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert37 : ComparisonJob.Covers job37 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass37 : Nonpositive 80313433200 → Nonpositive 160626866400 := fun h => tree_record ex37 treeFor37 (by decide +kernel) (by decide) cert37 h (fun t ht => fullPair_sound [(2,5,4),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex38 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor38 := indexedTree 100 236

open ComparisonJob in
private def job38 : ComparisonJob := ⟨321253732800,160626866400,ex38,treeFor38,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert38 : ComparisonJob.Covers job38 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)

theorem pass38 : Nonpositive 160626866400 → Nonpositive 321253732800 := fun h => tree_record ex38 treeFor38 (by decide +kernel) (by decide) cert38 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex39 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor39 := indexedTree 100 260

open ComparisonJob in
private def job39 : ComparisonJob := ⟨642507465600,321253732800,ex39,treeFor39,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert39 : ComparisonJob.Covers job39 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) segment) segment) segment) segment)

theorem pass39 : Nonpositive 321253732800 → Nonpositive 642507465600 := fun h => tree_record ex39 treeFor39 (by decide +kernel) (by decide) cert39 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex40 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor40 := indexedTree 100 279

open ComparisonJob in
private def job40 : ComparisonJob := ⟨963761198400,642507465600,ex40,treeFor40,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert40 : ComparisonJob.Covers job40 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)

theorem pass40 : Nonpositive 642507465600 → Nonpositive 963761198400 := fun h => tree_record ex40 treeFor40 (by decide +kernel) (by decide) cert40 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex41 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor41 := indexedTree 100 295

open ComparisonJob in
private def job41 : ComparisonJob := ⟨1124388064800,963761198400,ex41,treeFor41,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert41 : ComparisonJob.Covers job41 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass41 : Nonpositive 963761198400 → Nonpositive 1124388064800 := fun h => tree_record ex41 treeFor41 (by decide +kernel) (by decide) cert41 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex42 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor42 := indexedTree 100 318

open ComparisonJob in
private def job42 : ComparisonJob := ⟨2248776129600,1124388064800,ex42,treeFor42,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert42 : ComparisonJob.Covers job42 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass42 : Nonpositive 1124388064800 → Nonpositive 2248776129600 := fun h => tree_record ex42 treeFor42 (by decide +kernel) (by decide) cert42 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex43 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor43 := indexedTree 100 352

open ComparisonJob in
private def job43 : ComparisonJob := ⟨9316358251200,2248776129600,ex43,treeFor43,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert43 : ComparisonJob.Covers job43 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)

theorem pass43 : Nonpositive 2248776129600 → Nonpositive 9316358251200 := fun h => tree_record ex43 treeFor43 (by decide +kernel) (by decide) cert43 h (fun t ht => fullPair_sound [(2,6,6),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] (by decide +kernel) ht)

def ex44 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor44 := indexedTree 100 380

open ComparisonJob in
private def job44 : ComparisonJob := ⟨18632716502400,9316358251200,ex44,treeFor44,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert44 : ComparisonJob.Covers job44 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass44 : Nonpositive 9316358251200 → Nonpositive 18632716502400 := fun h => tree_record ex44 treeFor44 (by decide +kernel) (by decide) cert44 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex45 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor45 := indexedTree 100 403

open ComparisonJob in
private def job45 : ComparisonJob := ⟨27949074753600,18632716502400,ex45,treeFor45,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert45 : ComparisonJob.Covers job45 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass45 : Nonpositive 18632716502400 → Nonpositive 27949074753600 := fun h => tree_record ex45 treeFor45 (by decide +kernel) (by decide) cert45 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex46 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor46 := indexedTree 100 424

open ComparisonJob in
private def job46 : ComparisonJob := ⟨32607253879200,27949074753600,ex46,treeFor46,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert46 : ComparisonJob.Covers job46 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass46 : Nonpositive 27949074753600 → Nonpositive 32607253879200 := fun h => tree_record ex46 treeFor46 (by decide +kernel) (by decide) cert46 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex47 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor47 := indexedTree 100 458

open ComparisonJob in
private def job47 : ComparisonJob := ⟨65214507758400,32607253879200,ex47,treeFor47,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert47 : ComparisonJob.Covers job47 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass47 : Nonpositive 32607253879200 → Nonpositive 65214507758400 := fun h => tree_record ex47 treeFor47 (by decide +kernel) (by decide) cert47 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex48 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor48 := indexedTree 100 492

open ComparisonJob in
private def job48 : ComparisonJob := ⟨288807105787200,65214507758400,ex48,treeFor48,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert48 : ComparisonJob.Covers job48 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass48 : Nonpositive 65214507758400 → Nonpositive 288807105787200 := fun h => tree_record ex48 treeFor48 (by decide +kernel) (by decide) cert48 h (fun t ht => fullPair_sound [(2,6,6),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex49 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor49 := indexedTree 100 521

open ComparisonJob in
private def job49 : ComparisonJob := ⟨577614211574400,288807105787200,ex49,treeFor49,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert49 : ComparisonJob.Covers job49 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass49 : Nonpositive 288807105787200 → Nonpositive 577614211574400 := fun h => tree_record ex49 treeFor49 (by decide +kernel) (by decide) cert49 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex50 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor50 := indexedTree 100 550

open ComparisonJob in
private def job50 : ComparisonJob := ⟨866421317361600,577614211574400,ex50,treeFor50,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert50 : ComparisonJob.Covers job50 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass50 : Nonpositive 577614211574400 → Nonpositive 866421317361600 := fun h => tree_record ex50 treeFor50 (by decide +kernel) (by decide) cert50 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex51 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor51 := indexedTree 100 573

open ComparisonJob in
private def job51 : ComparisonJob := ⟨1010824870255200,866421317361600,ex51,treeFor51,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert51 : ComparisonJob.Covers job51 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass51 : Nonpositive 866421317361600 → Nonpositive 1010824870255200 := fun h => tree_record ex51 treeFor51 (by decide +kernel) (by decide) cert51 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex52 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor52 := indexedTree 100 603

open ComparisonJob in
private def job52 : ComparisonJob := ⟨2021649740510400,1010824870255200,ex52,treeFor52,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert52 : ComparisonJob.Covers job52 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass52 : Nonpositive 1010824870255200 → Nonpositive 2021649740510400 := fun h => tree_record ex52 treeFor52 (by decide +kernel) (by decide) cert52 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex53 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor53 := indexedTree 100 635

open ComparisonJob in
private def job53 : ComparisonJob := ⟨4043299481020800,2021649740510400,ex53,treeFor53,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert53 : ComparisonJob.Covers job53 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass53 : Nonpositive 2021649740510400 → Nonpositive 4043299481020800 := fun h => tree_record ex53 treeFor53 (by decide +kernel) (by decide) cert53 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex54 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | _ => 0
def treeFor54 := indexedTree 100 690

open ComparisonJob in
private def job54 : ComparisonJob := ⟨74801040398884800,4043299481020800,ex54,treeFor54,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert54 : ComparisonJob.Covers job54 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass54 : Nonpositive 4043299481020800 → Nonpositive 74801040398884800 := fun h => tree_record ex54 treeFor54 (by decide +kernel) (by decide) cert54 h (fun t ht => fullPair_sound [(2,6,7),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] (by decide +kernel) ht)

def ex55 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | _ => 0
def treeFor55 := indexedTree 100 732

open ComparisonJob in
private def job55 : ComparisonJob := ⟨149602080797769600,74801040398884800,ex55,treeFor55,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert55 : ComparisonJob.Covers job55 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass55 : Nonpositive 74801040398884800 → Nonpositive 149602080797769600 := fun h => tree_record ex55 treeFor55 (by decide +kernel) (by decide) cert55 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1)] (by decide +kernel) ht)

def ex56 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor56 := indexedTree 100 793

open ComparisonJob in
private def job56 : ComparisonJob := ⟨3066842656354276800,149602080797769600,ex56,treeFor56,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert56 : ComparisonJob.Covers job56 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass56 : Nonpositive 149602080797769600 → Nonpositive 3066842656354276800 := fun h => tree_record ex56 treeFor56 (by decide +kernel) (by decide) cert56 h (fun t ht => fullPair_sound [(2,6,7),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex57 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor57 := indexedTree 100 860

open ComparisonJob in
private def job57 : ComparisonJob := ⟨6133685312708553600,3066842656354276800,ex57,treeFor57,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert57 : ComparisonJob.Covers job57 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass57 : Nonpositive 3066842656354276800 → Nonpositive 6133685312708553600 := fun h => tree_record ex57 treeFor57 (by decide +kernel) (by decide) cert57 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] (by decide +kernel) ht)

def ex58 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor58 := indexedTree 100 923

open ComparisonJob in
private def job58 : ComparisonJob := ⟨9200527969062830400,6133685312708553600,ex58,treeFor58,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert58 : ComparisonJob.Covers job58 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass58 : Nonpositive 6133685312708553600 → Nonpositive 9200527969062830400 := fun h => tree_record ex58 treeFor58 (by decide +kernel) (by decide) cert58 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] (by decide +kernel) ht)

def ex59 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor59 := indexedTree 100 993

open ComparisonJob in
private def job59 : ComparisonJob := ⟨131874234223233902400,9200527969062830400,ex59,treeFor59,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert59 : ComparisonJob.Covers job59 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass59 : Nonpositive 9200527969062830400 → Nonpositive 131874234223233902400 := fun h => tree_record ex59 treeFor59 (by decide +kernel) (by decide) cert59 h (fun t ht => fullPair_sound [(2,6,6),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] (by decide +kernel) ht)

def ex60 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor60 := indexedTree 100 1070

open ComparisonJob in
private def job60 : ComparisonJob := ⟨263748468446467804800,131874234223233902400,ex60,treeFor60,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert60 : ComparisonJob.Covers job60 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass60 : Nonpositive 131874234223233902400 → Nonpositive 263748468446467804800 := fun h => tree_record ex60 treeFor60 (by decide +kernel) (by decide) cert60 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex61 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor61 := indexedTree 100 1136

open ComparisonJob in
private def job61 : ComparisonJob := ⟨395622702669701707200,263748468446467804800,ex61,treeFor61,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert61 : ComparisonJob.Covers job61 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass61 : Nonpositive 263748468446467804800 → Nonpositive 395622702669701707200 := fun h => tree_record ex61 treeFor61 (by decide +kernel) (by decide) cert61 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] (by decide +kernel) ht)

def ex62 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor62 := indexedTree 100 1223

open ComparisonJob in
private def job62 : ComparisonJob := ⟨18594267025475980238400,395622702669701707200,ex62,treeFor62,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert62 : ComparisonJob.Covers job62 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass62 : Nonpositive 395622702669701707200 → Nonpositive 18594267025475980238400 := fun h => tree_record ex62 treeFor62 (by decide +kernel) (by decide) cert62 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] (by decide +kernel) ht)

def ex63 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor63 := indexedTree 100 1309

open ComparisonJob in
private def job63 : ComparisonJob := ⟨37188534050951960476800,18594267025475980238400,ex63,treeFor63,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert63 : ComparisonJob.Covers job63 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass63 : Nonpositive 18594267025475980238400 → Nonpositive 37188534050951960476800 := fun h => tree_record ex63 treeFor63 (by decide +kernel) (by decide) cert63 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)

def ex64 : ℕ → ℕ
  | 2 => 8
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor64 := indexedTree 100 1396

open ComparisonJob in
private def job64 : ComparisonJob := ⟨74377068101903920953600,37188534050951960476800,ex64,treeFor64,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert64 : ComparisonJob.Covers job64 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass64 : Nonpositive 37188534050951960476800 → Nonpositive 74377068101903920953600 := fun h => tree_record ex64 treeFor64 (by decide +kernel) (by decide) cert64 h (fun t ht => fullPair_sound [(2,8,7),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex65 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor65 := indexedTree 100 1472

open ComparisonJob in
private def job65 : ComparisonJob := ⟨92971335127379901192000,74377068101903920953600,ex65,treeFor65,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert65 : ComparisonJob.Covers job65 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass65 : Nonpositive 74377068101903920953600 → Nonpositive 92971335127379901192000 := fun h => tree_record ex65 treeFor65 (by decide +kernel) (by decide) cert65 h (fun t ht => fullPair_sound [(2,6,8),(3,4,4),(5,3,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)

def ex66 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor66 := indexedTree 100 1570

open ComparisonJob in
private def job66 : ComparisonJob := ⟨985496152350226952635200,92971335127379901192000,ex66,treeFor66,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert66 : ComparisonJob.Covers job66 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass66 : Nonpositive 92971335127379901192000 → Nonpositive 985496152350226952635200 := fun h => tree_record ex66 treeFor66 (by decide +kernel) (by decide) cert66 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] (by decide +kernel) ht)

def ex67 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor67 := indexedTree 100 1661

open ComparisonJob in
private def job67 : ComparisonJob := ⟨1970992304700453905270400,985496152350226952635200,ex67,treeFor67,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert67 : ComparisonJob.Covers job67 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass67 : Nonpositive 985496152350226952635200 → Nonpositive 1970992304700453905270400 := fun h => tree_record ex67 treeFor67 (by decide +kernel) (by decide) cert67 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)

def ex68 : ℕ → ℕ
  | 2 => 8
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor68 := indexedTree 100 1763

open ComparisonJob in
private def job68 : ComparisonJob := ⟨3941984609400907810540800,1970992304700453905270400,ex68,treeFor68,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert68 : ComparisonJob.Covers job68 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass68 : Nonpositive 1970992304700453905270400 → Nonpositive 3941984609400907810540800 := fun h => tree_record ex68 treeFor68 (by decide +kernel) (by decide) cert68 h (fun t ht => fullPair_sound [(2,8,7),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex69 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor69 := indexedTree 100 1862

open ComparisonJob in
private def job69 : ComparisonJob := ⟨4927480761751134763176000,3941984609400907810540800,ex69,treeFor69,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert69 : ComparisonJob.Covers job69 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass69 : Nonpositive 3941984609400907810540800 → Nonpositive 4927480761751134763176000 := fun h => tree_record ex69 treeFor69 (by decide +kernel) (by decide) cert69 h (fun t ht => fullPair_sound [(2,6,8),(3,4,4),(5,3,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)

def ex70 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | _ => 0
def treeFor70 := indexedTree 100 1979

open ComparisonJob in
private def job70 : ComparisonJob := ⟨290721364943316951027384000,4927480761751134763176000,ex70,treeFor70,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert70 : ComparisonJob.Covers job70 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass70 : Nonpositive 4927480761751134763176000 → Nonpositive 290721364943316951027384000 := fun h => tree_record ex70 treeFor70 (by decide +kernel) (by decide) cert70 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] (by decide +kernel) ht)

def ex71 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | _ => 0
def treeFor71 := indexedTree 100 2100

open ComparisonJob in
private def job71 : ComparisonJob := ⟨581442729886633902054768000,290721364943316951027384000,ex71,treeFor71,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert71 : ComparisonJob.Covers job71 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass71 : Nonpositive 290721364943316951027384000 → Nonpositive 581442729886633902054768000 := fun h => tree_record ex71 treeFor71 (by decide +kernel) (by decide) cert71 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1)] (by decide +kernel) ht)

def ex72 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | _ => 0
def treeFor72 := indexedTree 100 2244

open ComparisonJob in
private def job72 : ComparisonJob := ⟨17734003261542334012670424000,581442729886633902054768000,ex72,treeFor72,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert72 : ComparisonJob.Covers job72 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass72 : Nonpositive 581442729886633902054768000 → Nonpositive 17734003261542334012670424000 := fun h => tree_record ex72 treeFor72 (by decide +kernel) (by decide) cert72 h (fun t ht => fullPair_sound [(2,6,7),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex73 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | _ => 0
def treeFor73 := indexedTree 100 2379

open ComparisonJob in
private def job73 : ComparisonJob := ⟨35468006523084668025340848000,17734003261542334012670424000,ex73,treeFor73,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert73 : ComparisonJob.Covers job73 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment)

theorem pass73 : Nonpositive 17734003261542334012670424000 → Nonpositive 35468006523084668025340848000 := fun h => tree_record ex73 treeFor73 (by decide +kernel) (by decide) cert73 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

open OMA.S_oeis_a095849

private def recordList : List ℕ := [1,2,4,6,12,24,48,60,120,240,360,840,1680,2520,5040,10080,15120,25200,27720,55440,110880,166320,277200,720720,1441440,2162160,3603600,7207200,10810800,36756720,61261200,122522400,183783600,698377680,2327925600,3491888400,80313433200,160626866400,321253732800,642507465600,963761198400,1124388064800,2248776129600,9316358251200,18632716502400,27949074753600,32607253879200,65214507758400,288807105787200,577614211574400,866421317361600,1010824870255200,2021649740510400,4043299481020800,74801040398884800,149602080797769600,3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,17734003261542334012670424000,35468006523084668025340848000]

private def eachNonpositive : List ℕ → Prop
  | [] => True
  | n::rest => Nonpositive n ∧ eachNonpositive rest

private theorem listed0 : Nonpositive 1 := one_nonpositive

private theorem listed1 : Nonpositive 2 := pass1 listed0

private theorem listed2 : Nonpositive 4 := pass2 listed1

private theorem listed3 : Nonpositive 6 := pass3 listed2

private theorem listed4 : Nonpositive 12 := pass4 listed3

private theorem listed5 : Nonpositive 24 := pass5 listed4

private theorem listed6 : Nonpositive 48 := pass6 listed5

private theorem listed7 : Nonpositive 60 := pass7 listed6

private theorem listed8 : Nonpositive 120 := pass8 listed7

private theorem listed9 : Nonpositive 240 := pass9 listed8

private theorem listed10 : Nonpositive 360 := pass10 listed9

private theorem listed11 : Nonpositive 840 := pass11 listed10

private theorem listed12 : Nonpositive 1680 := pass12 listed11

private theorem listed13 : Nonpositive 2520 := pass13 listed12

private theorem listed14 : Nonpositive 5040 := pass14 listed13

private theorem listed15 : Nonpositive 10080 := pass15 listed14

private theorem listed16 : Nonpositive 15120 := pass16 listed15

private theorem listed17 : Nonpositive 25200 := pass17 listed16

private theorem listed18 : Nonpositive 27720 := pass18 listed17

private theorem listed19 : Nonpositive 55440 := pass19 listed18

private theorem listed20 : Nonpositive 110880 := pass20 listed19

private theorem listed21 : Nonpositive 166320 := pass21 listed20

private theorem listed22 : Nonpositive 277200 := pass22 listed21

private theorem listed23 : Nonpositive 720720 := pass23 listed22

private theorem listed24 : Nonpositive 1441440 := pass24 listed23

private theorem listed25 : Nonpositive 2162160 := pass25 listed24

private theorem listed26 : Nonpositive 3603600 := pass26 listed25

private theorem listed27 : Nonpositive 7207200 := pass27 listed26

private theorem listed28 : Nonpositive 10810800 := pass28 listed27

private theorem listed29 : Nonpositive 36756720 := pass29 listed28

private theorem listed30 : Nonpositive 61261200 := pass30 listed29

private theorem listed31 : Nonpositive 122522400 := pass31 listed30

private theorem listed32 : Nonpositive 183783600 := pass32 listed31

private theorem listed33 : Nonpositive 698377680 := pass33 listed32

private theorem listed34 : Nonpositive 2327925600 := pass34 listed33

private theorem listed35 : Nonpositive 3491888400 := pass35 listed34

private theorem listed36 : Nonpositive 80313433200 := pass36 listed35

private theorem listed37 : Nonpositive 160626866400 := pass37 listed36

private theorem listed38 : Nonpositive 321253732800 := pass38 listed37

private theorem listed39 : Nonpositive 642507465600 := pass39 listed38

private theorem listed40 : Nonpositive 963761198400 := pass40 listed39

private theorem listed41 : Nonpositive 1124388064800 := pass41 listed40

private theorem listed42 : Nonpositive 2248776129600 := pass42 listed41

private theorem listed43 : Nonpositive 9316358251200 := pass43 listed42

private theorem listed44 : Nonpositive 18632716502400 := pass44 listed43

private theorem listed45 : Nonpositive 27949074753600 := pass45 listed44

private theorem listed46 : Nonpositive 32607253879200 := pass46 listed45

private theorem listed47 : Nonpositive 65214507758400 := pass47 listed46

private theorem listed48 : Nonpositive 288807105787200 := pass48 listed47

private theorem listed49 : Nonpositive 577614211574400 := pass49 listed48

private theorem listed50 : Nonpositive 866421317361600 := pass50 listed49

private theorem listed51 : Nonpositive 1010824870255200 := pass51 listed50

private theorem listed52 : Nonpositive 2021649740510400 := pass52 listed51

private theorem listed53 : Nonpositive 4043299481020800 := pass53 listed52

private theorem listed54 : Nonpositive 74801040398884800 := pass54 listed53

private theorem listed55 : Nonpositive 149602080797769600 := pass55 listed54

private theorem listed56 : Nonpositive 3066842656354276800 := pass56 listed55

private theorem listed57 : Nonpositive 6133685312708553600 := pass57 listed56

private theorem listed58 : Nonpositive 9200527969062830400 := pass58 listed57

private theorem listed59 : Nonpositive 131874234223233902400 := pass59 listed58

private theorem listed60 : Nonpositive 263748468446467804800 := pass60 listed59

private theorem listed61 : Nonpositive 395622702669701707200 := pass61 listed60

private theorem listed62 : Nonpositive 18594267025475980238400 := pass62 listed61

private theorem listed63 : Nonpositive 37188534050951960476800 := pass63 listed62

private theorem listed64 : Nonpositive 74377068101903920953600 := pass64 listed63

private theorem listed65 : Nonpositive 92971335127379901192000 := pass65 listed64

private theorem listed66 : Nonpositive 985496152350226952635200 := pass66 listed65

private theorem listed67 : Nonpositive 1970992304700453905270400 := pass67 listed66

private theorem listed68 : Nonpositive 3941984609400907810540800 := pass68 listed67

private theorem listed69 : Nonpositive 4927480761751134763176000 := pass69 listed68

private theorem listed70 : Nonpositive 290721364943316951027384000 := pass70 listed69

private theorem listed71 : Nonpositive 581442729886633902054768000 := pass71 listed70

private theorem listed72 : Nonpositive 17734003261542334012670424000 := pass72 listed71

private theorem listed73 : Nonpositive 35468006523084668025340848000 := pass73 listed72

private theorem allNonpositive : eachNonpositive recordList :=
  ⟨listed0,⟨listed1,⟨listed2,⟨listed3,⟨listed4,⟨listed5,⟨listed6,⟨listed7,⟨listed8,⟨listed9,⟨listed10,⟨listed11,⟨listed12,⟨listed13,⟨listed14,⟨listed15,⟨listed16,⟨listed17,⟨listed18,⟨listed19,⟨listed20,⟨listed21,⟨listed22,⟨listed23,⟨listed24,⟨listed25,⟨listed26,⟨listed27,⟨listed28,⟨listed29,⟨listed30,⟨listed31,⟨listed32,⟨listed33,⟨listed34,⟨listed35,⟨listed36,⟨listed37,⟨listed38,⟨listed39,⟨listed40,⟨listed41,⟨listed42,⟨listed43,⟨listed44,⟨listed45,⟨listed46,⟨listed47,⟨listed48,⟨listed49,⟨listed50,⟨listed51,⟨listed52,⟨listed53,⟨listed54,⟨listed55,⟨listed56,⟨listed57,⟨listed58,⟨listed59,⟨listed60,⟨listed61,⟨listed62,⟨listed63,⟨listed64,⟨listed65,⟨listed66,⟨listed67,⟨listed68,⟨listed69,⟨listed70,⟨listed71,⟨listed72,⟨listed73,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem nonpositive_records {n : ℕ} (h : n∈recordList) : Nonpositive n := by
  have aux (xs : List ℕ) (hx : eachNonpositive xs) (hm : n∈xs) : Nonpositive n := by
    induction xs with
    | nil => simp at hm
    | cons v vs ih =>
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hx.1
      · exact ih hx.2 hm
  exact aux recordList allNonpositive h


end OMA.LowellAnalytic

theorem OMA.LowellAnalytic.negative_step : OMA.R_oeis_a095849_R1.H2 := by
  intro n hn m hm hmn t ht
  exact OMA.LowellAnalytic.nonpositive_records hn t ht.le m hm hmn


namespace OMA.LowellConclusion
open OMA.S_oeis_a095849 OMA.R_oeis_a095849_R1 OMA.LowellFinite OMA.LowellAnalytic

theorem exact_membership {n : ℕ} : A095849 n ↔ n∈OMA.LowellAnalytic.recordList := by
  refine ⟨universal_in_list,?_⟩
  intro h
  have hall : OMA.LowellAnalytic.recordList.all (fun k => decide (0 < k))=true := by decide +kernel
  have hn := of_decide_eq_true (List.all_eq_true.mp hall n h)
  have hnegative : Nonpositive n := nonpositive_records h
  intro k
  refine ⟨hn,fun m hm hmn => ?_⟩
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · simpa using hnegative (-k) (neg_pos.mpr hk).le m hm hmn
  · simpa using hnegative 0 le_rfl m hm hmn
  · rw [reciprocal_sigma k m,reciprocal_sigma k n]
    have hmpos : (0:ℝ) ≤ sigmaR (-k) m := Finset.sum_nonneg fun d _ => Real.rpow_nonneg (by positivity) _
    have hp := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ m) (by exact_mod_cast hmn.le : (m:ℝ) ≤ n) hk.le
    exact (mul_le_mul_of_nonneg_right hp hmpos).trans_lt
      (mul_lt_mul_of_pos_left (hnegative k hk.le m hm hmn) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

theorem exact_cardinality : Set.ncard {n : ℕ | A095849 n}=74 := by
  have he : {n : ℕ | A095849 n}=(OMA.LowellAnalytic.recordList.toFinset : Set ℕ) := by
    ext n
    simpa using (exact_membership (n:=n))
  rw [he,Set.ncard_coe_finset]
  decide +kernel

theorem greatest_record : IsGreatest {n : ℕ | A095849 n} 35468006523084668025340848000 :=
  ⟨exact_membership.mpr (by decide +kernel),fun _ h => universal_size_le h⟩

end OMA.LowellConclusion

theorem OMA.solution : type_of% @OMA.S_oeis_a095849.main :=
  OMA.R_oeis_a095849_R1.main OMA.LowellFinite.finiteClassification OMA.LowellAnalytic.negative_step
