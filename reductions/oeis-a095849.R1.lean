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
