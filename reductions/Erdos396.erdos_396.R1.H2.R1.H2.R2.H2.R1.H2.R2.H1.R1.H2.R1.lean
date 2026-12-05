import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1

/-!
# Doubling five packed rows and testing the four odd positions

The parent reduction identifies the Fourier correlation with a nine-row
count. Doubling produces its five even positions at positive density:
one of four bounded factors is small enough to absorb a factor two.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1_H2_R1

open Finset
open scoped Classical

theorem certificate_to_pack {Y x : ℕ} (hy : 0<Y) (hi : x≤2*Y^3)
    (cert : ∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ 2*Y^2≤a*b*c ∧ a*b*c∣x) :
    ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x := by
  obtain ⟨a,b,c,ha,hb,hc,hor,d,eq⟩ := cert
  have cap : 2*Y^2*d ≤ 2*Y^2*Y := calc
    _ ≤ a*b*c*d := Nat.mul_le_mul_right d hor
    _ ≤ _ := by rw [←eq]; nlinarith only [hi]
  exact ⟨a,b,c,d,ha,hb,hc,Nat.le_of_mul_le_mul_left cap (by positivity),eq.symm⟩

theorem pack_to_certificate {Y x : ℕ} (hy : 16≤Y) (lo : Y^3≤x)
    (pack : ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x) :
    ∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ 2*Y^2≤a*b*c ∧ a*b*c∣x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := pack
  have dropMin (a b c d : ℕ) (ha : a≤Y) (hb : b≤Y) (hc : c≤Y)
      (da : d≤a) (db : d≤b) (dc : d≤c) (he : x=a*b*c*d) :
      ∃ u v w : ℕ, u≤Y ∧ v≤Y ∧ w≤Y ∧ 2*Y^2≤u*v*w ∧ u*v*w∣x := by
    have dp : d^3≤a*b*c := by simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul da db) dc
    have low : (2*Y^2)^4 ≤ x^3 := calc
      _ = 16*Y^8 := by ring
      _ ≤ Y*Y^8 := Nat.mul_le_mul_right _ hy
      _ = (Y^3)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left lo _
    have top : x^3 ≤ (a*b*c)^4 := by rw [he,mul_pow,pow_succ (a*b*c) 3]; gcongr
    exact ⟨a,b,c,ha,hb,hc,(Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp (low.trans top),d,he⟩
  have cases : (d≤a ∧ d≤b ∧ d≤c) ∨ (c≤a ∧ c≤b ∧ c≤d) ∨
      (b≤a ∧ b≤c ∧ b≤d) ∨ (a≤b ∧ a≤c ∧ a≤d) := by omega
  rcases cases with h|h|h|h
  · exact dropMin a b c d ha hb hc h.1 h.2.1 h.2.2 eq.symm
  · exact dropMin a b d c ha hb hd h.1 h.2.1 h.2.2 (by rw [←eq]; ring)
  · exact dropMin a c d b ha hc hd h.1 h.2.1 h.2.2 (by rw [←eq]; ring)
  · exact dropMin b c d a hb hc hd h.1 h.2.1 h.2.2 (by rw [←eq]; ring)

/-- Doubling preserves a four-factor packing even at the original bin bound. -/
theorem absorb_double {Y x : ℕ} (large : 32≤Y) (hi : x≤2*Y^3)
    (pack : ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x) :
    ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=2*x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := pack
  have slot : 2*a≤Y ∨ 2*b≤Y ∨ 2*c≤Y ∨ 2*d≤Y := by
    by_contra! h
    have low : Y*Y*Y*Y < (2*a)*(2*b)*(2*c)*(2*d) := by
      obtain ⟨aa,bb,cc,dd⟩ := h
      gcongr
    have cap := Nat.mul_le_mul_right (Y^3) large
    rw [←eq] at hi
    nlinarith only [cap,low,hi]
  rcases slot with h|h|h|h
  · exact ⟨2*a,b,c,d,h,hb,hc,hd,by rw [←eq];ring⟩
  · exact ⟨a,2*b,c,d,ha,h,hc,hd,by rw [←eq];ring⟩
  · exact ⟨a,b,2*c,d,ha,hb,h,hd,by rw [←eq];ring⟩
  · exact ⟨a,b,c,2*d,ha,hb,hc,h,by rw [←eq];ring⟩

/-- Consecutive output scales cover the doubled input interval, including
the margins needed for nine rows. -/
theorem double_scales (Y : ℕ) (hy : 32≤Y) : ∃ Z, Y≤Z ∧ (Z+1)^3≤8*Y^3 ∧
    ∀ m ∈ Icc (Y^3+5) (2*Y^3-9), 2*m∈Icc (Z^3+9) (2*Z^3-9) ∨
      2*m∈Icc ((Z+1)^3+9) (2*(Z+1)^3-9) := by
  let N := 2*Y^3
  have witness : ∃ t : ℕ, N<t^3 := ⟨N+1,by nlinarith only [Nat.le_self_pow (by decide : 3≠0) (N+1)]⟩
  let t := Nat.find witness
  have after : N<t^3 := Nat.find_spec witness
  have tp : t≠0 := by rintro eq;rw [eq] at after;omega
  let Z := t-1
  have zeq : Z+1=t := by dsimp [Z];omega
  have before : Z^3≤N := le_of_not_gt (Nat.find_min witness (by omega : Z<t))
  have yl : Y≤Z := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : t≤Y) 3
    dsimp [N] at after
    omega
  have upper : Z<2*Y := by
    by_contra! h
    have bad := Nat.pow_le_pow_left h 3
    have positive : 0<Y^3 := by positivity
    dsimp [N] at before
    nlinarith only [positive,bad,before]
  have cap := Nat.pow_le_pow_left (by omega : Z+1≤2*Y) 3
  have overlap : (Z+1)^3+18≤2*Z^3 := by
    have big : 8≤Z := by omega
    nlinarith only [big,Nat.mul_le_mul_right Z big,Nat.mul_le_mul_right (Z^2) big]
  refine ⟨Z,yl,by nlinarith only [cap],?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  rw [←zeq] at after
  dsimp [N] at before after
  have pos := Nat.pow_le_pow_left hy 3
  simp only [mem_Icc]
  omega

/-- Once the large-prime part is at most Y³, the sole possible failed
pairing test is the test on the five largest occurrences. -/
theorem five_largest {Y : ℕ} (L : List ℕ) (sorted : L.Pairwise (· ≤ ·))
    (cube : ∀ p∈L, Y<p^3) (cap : L.prod≤Y^3)
    (five : 5≤L.length → L[L.length-5]!*L[L.length-4]!≤Y) :
    L.length≤8 ∧ ∀ j<L.length-4, L[j]!*L[2*(L.length-4)-1-j]!≤Y := by
  let q (i : ℕ) := L[i]!
  have total : (∏ i∈range L.length, q i)=L.prod := by
    rw [←Fin.prod_univ_eq_prod_range]
    simp [q]
  have pos : 0<L.prod := List.prod_pos (fun p hp => by
    have h := cube p hp
    by_contra! off
    simp [show p=0 by omega] at h)
  have monotone {i j : ℕ} (le : i≤j) (hi : j<L.length) : q i≤q j := by
    rcases le.eq_or_lt with rfl | lt
    · rfl
    · simpa [q,getElem!_pos,hi,lt.trans hi] using
        (List.pairwise_iff_getElem.mp sorted i j (lt.trans hi) hi lt)
  have qcube (i) (hi : i<L.length) : Y<(q i)^3 := by
    simpa [q,getElem!_pos,hi] using cube L[i] (List.getElem_mem hi)
  have lower (j k : ℕ) (hi : j+k≤L.length) :
      q j^k ≤ ∏ i∈range k, q (j+i) := by
    calc
      _ = ∏ _i∈range k, q j := by simp
      _ ≤ _ := prod_le_prod' (fun i h => monotone (by omega) (by have := mem_range.mp h;omega))
  have block (j k h : ℕ) (hi : j+k+h≤L.length) :
      q j^k*q (j+k)^h≤Y^3 := by
    have lo := Nat.mul_le_mul (lower j k (by omega)) (lower (j+k) h hi)
    have close : (∏ i∈range k,q (j+i))*(∏ i∈range h,q (j+k+i)) =
        ∏ i∈range (k+h),q (j+i) := by rw [prod_range_add]; simp only [Nat.add_assoc]
    rw [close] at lo
    have sub := prod_dvd_prod_of_subset (range (j+(k+h))) (range L.length) q
      (range_subset_range.mpr (by omega))
    rw [prod_range_add,total] at sub
    exact lo.trans ((Nat.le_of_dvd pos ((dvd_mul_left _ _).trans sub)).trans cap)
  have eight : L.length≤8 := by
    by_contra! big
    have c := Nat.pow_lt_pow_left (qcube 0 (by omega)) (by decide : 3≠0)
    have b := block 0 9 0 (by omega)
    simp only [pow_zero,mul_one] at b
    rw [←pow_mul] at c
    exact (not_lt_of_ge b) c
  refine ⟨eight,?_⟩
  intro j hj
  by_contra! fail
  let r := L.length-j
  have jr : j+r=L.length := by dsimp [r];omega
  have cases : r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  change Y<q j*q (2*(L.length-4)-1-j) at fail
  rcases cases with h|h|h|h
  · have f := five (by omega : 5≤L.length)
    change q (L.length-5)*q (L.length-4)≤Y at f
    rw [show L.length-5=j by omega,show L.length-4=2*(L.length-4)-1-j by omega] at f
    exact fail.not_ge f
  · rw [show 2*(L.length-4)-1-j=j+3 by omega] at fail
    have c := Nat.pow_lt_pow_left fail (by decide : 3≠0)
    rw [mul_pow] at c
    exact (not_lt_of_ge (block j 3 3 (by omega))) c
  · rw [show 2*(L.length-4)-1-j=j+5 by omega] at fail
    have c := Nat.mul_lt_mul_of_lt_of_lt (qcube j (by omega))
      (Nat.pow_lt_pow_left fail (by decide : 2≠0))
    have b := block j 5 2 (by omega)
    nlinarith only [b,c]
  · rw [show 2*(L.length-4)-1-j=j+7 by omega] at fail
    have c := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.pow_lt_pow_left (qcube j (by omega)) (by decide : 2≠0)) fail
    have b := block j 7 1 (by omega)
    nlinarith only [b,c]

/-- A small prime that was filtered out leaves at most half the row in
the large-prime part. -/
theorem halve_core {x Y : ℕ} (hx : 0<x) (cap : x≤2*Y^3)
    (small : ∃ p : ℕ, p.Prime ∧ p∣x ∧ 2*p^3≤Y) :
    (x.primeFactorsList.filter (fun p => Y<2*p^3)).prod ≤ Y^3 := by
  obtain ⟨p,pr,dv,tiny⟩ := small
  let L := x.primeFactorsList.filter (fun q => Y<2*q^3)
  let R := x.primeFactorsList.filter (fun q => ¬Y<2*q^3)
  have split : L.prod*R.prod=x := by
    simpa [L,R,Nat.prod_primeFactorsList hx.ne'] using
      List.prod_map_filter_mul_prod_map_filter_not (fun p : ℕ => Y<2*p^3) id x.primeFactorsList
  have hr : p∈R := List.mem_filter.mpr ⟨Nat.mem_primeFactorsList hx.ne' |>.mpr ⟨pr,dv⟩,
    decide_eq_true (by omega)⟩
  have rpos : 0<R.prod := by by_contra! h; rw [show R.prod=0 by omega,mul_zero] at split;omega
  have half := pr.two_le.trans (Nat.le_of_dvd rpos (List.dvd_prod hr))
  have le := Nat.mul_le_mul_left L.prod half
  rw [split] at le
  change L.prod≤Y^3
  omega

/-- Choose a fixed modulus with as small a proportion of reduced residue
classes as required. Euler's divergent prime reciprocal sum suffices. -/
theorem thin_modulus (K : ℕ) : ∃ M : ℕ, 0<M ∧ K*M.totient≤M := by
  classical
  have unbounded : ∃ S : Finset Nat.Primes, (K:ℝ)<∑ p∈S,(1:ℝ)/(p:ℕ) := by
    by_contra! bounded
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) bounded)
  obtain ⟨S,hs⟩ := unbounded
  have estimate (T : Finset Nat.Primes) :
      (1+∑ p∈T,(1:ℝ)/(p:ℕ))*((∏ p∈T,(p:ℕ)).totient:ℝ)≤(∏ p∈T,(p:ℕ)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have cop : (p:ℕ).Coprime (∏ q∈T,(q:ℕ)) := p.prop.coprime_iff_not_dvd.mpr (by
        intro h
        obtain ⟨q,hq,dv⟩ := (p.prop.prime.dvd_finsetProd_iff _).mp h
        have eq : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp dv)
        exact hp (eq ▸ hq))
      rw [sum_insert hp,prod_insert hp,Nat.totient_mul cop,Nat.totient_prime p.prop]
      push_cast [Nat.cast_sub p.prop.one_le]
      have pp : (0:ℝ)<(p:ℕ) := by exact_mod_cast p.prop.pos
      have mass : 0≤∑ q∈T,(1:ℝ)/(q:ℕ) := by positivity
      have small : (1+((1:ℝ)/(p:ℕ)+∑ q∈T,(1:ℝ)/(q:ℕ)))*((p:ℕ)-1:ℝ)
          ≤ (p:ℕ)*(1+∑ q∈T,(1:ℝ)/(q:ℕ)) := by
        have inv : (1:ℝ)/(p:ℕ)*(p:ℕ)=1 := div_mul_cancel₀ _ pp.ne'
        nlinarith only [mass,inv,show (0:ℝ)≤1/(p:ℕ) by positivity]
      have b := mul_le_mul_of_nonneg_right small (show (0:ℝ)≤(∏ q∈T,(q:ℕ)).totient by positivity)
      push_cast at ih
      nlinarith only [b,mul_le_mul_of_nonneg_left ih pp.le]
  let M := ∏ p∈S,(p:ℕ)
  have pos : 0<M := prod_pos (fun p _ => p.prop.pos)
  have bound : (K:ℝ)*M.totient≤M := (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤1+∑p∈S,(1:ℝ)/(p:ℕ))
    (by positivity)).trans (estimate S)
  exact ⟨M,pos,by exact_mod_cast bound⟩

/-- At any of nine translates the absence of a small prime has zero upper
density. The modulus is fixed before taking the scale large. -/
theorem rough_window (K : ℕ) : ∃ Z : ℕ, ∀ Y≥Z,
    K*((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i<9,
      ¬∃ p : ℕ, p.Prime ∧ p∣m-i ∧ 2*p^3≤Y)).card ≤ Y^3 := by
  classical
  obtain ⟨M,mp,thin⟩ := thin_modulus (27*K)
  refine ⟨max M (2*M^3),?_⟩
  intro Y large
  have mY := (le_max_left M (2*M^3)).trans large
  have shell := (le_max_right M (2*M^3)).trans large
  let R := (range M).filter (fun r => M.Coprime r)
  let choices := (range 9 ×ˢ R) ×ˢ range (2*Y^3/M+1)
  let emit := fun t : (ℕ×ℕ)×ℕ => t.1.1+t.1.2+M*t.2
  have cover : (Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i<9,
      ¬∃ p : ℕ, p.Prime ∧ p∣m-i ∧ 2*p^3≤Y) ⊆ choices.image emit := by
    intro m hm
    obtain ⟨b,i,hi,no⟩ := mem_filter.mp hm
    obtain ⟨lo,upper⟩ := mem_Icc.mp b
    let x := m-i
    have cop : M.Coprime x := by
      by_contra ne
      obtain ⟨p,pr,dm,dx⟩ := Nat.Prime.not_coprime_iff_dvd.mp ne
      exact no ⟨p,pr,dx,(Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_of_dvd mp dm) 3)).trans shell⟩
    have rem : M.Coprime (x%M) := by
      change M.gcd (x%M)=1
      rw [Nat.gcd_comm,←Nat.gcd_rec];exact cop
    have rmem : x%M∈R := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),rem⟩
    have maxq : x/M≤2*Y^3/M := Nat.div_le_div_right (by dsimp [x];omega)
    refine mem_image.mpr ⟨((i,x%M),x/M),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr hi,rmem⟩,mem_range.mpr (by omega)⟩,?_⟩
    have find := Nat.div_add_mod x M
    change i+x%M+M*(x/M)=m
    dsimp [x] at find ⊢
    omega
  have count := (card_le_card cover).trans card_image_le
  have size : choices.card=9*M.totient*(2*Y^3/M+1) := by
    simp [choices,R,←Nat.totient_eq_card_coprime]
  rw [size] at count
  have high : M≤Y^3 := mY.trans (Nat.le_self_pow (by decide : 3≠0) Y)
  have lost := Nat.mul_le_mul_right (2*Y^3/M+1) thin
  have div := Nat.mul_div_le (2*Y^3) M
  nlinarith only [Nat.mul_le_mul_left K count,lost,div,high]

open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1 (clean_row characterization)

/-- Outside the shell and the rough rows, smoothness and a single pair
test characterize packing. The prime list retains multiplicities. -/
theorem row_test {Y x : ℕ} (hy : 16≤Y) (lo : Y^3≤x) (hi : x≤2*Y^3)
    (small : ∃ p : ℕ, p.Prime ∧ p∣x ∧ 2*p^3≤Y)
    (outside : ¬∃ p : ℕ, p.Prime ∧ p∣x ∧ Y<2*p^3 ∧ p^3≤Y) :
    let L := x.primeFactorsList.filter (fun p => Y<2*p^3)
    (∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ 2*Y^2≤a*b*c ∧ a*b*c∣x) ↔
      (∀p∈x.primeFactors, p≤Y) ∧ (5≤L.length → L[L.length-5]!*L[L.length-4]!≤Y) := by
  classical
  let L := x.primeFactorsList.filter (fun p => Y<2*p^3)
  have xp : 0<x := (pow_pos (by omega : 0<Y) 3).trans_le lo
  have memL (p) : p∈L ↔ p.Prime ∧ p∣x ∧ Y<2*p^3 := by
    simp only [L,List.mem_filter,decide_eq_true_eq,Nat.mem_primeFactorsList xp.ne',and_assoc]
  have row := clean_row hy lo hi
  have big (p) (h : p∈L) : Y<p^3 := by
    obtain ⟨pr,dv,cut⟩ := (memL p).mp h
    exact lt_of_not_ge (fun off => outside ⟨p,pr,dv,cut,off⟩)
  constructor
  · intro cert
    obtain ⟨_,_,size,test⟩ := row.mpr ⟨cert,outside⟩
    constructor
    · intro p hp
      by_contra! off
      have pow := Nat.le_self_pow (by decide : 3≠0) p
      have mem := (memL p).mpr ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,by omega⟩
      obtain ⟨i,il,eq⟩ := List.mem_iff_getElem.mp mem
      have top := size i il
      change L[i]!≤Y at top
      rw [getElem!_pos L i il,eq] at top
      exact off.not_ge top
    · intro five
      change 5≤L.length at five
      have cmp := test (L.length-5) (by change L.length-5<L.length-4; omega)
      change L[L.length-5]!*L[2*(L.length-4)-1-(L.length-5)]!≤Y at cmp
      rwa [show 2*(L.length-4)-1-(L.length-5)=L.length-4 by omega] at cmp
  · rintro ⟨smooth,five⟩
    have sorted := (Nat.primeFactorsList_sorted x).pairwise.filter (fun p => decide (Y<2*p^3))
    obtain ⟨len,paired⟩ := five_largest L sorted big (halve_core xp hi small) five
    refine (row.mp ⟨big,len,?_,paired⟩).1
    intro i il
    have mem : L[i]!∈L := by rw [getElem!_pos L i il];exact List.getElem_mem il
    obtain ⟨pr,dv,_⟩ := (memL _).mp mem
    exact smooth _ (Nat.mem_primeFactors.mpr ⟨pr,dv,xp.ne'⟩)

/-- Five dense consecutive input rows give dense even positions on at least
one of two adjacent output scales. The output constant is sixteen times
the input density denominator. -/
theorem doubled_density (test pack : ℕ → ℕ → Prop)
    (transfer : ∀ {Y Z x}, 32≤Y → Y≤Z → Y^3≤x → x≤2*Y^3 → test Y x → pack Z (2*x))
    (D : ℕ) (dense : ∀ J : ℕ, ∃ Y≥J, 16≤Y ∧ Y^3<D*((Icc (Y^3+5) (2*Y^3-9)).filter
      (fun m => ∀ i<5, test Y (m-i))).card) :
    ∀ J : ℕ, ∃ Z≥J, 16≤Z ∧ Z^3<(16*D)*((Icc (Z^3+9) (2*Z^3-9)).filter
      (fun m => Even m ∧ ∀i<5, pack Z (m-2*i))).card := by
  classical
  intro J
  obtain ⟨Y,yJ,_,mass⟩ := dense (max J 32)
  have hy := (le_max_right J 32).trans yJ
  obtain ⟨Z,zy,cap,split⟩ := double_scales Y hy
  let A := (Icc (Y^3+5) (2*Y^3-9)).filter (fun m => ∀i<5, test Y (m-i))
  let B (s : ℕ) := (Icc (s^3+9) (2*s^3-9)).filter (fun m => Even m ∧ ∀i<5, pack s (m-2*i))
  have maps (m : ℕ) (hm : m∈A) (s : ℕ) (ys : Y ≤ s) (loc : 2*m∈Icc (s^3+9) (2*s^3-9)) :
      2*m∈B s := by
    simp only [A,mem_filter] at hm
    obtain ⟨interval,valid⟩ := hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp interval
    simp only [B,mem_filter]
    refine ⟨loc,⟨m,by omega⟩,?_⟩
    intro i il
    rw [show 2*m-2*i=2*(m-i) by omega]
    exact transfer hy ys (by omega) (by omega) (valid i il)
  have count : A.card≤(B Z ∪ B (Z+1)).card := by
    apply card_le_card_of_injOn (fun m => 2*m)
    · intro m hm
      have base : m∈A := hm
      simp only [A,mem_filter] at base
      rcases split m base.1 with a | b
      · exact mem_union_left _ (maps m hm Z zy a)
      · exact mem_union_right _ (maps m hm (Z+1) (by omega) b)
    · intro p _ q _ eq; change 2*p=2*q at eq;omega
  have both := Nat.mul_le_mul_left D (count.trans (card_union_le _ _))
  change Y^3<D*A.card at mass
  by_cases choice : (B Z).card≤(B (Z+1)).card
  · refine ⟨Z+1,by omega,by omega,?_⟩
    change (Z+1)^3<16*D*(B (Z+1)).card
    nlinarith only [mass,both,cap,Nat.mul_le_mul_left D choice]
  · refine ⟨Z,by omega,by omega,?_⟩
    change Z^3<16*D*(B Z).card
    have smaller := Nat.pow_le_pow_left (Nat.le_succ Z) 3
    nlinarith only [mass,both,cap,smaller,Nat.mul_le_mul_left D (Nat.le_of_not_ge choice)]

/-- Four shifted smoothness tests, conditional on the dense even positions. -/
def H1 : Prop := by
  classical
  let pack (Y x : ℕ) := ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x
  let E (Y : ℕ) := (Icc (Y^3+9) (2*Y^3-9)).filter
    (fun m => Even m ∧ ∀i<5, pack Y (m-2*i))
  let S (Y : ℕ) := (E Y).filter (fun m => ∀ i<4, ∀ p∈(m-(2*i+1)).primeFactors, p≤Y)
  let dense (A : ℕ → Finset ℕ) := ∃ D : ℕ, ∀ J : ℕ, ∃ Y≥J, 16≤Y ∧ Y^3<D*(A Y).card
  exact dense E → dense S

/-- After smoothness, retain windows where the two smallest of the five
largest selected prime factors can share a bin on each odd row. -/
def H2 : Prop := by
  classical
  let pack (Y x : ℕ) := ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x
  let E (Y : ℕ) := (Icc (Y^3+9) (2*Y^3-9)).filter
    (fun m => Even m ∧ ∀i<5, pack Y (m-2*i))
  let S (Y : ℕ) := (E Y).filter (fun m => ∀ i<4, ∀ p∈(m-(2*i+1)).primeFactors, p≤Y)
  let G (Y : ℕ) := (S Y).filter (fun m => ∀ i<4,
    let L := (m-(2*i+1)).primeFactorsList.filter (fun p => Y<2*p^3)
    5≤L.length → L[L.length-5]!*L[L.length-4]!≤Y)
  let dense (A : ℕ → Finset ℕ) := ∃ D : ℕ, ∀ J : ℕ, ∃ Y≥J, 16≤Y ∧ Y^3<D*(A Y).card
  exact dense S → dense G

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro smoothBound pairBound
  by_cases denseFive : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1.H1
  · obtain ⟨D,_,dense⟩ := denseFive
    let fit (Y x : ℕ) : Prop :=
      let L := x.primeFactorsList.filter (fun p => Y<2*p^3)
      (∀p∈L,Y<p^3) ∧ L.length≤8 ∧ (∀i<L.length,L[i]!≤Y) ∧
        ∀j<L.length-4,L[j]!*L[2*(L.length-4)-1-j]!≤Y
    let pack (Y x : ℕ) := ∃ a b c d : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ d≤Y ∧ a*b*c*d=x
    have transfer {Y Z x} (hy : 32≤Y) (yz : Y≤Z) (lo : Y^3≤x) (hi : x≤2*Y^3)
        (valid : fit Y x) : pack Z (2*x) := by
      have cert := ((clean_row (by omega : 16≤Y) lo hi).mp valid).1
      obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := absorb_double hy hi (certificate_to_pack (by omega) hi cert)
      exact ⟨a,b,c,d,ha.trans yz,hb.trans yz,hc.trans yz,hd.trans yz,eq⟩
    have evenDense := doubled_density fit pack transfer D dense
    obtain ⟨C,survive⟩ := pairBound (smoothBound ⟨16*D,evenDense⟩)
    refine (characterization.mp ⟨2*C,?_⟩).2
    intro J
    obtain ⟨R,rareR⟩ := rough_window (4*C)
    obtain ⟨B,rareB⟩ := NineSmallRare.shell_window (4*C)
    obtain ⟨Y,atY,hy,mass⟩ := survive (max J (max R B))
    have ry : R≤Y := (le_max_left R B).trans ((le_max_right _ _).trans atY)
    have bys : B≤Y := (le_max_right R B).trans ((le_max_right _ _).trans atY)
    let I := Icc (Y^3+9) (2*Y^3-9)
    let cert (x : ℕ) := ∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧ 2*Y^2≤a*b*c ∧ a*b*c∣x
    let F := I.filter (fun m => ∀i<9, cert (m-i))
    let evenRows := I.filter (fun m => Even m ∧ ∀i<5, pack Y (m-2*i))
    let S := evenRows.filter (fun m => ∀i<4, ∀p∈(m-(2*i+1)).primeFactors, p≤Y)
    let G := S.filter (fun m => ∀i<4,
      let L := (m-(2*i+1)).primeFactorsList.filter (fun p => Y<2*p^3)
      5≤L.length → L[L.length-5]!*L[L.length-4]!≤Y)
    let shell (x : ℕ) := ∃p : ℕ, p.Prime ∧ p∣x ∧ Y<2*p^3 ∧ p^3≤Y
    let small (x : ℕ) := ∃p : ℕ, p.Prime ∧ p∣x ∧ 2*p^3≤Y
    let bad := I.filter (fun m => ∃i<9, shell (m-i))
    let rough := I.filter (fun m => ∃i<9, ¬ small (m-i))
    have cover : G⊆(F∪bad)∪rough := by
      intro m hm
      obtain ⟨ms,test⟩ := mem_filter.mp hm
      obtain ⟨me,sm⟩ := mem_filter.mp ms
      simp only [evenRows,mem_filter] at me
      obtain ⟨inI,_,evenPack⟩ := me
      obtain ⟨lo,hi⟩ := mem_Icc.mp inI
      by_cases b : m∈bad
      · exact mem_union_left _ (mem_union_right _ b)
      by_cases r : m∈rough
      · exact mem_union_right _ r
      apply mem_union_left
      apply mem_union_left
      simp only [F,mem_filter]
      refine ⟨inI,?_⟩
      intro i il
      have low : Y^3 ≤ m-i := by omega
      have top : m-i≤2*Y^3 := by omega
      by_cases even : i%2=0
      · have pk := evenPack (i/2) (by omega)
        rw [show 2*(i/2)=i by omega] at pk
        exact pack_to_certificate hy low pk
      · have smallHere : small (m-i) := by
          by_contra off
          simp only [rough,mem_filter] at r
          exact r ⟨inI,i,il,off⟩
        have clear : ¬shell (m-i) := by
          intro hit
          simp only [bad,mem_filter] at b
          exact b ⟨inI,i,il,hit⟩
        have st := sm (i/2) (by omega)
        have pair := test (i/2) (by omega)
        rw [show 2*(i/2)+1=i by omega] at st pair
        exact (row_test hy low top smallHere clear).mpr ⟨st,pair⟩
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have inner := card_union_le F bad
    have allCount : G.card≤F.card+bad.card+rough.card := by omega
    have rb : (4*C)*bad.card≤Y^3 := by
      refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (rareB Y bys)
      intro m hm
      simpa only [bad,I,shell,mem_filter] using hm
    have rr : (4*C)*rough.card≤Y^3 := by
      refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (rareR Y ry)
      intro m hm
      simpa only [rough,I,small,mem_filter] using hm
    change Y^3<C*G.card at mass
    refine ⟨Y,(le_max_left J _).trans atY,by omega,?_⟩
    have denseF : Y^3<2*C*F.card := by nlinarith only [mass,Nat.mul_le_mul_left C allCount,rb,rr]
    refine denseF.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro m hm
    simpa only [F,I,cert,mem_filter] using hm
  · exact ⟨1,by decide,fun D pos dense => (denseFive ⟨D,pos,dense⟩).elim⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1_H2_R1
