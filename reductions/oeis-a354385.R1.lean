import OMAStatements.S_oeis_a354385

-- Reduction of OEIS A354385. Credit: @minimumnz
namespace OMA.R_oeis_a354385_R1
open OMA.S_oeis_a354385

private lemma balance {x y : ℕ} (hx : 0 < x) :
    (x * y ≤ 2 * x ^ 2 ∧ x ^ 2 < 2 * (x * y)) ↔ (y ≤ 2 * x ∧ x < 2 * y) := by
  rw [show 2 * x ^ 2 = x * (2 * x) by ring, show x ^ 2 = x * x by ring,
    show 2 * (x * y) = x * (2 * y) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hx) (mul_lt_mul_iff_right₀ hx)

-- Middle divisors differ by a factor strictly smaller than two. Consequently
-- at most one power of p above each divisor of s can contribute to the count.
theorem cofactor_bound {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (e : ℕ) :
    midCount (p ^ e * s) ≤ s.divisors.card := by
  classical
  let n := p ^ e * s
  let D := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)
  have decomp (d : ℕ) (hd : d ∈ D) : ∃ u ∈ s.divisors, ∃ j, d = p ^ j * u := by
    obtain ⟨x,u,hx,hu,eq⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 : d ∣ p ^ e * s)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
    exact ⟨u,Nat.mem_divisors.mpr ⟨hu,by omega⟩,j,eq⟩
  let f (d : ℕ) := if h : d ∈ D then (decomp d h).choose else 0
  have spec (d : ℕ) (h : d ∈ D) : f d ∈ s.divisors ∧ ∃ j, d = p ^ j * f d := by
    simpa [f,h] using (decomp d h).choose_spec
  have close {d b : ℕ} (hd : d ∈ D) (hb : b ∈ D) : b < 2 * d := by
    have h := (Finset.mem_filter.mp hd).2.1
    have g := (Finset.mem_filter.mp hb).2.2
    by_contra! hbad
    have large := Nat.mul_le_mul hbad hbad
    nlinarith
  apply Finset.card_le_card_of_injOn (s:=D) f (fun d hd => (spec d hd).1)
  intro d hd b hb equal
  obtain ⟨j,hj⟩ := (spec d hd).2
  obtain ⟨k,hk⟩ := (spec b hb).2
  rw [equal] at hj
  have grow {i l : ℕ} (h : i < l) : 2 * (p ^ i * f b) ≤ p ^ l * f b := by
    have a := Nat.mul_le_mul_left (p ^ i) hp.two_le
    have c := Nat.pow_le_pow_right hp.pos (show i + 1 ≤ l by omega)
    rw [pow_succ] at c
    calc
      2 * (p ^ i * f b) = (p ^ i * 2) * f b := by ring
      _ ≤ p ^ l * f b := Nat.mul_le_mul_right _ (a.trans c)
  rcases lt_trichotomy j k with less|eq|greater
  · have h := grow less
    rw [←hj,←hk] at h
    exact False.elim ((close hd hb).not_ge h)
  · exact hj.trans (eq ▸ hk.symm)
  · have h := grow greater
    rw [←hj,←hk] at h
    exact False.elim ((close hb hd).not_ge h)


-- If the prime power exceeds twice the cofactor, both members of every
-- middle divisor pair contain p. Each member can be divided by p.
private lemma forced_pair {p e s d b : ℕ} (hp : p.Prime) (hs : 0 < s)
    (big : 2 * s < p ^ e) (eq : p ^ e * s = d * b) (bal : b ≤ 2 * d ∧ d < 2 * b) :
    p ∣ d ∧ p ∣ b := by
  have huge := Nat.mul_lt_mul_of_pos_right big hs
  rw [eq] at huge
  have small (a : ℕ) (h : a ∣ p ^ e * s) (miss : ¬ p ∣ a) : a ≤ s := by
    have cop := (hp.coprime_iff_not_dvd.mpr miss).symm.pow_right e
    exact Nat.le_of_dvd hs (cop.dvd_of_dvd_mul_left h)
  constructor
  · by_contra miss
    have l := small d ⟨b,eq⟩ miss
    have bound := Nat.mul_le_mul l (le_trans bal.1 (Nat.mul_le_mul_left 2 l))
    nlinarith
  · by_contra miss
    have l := small b ⟨d,by simpa [Nat.mul_comm] using eq⟩ miss
    have bound := Nat.mul_le_mul (le_trans bal.2.le (Nat.mul_le_mul_left 2 l)) l
    nlinarith

private lemma single_empty {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (gap : 2 * s < p) :
    midCount (p * s) = 0 := by
  unfold midCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,hm⟩ := Finset.mem_filter.mp hd
  obtain ⟨b,eq⟩ := (Nat.mem_divisors.mp mem).1
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 (Nat.mul_pos hp.pos hs)
  rw [eq] at hm
  obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair (e:=1) hp hs (by simpa using gap)
    (by simpa only [pow_one] using eq) ((balance dp).mp hm)
  have es : s = p * (a * c) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [eq,da,bc]; ring
  have le := Nat.le_of_dvd hs (show p ∣ s from ⟨_,es⟩)
  omega

theorem strip_square {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (big : 2 * s < p ^ (t + 2)) :
    midCount (p ^ (t + 2) * s) = midCount (p ^ t * s) := by
  let m := p ^ t * s
  let D := m.divisors.filter (fun u => m ≤ 2 * u ^ 2 ∧ u ^ 2 < 2 * m)
  have mpos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hs
  have scale : p ^ (t + 2) * s = p ^ 2 * m := by dsimp [m]; rw [pow_add];ring
  have image_eq : ((p ^ (t + 2) * s).divisors.filter (fun d => p ^ (t + 2) * s ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * (p ^ (t + 2) * s))) = 
      D.image (fun a => p * a) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,hm⟩ := Finset.mem_filter.mp h
      obtain ⟨hdvd,hne⟩ := Nat.mem_divisors.mp hd
      obtain ⟨b,eq⟩ := hdvd
      have dp : 0 < d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (Nat.pos_of_ne_zero hne)
      rw [eq] at hm
      have bal := (balance dp).mp hm
      obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair hp hs big eq bal
      have reduced : m = a * c := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        rw [←scale,eq,da,bc]; ring
      have ap : 0 < a := by by_contra! ha; simp [show a = 0 by omega] at da; omega
      rw [da,bc] at bal
      have low := Nat.le_of_mul_le_mul_left (show p * c≤p * (2 * a) by simpa [Nat.mul_left_comm] using bal.1) hp.pos
      have high := Nat.lt_of_mul_lt_mul_left (show p * a < p * (2 * c) by simpa [Nat.mul_left_comm] using bal.2)
      refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨c,reduced⟩,mpos.ne'⟩,?_⟩,da.symm⟩
      rw [reduced]
      exact (balance ap).mpr ⟨low,high⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem,hm⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
      have ap := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 mpos
      rw [eq] at hm
      obtain ⟨low,high⟩ := (balance ap).mp hm
      have full : p ^ (t + 2) * s = (p * a) * (p * c) := by rw [scale,eq];ring
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,full⟩,(Nat.mul_pos (pow_pos hp.pos _) hs).ne'⟩,?_⟩
      rw [full]
      apply (balance (Nat.mul_pos hp.pos ap)).mpr
      exact ⟨by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left p low,
        by simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left high hp.pos⟩
  unfold midCount
  rw [image_eq,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

private lemma prime_power_card {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

private lemma small_support {n : ℕ} (hn : 0 < n) (hm : 2 ≤ midCount n)
    (few : n.primeFactors.card < 3) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ e * q ^ f ∧
      midCount n ≤ e + 1 ∧ midCount n ≤ f + 1 := by
  have fac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have card : n.primeFactors.card = 2 := by
    by_contra! h
    have hlow : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases hlow with h0|h1
    · rw [Finset.card_eq_zero.mp h0] at fac
      have en : n = 1 := by simpa using fac.symm
      rw [en] at hm
      have one : midCount 1 = 1 := by decide +kernel
      omega
    · obtain ⟨p,ep⟩ := Finset.card_eq_one.mp h1
      have prime := Nat.prime_of_mem_primeFactors (ep ▸ Finset.mem_singleton_self p)
      rw [ep,Finset.prod_singleton] at fac
      have cb := cofactor_bound prime (by decide : 0 < 1) (n.factorization p)
      simp [fac] at cb
      omega
  obtain ⟨p,q,pq,ef⟩ := Finset.card_eq_two.mp card
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : p ∈ ({p,q} : Finset ℕ)))
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : q ∈ ({p,q} : Finset ℕ)))
  rw [ef,Finset.prod_insert (by simpa using pq),Finset.prod_singleton] at fac
  have right := cofactor_bound hp (pow_pos hq.pos (n.factorization q)) (n.factorization p)
  have left := cofactor_bound hq (pow_pos hp.pos (n.factorization p)) (n.factorization q)
  rw [Nat.mul_comm,fac,prime_power_card hp] at left
  rw [fac,prime_power_card hq] at right
  exact ⟨p,q,_,_,hp,hq,pq,fac.symm,left,right⟩

private lemma minimal_restriction {n : ℕ} (odd : Odd n) (hm : 2 ≤ midCount n)
    (least : ∀ y, Odd y → midCount y = midCount n → n ≤ y)
    {p e s : ℕ} (hp : p.Prime) (he : 0 < e) (eq : n = p ^ e * s) :
    p ^ e ≤ 2 * s ∧ midCount n ≤ s.divisors.card := by
  have hn : n ≠ 0 := by obtain ⟨t,ht⟩ := odd; omega
  have hs : 0 < s := by by_contra! h; simp [show s = 0 by omega] at eq; omega
  refine ⟨?_,eq ▸ cofactor_bound hp hs e⟩
  by_contra! gap
  rcases e with _|e
  · omega
  rcases e with _|t
  · have h := single_empty hp hs (by simpa using gap)
    rw [eq,pow_one,h] at hm
    omega
  · have same := strip_square hp hs gap
    rw [←eq] at same
    have whole : n = p ^ 2 * (p ^ t * s) := by rw [eq,pow_add]; ring
    have os := (Nat.odd_mul.mp (whole ▸ odd)).2
    have le := least _ os same.symm
    have big : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    have gt := Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos (pow_pos hp.pos t) hs)
    rw [←whole] at gt
    omega



private lemma middle_pair {x y : ℕ} (hx : 0 < x) :
    (x*y ≤ 2*x^2 ∧ x^2 < 2*(x*y)) ↔ (y ≤ 2*x ∧ x < 2*y) := by
  rw [show 2*x^2=x*(2*x) by ring, show x^2=x*x by ring, show 2*(x*y)=x*(2*y) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hx) (mul_lt_mul_iff_right₀ hx)


private lemma complement {n d : ℕ} (odd : Odd n) (hd : d ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))) :
    n/d ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)) ∧ n/(n/d)=d ∧ n=d*(n/d) := by
  have hn : 0 < n := by obtain ⟨i,hi⟩ := odd; omega
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp hd
  obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 hn
  have cp : 0 < c := by by_contra! hz; simp [show c=0 by omega] at eq; omega
  have div : n/d=c := by rw [eq,Nat.mul_div_cancel_left _ dp]
  have inv : n/c=d := by rw [eq,Nat.mul_div_cancel _ cp]
  rw [div,inv]
  rw [eq] at h
  obtain ⟨cd,dc⟩ := (middle_pair dp).mp h
  obtain ⟨j,oj⟩ := (Nat.odd_mul.mp (eq ▸ odd)).2
  refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,by simpa [Nat.mul_comm] using eq⟩,hn.ne'⟩,?_⟩,rfl,eq⟩
  rw [show n=c*d by simpa [Nat.mul_comm] using eq]
  exact (middle_pair cp).mpr ⟨dc.le,by omega⟩

private lemma paired {n : ℕ} {D : Finset ℕ}
    (swap : ∀ d ∈ D, n/d ∈ D ∧ n/(n/d)=d ∧ n/d ≠ d) : Even D.card := by
  let L := D.filter (fun d => d < n/d)
  let R := D.filter (fun d => ¬d < n/d)
  have same : L.card=R.card := by
    apply Finset.card_bij' (fun d _ => n/d) (fun c _ => n/c)
    · intro d hd
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hd
      obtain ⟨m,i,_⟩ := swap _ mem
      exact Finset.mem_filter.mpr ⟨m,by rw [i];omega⟩
    · intro c hc
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hc
      obtain ⟨m,i,ne⟩ := swap _ mem
      exact Finset.mem_filter.mpr ⟨m,by rw [i];omega⟩
    · intro d hd
      exact (swap _ (Finset.mem_filter.mp hd).1).2.1
    · intro c hc
      exact (swap _ (Finset.mem_filter.mp hc).1).2.1
  have total : L.card+R.card=D.card := Finset.card_filter_add_card_filter_not _
  exact ⟨L.card,by omega⟩

theorem odd_count_iff_square {n : ℕ} (odd : Odd n) : Odd (midCount n) ↔ IsSquare n := by
  change Odd ((n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))).card ↔ _
  constructor
  · intro hm
    by_contra nonsquare
    apply (Nat.not_odd_iff_even.mpr (paired (n:=n) (D:=(n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))) ?_)) hm
    intro d hd
    obtain ⟨mem,fl,prod⟩ := complement odd hd
    refine ⟨mem,fl,?_⟩
    intro eq
    exact nonsquare ⟨d,by simpa only [eq] using prod⟩
  · rintro ⟨s,eq⟩
    have sp : 0 < s := by
      by_contra! h
      simp [show s=0 by omega] at eq
      obtain ⟨j,hj⟩ := odd
      omega
    have center : s ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)) := by
      rw [eq]
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos sp sp).ne'⟩,?_⟩
      exact (middle_pair sp).mpr ⟨by omega,by omega⟩
    have even : Even (((n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))).erase s).card := by
      apply paired (n:=n)
      intro d hd
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
      obtain ⟨fl,back,prod⟩ := complement odd mem
      have distinct : n/d ≠ d := by
        intro h
        rw [h,eq] at prod
        exact ne (by nlinarith [sq_nonneg ((s:ℤ)-(d:ℤ))])
      have off : n/d ≠ s := by
        intro h
        rw [h,eq] at prod
        exact ne (Nat.eq_of_mul_eq_mul_right sp prod.symm)
      exact ⟨Finset.mem_erase.mpr ⟨off,fl⟩,back,distinct⟩
    obtain ⟨u,hu⟩ := even
    have size := Finset.card_erase_add_one center
    exact ⟨u,by omega⟩

-- Divide the divisors of x into bins according to the binary order of d².
-- Dividing all members of one bin by a chosen divisor in that bin and then
-- multiplying by x injects the whole bin into the middle divisors of x².
theorem translated_bound {u v : ℕ} (up : 0 < u) (uv : u ∣ v)
    (ratio₁ : u^2 ≤ v) (ratio₂ : v ≤ 2*u^2) {x h : ℕ} (hx : 0 < x) (top : x ^ 2 ≤ 2 ^ h) :
    x.divisors.card ≤ (h + 1) * midCount (v * x ^ 2) := by
  classical
  let bin (d : ℕ) := Nat.log 2 (d ^ 2)
  let D := (v*x^2).divisors.filter (fun z => v*x^2 ≤ 2*z^2 ∧ z^2 < 2*(v*x^2))
  have vp : 0 < v := lt_of_lt_of_le (pow_pos up 2) ratio₁
  have close {a b : ℕ} (hb : 0 < b) (eq : bin a = bin b) : a ^ 2 < 2 * b ^ 2 := by
    have up := Nat.lt_pow_succ_log_self (b := 2) (by decide) (a ^ 2)
    have low := Nat.pow_log_le_self 2 (pow_ne_zero 2 hb.ne')
    change Nat.log 2 (a ^ 2) = Nat.log 2 (b ^ 2) at eq
    rw [eq,pow_succ 2 (Nat.log 2 (b ^ 2))] at up
    omega
  have bins {d : ℕ} (hd : d ∈ x.divisors) : bin d ∈ Finset.range (h + 1) := by
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hx
    have le := Nat.le_of_dvd hx (Nat.mem_divisors.mp hd).1
    have bound := (Nat.pow_log_le_self 2 (pow_ne_zero 2 dp.ne')).trans
      ((Nat.pow_le_pow_left le 2).trans top)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound))
  have fiber (i : ℕ) : (x.divisors.filter (fun d => bin d = i)).card ≤ D.card := by
    let F := x.divisors.filter (fun d => bin d = i)
    by_cases nonempty : F.Nonempty
    · let c := F.min' nonempty
      have hc := F.min'_mem nonempty
      obtain ⟨cd,ci⟩ := Finset.mem_filter.mp hc
      obtain ⟨t,eq⟩ := (Nat.mem_divisors.mp cd).1
      have tp : 0 < t := by by_contra! hz; simp [show t=0 by omega] at eq; omega
      have cp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp cd).1 hx
      apply Finset.card_le_card_of_injOn (s:=F) (fun d => (u*d)*t) ?_ (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left up (Nat.eq_of_mul_eq_mul_right tp hab))
      intro d hd
      obtain ⟨dd,di⟩ := Finset.mem_filter.mp hd
      have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp dd).1 hx
      have cd_le : c ≤ d := F.min'_le d hd
      have low := Nat.mul_le_mul ratio₂ (Nat.pow_le_pow_left cd_le 2)
      have high := Nat.mul_lt_mul_of_pos_left (close cp (di.trans ci.symm)) (pow_pos up 2)
      have cap := Nat.mul_le_mul_right (2*c^2) ratio₁
      have high' : u^2*d^2 < 2*(v*c^2) := by nlinarith only [high,cap]
      have dvd := Nat.mul_dvd_mul (Nat.mem_divisors.mp dd).1 (show t ∣ x from ⟨c,by simpa [Nat.mul_comm] using eq⟩)
      have muldvd := Nat.mul_dvd_mul uv dvd
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simpa [pow_two,Nat.mul_assoc] using muldvd,
        (Nat.mul_pos vp (pow_pos hx 2)).ne'⟩,?_⟩
      rw [eq]
      constructor
      · nlinarith only [Nat.mul_le_mul_right (t^2) low]
      · nlinarith only [Nat.mul_lt_mul_of_pos_right high' (pow_pos tp 2)]

    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      change F.card ≤ _
      simp [empty]
  calc
    x.divisors.card = ∑ i ∈ Finset.range (h+1), (x.divisors.filter (fun d => bin d = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hd => bins hd)
    _ ≤ ∑ _i ∈ Finset.range (h+1), D.card := Finset.sum_le_sum (fun i _ => fiber i)
    _ = _ := by simp [D,midCount]

private lemma many_primes (r : ℕ) : ∃ c : ℕ, Odd c ∧ r ≤ c.primeFactors.card := by
  induction r with
  | zero => exact ⟨1,by decide,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨c,oc,hc⟩ := ih
    have cp : 0 < c := by obtain ⟨j,hj⟩ := oc;omega
    obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (c+3)
    have no : p ∉ c.primeFactors := by
      intro mem
      have b := Nat.le_of_dvd cp (Nat.mem_primeFactors.mp mem).2.1
      omega
    refine ⟨p*c,(hp.odd_of_ne_two (by omega)).mul oc,?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero cp.ne',hp.primeFactors]
    simpa [no] using Nat.succ_le_succ hc

private lemma power_divisors_lower {c L : ℕ} (hc : 0 < c) (hL : 0 < L) :
    (L+1) ^ c.primeFactors.card ≤ (c ^ L).divisors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hc.ne'),Nat.primeFactors_pow _ hL.ne']
  calc
    _ = ∏ _p ∈ c.primeFactors, (L+1) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd hc.ne' (Nat.mem_primeFactors.mp hp).2.1
      have h := Nat.mul_le_mul_left L pos
      simpa [Nat.factorization_pow] using (show L+1 ≤ L*c.factorization p+1 by omega)

private lemma divisors_upper {y h r : ℕ} (hy : 0 < y) (top : y ≤ 2^h)
    (few : y.primeFactors.card ≤ r) : y.divisors.card ≤ (h+1)^r := by
  rw [Nat.card_divisors hy.ne']
  calc
    _ ≤ ∏ _p ∈ y.primeFactors, (h+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have bound := (Nat.pow_le_pow_left pp.two_le (y.factorization p)).trans
        ((Nat.le_of_dvd hy (Nat.ordProj_dvd y p)).trans top)
      exact Nat.add_le_add_right ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound) _
    _ ≤ _ := by simpa using Nat.pow_le_pow_right (by omega : 0 < h+1) few

-- Both the index and the number of distinct prime factors are unbounded.
theorem translated_support {u v : ℕ} (up : 0 < u) (uv : u ∣ v)
    (ratio₁ : u^2 ≤ v) (ratio₂ : v ≤ 2*u^2) (vo : Odd v) (r B : ℕ) :
    ∃ m x : ℕ, B ≤ m ∧ r < (a m).primeFactors.card ∧ Odd x ∧ m = midCount (v*x^2) := by
  obtain ⟨c,oc,hc⟩ := many_primes (r+3)
  have cp : 0 < c := by obtain ⟨j,hj⟩ := oc;omega
  let L := max B ((2*c+v+1)^(r+2))+1
  let x := c^L
  let h := (2*c+v)*L
  let m := midCount (v*x^2)
  have Lpos : 0 < L := by dsimp [L];omega
  have xp : 0 < x := pow_pos cp L
  have xodd : Odd (x^2) := (oc.pow (n:=L)).pow
  have basic : x^2 ≤ 2^(2*c*L) := by
    dsimp [x]
    calc
      (c^L)^2 ≤ ((2^c)^L)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
  have vp : 0 < v := lt_of_lt_of_le (pow_pos up 2) ratio₁
  have ceiling : v*x^2 ≤ 2^h := by
    have a := Nat.mul_le_mul (Nat.lt_two_pow_self.le : v ≤ 2^v) basic
    rw [←pow_add] at a
    exact a.trans (Nat.pow_le_pow_right (by decide) (by dsimp [h]; nlinarith [Nat.mul_le_mul_left v Lpos]))
  have count := translated_bound (h:=h) up uv ratio₁ ratio₂ xp (le_trans basic (Nat.pow_le_pow_right (by decide) (by dsimp [h]; nlinarith)))
  have lower := (Nat.pow_le_pow_right (by omega : 0 < L+1) hc).trans (power_divisors_lower cp Lpos)
  have gap : (h+1)^(r+1) < m := by
    by_contra! small
    have cap : h+1 ≤ (2*c+v+1)*(L+1) := by dsimp [h];nlinarith
    have calc₁ : (L+1)^(r+3) ≤ ((2*c+v+1)*(L+1))^(r+2) := calc
      _ ≤ (h+1)*m := lower.trans count
      _ ≤ (h+1)*(h+1)^(r+1) := Nat.mul_le_mul_left _ small
      _ = (h+1)^(r+2) := (pow_succ' (h+1) (r+1)).symm
      _ ≤ _ := Nat.pow_le_pow_left cap _
    rw [pow_succ (L+1) (r+2),mul_pow] at calc₁
    have cancel : L+1 ≤ (2*c+v+1)^(r+2) := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_comm ((2*c+v+1)^(r+2))] using calc₁) (pow_pos (by omega : 0<L+1) _)
    dsimp [L] at cancel
    omega
  have mem : v*x^2 ∈ {y : ℕ | Odd y ∧ midCount y=m} := ⟨vo.mul xodd,rfl⟩
  have least : a m ≤ v*x^2 := Nat.sInf_le mem
  have spec : Odd (a m) ∧ midCount (a m)=m := Nat.sInf_mem (s:={y : ℕ | Odd y ∧ midCount y=m}) ⟨_,mem⟩
  have yp : 0 < a m := by obtain ⟨j,hj⟩ := spec.1;omega
  have bl : B ≤ L := by dsimp [L];omega
  have lh : L ≤ h := by dsimp [h];nlinarith
  have hh : h+1 ≤ (h+1)^(r+1) := Nat.le_pow (by omega)
  refine ⟨m,x,by omega,?_,oc.pow,rfl⟩
  by_contra! few
  have upper := divisors_upper yp (least.trans ceiling) (show (a m).primeFactors.card ≤ r+1 by omega)
  have sub : midCount (a m) ≤ (a m).divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem odd_indices (r B : ℕ) :
    ∃ m : ℕ, B ≤ m ∧ Odd m ∧ r < (a m).primeFactors.card := by
  obtain ⟨m,x,lb,support,xo,eq⟩ := translated_support (u:=1) (v:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) r B
  have sq : IsSquare (x^2) := ⟨x,pow_two _⟩
  refine ⟨m,lb,?_,support⟩
  rw [eq,one_mul]
  exact (odd_count_iff_square xo.pow).mpr sq

theorem even_indices (r B : ℕ) :
    ∃ m : ℕ, B ≤ m ∧ Even m ∧ r < (a m).primeFactors.card := by
  obtain ⟨m,x,lb,support,xo,eq⟩ := translated_support (u:=3) (v:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide) r B
  refine ⟨m,lb,Nat.not_odd_iff_even.mp ?_,support⟩
  rw [eq, odd_count_iff_square ((by decide : Odd 15).mul xo.pow)]
  rintro ⟨z,hz⟩
  have rem (k : ℕ) : (k*k)%4=0 ∨ (k*k)%4=1 := by
    rw [Nat.mul_mod]
    have a := Nat.mod_lt k (by decide : 0<4)
    interval_cases k%4 <;> decide
  obtain ⟨j,xj⟩ := xo
  have xx : x^2%4=1 := by rw [xj];ring_nf;omega
  have h := congrArg (fun n : ℕ => n%4) hz
  change (15*x^2)%4=(z*z)%4 at h
  rw [Nat.mul_mod 15,xx] at h
  rcases rem z with he|he <;> omega


-- Multiplying a two-prime integer by a prime square introduces at most
-- one new complementary pair. A member of every new pair is a q-power.
private lemma spaced_step {p s : ℕ} (hp : p.Prime) (op : Odd p) (os : Odd s)
    (apart : ∀ d : ℕ, d ∣ s → ∀ b : ℕ, b ∣ s → d < 2*b → b < 2*d → d=b) (e : ℕ) :
    midCount (p^(e+2)*s) ≤ midCount (p^e*s)+2 := by
  classical
  let n := p^e*s
  let N := p^(e+2)*s
  let D (x : ℕ) := x.divisors.filter (fun d => x ≤ 2*d^2 ∧ d^2 < 2*x)
  let F := (D N).filter (fun d => ¬p ∣ d)
  have scale : N = p^2*n := by dsimp [N,n];rw [pow_add];ring
  have pos : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (by obtain ⟨j,hj⟩ := os;omega)
  have onum : Odd N := op.pow.mul os
  have dvd {d : ℕ} (hd : d ∈ F) : d ∣ s := by
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hd
    have dn := (Nat.mem_divisors.mp (Finset.mem_filter.mp mem).1).1
    exact ((hp.coprime_iff_not_dvd.mpr miss).symm.pow_right (e+2)).dvd_of_dvd_mul_left dn
  have unique : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro d hd b hb
    have close {u v : ℕ} (hu : u ∈ F) (hv : v ∈ F) : v < 2*u := by
      have l := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      by_contra! bad
      have := Nat.mul_le_mul bad bad
      nlinarith
    exact apart d (dvd hd) b (dvd hb) (close hb hd) (close hd hb)
  have cover : D N ⊆ ((D n).image (fun a => p*a) ∪ F) ∪ F.image (fun b => N/b) := by
    intro d hd
    obtain ⟨mem,inv,prod⟩ := complement onum hd
    by_cases left : p ∣ d
    · by_cases right : p ∣ N/d
      · obtain ⟨u,eu⟩ := left
        obtain ⟨v,ev⟩ := right
        have eq : n=u*v := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
          calc
            p^2*n = N := scale.symm
            _ = d*(N/d) := prod
            _ = _ := by rw [ev,eu];ring
        have up : 0 < u := by by_contra! z;simp [show u=0 by omega] at eq;omega
        have old := (Finset.mem_filter.mp hd).2
        obtain ⟨le,lt⟩ := (middle_pair (Nat.mul_pos hp.pos up)).mp
          (show (p*u)*(p*v) ≤ 2*(p*u)^2 ∧ (p*u)^2 < 2*((p*u)*(p*v)) by
            rwa [prod,ev,eu] at old)
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨v,eq⟩,pos.ne'⟩,?_⟩,eu.symm⟩
        rw [eq]
        apply (middle_pair up).mpr
        exact ⟨Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using le) hp.pos,
          Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_left_comm] using lt : p*u < p*(2*v))⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨N/d,Finset.mem_filter.mpr ⟨mem,right⟩,inv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,left⟩))
  change (D N).card ≤ (D n).card+2
  exact (Finset.card_le_card cover).trans (le_trans (Finset.card_union_le _ _)
    (by have a := Finset.card_union_le ((D n).image (fun a => p*a)) F
        have b := Finset.card_image_le (s:=D n) (f:=fun a => p*a)
        have c := Finset.card_image_le (s:=F) (f:=fun b => N/b)
        omega))

theorem two_prime_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (e f : ℕ) :
    midCount (p^(e+2)*q^f) ≤ midCount (p^e*q^f) + 2 := by
  apply spaced_step hp op oq.pow
  intro d hd b hb db bd
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hb
  have apart {a b : ℕ} (lt : a < b) : 2*q^a ≤ q^b := calc
    _ ≤ q*q^a := Nat.mul_le_mul_right _ hq.two_le
    _ = q^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hq.pos lt
  rcases lt_trichotomy i j with h|rfl|h
  · exact False.elim (bd.not_ge (apart h))
  · rfl
  · exact False.elim (db.not_ge (apart h))

private lemma square_scale {p n : ℕ} (hp : p.Prime) : IsSquare (p^2*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨d,eq⟩
    have dvd : p ∣ d*d := by rw [←eq]; exact ⟨p*n,by ring⟩
    obtain ⟨b,db⟩ := (hp.dvd_mul.mp dvd).elim id id
    refine ⟨b,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_⟩
    rw [eq,db]
    ring
  · rintro ⟨d,rfl⟩
    exact ⟨p*d,by ring⟩

private lemma interpolate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (f m : ℕ) (hm : 0 < m) (e : ℕ) (bound : m ≤ midCount (p^e*q^f))
    (par : Odd m ↔ Odd (midCount (p^e*q^f))) : ∃ i ≤ e, midCount (p^i*q^f)=m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases eq : midCount (p^e*q^f)=m
    · exact ⟨e,le_rfl,eq⟩
    have gap : m+2 ≤ midCount (p^e*q^f) := by simp only [Nat.odd_iff] at par; omega
    have co := cofactor_bound hq (pow_pos hp.pos e) f
    rw [Nat.mul_comm,prime_power_card hp] at co
    match e with
    | 0 | 1 => omega
    | t+2 =>
      have step := two_prime_step hp hq op oq t f
      have scale : p^(t+2)*q^f = p^2*(p^t*q^f) := by rw [pow_add];ring
      have both : Odd (midCount (p^(t+2)*q^f)) ↔ Odd (midCount (p^t*q^f)) := by
        rw [odd_count_iff_square (op.pow.mul oq.pow),odd_count_iff_square (op.pow.mul oq.pow),
          scale,square_scale hp]
      obtain ⟨i,hi,ci⟩ := ih t (by omega) (by omega) (par.trans both)
      exact ⟨i,by omega,ci⟩

private lemma smooth_endpoint {u v : ℕ} (up : 0 < u) (uv : u ∣ v) (lo : u^2 ≤ v)
    (hi : v ≤ 2*u^2) (m : ℕ) (hm : 0 < m) : m ≤ midCount (v*((15:ℕ)^(8*m))^2) := by
  let L := 8*m
  have lb := power_divisors_lower (c:=15) (L:=L) (by decide) (by dsimp [L];omega)
  rw [show (15:ℕ).primeFactors.card=2 by
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors];decide] at lb
  have top : ((15:ℕ)^L)^2 ≤ 2^(8*L) := calc
    _ = (15^2)^L := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2^8)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm
  have count := translated_bound up uv lo hi (pow_pos (by decide : 0 < 15) L) top
  change m ≤ midCount (v*(15^L)^2)
  by_contra! small
  have opp := Nat.mul_le_mul_left (8*L+1) small.le
  have h := lb.trans (count.trans opp)
  dsimp [L] at h
  nlinarith

theorem smooth_realization (m : ℕ) (hm : 0 < m) :
    ∃ i j : ℕ, i ≤ 16*m+1 ∧ j ≤ 16*m+1 ∧ midCount (3^i*5^j)=m := by
  let x := (15:ℕ)^(8*m)
  have xo : Odd x := (by decide : Odd 15).pow
  have split : x^2 = 3^(16*m)*5^(16*m) := by
    calc
      _ = 15^(16*m) := by dsimp [x];rw [←pow_mul];congr 1; omega
      _ = _ := mul_pow 3 5 _
  by_cases om : Odd m
  · have bound := smooth_endpoint (u:=1) (v:=1) (by decide) (by decide) (by decide) (by decide) m hm
    change m ≤ midCount (1*x^2) at bound
    rw [one_mul,split] at bound
    have par : Odd (midCount (3^(16*m)*5^(16*m))) := by
      rw [←split,odd_count_iff_square xo.pow]
      exact ⟨x,pow_two _⟩
    obtain ⟨i,hi,ci⟩ := interpolate (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
      (by decide) (by decide) _ m hm _ bound (iff_of_true om par)
    exact ⟨i,16*m,by omega,by omega,ci⟩
  · have eq : 15*x^2 = 3^(16*m+1)*5^(16*m+1) := by rw [split,pow_succ,pow_succ];ring
    have bound := smooth_endpoint (u:=3) (v:=15) (by decide) (by decide) (by decide) (by decide) m hm
    change m ≤ midCount (15*x^2) at bound
    rw [eq] at bound
    have par : ¬Odd (midCount (3^(16*m+1)*5^(16*m+1))) := by
      rw [←eq,odd_count_iff_square ((by decide : Odd 15).mul xo.pow)]
      rintro ⟨z,hz⟩
      have rem (k : ℕ) : (k*k)%4=0 ∨ (k*k)%4=1 := by
        rw [Nat.mul_mod]
        have a := Nat.mod_lt k (by decide : 0 < 4)
        interval_cases k%4 <;> decide
      obtain ⟨j,xj⟩ := xo
      have xx : x^2%4=1 := by rw [xj];ring_nf;omega
      have h := congrArg (fun n : ℕ => n%4) hz
      change (15*x^2)%4=(z*z)%4 at h
      rw [Nat.mul_mod 15,xx] at h
      rcases rem z with he|he <;> omega
    obtain ⟨i,hi,ci⟩ := interpolate (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
      (by decide) (by decide) _ m hm _ bound (iff_of_false om par)
    exact ⟨i,16*m+1,hi,le_rfl,ci⟩

theorem least_spec {m : ℕ} (hm : 0 < m) :
    Odd (a m) ∧ midCount (a m)=m ∧ a m ≤ 15^(16*m+1) := by
  obtain ⟨i,j,hi,hj,eq⟩ := smooth_realization m hm
  have mem : 3^i*5^j ∈ {y : ℕ | Odd y ∧ midCount y=m} :=
    ⟨(by decide : Odd 3).pow.mul (by decide : Odd 5).pow,eq⟩
  have spec := Nat.sInf_mem (s:={y : ℕ | Odd y ∧ midCount y=m}) ⟨_,mem⟩
  refine ⟨spec.1,spec.2,(Nat.sInf_le mem).trans ?_⟩
  calc
    _ ≤ 3^(16*m+1)*5^(16*m+1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)
    _ = _ := (mul_pow 3 5 _).symm



private lemma spaced_cofactor (f : ℕ) :
    ∀ d : ℕ, d ∣ 11^f*25 → ∀ b : ℕ, b ∣ 11^f*25 → d < 2*b → b < 2*d → d=b := by
  have form {d : ℕ} (hd : d ∣ 11^f*25) : ∃ j k : ℕ,
      (k=11 ∨ k=25 ∨ k=55) ∧ 11*d = 11^j*k := by
    obtain ⟨x,y,hx,hy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hx
    obtain ⟨h,hl,rfl⟩ := (Nat.dvd_prime_pow (p:=5) (m:=2) (by decide)).mp hy
    subst d
    interval_cases h
    · exact ⟨j,11,Or.inl rfl,by ring⟩
    · exact ⟨j,55,Or.inr (Or.inr rfl),by ring⟩
    · exact ⟨j+1,25,Or.inr (Or.inl rfl),by rw [pow_succ];ring⟩
  intro d hd b hb db bd
  obtain ⟨i,k,hk,di⟩ := form hd
  obtain ⟨j,l,hl,bj⟩ := form hb
  have sep {i j k l : ℕ} (h : i < j) (hk : k ≤ 55) (hl : 11 ≤ l) :
      2*(11^i*k) ≤ 11^j*l := calc
    _ ≤ 11^i*121 := by have := Nat.mul_le_mul_left (11^i) (show 2*k ≤ 121 by omega);nlinarith
    _ = 11^(i+1)*11 := by rw [pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) hl
  rcases lt_trichotomy i j with h|rfl|h
  · have := sep h (show k ≤ 55 by omega) (show 11 ≤ l by omega)
    omega
  · have lk : l < 2*k := Nat.lt_of_mul_lt_mul_left (by
      calc 11^i*l = 11*b := bj.symm
           _ < 2*(11*d) := by omega
           _ = 11^i*(2*k) := by rw [di];ring)
    have kl : k < 2*l := Nat.lt_of_mul_lt_mul_left (by
      calc 11^i*k = 11*d := di.symm
           _ < 2*(11*b) := by omega
           _ = 11^i*(2*l) := by rw [bj];ring)
    have : k=l := by omega
    rw [this] at di
    omega
  · have := sep h (show l ≤ 55 by omega) (show 11 ≤ k by omega)
    omega

theorem three_prime_interpolate {e f m : ℕ} (evenE : Even e) (hm : 3 ≤ m)
    (bound : m ≤ midCount (3^e*(11^f*25))) (par : Odd m ↔ Odd (midCount (3^e*(11^f*25)))) :
    ∃ i ≤ e, midCount (3^i*(11^f*25))=m := by
  have os : Odd (11^f*25) := (by decide : Odd 11).pow.mul (by decide)
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases eq : midCount (3^e*(11^f*25))=m
    · exact ⟨e,le_rfl,eq⟩
    have gap : m+2 ≤ midCount (3^e*(11^f*25)) := by simp only [Nat.odd_iff] at par;omega
    match e with
    | 0 =>
      have cap := cofactor_bound (p:=11) (s:=25) (by decide) (by decide) f
      rw [show (25:ℕ).divisors.card=3 from prime_power_card (p:=5) (by decide) 2] at cap
      simp at gap
      omega
    | 1 => simp at evenE
    | t+2 =>
      have step := spaced_step (p:=3) (by decide) (by decide) os (spaced_cofactor f) t
      have scale : 3^(t+2)*(11^f*25) = 3^2*(3^t*(11^f*25)) := by rw [pow_add];ring
      have both : Odd (midCount (3^(t+2)*(11^f*25))) ↔ Odd (midCount (3^t*(11^f*25))) := by
        rw [odd_count_iff_square ((by decide : Odd 3).pow.mul os),
          odd_count_iff_square ((by decide : Odd 3).pow.mul os),scale,square_scale (by decide : Nat.Prime 3)]
      obtain ⟨i,hi,ci⟩ := ih t (by omega) (by obtain ⟨j,hj⟩ := evenE; exact ⟨j-1,by omega⟩) (by omega) (par.trans both)
      exact ⟨i,by omega,ci⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma certified_window {N U : ℕ} (hu : 0 < U)
    (low : 2*(U*11^32)^2 ≤ N) (high : N < 2*(U*11^33)^2) :
    ∃ g : Fin 53 → ℕ, Function.Injective g ∧ ∀ z, ∃ i < 64, ∃ h ≤ 2, ∃ j : ℕ,
      g z = 3^i*5^h*11^j ∧ N ≤ 2*(U*g z)^2 ∧ (U*g z)^2 < 2*N := by
  let table : Array (ℕ × ℕ × ℕ) := #[
    (0,0,32), (16,1,24), (32,2,16), (8,2,27), (59,0,5), (35,0,16), (51,1,8), (11,0,27),
    (27,1,19), (43,2,11), (3,1,30), (19,2,22), (46,0,11), (62,1,3), (22,0,22), (38,1,14),
    (54,2,6), (14,1,25), (30,2,17), (6,2,28), (57,0,6), (33,0,17), (49,1,9), (9,0,28),
    (25,1,20), (41,2,12), (1,1,31), (17,2,23), (44,0,12), (60,1,4), (20,0,23), (36,1,15),
    (52,2,7), (12,1,26), (28,2,18), (4,2,29), (55,0,7), (31,0,18), (47,1,10), (63,2,2),
    (7,0,29), (23,1,21), (39,2,13), (15,2,24), (42,0,13), (58,1,5), (18,0,24), (34,1,16),
    (50,2,8), (10,1,27), (26,2,19), (2,2,30), (53,0,8), (29,0,19), (45,1,11), (61,2,3),
    (5,0,30), (21,1,22), (37,2,14), (13,2,25), (40,0,14), (56,1,6), (16,0,25), (32,1,17),
    (48,2,9), (8,1,28), (24,2,20), (0,2,31), (51,0,9), (27,0,20), (43,1,12), (59,2,4),
    (3,0,31), (19,1,23), (35,2,15), (11,2,26), (62,0,4), (38,0,15), (54,1,7), (14,0,26),
    (30,1,18), (46,2,10), (6,1,29), (22,2,21), (49,0,10), (25,0,21), (41,1,13), (57,2,5),
    (1,0,32), (17,1,24), (33,2,16), (9,2,27), (60,0,5), (36,0,16), (52,1,8), (12,0,27),
    (28,1,19), (44,2,11), (4,1,30), (20,2,22), (47,0,11), (63,1,3), (23,0,22), (39,1,14),
    (55,2,6), (15,1,25), (31,2,17), (7,2,28), (58,0,6), (34,0,17), (50,1,9), (10,0,28),
    (26,1,20), (42,2,12), (2,1,31), (18,2,23), (45,0,12), (61,1,4), (21,0,23), (37,1,15),
    (53,2,7), (13,1,26), (29,2,18), (5,2,29), (56,0,7), (32,0,18), (48,1,10), (8,0,29),
    (24,1,21), (40,2,13), (0,1,32), (16,2,24), (43,0,13), (59,1,5), (19,0,24), (35,1,16),
    (51,2,8), (11,1,27), (27,2,19), (3,2,30), (54,0,8), (30,0,19), (46,1,11), (62,2,3),
    (6,0,30), (22,1,22), (38,2,14), (14,2,25), (41,0,14), (57,1,6), (17,0,25), (33,1,17),
    (49,2,9), (9,1,28), (25,2,20), (1,2,31), (52,0,9), (28,0,20), (44,1,12), (60,2,4),
    (4,0,31), (20,1,23), (36,2,15), (12,2,26), (63,0,4), (39,0,15), (55,1,7), (15,0,26),
    (31,1,18), (47,2,10), (7,1,29), (23,2,21), (50,0,10), (26,0,21), (42,1,13), (58,2,5),
    (2,0,32), (18,1,24), (34,2,16), (10,2,27), (61,0,5), (37,0,16), (53,1,8), (13,0,27),
    (29,1,19), (45,2,11), (5,1,30), (21,2,22), (48,0,11), (24,0,22), (40,1,14), (56,2,6),
    (0,0,33), (16,1,25), (32,2,17), (8,2,28), (59,0,6), (35,0,17), (51,1,9), (11,0,28),
    (27,1,20), (43,2,12), (3,1,31), (19,2,23), (46,0,12), (62,1,4), (22,0,23), (38,1,15),
    (54,2,7), (14,1,26), (30,2,18), (6,2,29), (57,0,7), (33,0,18), (49,1,10), (9,0,29),
    (25,1,21), (41,2,13), (1,1,32), (17,2,24), (44,0,13), (60,1,5), (20,0,24), (36,1,16),
    (52,2,8), (12,1,27), (28,2,19), (4,2,30), (55,0,8), (31,0,19), (47,1,11), (63,2,3),
    (7,0,30), (23,1,22), (39,2,14), (15,2,25), (42,0,14), (58,1,6), (18,0,25), (34,1,17),
    (50,2,9), (10,1,28), (26,2,20), (2,2,31), (53,0,9)]
  let form (n : ℕ) := table[n]?.getD (0,0,0)
  let weight (n : ℕ) := 3^(form n).1 * 5^(form n).2.1 * 11^(form n).2.2
  have facts : (∀ k : Fin 245, (form k).1 < 64 ∧ (form k).2.1 ≤ 2) ∧
      (∀ k : Fin 244, weight k < weight (k+1)) ∧
      (∀ k : Fin 192, weight (k+53) < 2*weight k) ∧
      weight 0 = 11^32 ∧ weight 192 = 11^33 := by
    dsimp only [weight,form,table]
    decide +kernel
  obtain ⟨ranges,adjacent,gaps,first,last⟩ := facts
  have mono : StrictMono (fun k : Fin 245 => weight k) :=
    Fin.strictMono_iff_lt_succ.mpr adjacent
  classical
  let S := (Finset.range 193).filter (fun k => 2*(U*weight k)^2 ≤ N)
  have zero : 0 ∈ S := Finset.mem_filter.mpr ⟨by decide,by rwa [first]⟩
  let p := S.max' ⟨0,zero⟩
  have pm := Finset.mem_filter.mp (S.max'_mem ⟨0,zero⟩)
  change p ∈ Finset.range 193 ∧ 2*(U*weight p)^2 ≤ N at pm
  have ph : p < 192 := by
    have lim := Finset.mem_range.mp pm.1
    have np : p ≠ 192 := by intro eq;have a := pm.2;rw [eq,last] at a;omega
    omega
  have upper : N < 2*(U*weight (p+1))^2 := by
    by_contra! fail
    have mem : p+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fail⟩
    have h : p+1 ≤ p := Finset.le_max' _ _ mem
    omega
  let ix (z : Fin 53) : Fin 245 := ⟨p+1+z.val,by omega⟩
  refine ⟨fun z => weight (ix z),?_,?_⟩
  · intro x y eq
    have h : ix x = ix y := mono.injective eq
    have he := congrArg Fin.val h
    dsimp only [ix] at he
    exact Fin.ext (by omega)
  · intro z
    obtain ⟨li,lh⟩ := ranges (ix z)
    refine ⟨_,li,_,lh,_,rfl,?_,?_⟩
    · have order := mono.monotone (show (⟨p+1,by omega⟩ : Fin 245) ≤ ix z by change p+1 ≤ p+1+z.val;omega)
      exact upper.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left U order) 2))
    · have order := mono.monotone (show ix z ≤ (⟨p+53,by omega⟩ : Fin 245) by change p+1+z.val ≤ p+53;omega)
      have short := gaps ⟨p,ph⟩
      have lt : U*weight (ix z) < U*(2*weight p) :=
        Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt order short) hu
      have sq := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
      have lower := pm.2
      nlinarith only [sq,lower]

private lemma place_window {N V : ℕ} (hv : 0 < V) (start : 2*(V*11^32)^2 ≤ N) :
    ∃ l : ℕ, 2*(V*11^l*11^32)^2 ≤ N ∧ N < 2*(V*11^l*11^33)^2 := by
  let d := 2*(V*11^32)^2
  have dp : 0 < d := by dsimp [d];positivity
  let l := Nat.log 121 (N/d)
  have ratio : 0 < N/d := (Nat.le_div_iff_mul_le dp).mpr (by simpa [d] using start)
  have lo := (Nat.le_div_iff_mul_le dp).mp (Nat.pow_log_le_self 121 ratio.ne')
  have hi := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 121) (N/d))
  have square : 121^l = (11^l)^2 := by
    rw [show (121:ℕ)=11^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm]
  change 121^l*d ≤ N at lo
  change N < 121^(l+1)*d at hi
  rw [pow_succ,square] at hi
  rw [square] at lo
  refine ⟨l,?_,?_⟩
  · calc _ = (11^l)^2*d := by dsimp [d];ring
         _ ≤ _ := lo
  · calc _ < (11^l)^2*121*d := hi
         _ = _ := by dsimp [d];ring

private lemma endpoint_count (t b : ℕ) (ht : 115 ≤ t) :
    106*t ≤ midCount (3^(128*t)*(11^(60*t+b)*25)) := by
  classical
  let A := (3:ℕ)^(64*t)
  let B := (11:ℕ)^(30*t)
  let f := 60*t+b
  let N := 3^(128*t)*(11^f*25)
  let D := N.divisors.filter (fun d => N ≤ 2*d^2 ∧ d^2 < 2*N)
  have eA : 3^(128*t) = A^2 := by dsimp [A];rw [←pow_mul];congr 1;omega
  have eB : 11^f = B^2*11^b := by dsimp [B,f];rw [pow_add,←pow_mul];congr 2;omega
  have am : A*11^32 ≤ B := calc
    _ ≤ A*5^t := Nat.mul_le_mul_left A (le_trans (by decide : 11^32 ≤ 5^115)
      (Nat.pow_le_pow_right (by decide) ht))
    _ = (3^64*5)^t := by change 3^(64*t)*5^t = (3^64*5)^t;rw [mul_pow,pow_mul]
    _ ≤ (11^30)^t := Nat.pow_le_pow_left (by decide) _
    _ = B := (pow_mul _ _ _).symm
  have ab : A ≤ B := (show A ≤ A*11^32 from Nat.le_mul_of_pos_right _ (by positivity)).trans am
  have powcap : 3^(128*t) ≤ 11^f := by
    rw [eA,eB]
    exact (Nat.pow_le_pow_left ab 2).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have positive : 0 < N := by dsimp [N];positivity
  have slab (k : Fin (2*t)) : ∃ g : Fin 53 → ℕ, Function.Injective g ∧
      ∀ z, g z ∈ D ∧ 64*k.val ≤ (g z).factorization 3 ∧ (g z).factorization 3 < 64*(k.val+1) := by
    let V := (3:ℕ)^(64*k.val)
    have vp : 0 < V := by dsimp [V];positivity
    have va : V ≤ A^2 := eA ▸ (Nat.pow_le_pow_right (by decide) (by have := k.isLt;omega) : V ≤ 3^(128*t))
    have size : V*11^32 ≤ A*B := calc
      _ ≤ A^2*11^32 := Nat.mul_le_mul_right _ va
      _ = A*(A*11^32) := by ring
      _ ≤ A*B := Nat.mul_le_mul_left _ am
    have start : 2*(V*11^32)^2 ≤ N := calc
      _ ≤ 2*(A*B)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2)
      _ ≤ 3^(128*t)*(11^f*25) := by
        rw [eA,eB,mul_pow]
        have pos := pow_pos (by decide : 0 < 11) b
        have := Nat.mul_le_mul_left (A^2*B^2) (show 2 ≤ 11^b*25 by omega)
        nlinarith only [this]
    obtain ⟨l,lo,hi⟩ := place_window vp start
    let U := V*11^l
    have up : 0 < U := Nat.mul_pos vp (pow_pos (by decide) _)
    obtain ⟨w,inj,ws⟩ := certified_window up lo hi
    refine ⟨fun z => U*w z,fun _ _ eq => inj (Nat.eq_of_mul_eq_mul_left up eq),?_⟩
    intro z
    obtain ⟨i,ii,h,hh,j,eq,lower,upper⟩ := ws z
    have form : U*w z = 3^(64*k.val+i)*5^h*11^(l+j) := by
      dsimp [U,V];rw [eq,pow_add,pow_add];ring
    have jbound : l+j ≤ f := by
      by_contra! bad
      have above : 11^(f+1) ≤ U*w z := calc
        _ ≤ 11^(l+j) := Nat.pow_le_pow_right (by decide) bad
        _ ≤ _ := by rw [form];apply Nat.le_mul_of_pos_left;positivity
      have squeeze := (Nat.pow_le_pow_left above 2).trans_lt upper
      change (11^(f+1))^2 < 2*(3^(128*t)*(11^f*25)) at squeeze
      rw [pow_succ 11 f] at squeeze
      have cap := Nat.mul_le_mul_right (11^f*25) powcap
      nlinarith only [squeeze,cap,sq_nonneg (11^f : ℕ)]
    have ibound : 64*k.val+i ≤ 128*t := by have := k.isLt;omega
    have dvd : U*w z ∣ N := by
      rw [form];dsimp [N]
      rw [show (25:ℕ)=5^2 by decide,Nat.mul_comm (11^f) (5^2),←Nat.mul_assoc]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ ibound) (pow_dvd_pow _ hh)) (pow_dvd_pow _ jbound)
    have ord : (U*w z).factorization 3 = 64*k.val+i := by
      rw [form,Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp [Nat.factorization_pow, (by decide : Nat.Prime 3).factorization,
        (by decide : Nat.Prime 5).factorization,(by decide : Nat.Prime 11).factorization]
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd,positive.ne'⟩,lower,upper⟩,by change 64*k.val ≤ (U*w z).factorization 3;omega,
      by change (U*w z).factorization 3 < 64*(k.val+1);omega⟩
  choose g inj spec using slab
  let map (p : Fin (2*t) × Fin 53) := g p.1 p.2
  have mono : Function.Injective map := by
    rintro ⟨k,z⟩ ⟨k',z'⟩ eq
    change g k z = g k' z' at eq
    have a := (spec k z).2
    have b := (spec k' z').2
    rw [eq] at a
    have e : k=k' := Fin.ext (by omega)
    subst k'
    exact Prod.ext rfl (inj k eq)
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=D) map
    (fun p _ => (spec p.1 p.2).1) mono.injOn
  simpa [midCount,D,N,f,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using count


private lemma endpoint_size (t : ℕ) (ht : 115 ≤ t) :
    275*(3^64*11^30)^(2*t) < 15^(106*(t-1)) := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have c : (3^64*11^30)^2 ≤ (15:ℕ)^106 := by decide
    have op : 0 < (3^64*11^30:ℕ)^2 := by positivity
    calc
      _ = (275*(3^64*11^30)^(2*t))*(3^64*11^30)^2 := by rw [Nat.mul_succ,pow_add];ring
      _ < 15^(106*(t-1))*(3^64*11^30)^2 := Nat.mul_lt_mul_of_pos_right ih op
      _ ≤ 15^(106*(t-1))*15^106 := Nat.mul_le_mul_left _ c
      _ = _ := by rw [←pow_add];congr 1;omega

theorem three_prime_witness {m : ℕ} (hm : 12085 ≤ m) :
    ∃ n : ℕ, Odd n ∧ midCount n=m ∧ n < 15^(m-1) := by
  let t := (m+105)/106
  let b := if Odd m then 0 else 1
  let f := 60*t+b
  let x := 5*(3^64*11^30)^t
  let N := 3^(128*t)*(11^f*25)
  have ht : 115 ≤ t := by dsimp [t];omega
  have ep : N = x^2*11^b := by
    dsimp only [N,x,f]
    rw [pow_add,mul_pow 5,mul_pow (3^64),mul_pow ((3^64)^t),←pow_mul (3^64),←pow_mul (11^30),
      ←pow_mul 3,←pow_mul 11]
    rw [show 64*(t*2)=128*t by omega,show 30*(t*2)=60*t by omega]
    ring
  have oddN : Odd N := (by decide : Odd 3).pow.mul ((by decide : Odd 11).pow.mul (by decide))
  have ox : Odd x := (by decide : Odd 5).mul (((by decide : Odd 3).pow.mul (by decide : Odd 11).pow).pow)
  have par : Odd m ↔ Odd (midCount N) := by
    rw [odd_count_iff_square oddN,ep]
    by_cases om : Odd m
    · rw [show b=0 from if_pos om,pow_zero,mul_one]
      exact iff_of_true om ⟨x,pow_two _⟩
    · rw [show b=1 from if_neg om,pow_one]
      apply iff_of_false om
      rintro ⟨z,eq⟩
      obtain ⟨v,hv⟩ := ox
      have xx : x^2%4=1 := by rw [hv];ring_nf;omega
      have red := congrArg (fun n : ℕ => n%4) eq
      change (x^2*11)%4=(z*z)%4 at red
      rw [Nat.mul_mod,xx,Nat.mul_mod z] at red
      have rz := Nat.mod_lt z (by decide : 0 < 4)
      interval_cases z%4 <;> contradiction
  have count : m ≤ midCount N := le_trans (by dsimp [t];omega : m ≤ 106*t) (endpoint_count t b ht)
  obtain ⟨i,ie,ci⟩ := three_prime_interpolate (e:=128*t) (f:=f) (by exact ⟨64*t,by omega⟩)
    (by omega) count par
  refine ⟨3^i*(11^f*25),(by decide : Odd 3).pow.mul ((by decide : Odd 11).pow.mul (by decide)),ci,?_⟩
  have bl : 11^b ≤ 11 := by dsimp [b];split <;> decide
  calc
    _ ≤ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ie)
    _ ≤ 275*(3^64*11^30)^(2*t) := by
      rw [ep];dsimp only [x];rw [mul_pow,←pow_mul]
      have aux := Nat.mul_le_mul_left (25*(3^64*11^30)^(t*2)) bl
      rw [Nat.mul_comm 2 t]
      nlinarith only [aux]
    _ < 15^(106*(t-1)) := endpoint_size t ht
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [t];omega)

theorem eventual_three_primes {m : ℕ} (hm : 12085 ≤ m) : 3 ≤ (a m).primeFactors.card := by
  obtain ⟨od,cm,_⟩ := least_spec (m:=m) (by omega)
  obtain ⟨y,oy,cy,small⟩ := three_prime_witness hm
  have least : a m ≤ y := Nat.sInf_le (s:={z : ℕ | Odd z ∧ midCount z=m}) ⟨oy,cy⟩
  by_contra! few
  obtain ⟨p,q,e,f,hp,hq,pq,eq,ep,fq⟩ := small_support
    (by obtain ⟨j,hj⟩ := od;omega : 0 < a m) (by omega : 2 ≤ midCount (a m)) few
  have ex : 1 ≤ e := by omega
  have fx : 1 ≤ f := by omega
  have nod : ¬2 ∣ a m := by obtain ⟨j,hj⟩ := od;omega
  have p2 : p ≠ 2 := by rintro rfl;apply nod;rw [eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have q2 : q ≠ 2 := by rintro rfl;apply nod;rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have lo {p : ℕ} (hp : p.Prime) (ht : p ≠ 2) : p=3 ∨ 5 ≤ p := by
    have two := hp.two_le
    have four : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
    omega
  have prod : 15 ≤ p*q := by
    rcases lo hp p2 with rfl|a <;> rcases lo hq q2 with rfl|b <;> first | contradiction | nlinarith
  have lower : 15^(m-1) ≤ a m := calc
    _ ≤ (p*q)^(m-1) := Nat.pow_le_pow_left prod _
    _ = _ := mul_pow p q _
    _ ≤ p^e*q^f := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega))
      (Nat.pow_le_pow_right hq.pos (by omega))
    _ = _ := eq.symm
  omega


-- The remaining sparse candidates have exactly three distinct prime factors.
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Odd n → n.primeFactors.card = 3 → B ≤ midCount n →
  n < 15^(midCount n-1) → (∀ p e s : ℕ, p.Prime → 0 < e → n = p^e*s →
    p^e ≤ 2*s ∧ midCount n ≤ s.divisors.card) →
  ∃ y < n, Odd y ∧ midCount y = midCount n

-- In the larger-support case, all smaller prescribed odd primes already divide n.
def H2 : Prop := ∀ i : ℕ, ∃ B : ℕ, ∀ n : ℕ, Odd n → 4 ≤ n.primeFactors.card →
  B ≤ midCount n → n < 15^(midCount n-1) →
  (∀ p e s : ℕ, p.Prime → 0 < e → n = p^e*s → p^e ≤ 2*s ∧ midCount n ≤ s.divisors.card) →
  (∀ j < i, Nat.nth Nat.Prime (j+1) ∣ n) → ¬ Nat.nth Nat.Prime (i+1) ∣ n →
  ∃ y < n, Odd y ∧ midCount y = midCount n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354385.main := by
  rintro ⟨B,triples⟩ extend k
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ i hi => by omega⟩
  | succ k ih =>
    obtain ⟨a₀,_,prev⟩ := ih
    obtain ⟨b,step⟩ := extend k
    refine ⟨max 12085 (max a₀ (max B b)),by omega,?_⟩
    intro m hm i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with smaller|rfl
    · exact prev m (by omega) i smaller
    by_contra missing
    obtain ⟨od,cm,_⟩ := least_spec (m:=m) (by omega)
    have least (y : ℕ) (oy : Odd y) (eq : midCount y = midCount (a m)) : a m ≤ y :=
      Nat.sInf_le (s:={z : ℕ | Odd z ∧ midCount z=m}) ⟨oy,eq.trans cm⟩
    obtain ⟨w,ow,cw,size⟩ := three_prime_witness (m:=m) (by omega)
    have cap : a m < 15^(midCount (a m)-1) := by
      rw [cm];exact (least w ow (cw.trans cm.symm)).trans_lt size
    have restrict := fun p e s => @minimal_restriction (a m) od (by omega) least p e s
    have three := eventual_three_primes (m:=m) (by omega)
    by_cases equal : (a m).primeFactors.card = 3
    · obtain ⟨y,lt,oy,ey⟩ := triples (a m) od equal (by omega) cap restrict
      exact lt.not_ge (least y oy ey)
    · obtain ⟨y,lt,oy,ey⟩ := step (a m) od (by omega) (by omega) cap restrict (prev m (by omega)) missing
      exact lt.not_ge (least y oy ey)

end OMA.R_oeis_a354385_R1
