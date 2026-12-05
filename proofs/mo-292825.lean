import OMAStatements.S_mo_292825

namespace DivisorUnions

open Finset OMA.S_mo_292825

def tau (x : ℕ) := x.divisors.card

theorem entry_le {s : Finset ℕ} {n k : ℕ} (hs : s ⊆ Icc 1 n) (hk : s.card ≤ k) :
    (s.biUnion Nat.divisors).card ≤ hcs n k :=
  Finset.le_sup (f := fun s : Finset ℕ => (s.biUnion Nat.divisors).card)
    (mem_filter.mpr ⟨mem_powerset.mpr hs,hk⟩)

theorem singleton_le {x n : ℕ} (h : x ∈ Icc 1 n) : tau x ≤ hcs n 1 := by
  simpa [tau] using entry_le (s := {x}) (singleton_subset_iff.mpr h) (by simp : ({x} : Finset ℕ).card ≤ 1)

theorem upper (n k : ℕ) : hcs n k ≤ k*hcs n 1 := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨hs,hk⟩ := mem_filter.mp hs
  exact (s.card_biUnion_le_card_mul Nat.divisors _ (fun x hx => singleton_le (mem_powerset.mp hs hx))).trans
    (Nat.mul_le_mul_right _ hk)

theorem maximizer {n : ℕ} (hn : 1 ≤ n) : ∃ a ∈ Icc 1 n, hcs n 1 = tau a := by
  let S := Icc 1 n
  have hS : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨a,ha,ea⟩ := Finset.sup_mem_of_nonempty (f := tau) hS
  refine ⟨a,ha,le_antisymm ?_ (singleton_le ha)⟩
  rw [ea]
  apply Finset.sup_le
  intro s hs
  obtain ⟨sub,card⟩ := mem_filter.mp hs
  have le := s.card_biUnion_le_card_mul Nat.divisors (S.sup tau)
    (fun i hi => Finset.le_sup (f := tau) (mem_powerset.mp sub hi))
  exact le.trans (by simpa using Nat.mul_le_mul_right (S.sup tau) card)

theorem tau_power {p : ℕ} (hp : p.Prime) (a : ℕ) : tau (p^a)=a+1 := by
  simp [tau,Nat.divisors_prime_pow hp]

theorem tau_split {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (k : ℕ) :
    tau (p^k*x) = (k + x.factorization p + 1)*tau (ordCompl[p] x) := by
  nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self x p]
  rw [← mul_assoc,← pow_add,(show tau (_ * _) = _ from
    (Nat.coprime_ordCompl hp hx.ne').pow_left (k+x.factorization p) |>.card_divisors_mul)]
  rw [← tau_power hp]
  rfl

theorem tau_decompose {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    tau x = (x.factorization p+1)*tau (ordCompl[p] x) := by simpa using tau_split hp hx 0

theorem tau_mul_prime {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    tau (p*x) ≤ 2*tau x := by
  have a := tau_split hp hx 1
  rw [pow_one] at a
  rw [a,tau_decompose hp hx]
  nlinarith

-- A fixed factor of space below the cutoff costs a vanishing fraction
-- of the maximum divisor count.
theorem compression (C t : ℕ) (hC : 0 < C) :
    ∃ N, ∀ n ≥ N, ∃ u : ℕ, 0 < u ∧ C*u ≤ n ∧ t*hcs n 1 ≤ (t+1)*tau u := by
  let a := (t+1)*C+1
  let P := C*2^a
  let H := (a+1)^P
  refine ⟨C*2^H,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by
    have : 0 < C*2^H := by positivity
    omega
  obtain ⟨x,hx,mx⟩ := maximizer hn1
  obtain ⟨hpos,hxn⟩ := mem_Icc.mp hx
  rw [mx]
  by_cases large : ∃ p ∈ x.primeFactors, a ≤ x.factorization p
  · obtain ⟨p,hp,ha⟩ := large
    have prime := Nat.prime_of_mem_primeFactors hp
    let b := ordCompl[p] x
    let d := x.factorization p-C
    have hp2 := prime.two_le
    have hc : C ≤ x.factorization p := by dsimp [a] at ha; nlinarith
    have ed : d+C = x.factorization p := Nat.sub_add_cancel hc
    have ex : p^C*(p^d*b)=x := by
      rw [← mul_assoc,← pow_add,add_comm C d,ed]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
    have bpos : 0 < b := Nat.ordCompl_pos _ (by omega)
    have cp : C ≤ p^C := (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left hp2 _)
    refine ⟨p^d*b,mul_pos (pow_pos prime.pos _) bpos,(Nat.mul_le_mul_right _ cp).trans (ex ▸ hxn),?_⟩
    have hrel : t*(x.factorization p+1) ≤ (t+1)*(d+1) := by
      dsimp [a] at ha
      nlinarith [congrArg (fun j : ℕ => t*j) ed]
    rw [tau_decompose prime (by omega : 0 < x)]
    have et : tau (p^d*b) = (d+1)*tau b := by
      change (p^d*b).divisors.card = _
      rw [((Nat.coprime_ordCompl prime (by omega : x ≠ 0)).pow_left d).card_divisors_mul]
      exact congrArg (· * tau b) (tau_power prime d)
    rw [et,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ hrel
  · have low (p) (hp : p.Prime) : x.factorization p < a := by
      by_contra! h
      by_cases hm : p ∈ x.primeFactors
      · exact large ⟨p,hm,h⟩
      · have hzero : x.factorization p = 0 := by
          simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using hm
        dsimp [a] at h
        omega
    by_cases big : ∃ p ∈ x.primeFactors, P ≤ p
    · obtain ⟨p,hp,ple⟩ := big
      have pr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨y,ey⟩ := Nat.dvd_of_mem_primeFactors hp
      have yp : 0 < y := by
        by_contra! hz
        have : y = 0 := by omega
        simp [this] at ey
        omega
      have hyx : y ∣ x := ⟨p,by rw [ey,mul_comm]⟩
      have e2 := (Nat.factorization_le_iff_dvd yp.ne' (by omega : x ≠ 0)).mpr hyx 2
      have lo2 := low 2 Nat.prime_two
      have two : 2*tau y ≤ tau (2^a*y) := by
        rw [tau_split Nat.prime_two yp,tau_decompose (p := 2) Nat.prime_two yp,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have hs : C*(2^a*y) ≤ n := by
        rw [← mul_assoc]
        exact (Nat.mul_le_mul_right y ple).trans (ey ▸ hxn)
      refine ⟨2^a*y,by positivity,hs,?_⟩
      have le : tau x ≤ tau (2^a*y) := ey ▸ (tau_mul_prime pr yp).trans two
      exact (Nat.mul_le_mul_left t le).trans (Nat.mul_le_mul_right _ (by omega))
    · have hlim : x.primeFactors ⊆ range P := by
        intro p hp
        exact mem_range.mpr (lt_of_not_ge (fun h => big ⟨p,hp,h⟩))
      have hcount : tau x ≤ H := by
        rw [tau,Nat.card_divisors (by omega : x ≠ 0)]
        exact (prod_le_pow_card _ _ (a+1) (fun p hp => by
          have := low p (Nat.prime_of_mem_primeFactors hp); omega)).trans
            (Nat.pow_le_pow_right (by omega) (by simpa using card_le_card hlim))
      refine ⟨2^H,by positivity,hn,?_⟩
      rw [tau_power Nat.prime_two]
      nlinarith

theorem trim (t u A : ℕ) (hu : 0 < u) (hA : 0 < A) (hbound : ∀ p ∈ u.primeFactors, p ≤ A) :
    ∃ b L : ℕ, 0 < b ∧ 0 < L ∧ L ≤ A ∧ (∀ p ∈ b.primeFactors, p ≤ L) ∧
      b*L^t ≤ u ∧ tau u ≤ 2^t*tau b := by
  induction t generalizing u A with
  | zero => exact ⟨u,A,hu,hA,le_rfl,hbound,by simp,by simp⟩
  | succ t ih =>
    by_cases h : u = 1
    · subst u
      exact ⟨1,1,by decide,by decide,hA,by simp,by simp,by simp [tau]; exact Nat.one_le_two_pow⟩
    have ne := Nat.nonempty_primeFactors.mpr (show 1 < u by omega)
    let p := u.primeFactors.max' ne
    have hm : p ∈ u.primeFactors := max'_mem _ _
    have pr := Nat.prime_of_mem_primeFactors hm
    obtain ⟨y,ey⟩ := Nat.dvd_of_mem_primeFactors hm
    have yp : 0 < y := by
      by_contra! hz
      have : y = 0 := by omega
      simp [this] at ey
      omega
    have sub := Nat.primeFactors_mono (show y ∣ u from ⟨p,by rw [ey,mul_comm]⟩) hu.ne'
    obtain ⟨b,L,hb,hL,lp,allp,sz,ct⟩ := ih y p yp pr.pos (fun q hq => le_max' _ _ (sub hq))
    refine ⟨b,L,hb,hL,lp.trans (hbound _ hm),allp,?_,?_⟩
    · rw [pow_succ,← mul_assoc,ey,mul_comm p]
      exact Nat.mul_le_mul sz lp
    · rw [ey,pow_succ' 2 t,mul_assoc]
      exact (tau_mul_prime pr yp).trans (Nat.mul_le_mul_left 2 ct)

theorem tau_prime_product (q : ℕ → ℕ) (hp : ∀ i, (q i).Prime) (inj : Function.Injective q)
    (t : ℕ) : tau (∏ j ∈ range t, q j) = 2^t := by
  induction t with
  | zero => simp [tau]
  | succ t ih =>
    rw [prod_range_succ]
    have cp : (∏ j ∈ range t, q j).Coprime (q t) :=
      Nat.Coprime.prod_left (fun j hj => (Nat.coprime_primes (hp j) (hp t)).mpr
        (inj.ne (Nat.ne_of_lt (mem_range.mp hj))))
    change ((∏ j ∈ range t, q j) * q t).divisors.card = _
    rw [cp.card_divisors_mul]
    change tau _ * tau _ = _
    have e : tau (q t) = 2 := by simpa using tau_power (hp t) 1
    rw [ih,e,pow_succ]


theorem pack {t k u n : ℕ} (hu : 0 < u) (hsize : (2^(k*t))^t*u ≤ n) :
    ∃ b : ℕ, tau u ≤ 2^t*tau b ∧ k*((2^t-1)*tau b) ≤ hcs n k := by
  obtain ⟨b,L,hb,hL,_,allp,sz,ct⟩ := trim t u u hu hu (fun _ => Nat.le_of_mem_primeFactors)
  have aux (j : ℕ) := Nat.exists_prime_lt_and_le_two_mul (2^j * L) (by positivity)
  choose q pq lo hi using aux
  have mono : StrictMono q := strictMono_nat_of_lt_succ fun j => calc
    q j ≤ 2 * (2^j*L) := hi j
    _ = 2^(j+1)*L := by ring
    _ < q (j+1) := lo _
  have qgt (j : ℕ) : L < q j := by
    have h : 1 ≤ 2^j := Nat.one_le_two_pow
    exact (by simpa using Nat.mul_le_mul_right L h : L ≤ 2^j*L).trans_lt (lo j)
  let v (i : ℕ) := ∏ j ∈ range t, q (i*t+j)
  have vp (i : ℕ) : 0 < v i := prod_pos fun j _ => (pq _).pos
  have vt (i : ℕ) : tau (v i) = 2^t :=
    tau_prime_product (fun j => q (i*t+j)) (fun _ => pq _) (fun _ _ he => by
      have h := mono.injective he; omega) t
  have vb (i : ℕ) : b.Coprime (v i) := by
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.Coprime.symm
    apply (pq _).coprime_iff_not_dvd.mpr
    intro hd
    exact (Nat.not_lt_of_ge (allp _ ((pq _).mem_primeFactors hd hb.ne'))) (qgt _)
  have sep (i l : ℕ) (hil : i < l) {j j' : ℕ} (hj : j < t) :
      i*t+j < l*t+j' := calc
    _ < (i+1)*t := by rw [add_mul,one_mul]; omega
    _ ≤ l*t := Nat.mul_le_mul_right _ hil
    _ ≤ _ := Nat.le_add_right _ _
  have cop (i l : ℕ) (hne : i ≠ l) : (v i).Coprime (v l) := by
    apply Nat.Coprime.prod_left
    intro j hj
    apply Nat.Coprime.prod_right
    intro j' hj'
    apply (Nat.coprime_primes (pq _) (pq _)).mpr
    apply mono.injective.ne
    rcases lt_or_gt_of_ne hne with h|h
    · exact (sep i l h (mem_range.mp hj)).ne
    · exact (sep l i h (mem_range.mp hj')).ne'
  have small (i : ℕ) (hi' : i < k) : b*v i ≤ n := by
    have vi : v i ≤ (2^(k*t)*L)^t := by
      refine (prod_le_pow_card (range t) (fun j => q (i*t+j)) (2^(k*t)*L) ?_).trans_eq (by rw [card_range])
      intro j hj
      have idx : i*t+j < k*t := by simpa using sep i k hi' (j' := 0) (mem_range.mp hj)
      calc
        q (i*t+j) ≤ 2*(2^(i*t+j)*L) := hi _
        _ = 2^(i*t+j+1)*L := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) idx)
    calc
      b*v i ≤ b*(2^(k*t)*L)^t := Nat.mul_le_mul_left _ vi
      _ = (2^(k*t))^t*(b*L^t) := by rw [mul_pow]; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ sz).trans hsize
  let D (i : ℕ) := (b*v i).divisors \ b.divisors
  have cd (i : ℕ) : (D i).card = (2^t-1)*tau b := by
    have hz := mul_pos hb (vp i)
    have sub := Nat.divisors_subset_of_dvd hz.ne' (dvd_mul_right b (v i))
    rw [show (D i).card = _ from card_sdiff_of_subset sub,(vb i).card_divisors_mul]
    change tau b*tau (v i)-tau b = _
    rw [vt,Nat.sub_mul,one_mul,mul_comm]
  have dis : ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro i hi' l hl' hne
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨hd',hn⟩ := mem_sdiff.mp hd
    have h1 := Nat.dvd_of_mem_divisors hd'
    have h2 := Nat.dvd_of_mem_divisors (mem_sdiff.mp he).1
    have g := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left,(cop i l hne).gcd_eq_one,mul_one] at g
    exact hn (Nat.mem_divisors.mpr ⟨g,hb.ne'⟩)
  let s := (range k).image (fun i => b*v i)
  have hs : s ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨mul_pos hb (vp i),small i (mem_range.mp hi')⟩
  have incl : (range k).biUnion D ⊆ s.biUnion Nat.divisors := by
    intro d hd
    obtain ⟨i,hi',hd'⟩ := mem_biUnion.mp hd
    exact mem_biUnion.mpr ⟨b*v i,mem_image_of_mem _ hi',(mem_sdiff.mp hd').1⟩
  refine ⟨b,ct,?_⟩
  calc
    k*((2^t-1)*tau b) = ((range k).biUnion D).card := by rw [card_biUnion dis]; simp [cd]
    _ ≤ _ := (card_le_card incl).trans (entry_le hs (by simpa [s] using
      (card_image_le : s.card ≤ (range k).card)))

theorem limit (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (hcs n k : ℝ)/(hcs n 1 : ℝ)) Filter.atTop (nhds (k : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_gt (2*(k:ℝ)/ε)
  let D : ℕ := 2^t
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have dt : (t:ℝ) < D := by exact_mod_cast (Nat.lt_two_pow_self (n := t))
  have large : 2*(k:ℝ) < (D:ℝ)*ε := (div_lt_iff₀ hε).mp (ht.trans dt)
  let C : ℕ := (2^(k*t))^t
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N,hN⟩ := compression C (D-1) hC
  refine ⟨max 1 N,?_⟩
  intro n hn
  obtain ⟨u,hu,hsize,comp⟩ := hN n ((le_max_right _ _).trans hn)
  obtain ⟨b,tr,pk⟩ := pack (t := t) (k := k) hu hsize
  let M : ℝ := hcs n 1
  let K : ℝ := hcs n k
  let d : ℝ := D
  let U : ℝ := tau u
  let B : ℝ := tau b
  have pos : 0 < M := by
    have one := singleton_le (show 1 ∈ Icc 1 n from mem_Icc.mpr ⟨le_rfl,(le_max_left _ _).trans hn⟩)
    simp [tau] at one
    dsimp [M]
    exact_mod_cast (show 0 < hcs n 1 by omega)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast hD
  have ds : (↑(D-1) : ℝ) = d-1 := by rw [Nat.cast_sub hD,Nat.cast_one]
  rw [Nat.sub_add_cancel hD] at comp
  have co : (d-1)*M ≤ d*U := by
    rw [← ds]
    dsimp [M,d,U]
    exact_mod_cast comp
  have tr' : U ≤ d*B := by dsimp [U,d,B]; exact_mod_cast tr
  have pk' : (k:ℝ)*((d-1)*B) ≤ K := by
    rw [← ds]
    dsimp [B,K]
    exact_mod_cast pk
  have up : K ≤ (k:ℝ)*M := by dsimp [K,M]; exact_mod_cast upper n k
  have hnon : 0 ≤ d-1 := by linarith
  have bound : (k:ℝ)*(d-1)*((d-1)*M) ≤ d^2*K := calc
    _ ≤ (k:ℝ)*(d-1)*(d*(d*B)) := mul_le_mul_of_nonneg_left (co.trans (mul_le_mul_of_nonneg_left tr' (by linarith)))
      (mul_nonneg (Nat.cast_nonneg _) hnon)
    _ = d^2*((k:ℝ)*((d-1)*B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pk' (sq_nonneg _)
  have er : (d^2)*((k:ℝ)*M-K) ≤ 2*d*(k:ℝ)*M := by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) pos.le]
  have strict : 2*d*(k:ℝ)*M < d^2*(ε*M) := by
    calc
      _ = d*M*(2*(k:ℝ)) := by ring
      _ < d*M*(d*ε) := mul_lt_mul_of_pos_left large (mul_pos (by linarith) pos)
      _ = _ := by ring
  have near : (k:ℝ)*M-K < ε*M := (mul_lt_mul_iff_right₀ (show 0 < d^2 by positivity)).mp (er.trans_lt strict)
  change dist (K/M) (k:ℝ) < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ pos).mpr up))]
  have hl : (k:ℝ)-ε < K/M := (lt_div_iff₀ pos).mpr (by nlinarith)
  linarith

end DivisorUnions

theorem OMA.solution : type_of% @OMA.S_mo_292825.main := DivisorUnions.limit
