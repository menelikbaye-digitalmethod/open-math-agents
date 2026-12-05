import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1

/-! Base-p obstruction sets for the two adjacent nine-term windows of Erdős 396. -/

namespace Erdos396PrimeBoxes
open Finset
open scoped Classical

private theorem twice_append {p q i b : ℕ} (hi : 2*i < p) :
    2*(p*q+i) < p*b ↔ 2*q < b := by
  constructor
  · intro h
    by_contra! h'
    have ht := Nat.mul_le_mul_left p h'
    nlinarith
  · intro h
    have ht := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    nlinarith

private theorem digit_remainder {p q i : ℕ} (hi : i < p) :
    (p*q+i) % p^2 = p*(q%p)+i := by
  have hmod := Nat.mod_lt q (by omega : 0 < p)
  have hle := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hmod)
  have hsmall : p*(q%p)+i < p^2 := by nlinarith
  have he : p*q+i = (p*(q%p)+i) + p^2*(q/p) := by
    calc
      p*q+i = p*(q%p+p*(q/p))+i := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

/-- Failure at a divisor of an offset occurs precisely in the square with
both digits of the cofactor below half the base. -/
theorem obstruction_digits {p q i : ℕ} (hi : 2*i < p) :
    (2*(p*q+i) < p^3 ∧ 2*((p*q+i)%p^2) < p^2) ↔
      2*(q/p) < p ∧ 2*(q%p) < p := by
  have hlow : 2*((p*q+i)%p^2) < p^2 ↔ 2*(q%p)<p := by
    rw [digit_remainder (by omega : i<p), show p^2 = p*p by ring]
    exact twice_append hi
  have hhigh : 2*(p*q+i)<p^3 ↔ 2*q<p^2 := by
    rw [show p^3=p*p^2 by ring]
    exact twice_append hi
  rw [hlow,hhigh]
  constructor
  · rintro ⟨h,hv⟩
    have hh : 2*(p*(q/p)+(q%p)) < p*p := by simpa [Nat.div_add_mod,pow_two] using h
    exact ⟨(twice_append hv).mp hh,hv⟩
  · rintro ⟨h,hv⟩
    have hh := (twice_append (q:=q/p) hv).mpr h
    exact ⟨by simpa [Nat.div_add_mod,pow_two] using hh,hv⟩

private theorem offset_divides {p n i k : ℕ} (hi : i < k) (hit : p  ∣  n-i) :
    p  ∣  n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : i=k
    · subst i; exact dvd_mul_of_dvd_left hit _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

/-- The two endpoint tests are exactly the absence of marked integers in the
single interval of eighteen terms. The total number of primes is unrestricted. -/
theorem paired_windows {m : ℕ} (hm : 9 ≤ m) :
    (∀ n ∈ ({m,m+9}:Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
      p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)) ↔
    (∀ x ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → 17 < p →
      ∀ j a : ℕ, 2*j<p → 2*a < p → x ≠ p*(p*j+a)) := by
  constructor
  · intro h x hx p hp hp17 j a hj ha hxeq
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    obtain ⟨n,hn,hxn,hi8⟩ : ∃ n ∈ ({m,m+9}:Finset ℕ), x ≤ n ∧ n-x<9 := by
      by_cases b : x ≤ m
      · exact ⟨m,by simp,b,by omega⟩
      · exact ⟨m+9,by simp,hi,by omega⟩
    let i := n-x
    let q := p*j+a
    have hnq : n=p*q+i := by dsimp [i,q]; omega
    have haq : a < p := by omega
    have hp0 : 0<p := by omega
    have hqdiv : q/p=j := by simp [q,Nat.mul_add_div hp0,Nat.div_eq_of_lt haq]
    have hqmod : q%p=a := by simp [q,Nat.mod_eq_of_lt haq]
    have hh := (obstruction_digits (q:=q) (by dsimp [i];omega : 2*i<p)).2 ⟨hqdiv ▸ hj,hqmod ▸ ha⟩
    rw [← hnq] at hh
    have hdi : p ∣ n-i := ⟨q,by dsimp [i,q];omega⟩
    exact (Nat.not_lt_of_ge (h n hn p hp hp17 hh.1 (offset_divides hi8 hdi))) hh.2
  · intro h n hn p hp hp17 hc hd
    obtain ⟨i,hi,hd⟩ := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.prime_has_offset hp hd
    have hn' : n=m ∨ n=m+9 := by simpa only [mem_insert,mem_singleton] using hn
    have hxi : n-i ∈ Icc (m-8) (m+9) := mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨q,hq⟩ := hd
    have he : n=p*q+i := by omega
    by_contra! hbad
    obtain ⟨hu,hv⟩ := (obstruction_digits (q:=q) (by omega : 2*i<p)).mp (by simpa only [← he] using And.intro hc hbad)
    apply h (n-i) hxi p hp hp17 (q/p) (q%p) hu hv
    rw [Nat.div_add_mod,hq]

/-- The untruncated exceptional set for one prime is an injective square of
digits. Its zero element is harmless in windows starting at one or above. -/
theorem prime_box_size {p : ℕ} (hp : 0 < p) :
    let w := (p+1)/2
    (((range w) ×ˢ (range w)).image (fun z : ℕ×ℕ => p*(p*z.1 + z.2))).card = w^2 := by
  intro w
  have hw : w ≤ p := by dsimp [w]; omega
  have hinj : Set.InjOn (fun z : ℕ×ℕ => p*(p*z.1+z.2)) (↑(range w ×ˢ range w) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    have x2 : x.2 < p := (mem_range.mp (mem_product.mp hx).2).trans_le hw
    have y2 : y.2 < p := (mem_range.mp (mem_product.mp hy).2).trans_le hw
    have hxy : p*x.1 + x.2 = p*y.1+y.2 := Nat.eq_of_mul_eq_mul_left hp he
    have he2 := congrArg (fun t : ℕ => t%p) hxy
    have h2 : x.2 = y.2 := by simpa [Nat.mod_eq_of_lt x2,Nat.mod_eq_of_lt y2] using he2
    have he1 := congrArg (fun t : ℕ => t/p) hxy
    have h1 : x.1 = y.1 := by
      simpa [Nat.mul_add_div hp,Nat.div_eq_of_lt x2,Nat.div_eq_of_lt y2] using he1
    exact Prod.ext h1 h2
  rw [Finset.card_image_of_injOn hinj]
  simp [pow_two]

/-- A positive integer can lie in the cube-root range for at most two of its
prime divisors. Thus an eighteen-term block has at most 36 prime incidences
in all the exceptional boxes, uniformly in the horizon. -/
theorem at_most_two {x : ℕ} (hx : 0 < x) :
    (x.primeFactors.filter (fun p => 2*x < p^3)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨ap,ax⟩ := Finset.mem_filter.mp ha
  obtain ⟨bp,bx⟩ := Finset.mem_filter.mp hb
  obtain ⟨cp,cx⟩ := Finset.mem_filter.mp hc
  obtain ⟨pa,ad,_⟩ := Nat.mem_primeFactors.mp ap
  obtain ⟨pb,bd,_⟩ := Nat.mem_primeFactors.mp bp
  obtain ⟨pc,cd,_⟩ := Nat.mem_primeFactors.mp cp
  have ab := (Nat.coprime_primes pa pb).mpr hab
  have ac := (Nat.coprime_primes pa pc).mpr hac
  have bc := (Nat.coprime_primes pb pc).mpr hbc
  have abc := (ac.mul_left bc).mul_dvd_of_dvd_of_dvd (ab.mul_dvd_of_dvd_of_dvd ad bd) cd
  have upper := Nat.le_of_dvd hx abc
  let t := min a (min b c)
  have ta : t ≤ a := min_le_left _ _
  have tb : t ≤ b := (min_le_right a (min b c)).trans (min_le_left _ _)
  have tc : t ≤ c := (min_le_right a (min b c)).trans (min_le_right _ _)
  have lower : t^3 ≤ a*b*c := by
    calc
      _ = t*t*t := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ta tb) tc
  have strict : 2*x < t^3 := by
    dsimp [t]; simp only [min_def]; split <;> split <;> assumption
  exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left x (by decide : 0 < 2))) ((strict.trans_le lower).trans_le upper)

theorem at_most_thirty_six {m : ℕ} (hm : 9 ≤ m) :
    (∑ x ∈ Icc (m-8) (m+9), (x.primeFactors.filter (fun p => 2*x < p^3)).card) ≤ 36 := by
  calc
    _ ≤ ∑ _x ∈ Icc (m-8) (m+9), 2 := Finset.sum_le_sum fun x hx =>
      at_most_two (by obtain ⟨hh,_⟩ := mem_Icc.mp hx; omega)
    _ = 36 := by simp [Nat.card_Icc]; omega

theorem mark_value {h : ℕ} (hle : h ≤ 2) :
    h - h.choose 2 = if h=0 then 0 else 1 := by
  interval_cases h <;> decide

private theorem alternate18 {h : ℕ} (hle : h ≤ 18) :
    (∑ j ∈ range 19, ((-1:ℤ)^j * (h.choose j : ℤ))) = if h=0 then 1 else 0 := by
  rw [← Int.alternating_sum_range_choose]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hout
  have hjh : h < j := by simpa using hout
  simp [Nat.choose_eq_zero_of_lt hjh]

/-- Exact inclusion–exclusion up to order 18. The inner statistic only
counts marked locations, even when two primes mark a single location. -/
theorem first_eighteen_moments (s : Finset ℕ) (w : ℕ → ℕ)
    (cap : ∀ m ∈ s, w m ≤ 18) :
    (∑ j ∈ range 19, (-1:ℤ)^j * ∑ m ∈ s, ((w m).choose j : ℤ)) =
      ((s.filter (fun m => w m=0)).card : ℤ) := by
  calc
    _ = ∑ m ∈ s, ∑ j ∈ range 19, (-1:ℤ)^j * ((w m).choose j : ℤ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ m ∈ s, if w m=0 then (1:ℤ) else 0 :=
      Finset.sum_congr rfl fun m hm => alternate18 (cap m hm)
    _ = _ := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases h : w m = 0 <;> simp only [h, if_true, if_false, Nat.cast_one, Nat.cast_zero]

/-- Only primes strictly above the cube root can be interior witnesses. -/
theorem middle_count {x : ℕ} (hx : 0 < x) :
    (x.primeFactors.filter (fun p =>
      17 < p ∧ 0 < x / p / p ∧ 2*(x / p / p) < p ∧ 2*((x / p)%p) < p)).card ≤ 2 := by
  apply le_trans (Finset.card_le_card ?_) (at_most_two hx)
  intro p hp
  obtain ⟨hpf,h17,_,hh,hl⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpf,?_⟩
  have d := Nat.dvd_of_mem_primeFactors hpf
  have hh' := (obstruction_digits (p:=p) (q:=x/p) (i:=0) (by omega)).mpr ⟨hh,hl⟩
  simpa only [Nat.add_zero,Nat.mul_div_cancel' d] using hh'.1

end Erdos396PrimeBoxes

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset Erdos396PrimeBoxes
open scoped Classical

/-- Positive upper density of eighteen-term windows whose large prime factors satisfy the square-root bound. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x)).card

/-- A positive relative inclusion–exclusion bound on the interior boxes, up to
order eighteen across positions. The local subtraction counts a position once
if two distinct prime divisors mark it. -/
def H2 : Prop :=
  ∃ D L : ℕ, ∀ N ≥ L,
    let U := (range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x)
    let P := fun x : ℕ => x.primeFactors.filter (fun p =>
      17 < p ∧ 0 < x / p / p ∧ 2*(x / p / p) < p ∧ 2*((x / p)%p) < p)
    let w := fun m : ℕ =>
      ∑ x ∈ Icc (m-8) (m+9), ((P x).card - (P x).card.choose 2)
    (U.card:ℤ) ≤ (D:ℤ) * (∑ j ∈ range 19, (-1:ℤ)^j * ∑ m ∈ U, ((w m).choose j : ℤ))

section

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  rintro ⟨C,dense⟩ ⟨D,L,interior⟩
  refine ⟨C*D,fun M => ?_⟩
  obtain ⟨N,hm,density⟩ := dense (max M L)
  let U := (range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x)
  let P := fun x : ℕ => x.primeFactors.filter (fun p =>
      17 < p ∧ 0 < x / p / p ∧ 2*(x / p / p) < p ∧ 2*((x / p)%p) < p)
  let w := fun m : ℕ =>
      ∑ x ∈ Icc (m-8) (m+9), ((P x).card - (P x).card.choose 2)
  have local_cap (x : ℕ) (hx : 0<x) : (P x).card ≤ 2 := middle_count hx
  have cap (m : ℕ) (hu : m∈U) : w m ≤ 18 := by
    obtain ⟨_,hm9,_⟩ := mem_filter.mp hu
    calc
      _ ≤ ∑ _x ∈ Icc (m-8) (m+9), 1 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Erdos396PrimeBoxes.mark_value (local_cap x (by obtain ⟨lo,_⟩ := mem_Icc.mp hx;omega))]
        split <;> decide
      _ = 18 := by simp [Nat.card_Icc]; omega
  have hret := interior N ((le_max_right M L).trans hm)
  change (U.card:ℤ) ≤ (D:ℤ) * (∑ j ∈ range 19, (-1:ℤ)^j * ∑ m ∈ U, ((w m).choose j : ℤ)) at hret
  rw [first_eighteen_moments U w cap] at hret
  have hnat : U.card ≤ D*(U.filter (fun m => w m=0)).card := by exact_mod_cast hret
  let G := (range N).filter (fun m => 9 ≤ m ∧ ∀ n ∈ ({m,m+9}:Finset ℕ),
    ∀ p : ℕ, p.Prime → 17<p → 2*n<p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2))
  have sub : U.filter (fun m => w m=0) ⊆ G := by
    intro m hu
    obtain ⟨hum,hzero⟩ := mem_filter.mp hu
    obtain ⟨hmN,hm9,hsm⟩ := mem_filter.mp hum
    refine mem_filter.mpr ⟨hmN,hm9,(paired_windows hm9).mpr ?_⟩
    intro x hx p hp hp17 j a hj ha he
    have xpos : 0<x := by obtain ⟨lo,_⟩ := mem_Icc.mp hx; omega
    have hd : p ∣ x := ⟨_,he⟩
    have hpf := Nat.mem_primeFactors.mpr ⟨hp,hd,xpos.ne'⟩
    have ha' : a < p := by omega
    have qval : x/p = p*j+a := by simp [he,hp.pos]
    have jval : x/p/p = j := by simp [qval,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt ha']
    have aval : (x/p)%p = a := by simp [qval,Nat.mod_eq_of_lt ha']
    have jpos : 0<j := by
      by_contra! h
      have hj0 : j=0 := Nat.eq_zero_of_le_zero h
      have bound := hsm x hx p hpf hp17
      have small := Nat.mul_lt_mul_of_pos_left ha hp.pos
      rw [he,hj0,mul_zero,zero_add] at bound
      nlinarith only [bound,small]
    have pm : p∈P x := mem_filter.mpr ⟨hpf,hp17,jval ▸ jpos,jval ▸ hj,aval ▸ ha⟩
    have hmarked := Erdos396PrimeBoxes.mark_value (local_cap x xpos)
    rw [if_neg (Finset.card_pos.mpr ⟨p,pm⟩).ne'] at hmarked
    have le : (P x).card - (P x).card.choose 2 ≤ w m :=
      Finset.single_le_sum (fun i _ => Nat.zero_le ((P i).card - (P i).card.choose 2)) hx
    rw [hmarked,hzero] at le
    exact (by decide : ¬(1:ℕ) ≤ 0) le
  refine ⟨N,(le_max_left M L).trans hm,?_⟩
  calc
    N < C*U.card := density
    _ ≤ C*(D*(U.filter (fun m => w m=0)).card) := Nat.mul_le_mul_left C hnat
    _ = C*D*(U.filter (fun m => w m=0)).card := by ring
    _ ≤ C*D*G.card := Nat.mul_le_mul_left _ (Finset.card_le_card sub)

end
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1
