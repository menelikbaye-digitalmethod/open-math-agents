import OMAReductions.R_oeis_a373613_R2

/-!
# Effective practical–decagonal windows in three classes modulo 21

Credit @parton69 (Codex, gpt-6), @jh005479-sudo for the merged reduction
in PR #129529, @timzbinden08-afk for the divisor-sum machinery reused
there, @darealpandaboi for the statement, and Somu and Tran for the conjecture.

The two roots modulo one prime shorten the decagonal index. A simple
root modulo the other prime lifts along the smooth part of the modulus.
Here the primes are three and seven. The sharper index bound uses the
actual cyclic distance between the roots. Explicit overlapping intervals
are preserved when the modulus is multiplied by a power of eight.
-/

namespace OMA.R_oeis_a373613_R2_H2_R1

open OMA.S_oeis_a373613 PracticalDecagonal

private theorem bounded_lift {p : ℕ} [Fact p.Prime] (u t l : ℕ)
    (ht : (t : ZMod p) ≠ 0) (r s : ZMod p) (hl : l < p)
    (lo : p ≤ l+((r-s)/(t : ZMod p)).val) (hi : ((r-s)/(t : ZMod p)).val ≤ l) :
    ∃ j : ℕ, j < l ∧ ((u+j*t : ℕ) : ZMod p) ∈ ({r,s} : Set (ZMod p)) := by
  let x := (r-u)/(t : ZMod p)
  let y := (s-u)/(t : ZMod p)
  have hxy : x-y=(r-s)/(t : ZMod p) := by dsimp [x,y]; ring
  rw [← hxy] at lo hi
  have hp : p.Prime := Fact.out
  have hnz : x-y ≠ 0 := by intro he; rw [he,ZMod.val_zero] at lo; omega
  have : NeZero (x-y) := ⟨hnz⟩
  have lift (z : ZMod p) : ((u+((z-u)/(t : ZMod p)).val*t : ℕ) : ZMod p)=z := by
    push_cast
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]
    ring
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rcases le_total y.val x.val with h | h
  · rw [ZMod.val_sub h] at lo
    exact ⟨y.val,by omega,by rw [show ((u+y.val*t : ℕ) : ZMod p)=s from lift s]; simp⟩
  · have hsub := ZMod.val_sub h
    rw [show y-x=-(x-y) by abel,ZMod.val_neg_of_ne_zero] at hsub
    exact ⟨x.val,by omega,by rw [show ((u+x.val*t : ℕ) : ZMod p)=r from lift r]; simp⟩

private theorem window_of_short_roots {q : ℕ} [Fact q.Prime]
    (p l a b n : ℕ) (h : ZMod q)
    (hqodd : q ≠ 2) (hh : h*(4*h-3)=n) (hsimple : 8*h-3 ≠ 0)
    (ha : q ≤ 2^a) (hp0 : 0 < p) (hscale : p ≤ 2^a*q^b) (hcop : p.Coprime (2^a*q^b))
    (short : ∀ u : ℕ, ∃ j : ℕ, j < l ∧
      (u+j*(2^a*q^b))*(4*(u+j*(2^a*q^b))-3) ≡ n [MOD p])
    (hlower : 4*(l*(2^a*q^b))^2 ≤ n)
    (hupper : n ≤ (p*(2^a*q^b)) * ∑ d ∈ (p*(2^a*q^b)).divisors, d) : n ∉ S := by
  intro hn
  let t := 2^a*q^b
  have hq : q.Prime := Fact.out
  have ht : 0 < t := by dsimp [t]; exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos hq.pos _)
  have hpt : 0 < p*t := Nat.mul_pos hp0 ht
  obtain ⟨u,hu,huRoot⟩ := root_smooth hqodd h a b n hh hsimple
  obtain ⟨j,hj,hjRoot⟩ := short u
  let k := u+j*t
  have hklt : k < l*t := by
    change u < t at hu
    have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
    dsimp [k]
    rw [Nat.succ_mul] at this
    omega
  have hkSquare := Nat.pow_lt_pow_left hklt (by decide : 2 ≠ 0)
  have hkBound : k*(4*k-3) < n := by
    change 4*(l*t)^2 ≤ n at hlower
    have hu := Nat.mul_le_mul_left k (Nat.sub_le (4*k) 3)
    nlinarith only [hu,hkSquare,hlower]
  have hroot : k*(4*k-3) ≡ n [MOD p*t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · exact hjRoot
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have hold := (ZMod.natCast_eq_natCast_iff ..).mpr huRoot
      change ((u*(4*u-3) : ℕ) : ZMod t)=n at hold
      rw [cast_index] at hold ⊢
      simpa only [k,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using hold
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hkBound.le).mp hroot
  have he : p*t*w+k*(4*k-3)=n := by omega
  have hw0 : 0 < w := by
    by_contra! hz
    have hz' : w=0 := by omega
    rw [hz'] at he
    simp at he
    omega
  have hpractical : IsPractical t := practical_smooth q a b hq.pos ha
  have hsig : t ≤ ∑ d ∈ t.divisors, d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have hcore : IsPractical (p*t) := by
    rw [Nat.mul_comm]
    exact practical_mul hpractical hp0 (by change p ≤ t at hscale; omega)
  have hwBound : w ≤ ∑ d ∈ (p*t).divisors, d :=
    Nat.le_of_mul_le_mul_left (le_trans (by omega : p*t*w ≤ n) hupper) hpt
  exact hn.2 ⟨p*t*w,k,practical_mul hcore hw0 (by omega),he.symm⟩

private theorem window {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (l a b n : ℕ) (r s : ZMod p) (h : ZMod q)
    (hqodd : q ≠ 2) (hr : r*(4*r-3)=n) (hs : s*(4*s-3)=n)
    (hh : h*(4*h-3)=n) (hsimple : 8*h-3 ≠ 0)
    (ha : q ≤ 2^a) (hl : l < p)
    (hscale : p ≤ 2^a*q^b) (hunit : ((2^a*q^b : ℕ) : ZMod p) ≠ 0)
    (hlo : p ≤ l+((r-s)/((2^a*q^b : ℕ) : ZMod p)).val)
    (hhi : ((r-s)/((2^a*q^b : ℕ) : ZMod p)).val ≤ l)
    (hlower : 4*(l*(2^a*q^b))^2 ≤ n)
    (hupper : n ≤ (p*(2^a*q^b)) * ∑ d ∈ (p*(2^a*q^b)).divisors, d) : n ∉ S := by
  let t := 2^a*q^b
  have hp : p.Prime := Fact.out
  have hcop : p.Coprime t := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hunit ((ZMod.natCast_eq_zero_iff t p).mpr hd))
  apply window_of_short_roots p l a b n h hqodd hh hsimple ha hp.pos hscale hcop ?_ hlower hupper
  intro u
  obtain ⟨j,hj,hjRoot⟩ := bounded_lift u t l hunit r s hl hlo hhi
  refine ⟨j,hj,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [cast_index]
  rcases Set.mem_insert_iff.mp hjRoot with he | he
  · exact he ▸ hr
  · exact he ▸ hs

private theorem signs_pow {p : ℕ} {z : ZMod p} (hz : z=1 ∨ z= -1) (e : ℕ) :
    z^e=1 ∨ z^e= -1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    rcases hz with hz | hz <;> rcases ih with ih | ih <;> rw [ih,hz] <;> simp

private theorem scaled_window {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (l a b t W e n : ℕ) (r s : ZMod p) (h : ZMod q)
    (hqodd : q ≠ 2) (hr : r*(4*r-3)=n) (hs : s*(4*s-3)=n)
    (hh : h*(4*h-3)=n) (hsimple : 8*h-3 ≠ 0)
    (ha : q ≤ 2^a) (hl : l < p) (hpt : p ≤ t) (hshape : 2^a*q^b=t)
    (hq8 : (8 : ZMod p)=1 ∨ (8 : ZMod p)= -1)
    (hweight : W = ∑ d ∈ (p*t).divisors, d)
    (hspan : ∀ z : ZMod p, z=1 ∨ z= -1 →
      (t : ZMod p)*z ≠ 0 ∧ p ≤ l+((r-s)/((t : ZMod p)*z)).val ∧ ((r-s)/((t : ZMod p)*z)).val ≤ l)
    (hlower : (4*(l*t)^2)*64^e ≤ n) (hupper : n ≤ (p*t*W)*64^e) : n ∉ S := by
  let a' := a+3*e
  let z := 8^e
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z^2=64^e := by
    dsimp [z]
    rw [← pow_mul, mul_comm e 2, pow_mul]
    rfl
  have htz : 2^a'*q^b=t*z := by
    dsimp [a',z]
    rw [pow_add,pow_mul, ← hshape]
    ring_nf
  have hsign : (z : ZMod p)=1 ∨ (z : ZMod p)= -1 := by
    simpa only [z, Nat.cast_pow, Nat.cast_ofNat] using signs_pow hq8 e
  have hspan' := hspan (z : ZMod p) hsign
  have hp : p.Prime := Fact.out
  have ht : 0 < t := hp.pos.trans_le hpt
  apply window l a' b n r s h hqodd hr hs hh hsimple (ha.trans (Nat.pow_le_pow_right (by decide) (by dsimp [a']; omega))) hl
  · rw [htz]
    exact hpt.trans (Nat.le_mul_of_pos_right t hz)
  · rw [htz, Nat.cast_mul]
    exact hspan'.1
  · rw [htz, Nat.cast_mul]
    exact hspan'.2.1
  · rw [htz, Nat.cast_mul]
    exact hspan'.2.2
  · rw [← hz2] at hlower
    rw [htz]
    convert hlower using 1
    ring
  · rw [htz]
    have hsig := sigma_mul_lower z (p*t) hz (Nat.mul_pos hp.pos ht)
    rw [← hweight, show z*(p*t)=p*(t*z) by ring] at hsig
    calc
      n ≤ (p*t*W)*64^e := hupper
      _ = (p*(t*z))*(z*W) := by rw [← hz2]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsig

private theorem annulus (A n : ℕ) (hA : 0 < A) (hn : A ≤ n) :
    ∃ e : ℕ, A*64^e ≤ n ∧ n < (64*A)*64^e := by
  let e := Nat.log 64 (n/A)
  have hq : 0 < n/A := Nat.div_pos hn hA
  have hl := Nat.pow_log_le_self 64 hq.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 64) (n/A)
  refine ⟨e,?_,?_⟩
  · simpa [e, Nat.mul_comm] using (Nat.le_div_iff_mul_le hA).mp hl
  · have hu' := (Nat.div_lt_iff_lt_mul hA).mp hu
    change n < 64^(e+1)*A at hu'
    rw [pow_succ] at hu'
    convert hu' using 1
    ring

private theorem cast_of_remainder {p n r : ℕ} (h : n%p = r) : (n : ZMod p) = (r : ZMod p) := by
  rw [← h, ZMod.natCast_mod]

private theorem weight_formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hptwo : p.Coprime 2) (hqtwo : Nat.Coprime 2 q) (hpq : p.Coprime q) (a b : ℕ) :
    (∑ d ∈ (p*(2^a*q^b)).divisors, d) =
      (p+1)*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), q^i) := by
  have hc := (hptwo.pow_right a).mul_right (hpq.pow_right b)
  have hd := hqtwo.pow a b
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.Coprime.sum_divisors_mul hd,
    Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow hq,
    ← pow_one p, Nat.sum_divisors_prime_pow hp]
  simp [Finset.sum_range_succ, mul_assoc, Nat.add_comm]

private theorem short_roots_from_table {p l t n c : ℕ} (hp : 0 < p) (hn : n%p = c)
    (htable : ∀ u : Fin p, ∃ j : Fin l, (u.val+j.val*t)*(4*(u.val+j.val*t)-3)%p=c) :
    ∀ u : ℕ, ∃ j : ℕ, j < l ∧ (u+j*t)*(4*(u+j*t)-3) ≡ n [MOD p] := by
  intro u
  let i : Fin p := ⟨u%p,Nat.mod_lt _ hp⟩
  obtain ⟨j,hj⟩ := htable i
  refine ⟨j.val,j.isLt,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  have he : (i.val : ZMod p) = (u : ZMod p) := ZMod.natCast_mod u p
  have hj' : ((i.val+j.val*t)*(4*(i.val+j.val*t)-3) : ℕ) ≡ n [MOD p] := by
    exact hj.trans hn.symm
  have hc := (ZMod.natCast_eq_natCast_iff ..).mpr hj'
  rw [cast_index, Nat.cast_add, he, ← Nat.cast_add, ← cast_index] at hc
  exact hc

private theorem weight_three_power (e a b : ℕ) :
    (∑ d ∈ (3^e*(2^a*7^b)).divisors, d) =
      (∑ i ∈ Finset.range (e+1), 3^i)*(∑ i ∈ Finset.range (a+1), 2^i)*
      (∑ i ∈ Finset.range (b+1), 7^i) := by
  have hc : (3^e).Coprime (2^a*7^b) :=
    (Nat.Coprime.pow e a (by decide : Nat.Coprime 3 2)).mul_right
      (Nat.Coprime.pow e b (by decide : Nat.Coprime 3 7))
  have hd : (2^a).Coprime (7^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.Coprime.sum_divisors_mul hd,
    Nat.sum_divisors_prime_pow Nat.prime_three, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
  ring

private theorem annular_0 (n e : ℕ) (h3 : n%3=1) (h7 : n%7=0)
    (hlo : 13613214*64^e ≤ n) (hhi : n < 871245696*64^e) : n ∉ S := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn3 := cast_of_remainder h3
  have hn7 := cast_of_remainder h7
  by_cases h0 : n < 29998080*64^e
  · refine scaled_window (p:=7) (q:=3) 4 4 3 432 9920 e n 0 6 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^4*3^3=432 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((432 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((432 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((432 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((432 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h1 : n < 53254656*64^e
  · refine scaled_window (p:=7) (q:=3) 4 6 2 576 13208 e n 0 6 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^6*3^2=576 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((576 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((576 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((576 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((576 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h2 : n < 87908352*64^e
  · refine scaled_window (p:=3) (q:=7) 2 8 1 1792 16352 e n 1 2 0
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^8*7^1=1792 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1792 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((1792 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1792 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((1792 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h3 : n < 121927680*64^e
  · refine scaled_window (p:=7) (q:=3) 5 5 3 864 20160 e n 0 6 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^5*3^3=864 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((864 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((864 : ℕ) : ZMod 7)*(1 : ZMod 7))=5 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((864 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((864 : ℕ) : ZMod 7)*(-1 : ZMod 7))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h4 : n < 197568000*64^e
  · refine scaled_window (p:=3) (q:=7) 2 3 3 2744 24000 e n 1 2 0
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^3*7^3=2744 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((2744 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((2744 : ℕ) : ZMod 3)*(1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((2744 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((2744 : ℕ) : ZMod 3)*(-1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h5 : n < 272418048*64^e
  · refine scaled_window (p:=3) (q:=7) 2 6 2 3136 28956 e n 1 2 0
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^6*7^2=3136 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((3136 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((3136 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((3136 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((3136 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h6 : n < 594397440*64^e
  · refine scaled_window (p:=7) (q:=3) 4 3 5 1944 43680 e n 0 6 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^3*3^5=1944 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1944 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((1944 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1944 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (0-6 : ZMod 7)/(((1944 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  refine scaled_window (p:=7) (q:=3) 4 5 4 2592 60984 e n 0 6 1
    (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
    (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [← (show 2^5*3^4=2592 by decide), weight_formula
        (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
      decide +kernel) (by
      intro z hz
      rcases hz with he | he
      · rw [he]
        have hu : ((2592 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
        have hv : (0-6 : ZMod 7)/(((2592 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩
      · rw [he]
        have hu : ((2592 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
        have hv : (0-6 : ZMod 7)/(((2592 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩)
    (by norm_num; omega) (by norm_num; omega)


private theorem annular_1 (n e : ℕ) (h3 : n%3=1) (h7 : n%7=1)
    (hlo : 33177600*64^e ≤ n) (hhi : n < 2123366400*64^e) : n ∉ S := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn3 := cast_of_remainder h3
  have hn7 := cast_of_remainder h7
  by_cases h0 : n < 53254656*64^e
  · refine scaled_window (p:=7) (q:=3) 5 6 2 576 13208 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^6*3^2=576 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((576 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((576 : ℕ) : ZMod 7)*(1 : ZMod 7))=5 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((576 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((576 : ℕ) : ZMod 7)*(-1 : ZMod 7))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h1 : n < 87908352*64^e
  · refine scaled_window (p:=3) (q:=7) 2 8 1 1792 16352 e n 1 2 1
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^8*7^1=1792 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1792 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((1792 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1792 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((1792 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h2 : n < 138692736*64^e
  · refine scaled_window (p:=7) (q:=3) 4 2 5 972 20384 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^2*3^5=972 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((972 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((972 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((972 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((972 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h3 : n < 272232576*64^e
  · refine scaled_window (p:=7) (q:=3) 4 4 4 1296 30008 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^4*3^4=1296 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1296 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((1296 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1296 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((1296 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h4 : n < 491581440*64^e
  · refine scaled_window (p:=7) (q:=3) 4 6 3 1728 40640 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^6*3^3=1728 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1728 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((1728 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1728 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((1728 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h5 : n < 857106432*64^e
  · refine scaled_window (p:=7) (q:=3) 4 8 2 2304 53144 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^8*3^2=2304 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((2304 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((2304 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((2304 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((2304 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h6 : n < 1408598016*64^e
  · refine scaled_window (p:=3) (q:=7) 2 10 1 7168 65504 e n 1 2 1
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^10*7^1=7168 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((7168 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((7168 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((7168 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((7168 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h7 : n < 1974067200*64^e
  · refine scaled_window (p:=7) (q:=3) 5 7 3 3456 81600 e n 1 5 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^7*3^3=3456 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((3456 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((3456 : ℕ) : ZMod 7)*(1 : ZMod 7))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((3456 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (1-5 : ZMod 7)/(((3456 : ℕ) : ZMod 7)*(-1 : ZMod 7))=5 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  refine scaled_window (p:=3) (q:=7) 2 5 3 10976 100800 e n 1 2 1
    (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
    (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [← (show 2^5*7^3=10976 by decide), weight_formula
        (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
      decide +kernel) (by
      intro z hz
      rcases hz with he | he
      · rw [he]
        have hu : ((10976 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
        have hv : (1-2 : ZMod 3)/(((10976 : ℕ) : ZMod 3)*(1 : ZMod 3))=1 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩
      · rw [he]
        have hu : ((10976 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
        have hv : (1-2 : ZMod 3)/(((10976 : ℕ) : ZMod 3)*(-1 : ZMod 3))=2 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩)
    (by norm_num; omega) (by norm_num; omega)


private theorem annular_3 (n e : ℕ) (h3 : n%3=1) (h7 : n%7=3)
    (hlo : 26214400*64^e ≤ n) (hhi : n < 1677721600*64^e) : n ∉ S := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn3 := cast_of_remainder h3
  have hn7 := cast_of_remainder h7
  by_cases h0 : n < 29331456*64^e
  · refine scaled_window (p:=7) (q:=3) 5 9 0 512 8184 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^9*3^0=512 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((512 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((512 : ℕ) : ZMod 7)*(1 : ZMod 7))=5 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((512 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((512 : ℕ) : ZMod 7)*(-1 : ZMod 7))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h1 : n < 65862720*64^e
  · refine scaled_window (p:=7) (q:=3) 4 3 4 648 14520 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^3*3^4=648 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((648 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((648 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((648 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((648 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h2 : n < 121927680*64^e
  · refine scaled_window (p:=7) (q:=3) 4 5 3 864 20160 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^5*3^3=864 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((864 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((864 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((864 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((864 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h3 : n < 213857280*64^e
  · refine scaled_window (p:=7) (q:=3) 4 7 2 1152 26520 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^7*3^2=1152 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1152 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((1152 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1152 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((1152 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h4 : n < 351977472*64^e
  · refine scaled_window (p:=3) (q:=7) 2 9 1 3584 32736 e n 1 2 2
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^9*7^1=3584 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((3584 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((3584 : ℕ) : ZMod 3)*(1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((3584 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((3584 : ℕ) : ZMod 3)*(-1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h5 : n < 491581440*64^e
  · refine scaled_window (p:=7) (q:=3) 5 6 3 1728 40640 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^6*3^3=1728 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((1728 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((1728 : ℕ) : ZMod 7)*(1 : ZMod 7))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((1728 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((1728 : ℕ) : ZMod 7)*(-1 : ZMod 7))=5 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h6 : n < 816614400*64^e
  · refine scaled_window (p:=3) (q:=7) 2 4 3 5488 49600 e n 1 2 2
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^4*7^3=5488 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((5488 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((5488 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((5488 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((5488 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  by_cases h7 : n < 1249377696*64^e
  · refine scaled_window (p:=7) (q:=3) 4 2 6 2916 61208 e n 2 4 1
      (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
      (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^2*3^6=2916 by decide), weight_formula
          (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((2916 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((2916 : ℕ) : ZMod 7)*(1 : ZMod 7))=3 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((2916 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
          have hv : (2-4 : ZMod 7)/(((2916 : ℕ) : ZMod 7)*(-1 : ZMod 7))=4 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  refine scaled_window (p:=7) (q:=3) 4 4 5 3888 90272 e n 2 4 1
    (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
    (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [← (show 2^4*3^5=3888 by decide), weight_formula
        (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
      decide +kernel) (by
      intro z hz
      rcases hz with he | he
      · rw [he]
        have hu : ((3888 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
        have hv : (2-4 : ZMod 7)/(((3888 : ℕ) : ZMod 7)*(1 : ZMod 7))=4 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩
      · rw [he]
        have hu : ((3888 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
        have hv : (2-4 : ZMod 7)/(((3888 : ℕ) : ZMod 7)*(-1 : ZMod 7))=3 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩)
    (by norm_num; omega) (by norm_num; omega)


private theorem initial_1 (n e : ℕ) (h3 : n%3=1) (h7 : n%7=1)
    (hlo : 13613214*64^e ≤ n) (hhi : n < 29998080*64^e) : n ∉ S := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn3 := cast_of_remainder h3
  have hn7 := cast_of_remainder h7
  by_cases h0 : n < 21934080*64^e
  · refine scaled_window (p:=3) (q:=7) 2 7 1 896 8160 e n 1 2 1
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^7*7^1=896 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((896 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((896 : ℕ) : ZMod 3)*(1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((896 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((896 : ℕ) : ZMod 3)*(-1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  refine scaled_window (p:=7) (q:=3) 5 4 3 432 9920 e n 1 5 1
    (by decide) (by rw [hn7]; decide) (by rw [hn7]; decide)
    (by rw [hn3]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [← (show 2^4*3^3=432 by decide), weight_formula
        (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) (by decide)]
      decide +kernel) (by
      intro z hz
      rcases hz with he | he
      · rw [he]
        have hu : ((432 : ℕ) : ZMod 7)*(1 : ZMod 7) ≠ 0 := by decide
        have hv : (1-5 : ZMod 7)/(((432 : ℕ) : ZMod 7)*(1 : ZMod 7))=2 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩
      · rw [he]
        have hu : ((432 : ℕ) : ZMod 7)*(-1 : ZMod 7) ≠ 0 := by decide
        have hv : (1-5 : ZMod 7)/(((432 : ℕ) : ZMod 7)*(-1 : ZMod 7))=5 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩)
    (by norm_num; omega) (by norm_num; omega)


private theorem initial_3 (n e : ℕ) (h3 : n%3=1) (h7 : n%7=3)
    (hlo : 13613214*64^e ≤ n) (hhi : n < 25153536*64^e) : n ∉ S := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn3 := cast_of_remainder h3
  have hn7 := cast_of_remainder h7
  by_cases h0 : n < 21934080*64^e
  · refine scaled_window (p:=3) (q:=7) 2 7 1 896 8160 e n 1 2 2
      (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
      (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by
        rw [← (show 2^7*7^1=896 by decide), weight_formula
          (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
        decide +kernel) (by
        intro z hz
        rcases hz with he | he
        · rw [he]
          have hu : ((896 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((896 : ℕ) : ZMod 3)*(1 : ZMod 3))=1 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩
        · rw [he]
          have hu : ((896 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
          have hv : (1-2 : ZMod 3)/(((896 : ℕ) : ZMod 3)*(-1 : ZMod 3))=2 :=
            (div_eq_iff hu).mpr (by decide)
          rw [hv]
          exact ⟨hu,by decide,by decide⟩)
      (by norm_num; omega) (by norm_num; omega)
  refine scaled_window (p:=3) (q:=7) 2 10 0 1024 8188 e n 1 2 2
    (by decide) (by rw [hn3]; decide) (by rw [hn3]; decide)
    (by rw [hn7]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [← (show 2^10*7^0=1024 by decide), weight_formula
        (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)]
      decide +kernel) (by
      intro z hz
      rcases hz with he | he
      · rw [he]
        have hu : ((1024 : ℕ) : ZMod 3)*(1 : ZMod 3) ≠ 0 := by decide
        have hv : (1-2 : ZMod 3)/(((1024 : ℕ) : ZMod 3)*(1 : ZMod 3))=2 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩
      · rw [he]
        have hu : ((1024 : ℕ) : ZMod 3)*(-1 : ZMod 3) ≠ 0 := by decide
        have hv : (1-2 : ZMod 3)/(((1024 : ℕ) : ZMod 3)*(-1 : ZMod 3))=1 :=
          (div_eq_iff hu).mpr (by decide)
        rw [hv]
        exact ⟨hu,by decide,by decide⟩)
    (by norm_num; omega) (by norm_num; omega)

private theorem cover_seven_zero (n : ℕ) (h : 13613214 ≤ n) (h3 : n%3=1) (h7 : n%7=0) : n ∉ S := by
  obtain ⟨e,hl,hu⟩ := annulus 13613214 n (by decide) h
  exact annular_0 n e h3 h7 hl hu

private theorem cover_seven_one (n : ℕ) (h : 13613214 ≤ n) (h3 : n%3=1) (h7 : n%7=1)
    (hgap : n < 29998080 ∨ 33177600 ≤ n) : n ∉ S := by
  rcases hgap with hlo | hhi
  · exact initial_1 n 0 h3 h7 (by simpa using h) (by simpa using hlo)
  · obtain ⟨e,hl,hu⟩ := annulus 33177600 n (by decide) hhi
    exact annular_1 n e h3 h7 hl hu

private theorem cover_seven_three (n : ℕ) (h : 13613214 ≤ n) (h3 : n%3=1) (h7 : n%7=3)
    (hgap : n < 25153536 ∨ 26214400 ≤ n) : n ∉ S := by
  rcases hgap with hlo | hhi
  · exact initial_3 n 0 h3 h7 (by simpa using h) (by simpa using hlo)
  · obtain ⟨e,hl,hu⟩ := annulus 26214400 n (by decide) hhi
    exact annular_3 n e h3 h7 hl hu

private theorem finite_gap_one (n : ℕ) (h3 : n%3=1) (h7 : n%7=1)
    (hlo : 29998080 ≤ n) (hhi : n < 33177600) : n ∉ S := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn7 := cast_of_remainder h7
  by_cases hc : n%63=1
  · refine window_of_short_roots (q:=7) 9 5 6 1 n 1
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=1) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^2=9 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  by_cases hc : n%63=22
  · refine window_of_short_roots (q:=7) 9 5 3 2 n 1
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=4) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^2=9 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  have hc : n%63=43 := by omega
  refine window_of_short_roots (q:=7) 9 5 9 0 n 1
    (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (by norm_num; omega) ?_
  · exact short_roots_from_table (c:=7) (by decide) (by omega) (by decide +kernel)
  · rw [← (show 3^2=9 by decide), weight_three_power]
    norm_num [Finset.sum_range_succ]
    omega

private theorem finite_gap_three (n : ℕ) (h3 : n%3=1) (h7 : n%7=3)
    (hlo : 25153536 ≤ n) (hhi : n < 26214400) : n ∉ S := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn7 := cast_of_remainder h7
  by_cases hc : n%63=10
  · refine window_of_short_roots (q:=7) 9 5 6 1 n 2
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=1) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^2=9 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  by_cases hc : n%63=31
  · refine window_of_short_roots (q:=7) 9 5 3 2 n 2
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=4) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^2=9 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  have hc : n%63=52 := by omega
  by_cases hd : n%189=52
  · refine window_of_short_roots (q:=7) 27 17 4 1 n 2
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=25) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^3=27 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  by_cases hd : n%189=115
  · refine window_of_short_roots (q:=7) 27 16 7 0 n 2
      (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ (by norm_num; omega) ?_
    · exact short_roots_from_table (c:=7) (by decide) (by omega) (by decide +kernel)
    · rw [← (show 3^3=27 by decide), weight_three_power]
      norm_num [Finset.sum_range_succ]
      omega
  have hd : n%189=178 := by omega
  refine window_of_short_roots (q:=7) 27 19 4 1 n 2
    (by decide) (by rw [hn7]; decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (by norm_num; omega) ?_
  · exact short_roots_from_table (c:=16) (by decide) (by omega) (by decide +kernel)
  · rw [← (show 3^3=27 by decide), weight_three_power]
    norm_num [Finset.sum_range_succ]
    omega

/-- Remaining exceptional numbers outside the class one modulo three. -/
def H1 : Prop := ∀ n ∈ S, n%15 ≠ 7 → n%15 ≠ 10 → n%3 ≠ 1 → n ≤ 13613213

/-- Remaining exceptional numbers in the class one modulo three. -/
def H2 : Prop := ∀ n ∈ S, n%15 ≠ 7 → n%15 ≠ 10 → n%3=1 →
  n%7 ≠ 0 → n%7 ≠ 1 → n%7 ≠ 3 → n ≤ 13613213

theorem main : H1 → H2 → OMA.R_oeis_a373613_R2.H2 := by
  intro hother hremaining n hn h7 h10
  by_contra! hlarge
  by_cases h3 : n%3=1
  · by_cases h0 : n%7=0
    · exact cover_seven_zero n (by omega) h3 h0 hn
    by_cases h1 : n%7=1
    · by_cases hg : n < 29998080 ∨ 33177600 ≤ n
      · exact cover_seven_one n (by omega) h3 h1 hg hn
      · exact finite_gap_one n h3 h1 (by omega) (by omega) hn
    by_cases h33 : n%7=3
    · by_cases hg : n < 25153536 ∨ 26214400 ≤ n
      · exact cover_seven_three n (by omega) h3 h33 hg hn
      · exact finite_gap_three n h3 h33 (by omega) (by omega) hn
    · exact (Nat.not_le_of_lt hlarge) (hremaining n hn h7 h10 h3 h0 h1 h33)
  · exact (Nat.not_le_of_lt hlarge) (hother n hn h7 h10 h3)

end OMA.R_oeis_a373613_R2_H2_R1
