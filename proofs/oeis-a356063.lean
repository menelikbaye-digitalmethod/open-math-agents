import OMAStatements.S_oeis_a356063

/-!
For each Lucas number, take its contribution to the running least common multiple.
The product of the contributions indexed by any chosen divisors divides the integer
containing them. The Lucas divisibility law and a Binet--Möbius estimate show that
sorting these contributions by size produces nested divisibility-closed sets.
This determines the smallest integer with each prescribed number of Lucas divisors.
-/

namespace OMA.A356063
open Finset

/-- The multiplicative contribution of a term to the running least common multiple. -/
def newFactor (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  f i / (f i).gcd ((range i).lcm f)

theorem newFactor_mul_gcd (f : ℕ → ℕ) (i : ℕ) :
    newFactor f i * (f i).gcd ((range i).lcm f) = f i :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem newFactor_pos {f : ℕ → ℕ} {i : ℕ} (hi : 0 < f i) : 0 < newFactor f i := by
  have h := newFactor_mul_gcd f i
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h
  omega

private theorem lcm_split (x y : ℕ) : x.lcm y = (x / x.gcd y) * y := by
  rw [Nat.lcm_comm, Nat.lcm_eq_mul_div, Nat.gcd_comm y x,
      Nat.mul_div_assoc y (Nat.gcd_dvd_left x y), Nat.mul_comm y]

theorem prod_range_newFactor (f : ℕ → ℕ) (n : ℕ) :
    ∏ i ∈ range n, newFactor f i = (range n).lcm f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.range_add_one, Finset.lcm_insert]
    change _ = (f n).lcm _
    rw [lcm_split, Nat.mul_comm]
    rfl

/-- Omitting earlier terms can only enlarge the incremental factor at a selected index. -/
theorem prod_newFactor_dvd_lcm (f : ℕ → ℕ) (I : Finset ℕ) :
    (∏ i ∈ I, newFactor f i) ∣ I.lcm f := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert i I earlier ih =>
    have fresh : i ∉ I := fun h => (earlier i h).false
    have sub : I.lcm f ∣ (range i).lcm f :=
      Finset.lcm_dvd fun j hj => Finset.dvd_lcm (Finset.mem_range.mpr (earlier j hj))
    have gcd_dvd : (f i).gcd (I.lcm f) ∣ (f i).gcd ((range i).lcm f) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans sub)
    rw [Finset.prod_insert fresh, Finset.lcm_insert]
    change _ ∣ (f i).lcm (I.lcm f)
    rw [lcm_split]
    exact Nat.mul_dvd_mul (Nat.div_dvd_div_left (Nat.gcd_dvd_left ..) gcd_dvd) ih

theorem prod_newFactor_dvd {f : ℕ → ℕ} (I : Finset ℕ) {m : ℕ}
    (hm : ∀ i ∈ I, f i ∣ m) : (∏ i ∈ I, newFactor f i) ∣ m :=
  (prod_newFactor_dvd_lcm f I).trans (Finset.lcm_dvd hm)

private theorem gcd_lcm_dvd {x b c m : ℕ}
    (hb : x.gcd b ∣ m) (hc : x.gcd c ∣ m) : x.gcd (b.lcm c) ∣ m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using Nat.lcm_dvd (by simpa using hb : b ∣ m) (by simpa using hc : c ∣ m)
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using hb
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using hc
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  have hl : b.lcm c ≠ 0 := Nat.lcm_ne_zero hb0 hc0
  have gb : x.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)).ne'
  have gc : x.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)).ne'
  have gl : x.gcd (b.lcm c) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)).ne'
  apply (Nat.factorization_le_iff_dvd gl hm).mp
  have bb := (Nat.factorization_le_iff_dvd gb hm).mpr hb
  have cc := (Nat.factorization_le_iff_dvd gc hm).mpr hc
  rw [Nat.factorization_gcd hx hb0] at bb
  rw [Nat.factorization_gcd hx hc0] at cc
  rw [Nat.factorization_gcd hx hl, Nat.factorization_lcm hb0 hc0]
  intro p
  have hb' := bb p
  have hc' := cc p
  change min _ _ ≤ m.factorization p at hb' hc'
  change min _ (max _ _) ≤ m.factorization p
  omega

private theorem gcd_finset_lcm_dvd (f : ℕ → ℕ) (I : Finset ℕ) (x m : ℕ)
    (h : ∀ i ∈ I, x.gcd (f i) ∣ m) : x.gcd (I.lcm f) ∣ m := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I _ ih =>
    rw [Finset.lcm_insert]
    exact gcd_lcm_dvd (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod_newFactor_eq_lcm (f : ℕ → ℕ) (I : Finset ℕ)
    (closed : ∀ i ∈ I, ∀ j < i, (f i).gcd (f j) ∣ (I.filter (· < i)).lcm f) :
    (∏ i ∈ I, newFactor f i) = I.lcm f := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert i I earlier ih =>
    have fresh : i ∉ I := fun h => (earlier i h).false
    have filter_max : (insert i I).filter (· < i) = I := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hj,h⟩
        · exact (lt_irrefl _ h).elim
        · exact hj
      · exact fun hj => ⟨Or.inr hj, earlier j hj⟩
    have before : I.lcm f ∣ (range i).lcm f :=
      Finset.lcm_dvd fun j hj => Finset.dvd_lcm (Finset.mem_range.mpr (earlier j hj))
    have full : (f i).gcd ((range i).lcm f) ∣ I.lcm f := by
      apply gcd_finset_lcm_dvd
      intro j hj
      simpa only [filter_max] using closed i (mem_insert_self ..) j (mem_range.mp hj)
    have geq : (f i).gcd ((range i).lcm f) = (f i).gcd (I.lcm f) :=
      Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..) full)
        (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans before))
    have subset_closed : ∀ j ∈ I, ∀ k < j, (f j).gcd (f k) ∣ (I.filter (· < j)).lcm f := by
      intro j hj k hk
      simpa [Finset.filter_insert, not_lt.mpr (earlier j hj).le] using
        closed j (mem_insert_of_mem hj) k hk
    rw [Finset.prod_insert fresh, ih subset_closed, Finset.lcm_insert]
    change (f i / _)*_ = (f i).lcm _
    rw [geq,lcm_split]

end OMA.A356063

namespace OMA.A356063

open OMA.S_oeis_a356063
open scoped goldenRatio

theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas]
  | more n ih₀ ih₁ =>
    change ((lucas n + lucas (n+1) : ℕ):ℝ) = _
    push_cast
    rw [ih₀, ih₁, pow_add φ n 2, pow_add ψ n 2, Real.goldenRatio_sq, Real.goldenConj_sq,
      pow_succ, pow_succ]
    ring

theorem lucas_product (n r : ℕ) :
    (lucas (n+r):ℤ)*lucas r = lucas (n+r+r) + (-1:ℤ)^r*lucas n := by
  have e : (lucas (n+r):ℝ)*lucas r = lucas (n+r+r) + (-1:ℝ)^r*lucas n := by
    rw [lucas_binet, lucas_binet, lucas_binet, lucas_binet, ← Real.goldenRatio_mul_goldenConj,
      mul_pow]
    simp only [pow_add]
    ring
  exact_mod_cast e

private theorem fold_dvd {m n r : ℕ} (h : m ∣ lucas (n+r) ∨ m ∣ lucas r) :
    m ∣ lucas (n+r+r) ↔ m ∣ lucas n := by
  have he : (lucas (n+r):ZMod m)*lucas r =
      lucas (n+r+r) + (-1:ZMod m)^r*lucas n := by
    simpa only [map_mul, map_add, map_pow, map_neg, map_one, map_natCast] using
      congrArg (Int.castRingHom (ZMod m)) (lucas_product n r)
  have hz : (lucas (n+r):ZMod m)*lucas r = 0 := by
    rcases h with h|h
    · rw [(ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul]
    · rw [(ZMod.natCast_eq_zero_iff ..).mpr h, mul_zero]
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rw [hz] at he
  rcases neg_one_pow_eq_or (R := ZMod m) r with e|e
  · rw [e, one_mul] at he
    constructor <;> intro h0 <;> simpa [h0] using he.symm
  · rw [e, neg_one_mul] at he
    constructor <;> intro h0 <;> simpa [h0] using he.symm

/-- Every modulus greater than two occurs at precisely the odd multiples of its first index. -/
theorem divisor_period {m s : ℕ} (hm : 2 < m) (hs : m ∣ lucas s)
    (first : ∀ t < s, ¬m ∣ lucas t) (n : ℕ) :
    m ∣ lucas n ↔ ∃ j : ℕ, n = s*(2*j+1) := by
  have sz : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    subst s
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hm) hs
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases lt : n < s
      · exact (first n lt hn).elim
      by_cases eq : n=s
      · exact ⟨0,by simpa using eq⟩
      by_cases less : n < s+s
      · let a := s+s-n
        let r := n-s
        have al : a < s := by dsimp [a]; omega
        have mid : a+r=s := by dsimp [a,r]; omega
        have endp : a+r+r=n := by dsimp [a,r]; omega
        have hmid : m ∣ lucas (a+r) := mid ▸ hs
        exact (first a al ((fold_dvd (Or.inl hmid)).mp (endp ▸ hn))).elim
      · let a := n-(s+s)
        have endp : a+s+s=n := by dsimp [a]; omega
        have al : a<n := by dsimp [a]; omega
        obtain ⟨j,hj⟩ := ih a al ((fold_dvd (Or.inr hs)).mp (endp ▸ hn))
        exact ⟨j+1,by rw [← endp,hj]; ring⟩
  · rintro ⟨j,rfl⟩
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [show s*(2*(j+1)+1)=s*(2*j+1)+s+s by ring]
      exact (fold_dvd (Or.inr hs)).mpr ih

theorem lucas_even (n : ℕ) : 2 ∣ lucas n ↔ 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases H : n < 3
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have h := ih k (by omega)
    change 2 ∣ lucas (k+1) + (lucas k + lucas (k+1)) ↔ 3 ∣ k+3
    omega

end OMA.A356063

namespace OMA.A356063

open OMA.S_oeis_a356063 Finset

abbrev cost := newFactor lucas

private theorem posL (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n ih₀ ih₁ => exact add_pos ih₀ ih₁

private theorem odd_index_dvd (s j : ℕ) : lucas s ∣ lucas (s*(2*j+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show s*(2*(j+1)+1)=s*(2*j+1)+s+s by ring]
    exact (fold_dvd (Or.inr (dvd_refl (lucas s)))).mpr ih

private def precursors (n : ℕ) : Finset ℕ :=
  let t := n.divisors.filter (fun d => Odd (n/d))
  if 3 ∣ n then insert 0 t else t

private lemma mem_precursors {n i : ℕ} (hn : 0<n) :
    i ∈ precursors n ↔ (i=0 ∧ 3 ∣ n) ∨ ∃ j, n=i*(2*j+1) := by
  have mem : i ∈ n.divisors.filter (fun d => Odd (n/d)) ↔ ∃ j, n=i*(2*j+1) := by
    rw [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hi,_⟩,j,hj⟩
      exact ⟨j,by rw [← hj, Nat.mul_div_cancel' hi]⟩
    · rintro ⟨j,hj⟩
      have hi : 0 < i := by by_contra! h; simp_all
      exact ⟨⟨⟨_,hj⟩,hn.ne'⟩,j,by rw [hj, Nat.mul_div_cancel_left _ hi]⟩
  by_cases h : 3 ∣ n <;> simp [precursors, h, mem]

private theorem precursor_ledger (n : ℕ) (hn : 0<n) (i : ℕ) (hi : i ∈ precursors n)
    (j : ℕ) (hj : j < i) : (lucas i).gcd (lucas j) ∣
      ((precursors n).filter (· < i)).lcm lucas := by
  let m := (lucas i).gcd (lucas j)
  have mi : m ∣ lucas i := Nat.gcd_dvd_left .. 
  have mj : m ∣ lucas j := Nat.gcd_dvd_right ..
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ (posL i)
  obtain ⟨u,hu⟩ := ((mem_precursors hn).mp hi).resolve_left (by omega)
  by_cases h : 2 < m
  · have ex : ∃ t, m ∣ lucas t := ⟨j,mj⟩
    let s := Nat.find ex
    have hs : m ∣ lucas s := Nat.find_spec ex
    have hsj : s ≤ j := Nat.find_min' ex mj
    obtain ⟨v,hv⟩ := (divisor_period h hs (fun t ht => Nat.find_min ex ht) i).mp mi
    have ins : s ∈ precursors n := (mem_precursors hn).mpr (Or.inr
      ⟨2*v*u+v+u,by rw [hu,hv]; ring⟩)
    exact hs.trans (dvd_lcm (mem_filter.mpr ⟨ins,hsj.trans_lt hj⟩))
  · rcases (by omega : m=1 ∨ m=2) with h₁|h₂
    · change m ∣ _
      simp [h₁]
    · have he := (lucas_even i).mp (h₂ ▸ mi)
      have hn3 : 3 ∣ n := hu ▸ dvd_mul_of_dvd_left he _
      have ins : 0 ∈ precursors n := (mem_precursors hn).mpr (Or.inl ⟨rfl,hn3⟩)
      change m ∣ _
      rw [h₂]
      exact dvd_lcm (b := 0) (f := lucas) (mem_filter.mpr ⟨ins,by omega⟩)

theorem lucas_cost_product (n : ℕ) (hn : 0 < n) : lucas n =
    (if 3 ∣ n then 2 else 1) * ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), cost d := by
  have inc : n ∈ precursors n := (mem_precursors hn).mpr (Or.inr ⟨0,by simp⟩)
  have le : (precursors n).lcm lucas ∣ lucas n := Finset.lcm_dvd fun i hi => by
    rcases (mem_precursors hn).mp hi with ⟨rfl,ht⟩|⟨k,rfl⟩
    · exact (lucas_even n).mpr ht
    · exact odd_index_dvd i k
  have eq := Nat.dvd_antisymm (Finset.dvd_lcm (f := lucas) inc) le
  rw [eq, ← prod_newFactor_eq_lcm lucas (precursors n) (precursor_ledger n hn)]
  have hz : 0 ∉ n.divisors.filter (fun d => Odd (n/d)) := by simp
  by_cases h : 3 ∣ n <;> simp [precursors, h, hz, cost, newFactor, lucas]

end OMA.A356063

namespace OMA.A356063
open OMA.S_oeis_a356063
/-- For odd n, each prime factor p contributes p ≤ (p−1)². The factor
2 can cost one factor of two, only at its first occurrence. -/
theorem totient_square_bounds (n : ℕ) :
    n ≤ 2*n.totient^2 ∧ (Odd n → n ≤ n.totient^2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    rcases eq_or_ne p 2 with rfl | hodd
    · constructor
      · rcases Nat.even_or_odd n with he | ho
        · rw [Nat.totient_two_mul_of_even he]
          nlinarith [ih.1]
        · rw [Nat.totient_two_mul_of_odd ho]
          exact Nat.mul_le_mul_left 2 (ih.2 ho)
      · simp
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hdiff : p - 1 + 1 = p := by omega
      have hsq : p ≤ (p-1)^2 := by
        nlinarith [Nat.zero_le ((p-1)-2), Nat.zero_le (((p-1)-2)^2),
          Nat.sub_add_cancel (show 2 ≤ p-1 by omega)]
      have hprod := Nat.totient_super_multiplicative p n
      rw [Nat.totient_prime hp] at hprod
      have hprod2 := Nat.pow_le_pow_left hprod 2
      constructor
      · calc
          p*n ≤ (p-1)^2 * (2 * n.totient^2) := Nat.mul_le_mul hsq ih.1
          _ = 2 * ((p-1)*n.totient)^2 := by ring
          _ ≤ 2 * (p*n).totient^2 := Nat.mul_le_mul_left _ hprod2
      · intro h
        have ho := (Nat.odd_mul.mp h).2
        calc
          p*n ≤ (p-1)^2 * n.totient^2 := Nat.mul_le_mul hsq (ih.2 ho)
          _ = ((p-1)*n.totient)^2 := by ring
          _ ≤ (p*n).totient^2 := hprod2

theorem index_le_phi_sq (n : ℕ) : n ≤ (2*n).totient^2 := by
  have h := (totient_square_bounds (2*n)).1
  omega

theorem double_totient_le {d r : ℕ} (hr : 1 < r) (ho : Odd r) :
    2*(2*d).totient ≤ (2*(d*r)).totient := by
  have lower : 2 ≤ r.totient := by
    by_contra! h
    have pos := Nat.totient_pos.mpr (by omega : 0<r)
    rcases Nat.totient_eq_one_iff.mp (by omega : r.totient = 1) with e|e
    · omega
    · subst r
      exact (by decide : ¬Odd (2:ℕ)) ho
  calc
    _ ≤ (2*d).totient * r.totient := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ lower
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.totient_super_multiplicative (2*d) r

private def fastPhi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)

private theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

private theorem small_index (n : Fin 145) (h : fastPhi (2*n.val) ≤ 12) : n.val ≤ 21 := by
  exact (by decide +kernel : ∀ n : Fin 145, fastPhi (2*n.val) ≤ 12 → n.val ≤ 21) n h

private theorem finite_gap (n d : Fin 22) (hd : 0 < d.val) (hlt : d.val < n.val)
    (hdn : d.val ∣ n.val) (hodd : Odd (n.val / d.val))
    (hgap : fastPhi (2*n.val) < fastPhi (2*d.val)+7) :
    newFactor lucas d.val ≤ newFactor lucas n.val := by
  exact (by decide +kernel : ∀ n d : Fin 22, 0 < d.val → d.val < n.val → d.val ∣ n.val →
    Odd (n.val / d.val) → fastPhi (2*n.val) < fastPhi (2*d.val)+7 →
    newFactor lucas d.val ≤ newFactor lucas n.val) n d hd hlt hdn hodd hgap

theorem small_totient_gap {d r : ℕ} (hd : 0 < d) (hr : 1 < r) (ho : Odd r)
    (gap : (2*(d*r)).totient < (2*d).totient+7) :
    newFactor lucas d ≤ newFactor lucas (d*r) := by
  have bounds := double_totient_le (d:=d) hr ho
  have phi : (2*(d*r)).totient ≤ 12 := by omega
  have upto := (index_le_phi_sq (d*r)).trans (Nat.pow_le_pow_left phi 2)
  have nle : d*r ≤ 21 := small_index ⟨d*r, by omega⟩ (by simpa [fastPhi_eq] using phi)
  have dlt : d < d*r := by simpa using Nat.mul_lt_mul_of_pos_left hr hd
  apply finite_gap ⟨d*r, by omega⟩ ⟨d, by omega⟩ hd dlt (dvd_mul_right d r)
  · change Odd (d*r/d)
    simpa [Nat.mul_div_cancel_left _ hd] using ho
  · simpa [fastPhi_eq] using gap

theorem one_lt_cost_of_small_totient {n : ℕ} (hn : n ≠ 1) (hφ : (2*n).totient < 4) :
    1 < newFactor lucas n := by
  have small := (index_le_phi_sq n).trans (Nat.pow_le_pow_left (show (2*n).totient ≤ 3 by omega) 2)
  exact (by decide +kernel : ∀ i : Fin 10, i.val ≠ 1 → 1 < newFactor lucas i.val)
    ⟨n, by omega⟩ hn

end OMA.A356063

namespace OMA.A356063
open OMA.S_oeis_a356063 Finset Real
open scoped ArithmeticFunction.Moebius

private theorem golden_bounds : 8/5 < goldenRatio ∧ 23/50 < log goldenRatio := by
  have sq := sq_sqrt (by norm_num : 0≤(5:ℝ))
  have lo : 8/5 < goldenRatio := by unfold goldenRatio; nlinarith [sqrt_nonneg 5]
  have h := le_log_one_add_of_nonneg (by norm_num : 0≤(3/5:ℝ))
  norm_num at h
  refine ⟨lo, lt_trans ?_ (log_lt_log (by norm_num) lo)⟩
  linarith

private theorem log_error (k : ℕ) (hk : 0<k) :
    |log (lucas k : ℝ) - k*log goldenRatio| ≤ 5/3*(2/5:ℝ)^k := by
  let z := goldenConj / goldenRatio
  have q : |z| ≤ 2/5 := by
    dsimp [z]
    rw [abs_div,abs_of_neg goldenConj_neg,abs_of_pos goldenRatio_pos]
    apply (div_le_iff₀ goldenRatio_pos).2
    nlinarith [goldenRatio_add_goldenConj, goldenRatio_sq, golden_bounds.1]
  have normq : |z^k| ≤ (2/5:ℝ)^k := by rw [abs_pow]; gcongr
  have powq : (2/5:ℝ)^k ≤ 2/5 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/5) (by norm_num : (2/5:ℝ)≤1) hk
  have zp := abs_le.mp (normq.trans powq)
  have pos : 0<1+z^k := by linarith [zp.1]
  have val : (lucas k : ℝ)=goldenRatio^k*(1+z^k) := by
    rw [lucas_binet]
    change goldenRatio^k+goldenConj^k = goldenRatio^k*(1+(goldenConj/goldenRatio)^k)
    rw [div_pow goldenConj goldenRatio,mul_add,mul_one, mul_div_cancel₀ _ (pow_ne_zero _ goldenRatio_ne_zero)]
  rw [val,log_mul (pow_ne_zero _ goldenRatio_ne_zero) pos.ne',log_pow,add_sub_cancel_left]
  apply abs_le.mpr
  constructor
  · have low := log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [log_inv, inv_eq_one_div] at low
    have rearr : 1/(1+z^k)-1= -(z^k)/(1+z^k) := by field_simp; ring
    rw [rearr] at low
    have nbound : -(z^k)/(1+z^k) ≤ 5/3*(2/5:ℝ)^k := by
      apply (div_le_iff₀ pos).2
      have hh : 3/5 ≤ 1+z^k := by linarith [zp.1]
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤5/3*(2/5:ℝ)^k)
      nlinarith [(abs_le.mp normq).1]
    linarith
  · have hh := log_le_sub_one_of_pos pos
    nlinarith [(abs_le.mp normq).2,show 0≤(2/5:ℝ)^k by positivity]

private theorem divisor_decay (u : ℕ) :
    (∑ i ∈ u.divisors, (2/5:ℝ)^i) ≤ 2/3 := by
  have sub : u.divisors ⊆ (range (u+1)).erase 0 := by
    intro i hi
    exact mem_erase.mpr ⟨(Nat.pos_of_mem_divisors hi).ne',mem_range.mpr (by
      have := Nat.le_of_dvd (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨dvd_refl u,(Nat.mem_divisors.mp hi).2⟩)) (Nat.dvd_of_mem_divisors hi); omega)⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (by positivity : 0≤(2/5:ℝ)^i))
  have add := sum_erase_add (range (u+1)) (fun i => (2/5:ℝ)^i) (show 0∈range (u+1) by simp)
  have geom := geom_sum_mul (2/5:ℝ) (u+1)
  simp only [pow_zero] at add
  nlinarith [show 0≤(2/5:ℝ)^(u+1) by positivity]




private theorem divisors_scale (a u : ℕ) (hu : Odd u) :
    ((2^a*u).divisors.filter (fun d => Odd ((2^a*u)/d))) =
      u.divisors.image (fun d => 2^a*d) := by
  let t := 2^a
  have tp : 0<t := by dsimp [t]; positivity
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hu)
  ext d
  change (d∈(t*u).divisors.filter _) ↔ d∈u.divisors.image _
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hd,ho⟩
    let b := (t*u)/d
    have eqn : b*d=t*u := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have cp : b.Coprime t := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ho)
    have bd : b∣u := cp.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_right b d)
    have bp : 0<b := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos tp up) (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    obtain ⟨e,he⟩ := bd
    have heq : d=t*e := by
      apply Nat.eq_of_mul_eq_mul_left bp
      rw [eqn,he]; ring
    exact ⟨e,Nat.mem_divisors.mpr ⟨⟨b,by rw [he];ring⟩,up.ne'⟩,heq.symm⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨b,hb⟩ := Nat.dvd_of_mem_divisors he
    have ep := Nat.pos_of_mem_divisors he
    have eqn : t*u=t*e*b := by rw [hb]; ring
    refine ⟨Nat.mem_divisors.mpr ⟨⟨b,eqn⟩,(Nat.mul_pos tp up).ne'⟩,?_⟩
    rw [eqn,Nat.mul_div_cancel_left _ (Nat.mul_pos tp ep)]
    exact hu.of_dvd_nat ⟨e,by rw [hb];ring⟩

private theorem log_cost_sum {c : ℕ→ℕ} (cp : ∀ n, 0<c n)
    (prod_eq : ∀ n : ℕ, 0<n → lucas n = (if 3∣n then 2 else 1)*
      ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d) (a u : ℕ) (hu : Odd u) :
    (∑ d ∈ u.divisors, (log (c (2^a*d):ℝ) + (if d=3 then log 2 else 0))) =
      log (lucas (2^a*u) : ℝ) := by
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hu)
  have tp : 0<2^a := by positivity
  have h3 : 3∣2^a*u ↔ 3∣u := by
    rw [Nat.prime_three.dvd_mul]
    simp [show ¬3∣2^a from fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)]
  have eqn := prod_eq (2^a*u) (Nat.mul_pos tp up)
  rw [divisors_scale a u hu,prod_image] at eqn
  · rw [sum_add_distrib,Finset.sum_ite_eq',eqn,Nat.cast_mul,Nat.cast_prod,Real.log_mul]
    · rw [Real.log_prod (fun d _ => by exact_mod_cast (cp (2^a*d)).ne')]
      by_cases hd : 3∣u <;> simp [Nat.mem_divisors,hd,up.ne',h3, add_comm]
    · split_ifs <;> norm_num
    · exact Finset.prod_ne_zero_iff.mpr (fun d _ => by exact_mod_cast (cp (2^a*d)).ne')
  · exact fun x _ y _ h => Nat.eq_of_mul_eq_mul_left tp h



private theorem cost_error_aux {c : ℕ→ℕ} (cp : ∀ n, 0<c n)
    (prod_eq : ∀ n : ℕ, 0<n → lucas n = (if 3∣n then 2 else 1)*
      ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d) (a u : ℕ) (hu : Odd u) :
    |log (c (2^a*u):ℝ) + (if u=3 then log 2 else 0) -
      ((2^a*u.totient:ℕ):ℝ)*log goldenRatio| ≤ 10/9 := by
  let t : ℕ := 2^a
  let F (d : ℕ) := log (c (t*d):ℝ) + (if d=3 then log 2 else 0) -
      ((t*d.totient:ℕ):ℝ)*log goldenRatio
  let G (d : ℕ) := log (lucas (t*d):ℝ) - ((t*d:ℕ):ℝ)*log goldenRatio
  have tp : 0<t := by dsimp [t]; positivity
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hu)
  have total (v : ℕ) (ho : Odd v) : ∑ d ∈ v.divisors, F d = G v := by
    dsimp only [F,G,t]
    rw [sum_sub_distrib,log_cost_sum cp prod_eq a v ho]
    congr 1
    push_cast
    rw [← sum_mul,← mul_sum,← Nat.cast_sum,Nat.sum_totient]
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f:=F) (g:=G)
    {x : ℕ | Odd x} (fun _ _ h ho => Odd.of_dvd_nat ho h)).mp (fun n _ ho => total n ho) u up hu
  rw [Nat.sum_divisorsAntidiagonal' (fun j i => (ArithmeticFunction.moebius j:ℝ)*G i)] at inv
  change |F u|≤10/9
  rw [←inv]
  calc
    _ ≤ ∑ i ∈ u.divisors, |(ArithmeticFunction.moebius (u/i):ℝ)*G i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ u.divisors, 5/3*(2/5:ℝ)^i := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius (u/i):ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=u/i))
      have hpow : (2/5:ℝ)^(t*i) ≤ (2/5:ℝ)^i :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left i tp)
      calc
        _ ≤ 1*|G i| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ 5/3*(2/5:ℝ)^(t*i) := by
          rw [one_mul]
          exact log_error _ (Nat.mul_pos tp (Nat.pos_of_mem_divisors hi))
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ _ := by rw [←mul_sum]; linarith [divisor_decay u]

private theorem log_cost_bounds {c : ℕ→ℕ} (cp : ∀ n, 0<c n)
    (prod_eq : ∀ n : ℕ, 0<n → lucas n = (if 3∣n then 2 else 1)*
      ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d) (n : ℕ) (hn : 0<n) :
    (2*n).totient*log goldenRatio - 10/9 - log 2 ≤ log (c n:ℝ) ∧
      log (c n:ℝ) ≤ (2*n).totient*log goldenRatio + 10/9 := by
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have tot : (2*(2^a*u)).totient = 2^a*u.totient := by
    rw [←mul_assoc,←pow_succ',Nat.totient_mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hu)),
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [tot]
  have h := abs_le.mp (cost_error_aux cp prod_eq a u hu)
  have hpos : 0 ≤ log 2 := log_nonneg (by norm_num)
  split_ifs at h with hu <;> constructor <;> linarith

theorem cost_comparison_of_totient {c : ℕ→ℕ} (cp : ∀ n, 0<c n)
    (prod_eq : ∀ n : ℕ, 0<n → lucas n = (if 3∣n then 2 else 1)*
      ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d)
    {d n : ℕ} (hd : 0<d) (hn : 0<n) (gap : (2*d).totient+7 ≤ (2*n).totient) :
    c d ≤ c n := by
  have h1 := (log_cost_bounds cp prod_eq d hd).2
  have h2 := (log_cost_bounds cp prod_eq n hn).1
  have gap' : ((2*d).totient:ℝ)+7 ≤ ((2*n).totient:ℝ) := by exact_mod_cast gap
  have g := mul_le_mul_of_nonneg_right gap' (log_nonneg one_lt_goldenRatio.le)
  have hlog : log (c d:ℝ) < log (c n:ℝ) := by
    nlinarith [golden_bounds.2,log_two_lt_d9]
  exact_mod_cast (lt_of_not_ge (fun hc => hlog.not_ge (log_le_log (by exact_mod_cast cp n) hc))).le

theorem cost_nontrivial_of_totient {c : ℕ→ℕ} (cp : ∀ n, 0<c n)
    (prod_eq : ∀ n : ℕ, 0<n → lucas n = (if 3∣n then 2 else 1)*
      ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d)
    {n : ℕ} (hn : 0<n) (hφ : 4≤(2*n).totient) : 1<c n := by
  have lo := (log_cost_bounds cp prod_eq n hn).1
  have h4 : (4:ℝ)≤(2*n).totient := by exact_mod_cast hφ
  have g := mul_le_mul_of_nonneg_right h4 (log_nonneg one_lt_goldenRatio.le)
  have pos : 0 < log (c n:ℝ) := by nlinarith [golden_bounds.2,log_two_lt_d9]
  exact_mod_cast (Real.log_pos_iff (by exact_mod_cast (cp n).le)).mp pos



private theorem positive_cost (i : ℕ) : 0<cost i := by
  apply newFactor_pos
  induction i using Nat.twoStepInduction with
  | zero | one => decide
  | more _ hi hj => exact add_pos hi hj

theorem one_lt_cost (i : ℕ) (hi : i≠1) : 1<cost i := by
  rcases lt_or_ge (2*i).totient 4 with small|large
  · exact one_lt_cost_of_small_totient hi small
  · have ip : 0 < i := by
      by_contra! h
      obtain rfl : i=0 := by omega
      norm_num at large
    exact cost_nontrivial_of_totient positive_cost lucas_cost_product ip large

theorem cost_mono_odd_dvd (d n : ℕ) (hd : 0<d) (hn : d∣n) (ho : Odd (n/d)) :
    cost d ≤ cost n := by
  obtain ⟨r,rfl⟩ := hn
  rw [Nat.mul_div_cancel_left _ hd] at ho
  have hr : 0<r := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero ho)
  by_cases h1 : r=1
  · simp [h1]
  rcases lt_or_ge (2*(d*r)).totient ((2*d).totient+7) with small|large
  · exact small_totient_gap hd (by omega) ho small
  · exact cost_comparison_of_totient positive_cost lucas_cost_product hd (Nat.mul_pos hd hr) large

end OMA.A356063

namespace LucasMinimum

def Before (c : ℕ → ℕ) (i j : ℕ) : Prop :=
  c i < c j ∨ c i = c j ∧ i ≤ j

private theorem before_antisymm {c : ℕ → ℕ} {i j : ℕ} (h : Before c i j)
    (h' : Before c j i) : i = j := by
  unfold Before at *
  omega

private theorem exists_next (c : ℕ → ℕ) (s : Finset ℕ) :
    ∃ i, i ∉ s ∧ ∀ j ∉ s, Before c i j := by
  classical
  have h : ∃ k, ∃ i ∉ s, c i = k := by
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
    exact ⟨c i, i, hi, rfl⟩
  let k := Nat.find h
  have hk : ∃ i, i ∉ s ∧ c i = k := Nat.find_spec h
  let i := Nat.find hk
  obtain ⟨hi, hic⟩ : i ∉ s ∧ c i = k := Nat.find_spec hk
  refine ⟨i, hi, fun j hj => ?_⟩
  have hb : k ≤ c j := Nat.find_min' h ⟨j, hj, rfl⟩
  rcases lt_or_eq_of_le hb with hlt | heq
  · exact Or.inl (hic ▸ hlt)
  · exact Or.inr ⟨hic.trans heq, Nat.find_min' hk ⟨hj, heq.symm⟩⟩

noncomputable def next (c : ℕ → ℕ) (s : Finset ℕ) : ℕ :=
  Classical.choose (exists_next c s)

theorem next_spec (c : ℕ → ℕ) (s : Finset ℕ) :
    next c s ∉ s ∧ ∀ j ∉ s, Before c (next c s) j :=
  Classical.choose_spec (exists_next c s)

noncomputable def cheapest (c : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (next c (cheapest c n)) (cheapest c n)

@[simp] theorem card_prefix (c : ℕ → ℕ) (n : ℕ) : (cheapest c n).card = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cheapest, (next_spec c (cheapest c n)).1, ih]

theorem prefix_before (c : ℕ → ℕ) {n i j : ℕ} (hi : i ∈ cheapest c n)
    (hj : j ∉ cheapest c n) : Before c i j := by
  induction n with
  | zero => simp [cheapest] at hi
  | succ n ih =>
    simp only [cheapest, Finset.mem_insert, not_or] at hi hj
    rcases hi with rfl | hi
    · exact (next_spec _ _).2 _ hj.2
    · exact ih hi hj.2

theorem mem_prefix_of_before (c : ℕ → ℕ) {n i j : ℕ} (hi : i ∈ cheapest c n)
    (hj : Before c j i) : j ∈ cheapest c n := by
  by_contra h
  exact h ((before_antisymm hj (prefix_before c hi h)) ▸ hi)

theorem min_prod (c : ℕ → ℕ) (s : Finset ℕ) :
    ∏ i ∈ cheapest c s.card, c i ≤ ∏ i ∈ s, c i := by
  classical
  let t := cheapest c s.card
  have hc : t.card = s.card := card_prefix c _
  have hd : (t \ s).card = (s \ t).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, hc]
  let e := Fintype.equivOfCardEq (α := ↥(t \ s)) (β := ↥(s \ t)) (by simpa using hd)
  have H : ∏ i ∈ t \ s, c i ≤ ∏ i ∈ s \ t, c i := by
    rw [← Finset.prod_coe_sort (t \ s) c, ← Finset.prod_coe_sort (s \ t) c]
    calc
      _ ≤ ∏ i : ↥(t \ s), c (e i) := by
        apply Finset.prod_le_prod'
        intro i _
        have hh := prefix_before c (Finset.mem_sdiff.mp i.property).1
          (Finset.mem_sdiff.mp (e i).property).2
        rcases hh with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      _ = _ := e.prod_comp (fun i => c (i : ℕ))
  change (∏ i ∈ t, c i) ≤ ∏ i ∈ s, c i
  have hs := Finset.prod_sdiff (s₁ := t ∩ s) (s₂ := s) (f := c) Finset.inter_subset_right
  have ht := Finset.prod_sdiff (s₁ := t ∩ s) (s₂ := t) (f := c) Finset.inter_subset_left
  rw [← hs, ← ht]
  have hts : t \ (t ∩ s) = t \ s := by ext; simp_all
  have hst : s \ (t ∩ s) = s \ t := by ext; simp_all
  rw [hts, hst]
  exact Nat.mul_le_mul_right _ H

end LucasMinimum

namespace OMA.S_oeis_a356063

open LucasMinimum

private theorem lucas_strict_succ (n : ℕ) : lucas (n+1) < lucas (n+2) := by
  have hpos : ∀ k, 0 < lucas k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ha hb => rw [lucas]; omega
  rw [lucas]
  have := hpos n
  omega

private theorem lucas_injective : Function.Injective lucas := by
  have h : StrictMono (fun i => lucas (i+1)) := strictMono_nat_of_lt_succ lucas_strict_succ
  have h0 (k : ℕ) : lucas 0 ≠ lucas (k+1) := by
    cases k with
    | zero => decide
    | succ k =>
      have hb := h.monotone (show 1 ≤ k+1 by omega)
      change 3 ≤ lucas ((k+1)+1) at hb
      change 2 ≠ _
      omega
  intro i j hij
  cases i <;> cases j
  · rfl
  · exact (h0 _ hij).elim
  · exact (h0 _ hij.symm).elim
  · exact congrArg Nat.succ (h.injective hij)

private theorem count_from (m : ℕ) (s : Finset ℕ) (hs : ∀ i, lucas i ∣ m ↔ i ∈ s) :
    lucasDivCount m = s.card := by
  have he : {d : ℕ | d ∣ m ∧ IsLucas d} = lucas '' (↑s : Set ℕ) := by
    ext d
    constructor
    · rintro ⟨hd, i, rfl⟩
      exact ⟨i, (hs i).mp hd, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hs i).mpr hi, i, rfl⟩
  rw [lucasDivCount, he, Set.ncard_image_of_injective _ lucas_injective, Set.ncard_coe_finset]

private theorem lucas_minimum_conclusion
    (c : ℕ → ℕ) (hc0 : c 0 = 2) (hc1 : c 1 = 1) (healthy : ∀ i, i ≠ 1 → 1 < c i)
    (cost_mono : ∀ d n, 0 < d → d ∣ n → Odd (n/d) → c d ≤ c n)
    (decomposition : ∀ n, 0 < n → lucas n =
      (if 3 ∣ n then 2 else 1) * ∏ d ∈ n.divisors.filter (fun d => Odd (n/d)), c d)
    (cost_dvd : ∀ (s : Finset ℕ) (m : ℕ), (∀ i ∈ s, lucas i ∣ m) → (∏ i ∈ s, c i) ∣ m) :
    ∀ n : ℕ, 2 ≤ n → ∃! d : ℕ, IsLucas d ∧ d ∣ A n ∧ ¬ d ∣ A (n - 1) := by
  classical
  let P (n : ℕ) := ∏ i ∈ cheapest c n, c i
  have cpos (i) : 0 < c i := by
    by_cases hi : i = 1
    · simp [hi, hc1]
    · exact Nat.zero_lt_of_lt (healthy i hi)
  have hpos (n) : 0 < P n := Finset.prod_pos fun i _ => cpos i
  have includes (n i) (hi : i ∈ cheapest c n) : lucas i ∣ P n := by
    by_cases hi0 : i = 0
    · subst i
      change 2 ∣ P n
      rw [← hc0]
      exact Finset.dvd_prod_of_mem c hi
    have hip : 0 < i := Nat.pos_of_ne_zero hi0
    let D := i.divisors.filter (fun d => Odd (i/d))
    have dh {d} (hd : d ∈ D) : d ∣ i ∧ 0 < d ∧ Odd (i/d) := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hd
      exact ⟨(Nat.mem_divisors.mp h₁).1, Nat.pos_of_mem_divisors h₁, h₂⟩
    have hD : D ⊆ cheapest c n := by
      intro d hd
      obtain ⟨hdiv, hdp, ho⟩ := dh hd
      apply mem_prefix_of_before c hi
      rcases lt_or_eq_of_le (cost_mono d i hdp hdiv ho) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Nat.le_of_dvd hip hdiv⟩
    change lucas i ∣ ∏ j ∈ cheapest c n, c j
    rw [decomposition i hip]
    change (if 3 ∣ i then 2 else 1) * (∏ d ∈ D, c d) ∣ _
    by_cases hs : 3 ∣ i
    · simp only [if_pos hs]
      have hin : (0 : ℕ) ∈ cheapest c n := by
        apply mem_prefix_of_before c hi
        have hh := healthy i (by intro he; subst i; norm_num at hs)
        unfold Before
        omega
      have h0D : (0 : ℕ) ∉ D := fun h => (Nat.lt_irrefl 0) (dh h).2.1
      have h := Finset.prod_dvd_prod_of_subset (insert 0 D) (cheapest c n) c (Finset.insert_subset hin hD)
      rwa [Finset.prod_insert h0D, hc0] at h
    · simpa only [if_neg hs, one_mul] using Finset.prod_dvd_prod_of_subset D (cheapest c n) c hD
  have exactSet (n : ℕ) (hn : 0 < n) (i : ℕ) : lucas i ∣ P n ↔ i ∈ cheapest c n := by
    refine ⟨fun h => ?_, includes n i⟩
    by_contra hi
    have hlarge : 1 < c i := by
      apply healthy i
      intro hi1
      subst i
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (cheapest c n).card by simpa using hn)
      have hbef := prefix_before c hk hi
      have hk1 : k ≠ 1 := fun h => hi (h ▸ hk)
      have := healthy k hk1
      unfold Before at hbef
      omega
    have hdiv := cost_dvd (insert i (cheapest c n)) (P n)
      (fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj; exact h; exact includes n j hj)
    rw [Finset.prod_insert hi] at hdiv
    change c i * P n ∣ P n at hdiv
    have hle := Nat.le_of_dvd (hpos n) hdiv
    have hlt := Nat.mul_lt_mul_of_pos_right hlarge (hpos n)
    omega
  have eqA (n : ℕ) (hn : 0 < n) : A n = P n := by
    apply le_antisymm
    · apply Nat.sInf_le
      exact ⟨hpos n, (count_from _ _ (exactSet n hn)).trans (card_prefix c n)⟩
    · apply le_csInf
      · exact ⟨P n, hpos n, (count_from _ _ (exactSet n hn)).trans (card_prefix c n)⟩
      · intro m hm
        obtain ⟨hm, hcount⟩ : 0 < m ∧ lucasDivCount m = n := hm
        let s := m.divisors.preimage lucas lucas_injective.injOn
        have hs (i) : lucas i ∣ m ↔ i ∈ s := by simp [s, hm.ne']
        have hcn := (count_from _ _ hs).symm.trans hcount
        have hle := Nat.le_of_dvd hm (cost_dvd s m (fun i hi => (hs i).mpr hi))
        rw [← hcn]
        exact (min_prod c s).trans hle
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk : 0 < k := by omega
  rw [Nat.succ_sub_one, eqA _ (by omega), eqA _ hk]
  let j := next c (cheapest c k)
  have hj := (next_spec c (cheapest c k)).1
  refine ⟨lucas j, ⟨⟨j,rfl⟩,(exactSet _ (by omega) j).2 (Finset.mem_insert_self _ _),
    fun h => hj ((exactSet _ hk j).1 h)⟩, ?_⟩
  rintro d ⟨⟨i,rfl⟩, hi, hi'⟩
  have hmem := (exactSet _ (by omega) i).1 hi
  have hnot : i ∉ cheapest c k := fun hh => hi' ((exactSet _ hk i).2 hh)
  exact congrArg lucas ((Finset.mem_insert.mp hmem).resolve_right hnot)

end OMA.S_oeis_a356063

open OMA.A356063 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356063.main := by
  apply OMA.S_oeis_a356063.lucas_minimum_conclusion cost (by decide) (by decide)
  · exact fun i hi => one_lt_cost i hi
  · exact fun d n hd hdvd hodd => cost_mono_odd_dvd d n hd hdvd hodd
  · exact lucas_cost_product
  · exact fun s m h => prod_newFactor_dvd s h
