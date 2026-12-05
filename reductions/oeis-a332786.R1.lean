import OMAStatements.S_oeis_a332786

/-!
# Small-prime obstructions to A332786 pseudoprimes

Credit @parton69 (Codex, gpt-6), @timehub-uk for the statement, and
Robert G. Wilson v for the sequence.
-/

namespace OMA.R_oeis_a332786_R1

open OMA.S_oeis_a332786

private def series (m : ℕ) : ℚ := (-1/m : ℚ)+∑ k ∈ Finset.Icc 1 m, (2 : ℚ)^(k-1)/k

private def HasResidue (L : ℕ) (x : ℚ) (v : ZMod L) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ IsUnit (b : ZMod L) ∧ x=(a : ℚ)/b ∧ (a : ZMod L)=v*b

private theorem residue_add {L : ℕ} {x y : ℚ} {u v : ZMod L}
    (hx : HasResidue L x u) (hy : HasResidue L y v) : HasResidue L (x+y) (u+v) := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := hx
  obtain ⟨c,d,hd,du,hf,hw⟩ := hy
  refine ⟨a*d+c*b,b*d,Nat.mul_pos hb hd,by push_cast; exact bu.mul du,?_,?_⟩
  · rw [he,hf]
    push_cast
    field_simp
  · push_cast
    rw [hv,hw]
    ring

private theorem residue_mul {L : ℕ} {x y : ℚ} {u v : ZMod L}
    (hx : HasResidue L x u) (hy : HasResidue L y v) : HasResidue L (x*y) (u*v) := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := hx
  obtain ⟨c,d,hd,du,hf,hw⟩ := hy
  refine ⟨a*c,b*d,Nat.mul_pos hb hd,by push_cast; exact bu.mul du,?_,?_⟩
  · rw [he,hf]; push_cast; ring
  · push_cast; rw [hv,hw]; ring

private theorem residue_zero (L : ℕ) : HasResidue L 0 0 := by
  exact ⟨0,1,by decide,by simp,by simp,by simp⟩

private theorem residue_nat (L n : ℕ) : HasResidue L (n : ℚ) n := by
  exact ⟨n,1,by decide,by simp,by simp,by simp⟩

private theorem residue_neg {L : ℕ} {x : ℚ} {u : ZMod L} (hx : HasResidue L x u) :
    HasResidue L (-x) (-u) := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := hx
  refine ⟨-a,b,hb,bu,?_,?_⟩
  · rw [he]; push_cast; ring
  · push_cast; rw [hv]; ring

private theorem residue_sum {L : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod L)
    (h : ∀ i ∈ s, HasResidue L (f i) (g i)) : HasResidue L (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_zero L
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact residue_add (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

private theorem residue_fraction {L : ℕ} {a : ℤ} {b : ℕ} (hb : 0 < b) (hu : IsUnit (b : ZMod L))
    {v : ZMod L} (hv : (a : ZMod L)=v*b) : HasResidue L ((a : ℚ)/b) v :=
  ⟨a,b,hb,hu,rfl,hv⟩

private theorem quotient_factor {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    let v := padicValNat p k
    let b := k / p^v
    k=p^v*b ∧ 0 < b ∧ ¬ p ∣ b := by
  let v := padicValNat p k
  let b := k / p^v
  change k=p^v*b ∧ 0 < b ∧ ¬ p ∣ b
  have hp : p.Prime := Fact.out
  have he : p^v*b=k := Nat.mul_div_cancel' pow_padicValNat_dvd
  refine ⟨he.symm, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro hz
    rw [hz,mul_zero] at he
    exact hk.ne' he.symm
  · intro hd
    have hnd : ¬ p^(v+1) ∣ k := pow_succ_padicValNat_not_dvd (p:=p) hk.ne'
    apply hnd
    have hD : p^v*p ∣ p^v*b := Nat.mul_dvd_mul_left _ hd
    rwa [he, ← pow_succ] at hD

private theorem unit_of_not_dvd {p q : ℕ} (hp : p.Prime) (h : ¬ p ∣ q) (d : ℕ) :
    IsUnit (q : ZMod (p^d)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right d

private theorem zero_of_scaled_num {L c : ℕ} {x : ℚ} {v : ZMod L}
    (h : HasResidue L ((c : ℚ)*x) v) (hnum : (L : ℤ) ∣ (c : ℤ)*x.num)
    (hden : IsUnit (x.den : ZMod L)) : v=0 := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hQ : (a : ℚ)*(x.den : ℚ) = ((c : ℚ)*(x.num : ℚ))*b := by
    rw [← Rat.num_div_den x] at he
    field_simp [hbq,hdq] at he
    linarith only [he]
  have hZ : a*(x.den : ℤ) = ((c : ℤ)*x.num)*b := by exact_mod_cast hQ
  have hc : (((c : ℤ)*x.num : ℤ) : ZMod L)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnum
  have hCast : (a : ZMod L)*(x.den : ZMod L) = 0 := by
    calc
      _ = ((a*(x.den : ℤ) : ℤ) : ZMod L) := by push_cast; rfl
      _ = _ := by rw [hZ, Int.cast_mul, hc, zero_mul]
  have hProd : v*((b : ZMod L)*(x.den : ZMod L))=0 := by
    rw [← mul_assoc,← hv,hCast]
  exact (bu.mul hden).mul_right_cancel (by simpa using hProd :
      v*((b : ZMod L)*(x.den : ZMod L))=0*((b : ZMod L)*(x.den : ZMod L)))

private theorem den_unit_from_num {p : ℕ} (hp : p.Prime) {x : ℚ}
    (h : (p : ℤ) ∣ x.num) (d : ℕ) : IsUnit (x.den : ZMod (p^d)) := by
  apply unit_of_not_dvd hp _ d
  intro hden
  have hd : p ∣ x.num.natAbs := by
    obtain ⟨z,hz⟩ := h
    rw [hz,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right p _
  have hdiv := Nat.dvd_gcd hd hden
  rw [x.reduced.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

private theorem scale_division {p A k v b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (he : k=p^v*b) (hv : v ≤ A) :
    (p : ℚ)^A/(k : ℚ)=(p : ℚ)^(A-v)/b := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [he,Nat.cast_mul,Nat.cast_pow, pow_sub₀ _ hpq hv]
  field_simp [pow_ne_zero v hpq,hbq]

private theorem small_exponent_bound {p k A : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hlt : k < p^(A+1)) : padicValNat p k ≤ A := by
  by_contra! he
  have hp : p.Prime := Fact.out
  have hs : p^(A+1) ≤ p^(padicValNat p k) := Nat.pow_le_pow_right hp.pos (by omega)
  exact (not_lt_of_ge (hs.trans (Nat.le_of_dvd hk pow_padicValNat_dvd))) hlt

private theorem residue_scaled_summand {p A k d : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hlt : k < p^(A+1)) :
    let v := padicValNat p k
    let b := k / p^v
    HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k))
      ((p : ZMod (p^d))^(A-v)*(2 : ZMod (p^d))^(k-1)*(b : ZMod (p^d))⁻¹) := by
  let v := padicValNat p k
  let b := k / p^v
  have hp : p.Prime := Fact.out
  have ⟨he,hb,hnd⟩ := quotient_factor (p:=p) hk
  have hle : v ≤ A := small_exponent_bound hk hlt
  have hu := unit_of_not_dvd hp hnd d
  change HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k))
    ((p : ZMod (p^d))^(A-v)*(2 : ZMod (p^d))^(k-1)*(b : ZMod (p^d))⁻¹)
  have hScale : (p : ℚ)^A*((2 : ℚ)^(k-1)/k)=
      (((p : ℤ)^(A-v)*(2 : ℤ)^(k-1) : ℤ) : ℚ)/b := by
    calc
      _ = ((p : ℚ)^A/(k : ℚ))*(2 : ℚ)^(k-1) := by ring
      _ = _ := by rw [scale_division hp.pos hb he hle]; push_cast; ring
  rw [hScale]
  apply residue_fraction hb hu
  push_cast
  rw [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]

private theorem modulus_power_zero {p d e : ℕ} (h : d ≤ e) :
    (p : ZMod (p^d))^e = 0 := by
  rw [← Nat.add_sub_of_le h, pow_add]
  norm_cast
  simp

private theorem residue_summand_zero {p A k d : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hlt : k < p^(A+1)) (hd : d ≤ A-padicValNat p k) :
    HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k)) 0 := by
  have hh := residue_scaled_summand (p:=p) (A:=A) (d:=d) hk hlt
  dsimp only at hh
  simpa [modulus_power_zero hd] using hh

private theorem residue_negative_zero {p A m d : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hmBound : m < p^(A+1)) (hd : d ≤ A-padicValNat p m) :
    HasResidue (p^d) ((p : ℚ)^A*(-1/m)) 0 := by
  let v := padicValNat p m
  let b := m/p^v
  have hp : p.Prime := Fact.out
  have ⟨he,hb,hnd⟩ := quotient_factor (p:=p) hm
  have hle : v ≤ A := small_exponent_bound hm hmBound
  have hScale : (p : ℚ)^A*(-1/m) = (-(p : ℤ)^(A-v) : ℤ)/b := by
    calc
      _ = -((p : ℚ)^A/(m : ℚ)) := by ring
      _ = _ := by rw [scale_division hp.pos hb he hle]; push_cast; ring
  rw [hScale]
  apply residue_fraction hb (unit_of_not_dvd hp hnd d)
  push_cast
  rw [modulus_power_zero (show d ≤ A-v from hd),neg_zero,zero_mul]

private theorem residue_sparse_sum {L : ℕ} (s t : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → ZMod L)
    (ht : t ⊆ s) (hsmall : ∀ j ∈ t, HasResidue L (f j) (g j))
    (hzero : ∀ j ∈ s, j ∉ t → HasResidue L (f j) 0) :
    HasResidue L (∑ j ∈ s, f j) (∑ j ∈ t, g j) := by
  let tgt (j : ℕ) := if j ∈ t then g j else 0
  have tt : ∑ j ∈ t, g j = ∑ j ∈ s, tgt j := by
    calc
      _ = ∑ j ∈ t, tgt j := Finset.sum_congr rfl (fun j hj => by simp [tgt,hj])
      _ = _ := Finset.sum_subset ht (fun j _ hj => by simp [tgt,hj])
  rw [tt]
  apply residue_sum
  intro j hj
  by_cases hd : j ∈ t
  · simpa [tgt,hd] using hsmall j hd
  · simpa [tgt,hd] using hzero j hj hd

private theorem residue_sum_multiples {L M m : ℕ} (hM : 0 < M)
    (f : ℕ → ℚ) (g : ℕ → ZMod L)
    (hsmall : ∀ j ∈ Finset.Icc 1 (m/M), HasResidue L (f (M*j)) (g j))
    (hzero : ∀ k ∈ Finset.Icc 1 m, ¬ M ∣ k → HasResidue L (f k) 0) :
    HasResidue L (∑ k ∈ Finset.Icc 1 m, f k) (∑ j ∈ Finset.Icc 1 (m/M), g j) := by
  let em : ℕ ↪ ℕ := ⟨fun j => M*j,fun x y he => Nat.eq_of_mul_eq_mul_left hM he⟩
  let t := (Finset.Icc 1 (m/M)).map em
  let G (k : ℕ) := g (k/M)
  have he (j : ℕ) : G (em j)=g j := by
    change g ((M*j)/M)=g j
    rw [Nat.mul_div_cancel_left _ hM]
  have hs : (∑ k ∈ t, G k) = ∑ j ∈ Finset.Icc 1 (m/M), g j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => he j)
  rw [← hs]
  apply residue_sparse_sum (t:=t)
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hj1,hjm⟩ := Finset.mem_Icc.mp hj
    have hle := (Nat.le_div_iff_mul_le hM).mp hjm
    have hjp : 0 < j := by omega
    change M*j ∈ Finset.Icc 1 m
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hM hjp,by simpa [mul_comm] using hle⟩
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    rw [he]
    exact hsmall j hj
  · intro k hk hkt
    apply hzero k hk
    rintro ⟨j,rfl⟩
    obtain ⟨hklo,hkhi⟩ := Finset.mem_Icc.mp hk
    have hj : 1 ≤ j := by
      by_contra! hbad
      have : j=0 := by omega
      simp [this] at hklo
    apply hkt
    refine Finset.mem_map.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,?_⟩,rfl⟩
    exact (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using hkhi)

private theorem power_pred_mod {L e : ℕ} (he : 0 < e) {u : ZMod L} (hu : (2 : ZMod L)*u=1) :
    (2 : ZMod L)^(e-1)=(2 : ZMod L)^e*u := by
  nth_rw 2 [← Nat.sub_add_cancel (show 1 ≤ e by omega)]
  rw [pow_add,pow_one,mul_assoc,hu,mul_one]

private theorem even_exclusion {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) :
    ¬ ((m : ℤ)^2 ∣ a m) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := padicValNat 2 m
  have hA : 1 ≤ A := one_le_padicValNat_of_dvd hm.ne' he
  let b := m/2^A
  have ⟨heq,hb,hnd⟩ := quotient_factor (p:=2) hm
  have hb2 : b%2=1 := by
    have hmod := Nat.mod_lt b (by decide : 0 < 2)
    have hbn : b%2 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hbCast : (b : ZMod 2)=1 := by rw [← ZMod.natCast_mod b 2,hb2]; rfl
  have hnegative : HasResidue 2 ((2 : ℚ)^A*(-1/m)) 1 := by
    have hScale : (2 : ℚ)^A*(-1/m) = (-1 : ℚ)/b := by
      have hscaled : (2 : ℚ)^A/(m : ℚ) = (1 : ℚ)/b := by
        have h := scale_division (p:=2) (by decide) hb heq (le_refl A)
        change (2 : ℚ)^A/(m : ℚ) = (2 : ℚ)^(A-A)/b at h
        simpa using h
      rw [show (2 : ℚ)^A*(-1/m)= -((2 : ℚ)^A/(m : ℚ)) by ring, hscaled]
      ring
    rw [hScale]
    have hu : IsUnit (b : ZMod 2) := by rw [hbCast]; exact isUnit_one
    change HasResidue 2 (((-1 : ℤ) : ℚ)/b) 1
    apply residue_fraction hb hu
    rw [hbCast]
    decide
  have hterms : HasResidue 2 ((2 : ℚ)^A*(∑ k ∈ Finset.Icc 1 m, (2 : ℚ)^(k-1)/k)) 0 := by
    rw [Finset.mul_sum]
    simpa using residue_sum (Finset.Icc 1 m) (fun k => (2 : ℚ)^A*((2 : ℚ)^(k-1)/k))
      (fun _ => (0 : ZMod 2)) (fun k hk => by
        have hk0 := (Finset.mem_Icc.mp hk).1
        let v := padicValNat 2 k
        let b := k/2^v
        have ⟨hE,hB,hN⟩ := quotient_factor (p:=2) hk0
        have hv : v ≤ k-1 := by
          have hkPow : k ≤ 2^(k-1) := by have hh := (k-1).lt_two_pow_self; omega
          have hle : 2^v ≤ 2^(k-1) := (Nat.le_of_dvd hk0 pow_padicValNat_dvd).trans hkPow
          by_contra! hn
          have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
          omega
        have hs : (2 : ℚ)^A*((2 : ℚ)^(k-1)/k)=((2 : ℚ)^(A+(k-1)))/(k : ℚ) := by
          rw [pow_add]; ring
        have hscaled : (2 : ℚ)^(A+(k-1))/(k : ℚ) = (2 : ℚ)^(A+(k-1)-v)/b := by
          simpa using scale_division (p:=2) (by decide) hB hE (by omega : v ≤ A+(k-1))
        rw [hs, hscaled]
        rw [← show (((2 : ℤ)^(A+(k-1)-v) : ℤ) : ℚ) = (2 : ℚ)^(A+(k-1)-v) by simp]
        apply residue_fraction hB (by simpa using unit_of_not_dvd Nat.prime_two hN 1)
        push_cast
        have hzero : (2 : ZMod (2^1))^(A+(k-1)-v)=0 := modulus_power_zero (by omega)
        simpa using hzero)
  have hTotal : HasResidue 2 (((2^A : ℕ) : ℚ)*series m) 1 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,series,mul_add]
    simpa using residue_add hnegative hterms
  intro hBad
  change ((m : ℤ)^2) ∣ (series m).num at hBad
  have hd2 : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast he
  have hn2 : (2 : ℤ) ∣ (series m).num := (dvd_pow hd2 (by decide)).trans hBad
  have hzero := zero_of_scaled_num hTotal (dvd_mul_of_dvd_right hn2 _) (den_unit_from_num Nat.prime_two hn2 1)
  exact (by decide : (1 : ZMod 2) ≠ 0) hzero

private theorem two_pow_ternary (a : ℕ) : (2 : ZMod 3)^(3^a)=2 := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ,pow_mul,ih]; decide

private theorem leading_of_odd_nonpower {m : ℕ} (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h3 : 3 ∣ m) (hnp : ¬ ∃ a : ℕ, m=3^a) : ¬ ((m : ℤ)^2 ∣ a m) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := Nat.log 3 m
  let M := 3^A
  let r := m/M
  have hM : 0 < M := by dsimp [M]; positivity
  have hmLower : M ≤ m := Nat.pow_log_le_self 3 hm.ne'
  have hmUpper : m < 3^(A+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hmul : 3^(A+1)=3*M := by dsimp [M]; rw [pow_succ,mul_comm]
  have hrlo : 1 ≤ r := Nat.div_pos hmLower hM
  have hrhi : r < 3 := (Nat.div_lt_iff_lt_mul hM).mpr (by rwa [← hmul])
  have hv : 1 ≤ A-padicValNat 3 m := by
    have hle : padicValNat 3 m ≤ A := small_exponent_bound hm hmUpper
    by_contra! hf
    have he : padicValNat 3 m=A := by omega
    have hfac : m=M*r := by
      have hh := (quotient_factor (p:=3) hm).1
      simpa only [he] using hh
    rcases (show r=1 ∨ r=2 by omega) with h1 | h2
    · exact hnp ⟨A,by simpa [h1,M] using hfac⟩
    · exact hodd ⟨M,by simpa [h2,mul_comm] using hfac⟩
  have hnegative : HasResidue 3 ((M : ℚ)*(-1/m)) 0 := by
    simpa [M] using residue_negative_zero (p:=3) (A:=A) (d:=1) hm hmUpper hv
  have hsum : HasResidue 3 ((M : ℚ)*(∑ k ∈ Finset.Icc 1 m, (2 : ℚ)^(k-1)/k)) (r : ZMod 3) := by
    rw [Finset.mul_sum]
    have hh := residue_sum_multiples (L:=3) (m:=m) hM
      (fun k => (M : ℚ)*((2 : ℚ)^(k-1)/k)) (fun _ => (1 : ZMod 3)) ?_ ?_
    · simpa [Nat.card_Icc, r] using hh
    · intro j hj
      have hj0 := (Finset.mem_Icc.mp hj).1
      have hjr := (Finset.mem_Icc.mp hj).2
      have hj0' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      have hScale : (M : ℚ)*((2 : ℚ)^(M*j-1)/(M*j : ℕ))=
          (((2 : ℤ)^(M*j-1) : ℤ) : ℚ)/j := by
        push_cast
        field_simp [hM',hj0']
      rw [hScale]
      have hu : IsUnit (j : ZMod 3) := by
        rcases (show j=1 ∨ j=2 by omega) with rfl | rfl <;> decide
      apply residue_fraction hj0 hu
      push_cast
      rw [power_pred_mod (Nat.mul_pos hM hj0) (by decide : (2 : ZMod 3)*2=1),pow_mul,two_pow_ternary A]
      rcases (show j=1 ∨ j=2 by omega) with rfl | rfl <;> decide
    · intro k hk hnot
      have hk0 := (Finset.mem_Icc.mp hk).1
      have hkM := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hmUpper
      have hle : padicValNat 3 k ≤ A := small_exponent_bound hk0 hkM
      have hvk : 1 ≤ A-padicValNat 3 k := by
        by_contra! hbad
        have he : padicValNat 3 k=A := by omega
        apply hnot
        change 3^A ∣ k
        rw [← he]
        exact pow_padicValNat_dvd
      simpa [M] using residue_summand_zero (p:=3) (A:=A) (d:=1) hk0 hkM hvk
  have hTotal : HasResidue 3 ((M : ℚ)*series m) (r : ZMod 3) := by
    rw [series,mul_add]
    simpa using residue_add hnegative hsum
  intro hBad
  change (m : ℤ)^2 ∣ (series m).num at hBad
  have hd3 : (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3
  have hn3 : (3 : ℤ) ∣ (series m).num := (dvd_pow hd3 (by decide)).trans hBad
  have hzero := zero_of_scaled_num hTotal (dvd_mul_of_dvd_right hn3 _) (den_unit_from_num Nat.prime_three hn3 1)
  have hdiv := (ZMod.natCast_eq_zero_iff r 3).mp hzero
  have := Nat.le_of_dvd (by omega : 0 < r) hdiv
  omega

private def nineWeight (j : ℕ) : ZMod 27 :=
  if j=9 then 1 else if j=3 then 3 else if j=6 then 15 else if j%3=1 then 9 else 18

private theorem weight_checked {j : ℕ} (hl : 1 ≤ j) (hu : j ≤ 9) :
    HasResidue 27 ((9 : ℚ)/j) (nineWeight j) := by
  interval_cases j
  · exact ⟨9,1,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨9,2,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨3,1,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨9,4,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨9,5,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨3,2,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨9,7,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨9,8,by decide,by decide,by norm_num,by decide⟩
  · exact ⟨1,1,by decide,by decide,by norm_num,by decide⟩

private theorem two_pow_ternary_27 (d : ℕ) :
    (2 : ZMod 27)^(3^d)=2 ∨ (2 : ZMod 27)^(3^d)=8 ∨ (2 : ZMod 27)^(3^d)=26 := by
  induction d with
  | zero => left; decide
  | succ d ih =>
    rw [pow_succ,pow_mul]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem three_power_residue {a : ℕ} (ha : 2 ≤ a) :
    HasResidue 27 (((3^a : ℕ) : ℚ)*series (3^a)) 9 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := 3^(a-2)
  let n := 3^a
  have hM : 0 < M := by dsimp [M]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hnM : n=M*9 := by
    calc
      n = 3^(a-2+2) := congrArg ((3 : ℕ)^·) (Nat.sub_add_cancel ha).symm
      _ = _ := by rw [pow_add]; rfl
  have hquot : n/M=9 := by rw [hnM,Nat.mul_div_cancel_left _ hM]
  have hnUpper : n < 3^(a+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)
  let y := (2 : ZMod 27)^M
  have hsum : HasResidue 27 ((n : ℚ)*(∑ k ∈ Finset.Icc 1 n, (2 : ℚ)^(k-1)/k))
      (∑ j ∈ Finset.Icc 1 9, (y^j*14)*nineWeight j) := by
    rw [Finset.mul_sum, ← hquot]
    apply residue_sum_multiples hM
    · intro j hj
      have hjlo := (Finset.mem_Icc.mp hj).1
      have hjhi : j ≤ 9 := (Finset.mem_Icc.mp hj).2.trans_eq hquot
      have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hScale : (n : ℚ)*((2 : ℚ)^(M*j-1)/(M*j : ℕ))=(2 : ℚ)^(M*j-1)*(9/j) := by
        rw [hnM]
        push_cast
        field_simp [hM0,hj0]
      rw [hScale]
      apply residue_mul _ (weight_checked hjlo hjhi)
      have hp : (2 : ZMod 27)^(M*j-1)=y^j*14 := by
        rw [power_pred_mod (Nat.mul_pos hM hjlo) (by decide : (2 : ZMod 27)*14=1),pow_mul]
      rw [← hp]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using residue_nat 27 (2^(M*j-1))
    · intro k hk hdiv
      have hklo := (Finset.mem_Icc.mp hk).1
      have hkhi := (Finset.mem_Icc.mp hk).2.trans_lt hnUpper
      have hv : 3 ≤ a-padicValNat 3 k := by
        by_contra! hbad
        apply hdiv
        exact (Nat.pow_dvd_pow 3 (by omega : a-2 ≤ padicValNat 3 k)).trans pow_padicValNat_dvd
      simpa [n] using residue_summand_zero (p:=3) (A:=a) (d:=3) hklo hkhi hv
  have hx : (∑ j ∈ Finset.Icc 1 9, (y^j*14)*nineWeight j) = 10 := by
    rcases two_pow_ternary_27 (a-2) with h | h | h <;> rw [show y=_ from h] <;> decide +kernel
  rw [hx] at hsum
  have hneg : HasResidue 27 ((n : ℚ)*(-1/n)) (-1) := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (n : ℚ)*(-1/n)= -1 by field_simp]
    simpa using residue_neg (residue_nat 27 1)
  change HasResidue 27 ((n : ℚ)*series n) 9
  rw [series,mul_add]
  have ht := residue_add hneg hsum
  rwa [show (-1 : ZMod 27)+10=9 by decide] at ht

private theorem three_power_exclusion {a : ℕ} (ha : 2 ≤ a) :
    ¬ (((3^a : ℕ) : ℤ)^2 ∣ OMA.S_oeis_a332786.a (3^a)) := by
  intro hBad
  let m := (3 : ℕ)^a
  change ((m : ℤ)^2) ∣ (series m).num at hBad
  have hd : 27 ∣ m^2 := by
    change 3^3 ∣ (3^a)^2
    rw [← pow_mul]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hz27 : (27 : ℤ) ∣ (series m).num := (by exact_mod_cast hd : (27 : ℤ) ∣ (m : ℤ)^2).trans hBad
  have hnum : (3 : ℤ) ∣ (series m).num := (by decide : (3 : ℤ) ∣ (27 : ℤ)).trans hz27
  have hden : IsUnit ((series m).den : ZMod 27) := den_unit_from_num Nat.prime_three hnum 3
  have hzero := zero_of_scaled_num (three_power_residue ha) (dvd_mul_of_dvd_right hz27 _) hden
  exact (by decide : (9 : ZMod 27) ≠ 0) hzero

/-- Prime powers of primes at least five. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 5 ≤ p → 2 ≤ e →
  ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e))

/-- Composites coprime to six with at least two distinct prime divisors. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m →
  (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → ¬ ((m : ℤ)^2 ∣ a m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332786.main := by
  intro hPower hMixed m hm hComposite
  by_cases h2 : 2 ∣ m
  · exact even_exclusion (by omega) h2
  by_cases h3 : 3 ∣ m
  · by_cases h : ∃ e : ℕ, m = 3^e
    · obtain ⟨e,rfl⟩ := h
      have he : 2 ≤ e := by
        by_contra! he
        interval_cases e
        · norm_num at hm
        · exact hComposite (by decide)
      exact three_power_exclusion he
    · exact leading_of_odd_nonpower (by omega) h2 h3 h
  by_cases h : ∃ p e : ℕ, p.Prime ∧ m = p^e
  · obtain ⟨p,e,hp,rfl⟩ := h
    have he : 2 ≤ e := by
      by_contra! he
      interval_cases e
      · norm_num at hm
      · exact hComposite (by simpa using hp)
    have hp5 : 5 ≤ p := by
      by_contra! hp5
      have hpDvd : p ∣ p^e := by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ e)
      interval_cases p
      · exact (by decide : ¬ Nat.Prime 0) hp
      · exact (by decide : ¬ Nat.Prime 1) hp
      · exact h2 hpDvd
      · exact h3 hpDvd
      · exact (by decide : ¬ Nat.Prime 4) hp
    exact hPower p e hp hp5 he
  · exact hMixed m hm hComposite h2 h3 h

end OMA.R_oeis_a332786_R1
