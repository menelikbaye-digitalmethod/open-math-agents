import OMAStatements.S_mo_308886

/-!
# A shorter Lucas trace and a coprime factor split

Source: Pedja, MathOverflow 308886. Statement: @jarrettbranch. The quadratic
trace identities, the basic Frobenius period, the initial power-of-two order
calculation and the small-cofactor argument are adapted from @KoaOkano,
PR 115072, commit 81b502a489c2bfae5dbe29791d9553455f45e016.
The source question includes an incomplete conic-group approach by Eduardo R. Duarte.

For a passing composite N, each small prime divisor q divides a strictly
lower trace x = P_j(4), where 4pj = N+1 for some odd prime p dividing b.
The linear term of P_p(X) is ±p, so the two cofactors of the tested trace
split N into relatively prime parts. The whole-modulus lower trace case and
the case of a nontrivial split are the two remaining assertions.
-/ 

namespace OMA.R_mo_308886_R2

open OMA.S_mo_308886
open scoped QuadraticAlgebra

theorem cast_trace {R : Type} [CommRing R] {x : ℤ} {a c : R}
    (hs : a + c = (x : R)) (hp : a * c = 1) :
    ∀ i : ℕ, (P i x : R) = a ^ i + c ^ i
  | 0 => by norm_num [P]
  | 1 => by simpa [P] using hs.symm
  | i + 2 => by
    have h1 : a * c ^ (i + 1) = c ^ i := by rw [pow_succ', ← mul_assoc, hp, one_mul]
    have h2 : c * a ^ (i + 1) = a ^ i := by
      rw [pow_succ', ← mul_assoc, mul_comm c a, hp, one_mul]
    rw [P, Int.cast_sub, Int.cast_mul, cast_trace hs hp (i + 1), cast_trace hs hp i, ← hs]
    rw [pow_succ' a (i + 1), pow_succ' c (i + 1)]
    linear_combination h1 + h2

theorem cast_iter {R : Type} [CommRing R] {a c : R}
    (hs : a + c = ((4 : ℤ) : R)) (hp : a * c = 1) (k b i : ℕ) :
    (S k b i : R) = a ^ ((k * b / 2) * (b / 2) * b ^ i) + c ^ ((k * b / 2) * (b / 2) * b ^ i) := by
  induction i with
  | zero =>
    have h := cast_trace hs hp (b / 2)
    have hmul : a ^ (b / 2) * c ^ (b / 2) = 1 := by rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace h.symm hmul, ← pow_mul, ← pow_mul]
    simp [ mul_comm]
  | succ i hi =>
    have hmul : a ^ ((k * b / 2) * (b / 2) * b ^ i) * c ^ ((k * b / 2) * (b / 2) * b ^ i) = 1 := by
      rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace hi.symm hmul, ← pow_mul, ← pow_mul]
    simp [ pow_succ, mul_assoc]

theorem four_index {k b n : ℕ} (hb : Even b) (hn : 2 ≤ n) :
    4 * ((k * b / 2) * (b / 2) * b ^ (n - 2)) = k * b ^ n := by
  obtain ⟨u, hu⟩ := hb.two_dvd
  have hkb : k * b / 2 = k * u := by
    rw [hu, show k * (2 * u) = 2 * (k * u) by ring]
    omega
  have hb2 : b / 2 = u := by omega
  have hpow : b ^ n = b ^ 2 * b ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  rw [ hkb, hb2, hpow]
  calc
    4 * (k * u * u * b ^ (n - 2)) = k * (2 * u) ^ 2 * b ^ (n - 2) := by ring
    _ = k * (b ^ 2 * b ^ (n - 2)) := by rw [← hu, mul_assoc]


theorem quadratic_period {q : ℕ} (hq : q.Prime) (hlarge : 3 < q)
    (a : (QuadraticAlgebra (ZMod q) 3 0)) (ha : a = 2 + (⟨0, 1⟩ : (QuadraticAlgebra (ZMod q) 3 0))) :
    a ^ (q - 1) = 1 ∨ a ^ (q + 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqzero : (q : (QuadraticAlgebra (ZMod q) 3 0)) = 0 := by
    ext <;> simp
  have : CharP ((QuadraticAlgebra (ZMod q) 3 0)) q := (CharP.charP_iff_prime_eq_zero (R := (QuadraticAlgebra (ZMod q) 3 0)) hq).mpr hqzero
  let g : (QuadraticAlgebra (ZMod q) 3 0) := ⟨0, 1⟩
  let c : (QuadraticAlgebra (ZMod q) 3 0) := 2 - g
  let C := algebraMap (ZMod q) ((QuadraticAlgebra (ZMod q) 3 0))
  have hg2 : g ^ 2 = C (3 : ZMod q) := by
    ext <;> norm_num [g, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hac : a * c = 1 := by
    change a * (2 - g) = 1
    rw [show a = 2 + g from ha]
    have hg2' : g ^ 2 = (3 : (QuadraticAlgebra (ZMod q) 3 0)) := by simpa only [C, map_ofNat] using hg2
    linear_combination -hg2'
  obtain ⟨w, hw⟩ := hq.odd_of_ne_two (by omega)
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) hd)
  have hsign : ((3 : ZMod q) ^ w) ^ 2 = 1 := by
    rw [← pow_mul, show w * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  have hgf : g ^ q = g * C ((3 : ZMod q) ^ w) := by
    calc
      g ^ q = g ^ (2 * w + 1) := congrArg (fun e : ℕ => g ^ e) hw
      _ = g * (g ^ 2) ^ w := by rw [pow_succ', pow_mul]
      _ = g * C ((3 : ZMod q) ^ w) := by rw [hg2, map_pow]
  have htwo : (2 : (QuadraticAlgebra (ZMod q) 3 0)) ^ q = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg C (ZMod.pow_card (2 : ZMod q))
  have hF : a ^ q = a ∨ a ^ q = c := by
    rw [show a ^ q = (2 : (QuadraticAlgebra (ZMod q) 3 0)) + g * C ((3 : ZMod q) ^ w) by
      rw [show a = 2 + g from ha, add_pow_char, htwo, hgf]]
    rcases sq_eq_one_iff.mp hsign with he | he
    · left
      rw [he, map_one, mul_one]
      exact ha.symm
    · right
      rw [he, map_neg, map_one, mul_neg, mul_one]
      exact (sub_eq_add_neg _ _).symm
  rcases hF with hf | hf
  · left
    calc
      a ^ (q - 1) = (a ^ (q - 1) * a) * c := by rw [mul_assoc, hac, mul_one]
      _ = a ^ q * c := by rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le]
      _ = 1 := by rw [hf, hac]
  · right
    rw [pow_succ, hf, mul_comm, hac]

theorem prime_order {k b n m t q : ℕ} (hb : Even b) (hn : 2 < n)
    (hm : 3 ≤ m) (ht : 0 < t) (hY : k * b ^ n = 2 ^ m * t)
    (hq : q.Prime) (hqD : q ∣ k * b ^ n - 1)
    (hpass : ((k * b ^ n - 1 : ℕ) : ℤ) ∣ S k b (n - 2)) :
    3 < q ∧ orderOf ((⟨2, 1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) ^ t) = 2 ^ m ∧
    ((⟨2, 1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) ^ t) ^ (2 ^ (m - 1)) = -1 := by
  have hB : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hBpos : 0 < 2 ^ m := by positivity
  have hYpos : 0 < k * b ^ n := hY.symm ▸ Nat.mul_pos hBpos ht
  have h2Y : 2 ∣ k * b ^ n := by
    rw [hY]
    exact dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℕ) (by omega : 1 ≤ m))) t
  have hq2 : 2 < q := by
    have htwo := hq.two_le
    by_contra! he
    have heq : q = 2 := by omega
    rw [heq] at hqD
    obtain ⟨x, hx⟩ := hqD
    obtain ⟨y, hy⟩ := h2Y
    omega
  have hpassq : (q : ℤ) ∣ S k b (n - 2) := (Int.natCast_dvd_natCast.mpr hqD).trans hpass
  have hq3 : 3 < q := by
    by_contra! he
    have heq : q = 3 := by omega
    subst q
    have hsum : (-1 : ZMod 3) + -1 = ((4 : ℤ) : ZMod 3) := by decide
    have hmul : (-1 : ZMod 3) * -1 = 1 := by decide
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    have hneg : (-1 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hz := (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mpr hpassq
    rw [cast_iter hsum hmul, ← two_mul] at hz
    exact (mul_ne_zero htwo (pow_ne_zero _ hneg)) hz
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hq2⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hqzero : (q : (QuadraticAlgebra (ZMod q) 3 0)) = 0 := by ext <;> simp
  have : CharP ((QuadraticAlgebra (ZMod q) 3 0)) q := (CharP.charP_iff_prime_eq_zero (R := (QuadraticAlgebra (ZMod q) 3 0)) hq).mpr hqzero
  let a : (QuadraticAlgebra (ZMod q) 3 0) := ⟨2, 1⟩
  let c : (QuadraticAlgebra (ZMod q) 3 0) := ⟨2, -1⟩
  have ha : a = 2 + (⟨0, 1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) := by ext <;> norm_num [a]
  have hac : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs : a + c = ((4 : ℤ) : (QuadraticAlgebra (ZMod q) 3 0)) := by ext <;> norm_num [a, c]
  have hz := (CharP.intCast_eq_zero_iff ((QuadraticAlgebra (ZMod q) 3 0)) q _).mpr hpassq
  rw [cast_iter hs hac] at hz
  let j := ((k * b / 2) * (b / 2) * b ^ (n - 2))
  change a ^ j + c ^ j = 0 at hz
  have hneg : a ^ (2 * j) = -1 := by
    have hp : a ^ j * c ^ j = 1 := by rw [← mul_pow, hac, one_pow]
    rw [two_mul, pow_add]
    linear_combination a ^ j * hz - hp
  have hpow : (2 : ℕ) ^ m = 4 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m = 2 + (m - 2) by omega]
    rw [pow_add]
    rfl
  have hidx : j = 2 ^ (m - 2) * t := by
    have he : 4 * j = 2 ^ m * t := (four_index hb (by omega)).trans hY
    rw [hpow, mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he
  have hexp : t * 2 ^ (m - 1) = 2 * j := by
    rw [hidx, show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  let z := a ^ t
  have hzneg : z ^ (2 ^ (m - 1)) = -1 := by
    change (a ^ t) ^ (2 ^ (m - 1)) = -1
    rw [← pow_mul, hexp, hneg]
  have hzone : z ^ (2 ^ m) = 1 := by
    rw [show (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ], pow_mul, hzneg]
    norm_num
  have ho : orderOf z = 2 ^ m := by
    have ho' := orderOf_eq_prime_pow (p := 2) (n := m - 1)
      (hzneg.trans_ne (CharP.neg_one_ne_one ((QuadraticAlgebra (ZMod q) 3 0)) q)) (by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using ho'
  exact ⟨hq3,ho,hzneg⟩

theorem no_small_cofactor {B t q : ℕ} (hB : 8 ≤ B) (ht : 0 < t)
    (hq : q.Prime) (hd : q ∣ B * t - 1) (hsq : q ^ 2 ≤ B * t - 1)
    (hc : B ∣ q - 1 ∨ B ∣ q + 1) (hn : ¬ (B * t - 1).Prime) : B ≤ t := by
  by_contra! hlt
  have hprod : B * t < B * B := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hqlo : 2 ≤ q := hq.two_le
  have hqhi : q < B := by
    by_contra! hge
    have hle := (Nat.pow_le_pow_left hge 2).trans hsq
    rw [pow_two] at hle
    omega
  have he : q + 1 = B := by
    rcases hc with hminus | hplus
    · have := Nat.le_of_dvd (by omega : 0 < q - 1) hminus
      omega
    · have := Nat.le_of_dvd (by omega : 0 < q + 1) hplus
      omega
  rw [← he, Nat.add_mul, one_mul, Nat.add_sub_assoc (by omega : 1 ≤ t)] at hd
  have htminus : q ∣ t - 1 := (Nat.dvd_add_iff_right (dvd_mul_right q t)).mpr hd
  have hz : t - 1 = 0 := Nat.eq_zero_of_dvd_of_lt htminus (by omega : t - 1 < q)
  have htone : t = 1 := by omega
  apply hn
  simpa [htone, ← he] using hq

theorem square_root_action {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hq8 : q % 8 = 1 ∨ q % 8 = 7) [Fact q.Prime] :
    ∃ d : (QuadraticAlgebra (ZMod q) 3 0), d ^ 2 = (⟨2,1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) ∧
      ((legendreSym q 3 = 1 ∧ d ^ (q-1) = 1) ∨
       (legendreSym q 3 = -1 ∧ d ^ (q+1) = -1)) := by
  have hqzero : (q : (QuadraticAlgebra (ZMod q) 3 0)) = 0 := by ext <;> simp
  let : CharP ((QuadraticAlgebra (ZMod q) 3 0)) q := (CharP.charP_iff_prime_eq_zero (R := (QuadraticAlgebra (ZMod q) 3 0)) hq).mpr hqzero
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr hq8
  have h2z : (2 : ZMod q) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h))
    omega
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact h2z hr
  set u := r⁻¹
  have hru : (2:ZMod q) * (u*u) = 1 := by
    rw [hr]
    dsimp [u]
    field_simp
  let g : (QuadraticAlgebra (ZMod q) 3 0) := ⟨0,1⟩
  let C := algebraMap (ZMod q) ((QuadraticAlgebra (ZMod q) 3 0))
  let d := C u * (1+g)
  let c := C u * (1-g)
  have hd : d ^ 2 = (⟨2,1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) := by
    ext <;> norm_num [d,C,g,QuadraticAlgebra.algebraMap_eq,pow_two] <;> first | linear_combination 2*hru | linear_combination hru
  have hdc : d * c = -1 := by
    ext <;> norm_num [d,c,C,g,QuadraticAlgebra.algebraMap_eq]
    linear_combination -hru
  have hg2 : g ^ 2 = C 3 := by
    ext <;> norm_num [g,C,pow_two,QuadraticAlgebra.algebraMap_eq]
  have hgf : g ^ q = g * C ((3 : ZMod q) ^ (q/2)) := by
    have hh := hq.odd_of_ne_two (by omega)
    calc
      g ^ q = g ^ (2*(q/2)+1) := by congr 1; omega
      _ = g * (g ^ 2) ^ (q/2) := by rw [pow_succ',pow_mul]
      _ = _ := by rw [hg2,map_pow]
  have hF : d ^ q = C u * (1 + g * C ((legendreSym q 3:ℤ) : ZMod q)) := by
    dsimp only [d]
    rw [mul_pow,add_pow_char,one_pow,hgf,← map_pow, ZMod.pow_card, legendreSym.eq_pow]
    norm_num
  have hthree : ((3:ℤ): ZMod q) ≠ 0 := by
    intro hh
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 q).mp (by norm_cast at hh ⊢))
    omega
  refine ⟨d,hd,?_⟩
  rcases legendreSym.eq_one_or_neg_one q hthree with h | h
  · left
    refine ⟨h,?_⟩
    rw [h] at hF
    have hh : d ^ q = d := by simpa [d] using hF
    have hdunit : IsUnit d := isUnit_of_mul_isUnit_left (y:=c) (hdc ▸ isUnit_neg_one)
    apply hdunit.mul_left_cancel
    rw [mul_one,← pow_succ',Nat.sub_add_cancel hq.one_lt.le,hh]
  · right
    refine ⟨h,?_⟩
    rw [h] at hF
    have hh : d ^ q = c := by simpa [c,sub_eq_add_neg] using hF
    rw [pow_succ',hh,hdc]

theorem prime_conditions {k b n m t q : ℕ} (hb : Even b) (hn : 2 < n)
    (hm : 3 ≤ m) (ht : 0 < t) (hot : Odd t) (hY : k*b^n=2^m*t)
    (hq : q.Prime) (hqD : q ∣ k*b^n-1)
    (hp : ((k*b^n-1:ℕ):ℤ) ∣ S k b (n-2)) :
    q % 3 = 1 ∧ ((2*2^m ∣ q-1) ∨ (2^m ∣ q+1) ∧ ¬ 2*2^m ∣ q+1) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq3,ho,hn1⟩ := prime_order hb hn hm ht hY hq hqD hp
  have q0 : (q:(QuadraticAlgebra (ZMod q) 3 0))=0 := by ext <;> simp
  let : CharP ((QuadraticAlgebra (ZMod q) 3 0)) q := (CharP.charP_iff_prime_eq_zero (R := (QuadraticAlgebra (ZMod q) 3 0)) hq).mpr q0
  let : Fact (2<q) := ⟨by omega⟩
  let a : (QuadraticAlgebra (ZMod q) 3 0) := ⟨2,1⟩
  have ha : a=2+(⟨0,1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) := by ext <;> norm_num [a]
  have h8 : 8 ∣ (2:ℕ)^m := pow_dvd_pow 2 hm
  have h8q : q%8=1 ∨ q%8=7 := by
    rcases quadratic_period hq hq3 a ha with h | h
    · have hh : orderOf (a^t) ∣ q-1 := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow])
      rw [show orderOf (a^t) = 2^m from ho] at hh
      have := h8.trans hh
      omega
    · have hh : orderOf (a^t) ∣ q+1 := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow])
      rw [show orderOf (a^t) = 2^m from ho] at hh
      have := h8.trans hh
      omega
  obtain ⟨d,hda,hcases⟩ := square_root_action hq hq3 h8q
  have hdneg : (d^t)^(2^m) = -1 := by
    have hh : (2:ℕ)^m = 2 * 2^(m-1) := by
      conv_lhs => rw [show m=m-1+1 by omega,pow_succ']
    have he : (d^t)^2 = (d^2)^t := by rw [← pow_mul,← pow_mul,mul_comm t 2]
    rw [hh,pow_mul,he,hda,hn1]
  have hdone : (d^t)^(2^(m+1))=1 := by rw [pow_succ,pow_mul,hdneg]; norm_num
  have hod : orderOf (d^t) = 2^(m+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=m) (hdneg.trans_ne (CharP.neg_one_ne_one ((QuadraticAlgebra (ZMod q) 3 0)) q)) hdone
  have hmod : legendreSym 3 (q:ℤ)=1 → q%3=1 := by
    intro h
    have eq := legendreSym.eq_pow 3 (q:ℤ)
    rw [h] at eq
    norm_num at eq
    have := congrArg ZMod.val eq
    simpa [show (1:ZMod 3).val = 1 by decide] using this.symm
  rcases hcases with ⟨hs,hperiod⟩ | ⟨hs,hperiod⟩
  · have hp1 : orderOf (d^t) ∣ q-1 := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,pow_mul,hperiod,one_pow])
    rw [hod,pow_succ'] at hp1
    have h8' : 8 ∣ q-1 := (h8.trans (dvd_mul_left _ _)).trans hp1
    have hr := legendreSym.quadratic_reciprocity_one_mod_four (p:=q) (q:=3) (by omega) (by decide)
    exact ⟨hmod (by simpa using hr.trans (by simpa using hs)),Or.inl hp1⟩
  · have hminus : (d^t)^(q+1)=-1 := by rw [← pow_mul,mul_comm,pow_mul,hperiod,hot.neg_one_pow]
    have h2 : (d^t)^(2*(q+1))=1 := by rw [mul_comm,pow_mul,hminus]; norm_num
    have hpow := orderOf_dvd_of_pow_eq_one h2
    rw [hod,pow_succ'] at hpow
    have hp1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hpow
    have h8' := h8.trans hp1
    have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=q) (q:=3) (by omega) (by decide)
    refine ⟨hmod (by rw [hr]; simpa using congrArg Neg.neg hs),Or.inr ⟨hp1,?_⟩⟩
    intro h
    have hh : orderOf (d^t) ∣ q+1 := by rwa [hod,pow_succ']
    exact CharP.neg_one_ne_one ((QuadraticAlgebra (ZMod q) 3 0)) q (hminus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))

theorem proper_prime_descent {k b n m t q : ℕ} (hk : 0<k) (hkbound : k<2^n)
    (hb : Even b) (hbpos : 0<b) (hn : 2<n) (hm : 3 ≤ m) (ht : 0<t)
    (hY : k*b^n=2^m*t) (hq : q.Prime) (hd : q  ∣  k*b^n-1)
    (hsq : q^2  ≤  k*b^n-1) (hcomp : ¬(k*b^n-1).Prime)
    (hpass : ((k*b^n-1:ℕ):ℤ)  ∣  S k b (n-2)) :
    ∃ p j : ℕ, p.Prime ∧ Odd p ∧ p ∣ b ∧ 4*p*j=k*b^n ∧ (q:ℤ) ∣ P j 4 := by
  let a : (QuadraticAlgebra (ZMod q) 3 0) := ⟨2,1⟩
  let c : (QuadraticAlgebra (ZMod q) 3 0) := ⟨2,-1⟩
  have ha : a=2+(⟨0,1⟩ : (QuadraticAlgebra (ZMod q) 3 0)) := by ext <;> norm_num [a]
  have hac : a*c=1 := by ext <;> norm_num [a,c,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have hs : a+c=((4:ℤ):(QuadraticAlgebra (ZMod q) 3 0)) := by ext <;> norm_num [a,c]
  obtain ⟨hq3,_,hneg⟩ := prime_order hb hn hm ht hY hq hd hpass
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2<q) := ⟨by omega⟩
  have q0 : (q:(QuadraticAlgebra (ZMod q) 3 0))=0 := by ext <;> simp
  let : CharP ((QuadraticAlgebra (ZMod q) 3 0)) q := (CharP.charP_iff_prime_eq_zero (R := (QuadraticAlgebra (ZMod q) 3 0)) hq).mpr q0
  let J := 2^(m-2)*t
  have hfour : 4*J=k*b^n := by
    have hpow : (2:ℕ)^m = 4*2^(m-2) := by
      conv_lhs => rw [show m=2+(m-2) by omega,pow_add]
      rfl
    rw [hY,hpow,mul_assoc]
  have hnegJ : a^(2*J)=-1 := by
    change a^ (2*(2^(m-2)*t))= -1
    rw [show 2*(2^(m-2)*t) = t*2^(m-1) by rw [show m-1=m-2+1 by omega,pow_succ']; ring,pow_mul]
    exact hneg
  have hfull : (a^k)^(b^n)=1 := by
    rw [← pow_mul,← hfour,show 4*J=2*J*2 by ring,pow_mul,hnegJ]
    norm_num
  have b2 : 2 ≤ b := by obtain ⟨v,hv⟩:=hb; omega
  have B8 : 8 ≤ b^n := le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ n)) (Nat.pow_le_pow_left b2 n)
  have hB : ¬orderOf (a^k) = b^n := by
    intro hg
    have hv : b^n  ∣  q-1 ∨ b^n  ∣  q+1 := by
      rcases quadratic_period hq hq3 a ha with h | h
      · left; rw [← hg]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm,h,one_pow])
      · right; rw [← hg]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm,h,one_pow])
    have bound := no_small_cofactor B8 hk hq (by simpa [mul_comm] using hd)
       (by simpa [mul_comm] using hsq) hv (by simpa [mul_comm] using hcomp)
    exact (not_le_of_gt (hkbound.trans_le (Nat.pow_le_pow_left b2 n))) bound
  obtain ⟨p, hprime, hpB, hkill⟩ : ∃ p:ℕ, p.Prime ∧ p ∣ b^n ∧ (a^k)^(b^n/p)=1 := by
    by_contra! no
    exact hB (orderOf_eq_of_pow_and_pow_div_prime (by positivity) hfull no)
  have haf : (a^k)^(b^n/p)=a^(k*b^n/p) := by
    rw [← pow_mul,Nat.mul_div_assoc k hpB]
  rw [haf] at hkill
  have hp2 : p≠2 := by
    rintro rfl
    have he : k*b^n/2 = 2*J := by omega
    exact CharP.neg_one_ne_one ((QuadraticAlgebra (ZMod q) 3 0)) q (hnegJ.symm.trans (he ▸ hkill))
  have hod := hprime.odd_of_ne_two hp2
  have hpJ : p ∣ J := by
    have hprod : p ∣ 4*J := hfour ▸ dvd_mul_of_dvd_right hpB k
    rcases hprime.dvd_mul.mp hprod with h|h
    · have hf : p ∣ 2 := hprime.dvd_of_dvd_pow (n:=2) h
      exact False.elim (hp2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hf |>.resolve_left hprime.ne_one))
    · exact h
  obtain ⟨j,hj⟩ := hpJ
  have total : 4*p*j=k*b^n := by rw [← hfour,hj]; ring
  have hidx : k*b^n/p=4*j := by rw [← total,show 4*p*j=(4*j)*p by ring,Nat.mul_div_cancel _ hprime.pos]
  rw [hidx] at hkill
  have hsq1 : (a^(2*j))^2=1 := by rw [← pow_mul,show 2*j*2=4*j by ring,hkill]
  have hsub : a^(2*j) = -1 := by
    have hz : (a^(2*j))^p = -1 := by rw [← pow_mul,show 2*j*p=2*J by rw [hj]; ring,hnegJ]
    obtain ⟨v,hv⟩ := hod
    rwa [hv,pow_succ,pow_mul,hsq1,one_pow,one_mul] at hz
  have hpoly : (P j 4 : (QuadraticAlgebra (ZMod q) 3 0)) = 0 := by
    rw [cast_trace hs hac]
    have hr : a^j*c^j=1 := by rw [← mul_pow,hac,one_pow]
    have hi : IsUnit (a^j) := (isUnit_of_mul_isUnit_left (y:=c) (hac ▸ isUnit_one)).pow _
    apply hi.mul_left_cancel
    rw [mul_zero,mul_add,← pow_two,← pow_mul,mul_comm j 2,hsub,hr,neg_add_cancel]
  exact ⟨p,j,hprime,hprime.odd_of_ne_two hp2,hprime.dvd_of_dvd_pow hpB,total,
    (CharP.intCast_eq_zero_iff ((QuadraticAlgebra (ZMod q) 3 0)) q _).mp hpoly⟩

theorem trace_composition (k b n p j : ℕ) (hb : Even b) (hn : 2 ≤ n)
    (h : 4*p*j=k*b^n) : S k b (n-2) = P p (P j 4) := by
  let R := QuadraticAlgebra ℤ 3 0
  let a : R := ⟨2,1⟩
  let c : R := ⟨2,-1⟩
  have hac : a*c=1 := by ext <;> norm_num [R,a,c,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have hs : a+c=((4:ℤ):R) := by ext <;> norm_num [R,a,c]
  have hh := cast_trace hs hac j
  have hp : a^j*c^j=1 := by rw [← mul_pow,hac,one_pow]
  have hi := cast_trace hh.symm hp p
  have ht := cast_iter hs hac k b (n-2)
  have idx : ((k * b / 2) * (b / 2) * b ^ (n-2)) = j*p := by
    have hh' := four_index (k:=k) hb hn
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (hh'.trans (by rw [← h]; ring))
  rw [idx] at ht
  rw [← pow_mul,← pow_mul] at hi
  have eq := congrArg QuadraticAlgebra.re (ht.trans hi.symm)
  simpa [R] using eq

theorem trace_positive (j : ℕ) : 2 ≤ P j 4 ∧ P j 4 < P (j+1) 4 := by
  induction j with
  | zero => norm_num [P]
  | succ j ih =>
    refine ⟨le_trans ih.1 ih.2.le,?_⟩
    rw [P]
    linarith [ih.1,ih.2]

theorem trace_linearization (m : ℕ) (x : ℤ) :
    ∃ u v : ℤ, P (2*m) x = 2*(-1)^m+x^2*u ∧
       P (2*m+1) x = (-1)^m*(2*(m:ℤ)+1)*x+x^2*v := by
  induction m with
  | zero => exact ⟨0,0,by simp [P],by simp [P]⟩
  | succ m ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    let w : ℤ := (-1)^m*(2*(m:ℤ)+1)+x*v-u
    have hw : P (2*(m+1)) x=2*(-1)^(m+1)+x^2*w := by
      rw [show 2*(m+1)=2*m+2 by omega,P,hv,hu,pow_succ]
      dsimp [w]
      ring
    exact ⟨w,x*w-v,hw,by
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,P,show 2*m+1+1=2*(m+1) by omega,hw,hv,pow_succ]
      push_cast
      ring⟩

theorem trace_split {k b n p j : ℕ} (hN : 1 < k*b^n) (hb : Even b) (hn : 2 < n)
    (hprime : p.Prime) (hod : Odd p) (hbdiv : p ∣ b) (htot : 4*p*j=k*b^n)
    (hpass : ((k*b^n-1:ℕ):ℤ) ∣ S k b (n-2)) :
    let N := k*b^n-1
    let x := P j 4
    let y := P p x / x
    N.gcd x.natAbs * N.gcd y.natAbs = N ∧
    (N.gcd x.natAbs).Coprime (N.gcd y.natAbs) := by
  let N := k*b^n-1
  let x := P j 4
  let y := P p x / x
  change N.gcd x.natAbs * N.gcd y.natAbs=N ∧ (N.gcd x.natAbs).Coprime (N.gcd y.natAbs)
  have hx : x ≠ 0 := by have := (trace_positive j).1; dsimp [x]; omega
  obtain ⟨m,hm⟩ := hod
  obtain ⟨_,v,_,hv⟩ := trace_linearization m x
  have hy : y = (-1)^m*(p:ℤ)+x*v := by
    dsimp only [y]
    apply Int.ediv_eq_of_eq_mul_left hx
    rw [hm,hv]
    push_cast
    ring
  have hprod : P p x = x*y := by rw [hy,hm,hv]; push_cast; ring
  have hdN : N ∣ x.natAbs*y.natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd]
    rw [← hprod]
    exact (trace_composition k b n p j hb (by omega) htot) ▸ hpass
  have hcop : (N.gcd x.natAbs).Coprime (N.gcd y.natAbs) := by
    by_contra bad
    obtain ⟨q,hq,hg,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have qN := hg.trans (Nat.gcd_dvd_left N x.natAbs)
    have qx := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right N x.natAbs))
    have qy := Int.natCast_dvd.mpr (hh.trans (Nat.gcd_dvd_right N y.natAbs))
    rw [hy] at qy
    have qpZ := (dvd_add_left (dvd_mul_of_dvd_left qx v)).mp qy
    have qp : q ∣ p := by
      have zz := Int.natCast_dvd.mp qpZ
      simpa [Int.natAbs_mul,Int.natAbs_pow] using zz
    have eq : q=p := (Nat.dvd_prime hprime).mp qp |>.resolve_left hq.ne_one
    have qtotal : q ∣ k*b^n := dvd_mul_of_dvd_right (dvd_pow hbdiv (by omega : n≠0)) k
      |> fun h => eq ▸ h
    have qq : q ∣ 1 := by
      have H : k*b^n=N+1 := by dsimp [N]; omega
      rw [H] at qtotal
      exact (Nat.dvd_add_right qN).mp qtotal
    exact hq.ne_one (Nat.dvd_one.mp qq)
  exact ⟨Nat.dvd_antisymm (hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hdN),hcop⟩

private theorem two_pow_mod_three (s : ℕ) : 2^s % 3 = 1 ∨ 2^s % 3 = 2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases ih with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> decide

private theorem even_pow_mod_three {s : ℕ} (h : Even s) : 2^s % 3 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases two_pow_mod_three k with h | h <;> rw [pow_add, Nat.mul_mod, h]

private theorem positive_size {B q : ℕ} (hB : B % 3 = 1 ∨ B % 3 = 2)
    (hq : q.Prime) (hq3 : q % 3 = 1) (hp : 2*B ∣ q-1) : 6*B+1 ≤ q := by
  obtain ⟨k, hk⟩ := hp
  have hqk : q = 2*B*k+1 := by have := hq.two_le; omega
  have h3 := hq3
  rw [hqk, Nat.add_mod, Nat.mul_mod (2*B) k, Nat.mul_mod 2 B] at h3
  have hk3 : 3 ≤ k := by
    by_contra! hl
    interval_cases k <;> obtain h | h := hB <;> simp [h] at h3 hk <;> have := hq.two_le <;> omega
  calc
    6*B+1 = (2*B)*3+1 := by ring
    _ ≤ (2*B)*k+1 := by gcongr
    _ = q := hqk.symm

private theorem negative_size {B q : ℕ} (h : B ∣ q+1) : B-1 ≤ q := by
  have := Nat.le_of_dvd (by omega : 0 < q+1) h
  omega

private theorem even_negative_size {B q : ℕ} (hB : B%3=1) (hq : q%3=1)
    (h : B ∣ q+1) (h' : ¬2*B ∣ q+1) : 5*B-1 ≤ q := by
  obtain ⟨k,hk⟩ := h
  have hkodd : ¬ 2 ∣ k := by
    rintro ⟨l,hl⟩
    exact h' ⟨l, by rw [hk,hl]; ring⟩
  have h3 : (q+1)%3 = 2 := by omega
  rw [hk, Nat.mul_mod, hB] at h3
  simp at h3
  have hk5 : 5 ≤ k := by omega
  have := Nat.mul_le_mul_left B hk5
  rw [mul_comm B 5, ← hk] at this
  omega

private theorem not_two_negative {B p q N t : ℕ} (hB : 8 ≤ B) (hN : N+1=B*t)
    (hpq : N=p*q) (hp : B∣p+1) (hq : B∣q+1) : False := by
  have pn := (ZMod.natCast_eq_zero_iff (p+1) B).mpr hp
  have qn := (ZMod.natCast_eq_zero_iff (q+1) B).mpr hq
  have nn := (ZMod.natCast_eq_zero_iff (N+1) B).mpr (dvd_of_mul_right_eq t hN.symm)
  push_cast at pn qn nn
  rw [hpq, Nat.cast_mul] at nn
  have pn' : (p : ZMod B) = -1 := by linear_combination pn
  have qn' : (q : ZMod B) = -1 := by linear_combination qn
  rw [pn',qn'] at nn
  have hz : ((2:ℕ) : ZMod B) = 0 := by push_cast; linear_combination nn
  have hh := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 B).mp hz)
  omega

private theorem via_factors {B L N t : ℕ} (hB : 8 ≤ B) (hN : N+1=B*t)
    (hbig : 1 < N) (hcomp : ¬N.Prime) (hL : 6*B+1 ≤ L*L)
    (hfac : ∀ q, q.Prime → q ∣ N → L ≤ q ∧ (6*B+1 ≤ q ∨ B∣q+1)) :
    (6*B+1)*L ≤ N := by
  let l := N.primeFactorsList
  have hp : l.prod = N := Nat.prod_primeFactorsList (by omega)
  have hf : ∀ q ∈ l, q.Prime ∧ L ≤ q ∧ (6*B+1 ≤ q ∨ B∣q+1) := by
    intro q h
    have hpr := Nat.prime_of_mem_primeFactorsList h
    exact ⟨hpr, hfac q hpr (Nat.dvd_of_mem_primeFactorsList h)⟩
  generalize l = l' at hp hf
  match l' with
  | [] => simp at hp; omega
  | [p] =>
    simp at hp
    exact (hcomp (hp ▸ (hf p (by simp)).1)).elim
  | [p,q] =>
    have hpn := hf p (by simp)
    have hqn := hf q (by simp)
    simp at hp
    rw [← hp]
    rcases hpn.2.2 with ha|ha
    · exact Nat.mul_le_mul ha hqn.2.1
    rcases hqn.2.2 with hb|hb
    · rw [mul_comm p q]; exact Nat.mul_le_mul hb hpn.2.1
    exact (not_two_negative hB hN hp.symm ha hb).elim
  | p::q::r::tail =>
    have hpn := (hf p (by simp)).2.1
    have hqn := (hf q (by simp)).2.1
    have hrn := (hf r (by simp)).2.1
    have hd : p*q*r ∣ N := ⟨tail.prod, by simpa [mul_assoc] using hp.symm⟩
    exact le_trans (Nat.mul_le_mul (le_trans hL (Nat.mul_le_mul hpn hqn)) hrn)
      (Nat.le_of_dvd (by omega) hd)

theorem composite_bound {s t N : ℕ} (hs : 3 ≤ s) (ht : Odd t) (hN : N+1 = 2^s*t)
    (hcomp : ¬N.Prime)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ N →
      q%3=1 ∧ (2*(2^s) ∣ q-1 ∨ (2^s ∣ q+1 ∧ ¬2*(2^s) ∣ q+1))) :
    (6*(2^s)+1)*(2^s-1) ≤ N ∧ (Even s → (6*(2^s)+1)*(5*(2^s)-1) ≤ N) := by
  let B := 2^s
  have hB : 8 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have hbig : 1 < N := by
    have nt : t ≠ 0 := by obtain ⟨u, hu⟩ := ht; omega
    have hl : B ≤ B*t := Nat.le_mul_of_pos_right B (by omega)
    change N+1=B*t at hN
    omega
  have bs : 6*B+1 ≤ (B-1)*(B-1) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hB
    rw [hd,show 8+d-1=7+d by omega]
    nlinarith [Nat.zero_le (d*d)]
  have base q hq hd := positive_size (two_pow_mod_three s) hq (hfac q hq hd).1
  constructor
  · apply via_factors hB hN hbig hcomp bs
    intro q hq hd
    rcases (hfac q hq hd).2 with h | h
    · have hp : 6*B+1 ≤ q := base q hq hd h
      exact ⟨by omega, Or.inl hp⟩
    · exact ⟨negative_size h.1, Or.inr h.1⟩
  · intro he
    have hl : B-1 ≤ 5*B-1 := by omega
    apply via_factors hB hN hbig hcomp (le_trans bs (Nat.mul_le_mul hl hl))
    intro q hq hd
    rcases (hfac q hq hd).2 with h | h
    · have hp : 6*B+1 ≤ q := base q hq hd h
      exact ⟨by omega, Or.inl hp⟩
    · exact ⟨even_negative_size (even_pow_mod_three he) (hfac q hq hd).1 h.1 h.2, Or.inr h.1⟩

theorem divisor_residues {N B : ℕ} (hN : 1 < N) (hB : 8 ≤ B) (he : Even B)
    (hf : ∀ q : ℕ, q.Prime → q ∣ N →
      2*B ∣ q-1 ∨ (B ∣ q+1 ∧ ¬ 2*B ∣ q+1)) :
    ∀ d : ℕ, d ∣ N → d ≡ 1 [MOD 2*B] ∨ d ≡ B-1 [MOD 2*B] := by
  have hinv : (B-1)*(B-1) ≡ 1 [MOD 2*B] := by
    obtain ⟨b,hb⟩ := he.two_dvd
    have h : (B-1)*(B-1)=(b-1)*(2*B)+1 := by
      have hb1 : 1 ≤ b := by omega
      have hb2 : 1 ≤ B := by omega
      zify [hb1,hb2] at hb ⊢
      rw [hb]
      ring
    rw [h]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
  have fprime : ∀ q, Nat.Prime q → q ∣ N → q ≡ 1 [MOD 2*B] ∨ q ≡ B-1 [MOD 2*B] := by
    intro q hq hd
    have q2 := hq.two_le
    rcases hf q hq hd with hd | ⟨hd,hnd⟩
    · left
      exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hd).symm
    · right
      obtain ⟨t,ht⟩ := hd
      have odd : Odd t := by
        rw [← Nat.not_even_iff_odd]
        intro he
        obtain ⟨k,hk⟩ := he.two_dvd
        exact hnd ⟨k,by rw [ht,hk]; ring⟩
      obtain ⟨k,hk⟩ := odd
      have eq : q=(2*B)*k+(B-1) := by
        rw [hk] at ht
        have eq : B*(2*k+1)=2*B*k+B := by ring
        omega
      rw [eq]
      simp
  apply induction_on_primes
  · intro h; exfalso; simpa using (show N≠0 by omega) (zero_dvd_iff.mp h)
  · intro _; left; rfl
  · intro p d hp ih hpd
    obtain hp'|hp' := fprime p hp ((dvd_mul_right p d).trans hpd)
    all_goals obtain hd'|hd' := ih ((dvd_mul_left d p).trans hpd)
    · left; simpa using hp'.mul hd'
    · right; simpa using hp'.mul hd'
    · right; simpa using hp'.mul hd'
    · left; exact (hp'.mul hd').trans hinv

theorem divisor_gap {N B : ℕ} (hB : 8 ≤ B)
    (hf : ∀ d : ℕ, d ∣ N → d ≡ 1 [MOD 2*B] ∨ d ≡ B-1 [MOD 2*B]) :
    ∀ u : ℕ, u ∣ N → ∀ v : ℕ, v ∣ N → u<v → u+(B-2) ≤ v := by
  intro u hu v hv huv
  have md (d : ℕ) (hd : d ∣ N) : d%(2*B)=1 ∨ d%(2*B)=B-1 := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<2*B),
      Nat.mod_eq_of_lt (by omega : B-1<2*B)] using hf d hd
  have eu := Nat.mod_add_div u (2*B)
  have ev := Nat.mod_add_div v (2*B)
  rcases lt_trichotomy (u/(2*B)) (v/(2*B)) with h|h|h
  · have ml := Nat.mul_le_mul_left (2*B) h
    rw [Nat.mul_succ] at ml
    rcases md u hu with h|h <;> rcases md v hv with h'|h' <;> omega
  · rw [h] at eu
    rcases md u hu with h|h <;> rcases md v hv with h'|h' <;> omega
  · have ml := Nat.mul_le_mul_left (2*B) h
    rw [Nat.mul_succ] at ml
    rcases md u hu with h|h <;> rcases md v hv with h'|h' <;> omega

theorem nonsquare_of_gap {N B : ℕ} (_hN : 1<N) (hB : 8 ≤ B)
    (gap : ∀ u : ℕ, u ∣ N → ∀ v : ℕ, v ∣ N → u<v → u+(B-2) ≤ v) : ¬IsSquare (N+1) := by
  rintro ⟨x,hx⟩
  have x1 : 1 ≤ x := by
    by_contra! hh
    have hz : x=0 := by omega
    simp [hz] at hx
  have eq : N=(x-1)*(x+1) := by zify [x1] at hx ⊢; nlinarith
  have h := gap (x-1) (eq ▸ dvd_mul_right _ _) (x+1) (eq ▸ dvd_mul_left _ _) (by omega)
  omega

private theorem two_primary {e u : ℕ} (hu : Odd u) :
    (2^e*u).factorization 2 = e := by
  have hu0 : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have hnd : ¬ 2 ∣ u := by obtain ⟨k,hk⟩ := hu; omega
  rw [Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnd, Nat.add_zero]

private theorem power_exponent {s t N x r : ℕ} (hs : 3 ≤ s) (ht : Odd t)
    (he : N+1=2^s*t) (hr : 2 ≤ r) (hx : N+1=x^r)
    (hf : ∀ d, d ∣ N → d ≡ 1 [MOD 2*(2^s)] ∨ d ≡ 2^s-1 [MOD 2*(2^s)]) :
    r=s ∧ x ≡ 2 [MOD 2*(2^s)] := by
  let B := 2^s
  have hB : 8 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  change N+1=B*t at he
  have hx1 : 1 ≤ x := by
    by_contra! hn
    have x0 : x=0 := by omega
    rw [x0, zero_pow (by omega : r≠0)] at hx
    omega
  have hd : x-1 ∣ N := by
    have hh := Nat.sub_one_dvd_pow_sub_one x r
    rw [← hx] at hh
    simpa using hh
  have hres : x ≡ 2 [MOD 2*B] := by
    rcases hf _ hd with h | h
    · simpa only [Nat.sub_add_cancel hx1] using Nat.ModEq.add_right 1 h
    change x-1 ≡ B-1 [MOD 2*B] at h
    have hc : x ≡ B [MOD 2*B] := by
      simpa only [Nat.sub_add_cancel hx1, Nat.sub_add_cancel (by omega : 1 ≤ B)]
        using Nat.ModEq.add_right 1 h
    have hBx : B ∣ x := by
      have := Nat.ModEq.of_dvd (show B ∣ 2*B from dvd_mul_left _ _) hc
      exact Nat.modEq_zero_iff_dvd.mp (this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hBe : 2 ∣ B := by
      simpa only [B,pow_one] using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ s)
    have hd2 : 2*B ∣ x^r :=
      (show 2*B ∣ x^2 by rw [pow_two]; exact Nat.mul_dvd_mul (hBe.trans hBx) hBx).trans
        (pow_dvd_pow x hr)
    rw [← hx, he] at hd2
    obtain ⟨k,hk⟩ := hd2
    rw [show 2*B*k=B*(2*k) by ring] at hk
    have te := Nat.eq_of_mul_eq_mul_left (by omega : 0<B) hk
    obtain ⟨j,hj⟩ := ht
    omega
  have h4 : 4 ∣ 2*B := by
    have hBe : 2 ∣ B := by simpa only [B,pow_one] using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ s)
    exact Nat.mul_dvd_mul_left 2 hBe
  have x4 : x%4=2 := Nat.ModEq.of_dvd h4 hres
  let u := x/2
  have xu : x=2*u := by dsimp [u]; omega
  have hu : Odd u := by dsimp [u]; exact ⟨x/4, by omega⟩
  have eq : 2^r*u^r=2^s*t := by rw [← mul_pow,← xu,← hx,he]
  have ef := congrArg (fun m : ℕ => m.factorization 2) eq
  change (2^r*u^r).factorization 2 = (2^s*t).factorization 2 at ef
  rw [two_primary (hu.pow),two_primary ht] at ef
  exact ⟨ef,hres⟩

theorem perfect_power_rigidity {s t N x r : ℕ} (hs : 3 ≤ s) (ht : Odd t)
    (he : N+1=2^s*t) (hr : 2 ≤ r) (hx : N+1=x^r)
    (hf : ∀ d, d ∣ N → d ≡ 1 [MOD 2*(2^s)] ∨ d ≡ 2^s-1 [MOD 2*(2^s)])
    (hns : ¬ IsSquare (N+1)) :
    r=s ∧ r.Prime ∧ Odd r ∧ x ≡ 2 [MOD 2*(2^s)] := by
  obtain ⟨hrs, hxres⟩ := power_exponent hs ht he hr hx hf
  have hp : r.Prime := by
    by_contra h
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hr).mp h
    have hb2 : 2 ≤ b := by
      by_contra! hsmall
      interval_cases b <;> simp_all
    have hnew : N+1 = (x^a)^b := by rw [← pow_mul,hab,hx]
    have hbs := (power_exponent hs ht he hb2 hnew hf).1
    omega
  have ho : Odd r := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨a,ha⟩
    exact hns ⟨x^a, by rw [hx,ha,pow_add]⟩
  exact ⟨hrs,hp,ho,hxres⟩

/-- The whole modulus divides the shorter trace. The original passing
condition has disappeared, and the index has fallen by a prime at least 5. -/
def H1 : Prop :=
  ∀ k b n s t p j : ℕ, 0 < k → ¬ 3 ∣ k → k < 2^n → 0 < b → Even b →
    ¬ 3 ∣ b → 2 < n → 3 ≤ s → Odd t → k*b^n = 2^s*t →
    p.Prime → Odd p → p ∣ b → 4*p*j = k*b^n →
    let N := k*b^n-1
    let B := 2^s
    (6*B+1)*(B-1) ≤ N → (Even s → (6*B+1)*(5*B-1) ≤ N) →
    (∀ q : ℕ, q.Prime → q ∣ N → q%3 = 1 ∧ (2*B ∣ q-1 ∨ (B ∣ q+1 ∧ ¬ 2*B ∣ q+1))) →
    (∀ u v : ℕ, u ∣ N → v ∣ N → u < v → u+(B-2) ≤ v) →
    ¬IsSquare (N+1) →
    (∀ x r : ℕ, 2 ≤ r → N+1 = x^r → r=s ∧ r.Prime ∧ Odd r ∧ x ≡ 2 [MOD 2*B]) →
    (N:ℤ) ∣ P j 4 → N.Prime

/-- Two proper coprime divisors cannot cover respectively the shorter trace
and its complementary quotient under the proven arithmetic restrictions. -/
def H2 : Prop :=
  ∀ k b n s t p j : ℕ, 0 < k → ¬ 3 ∣ k → k < 2^n → 0 < b → Even b →
    ¬ 3 ∣ b → 2 < n → 3 ≤ s → Odd t → k*b^n = 2^s*t →
    p.Prime → Odd p → p ∣ b → 4*p*j = k*b^n →
    let N := k*b^n-1
    let B := 2^s
    (6*B+1)*(B-1) ≤ N → (Even s → (6*B+1)*(5*B-1) ≤ N) →
    (∀ q : ℕ, q.Prime → q ∣ N → q%3 = 1 ∧ (2*B ∣ q-1 ∨ (B ∣ q+1 ∧ ¬ 2*B ∣ q+1))) →
    (∀ u v : ℕ, u ∣ N → v ∣ N → u < v → u+(B-2) ≤ v) →
    ¬IsSquare (N+1) →
    (∀ x r : ℕ, 2 ≤ r → N+1 = x^r → r=s ∧ r.Prime ∧ Odd r ∧ x ≡ 2 [MOD 2*B]) →
    ∀ g h : ℕ, N = g*h → 1 < g → 1 < h → g.Coprime h →
      (g:ℤ) ∣ P j 4 → ¬(h:ℤ) ∣ P p (P j 4) / P j 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_308886.main := by
  intro whole split k b n hk hk3 hkbound hb0 hb hb3 hn hpass
  let N := k*b^n-1
  have b2 : 2 ≤ b := by obtain ⟨v,hv⟩:=hb; omega
  have b8 : 8 ≤ b^n := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ n)).trans
    (Nat.pow_le_pow_left b2 n)
  have total : 8 ≤ k*b^n := b8.trans (Nat.le_mul_of_pos_left _ hk)
  have Nlarge : 1<N := by dsimp [N]; omega
  have hn1 : N+1=k*b^n := by dsimp [N]; omega
  obtain ⟨s,t,hot,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k*b^n≠0)
  have ht : 0<t := by obtain ⟨u,hu⟩:=hot; omega
  have d8 : 8 ∣ k*b^n := dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hb.two_dvd 3).trans
    (pow_dvd_pow b (by omega : 3 ≤ n))) k
  have hs : 3 ≤ s := by
    by_contra! h
    have odd := hot.not_two_dvd_nat
    rw [he] at d8
    interval_cases s <;> norm_num at d8 <;> omega
  by_contra hcomp
  have hcomp' : ¬N.Prime := hcomp
  have pc (q : ℕ) (hq : q.Prime) (hd : q ∣ N) :=
    prime_conditions hb hn hs ht hot he hq hd hpass
  have sz := composite_bound hs hot (hn1.trans he) hcomp' pc
  have B8 : 8 ≤ (2:ℕ)^s := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hs
  have ev : Even ((2:ℕ)^s) := even_iff_two_dvd.mpr
    (by simpa using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ s))
  have res := divisor_residues Nlarge B8 ev (fun q hq hd => (pc q hq hd).2)
  have gap := divisor_gap B8 res
  have nsp := nonsquare_of_gap Nlarge B8 gap
  have power (x r : ℕ) (hr : 2 ≤ r) (hx : N+1=x^r) := perfect_power_rigidity hs hot (hn1.trans he) hr hx res nsp
  have gap' (u v : ℕ) (hu : u ∣ N) (hv : v ∣ N) := gap u hu v hv
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : N≠1)
  have hdq : q ∣ N := Nat.minFac_dvd N
  have hqsq : q^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp'
  obtain ⟨p,j,hp,hodd,hpb,hpj,hqx⟩ := proper_prime_descent hk hkbound hb hb0 hn hs ht he hq hdq hqsq hcomp' hpass
  have sp := trace_split (by omega : 1 < k*b^n) hb hn hp hodd hpb hpj hpass
  let x := P j 4
  let y := P p x / x
  let g := N.gcd x.natAbs
  let h := N.gcd y.natAbs
  have fac : g*h=N := sp.1
  have cop : g.Coprime h := sp.2
  have qg : q ∣ g := Nat.dvd_gcd hdq (Int.natCast_dvd.mp hqx)
  have g1 : 1<g := by
    have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega : 0<N)
    exact hq.one_lt.trans_le (Nat.le_of_dvd gpos qg)
  have xdiv : (g:ℤ) ∣ P j 4 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  by_cases h1 : h=1
  · have eq : g=N := by simpa [h1] using fac
    have nd : (N:ℤ) ∣ P j 4 := by simpa only [eq] using xdiv
    exact hcomp' (whole k b n s t p j hk hk3 hkbound hb0 hb hb3 hn hs hot he hp hodd hpb hpj
      sz.1 sz.2 pc gap' nsp power nd)
  · have hpos : 0<h := Nat.gcd_pos_of_pos_left _ (by omega : 0<N)
    have ydiv : (h:ℤ) ∣ P p (P j 4)/P j 4 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact split k b n s t p j hk hk3 hkbound hb0 hb hb3 hn hs hot he hp hodd hpb hpj
      sz.1 sz.2 pc gap' nsp power g h fac.symm g1 (by omega) cop xdiv ydiv

end OMA.R_mo_308886_R2
