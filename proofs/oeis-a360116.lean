import OMAStatements.S_oeis_a360116

namespace OMA.P_oeis_a360116

open OMA.S_oeis_a360116
open Nat

private def Root (n : ℕ) {m : ℕ} (x : ZMod m) : Prop := x ^ n + x = 0

private lemma root_zero {n m : ℕ} (hn : n ≠ 0) : Root n (0 : ZMod m) := by
  simp [Root, zero_pow hn]

private lemma root_iff {n m : ℕ} (hn : 2 ≤ n) {x : ZMod m} :
    Root n x ↔ x * (x ^ (n - 1) + 1) = 0 := by
  unfold Root
  rw [mul_add, mul_one, ← _root_.pow_succ', show n - 1 + 1 = n by omega]

private lemma root_unit {n m : ℕ} (hn : 2 ≤ n) (u : (ZMod m)ˣ) :
    Root n (u : ZMod m) ↔ u ^ (n - 1) = -1 := by
  rw [root_iff hn, Units.mul_right_eq_zero, ← eq_neg_iff_add_eq_zero]
  change ((↑(u ^ (n - 1)) : ZMod m) = ↑(-1 : (ZMod m)ˣ)) ↔ _
  exact Units.ext_iff.symm

-- A root modulo a prime power is either zero or a unit.
private lemma local_unit {n p e : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (he : 0 < e)
    {x : ZMod (p ^ e)} (hx : Root n x) : x = 0 ∨ IsUnit x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hu : IsUnit x
  · exact Or.inr hu
  left
  have hpd : p ∣ p ^ e := dvd_pow_self _ he.ne'
  let f : ZMod (p ^ e) →+* ZMod p := ZMod.castHom hpd _
  have hx0 : f x = 0 := by
    have hh : p ∣ x.val := by
      contrapose! hu
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 hu
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hh
  have hy : IsUnit (x ^ (n - 1) + 1) := by
    let y := x ^ (n - 1) + 1
    change IsUnit y
    rw [← ZMod.natCast_zmod_val y]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2
    intro hd
    have hzero : f y = 0 := by
      rw [← ZMod.natCast_zmod_val y, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    have hone : f y = 1 := by simp [y, hx0, zero_pow (show n - 1 ≠ 0 by omega)]
    exact one_ne_zero (hone.symm.trans hzero)
  exact hy.mul_left_eq_zero.mp ((root_iff hn).mp hx)

private lemma unit_card {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]

private lemma local_val {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) :
    padicValNat 2 (Nat.card (ZMod (p ^ e))ˣ) = padicValNat 2 (p - 1) := by
  have hnd : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  rw [unit_card hp he, padicValNat.mul (pow_ne_zero _ hp.ne_zero)
    (Nat.sub_ne_zero_of_lt hp.one_lt)]
  have hz : padicValNat 2 (p ^ (e - 1)) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    exact fun h => hnd (Nat.prime_two.dvd_of_dvd_pow h)
  simp [hz]

private lemma neg_unit_order {m : ℕ} (hm : 2 < m) :
    orderOf (-1 : (ZMod m)ˣ) = 2 := by
  rw [← orderOf_injective (Units.coeHom (ZMod m)) Units.coeHom_injective]
  change orderOf (-1 : ZMod m) = 2
  have h : (-1 : ZMod m) ≠ 1 := by
    intro h
    have h' : (2 : ZMod m) = 0 := by linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h')
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) hd)
  have : NeZero m := ⟨by omega⟩
  exact orderOf_eq_prime (by simp) (by simpa using h)

-- The valuation bound forces every root at an odd prime power to vanish.
private lemma odd_local_zero {n p e : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (he : 0 < e) (hg : padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1))
    {x : ZMod (p ^ e)} (hx : Root n x) : x = 0 := by
  rcases local_unit hn hp he hx with h | ⟨u, rfl⟩
  · exact h
  exfalso
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm : 2 < p ^ e := hp2.trans_le (Nat.le_self_pow he.ne' p)
  have ho : orderOf (u ^ (n - 1)) = 2 := by rw [(root_unit hn u).mp hx, neg_unit_order hm]
  have hk : n - 1 ≠ 0 := by omega
  have hd := orderOf_dvd_natCard u
  have hdiv := Nat.gcd_dvd_left (orderOf u) (n - 1)
  have heq : orderOf u = 2 * (orderOf u).gcd (n - 1) := by
    rw [orderOf_pow] at ho
    rw [← ho, Nat.div_mul_cancel hdiv]
  have hpos : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hgp : (orderOf u).gcd (n - 1) ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega))
  have hval : padicValNat 2 (orderOf u) = 1 + padicValNat 2 ((orderOf u).gcd (n - 1)) := by
    conv_lhs => rw [heq]
    rw [padicValNat.mul (by decide) hgp, padicValNat_self]
  have H {a b : ℕ} (hb : b ≠ 0) (hab : 2 ^ padicValNat 2 a ∣ b) :
      padicValNat 2 a ≤ padicValNat 2 b :=
    (pow_dvd_iff_le_padicValNat (by decide) hb).1 hab
  have hpow := (pow_dvd_iff_le_padicValNat (p := 2) (by decide) hpos).2
    (le_refl (padicValNat 2 (orderOf u)))
  have hc : padicValNat 2 (orderOf u) ≤ padicValNat 2 (n - 1) := by
    have hc' := H (Nat.card_pos (α := (ZMod (p ^ e))ˣ)).ne' (hpow.trans hd)
    rw [local_val hp hp2.ne' he] at hc'
    exact hc'.trans hg
  have hle := H hgp (Nat.dvd_gcd hpow ((pow_dvd_iff_le_padicValNat (by decide) hk).2 hc))
  omega


private lemma odd_local_exists {n p e : ℕ} (hn : 2 ≤ n) (hkEven : Even (n - 1)) (hp : p.Prime) (hp2 : 2 < p)
    (he : 0 < e) (hb : padicValNat 2 (n - 1) < padicValNat 2 (p - 1)) :
    ∃ x : ZMod (p ^ e), x ≠ 0 ∧ Root n x ∧ Root n (-x) ∧ x ≠ -x := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2.ne' e
  let k := n - 1
  let s := padicValNat 2 k
  let d := 2 ^ (s + 1)
  have hk : k ≠ 0 := by dsimp [k]; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (p ^ e))ˣ)
  have hd : d ∣ orderOf g := by
    rw [hg]
    apply (pow_dvd_iff_le_padicValNat (by decide) Nat.card_pos.ne').2
    rw [local_val hp hp2.ne' he]
    exact hb
  -- Raising this element to the exponent k gives the nonidentity involution.
  let u := g ^ (orderOf g / d)
  have hdu : orderOf u = d := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  have hnDiv : ¬ d ∣ k := by
    simp [d, pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hk, s]
  have h2Div : d ∣ k * 2 := by
    have h := (pow_dvd_iff_le_padicValNat (p := 2) (by decide) hk).2 (le_refl s)
    simpa [d, _root_.pow_succ] using mul_dvd_mul_right h 2
  have hu1 : u ^ k ≠ 1 := by simpa [← orderOf_dvd_iff_pow_eq_one, hdu] using hnDiv
  have hu2 : (u ^ k) ^ 2 = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hdu]
    exact h2Div
  have hm : 2 < p ^ e := hp2.trans_le (Nat.le_self_pow he.ne' p)
  have hneg := neg_unit_order hm
  have : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.mpr (by omega)
  have hneg1 : (-1 : (ZMod (p ^ e))ˣ) ≠ 1 := by
    intro hh
    rw [hh, orderOf_one] at hneg
    omega
  let S := (Finset.univ : Finset (ZMod (p ^ e))ˣ).filter (fun v => v ^ 2 = 1)
  have hS : S.card ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide)
  have hsub : ({1, -1} : Finset (ZMod (p ^ e))ˣ) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [S]
  have hEq := Finset.eq_of_subset_of_card_le hsub (by simpa [hneg1.symm] using hS)
  have huMem : u ^ k ∈ ({1, -1} : Finset (ZMod (p ^ e))ˣ) := by
    rw [hEq]
    simp [S, hu2]
  have hu : u ^ k = -1 := by simpa [hu1] using huMem
  refine ⟨u, Units.ne_zero u, (root_unit hn u).2 hu, ?_, ?_⟩
  · exact (root_unit hn (-u)).2 (by simpa [hkEven.neg_pow] using hu)
  · intro hh
    apply hneg1
    apply mul_right_cancel (b := u)
    apply Units.ext
    simpa using hh.symm

private lemma even_local {n e : ℕ} (hn : 2 ≤ n) (hev : Even n) (he : 0 < e)
    {x : ZMod (2 ^ e)} (hx : Root n x) : x = 0 ∨ x = -1 := by
  rcases local_unit hn Nat.prime_two he hx with h | ⟨u, rfl⟩
  · exact Or.inl h
  right
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have hk : Odd (n - 1) := by
    rw [Nat.odd_iff]
    have := Nat.even_iff.mp hev
    omega
  have hpow : (-u) ^ (n - 1) = 1 := by
    rw [hk.neg_pow, (root_unit hn u).mp hx, neg_neg]
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hc := orderOf_dvd_natCard (-u)
  rw [unit_card Nat.prime_two he] at hc
  simp only [Nat.reduceSub, mul_one] at hc
  have hcop : (n - 1).Coprime (2 ^ (e - 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hk))).symm.pow_right _
  have hu : -u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hc))
  have h := congrArg (fun v : (ZMod (2 ^ e))ˣ => (v : ZMod (2 ^ e))) hu
  simpa using congrArg Neg.neg h


private lemma root_cast {n c : ℕ} : Root n (c : ZMod n) ↔ n ∣ c ^ n + c := by
  unfold Root
  rw [← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma three_roots {n : ℕ} (hn : 2 ≤ n) {x y z : ZMod n}
    (hx : Root n x) (hy : Root n y) (hz : Root n z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 2 < a333570 n := by
  have : NeZero n := ⟨by omega⟩
  have hm (v : ZMod n) (hv : Root n v) :
      v.val ∈ (Finset.range n).filter (fun c => n ∣ c ^ n + c) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt v), root_cast.mp ?_⟩
    rwa [ZMod.natCast_zmod_val]
  have hsub : ({x.val, y.val, z.val} : Finset ℕ) ⊆ _ :=
    Finset.insert_subset (hm x hx) (Finset.insert_subset (hm y hy) (Finset.singleton_subset_iff.mpr (hm z hz)))
  have hi := ZMod.val_injective n
  have h := Finset.card_le_card hsub
  simp [hi.ne hxy, hi.ne hxz, hi.ne hyz] at h
  exact h

private lemma few_roots {n : ℕ} (b : ZMod n)
    (h : ∀ x : ZMod n, Root n x → x = 0 ∨ x = b) : a333570 n ≤ 2 := by
  have hsub : (Finset.range n).filter (fun c => n ∣ c ^ n + c) ⊆ {0, b.val} := by
    intro c hc
    obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hc
    have he := h c (root_cast.mpr hd)
    have hv := ZMod.val_natCast_of_lt (Finset.mem_range.mp hc)
    rcases he with he | he
    · rw [he, ZMod.val_zero] at hv
      simp [← hv]
    · rw [he] at hv
      simp [← hv]
  exact (Finset.card_le_card hsub).trans (by by_cases h0 : b.val = 0 <;> simp [h0, Ne.symm])

private lemma two_lt_prime_of_dvd_odd {n p : ℕ} (ho : Odd n) (hp : p.Prime)
    (hd : p ∣ n) : 2 < p := by
  have := hp.two_le
  by_contra! hle
  have heq : p = 2 := by omega
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (heq ▸ hd))

private lemma odd_root_zero {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hg : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1))
    (x : ZMod n) (hx : Root n x) : x = 0 := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  apply (ZMod.val_injective n)
  rw [ZMod.val_zero]
  apply Nat.eq_zero_of_dvd_of_lt _ (ZMod.val_lt x)
  by_cases hv : x.val = 0
  · simp [hv]
  apply (Nat.factorization_le_iff_dvd hn0 hv).1
  intro p
  by_cases hp : p ∈ n.primeFactors
  · obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 := two_lt_prime_of_dvd_odd ho hpp hpd
    have he := Nat.Prime.factorization_pos_of_dvd hpp hn0 hpd
    have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    let f : ZMod n →+* ZMod (p ^ n.factorization p) := ZMod.castHom hd _
    have hr : Root n (f x) := by
      simpa [Root] using congrArg f hx
    have hzero := odd_local_zero hn hpp hp2 he (hg p hp) hr
    rw [← ZMod.natCast_zmod_val x, map_natCast] at hzero
    exact (hpp.pow_dvd_iff_le_factorization hv).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero)
  · have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [he]

private lemma root_neg_one {n m : ℕ} (hev : Even n) : Root n (-1 : ZMod m) := by
  simp [Root, hev.neg_pow]

private lemma crt_three {n m q : ℕ} (hn : 2 ≤ n) (hd : m * q = n) (hc : m.Coprime q)
    {x y z : ZMod m × ZMod q}
    (hx : Root n x.1 ∧ Root n x.2) (hy : Root n y.1 ∧ Root n y.2)
    (hz : Root n z.1 ∧ Root n z.2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 2 < a333570 n := by
  subst n
  let f := ZMod.chineseRemainder hc
  have hr (v : ZMod m × ZMod q) (hv : Root (m * q) v.1 ∧ Root (m * q) v.2) :
      Root (m * q) (f.symm v) := by
    apply f.injective
    simp only [map_add, map_pow, RingEquiv.apply_symm_apply, map_zero]
    exact Prod.ext hv.1 hv.2
  exact three_roots hn (hr x hx) (hr y hy) (hr z hz)
    (f.symm.injective.ne hxy) (f.symm.injective.ne hxz) (f.symm.injective.ne hyz)

-- For even n the odd part is 1 exactly when both sides of the equivalence hold.
private lemma split_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    (∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) ↔
      a333570 n ≤ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hd2 : 2 ∣ n := even_iff_two_dvd.mp hev
  let e := n.factorization 2
  let q := n / 2 ^ e
  have he : 0 < e := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 hd2
  have hdecomp : 2 ^ e * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc : (2 ^ e).Coprime q := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left _
  have hv : padicValNat 2 (n - 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [← even_iff_two_dvd]
    have hh := Nat.even_iff.mp hev
    rw [Nat.even_iff]
    omega
  have hqpos : 0 < q := Nat.ordCompl_pos 2 hn0
  by_cases hq : q = 1
  · have hh : 2 ^ e = n := by simpa [hq] using hdecomp
    have hg : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1) := by
      rw [← hh, Nat.primeFactors_prime_pow he.ne' Nat.prime_two]
      simp
    refine iff_of_true hg (few_roots (-1) ?_)
    exact (congrArg (fun m => ∀ x : ZMod m, Root n x → x = 0 ∨ x = -1) hh).mp
      (fun _ => even_local hn hev he)
  · have hq1 : 1 < q := by omega
    have hnq : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hn0
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hq
    have hp2 : p ≠ 2 := fun hh => hnq (hh ▸ hpd)
    have hpn : p ∣ n := hdecomp ▸ dvd_mul_of_dvd_right hpd _
    have hval : 1 ≤ padicValNat 2 (p - 1) := by
      apply (pow_dvd_iff_le_padicValNat (by decide) (Nat.sub_ne_zero_of_lt hp.one_lt)).1
      rw [pow_one, ← even_iff_two_dvd, Nat.even_iff]
      have := hp.eq_two_or_odd.resolve_left hp2
      omega
    refine iff_of_false (fun hh => ?_) (not_le_of_gt ?_)
    · have := hh p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
      omega
    · have : Nontrivial (ZMod (2 ^ e)) := ZMod.nontrivial_iff.mpr (by
        have := Nat.le_self_pow he.ne' 2
        omega)
      have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
      have hzero {m : ℕ} : Root n (0 : ZMod m) := root_zero hn0
      have hneg {m : ℕ} : Root n (-1 : ZMod m) := root_neg_one hev
      refine crt_three hn hdecomp hc
        (x := (0, 0)) (y := (-1, 0)) (z := (0, -1))
        ⟨hzero, hzero⟩ ⟨hneg, hzero⟩ ⟨hzero, hneg⟩ ?_ ?_ ?_
      · exact fun h => neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h).symm
      · exact fun h => neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd h).symm
      · exact fun h => neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)

private lemma split_odd {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    (∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) ↔
      a333570 n ≤ 2 := by
  classical
  by_cases hg : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)
  · exact iff_of_true hg (few_roots 0 fun x hx => Or.inl (odd_root_zero hn ho hg x hx))
  refine iff_of_false hg (not_le_of_gt ?_)
  push Not at hg
  obtain ⟨p, hp, hb⟩ := hg
  obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hp2 := two_lt_prime_of_dvd_odd ho hpp hpd
  let e := n.factorization p
  let q := n / p ^ e
  have he : 0 < e := Nat.Prime.factorization_pos_of_dvd hpp hn0 hpd
  have hdecomp : p ^ e * q = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : (p ^ e).Coprime q := (Nat.coprime_ordCompl hpp hn0).pow_left _
  have hk : Even (n - 1) := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨x, hx0, hx, hxneg, hxn⟩ := odd_local_exists hn hk hpp hp2 he hb
  have hzero {m : ℕ} : Root n (0 : ZMod m) := root_zero hn0
  refine crt_three hn hdecomp hc
    (x := (0, 0)) (y := (x, 0)) (z := (-x, 0))
    ⟨hzero, hzero⟩ ⟨hx, hzero⟩ ⟨hxneg, hzero⟩ ?_ ?_ ?_
  · exact fun h => hx0 (congrArg Prod.fst h).symm
  · exact fun h => neg_ne_zero.mpr hx0 (congrArg Prod.fst h).symm
  · exact fun h => hxn (congrArg Prod.fst h)

end OMA.P_oeis_a360116

open OMA.S_oeis_a360116 OMA.P_oeis_a360116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360116.main := by
  classical
  intro n hn
  have h := (Nat.even_or_odd n).elim (split_even hn) (split_odd hn)
  simp only [a, h]
