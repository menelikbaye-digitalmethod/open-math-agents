import OMAStatements.S_oeis_a241664

namespace OMA.S_oeis_a241664
open Finset

private abbrev Good (n : ℕ) := {x : ZMod n // IsUnit x ∧ IsUnit (x + 1)}

private noncomputable instance goodFintype (n : ℕ) [NeZero n] : Fintype (Good n) :=
  Fintype.ofFinite _

private theorem count_good (n : ℕ) [NeZero n] : schemmel n = Fintype.card (Good n) := by
  classical
  rw [schemmel, ← Fintype.card_coe]
  apply Fintype.card_congr
  let e : ℕ → ZMod n := fun k => k
  have cond (k : ℕ) : IsUnit (e k) ∧ IsUnit (e k + 1) ↔
      Nat.gcd k n = 1 ∧ Nat.gcd (k+1) n = 1 := by
    simp only [e, Nat.coprime_iff_gcd_eq_one, ZMod.isUnit_iff_coprime,
      ← Nat.cast_one (R := ZMod n), ← Nat.cast_add]
  let rep (x : ZMod n) := if x.val = 0 then n else x.val
  have cast_rep (x : ZMod n) : e (rep x) = x := by
    have h := ZMod.natCast_zmod_val x
    by_cases hx : x.val = 0
    · rw [(ZMod.val_eq_zero x).1 hx]; simp [rep, e]
    · rw [show rep x = x.val from if_neg hx]; exact h
  refine {
    toFun := fun ⟨k,hk⟩ => ⟨e k, (cond k).2 (mem_filter.mp hk).2⟩
    invFun := fun ⟨x,hx⟩ => ⟨rep x, mem_filter.mpr ⟨mem_Icc.mpr ?_, (cond _).1 (by rw [cast_rep]; exact hx)⟩⟩
    left_inv := ?_
    right_inv := fun ⟨x,hx⟩ => Subtype.ext (cast_rep x) }
  · have h := ZMod.val_lt x
    dsimp [rep]
    split <;> omega
  · rintro ⟨k,hk⟩
    apply Subtype.ext
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hk).1
    change rep (e k) = k
    by_cases h : k = n
    · simp [h, rep, e]
    · have hh : k < n := by omega
      simp only [rep, e, ZMod.val_natCast, Nat.mod_eq_of_lt hh, if_neg (show k ≠ 0 by omega)]

private theorem schemmel_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) : schemmel (m*n) = schemmel m * schemmel n := by
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  let : NeZero (m*n) := ⟨mul_ne_zero hm hn⟩
  rw [count_good, count_good, count_good, ← Fintype.card_prod]
  let e := ZMod.chineseRemainder h
  have cond (x : ZMod (m*n)) : (IsUnit x ∧ IsUnit (x+1)) ↔
      (IsUnit (e x).1 ∧ IsUnit ((e x).1+1)) ∧
      (IsUnit (e x).2 ∧ IsUnit ((e x).2+1)) := by
    have h₁ : IsUnit (e x) ↔ IsUnit x := isUnit_map_iff e x
    have h₂ : IsUnit (e x + 1) ↔ IsUnit (x+1) := by
      rw [← map_one e, ← map_add, isUnit_map_iff]
    rw [← h₁, ← h₂, Prod.isUnit_iff, Prod.isUnit_iff]
    exact and_and_and_comm
  apply Fintype.card_congr
  refine {
    toFun := fun x => ⟨⟨(e x.val).1, ((cond x.val).mp x.property).1⟩,
      ⟨(e x.val).2, ((cond x.val).mp x.property).2⟩⟩
    invFun := fun (y,z) => ⟨e.symm (y.val,z.val),
      (cond _).mpr (by rw [e.apply_symm_apply]; exact ⟨y.property,z.property⟩)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := ?_ }
  rintro ⟨y,z⟩
  have h := e.apply_symm_apply (y.val,z.val)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem schemmel_pow (p k : ℕ) (hp : p.Prime) :
    schemmel (p^(k+1)) = (p-2) * p^k := by
  classical
  have hpos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  rw [schemmel, ← Fintype.card_coe, ← Fintype.card_fin (p-2), ← Fintype.card_fin (p^k),
    ← Fintype.card_prod]
  apply Fintype.card_congr
  have cond (x : ℕ) : Nat.gcd x (p^(k+1)) = 1 ∧ Nat.gcd (x+1) (p^(k+1)) = 1 ↔
      0 < x % p ∧ x % p < p - 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, ← Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_pow_right_iff (by omega), Nat.coprime_pow_right_iff (by omega),
      Nat.coprime_comm (n := x), Nat.coprime_comm (n := x+1),
      hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero]
    have hlt := Nat.mod_lt x hpos
    have he : (x+1)%p = (x%p+1)%p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
    rw [he]
    by_cases h : x%p+1 < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show x%p+1 = p by omega, Nat.mod_self]
      omega
  have divlt (x : ℕ) (hx : x ≤ p^(k+1)) (hr : 0 < x%p) : x/p < p^k := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    rw [← pow_succ]
    exact lt_of_le_of_ne hx (by
      intro he
      rw [he, pow_succ, Nat.mul_mod_left] at hr
      omega)
  refine {
    toFun := fun ⟨x,hx⟩ =>
      let h := mem_filter.mp hx
      ⟨⟨x%p-1, by have := (cond x).mp h.2; omega⟩,
        ⟨x/p, divlt x (mem_Icc.mp h.1).2 ((cond x).mp h.2).1⟩⟩
    invFun := fun (r,q) => ⟨r.val+1+p*q.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have hr := r.isLt
    have hq := q.isLt
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, ?_⟩, (cond _).mpr ?_⟩
    · rw [pow_succ']
      have hm := Nat.mul_le_mul_left p (show q.val+1 ≤ p^k by omega)
      rw [Nat.mul_add, mul_one] at hm
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r.val+1 < p by omega)]
      omega
  · rintro ⟨x,hx⟩
    apply Subtype.ext
    have h := ((cond x).mp (mem_filter.mp hx).2).1
    change x%p-1+1+p*(x/p) = x
    rw [Nat.sub_add_cancel h, Nat.mod_add_div]
  · rintro ⟨r,q⟩
    have hr := r.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (r.val+1+p*q.val)%p-1 = r.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r.val+1 < p by omega)]
      omega
    · change (r.val+1+p*q.val)/p = q.val
      rw [Nat.mul_comm p q.val, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt (show r.val+1 < p by omega), zero_add]
/-- Assign the same weight to 3, 5, and 7. Larger primes inherit the
weight of their Schemmel image, and weights multiply over prime factors. -/
private def primeWeight (p : ℕ) : ℕ :=
  if p ≤ 7 then 7 else
    ((p-2).primeFactorsList.attach.map fun q => primeWeight q.val).prod
termination_by p
decreasing_by
  have := Nat.le_of_dvd (show 0 < p-2 by omega) (Nat.dvd_of_mem_primeFactorsList q.property)
  omega

private def weight (n : ℕ) : ℕ := (n.primeFactorsList.map primeWeight).prod

private theorem weight_one : weight 1 = 1 := by simp [weight]

private theorem weight_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    weight (m*n) = weight m * weight n := by
  unfold weight
  rw [← List.prod_append, ← List.map_append]
  exact ((Nat.perm_primeFactorsList_mul hm hn).map _).prod_eq

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = primeWeight p := by
  simp [weight, Nat.primeFactorsList_prime hp]

private theorem weight_prime_small {p : ℕ} (hp : p.Prime) (h : p ≤ 7) : weight p = 7 := by
  rw [weight_prime hp, primeWeight, if_pos h]

private theorem weight_prime_large {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    weight p = weight (p-2) := by
  rw [weight_prime hp, primeWeight, if_neg (by omega)]
  unfold weight
  have he := congrArg (List.map primeWeight) (List.attach_map_subtype_val (p-2).primeFactorsList)
  rw [List.map_map] at he
  exact congrArg List.prod he

private theorem weight_pow {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    weight (p^k) = weight p ^ k := by
  induction k with
  | zero => simp [weight_one]
  | succ k ih => rw [pow_succ, weight_mul (pow_ne_zero _ hp) hp, ih, pow_succ]

private theorem weight_bound (n : ℕ) (ho : Odd n) :
    n ≤ weight n ∧ weight n % 6 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : n ≠ 0 := by rcases ho with ⟨k,hk⟩; omega
    by_cases h1 : n = 1
    · subst n; simp [weight_one]
    by_cases hp : n.Prime
    · by_cases hs : n ≤ 7
      · rw [weight_prime_small hp hs]; exact ⟨hs, rfl⟩
      rw [weight_prime_large hp (by omega)]
      have hodd : Odd (n-2) := by
        rcases ho with ⟨k,hk⟩
        exact ⟨k-1, by omega⟩
      obtain ⟨hb,hm⟩ := ih (n-2) (by omega) hodd
      refine ⟨?_,hm⟩
      by_contra! hh
      rcases ho with ⟨k,hk⟩
      have he : weight (n-2) = n-2 := by omega
      have hd : 3 ∣ n := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      rcases (Nat.dvd_prime hp).mp hd with hd | hd <;> omega
    · let p := n.minFac
      have hpp : p.Prime := Nat.minFac_prime h1
      have hp1 := hpp.one_lt
      obtain ⟨q,hq⟩ := Nat.minFac_dvd n
      change n = p*q at hq
      have hq0 : q ≠ 0 := by rintro rfl; simp_all
      have hq1 : q ≠ 1 := by rintro rfl; simp_all
      have hplt : p < n := by
        rw [hq]; exact lt_mul_of_one_lt_right hpp.pos (by omega)
      have hqlt : q < n := by
        rw [hq, mul_comm]; exact lt_mul_of_one_lt_right (by omega) hp1
      have ho' : Odd (p*q) := hq ▸ ho
      obtain ⟨hop,hoq⟩ := Nat.odd_mul.mp ho'
      obtain ⟨hb,hm⟩ := ih p hplt hop
      obtain ⟨hc,ht⟩ := ih q hqlt hoq
      rw [hq, weight_mul hpp.ne_zero hq0]
      refine ⟨Nat.mul_le_mul hb hc, ?_⟩
      rw [Nat.mul_mod, hm, ht]

private theorem weight_discount {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 3 ∣ p-2) : 7*p ≤ 5*weight p := by
  by_cases hs : p ≤ 7
  · rw [weight_prime_small hp hs]
    obtain ⟨_,_⟩ := ho
    obtain ⟨_,_⟩ := h
    omega
  obtain ⟨q,hq⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
  have hodd : Odd (3*q) := by
    rw [← hq]
    rcases ho with ⟨k,hk⟩
    exact ⟨k-1, by omega⟩
  have hb := (weight_bound q (Nat.odd_mul.mp hodd).2).1
  rw [weight_prime_large hp (by omega), hq, weight_mul (by decide) hq0,
    weight_prime_small Nat.prime_three (by decide)]
  omega

private theorem odd_sub_two {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) : Odd (p-2) := by
  rcases ho with ⟨k,hk⟩
  exact ⟨k-1, by omega⟩

private theorem prime_transition {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    weight p = (if 3 ∣ p then 7 else 1) * weight (p-2) := by
  by_cases hs : p ≤ 7
  · have := hp.two_le
    interval_cases p
    · exact (by decide : ¬Odd 2) ho |>.elim
    · rw [weight_prime_small hp (by decide)]
      simp [weight_one]
    · exact (by decide : ¬Odd 4) ho |>.elim
    · rw [weight_prime_small hp (by decide), show 5-2=3 by decide,
        weight_prime_small Nat.prime_three (by decide)]
      decide
    · exact (by decide : ¬Odd 6) ho |>.elim
    · rw [weight_prime_small hp (by decide), show 7-2=5 by decide,
        weight_prime_small Nat.prime_five (by decide)]
      decide
  · have hd : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    rw [weight_prime_large hp (by omega), if_neg hd, one_mul]

private theorem transition (n : ℕ) (ho : Odd n) :
    Odd (schemmel n) ∧ weight n = (if 3 ∣ n then 7 else 1) * weight (schemmel n) ∧
      (3 ∣ schemmel n → 9 ∣ n ∨ ∃ p, p.Prime ∧ p ∣ n ∧ 3 ∣ p-2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact ((by decide : ¬Odd 0) ho).elim
  | one => simp [show schemmel 1 = 1 by decide, weight_one]
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hop : Odd p := (Nat.odd_mul.mp (by rwa [← pow_succ] : Odd (p^k*p))).2
    have hsub := odd_sub_two hp.two_le hop
    have hsub0 : p-2 ≠ 0 := by obtain ⟨j,hj⟩ := hsub; omega
    have h3 : Nat.Prime 3 := Nat.prime_three
    rw [schemmel_pow p k hp]
    refine ⟨hsub.mul (hop.pow), ?_, ?_⟩
    · rw [weight_mul hsub0 (pow_ne_zero _ hp.ne_zero), weight_pow hp.ne_zero,
        weight_pow hp.ne_zero, pow_succ', prime_transition hp hop]
      simp only [h3.prime.dvd_pow_iff_dvd (Nat.succ_ne_zero k)]
      ac_rfl
    · intro hd
      rcases h3.dvd_mul.mp hd with hd | hd
      · exact Or.inr ⟨p, hp, dvd_pow_self p (Nat.succ_ne_zero k), hd⟩
      · cases k with
        | zero => simp at hd
        | succ k =>
          have hdp := (h3.prime.dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp hd
          have he : 3 = p := by
            rcases (Nat.dvd_prime hp).mp hdp with h | h <;> omega
          subst p
          exact Or.inl (Nat.pow_dvd_pow 3 (by omega : 2 ≤ k+1+1))
  | coprime m n hm hn hmn ihm ihn =>
    obtain ⟨hom,hon⟩ := Nat.odd_mul.mp ho
    obtain ⟨hsm,hwm,hdm⟩ := ihm hom
    obtain ⟨hsn,hwn,hdn⟩ := ihn hon
    have hsm0 : schemmel m ≠ 0 := by rcases hsm with ⟨k,hk⟩; omega
    have hsn0 : schemmel n ≠ 0 := by rcases hsn with ⟨k,hk⟩; omega
    have h3 : Nat.Prime 3 := Nat.prime_three
    rw [schemmel_mul m n (by omega) (by omega) hmn]
    refine ⟨hsm.mul hsn, ?_, ?_⟩
    · rw [weight_mul (by omega : m ≠ 0) (by omega : n ≠ 0), weight_mul hsm0 hsn0,
        hwm, hwn]
      simp only [h3.dvd_mul]
      by_cases h₁ : 3 ∣ m <;> by_cases h₂ : 3 ∣ n
      · have h := Nat.dvd_gcd h₁ h₂
        rw [hmn.gcd_eq_one] at h
        omega
      · simp [h₁, h₂, Nat.mul_assoc]
      · simp [h₁, h₂, Nat.mul_left_comm]
      · simp [h₁, h₂]
    · intro hd
      rcases h3.dvd_mul.mp hd with hd | hd
      · rcases hdm hd with h | ⟨p,hp,hpm,hp3⟩
        · exact Or.inl (dvd_mul_of_dvd_left h n)
        · exact Or.inr ⟨p,hp,dvd_mul_of_dvd_left hpm n,hp3⟩
      · rcases hdn hd with h | ⟨p,hp,hpn,hp3⟩
        · exact Or.inl (dvd_mul_of_dvd_right h m)
        · exact Or.inr ⟨p,hp,dvd_mul_of_dvd_right hpn m,hp3⟩

private theorem bound_of_factor {n d : ℕ} (ho : Odd n) (hd : d ∣ n)
    (hb : 49*d ≤ 15*weight d) : 49*n ≤ 15*weight n := by
  obtain ⟨q,rfl⟩ := hd
  obtain ⟨hod,hoq⟩ := Nat.odd_mul.mp ho
  have nonzero {x : ℕ} (hx : Odd x) : x ≠ 0 := by rcases hx with ⟨k,hk⟩; omega
  rw [weight_mul (nonzero hod) (nonzero hoq), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul hb (weight_bound q hoq).1

/-- Two consecutive multiples of 3 force either two factors of 3, or a
factor of 3 together with a prime whose image is divisible by 3. -/
private theorem sharp_bound {n : ℕ} (ho : Odd n) (hd : 3 ∣ n)
    (hs : 3 ∣ schemmel n) : 49*n ≤ 15*weight n := by
  rcases (transition n ho).2.2 hs with h | ⟨p,hp,hpn,hp3⟩
  · apply bound_of_factor ho h
    change 49 * 3^2 ≤ 15 * weight (3^2)
    rw [weight_pow (by decide), weight_prime_small Nat.prime_three (by decide)]
    decide
  · have hpodd : Odd p := by
      obtain ⟨q,hq⟩ := hpn
      exact (Nat.odd_mul.mp (hq ▸ ho)).1
    have hnp : p ≠ 3 := by rintro rfl; omega
    have hc : Nat.Coprime 3 p := Nat.coprime_primes Nat.prime_three hp |>.2 hnp.symm
    apply bound_of_factor ho (hc.mul_dvd_of_dvd_of_dvd hd hpn)
    rw [weight_mul (by decide) hp.ne_zero, weight_prime_small Nat.prime_three (by decide)]
    have := weight_discount hp hpodd hp3
    omega

private theorem schemmel_lt {n : ℕ} (hn : 1 < n) : schemmel n < n := by
  have hcard : (Icc 1 n).card = n := by simp
  apply lt_of_lt_of_eq _ hcard
  rw [schemmel]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _, ?_⟩
  intro h
  have hmem : n ∈ (Icc 1 n).filter (fun k => k.gcd n = 1 ∧ (k+1).gcd n = 1) := by
    rw [h]; simp [show 1 ≤ n by omega]
  have hh := (mem_filter.mp hmem).2.1
  simp at hh
  omega

private theorem weight_steps (fuel n : ℕ) (hn : n ≤ fuel) (ho : Odd n) :
    weight n ≤ 7 ^ steps fuel n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by omega
    exact ((by decide : ¬Odd 0) (h ▸ ho)).elim
  | succ fuel ih =>
    by_cases h : n ≤ 1
    · have h1 : n = 1 := by obtain ⟨k,hk⟩ := ho; omega
      subst n
      simp [steps, weight_one]
    obtain ⟨hs,hw,_⟩ := transition n ho
    have hr := ih (schemmel n) (by have := schemmel_lt (n := n) (by omega); omega) hs
    rw [steps, if_neg h, hw, pow_add, pow_one]
    exact Nat.mul_le_mul (by split <;> decide) hr

/-- An iteration at a number coprime to 3 leaves the weight unchanged,
so its factor of 7 is available in addition to the weight bound. -/
private theorem idle_steps (fuel n : ℕ) (hn : n ≤ fuel) (ho : Odd n) (hn1 : 1 < n)
    (hd : ¬3 ∣ n) : 7 * weight n ≤ 7 ^ steps fuel n := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    obtain ⟨hs,hw,_⟩ := transition n ho
    have hr := weight_steps fuel (schemmel n)
      (by have := schemmel_lt hn1; omega) hs
    rw [if_neg hd, one_mul] at hw
    rw [steps, if_neg (by omega), pow_add, pow_one, hw]
    exact Nat.mul_le_mul_left 7 hr

private theorem bound_steps (fuel n : ℕ) (hn : n ≤ fuel) (ho : Odd n) (hn3 : 3 < n) :
    49*n ≤ 15 * 7 ^ steps fuel n := by
  have hb := (weight_bound n ho).1
  by_cases hd : 3 ∣ n
  · by_cases hds : 3 ∣ schemmel n
    · exact (sharp_bound ho hd hds).trans (Nat.mul_le_mul_left 15 (weight_steps fuel n hn ho))
    · cases fuel with
      | zero => omega
      | succ fuel =>
        obtain ⟨hs,hw,_⟩ := transition n ho
        rw [if_pos hd] at hw
        have hs1 : 1 < schemmel n := by
          by_contra! h
          have he : schemmel n = 1 := by obtain ⟨j,hj⟩ := hs; omega
          rw [he, weight_one, mul_one] at hw
          obtain ⟨j,hj⟩ := ho
          obtain ⟨k,hk⟩ := hd
          omega
        have hr := idle_steps fuel (schemmel n)
          (by have := schemmel_lt (n := n) (by omega); omega) hs hs1 hds
        rw [steps, if_neg (by omega), pow_add, pow_one]
        have hb' : n ≤ 7 ^ steps fuel (schemmel n) := hb.trans (hw ▸ hr)
        omega
  · have hr := idle_steps fuel n hn ho (by omega) hd
    omega

private theorem solve_main : ∀ n : ℕ, 3 < n → Odd n →
    Real.log (49 / 15 * (n : ℝ)) / Real.log 7 ≤ (a n : ℝ) := by
  intro n hn ho
  have hb : 49 * n ≤ 15 * 7 ^ a n := bound_steps n n le_rfl ho hn
  have hr : (49 : ℝ) * n ≤ 15 * 7 ^ a n := by exact_mod_cast hb
  have h : 49 / 15 * (n : ℝ) ≤ 7 ^ a n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 7))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

end OMA.S_oeis_a241664

theorem OMA.solution : type_of% @OMA.S_oeis_a241664.main :=
  OMA.S_oeis_a241664.solve_main
