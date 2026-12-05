import OMAReductions.R_oeis_a302987_R3

/-! Classify every prime power index at once by studying the local orders.
A prime factor q of m whose order is one must be 5, which occurs only once.
Reducing modulo the prime dividing the order forces that prime to be 3.
Repeating modulo 9 forces the order itself to be 3. -/
namespace PrimePowerPeriodProof
open OMA.S_oeis_a302987
private theorem periodic_powers {M : Type*} [Monoid M] {x : M} {d a b : ℕ}
    (period : x ^ d = 1) (matchExp : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have reduce (k : ℕ) : x ^ k = x ^ (k % d) := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [reduce a, reduce b]
  exact congrArg (fun k => x ^ k) matchExp

private noncomputable def period (m : ℕ) := orderOf (-9 : ZMod m)

private def GoodHalf (m : ℕ) : Prop := 5 ≤ m ∧ Odd m ∧ m ∣ 9^(m-2)+1

private theorem period_dvd {m : ℕ} (good : GoodHalf m) : period m ∣ m-2 := by
  obtain ⟨hm,odd,hit⟩ := good
  have od : Odd (m-2) := by rw [Nat.odd_iff] at odd ⊢; omega
  apply orderOf_dvd_of_pow_eq_one
  rw [od.neg_pow]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  linear_combination -z

private theorem good_fiber {m : ℕ} (good : GoodHalf m) :
    Odd (period m) ∧ m ∣ 9^(period m)+1 := by
  have om := good.2.1
  have large := good.1
  have od : Odd (m-2) := by rw [Nat.odd_iff] at om ⊢; omega
  obtain ⟨t,ht⟩ := period_dvd good
  rw [ht] at od
  have odd := (Nat.odd_mul.mp od).1
  refine ⟨odd,?_⟩
  have eq := pow_orderOf_eq_one (-9 : ZMod m)
  change (-9 : ZMod m)^(period m)=1 at eq
  rw [odd.neg_pow] at eq
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -eq

private lemma no25_good {m : ℕ} (good : GoodHalf m) : ¬25 ∣ m := by
  intro hd
  obtain ⟨hm,om,div⟩ := good
  have f : 5 ∣ m := (by decide : 5 ∣ 25).trans hd
  have e : m-2 ≡ 3 [MOD 10] := by rw [Nat.odd_iff] at om; unfold Nat.ModEq; omega
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans div)
  push_cast at h
  rw [periodic_powers (x:=(9:ZMod 25)) (d:=10) (by decide) e] at h
  exact (by decide : (9:ZMod 25)^3+1≠0) h

private lemma local_order {m q : ℕ} (good : GoodHalf m) (qp : q.Prime) (qd : q ∣ m) :
    orderOf (-9 : ZMod q) ∣ period m ∧ orderOf (-9 : ZMod q) ∣ q-1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  have er := congrArg (ZMod.castHom qd (ZMod q)) (pow_orderOf_eq_one (-9 : ZMod m))
  change (ZMod.castHom qd (ZMod q)) ((-9 : ZMod m)^(period m))= _ at er
  simp only [map_pow,map_neg,map_ofNat,map_one] at er
  have pos : 0<period m := by
    apply Nat.pos_of_dvd_of_pos (period_dvd good)
    have := good.1
    omega
  have nz : (-9 : ZMod q)≠0 := by
    rintro zero
    rw [zero,zero_pow pos.ne'] at er
    exact zero_ne_one er
  exact ⟨orderOf_dvd_of_pow_eq_one er,ZMod.orderOf_dvd_card_sub_one nz⟩

private lemma all_one {t d : ℕ} (nt : t ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ t → q ≡ 1 [MOD d]) :
    t ≡ 1 [MOD d] := by
  have prod (L : List ℕ) (hp : ∀ q ∈ L, q ≡ 1 [MOD d]) : L.prod ≡ 1 [MOD d] := by
    induction L with
    | nil => rfl
    | cons q tail ih =>
      simpa only [List.prod_cons,Nat.one_mul] using (hp q (List.mem_cons_self ..)).mul
        (ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)))
  simpa only [Nat.prod_primeFactorsList nt] using prod t.primeFactorsList
    (fun q hq => h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))

private lemma mod_one_or_five {m d : ℕ} (good : GoodHalf m)
    (hyp : ∀ q : ℕ, q.Prime → q ∣ m → q=5 ∨ q ≡ 1 [MOD d]) :
    m ≡ 1 [MOD d] ∨ m ≡ 5 [MOD d] := by
  have big := good.1
  by_cases f : 5 ∣ m
  · obtain ⟨t,ht⟩ := f
    have nt : t≠0 := by omega
    have no5 : ¬5 ∣ t := by
      intro ft
      apply no25_good good
      obtain ⟨w,hw⟩ := ft
      exact ⟨w,by rw [ht,hw]; ring⟩
    have one := all_one (d:=d) nt (fun q qp qd => (hyp q qp (qd.trans (ht ▸ dvd_mul_left t 5))).resolve_left
      (fun eq => no5 (eq ▸ qd)))
    exact Or.inr (by simpa [ht] using one.mul_left 5)
  · exact Or.inl (all_one (by omega) (fun q qp qd => (hyp q qp qd).resolve_left (fun eq => f (eq ▸ qd))))

private lemma factor_of_period_one {q : ℕ} (qp : q.Prime) (odd : q≠2) (h : (-9:ZMod q)=1) : q=5 := by
  have ten : (10:ZMod q)=0 := by linear_combination -h
  have dv := (ZMod.natCast_eq_zero_iff 10 q).mp ten
  rcases qp.dvd_mul.mp (show q ∣ 2*5 from dv) with two | five
  · exact (odd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp two)).elim
  · exact (Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp five

private lemma factor_of_period_three {q : ℕ} (qp : q.Prime) (odd : q≠2) (h : (-9:ZMod q)^3=1) :
    q=5 ∨ q ≡ 1 [MOD 9] := by
  have seven : (730:ZMod q)=0 := by linear_combination -h
  have dv := (ZMod.natCast_eq_zero_iff 730 q).mp seven
  rcases qp.dvd_mul.mp (show q ∣ 2*(5*73) from dv) with two | rest
  · exact (odd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp two)).elim
  rcases qp.dvd_mul.mp rest with five | sev
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp five)
  · have eq := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 73)).mp sev
    subst q
    exact Or.inr (by decide)

private lemma five_or_365 {m : ℕ} (good : GoodHalf m) (D : ℕ) (pD : period m=D)
    (hD : D=1 ∨ D=3) : m=5 ∨ m=365 := by
  obtain ⟨_,md⟩ := good_fiber good
  have dm := period_dvd good
  rw [pD] at md dm
  have big := good.1
  have odd := good.2.1
  rcases hD with rfl | rfl
  · have dd : m ∈ (10:ℕ).divisors := Nat.mem_divisors.mpr ⟨md,by decide⟩
    exact (by decide : ∀ k ∈ (10:ℕ).divisors, 5 ≤ k → Odd k → k=5 ∨ k=365) m dd big odd
  · have dd : m ∈ (730:ℕ).divisors := Nat.mem_divisors.mpr ⟨md,by decide⟩
    exact (by decide : ∀ k ∈ (730:ℕ).divisors, 5 ≤ k → Odd k → 3 ∣ k-2 → k=5 ∨ k=365) m dd big odd dm

/-- Beyond half moduli 5 and 365, the minimal period has at least two
different prime factors. This rules out all prime powers simultaneously. -/
theorem classify_pure_period {m : ℕ} (good : GoodHalf m)
    (pure : period m=1 ∨ IsPrimePow (period m)) : m=5 ∨ m=365 := by
  rcases pure with one | primepow
  · exact five_or_365 good 1 one (Or.inl rfl)
  obtain ⟨r,k,rp,kp,eq⟩ := (isPrimePow_nat_iff _).mp primepow
  have big := good.1
  have om := good.2.1
  have rdiv : r ∣ m-2 := (dvd_pow_self r kp.ne').trans (eq ▸ period_dvd good)
  have rm : m ≡ 2 [MOD r] := ((Nat.modEq_iff_dvd' (by omega : 2 ≤ m)).mpr rdiv).symm
  have classes := mod_one_or_five (d:=r) good (by
    intro q qp qd
    by_cases qr : r ∣ q-1
    · exact Or.inr ((Nat.modEq_iff_dvd' qp.one_le).mpr qr).symm
    have ⟨ou,oq⟩ := local_order good qp qd
    rw [← eq] at ou
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow rp).mp ou
    have j0 : j=0 := by
      by_contra! nj
      exact qr ((dvd_pow_self r nj).trans (hj ▸ oq))
    have one := orderOf_eq_one_iff.mp (by simp only [hj,j0,pow_zero] : orderOf (-9:ZMod q)=1)
    exact Or.inl (factor_of_period_one qp (fun e => om.not_two_dvd_nat (e ▸ qd)) one))
  have three : r=3 := by
    rcases classes with a | b
    · have d := (Nat.modEq_iff_dvd' (by decide : 1≤2)).mp (a.symm.trans rm)
      exact (rp.not_dvd_one d).elim
    · have d := (Nat.modEq_iff_dvd' (by decide : 2≤5)).mp (rm.symm.trans b)
      exact (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp d
  subst r
  have k1 : k=1 := by
    by_contra! notone
    have kn : 2≤k := by omega
    have nine : 9 ∣ period m := eq ▸ pow_dvd_pow 3 kn
    have m9 := ((Nat.modEq_iff_dvd' (by omega : 2 ≤ m)).mpr (nine.trans (period_dvd good))).symm
    have classes9 := mod_one_or_five (d:=9) good (by
      intro q qp qd
      by_cases qr : 9 ∣ q-1
      · exact Or.inr ((Nat.modEq_iff_dvd' qp.one_le).mpr qr).symm
      have ⟨ou,oq⟩ := local_order good qp qd
      rw [← eq] at ou
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ou
      have js : j≤1 := by
        by_contra! more
        exact qr ((pow_dvd_pow 3 (by omega : 2≤j)).trans (hj ▸ oq))
      have d3 : orderOf (-9:ZMod q) ∣ 3 := hj ▸ (show 3^j ∣ 3^1 from pow_dvd_pow _ js)
      exact factor_of_period_three qp (fun e => om.not_two_dvd_nat (e ▸ qd)) (orderOf_dvd_iff_pow_eq_one.mp d3))
    rcases classes9 with a | b
    · exact (by decide : ¬ 1 ≡ 2 [MOD 9]) (a.symm.trans m9)
    · exact (by decide : ¬ 2 ≡ 5 [MOD 9]) (m9.symm.trans b)
  exact five_or_365 good 3 (by simpa [k1] using eq.symm) (Or.inr rfl)


end PrimePowerPeriodProof

theorem OMA.solution : OMA.R_oeis_a302987_R3.H1 := by
  intro m hm om div hp
  exact PrimePowerPeriodProof.classify_pure_period ⟨hm,om,div⟩ hp
