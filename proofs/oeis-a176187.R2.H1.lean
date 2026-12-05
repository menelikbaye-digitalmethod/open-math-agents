import OMAReductions.R_oeis_a176187_R2

-- Credit: @lania980. The weighted classification was proposed by
-- @perturbedmuffin in R2. The ordinary-growth theorem and its two
-- supporting lemmas below are from @ordinarybob's merged R1.

open OMA.S_oeis_a176187

namespace A176187Weight

private theorem generatorImage {Source Target : Type*} [Group Source] [Finite Source]
    [Group Target] (morphism : Source →* Target) (onto : Function.Surjective morphism)
    (generator : Source) (full : orderOf generator = Nat.card Source) :
    orderOf (morphism generator) = Nat.card Target := by
  have generates : Subgroup.zpowers generator = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans full)
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro target
  obtain ⟨source, rfl⟩ := onto target
  have member : source ∈ Subgroup.zpowers generator := by rw [generates]; trivial
  obtain ⟨exponent, power⟩ := Subgroup.mem_zpowers_iff.mp member
  exact Subgroup.mem_zpowers_iff.mpr ⟨exponent, by rw [← map_zpow, power]⟩

private theorem primeResidue {prime : ℕ} (primality : prime.Prime) (odd : Odd prime)
    (primitive : orderOf (2 : ZMod prime) = prime - 1) :
    prime % 8 = 3 ∨ prime % 8 = 5 := by
  let : Fact prime.Prime := ⟨primality⟩
  have modTwo := Nat.odd_iff.mp odd
  have lower := primality.two_le
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have := Nat.le_of_dvd (by omega : 0 < 2) divides
    omega
  by_contra excluded
  have square := (ZMod.exists_sq_eq_two_iff (by omega : prime ≠ 2)).mpr (by omega)
  obtain ⟨root, rootEq⟩ := square
  have rootNonzero : root ≠ 0 := by
    rintro rfl
    exact twoNonzero (by simpa using rootEq)
  have double : 2 * ((prime - 1) / 2) = prime - 1 := by omega
  have powered : (2 : ZMod prime) ^ ((prime - 1) / 2) = 1 := calc
    _ = (root ^ 2) ^ ((prime - 1) / 2) := by rw [pow_two, ← rootEq]
    _ = root ^ (prime - 1) := by rw [← pow_mul, double]
    _ = 1 := ZMod.pow_card_sub_one_eq_one rootNonzero
  have := Nat.le_of_dvd (by omega : 0 < (prime - 1) / 2) (orderOf_dvd_of_pow_eq_one powered)
  omega

private theorem strictIncrease_shape {value : ℕ} (positive : 0 < value) (growth : value < f value) :
    f value = (2 * value + 1).totient ∧ ∃ prime exponent : ℕ,
      prime.Prime ∧ (prime % 8 = 3 ∨ prime % 8 = 5) ∧ 0 < exponent ∧
      2 * value + 1 = prime ^ exponent := by
  let modulus := 2 * value + 1
  have large : 1 < modulus := by dsimp [modulus]; omega
  let : NeZero modulus := ⟨by omega⟩
  have odd : Odd modulus := ⟨value, rfl⟩
  let generator := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have order : orderOf generator = f value := by
    rw [← orderOf_units]; simp [generator, f, modulus]
  have card : Nat.card (ZMod modulus)ˣ = modulus.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have divides := orderOf_dvd_natCard generator
  rw [order, card] at divides
  obtain ⟨copies, multiple⟩ := divides
  have upper := Nat.totient_lt modulus large
  have positivePhi := Nat.totient_pos.mpr (by omega : 0 < modulus)
  have one : copies = 1 := by
    by_cases zero : copies = 0
    · simp [zero] at multiple
    by_contra unequal
    have := Nat.mul_le_mul_left (f value) (by omega : 2 ≤ copies)
    dsimp [modulus] at upper multiple
    omega
  have exactOrder : f value = modulus.totient := by simpa [one] using multiple.symm
  have full : orderOf generator = Nat.card (ZMod modulus)ˣ := order.trans (exactOrder.trans card.symm)
  obtain ⟨prime, exponent, primality, primeOdd, power⟩ :=
    (ZMod.isCyclic_units_iff_of_odd odd).mp (isCyclic_of_orderOf_eq_card generator full)
  have nonzero : exponent ≠ 0 := by rintro rfl; simp at power; omega
  have divisor : prime ∣ modulus := power ▸ dvd_pow_self _ nonzero
  let : Fact prime.Prime := ⟨primality⟩
  have image : ((ZMod.unitsMap divisor generator : (ZMod prime)ˣ) : ZMod prime) = 2 := by
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast divisor]; norm_num
  have imageOrder := generatorImage (ZMod.unitsMap divisor) (ZMod.unitsMap_surjective divisor) generator full
  have primitive : orderOf (2 : ZMod prime) = prime - 1 := by
    rw [← image, orderOf_units, imageOrder, Nat.card_eq_fintype_card, ZMod.card_units]
  exact ⟨exactOrder, prime, exponent, primality, primeResidue primality primeOdd primitive, by omega, power⟩

private def weight (n : ℕ) : ℕ :=
  if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n

/-- The divisibility restrictions on the index of a cyclic subgroup give
three bounds on the weight of its order. -/
private theorem divisorBounds {d s : ℕ} (hd : d ∣ s) (hs : 0 < s) :
    (2 ∣ s → weight d ≤ 2*s) ∧ (4 ∣ s → weight d ≤ s) ∧
    (8 ∣ s → 4 ∣ d ∨ 2*weight d ≤ s) := by
  obtain ⟨t, rfl⟩ := hd
  by_cases ht : 8 ≤ t
  · have h := Nat.mul_le_mul_left d ht
    have u : weight d ≤ 4*d := by unfold weight; split_ifs <;> omega
    exact ⟨fun _ => by omega, fun _ => by omega, fun _ => Or.inr (by omega)⟩
  · interval_cases t <;> simp only [weight] <;> split_ifs <;> omega

private theorem oddTotientEven {m : ℕ} (hm : 1 < m) (odd : Odd m) : 2 ∣ m.totient := by
  have := Nat.odd_iff.mp odd
  exact even_iff_two_dvd.mp (Nat.totient_even (by omega))

/-- Each coprime nontrivial odd factor supplies a separate factor of two
to the totient. With fewer than two such factors the modulus is a power
of a single prime congruent to three modulo four. -/
private theorem smallFour (m : ℕ) : 1 < m → Odd m → ¬4 ∣ m.totient →
    ∃ q e : ℕ, q.Prime ∧ q % 4 = 3 ∧ 0 < e ∧ m = q^e := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e prime pos =>
    intro _ odd small
    have qodd := Nat.odd_iff.mp ((Nat.odd_pow_iff pos.ne').mp odd)
    have notOne : q % 4 ≠ 1 := by
      intro h
      apply small
      rw [Nat.totient_prime_pow prime pos]
      exact dvd_mul_of_dvd_right (by omega : 4 ∣ q-1) _
    exact ⟨q,e,prime,by omega,pos,rfl⟩
  | coprime a b ha hb cop _ _ =>
    intro _ odd small
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    exfalso
    apply small
    rw [Nat.totient_mul cop]
    exact Nat.mul_dvd_mul (oddTotientEven ha oa) (oddTotientEven hb ob)

private theorem smallEight (m : ℕ) : 1 < m → Odd m → ¬8 ∣ m.totient →
    (∃ q e : ℕ, q.Prime ∧ q % 8 ≠ 1 ∧ 0 < e ∧ m = q^e) ∨
    (∃ q r a b : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q % 4 = 3 ∧
      r % 4 = 3 ∧ 0 < a ∧ 0 < b ∧ m = q^a*r^b) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e prime pos =>
    intro _ _ small
    left
    refine ⟨q,e,prime,?_,pos,rfl⟩
    intro h
    apply small
    rw [Nat.totient_prime_pow prime pos]
    exact dvd_mul_of_dvd_right (by omega : 8 ∣ q-1) _
  | coprime a b ha hb cop _ _ =>
    intro _ odd small
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    rw [Nat.totient_mul cop] at small
    have sa : ¬4 ∣ a.totient := fun h => small (Nat.mul_dvd_mul h (oddTotientEven hb ob))
    have sb : ¬4 ∣ b.totient := fun h => small (Nat.mul_dvd_mul (oddTotientEven ha oa) h)
    obtain ⟨q,i,qp,qr,hi,aq⟩ := smallFour a ha oa sa
    obtain ⟨r,j,rp,rr,hj,br⟩ := smallFour b hb ob sb
    right
    refine ⟨q,r,i,j,qp,rp,?_,qr,rr,hi,hj,by rw [aq,br]⟩
    rintro rfl
    have dq : q ∣ a := aq ▸ dvd_pow_self _ hi.ne'
    have dr : q ∣ b := br ▸ dvd_pow_self _ hj.ne'
    exact qp.not_dvd_one ((Nat.dvd_gcd dq dr).trans (by rw [cop.gcd_eq_one]))

/-- Every odd residue is an involution modulo eight, so its odd powers
keep its residue and its even powers have residue one. -/
private theorem oddPowerEight {q : ℕ} (odd : Odd q) (e : ℕ) :
    q^e % 8 = if Even e then 1 else q % 8 := by
  have qo := Nat.odd_iff.mp odd
  have square : q^2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have cases : q%8 = 1 ∨ q%8 = 3 ∨ q%8 = 5 ∨ q%8 = 7 := by omega
    rcases cases with h|h|h|h <;> rw [h]
  rcases Nat.even_or_odd e with ⟨k,h⟩|⟨k,h⟩
  · have eqn : e = 2*k := by omega
    have he : Even e := ⟨k,h⟩
    rw [if_pos he,eqn,pow_mul,Nat.pow_mod,(show q^2%8 = 1 from square),one_pow]
    decide
  · have eqn : e = 2*k+1 := by omega
    have he : ¬Even e := by rw [Nat.even_iff]; omega
    rw [if_neg he,eqn,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,square,one_pow]
    simp

private theorem orderDivides (n : ℕ) : f n ∣ (2*n+1).totient := by
  let m := 2*n+1
  have odd : Odd m := ⟨n,rfl⟩
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have hu : orderOf u = f n := by rw [← orderOf_units]; simp [u,f,m]
  have hc : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  exact hu ▸ hc ▸ orderOf_dvd_natCard u

theorem classify : OMA.R_oeis_a176187_R2.H1 := by
  intro n pos increase
  change weight n < weight (f n) at increase
  let m := 2*n+1
  have hm : 1 < m := by dsimp [m]; omega
  have om : Odd m := ⟨n,rfl⟩
  have cap : m.totient ≤ 2*n := by have := Nat.totient_lt m hm; dsimp [m] at *; omega
  change (2*n+1).totient ≤ 2*n at cap
  have ⟨two,four,eight⟩ := divisorBounds (orderDivides n) (Nat.totient_pos.mpr (by omega : 0 < m))
  have n4 : n % 4 = 0 := by
    by_contra h
    by_cases even : n % 2 = 0
    · have grow : 2*n < weight (f n) := by simpa [weight,h,even] using increase
      by_cases div : 4 ∣ m.totient
      · have := four div; omega
      obtain ⟨q,e,qp,qr,ep,eqn⟩ := smallFour m hm om div
      have oq : Odd q := Nat.odd_iff.mpr (by omega)
      have eq8 := oddPowerEight oq e
      rw [← eqn] at eq8
      dsimp [m] at eq8
      split_ifs at eq8 <;> omega
    · have grow : 4*n < weight (f n) := by simpa [weight,h,even] using increase
      have := two (oddTotientEven hm om)
      omega
  have origin : weight n = n := by simp [weight,n4]
  rw [origin] at increase
  have evenExponent {q e : ℕ} (qr : q % 8 ≠ 1) (ep : 0 < e) (eqn : m = q^e) : Even e := by
    have oq := (Nat.odd_pow_iff ep.ne').mp (eqn ▸ om)
    have eq8 := oddPowerEight oq e
    rw [← eqn] at eq8
    dsimp [m] at eq8
    by_contra he
    rw [if_neg he] at eq8
    omega
  by_cases div : 8 ∣ m.totient
  · rcases eight div with d|bound
    · have w : weight (f n) = f n := by simp [weight,Nat.mod_eq_zero_of_dvd d]
      obtain ⟨_,q,e,qp,qr,ep,eqn⟩ := strictIncrease_shape pos (w ▸ increase)
      have qr' : q%8 ≠ 1 := by omega
      exact Or.inl ⟨q,e,qp,qr',ep,evenExponent qr' ep eqn,eqn⟩
    · omega
  · rcases smallEight m hm om div with ⟨q,e,qp,qr,ep,eqn⟩|⟨q,r,a,b,qp,rp,ne,qr,rr,ha,hb,eqn⟩
    · exact Or.inl ⟨q,e,qp,qr,ep,evenExponent qr ep eqn,eqn⟩
    · exact Or.inr ⟨q,r,a,b,qp,rp,ne,qr,rr,ha,hb,n4,eqn⟩

end A176187Weight

theorem OMA.solution : OMA.R_oeis_a176187_R2.H1 := A176187Weight.classify
