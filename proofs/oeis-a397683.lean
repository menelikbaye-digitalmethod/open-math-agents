import OMAStatements.S_oeis_a397683

/-!
# Consecutive residues of equal order

For primes in the two remaining residue classes, the proof certifies the
finite range below 260,000 and proves the large range by an exact
multiplicative-character sieve. The sieve separates the principal
Jacobi term from its square-root error and adds each unselected prime
factor in both coordinates.

The prime-power lifting, CRT, exceptional prime powers, and elementary
residue classes reuse arguments from the project's earlier contributions
#23028, #27721, #28047, #30020, #31446, #32057, and #32891.
The adjacent primitive-root method in the large-prime argument follows
the character sieve of S. D. Cohen, Pairs of primitive roots.
-/

section

/-! CRT/order stitching for A397683. The midpoint and even-square ideas are
extracted from accepted upstream reduction oeis-a397683.R1.H2.R1 (Ciphore).
This file has no imported conjecture and introduces no axioms. -/


namespace A397683CRT

def HasPair (m : ℕ) : Prop :=
  ∃ x : ZMod m, IsUnit x ∧ IsUnit (x+1) ∧ orderOf x = orderOf (x+1)

def HasEvenPair (m : ℕ) : Prop :=
  ∃ x : ZMod m, IsUnit x ∧ IsUnit (x+1) ∧
    orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x

theorem equal_order_of_square {M : Type*} [Monoid M] {x y : M}
    (hx : 2 ∣ orderOf x) (hy : 2 ∣ orderOf y) (h : orderOf (x^2) = orderOf (y^2)) :
    orderOf x = orderOf y := by
  rw [orderOf_pow_of_dvd (by decide) hx, orderOf_pow_of_dvd (by decide) hy] at h
  omega

theorem multiple21 (m : ℕ) (ho : Odd m) (hm : 21 ∣ m) : HasPair m := by
  obtain ⟨k,rfl⟩ := ho
  let m := 2*k+1
  have hmpos : 0 < m := by dsimp [m]; omega
  have h21 : 21 ≤ m := Nat.le_of_dvd hmpos hm
  have hc : k.Coprime m := by simp [m, Nat.mul_comm]
  have hc' : (k+1).Coprime m := by
    apply Nat.Coprime.symm
    change Nat.Coprime (2*k+1) (k+1)
    rw [show 2*k+1 = k+(k+1) by omega]
    simp
  have hs : (k : ZMod m) + (k+1 : ℕ) = 0 := by
    exact_mod_cast (show ((k+(k+1) : ℕ) : ZMod m) = 0 by
      rw [show k+(k+1) = m by dsimp [m]; omega]; simp)
  have h3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 21) hm
  have h7 : 7 ∣ m := dvd_trans (by decide : 7 ∣ 21) hm
  have e3 : ((k+1 : ℕ) : ZMod 3) = 2 := by
    apply (ZMod.natCast_eq_natCast_iff (k+1) 2 3).2
    change (k+1)%3 = 2%3
    dsimp [m] at h3; omega
  have e7 : (k : ZMod 7) = 3 := by
    apply (ZMod.natCast_eq_natCast_iff k 3 7).2
    change k%7 = 3%7
    dsimp [m] at h7; omega
  have hdiv3 := orderOf_map_dvd (ZMod.castHom h3 (ZMod 3)).toMonoidHom ((k+1 : ℕ) : ZMod m)
  have hdiv7 := orderOf_map_dvd (ZMod.castHom h7 (ZMod 7)).toMonoidHom (k : ZMod m)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_natCast, e3, e7] at hdiv3 hdiv7
  have o3 : orderOf (2 : ZMod 3) = 2 := by apply orderOf_eq_prime <;> decide
  have o7 : orderOf (3 : ZMod 7) = 6 := by
    apply (orderOf_eq_iff (by decide)).2
    refine ⟨by decide, ?_⟩
    intro i hi hi0
    interval_cases i <;> decide
  rw [o3] at hdiv3
  rw [o7] at hdiv7
  have he := equal_order_of_square ((by decide : 2 ∣ 6).trans hdiv7) hdiv3 (by
    rw [show (k : ZMod m) = -((k+1 : ℕ) : ZMod m) from eq_neg_of_add_eq_zero_left hs, neg_sq])
  exact ⟨(k : ZMod m), (ZMod.isUnit_iff_coprime k m).2 hc,
    by simpa only [Nat.cast_add_one] using (ZMod.isUnit_iff_coprime (k+1) m).2 hc',
    by simpa only [Nat.cast_add_one] using he⟩

theorem extend {a b : ℕ} (ha : 1 < a) (hb : Odd b) (hc : a.Coprime b)
    (v : ZMod a) (hv : IsUnit v) (hw : IsUnit (v+1))
    (he : orderOf v = orderOf (v+1)) (h2 : 2 ∣ orderOf v) :
    HasPair (a*b) := by
  obtain ⟨k,rfl⟩ := hb
  let b := 2*k+1
  have hbpos : 0 < b := by dsimp [b]; omega
  have hm : 1 < a*b := by nlinarith
  let : NeZero (a*b) := ⟨by omega⟩
  let e := ZMod.chineseRemainder hc
  let y : ZMod (a*b) := e.symm (v,(k : ZMod b))
  have ey : e y = (v,(k : ZMod b)) := e.apply_symm_apply _
  have ey' : e (y+1) = (v+1,(k : ZMod b)+1) := by rw [map_add, ey, map_one]; rfl
  have neg : (k : ZMod b) = -((k : ZMod b)+1) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, show k+(k+1)=b by dsimp [b]; omega]
    simp
  have hsq : orderOf (v^2) = orderOf ((v+1)^2) := by
    rw [orderOf_pow_of_dvd (by decide) h2, orderOf_pow_of_dvd (by decide) (he ▸ h2), he]
  have eqord : orderOf y = orderOf (y+1) := by
    rw [← e.toMulEquiv.orderOf_eq y, ← e.toMulEquiv.orderOf_eq (y+1)]
    change orderOf (e y) = orderOf (e (y+1))
    rw [ey, ey']
    apply equal_order_of_square
    · rw [Prod.orderOf_mk]; exact h2.trans (Nat.dvd_lcm_left ..)
    · rw [Prod.orderOf_mk]; exact (he ▸ h2).trans (Nat.dvd_lcm_left ..)
    · simp only [Prod.pow_mk, Prod.orderOf_mk, hsq]
      rw [show (k : ZMod b)^2 = ((k : ZMod b)+1)^2 by conv_lhs => rw [neg, neg_sq]]
  have hku : IsUnit (k : ZMod b) := (ZMod.isUnit_iff_coprime ..).2 (by simp [b,Nat.mul_comm])
  have hku' : IsUnit ((k : ZMod b)+1) := by
    have hu : IsUnit (-((k : ZMod b)+1)) := neg ▸ hku
    simpa only [neg_neg] using hu.neg
  have uy : IsUnit y := by
    have h : IsUnit (e y) := by rw [ey]; exact Prod.isUnit_iff.mpr ⟨hv,hku⟩
    simpa using h.map e.symm.toMonoidHom
  have uy' : IsUnit (y+1) := by
    have h : IsUnit (e (y+1)) := by rw [ey']; exact Prod.isUnit_iff.mpr ⟨hw,hku'⟩
    simpa using h.map e.symm.toMonoidHom
  exact ⟨y, uy, uy', eqord⟩

theorem prime_power_of_one_prime (m : ℕ) (hm : 1 < m)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ m = p ^ a := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have ha : 1 ≤ m.factorization p :=
    Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hm0 hpm)
  set a := m.factorization p with ha_def
  have hpa_dvd : p ^ a ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr (le_refl a)
  set s := m / p ^ a with hs_def
  have hdecomp : m = p ^ a * s := (Nat.mul_div_cancel' hpa_dvd).symm
  have hs0 : 0 < s := by
    apply Nat.div_pos (Nat.le_of_dvd (by omega) hpa_dvd) (pow_pos hp.pos a)
  by_cases hs1 : s = 1
  · exact ⟨p, a, hp, ha, by rw [hdecomp, hs1, mul_one]⟩
  · exfalso
    have hs2 : 1 < s := by omega
    obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
    have hqm : q ∣ m := hqs.trans (Nat.div_dvd_of_dvd hpa_dvd)
    by_cases hpq : p = q
    · subst hpq
      have hpdvd : p ^ (a + 1) ∣ m := by
        obtain ⟨t, ht⟩ := hqs
        rw [hdecomp, ht]
        use t
        ring_nf
      have hle : a + 1 ≤ m.factorization p :=
        (hp.pow_dvd_iff_le_factorization hm0).mp hpdvd
      omega
    · exact h ⟨p, q, hp, hq, hpq, hpm, hqm⟩

/-- An exact common-even-order input at each nonexceptional prime power.
No maximal order or primitive-root conclusion is required by global stitching. -/
def PrimePowerInput : Prop :=
  ∀ p a : ℕ, p.Prime → Odd p → p ≠ 3 → p ≠ 7 → 1 ≤ a → HasEvenPair (p^a)

/-- Stitching with an explicitly identified nonexceptional prime divisor. -/
theorem global_of_good_prime (localPairs : PrimePowerInput)
    (m : ℕ) (ho : Odd m) (r : ℕ) (hr : r.Prime) (hrm : r ∣ m)
    (hr3 : r ≠ 3) (hr7 : r ≠ 7) : HasPair m := by
  have hm : m ≠ 0 := by obtain ⟨k,h⟩ := ho; omega
  have hro : Odd r := by
    rcases hr.eq_two_or_odd with h | h
    · subst r; obtain ⟨k,h⟩ := ho; omega
    · exact Nat.odd_iff.mpr h
  let n := m.factorization r
  let b := m / r^n
  have hprod : r^n*b=m := Nat.ordProj_mul_ordCompl_eq_self m r
  have hn : 0 < n := hr.factorization_pos_of_dvd hm hrm
  have hb : Odd b := by
    rw [← hprod, Nat.odd_mul] at ho
    exact ho.2
  obtain ⟨v,hv,hw,he,h2⟩ := localPairs r n hr hro hr3 hr7 hn
  rw [← hprod]
  exact extend (one_lt_pow₀ hr.one_lt hn.ne') hb
    ((Nat.coprime_ordCompl hr hm).pow_left n) v hv hw he h2

/-- Complete global existence from exact prime-power inputs. This covers both
mixed 3/7 moduli (the midpoint lemma) and arbitrary odd coprime balancing. -/
theorem global_exists (localPairs : PrimePowerInput)
    (m : ℕ) (ho : Odd m) (hm : 1 < m)
    (hex : ¬ ∃ k : ℕ, 1 ≤ k ∧ (m = 3^k ∨ m = 7^k)) : HasPair m := by
  by_cases h21 : 21 ∣ m
  · exact multiple21 m ho h21
  have good : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ≠ 3 ∧ r ≠ 7 := by
    by_contra h
    have bad : ∀ p : ℕ, p.Prime → p ∣ m → p = 3 ∨ p = 7 := by
      intro p hp hpm
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · by_cases hp7 : p = 7
        · exact Or.inr hp7
        · exact (h ⟨p,hp,hpm,hp3,hp7⟩).elim
    have one : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m := by
      rintro ⟨p,q,hp,hq,hpq,hpm,hqm⟩
      have h37 : Nat.Coprime 3 7 := by decide
      rcases bad p hp hpm with rfl | rfl <;> rcases bad q hq hqm with rfl | rfl
      · exact hpq rfl
      · exact h21 (h37.mul_dvd_of_dvd_of_dvd hpm hqm)
      · exact h21 (h37.mul_dvd_of_dvd_of_dvd hqm hpm)
      · exact hpq rfl
    obtain ⟨p,a,hp,ha,hma⟩ := prime_power_of_one_prime m hm one
    rcases bad p hp (hma ▸ dvd_pow_self p (by omega)) with h3 | h7
    · exact hex ⟨a,ha,Or.inl (by simpa [h3] using hma)⟩
    · exact hex ⟨a,ha,Or.inr (by simpa [h7] using hma)⟩
  obtain ⟨r,hr,hrm,hr3,hr7⟩ := good
  exact global_of_good_prime localPairs m ho r hr hrm hr3 hr7

/-- Mixed exceptional-prime powers need no prime-power witness hypothesis. -/
theorem mixed_exists (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasPair (3^a * 7^b) := by
  apply multiple21
  · have h3 : Odd (3^a) := Odd.pow (by decide : Odd (3 : ℕ))
    have h7 : Odd (7^b) := Odd.pow (by decide : Odd (7 : ℕ))
    exact h3.mul h7
  · exact Nat.mul_dvd_mul (dvd_pow_self 3 (by omega)) (dvd_pow_self 7 (by omega))

end A397683CRT

namespace A397683CRT

/-- Convert a residue-class witness to the exact pinned counting function. -/
theorem f_ne_zero_of_hasPair {m : ℕ} (hm : 1 < m) (hp : HasPair m) :
    OMA.S_oeis_a397683.f m ≠ 0 := by
  obtain ⟨y,uy,uy',eqord⟩ := hp
  let : NeZero m := ⟨by omega⟩
  have hval := ZMod.natCast_zmod_val y
  have c1 := (ZMod.isUnit_iff_coprime y.val m).1 (by rwa [hval])
  have c2 := (ZMod.isUnit_iff_coprime (y.val+1) m).1
    (by rwa [Nat.cast_add_one, hval])
  have hy0 : y.val ≠ 0 := by
    intro h
    simp [h, Nat.Coprime, Nat.ne_of_gt hm] at c1
  rw [OMA.S_oeis_a397683.f, if_neg (by omega)]
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨y.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, ZMod.val_lt y⟩, c1, c2,
      by simpa [hval] using eqord⟩⟩)

/-- This is the full existence direction required by the original conjecture. -/
theorem global_f_ne_zero (localPairs : PrimePowerInput)
    (m : ℕ) (ho : Odd m) (hm : 1 < m)
    (hex : ¬ ∃ k : ℕ, 1 ≤ k ∧ (m = 3^k ∨ m = 7^k)) :
    OMA.S_oeis_a397683.f m ≠ 0 :=
  f_ne_zero_of_hasPair hm (global_exists localPairs m ho hm hex)

/-- Final theorem assembly, separating the two accepted obstruction proofs
from the genuinely missing local existence input. -/
theorem characterization_of_primePowerInput (localPairs : PrimePowerInput)
    (obstruction3 : ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a397683.f (3^k) = 0)
    (obstruction7 : ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a397683.f (7^k) = 0) :
    ∀ m : ℕ, Odd m → (OMA.S_oeis_a397683.f m = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ (m = 3^k ∨ m = 7^k)) := by
  intro m ho
  constructor
  · intro hz
    by_contra hex
    have hm1 : m ≠ 1 := by
      intro hm
      subst m
      exact Nat.one_ne_zero hz
    have hm : 1 < m := by obtain ⟨k,hk⟩ := ho; omega
    exact global_f_ne_zero localPairs m ho hm hex hz
  · rintro ⟨k,hk,h3 | h7⟩
    · rw [h3]; exact obstruction3 k hk
    · rw [h7]; exact obstruction7 k hk

end A397683CRT

end

section

/-! The accepted prime-power obstructions from #32057 and #32891. -/


/-! Following @luciusacarr (#27330), retain the odd/even order obstruction.
Use the general lifting lemma employed by @sntntHb (#28139), and use the
negative-one power parity equivalence for the reduction modulo 3. -/

open OMA.S_oeis_a397683

theorem A397683CRT.obstruction3 : ∀ k : ℕ, 1 ≤ k → f (3 ^ k) = 0 := by
  intro k hk
  have hne : 3 ^ k ≠ 1 := by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  unfold f
  rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x - ⟨hx, hx1, hord⟩
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hx3 : ¬ 3 ∣ x := fun h =>
    absurd (Nat.dvd_gcd h h3dvd) (by rw [hx]; norm_num)
  have hx13 : ¬ 3 ∣ x + 1 := fun h =>
    absurd (Nat.dvd_gcd h h3dvd) (by rw [hx1]; norm_num)
  have hxmod : x % 3 = 1 := by omega
  -- order of x is odd
  have hodd : Odd (orderOf (x : ZMod (3 ^ k))) := by
    have hdvd : (3 : ℤ) ^ (k - 1 + 1) ∣ (x : ℤ) ^ (3 ^ (k - 1)) - 1 :=
      by simpa using dvd_sub_pow_of_dvd_sub (show (3 : ℤ) ∣ (x : ℤ) - 1 by omega) (k - 1)
    rw [show k - 1 + 1 = k by omega] at hdvd
    have hpow : (x : ZMod (3 ^ k)) ^ (3 ^ (k - 1)) = 1 := by
      have h0 : (((x : ℤ) ^ (3 ^ (k - 1)) - 1 : ℤ) : ZMod (3 ^ k)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hdvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hd := orderOf_dvd_of_pow_eq_one hpow
    exact Odd.of_dvd_nat (Odd.pow (by decide)) hd
  -- order of x + 1 is even
  have heven : Even (orderOf (((x + 1 : ℕ) : ZMod (3 ^ k)))) := by
    set d := orderOf (((x + 1 : ℕ) : ZMod (3 ^ k)))
    have hp : (((x + 1 : ℕ) : ZMod (3 ^ k))) ^ d = 1 := pow_orderOf_eq_one _
    have hmap := congrArg (ZMod.castHom h3dvd (ZMod 3)) hp
    rw [map_pow, map_natCast, map_one] at hmap
    have h2 : (((x + 1 : ℕ)) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, show (x + 1) % 3 = 2 by omega]
      rfl
    rw [h2] at hmap
    rw [show (2 : ZMod 3) = -1 by decide] at hmap
    exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).mp hmap
  rw [hord] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven


-- Following @luciusacarr (#27449), retain the five residue-order obstructions.
-- Replace the custom seventh-power lifting induction with the general library
-- lemma used in @sntntHb's H3 proof (#28139), and use finite-field power APIs.
-- H4 := ∀ k : ℕ, 1 ≤ k → f (7 ^ k) = 0

/-! Let `x, x + 1` be units modulo `7^k` with common order `d`. Reducing modulo `7`,
`x^d ≡ (x+1)^d ≡ 1`. Lifting the exponent for `7` shows that if `z^o ≡ 1 (mod 7)` then
`z^(o·7^(k-1)) ≡ 1 (mod 7^k)`, so `d ∣ o·7^(k-1)`. For each residue `x mod 7 ∈ {1,…,5}` the
orders modulo `7` of `x` and `x+1` (`1/3, 3/6, 6/3, 3/6, 6/2`) differ in a prime `q ∈ {2,3}`
coprime to `7`, which divides `d` but not `o·7^(k-1)`. -/

open OMA.S_oeis_a397683

namespace OMA.S397683H4

theorem lte7 (a : ℤ) (ha : (7 : ℤ) ∣ a - 1) : ∀ i : ℕ, (7 : ℤ) ^ (i + 1) ∣ a ^ (7 ^ i) - 1 := by
  intro i
  simpa using dvd_sub_pow_of_dvd_sub ha i

theorem up (z o k : ℕ) (hk : 1 ≤ k) (h : (z : ZMod 7) ^ o = 1) :
    (z : ZMod (7 ^ k)) ^ (o * 7 ^ (k - 1)) = 1 := by
  have h7 : (7 : ℤ) ∣ ((z : ℤ) ^ o) - 1 := by
    have h0 : ((((z : ℤ) ^ o - 1 : ℤ)) : ZMod 7) = 0 := by
      push_cast; rw [h]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0
  have hd := lte7 _ h7 (k - 1)
  rw [show k - 1 + 1 = k by omega, ← pow_mul] at hd
  have h0 : ((((z : ℤ) ^ (o * 7 ^ (k - 1)) - 1 : ℤ)) : ZMod (7 ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hd
  push_cast at h0
  exact sub_eq_zero.mp h0

theorem down (z d k : ℕ) (hk : 1 ≤ k) (h : (z : ZMod (7 ^ k)) ^ d = 1) : (z : ZMod 7) ^ d = 1 := by
  have h7 : 7 ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  have hmap := congrArg (ZMod.castHom h7 (ZMod 7)) h
  rwa [map_pow, map_natCast, map_one] at hmap

theorem cast_mod (z : ℕ) : (z : ZMod 7) = ((z % 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod z 7).symm

theorem pow_mod6 (a : ZMod 7) (ha : a ≠ 0) (d : ℕ) : a ^ d = a ^ (d % 6) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact pow_eq_pow_mod d (ZMod.pow_card_sub_one_eq_one ha)

theorem not_dvd_mul (q o k : ℕ) (hq : q.Prime) (hq7 : q ≠ 7) (hqo : ¬ q ∣ o) :
    ¬ q ∣ o * 7 ^ (k - 1) := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact hqo h
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    exact hq7 this

end OMA.S397683H4

open OMA.S397683H4 in
theorem A397683CRT.obstruction7 : ∀ k : ℕ, 1 ≤ k → f (7 ^ k) = 0 := by
  intro k hk
  have hne : 7 ^ k ≠ 1 := by
    have : 7 ≤ 7 ^ k := by
      calc 7 = 7 ^ 1 := by norm_num
        _ ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  unfold f
  rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x - ⟨hx, hx1, hord⟩
  have h7dvd : 7 ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  have hx7 : ¬ 7 ∣ x := fun h =>
    absurd (Nat.dvd_gcd h h7dvd) (by rw [hx]; norm_num)
  have hx17 : ¬ 7 ∣ x + 1 := fun h =>
    absurd (Nat.dvd_gcd h h7dvd) (by rw [hx1]; norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = orderOf (x : ZMod (7 ^ k)) := ⟨_, rfl⟩
  have hpx : (x : ZMod (7 ^ k)) ^ d = 1 := by rw [hd]; exact pow_orderOf_eq_one _
  have hpx1 : (((x + 1 : ℕ) : ZMod (7 ^ k))) ^ d = 1 := by
    rw [hd, hord]; exact pow_orderOf_eq_one _
  have dx := down x d k hk hpx
  have dx1 := down (x + 1) d k hk hpx1
  rw [cast_mod] at dx dx1
  have hdx : ∀ o, ((x % 7 : ℕ) : ZMod 7) ^ o = 1 → d ∣ o * 7 ^ (k - 1) := fun o ho => by
    rw [hd]
    exact orderOf_dvd_of_pow_eq_one (up x o k hk (by rw [cast_mod]; exact ho))
  have hdx1 : ∀ o, (((x + 1) % 7 : ℕ) : ZMod 7) ^ o = 1 → d ∣ o * 7 ^ (k - 1) := fun o ho => by
    rw [hd, hord]
    exact orderOf_dvd_of_pow_eq_one (up (x + 1) o k hk (by rw [cast_mod]; exact ho))
  have hr : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by omega
  have h6 : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rcases hr with hr | hr | hr | hr | hr
  · -- x ≡ 1, x+1 ≡ 2 : 3 ∣ d, d ∣ 7^(k-1)
    have hm : (x + 1) % 7 = 2 := by omega
    rw [hm] at dx1
    rw [pow_mod6 _ (by decide)] at dx1
    have h3 : 3 ∣ d := by
      interval_cases h : d % 6 <;> first | omega | (exfalso; revert dx1; decide)
    have := hdx 1 (by rw [hr]; norm_num)
    exact not_dvd_mul 3 1 k (by norm_num) (by norm_num) (by norm_num) (h3.trans this)
  · -- x ≡ 2 (order 3), x+1 ≡ 3 (order 6)
    have hm : (x + 1) % 7 = 3 := by omega
    rw [hm] at dx1
    rw [pow_mod6 _ (by decide)] at dx1
    have h2 : 2 ∣ d := by
      interval_cases h : d % 6 <;> first | omega | (exfalso; revert dx1; decide)
    have := hdx 3 (by rw [hr]; decide)
    exact not_dvd_mul 2 3 k (by norm_num) (by norm_num) (by norm_num) (h2.trans this)
  · -- x ≡ 3 (order 6), x+1 ≡ 4 (order 3)
    have hm : (x + 1) % 7 = 4 := by omega
    rw [hr] at dx
    rw [pow_mod6 _ (by decide)] at dx
    have h2 : 2 ∣ d := by
      interval_cases h : d % 6 <;> first | omega | (exfalso; revert dx; decide)
    have := hdx1 3 (by rw [hm]; decide)
    exact not_dvd_mul 2 3 k (by norm_num) (by norm_num) (by norm_num) (h2.trans this)
  · -- x ≡ 4 (order 3), x+1 ≡ 5 (order 6)
    have hm : (x + 1) % 7 = 5 := by omega
    rw [hm] at dx1
    rw [pow_mod6 _ (by decide)] at dx1
    have h2 : 2 ∣ d := by
      interval_cases h : d % 6 <;> first | omega | (exfalso; revert dx1; decide)
    have := hdx 3 (by rw [hr]; decide)
    exact not_dvd_mul 2 3 k (by norm_num) (by norm_num) (by norm_num) (h2.trans this)
  · -- x ≡ 5 (order 6), x+1 ≡ 6 (order 2)
    have hm : (x + 1) % 7 = 6 := by omega
    rw [hr] at dx
    rw [pow_mod6 _ (by decide)] at dx
    have h3 : 3 ∣ d := by
      interval_cases h : d % 6 <;> first | omega | (exfalso; revert dx; decide)
    have := hdx1 2 (by rw [hm]; decide)
    exact not_dvd_mul 3 2 k (by norm_num) (by norm_num) (by norm_num) (h3.trans this)

end

section

/-! Port of accepted upstream A397683 simultaneous lifting arithmetic,
with the short `primePowerOrderLift` from its accepted reduction. Original
file credits are retained in the local handoff; no placeholder reduction
or target theorem is imported. -/
namespace A397683PrimePowerLift

/-- For `x ^ d - 1 = p s`, the lift `x + k p` has
`(x + k p) ^ d - x ^ d ≡ p (x^(d-1) d k) (mod p²)`. -/
theorem lift_mod (p x k : ℤ) (n : ℕ) :
    p ^ 2 ∣ (x + k * p) ^ n - x ^ n - p * (x ^ (n - 1) * n * k) := by
  have h := sq_dvd_add_pow_sub_sub (k * p) x n
  have h2 : p ^ 2 ∣ (k * p) ^ 2 := ⟨k ^ 2, by ring⟩
  obtain ⟨c, hc⟩ := dvd_trans h2 h
  exact ⟨c, by linear_combination hc⟩

theorem main (p x d : ℕ) (hp : p.Prime) (hodd : Odd p) (hx1 : 1 ≤ x) (hxp : x + 1 < p)
    (hd : d ≠ 0) (ho : orderOf (x : ZMod p) = d) (ho' : orderOf ((x + 1 : ℕ) : ZMod p) = d) :
    ∃ y t u : ℕ, 1 ≤ y ∧ y < p ^ 2 ∧ y ≡ x [MOD p] ∧ y ^ d = 1 + p * t ∧
      (y + 1) ^ d = 1 + p * u ∧ ¬ (p : ℤ) ∣ (t : ℤ) ∧ ¬ (p : ℤ) ∣ (u : ℤ) := by
  have := Fact.mk hp
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hx0 : (x : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hx0' : ((x + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hdp : d ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hdlt : d < p := by
    have := Nat.le_of_dvd (by omega) hdp
    omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hxd : (x : ZMod p) ^ d = 1 := ho ▸ pow_orderOf_eq_one _
  have hxd' : ((x : ZMod p) + 1) ^ d = 1 := by
    have := ho' ▸ pow_orderOf_eq_one ((x + 1 : ℕ) : ZMod p)
    exact_mod_cast this
  have hs : (p : ℤ) ∣ (x : ℤ) ^ d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxd, sub_self]
  have hs' : (p : ℤ) ∣ ((x : ℤ) + 1) ^ d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxd', sub_self]
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s', hs'⟩ := hs'
  set c : ZMod p := (x : ZMod p) ^ (d - 1) * d with hc
  set c' : ZMod p := ((x : ZMod p) + 1) ^ (d - 1) * d with hc'
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hd0
  have hc0' : c' ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) hd0
    exact_mod_cast hx0'
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod p) ≠ 2 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h.symm
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have h12 : (1 : ZMod p) ≠ 2 := by
    intro h
    have : ((1 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) - 1 = 0 := by rw [← h]; ring
      exact_mod_cast (by linear_combination this : (1 : ZMod p) = 0)
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have r : ∀ (e f : ZMod p), f ≠ 0 → ∀ a b : ZMod p, e + f * a = 0 → e + f * b = 0 → a = b := by
    intro e f hf a b ha hb
    have : f * (a - b) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hf
    · exact sub_eq_zero.mp h
  obtain ⟨k, hk3, hgood, hgood'⟩ : ∃ k : ℕ, k ≤ 2 ∧ (s : ZMod p) + c * k ≠ 0 ∧
      (s' : ZMod p) + c' * k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e0 := hcon 0 (by omega)
    have e1 := hcon 1 (by omega)
    have e2 := hcon 2 (by omega)
    push_cast at e0 e1 e2
    by_cases a0 : (s : ZMod p) + c * 0 = 0
    · by_cases a1 : (s : ZMod p) + c * 1 = 0
      · exact h01 (r _ _ hc0 _ _ a0 a1)
      · by_cases a2 : (s : ZMod p) + c * 2 = 0
        · exact h02 (r _ _ hc0 _ _ a0 a2)
        · exact h12 (r _ _ hc0' _ _ (e1 a1) (e2 a2))
    · by_cases a1 : (s : ZMod p) + c * 1 = 0
      · by_cases a2 : (s : ZMod p) + c * 2 = 0
        · exact h12 (r _ _ hc0 _ _ a1 a2)
        · exact h02 (r _ _ hc0' _ _ (e0 a0) (e2 a2))
      · exact h01 (r _ _ hc0' _ _ (e0 a0) (e1 a1))
  have hyd : 1 ≤ (x + k * p) ^ d := Nat.one_le_pow _ _ (by omega)
  have hyd' : 1 ≤ (x + k * p + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hdvd : p ∣ (x + k * p) ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hyd]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, hxd, sub_self]
  have hdvd' : p ∣ (x + k * p + 1) ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hyd']
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, hxd', sub_self]
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨u, hu⟩ := hdvd'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨x + k * p, t, u, by omega, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · have : k * p ≤ 2 * p := Nat.mul_le_mul_right _ hk3
    have : 3 * p ≤ p * p := Nat.mul_le_mul_right _ hp3
    rw [pow_two]; omega
  · simp [Nat.ModEq, Nat.add_mul_mod_self_right]
  · intro htd
    obtain ⟨m, hm⟩ := htd
    obtain ⟨q, hq⟩ := lift_mod (p : ℤ) (x : ℤ) (k : ℤ) d
    have hyt : (((x + k * p) ^ d : ℕ) : ℤ) = 1 + p * t := by
      have : (x + k * p) ^ d = 1 + p * t := by omega
      exact_mod_cast this
    push_cast at hyt
    have e2 : s + (x : ℤ) ^ (d - 1) * d * k = p * (m - q) := by
      apply mul_left_cancel₀ hp0
      linear_combination hyt - hq - hs + (p : ℤ) * hm
    apply hgood
    have : ((s + (x : ℤ) ^ (d - 1) * d * k : ℤ) : ZMod p) = 0 := by
      rw [e2]; push_cast; simp
    push_cast at this
    rw [hc]; linear_combination this
  · intro hud
    obtain ⟨m, hm⟩ := hud
    obtain ⟨q, hq⟩ := lift_mod (p : ℤ) ((x : ℤ) + 1) (k : ℤ) d
    have hyt : (((x + k * p + 1) ^ d : ℕ) : ℤ) = 1 + p * u := by
      have : (x + k * p + 1) ^ d = 1 + p * u := by omega
      exact_mod_cast this
    push_cast at hyt
    have e2 : s' + ((x : ℤ) + 1) ^ (d - 1) * d * k = p * (m - q) := by
      apply mul_left_cancel₀ hp0
      linear_combination hyt - hq - hs' + (p : ℤ) * hm
    apply hgood'
    have : ((s' + ((x : ℤ) + 1) ^ (d - 1) * d * k : ℤ) : ZMod p) = 0 := by
      rw [e2]; push_cast; simp
    push_cast at this
    rw [hc']; linear_combination this

theorem primePowerOrderLift {p x d t : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : d ≠ 0) (hbase : orderOf (x : ZMod p) = d)
    (hpow : x ^ d = 1 + p * t) (ht : ¬ (p : ℤ) ∣ (t : ℤ)) (n : ℕ) :
    orderOf (x : ZMod (p ^ (n+1))) = d * p ^ n := by
  let hmap := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
  have hdiv := orderOf_map_dvd hmap.toMonoidHom (x : ZMod (p^(n+1)))
  have hdiv' : d ∣ orderOf (x : ZMod (p^(n+1))) := by
    simpa [hmap, hbase] using hdiv
  have h := ZMod.orderOf_one_add_mul_prime hp ho (t : ℤ) ht n
  have he : (x : ZMod (p^(n+1)))^d = 1 + (p : ℕ) * (t : ℤ) := by
    exact_mod_cast congrArg (fun z : ℕ => (z : ZMod (p^(n+1)))) hpow
  rw [← he, orderOf_pow_of_dvd hd hdiv'] at h
  rw [← h, Nat.mul_div_cancel' hdiv']


theorem hasEvenPair_prime_power : ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
    A397683CRT.HasEvenPair p → A397683CRT.HasEvenPair (p^n) := by
  intro p n hp hodd hn ⟨v, hv, hv1, hord, h2⟩
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  set x := v.val with hx
  have hxv : (x : ZMod p) = v := ZMod.natCast_zmod_val v
  have hxp : x < p := ZMod.val_lt v
  have hx0 : x ≠ 0 := by
    intro h; rw [h, Nat.cast_zero] at hxv; rw [← hxv] at hv; exact not_isUnit_zero hv
  have hx1 : x + 1 ≠ p := by
    intro h
    have : ((x + 1 : ℕ) : ZMod p) = 0 := by rw [h]; exact ZMod.natCast_self p
    push_cast at this; rw [hxv] at this; rw [this] at hv1; exact not_isUnit_zero hv1
  have hxv1 : ((x + 1 : ℕ) : ZMod p) = v + 1 := by push_cast; rw [hxv]
  set d := orderOf v with hdd
  have hd0 : d ≠ 0 := by
    rw [hdd]; exact (orderOf_pos_iff.mpr (hv.isOfFinOrder)).ne'
  have hdx : orderOf (x : ZMod p) = d := by rw [hxv]
  have hdx1 : orderOf ((x + 1 : ℕ) : ZMod p) = d := by rw [hxv1, ← hord]
  obtain ⟨y, t, u, hy1, hyp, hyx, hyt, hyu, ht, hu⟩ :=
    main p x d hp hodd (by omega) (by omega) hd0 hdx hdx1
  have hyxz : (y : ZMod p) = (x : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hyx
  have hy1xz : ((y + 1 : ℕ) : ZMod p) = ((x + 1 : ℕ) : ZMod p) := by push_cast; rw [hyxz]
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k,hk⟩ := hodd; omega
  have oy : orderOf (y : ZMod (p^n)) = d*p^(n-1) := by
    have heq : n = (n-1)+1 := by omega
    conv_lhs => rw [heq]
    exact primePowerOrderLift hp hp2 hd0 (by rw [hyxz, hdx]) hyt ht (n-1)
  have oy1 : orderOf ((y+1 : ℕ) : ZMod (p^n)) = d*p^(n-1) := by
    have heq : n = (n-1)+1 := by omega
    conv_lhs => rw [heq]
    exact primePowerOrderLift hp hp2 hd0 (by rw [hy1xz, hdx1]) hyu hu (n-1)
  have hcop : ∀ z : ℕ, (z : ZMod p) ≠ 0 → IsUnit (z : ZMod (p ^ n)) := by
    intro z hz
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h; exact hz ((ZMod.natCast_eq_zero_iff z p).mpr h)
  refine ⟨(y : ZMod (p ^ n)), hcop y ?_, ?_, ?_, ?_⟩
  · rw [hyxz, hxv]; exact hv.ne_zero
  · have := hcop (y + 1) (by rw [hy1xz, hxv1]; exact hv1.ne_zero)
    push_cast at this; exact this
  · have : ((y : ZMod (p ^ n)) + 1) = ((y + 1 : ℕ) : ZMod (p ^ n)) := by push_cast; rfl
    rw [this, oy, oy1]
  · rw [oy]; exact Dvd.dvd.mul_right h2 _


def PrimeInput : Prop := ∀ p : ℕ,
  p.Prime → Odd p → p ≠ 3 → p ≠ 7 → A397683CRT.HasEvenPair p

/-- The exact local interface consumed by the checked CRT global theorem. -/
theorem primePowerInput_of_primeInput (h : PrimeInput) : A397683CRT.PrimePowerInput := by
  intro p a hp ho hp3 hp7 ha
  exact hasEvenPair_prime_power p a hp ho ha (h p hp ho hp3 hp7)

end A397683PrimePowerLift

end


section

namespace A397683Threshold
open Finset

def primeFloor (i : ℕ) : ℕ :=
  [2,3,7,11,13,17,19,23,29,31,37,41,43,47].getD i 47

def core (w : ℕ) : ℕ := if w ≤ 1 then 1 else if w ≤ 7 then 2 else 3

def bound (w : ℕ) : ℕ :=
  [0,36,324,3944,19098,73741,258542,1093162,3502580,7595456,
    16978785,38442347,96355652,321586627].getD w 0

def delta (w : ℕ) (q : ℕ → ℕ) : ℚ :=
  1 - 2 * ∑ i ∈ range w, if core w ≤ i then (1 : ℚ) / q i else 0

def sieveSquare (w : ℕ) (d : ℚ) : ℚ :=
  ((4 : ℚ) ^ core w * (1 + 2 * (w - core w : ℕ) / d) + 2) ^ 2

/-- Exact finite arithmetic for the thirteen core choices. -/
theorem table : ∀ w : Fin 14, 1 ≤ w.val →
    0 < delta w.val primeFloor ∧
    sieveSquare w.val (delta w.val primeFloor) ≤ bound w.val ∧
    (w.val ≤ 6 → bound w.val < 260000) ∧
    (7 ≤ w.val → bound w.val < ∏ i ∈ range w.val, primeFloor i) := by
  intro ⟨w, hw⟩ hw1
  change 1 ≤ w at hw1
  interval_cases w <;>
    norm_num [delta, sieveSquare, primeFloor, core, bound, sum_range_succ, prod_range_succ] at *

/-- The fourteen smallest admissible distinct factors already exceed
three halves of the unsieved exponential scale. -/
theorem fourteen_product :
    3 * 16 ^ 14 ≤ 2 * ∏ i ∈ range 14, primeFloor i := by
  decide

private theorem floor_pos : ∀ i : Fin 14, 0 < primeFloor i.val := by decide

/-- Coordinatewise larger primes make the sieve delta larger. -/
theorem delta_mono {w : ℕ} (hw : w ≤ 13) (q : ℕ → ℕ)
    (hq : ∀ i < w, primeFloor i ≤ q i) :
    delta w primeFloor ≤ delta w q := by
  unfold delta
  have hs : (∑ i ∈ range w, if core w ≤ i then (1 : ℚ) / q i else 0) ≤
      ∑ i ∈ range w, if core w ≤ i then (1 : ℚ) / primeFloor i else 0 := by
    apply sum_le_sum
    intro i hi
    split_ifs
    · have hiw := mem_range.mp hi
      have hpos : (0 : ℚ) < primeFloor i := by
        exact_mod_cast floor_pos ⟨i, by omega⟩
      apply one_div_le_one_div_of_le hpos
      exact_mod_cast hq i hiw
    · exact le_rfl
  linarith

/-- Explicit checked sieve bound, independent of the character-sum theorem. -/
theorem sieve_bound {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ 13) (q : ℕ → ℕ)
    (hq : ∀ i < w, primeFloor i ≤ q i) :
    0 < delta w q ∧ sieveSquare w (delta w q) ≤ bound w := by
  obtain ⟨hd, hb, _, _⟩ := table ⟨w, by omega⟩ hw1
  have hm := delta_mono hw q hq
  have hdq : 0 < delta w q := hd.trans_le hm
  refine ⟨hdq, le_trans ?_ hb⟩
  unfold sieveSquare
  have hdiv : (2 * (w - core w : ℕ) : ℚ) / delta w q ≤
      (2 * (w - core w : ℕ) : ℚ) / delta w primeFloor := by
    exact div_le_div_of_nonneg_left (by positivity) hd hm
  have hnonneg : 0 ≤ (4 : ℚ) ^ core w * (1 + 2 * (w - core w : ℕ) / delta w q) + 2 := by
    positivity
  gcongr

/-- If at most six factors occur, the single finite cutoff suffices. -/
theorem small_eligible {w p : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ 6) (hp : 260000 ≤ p)
    (q : ℕ → ℕ) (hq : ∀ i < w, primeFloor i ≤ q i) :
    0 < delta w q ∧ sieveSquare w (delta w q) < p := by
  obtain ⟨hd, hb⟩ := sieve_bound hw1 (by omega) q hq
  have ht := (table ⟨w, by omega⟩ hw1).2.2.1 hw
  exact ⟨hd, hb.trans_lt (by exact_mod_cast lt_of_lt_of_le ht hp)⟩

/-- With seven through thirteen factors, their product alone gives eligibility. -/
theorem medium_eligible {w p : ℕ} (hw1 : 7 ≤ w) (hw : w ≤ 13)
    (q : ℕ → ℕ) (hq : ∀ i < w, primeFloor i ≤ q i)
    (hp : (∏ i ∈ range w, q i) < p) :
    0 < delta w q ∧ sieveSquare w (delta w q) < p := by
  obtain ⟨hd, hb⟩ := sieve_bound (by omega) hw q hq
  have ht := (table ⟨w, by omega⟩ (show 1 ≤ w by omega)).2.2.2 hw1
  have hprod : (∏ i ∈ range w, primeFloor i) ≤ ∏ i ∈ range w, q i := by
    exact prod_le_prod' (fun i hi => hq i (mem_range.mp hi))
  exact ⟨hd, hb.trans_lt (by exact_mod_cast lt_of_lt_of_le ht hprod |>.trans hp)⟩

private theorem floor_le47 : ∀ i : Fin 14, primeFloor i.val ≤ 47 := by decide

private theorem prime_gap : ∀ i : Fin 13, ∀ n : Fin 48,
    primeFloor i.val < n.val → n.val < primeFloor (i.val + 1) →
      ¬ n.val.Prime ∨ n.val = 5 := by decide

/-- Sorted distinct prime factors excluding five dominate the eligible list. -/
theorem coordinate_lower {w : ℕ} (q : ℕ → ℕ)
    (hp : ∀ i < w, (q i).Prime) (h5 : ∀ i < w, q i ≠ 5)
    (hs : ∀ i j, i < j → j < w → q i < q j) :
    ∀ i, i < w → i < 14 → primeFloor i ≤ q i := by
  intro i
  induction i with
  | zero =>
    intro hi _
    simpa only [primeFloor, List.getD_cons_zero] using (hp 0 hi).two_le
  | succ i ih =>
    intro hi hi14
    have hprev := ih (by omega) (by omega)
    have hlt : primeFloor i < q (i+1) := hprev.trans_lt (hs i (i+1) (by omega) hi)
    by_contra hn
    have hn' : q (i+1) < primeFloor (i+1) := by omega
    have hu := floor_le47 ⟨i+1, hi14⟩
    change primeFloor (i+1) ≤ 47 at hu
    have hg := prime_gap ⟨i, by omega⟩ ⟨q (i+1), by omega⟩ hlt hn'
    exact hg.elim (fun h => h (hp (i+1) hi)) (h5 (i+1) hi)

/-- Elementary exponential comparison used by the unsieved case. -/
theorem unsieved_square {w : ℕ} (hw : 2 ≤ w) :
    2 * (4 ^ w + 2) ^ 2 < 3 * 16 ^ w := by
  have hz : 16 ≤ 4 ^ w := by
    calc 16 = 4 ^ 2 := by norm_num
         _ ≤ 4 ^ w := Nat.pow_le_pow_right (by omega) hw
  have he : 16 ^ w = (4 ^ w) ^ 2 := by
    rw [← pow_mul, mul_comm w 2, pow_mul]
    norm_num
  rw [he]
  nlinarith

/-- Fourteen eligible factors and factors at least sixteen thereafter beat
all remaining unsieved thresholds. -/
theorem large_product {w : ℕ} (hw : 14 ≤ w) (q : ℕ → ℕ)
    (hh : ∀ i < 14, primeFloor i ≤ q i)
    (ht : ∀ i, 14 ≤ i → i < w → 16 ≤ q i) :
    (4 ^ w + 2) ^ 2 < ∏ i ∈ range w, q i := by
  have hhead : (∏ i ∈ range 14, primeFloor i) ≤ ∏ i ∈ range 14, q i :=
    prod_le_prod' (fun i hi => hh i (mem_range.mp hi))
  have htail : 16 ^ (w-14) ≤ ∏ i ∈ range (w-14), q (14+i) := by
    calc
      16 ^ (w-14) = ∏ _i ∈ range (w-14), (16 : ℕ) := by simp
      _ ≤ ∏ i ∈ range (w-14), q (14+i) := by
        apply prod_le_prod'
        intro i hi
        exact ht (14+i) (by omega) (by have := mem_range.mp hi; omega)
  have hp : 3 * 16 ^ w ≤ 2 * ∏ i ∈ range w, q i := by
    rw [← Nat.add_sub_of_le hw, pow_add, prod_range_add]
    have hmul := Nat.mul_le_mul (fourteen_product.trans (Nat.mul_le_mul_left 2 hhead)) htail
    nlinarith
  have hb := unsieved_square (w := w) (by omega)
  omega

/-- The unsieved eligibility conclusion for any sorted factor list. -/
theorem large_eligible {w p : ℕ} (hw : 14 ≤ w) (q : ℕ → ℕ)
    (hp : ∀ i < w, (q i).Prime) (h5 : ∀ i < w, q i ≠ 5)
    (hs : ∀ i j, i < j → j < w → q i < q j)
    (hprod : (∏ i ∈ range w, q i) < p) :
    (4 ^ w + 2) ^ 2 < p := by
  apply lt_trans (large_product hw q ?_ ?_) hprod
  · intro i hi
    exact coordinate_lower q hp h5 hs i (by omega) hi
  · intro i hi hiw
    have h13 := coordinate_lower q hp h5 hs 13 (by omega) (by omega)
    have hstrict := hs 13 i (by omega) hiw
    norm_num [primeFloor] at h13
    omega

/-- The two remaining residue classes exclude the factor five from p-1. -/
theorem five_excluded {p : ℕ} (hp : p % 20 = 3 ∨ p % 20 = 7) : ¬ 5 ∣ p-1 := by
  intro h
  have hmod := Nat.mod_eq_zero_of_dvd h
  have hreduce : (p % 20) % 5 = p % 5 := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 20)
  rcases hp with hp | hp <;> omega

/-- Pure arithmetic eligibility in a form directly consumable by the character
sieve: the chosen core, positive delta, and its strict threshold inequality. -/
theorem eligible {w p : ℕ} (hw : 1 ≤ w) (hp : 260000 ≤ p) (q : ℕ → ℕ)
    (hprime : ∀ i < w, (q i).Prime) (h5 : ∀ i < w, q i ≠ 5)
    (hs : ∀ i j, i < j → j < w → q i < q j)
    (hprod : (∏ i ∈ range w, q i) < p) :
    ∃ k : ℕ, k ≤ w ∧
      let d : ℚ := 1 - 2 * ∑ i ∈ range w, if k ≤ i then (1 : ℚ) / q i else 0
      0 < d ∧ ((4 : ℚ)^k * (1 + 2 * (w-k : ℕ) / d) + 2)^2 < p := by
  by_cases hsmall : w ≤ 13
  · have hq : ∀ i < w, primeFloor i ≤ q i :=
      fun i hi => coordinate_lower q hprime h5 hs i hi (by omega)
    have hbound : 0 < delta w q ∧ sieveSquare w (delta w q) < p := by
      by_cases h6 : w ≤ 6
      · exact small_eligible hw h6 hp q hq
      · exact medium_eligible (by omega) hsmall q hq hprod
    refine ⟨core w, ?_, hbound⟩
    unfold core
    split_ifs <;> omega
  · have hlarge : 14 ≤ w := by omega
    have hbound := large_eligible hlarge q hprime h5 hs hprod
    have hz : (∑ i ∈ range w, if w ≤ i then (1 : ℚ) / q i else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [if_neg (by have := mem_range.mp hi; omega)]
    refine ⟨w, le_rfl, ?_⟩
    rw [hz]
    simp only [mul_zero, sub_zero, Nat.sub_self, Nat.cast_zero, zero_div,
      add_zero, mul_one]
    exact ⟨by norm_num, by exact_mod_cast hbound⟩

/-- The same interface with exclusion of five derived from the residue class. -/
theorem eligible_of_residue {w p : ℕ} (hw : 1 ≤ w) (hp : 260000 ≤ p)
    (hres : p % 20 = 3 ∨ p % 20 = 7) (q : ℕ → ℕ)
    (hprime : ∀ i < w, (q i).Prime) (hfactor : ∀ i < w, q i ∣ p-1)
    (hs : ∀ i j, i < j → j < w → q i < q j)
    (hprod : (∏ i ∈ range w, q i) < p) :
    ∃ k : ℕ, k ≤ w ∧
      let d : ℚ := 1 - 2 * ∑ i ∈ range w, if k ≤ i then (1 : ℚ) / q i else 0
      0 < d ∧ ((4 : ℚ)^k * (1 + 2 * (w-k : ℕ) / d) + 2)^2 < p := by
  apply eligible hw hp q hprime ?_ hs hprod
  intro i hi heq
  exact five_excluded hres (heq ▸ hfactor i hi)

end A397683Threshold

end

section

namespace A397683Threshold
open Finset

/-- Increasing distinct prime-factor enumeration, extended by zero. -/
noncomputable def sortedFactors (n i : ℕ) : ℕ :=
  if hi : i < n.primeFactors.card then n.primeFactors.orderEmbOfFin rfl ⟨i, hi⟩ else 0

lemma sortedFactors_mem (n i : ℕ) (hi : i < n.primeFactors.card) :
    sortedFactors n i ∈ n.primeFactors := by
  simp only [sortedFactors, dif_pos hi]
  exact orderEmbOfFin_mem _ _ _

lemma sortedFactors_strict (n i j : ℕ) (hij : i < j) (hj : j < n.primeFactors.card) :
    sortedFactors n i < sortedFactors n j := by
  have hi : i < n.primeFactors.card := hij.trans hj
  simp only [sortedFactors, dif_pos hi, dif_pos hj]
  exact (n.primeFactors.orderEmbOfFin rfl).strictMono hij

lemma prod_sortedFactors (n : ℕ) :
    (∏ i ∈ range n.primeFactors.card, sortedFactors n i) = ∏ q ∈ n.primeFactors, q := by
  classical
  apply prod_bij (fun i _ => sortedFactors n i)
  · intro i hi
    exact sortedFactors_mem n i (mem_range.mp hi)
  · intro i hi j hj heq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only [sortedFactors, dif_pos hi', dif_pos hj'] at heq
    exact congrArg Fin.val ((n.primeFactors.orderEmbOfFin rfl).injective heq)
  · intro q hq
    let i := (n.primeFactors.orderIsoOfFin rfl).symm ⟨q, hq⟩
    refine ⟨i.val, mem_range.mpr i.isLt, ?_⟩
    simp only [sortedFactors, dif_pos i.isLt]
    change ↑(n.primeFactors.orderIsoOfFin rfl i) = q
    simp [i]
  · intro i _
    rfl

/-- Sieve eligibility directly from the actual distinct prime factors of p-1. -/
theorem primeFactors_eligible (p : ℕ) (hp : 260000 ≤ p)
    (hres : p % 20 = 3 ∨ p % 20 = 7) :
    ∃ k : ℕ, k ≤ (p-1).primeFactors.card ∧
      let w := (p-1).primeFactors.card
      let d : ℚ := 1 - 2 * ∑ i ∈ range w,
        if k ≤ i then (1 : ℚ) / sortedFactors (p-1) i else 0
      0 < d ∧ ((4 : ℚ)^k * (1 + 2 * (w-k : ℕ) / d) + 2)^2 < p := by
  have hw : 1 ≤ (p-1).primeFactors.card := by
    exact card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  apply eligible_of_residue hw hp hres (sortedFactors (p-1))
  · intro i hi
    exact Nat.prime_of_mem_primeFactors (sortedFactors_mem _ _ hi)
  · intro i hi
    exact Nat.dvd_of_mem_primeFactors (sortedFactors_mem _ _ hi)
  · intro i j hij hj
    exact sortedFactors_strict _ _ _ hij hj
  · rw [prod_sortedFactors]
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < p-1) (Nat.prod_primeFactors_dvd _))
      (by omega)

end A397683Threshold

end

section

namespace A397683Threshold
open Finset

noncomputable def factorCore (N k : ℕ) : Finset ℕ :=
  (range k).image (sortedFactors N)

noncomputable def factorTail (N k : ℕ) : Finset ℕ :=
  ((range N.primeFactors.card).filter (fun i => k ≤ i)).image (sortedFactors N)

lemma sortedFactors_inj {N i j : ℕ} (hi : i < N.primeFactors.card)
    (hj : j < N.primeFactors.card) (heq : sortedFactors N i = sortedFactors N j) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact (ne_of_lt (sortedFactors_strict N i j hij hj)) heq
  · exact (ne_of_lt (sortedFactors_strict N j i hji hi)) heq.symm

lemma factorCore_subset (N k : ℕ) (hk : k ≤ N.primeFactors.card) :
    factorCore N k ⊆ N.primeFactors := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
  exact sortedFactors_mem N i ((mem_range.mp hi).trans_le hk)

lemma factorTail_subset (N k : ℕ) : factorTail N k ⊆ N.primeFactors := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
  exact sortedFactors_mem N i (mem_range.mp (mem_filter.mp hi).1)

lemma factorCore_card (N k : ℕ) (hk : k ≤ N.primeFactors.card) :
    (factorCore N k).card = k := by
  unfold factorCore
  rw [card_image_iff.mpr ?_, card_range]
  intro i hi j hj heq
  exact sortedFactors_inj ((mem_range.mp hi).trans_le hk) ((mem_range.mp hj).trans_le hk) heq

lemma factorTail_card (N k : ℕ) : (factorTail N k).card = N.primeFactors.card-k := by
  have hset : (range N.primeFactors.card).filter (fun i => k ≤ i) = Ico k N.primeFactors.card := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  unfold factorTail
  rw [card_image_iff.mpr ?_, hset, Nat.card_Ico]
  intro i hi j hj heq
  exact sortedFactors_inj (mem_range.mp (mem_filter.mp hi).1)
    (mem_range.mp (mem_filter.mp hj).1) heq

lemma factorCore_disjoint_factorTail (N k : ℕ) (hk : k ≤ N.primeFactors.card) :
    Disjoint (factorCore N k) (factorTail N k) := by
  rw [disjoint_left]
  intro q hq ht
  obtain ⟨i,hi,hqi⟩ := mem_image.mp hq
  obtain ⟨j,hj,hqj⟩ := mem_image.mp ht
  have hi' := mem_range.mp hi
  obtain ⟨hj',hjk⟩ := mem_filter.mp hj
  have hji := sortedFactors_inj (hi'.trans_le hk) (mem_range.mp hj') (hqi.trans hqj.symm)
  omega

lemma factorCore_union_factorTail (N k : ℕ) (hk : k ≤ N.primeFactors.card) :
    factorCore N k ∪ factorTail N k = N.primeFactors := by
  apply Subset.antisymm
  · exact union_subset (factorCore_subset N k hk) (factorTail_subset N k)
  · intro q hq
    let i := (N.primeFactors.orderIsoOfFin rfl).symm ⟨q,hq⟩
    have hqi : sortedFactors N i.val = q := by
      simp only [sortedFactors, dif_pos i.isLt]
      change ↑(N.primeFactors.orderIsoOfFin rfl i) = q
      simp [i]
    by_cases hi : i.val < k
    · exact mem_union_left _ (mem_image.mpr ⟨i.val, mem_range.mpr hi, hqi⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i.val,
        mem_filter.mpr ⟨mem_range.mpr i.isLt, by omega⟩,hqi⟩)

lemma factorCore_prime (N k q : ℕ) (hk : k ≤ N.primeFactors.card)
    (hq : q ∈ factorCore N k) : q.Prime :=
  Nat.prime_of_mem_primeFactors (factorCore_subset N k hk hq)

lemma factorTail_prime (N k q : ℕ) (hq : q ∈ factorTail N k) : q.Prime :=
  Nat.prime_of_mem_primeFactors (factorTail_subset N k hq)

/-- Reindex any tail sum from its actual factors to the sorted coordinates. -/
lemma factorTail_sum {R : Type*} [AddCommMonoid R] (N k : ℕ) (f : ℕ → R) :
    (∑ q ∈ factorTail N k, f q) =
      ∑ i ∈ range N.primeFactors.card, if k ≤ i then f (sortedFactors N i) else 0 := by
  classical
  unfold factorTail
  rw [sum_image]
  · exact sum_filter _ _
  · intro i hi j hj heq
    exact sortedFactors_inj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) heq

/-- Exact bridge from the checked rational delta to the real character sieve. -/
lemma factorTail_delta_real (N k : ℕ) :
    ((1 - 2 * ∑ i ∈ range N.primeFactors.card,
      if k ≤ i then (1 : ℚ) / sortedFactors N i else 0 : ℚ) : ℝ) =
      1 - 2 * ∑ q ∈ factorTail N k, (1 : ℝ) / q := by
  rw [factorTail_sum]
  push_cast
  simp only [apply_ite, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_zero]

/-- The exact arithmetic threshold in the real-valued finite-set form used by
the character sieve. -/
theorem primeFactors_real_eligible (p : ℕ) (hp : 260000 ≤ p)
    (hres : p % 20 = 3 ∨ p % 20 = 7) :
    ∃ k : ℕ, k ≤ (p-1).primeFactors.card ∧
      let d : ℝ := 1 - 2 * ∑ q ∈ factorTail (p-1) k, (1 : ℝ) / q
      0 < d ∧
        ((4 : ℝ) ^ (factorCore (p-1) k).card *
          (1 + 2 * ((factorTail (p-1) k).card : ℝ) / d) + 2)^2 < p := by
  obtain ⟨k,hk,hd,hbound⟩ := primeFactors_eligible p hp hres
  refine ⟨k,hk,?_⟩
  dsimp only
  rw [factorCore_card _ _ hk, factorTail_card, ← factorTail_delta_real]
  constructor
  · exact_mod_cast hd
  · exact_mod_cast hbound

end A397683Threshold

end


section

/-! Known prime-pair constructions adapted from OMA PR30020,
credit PanPapag's reciprocal witnesses and finite certificates, Ciphore's
original reduction, and the published Codex reduction author. The reflection
and even-order interfaces below are new integration lemmas. -/
namespace A397683GoodPrimes

namespace QuarterPair

theorem pair {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ 4 ∣ orderOf x ∧ orderOf x = orderOf (x+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))
  have hm : (-1 : ZMod p) ≠ 1 := by intro h; apply ht; linear_combination -h
  by_cases hd : 4 ∣ orderOf (2 : ZMod p)
  · let v : ZMod p := 2⁻¹
    have hv : -v+1 = v := by dsimp [v]; field_simp; ring
    refine ⟨-v, neg_ne_zero.mpr (inv_ne_zero ht), by rw [hv]; exact inv_ne_zero ht, ?_⟩
    rw [hv]
    have hvd : 4 ∣ orderOf v := by
      let u := Units.mk0 (2 : ZMod p) ht
      change 4 ∣ orderOf (↑u⁻¹ : ZMod p)
      rw [orderOf_units, orderOf_inv, ← orderOf_units]
      exact hd
    have hdiv : orderOf v ∣ 2 * orderOf (-v) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, show v^2 = (-v)^2 by ring, ← pow_mul, Nat.mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have h := hvd.trans hdiv
    have e : Even (orderOf (-v)) := ⟨orderOf (-v)/2, by omega⟩
    have e' : Even (orderOf v) := ⟨orderOf v/2, by omega⟩
    have eq : orderOf (-v) = orderOf v := by
      apply Nat.dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        rw [e'.neg_pow, pow_orderOf_eq_one]
      · apply orderOf_dvd_of_pow_eq_one
        simpa only [e.neg_pow] using pow_orderOf_eq_one (-v)
    exact ⟨by rwa [eq], eq⟩
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3))
  have hi' : i^2 = -1 := by simpa [pow_two] using hi.symm
  let x := (i-1)/2
  let y := (i+1)/2
  have he : x+1 = y := by dsimp [x,y]; field_simp; ring
  have fourth (z : ZMod p) (hz : z = x ∨ z = y) : z^4*4 = -1 := by
    rcases hz with rfl|rfl
    · dsimp [x]; field_simp; linear_combination (4*i^2-16*i+20)*hi'
    · dsimp [y]; field_simp; linear_combination (4*i^2+16*i+20)*hi'
  let d := orderOf (2 : ZMod p)
  obtain ⟨k,hk,hdk⟩ : ∃ k : ℕ, Odd k ∧ d ∣ 2*k := by
    change ¬4 ∣ d at hd
    by_cases hh : 2 ∣ d
    · exact ⟨d/2, ⟨d/4, by omega⟩, by simpa only [Nat.mul_div_cancel' hh] using (dvd_refl d)⟩
    · exact ⟨d, ⟨d/2, by omega⟩, dvd_mul_left _ _⟩
  have h4 : (4 : ZMod p)^k = 1 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hdk
  have ord (z : ZMod p) (hz : z = x ∨ z = y) : 4 ∣ orderOf z := by
    have hh := congrArg (fun v : ZMod p => v^k) (fourth z hz)
    simp only [mul_pow, h4, mul_one, hk.neg_one_pow] at hh
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hh
    have eight : orderOf (z^k) = 2^(2+1) := by
      apply orderOf_eq_prime_pow (p := 2) (n := 2)
      · change (z^k)^4 ≠ 1; rw [hh]; exact hm
      · change (z^k)^8 = 1
        rw [show 8 = 4*2 by decide, pow_mul, hh]; norm_num
    exact (show 4 ∣ 8 by decide).trans (by rw [← show orderOf (z^k) = 8 from eight]; exact orderOf_pow_dvd k)
  have nx (z : ZMod p) (hz : z = x ∨ z = y) : z ≠ 0 := by
    intro h
    simpa [h] using fourth z hz
  refine ⟨x,nx x (.inl rfl), by rw [he]; exact nx y (.inr rfl), ord x (.inl rfl), ?_⟩
  rw [he]
  have hxy : x^4 = y^4 := by
    apply mul_right_cancel₀ (show (4 : ZMod p) ≠ 0 by convert mul_ne_zero ht ht using 1; norm_num)
    rw [fourth x (.inl rfl), fourth y (.inr rfl)]
  have eq := congrArg orderOf hxy
  rw [orderOf_pow_of_dvd (by decide) (ord x (.inl rfl)), orderOf_pow_of_dvd (by decide) (ord y (.inr rfl))] at eq
  have := ord x (.inl rfl)
  have := ord y (.inr rfl)
  omega
end QuarterPair


namespace SmallPrimePairs
private def witness : ℕ → ℕ × ℕ
  | 5 => (2, 4)
  | 11 => (3, 5)
  | 13 => (6, 12)
  | 17 => (8, 8)
  | 19 => (4, 9)
  | 23 => (2, 11)
  | 29 => (23, 7)
  | 31 => (9, 15)
  | 37 => (33, 9)
  | 41 => (20, 20)
  | 43 => (9, 21)
  | 47 => (2, 23)
  | 53 => (15, 13)
  | 59 => (3, 29)
  | 61 => (15, 15)
  | 67 => (14, 11)
  | 71 => (2, 35)
  | 73 => (13, 72)
  | 79 => (21, 13)
  | 83 => (3, 41)
  | 89 => (9, 44)
  | 97 => (19, 32)
  | 101 => (24, 25)
  | 103 => (8, 17)
  | 107 => (3, 53)
  | 109 => (21, 27)
  | 113 => (56, 28)
  | 127 => (17, 63)
  | 131 => (62, 13)
  | 137 => (59, 17)
  | 139 => (44, 23)
  | 149 => (5, 37)
  | 151 => (123, 25)
  | 157 => (7, 52)
  | 163 => (21, 27)
  | 167 => (2, 83)
  | _ => (0, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert : ∀ i : Fin 170, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 7 →
    let (x,d) := witness i.val
    1 ≤ x ∧ x+1 < i.val ∧ 0 < d ∧
    ((x : ZMod i.val)^d = 1 ∧ ∀ j : Fin d, 0 < j.val → (x : ZMod i.val)^j.val ≠ 1) ∧
    (((x+1 : ℕ) : ZMod i.val)^d = 1 ∧ ∀ j : Fin d, 0 < j.val → ((x+1 : ℕ) : ZMod i.val)^j.val ≠ 1) := by
  decide

theorem small {p : ℕ} (hp : p.Prime) (hb : p < 170) (h2 : p ≠ 2) (h3 : p ≠ 3) (h7 : p ≠ 7) :
    ∃ x d : ℕ, 1 ≤ x ∧ x+1 < p ∧ d ≠ 0 ∧ orderOf (x : ZMod p) = d ∧
      orderOf ((x+1 : ℕ) : ZMod p) = d := by
  have h := cert ⟨p,hb⟩ hp h2 h3 h7
  generalize he : witness p = w
  obtain ⟨x,d⟩ := w
  simp only at h
  rw [he] at h
  obtain ⟨hx,hp',hd,⟨ha,ha'⟩,hb',hb''⟩ := h
  exact ⟨x,d,hx,hp',hd.ne', (orderOf_eq_iff hd).mpr ⟨ha,fun m hm => ha' ⟨m,hm⟩⟩,
    (orderOf_eq_iff hd).mpr ⟨hb',fun m hm => hb'' ⟨m,hm⟩⟩⟩
end SmallPrimePairs


theorem reciprocalRootPrime {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hr : p % 5 = 1 ∨ p % 5 = 4) : ∃ x : ZMod p, x*(x+1)=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : IsSquare (p : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases hr with h | h <;> rw [h]
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) ho).mp h5
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨(s-1)/2, ?_⟩
  field_simp
  push_cast at hs
  linear_combination -hs



/-- Negation doubles an odd multiplicative order in an odd prime field. -/
theorem odd_order_neg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ZMod p) (ho : Odd (orderOf x)) :
    orderOf (-x) = 2 * orderOf x := by
  let : Fact p.Prime := ⟨hp⟩
  rw [neg_eq_neg_one_mul, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
  · simp [orderOf_neg_one, ringChar.eq (ZMod p) p, hp2]
  · simp [orderOf_neg_one, ringChar.eq (ZMod p) p, hp2, ho]

/-- Reflecting an odd-order adjacent pair makes both orders even. -/
theorem evenize {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ZMod p) (hx : x ≠ 0) (hy : x+1 ≠ 0)
    (he : orderOf x = orderOf (x+1)) :
    ∃ y : ZMod p, y ≠ 0 ∧ y+1 ≠ 0 ∧
      orderOf y = orderOf (y+1) ∧ 2 ∣ orderOf y := by
  by_cases hd : Even (orderOf x)
  · exact ⟨x, hx, hy, he, even_iff_two_dvd.mp hd⟩
  have ho : Odd (orderOf x) := Nat.not_even_iff_odd.mp hd
  have ho' : Odd (orderOf (x+1)) := he ▸ ho
  refine ⟨-x-1, ?_, ?_, ?_, ?_⟩
  · simpa only [show -x-1 = -(x+1) by ring, ne_eq, neg_eq_zero] using hy
  · simpa only [sub_add_cancel, ne_eq, neg_eq_zero] using hx
  · rw [show (-x-1)+1 = -x by ring, show -x-1 = -(x+1) by ring]
    rw [odd_order_neg hp hp2 (x+1) ho', odd_order_neg hp hp2 x ho, he]
  · rw [show -x-1 = -(x+1) by ring, odd_order_neg hp hp2 (x+1) ho']
    exact dvd_mul_right 2 _

/-- Reciprocal pairs have equal multiplicative orders. -/
theorem reciprocal_pair {p : ℕ} (hp : p.Prime) (x : ZMod p) (h : x*(x+1)=1) :
    x ≠ 0 ∧ x+1 ≠ 0 ∧ orderOf x = orderOf (x+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := ⟨x,x+1,h,by rwa [mul_comm]⟩
  have hx : x ≠ 0 := by intro hz; simp [hz] at h
  have hy : x+1 ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨hx, hy, ?_⟩
  change orderOf (u : ZMod p) = orderOf ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
  rw [orderOf_units, orderOf_units, orderOf_inv]

/-- All nonexceptional odd primes below170 have an even-order adjacent pair. -/
theorem small_even_pair {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hb : p < 170) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧
      orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x := by
  obtain ⟨x,d,hx,hxp,hd,he,he'⟩ := SmallPrimePairs.small hp hb hp2 hp3 hp7
  apply evenize hp hp2 (x : ZMod p)
  · intro h
    have hh := (ZMod.natCast_eq_zero_iff x p).mp h
    exact Nat.not_dvd_of_pos_of_lt hx (by omega) hh
  · intro h
    have hh : p ∣ x+1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by omega) hxp hh
  · simpa only [Nat.cast_add, Nat.cast_one] using he.trans he'.symm

/-- The already elementary residue classes have an even-order adjacent pair. -/
theorem outside_even_pair {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ho : Odd p) (hres : ¬ (p % 20 = 3 ∨ p % 20 = 7)) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧
      orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x := by
  by_cases h4 : p % 4 = 1
  · obtain ⟨x,hx,hy,hd,he⟩ := QuarterPair.pair hp h4
    exact ⟨x,hx,hy,he,(by decide : 2 ∣ 4).trans hd⟩
  by_cases h5 : p % 5 = 1 ∨ p % 5 = 4
  · obtain ⟨x,hx⟩ := reciprocalRootPrime hp hp2 h5
    obtain ⟨ha,hb,he⟩ := reciprocal_pair hp x hx
    exact evenize hp hp2 x ha hb he
  have h50 : p % 5 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)
    have : p = 5 := he.symm
    subst p
    norm_num at h4
  have hmod (k : ℕ) (hk : k ∣ 20) : (p % 20) % k = p % k :=
    Nat.mod_mod_of_dvd p hk
  have h₄ := hmod 4 (by decide)
  have h₅ := hmod 5 (by decide)
  have h₂ := hmod 2 (by decide)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ho
  have hb := Nat.mod_lt p (by decide : 0 < 20)
  apply (hres ?_).elim
  generalize p % 20 = r at *
  interval_cases r <;> norm_num at * <;> omega

/-- Unit-valued interface for the lifting and CRT assembly. -/
theorem even_pair_units {p : ℕ} (hp : p.Prime)
    (h : ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧
      orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x) :
    ∃ x : ZMod p, IsUnit x ∧ IsUnit (x+1) ∧
      orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy,he,hd⟩ := h
  exact ⟨x, isUnit_iff_ne_zero.mpr hx, isUnit_iff_ne_zero.mpr hy, he, hd⟩

/-- Assemble the elementary cases with the two remaining residue classes. -/
theorem assemble_prime_pair
    (remaining : ∀ p : ℕ, p.Prime → Odd p → 170 ≤ p →
      (p % 20 = 3 ∨ p % 20 = 7) →
      ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧
        orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    ∃ x : ZMod p, IsUnit x ∧ IsUnit (x+1) ∧
      orderOf x = orderOf (x+1) ∧ 2 ∣ orderOf x := by
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨j,hj⟩ := ho; omega
  apply even_pair_units hp
  by_cases hb : p < 170
  · exact small_even_pair hp hp2 hp3 hp7 hb
  · by_cases hres : p % 20 = 3 ∨ p % 20 = 7
    · exact remaining p hp ho (by omega) hres
    · exact outside_even_pair hp hp2 ho hres

end A397683GoodPrimes

end


section

-- Checked component bodies for concatenation after import OMAStatements.S_oeis_a397683.
-- Characters.lean is intentionally omitted. No local imports are required.


section TensorBudgetLegacy

open Finset
noncomputable section
namespace A397683Tensor

/-- Local density of elements free from one prime divisor. -/
def theta (r : ℕ) : ℝ := (r - 1 : ℝ) / r

/-- A principal term, followed by the r-1 nonprincipal terms of the r-projector. -/
def coefficient (r : ℕ) : Option (Fin (r - 1)) → ℝ
  | none => theta r
  | some _ => -(1 / (r : ℝ))

@[simp] theorem coefficient_none (r : ℕ) : coefficient r none = theta r := rfl
@[simp] theorem coefficient_some (r : ℕ) (j : Fin (r - 1)) :
    coefficient r (some j) = -(1 / (r : ℝ)) := rfl

theorem theta_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ theta r := by
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) (Nat.cast_nonneg r)

/-- The crucial normalized local L1 budget: exactly twice the local density. -/
theorem coefficient_l1 (r : ℕ) (hr : 1 ≤ r) :
    (∑ j : Option (Fin (r - 1)), |coefficient r j|) = 2 * theta r := by
  rw [Fintype.sum_option]
  simp only [coefficient_none, coefficient_some, abs_of_nonneg (theta_nonneg hr), abs_neg,
    abs_div, abs_one, abs_of_nonneg (show (0 : ℝ) ≤ r from Nat.cast_nonneg r), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hr, Nat.cast_one]
  unfold theta
  ring

/-- Tensor weights on choices of the local principal/nonprincipal index. -/
def tensorCoefficient {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (j : ∀ i, Option (Fin (r i - 1))) : ℝ := ∏ i, coefficient (r i) (j i)

/-- The all-principal coefficient is exactly the product of local densities. -/
theorem tensor_principal {ι : Type*} [Fintype ι] (r : ι → ℕ) :
    tensorCoefficient r (fun _ => none) = ∏ i, theta (r i) := by
  simp only [tensorCoefficient, coefficient_none]

/-- The full tensor has the sharp theta(e) W(e) coefficient budget. -/
theorem tensor_l1 {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i) :
    (∑ j : ∀ i, Option (Fin (r i - 1)), |tensorCoefficient r j|) =
      (∏ i, theta (r i)) * 2 ^ Fintype.card ι := by
  classical
  simp only [tensorCoefficient, abs_prod]
  rw [← Fintype.prod_sum (fun i (j : Option (Fin (r i - 1))) => |coefficient (r i) j|)]
  simp_rw [coefficient_l1 _ (hr _)]
  rw [prod_mul_distrib]
  simp only [prod_const, card_univ]
  exact mul_comm _ _

/-- Coprime component orders multiply in a finite product. -/
theorem orderOf_prod_of_pairwise_coprime {ι G : Type*} [CommGroup G]
    (s : Finset ι) (f : ι → G)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (orderOf (f i)) (orderOf (f j))) :
    orderOf (∏ i ∈ s, f i) = ∏ i ∈ s, orderOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have htail : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (orderOf (f a)) (orderOf (f b)) := by
      intro a ha b hb hab
      exact hc a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    rw [prod_insert hi, prod_insert hi,
      (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [ih htail]
    · rw [ih htail, Nat.coprime_prod_right_iff]
      intro j hj
      exact hc i (mem_insert_self _ _) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

/-- With coprime orders, a trivial product forces every component to be trivial. -/
theorem coprime_product_eq_one_iff {ι G : Type*} [CommGroup G]
    (s : Finset ι) (f : ι → G)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (orderOf (f i)) (orderOf (f j))) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  rw [← orderOf_eq_one_iff, orderOf_prod_of_pairwise_coprime s f hc]
  have hall : (∏ i ∈ s, orderOf (f i)) = 1 ↔ ∀ i ∈ s, orderOf (f i) = 1 := by
    constructor
    · intro h i hi
      apply Nat.eq_one_of_dvd_one
      rw [← h]
      exact dvd_prod_of_mem (fun j => orderOf (f j)) hi
    · exact fun h => prod_eq_one h
  rw [hall]
  simp only [orderOf_eq_one_iff]

/-- The character selected by one principal/nonprincipal local index. -/
def localCharacter {M : Type*} [CommMonoid M] (χ : MulChar M ℂ) (r : ℕ) :
    Option (Fin (r - 1)) → MulChar M ℂ
  | none => 1
  | some j => χ ^ (j.val + 1)

/-- Every local character has order dividing its assigned prime. -/
theorem localCharacter_order_dvd {M : Type*} [CommMonoid M]
    (χ : MulChar M ℂ) (r : ℕ) (hχ : orderOf χ = r)
    (j : Option (Fin (r - 1))) : orderOf (localCharacter χ r j) ∣ r := by
  cases j with
  | none => simp only [localCharacter, orderOf_one, one_dvd]
  | some j => simpa only [localCharacter, hχ] using (orderOf_pow_dvd (x := χ) (j.val + 1))

/-- At prime order, every nonprincipal local index is genuinely nontrivial. -/
theorem localCharacter_eq_one_iff {M : Type*} [CommMonoid M]
    (χ : MulChar M ℂ) (r : ℕ) (hr : r.Prime) (hχ : orderOf χ = r)
    (j : Option (Fin (r - 1))) : localCharacter χ r j = 1 ↔ j = none := by
  cases j with
  | none => simp [localCharacter]
  | some j =>
    have hj : j.val + 1 < r := by have := j.isLt; omega
    have hc : (orderOf χ).Coprime (j.val + 1) := by
      rw [hχ]
      exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj)
    have ho : orderOf (χ ^ (j.val + 1)) = r := hc.orderOf_pow.trans hχ
    simp only [localCharacter, reduceCtorEq, iff_false]
    intro h
    have he := congrArg orderOf h
    rw [ho, orderOf_one] at he
    exact hr.ne_one he

/-- The all-principal tensor index is the only trivial character product. -/
theorem tensor_character_eq_one_iff {ι M : Type*} [Fintype ι] [CommMonoid M]
    (r : ι → ℕ) (χ : ι → MulChar M ℂ)
    (hr : ∀ i, (r i).Prime) (hχ : ∀ i, orderOf (χ i) = r i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (r i) (r j))
    (j : ∀ i, Option (Fin (r i - 1))) :
    (∏ i, localCharacter (χ i) (r i) (j i)) = 1 ↔ ∀ i, j i = none := by
  classical
  have hp : ∀ i ∈ (univ : Finset ι), ∀ k ∈ (univ : Finset ι), i ≠ k →
      Nat.Coprime (orderOf (localCharacter (χ i) (r i) (j i)))
        (orderOf (localCharacter (χ k) (r k) (j k))) := by
    intro i _ k _ hik
    exact (hc i k hik).of_dvd
      (localCharacter_order_dvd (χ i) (r i) (hχ i) (j i))
      (localCharacter_order_dvd (χ k) (r k) (hχ k) (j k))
  rw [coprime_product_eq_one_iff _ _ hp]
  simp only [mem_univ, forall_const, localCharacter_eq_one_iff _ _ (hr _) (hχ _)]

/-- The budgeted local coefficient vector is the actual prime-free projector. -/
theorem local_factor_value {M : Type*} [CommMonoid M]
    (χ : MulChar M ℂ) (r : ℕ) (hr : 1 ≤ r) (hχ : χ ^ r = 1) (x : Mˣ) :
    (∑ j : Option (Fin (r - 1)), (coefficient r j : ℂ) *
      localCharacter χ r j (x : M)) = if χ (x : M) = 1 then 0 else 1 := by
  classical
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hr)
  have ht : (theta r : ℂ) = 1 - 1 / (r : ℂ) := by
    simp only [theta, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
    rw [sub_div, div_self hr0]
  have hp : χ (x : M) ^ r = 1 := by
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
      congrArg (fun ψ : MulChar M ℂ => ψ (x : M)) hχ
  have hk : (∑ j ∈ range r, χ (x : M) ^ j) =
      if χ (x : M) = 1 then (r : ℂ) else 0 := by
    by_cases hx : χ (x : M) = 1
    · simp [hx]
    · rw [if_neg hx]
      have hh := geom_sum_mul (χ (x : M)) r
      rw [hp, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hx)
  have hs : (∑ j : Fin (r - 1), χ (x : M) ^ (j.val + 1)) + 1 =
      if χ (x : M) = 1 then (r : ℂ) else 0 := by
    rw [← Finset.sum_range (n := r - 1) (fun j => χ (x : M) ^ (j + 1))]
    have hh := sum_range_succ' (fun j => χ (x : M) ^ j) (r - 1)
    rw [Nat.sub_add_cancel hr, pow_zero, hk] at hh
    exact hh.symm
  rw [Fintype.sum_option]
  simp only [coefficient_none, coefficient_some, localCharacter, MulChar.one_apply_coe,
    MulChar.pow_apply_coe, mul_one, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast]
  rw [ht, ← mul_sum]
  by_cases hx : χ (x : M) = 1
  · rw [if_pos hx] at hs ⊢
    have hd : (1 / (r : ℂ)) * r = 1 := one_div_mul_cancel hr0
    linear_combination -(1 / (r : ℂ)) * hs - hd
  · rw [if_neg hx] at hs ⊢
    linear_combination -(1 / (r : ℂ)) * hs

/-- The tensor weights expand the product of the actual local projectors. -/
theorem tensor_expansion {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (r : ι → ℕ) (χ : ι → MulChar M ℂ) (x : Mˣ) :
    (∏ i, ∑ j : Option (Fin (r i - 1)), (coefficient (r i) j : ℂ) *
      localCharacter (χ i) (r i) j (x : M)) =
    ∑ j : ∀ i, Option (Fin (r i - 1)), (tensorCoefficient r j : ℂ) *
      (∏ i, localCharacter (χ i) (r i) (j i)) (x : M) := by
  classical
  let ev : MulChar M ℂ →* ℂ :=
    { toFun := fun ψ => ψ (x : M)
      map_one' := MulChar.one_apply_coe x
      map_mul' := fun ψ η => MulChar.mul_apply ψ η (x : M) }
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j _
  have he : (∏ i, localCharacter (χ i) (r i) (j i)) (x : M) =
      ∏ i, localCharacter (χ i) (r i) (j i) (x : M) := by
    exact map_prod ev _ _
  rw [he, tensorCoefficient]
  have hcast : ((∏ i, coefficient (r i) (j i) : ℝ) : ℂ) =
      ∏ i, (coefficient (r i) (j i) : ℂ) := map_prod Complex.ofRealHom _ _
  rw [hcast, prod_mul_distrib]

/-- The expanded tensor is the simultaneous kernel-avoidance indicator on units. -/
theorem tensor_indicator {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (r : ι → ℕ) (χ : ι → MulChar M ℂ) (hr : ∀ i, 1 ≤ r i)
    (hχ : ∀ i, χ i ^ r i = 1) (x : Mˣ) :
    (∑ j : ∀ i, Option (Fin (r i - 1)), (tensorCoefficient r j : ℂ) *
      (∏ i, localCharacter (χ i) (r i) (j i)) (x : M)) =
      if ∀ i, χ i (x : M) ≠ 1 then 1 else 0 := by
  classical
  rw [← tensor_expansion r χ x]
  simp_rw [local_factor_value _ _ (hr _) (hχ _) x]
  by_cases h : ∀ i, χ i (x : M) ≠ 1
  · simp only [if_neg (h _), prod_const_one, if_pos h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    exact if_pos hi

/-- The all-field-element expansion vanishes at zero, even for an empty prime tensor. -/
theorem tensor_at_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ) :
    (∑ j : ∀ i, Option (Fin (r i - 1)), (tensorCoefficient r j : ℂ) *
      (∏ i, localCharacter (χ i) (r i) (j i)) (0 : F)) = 0 := by
  have h0 (ψ : MulChar F ℂ) : ψ 0 = 0 := ψ.map_nonunit not_isUnit_zero
  simp only [h0, mul_zero, sum_const_zero]

end A397683Tensor


end -- noncomputable section


end TensorBudgetLegacy


section JacobiBoundsLegacy

open Finset
namespace A397683Characters

/-- Consecutive-argument character correlations are signed Jacobi sums. -/
theorem consecutive_character_sum {F R : Type*} [CommRing F] [Fintype F]
    [CommRing R] (χ ψ : MulChar F R) :
    (∑ x : F, χ x * ψ (x + 1)) = χ (-1) * jacobiSum χ ψ := by
  classical
  calc
    _ = ∑ x : F, χ (-x) * ψ (-x + 1) := (Equiv.sum_comp (Equiv.neg F) _).symm
    _ = χ (-1) * jacobiSum χ ψ := by
      rw [jacobiSum, mul_sum]
      apply sum_congr rfl
      intro x _
      have hn : χ (-x) = χ (-1) * χ x := by rw [← neg_one_mul x, map_mul]
      rw [hn, show -x + 1 = 1 - x by rw [sub_eq_add_neg, add_comm]]
      exact mul_assoc _ _ _

/-- Complex conjugation inverts both multiplicative characters. -/
theorem star_jacobiSum {F : Type*} [CommRing F] [Fintype F]
    (χ ψ : MulChar F ℂ) : star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  simp only [jacobiSum, star_sum, star_mul, MulChar.star_apply', mul_comm]

/-- The sharp squared Jacobi norm in the generic, nontrivial case. -/
theorem jacobiSum_normSq {F : Type*} [Field F] [Fintype F]
    (χ ψ : MulChar F ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    Complex.normSq (jacobiSum χ ψ) = (Fintype.card F : ℝ) := by
  have hc : ringChar ℂ ≠ ringChar F := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
  have hm := jacobiSum_mul_jacobiSum_inv hc hχ hψ hχψ
  rw [← star_jacobiSum] at hm
  have hm' : (Complex.normSq (jacobiSum χ ψ) : ℂ) = (Fintype.card F : ℂ) := by
    simpa only [Complex.star_def, Complex.mul_conj] using hm
  exact_mod_cast hm'

/-- The generic Jacobi correlation has the exact square-root bound. -/
theorem jacobiSum_norm {F : Type*} [Field F] [Fintype F]
    (χ ψ : MulChar F ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = Real.sqrt (Fintype.card F : ℝ) := by
  rw [Complex.norm_def, jacobiSum_normSq χ ψ hχ hψ hχψ]

/-- Every character has norm one at a unit, including the trivial character. -/
theorem character_norm_at_unit {M : Type*} [CommMonoid M] [Fintype Mˣ]
    (χ : MulChar M ℂ) (x : Mˣ) : ‖χ (x : M)‖ = 1 := by
  have hp : χ (x : M) ^ Fintype.card Mˣ = 1 := by
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
      congrArg (fun ψ : MulChar M ℂ => ψ (x : M)) χ.pow_card_eq_one
  exact Complex.norm_eq_one_of_pow_eq_one hp Fintype.card_ne_zero

/-- All Jacobi terms other than the double-principal term have norm at most sqrt(q). -/
theorem jacobiSum_norm_le {F : Type*} [Field F] [Fintype F]
    (χ ψ : MulChar F ℂ) (hn : χ ≠ 1 ∨ ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ ≤ Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hcard : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card F)
  have hsq : (1 : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hcard
  by_cases hχ : χ = 1
  · have hψ : ψ ≠ 1 := hn.resolve_left (not_not.mpr hχ)
    rw [hχ, jacobiSum_one_nontrivial hψ, norm_neg, norm_one]
    exact hsq
  by_cases hψ : ψ = 1
  · rw [hψ, jacobiSum_comm, jacobiSum_one_nontrivial hχ, norm_neg, norm_one]
    exact hsq
  by_cases hp : χ * ψ = 1
  · have hi : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hp
    rw [hi, jacobiSum_nontrivial_inv hχ, norm_neg]
    have hnχ : ‖χ (-1)‖ = 1 := by
      simpa only [Units.val_neg, Units.val_one] using character_norm_at_unit χ (-1 : Fˣ)
    rw [hnχ]
    exact hsq
  · rw [jacobiSum_norm χ ψ hχ hψ hp]

/-- The same square-root bound applies to consecutive-argument correlations. -/
theorem consecutive_character_sum_norm_le {F : Type*} [Field F] [Fintype F]
    (χ ψ : MulChar F ℂ) (hn : χ ≠ 1 ∨ ψ ≠ 1) :
    ‖∑ x : F, χ x * ψ (x + 1)‖ ≤ Real.sqrt (Fintype.card F : ℝ) := by
  classical
  rw [consecutive_character_sum, norm_mul]
  have hnχ : ‖χ (-1)‖ = 1 := by
    simpa only [Units.val_neg, Units.val_one] using character_norm_at_unit χ (-1 : Fˣ)
  rw [hnχ, one_mul]
  exact jacobiSum_norm_le χ ψ hn

/-- The double-principal term supplies the exact main term q-2. -/
theorem consecutive_principal_sum {F : Type*} [Field F] [Fintype F] :
    (∑ x : F, (1 : MulChar F ℂ) x * (1 : MulChar F ℂ) (x + 1)) =
      (Fintype.card F : ℂ) - 2 := by
  rw [consecutive_character_sum, jacobiSum_one_one]
  rw [MulChar.one_apply (isUnit_neg_one), one_mul]

/-- Any finite character expansion of a pair count reduces exactly to Jacobi sums. -/
theorem weighted_consecutive_expansion {F ι κ : Type*} [CommRing F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℂ) (b : κ → ℂ) :
    (∑ x : F, (∑ i, a i * χ i x) * (∑ j, b j * ψ j (x + 1))) =
      ∑ i, ∑ j, (a i * b j) * (χ i (-1) * jacobiSum (χ i) (ψ j)) := by
  classical
  calc
    _ = ∑ x : F, ∑ i, ∑ j, (a i * b j) * (χ i x * ψ j (x + 1)) := by
      apply sum_congr rfl
      intro x _
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ac_rfl
    _ = ∑ i, ∑ j, ∑ x : F, (a i * b j) * (χ i x * ψ j (x + 1)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by simp_rw [← mul_sum, consecutive_character_sum]

/-- Triangle bound for any collection of off-principal character pairs. -/
theorem weighted_off_principal_bound {F ι : Type*} [Field F] [Fintype F]
    (s : Finset ι) (χ ψ : ι → MulChar F ℂ) (a : ι → ℂ)
    (hn : ∀ i ∈ s, χ i ≠ 1 ∨ ψ i ≠ 1) :
    ‖∑ i ∈ s, a i * ∑ x : F, χ i x * ψ i (x + 1)‖ ≤
      (∑ i ∈ s, ‖a i‖) * Real.sqrt (Fintype.card F : ℝ) := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i * ∑ x : F, χ i x * ψ i (x + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖a i‖ * Real.sqrt (Fintype.card F : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (consecutive_character_sum_norm_le (χ i) (ψ i) (hn i hi)) (norm_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

end A397683Characters


end JacobiBoundsLegacy


section CountEstimatesLegacy

open Finset A397683Tensor A397683Characters
noncomputable section
namespace A397683Counts

/-- A finite real-weighted multiplicative-character expansion. -/
def series {F ι : Type*} [CommRing F] [Fintype ι]
    (χ : ι → MulChar F ℂ) (a : ι → ℝ) (x : F) : ℂ := ∑ i, (a i : ℂ) * χ i x

def correlation {F ι κ : Type*} [CommRing F] [Fintype F] [Fintype ι] [Fintype κ]
    (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ) (a : ι → ℝ) (b : κ → ℝ) : ℂ :=
  ∑ x : F, series χ a x * series ψ b (x + 1)

/-- Bilinear character expansions, in the x,x+1 rather than Jacobi normalization. -/
theorem correlation_expansion {F ι κ : Type*} [CommRing F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) :
    correlation χ ψ a b = ∑ z : ι × κ, (a z.1 * b z.2 : ℝ) *
      (∑ x : F, χ z.1 x * ψ z.2 (x + 1)) := by
  unfold correlation series
  rw [weighted_consecutive_expansion]
  simp only [Fintype.sum_prod_type, Complex.ofReal_mul, consecutive_character_sum]

/-- An exact principal coefficient plus a sharp L1 off-principal error bound. -/
theorem correlation_error {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (i₀ : ι) (j₀ : κ)
    (hχ₀ : χ i₀ = 1) (hψ₀ : ψ j₀ = 1)
    (hχ : ∀ i, i ≠ i₀ → χ i ≠ 1) (hψ : ∀ j, j ≠ j₀ → ψ j ≠ 1) :
    ‖correlation χ ψ a b - (a i₀ * b j₀ : ℝ) * ((Fintype.card F : ℂ) - 2)‖ ≤
      ((∑ i, |a i|) * (∑ j, |b j|) - |a i₀ * b j₀|) *
        Real.sqrt (Fintype.card F : ℝ) := by
  classical
  let s : Finset (ι × κ) := univ.erase (i₀, j₀)
  let term : ι × κ → ℂ := fun z => (a z.1 * b z.2 : ℝ) *
    ∑ x : F, χ z.1 x * ψ z.2 (x + 1)
  have hmain : term (i₀, j₀) =
      (a i₀ * b j₀ : ℝ) * ((Fintype.card F : ℂ) - 2) := by
    dsimp [term]
    rw [hχ₀, hψ₀, consecutive_principal_sum]
  have he : correlation χ ψ a b -
      (a i₀ * b j₀ : ℝ) * ((Fintype.card F : ℂ) - 2) = ∑ z ∈ s, term z := by
    rw [correlation_expansion, ← hmain]
    exact (sum_erase_eq_sub (mem_univ (i₀, j₀))).symm
  have hn : ∀ z ∈ s, χ z.1 ≠ 1 ∨ ψ z.2 ≠ 1 := by
    intro z hz
    by_cases hi : z.1 = i₀
    · right
      apply hψ
      intro hj
      exact (mem_erase.mp hz).1 (Prod.ext hi hj)
    · exact Or.inl (hχ _ hi)
  rw [he]
  have hb := weighted_off_principal_bound s (fun z => χ z.1) (fun z => ψ z.2)
    (fun z => (a z.1 * b z.2 : ℝ)) hn
  change ‖∑ z ∈ s, term z‖ ≤ _ at hb
  have hw : (∑ z ∈ s, ‖(a z.1 * b z.2 : ℝ)‖) =
      (∑ i, |a i|) * (∑ j, |b j|) - |a i₀ * b j₀| := by
    simp only [Real.norm_eq_abs]
    dsimp [s]
    rw [sum_erase_eq_sub (mem_univ _)]
    simp only [Fintype.sum_prod_type, abs_mul, ← mul_sum, ← sum_mul]
  simpa only [Complex.norm_real, hw] using hb

/-- e-free in the character-kernel description, with zero explicitly excluded. -/
def EFree {F ι : Type*} [Field F] (χ : ι → MulChar F ℂ) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ i, χ i x ≠ 1

noncomputable instance eFreeDecidable {F ι : Type*} [Field F]
    (χ : ι → MulChar F ℂ) (x : F) : Decidable (EFree χ x) := Classical.propDecidable _

/-- The exact unnormalized count N(e,f) for two character-kernel systems. -/
def pairCount {F ι κ : Type*} [Field F] [Fintype F]
    (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ) : ℕ := by
  classical
  exact (univ.filter (fun x : F => EFree χ x ∧ EFree ψ (x + 1))).card

/-- The tensor's actual character family. -/
def tensorChars {F ι : Type*} [CommRing F] [Fintype ι]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ) (j : ∀ i, Option (Fin (r i - 1))) : MulChar F ℂ :=
  ∏ i, localCharacter (χ i) (r i) (j i)

/-- The expansion is the exact all-field e-free indicator, including zero. -/
theorem tensor_series_value {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ) (hr : ∀ i, 1 ≤ r i)
    (hχ : ∀ i, χ i ^ r i = 1) (x : F) :
    series (tensorChars r χ) (tensorCoefficient r) x = if EFree χ x then 1 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    change (∑ j : ∀ i, Option (Fin (r i - 1)), (tensorCoefficient r j : ℂ) *
      (∏ i, localCharacter (χ i) (r i) (j i)) (0 : F)) = _
    rw [tensor_at_zero]
    simp only [EFree, ne_eq, not_true_eq_false, false_and, if_false]
  · let u : Fˣ := Units.mk0 x hx
    have he := tensor_indicator r χ hr hχ u
    change series (tensorChars r χ) (tensorCoefficient r) x = _ at he
    by_cases hf : ∀ i, χ i x ≠ 1
    · rw [if_pos (show EFree χ x from ⟨hx, hf⟩)]
      have hu : ∀ i, χ i (u : F) ≠ 1 := hf
      rw [if_pos hu] at he
      exact he
    · rw [if_neg (show ¬EFree χ x from fun h => hf h.2)]
      have hu : ¬∀ i, χ i (u : F) ≠ 1 := hf
      rw [if_neg hu] at he
      exact he

/-- Tensor correlations are exactly the natural-number e-free pair counts. -/
theorem pairCount_eq_correlation {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ) (hr : ∀ i, 1 ≤ r i)
    (hχ : ∀ i, χ i ^ r i = 1)
    (s : κ → ℕ) (ψ : κ → MulChar F ℂ) (hs : ∀ j, 1 ≤ s j)
    (hψ : ∀ j, ψ j ^ s j = 1) :
    (pairCount χ ψ : ℂ) = correlation (tensorChars r χ) (tensorChars s ψ)
      (tensorCoefficient r) (tensorCoefficient s) := by
  classical
  unfold correlation
  simp_rw [tensor_series_value r χ hr hχ, tensor_series_value s ψ hs hψ]
  simp only [pairCount, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : EFree χ x <;> by_cases hy : EFree ψ (x + 1) <;> simp [hx, hy]

/-- The sharp symmetric tensor count error, before taking its lower bound. -/
theorem pairCount_error {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, (r i).Prime) (hχ : ∀ i, orderOf (χ i) = r i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) :
    ‖(pairCount χ χ : ℂ) - ((∏ i, theta (r i)) ^ 2 : ℝ) *
      ((Fintype.card F : ℂ) - 2)‖ ≤
      (∏ i, theta (r i)) ^ 2 * ((2 ^ Fintype.card ι : ℝ) ^ 2 - 1) *
        Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hpos : ∀ i, 1 ≤ r i := fun i => (hr i).one_lt.le
  have hpow : ∀ i, χ i ^ r i = 1 := fun i => by rw [← hχ i]; exact pow_orderOf_eq_one _
  have hzero : tensorChars r χ (fun _ => none) = 1 := by simp [tensorChars, localCharacter]
  have hnon : ∀ j, j ≠ (fun _ => none) → tensorChars r χ j ≠ 1 := by
    intro j hj he
    exact hj (funext ((tensor_character_eq_one_iff r χ hr hχ hc j).mp he))
  have he := correlation_error (tensorChars r χ) (tensorChars r χ)
    (tensorCoefficient r) (tensorCoefficient r) (fun _ => none) (fun _ => none)
    hzero hzero hnon hnon
  rw [← pairCount_eq_correlation r χ hpos hpow r χ hpos hpow] at he
  simp only [tensor_l1 r hpos, tensor_principal] at he
  have ht : (0 : ℝ) ≤ ∏ i, theta (r i) := prod_nonneg (fun i _ => theta_nonneg (hpos i))
  simp only [abs_mul, abs_of_nonneg ht] at he
  simp only [pow_two] at he ⊢
  convert he using 1 <;> ring

/-- The real-valued lower estimate N(e,e) used by the sieve. -/
theorem pairCount_lower {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, (r i).Prime) (hχ : ∀ i, orderOf (χ i) = r i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) :
    (∏ i, theta (r i)) ^ 2 * ((Fintype.card F : ℝ) - 2 -
      ((2 ^ Fintype.card ι : ℝ) ^ 2 - 1) * Real.sqrt (Fintype.card F : ℝ)) ≤
      (pairCount χ χ : ℝ) := by
  have he := pairCount_error r χ hr hχ hc
  have hre := (Complex.abs_re_le_norm ((pairCount χ χ : ℂ) -
    ((∏ i, theta (r i)) ^ 2 : ℝ) * ((Fintype.card F : ℂ) - 2))).trans he
  have hreal : |(pairCount χ χ : ℝ) - (∏ i, theta (r i)) ^ 2 *
      ((Fintype.card F : ℝ) - 2)| ≤
      (∏ i, theta (r i)) ^ 2 * ((2 ^ Fintype.card ι : ℝ) ^ 2 - 1) *
        Real.sqrt (Fintype.card F : ℝ) := by
    have hh : ((pairCount χ χ : ℂ) - ((∏ i, theta (r i)) ^ 2 : ℝ) *
        ((Fintype.card F : ℂ) - 2)) =
        (((pairCount χ χ : ℝ) - (∏ i, theta (r i)) ^ 2 *
          ((Fintype.card F : ℝ) - 2) : ℝ) : ℂ) := by push_cast <;> ring
    rw [hh, Complex.ofReal_re] at hre
    exact hre
  have hl := (abs_le.mp hreal).1
  linarith

/-- A bilinear correlation with no double-principal index is entirely error. -/
theorem correlation_bound {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (hn : ∀ i j, χ i ≠ 1 ∨ ψ j ≠ 1) :
    ‖correlation χ ψ a b‖ ≤ (∑ i, |a i|) * (∑ j, |b j|) *
      Real.sqrt (Fintype.card F : ℝ) := by
  classical
  rw [correlation_expansion]
  have hb := weighted_off_principal_bound (univ : Finset (ι × κ))
    (fun z => χ z.1) (fun z => ψ z.2) (fun z => (a z.1 * b z.2 : ℝ)) (fun z _ => hn z.1 z.2)
  simpa only [Complex.norm_real, Real.norm_eq_abs, Fintype.sum_prod_type, abs_mul,
    ← mul_sum, ← sum_mul] using hb

/-- Products of weighted series are series of product characters. -/
theorem series_product {F ι κ : Type*} [CommRing F] [Fintype ι] [Fintype κ]
    (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ) (a : ι → ℝ) (b : κ → ℝ) (x : F) :
    series χ a x * series ψ b x =
      series (fun z : ι × κ => χ z.1 * ψ z.2) (fun z => a z.1 * b z.2) x := by
  classical
  simp only [series, Fintype.sum_prod_type, Complex.ofReal_mul, MulChar.mul_apply,
    sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ac_rfl

/-- Multiplication by the principal character fixes any character series. -/
theorem series_mul_principal {F ι : Type*} [CommRing F] [Fintype ι]
    (χ : ι → MulChar F ℂ) (a : ι → ℝ) (x : F) :
    series χ a x * (1 : MulChar F ℂ) x = series χ a x := by
  unfold series
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← MulChar.mul_apply, mul_one]

end A397683Counts


end -- noncomputable section


end CountEstimatesLegacy


section ExtraCountsLegacy

open Finset A397683Tensor A397683Characters A397683Counts
noncomputable section
namespace A397683Counts

/-- One additional prime's local character projector. -/
def localSeries {F : Type*} [CommRing F] (η : MulChar F ℂ) (r : ℕ) (x : F) : ℂ :=
  series (localCharacter η r) (coefficient r) x

/-- The local expansion consists of its principal term and r-1 equal-weight terms. -/
theorem localSeries_split {F : Type*} [CommRing F]
    (η : MulChar F ℂ) (r : ℕ) (x : F) :
    localSeries η r x = (theta r : ℂ) * (1 : MulChar F ℂ) x +
      series (fun j : Fin (r - 1) => η ^ (j.val + 1)) (fun _ => -(1 / (r : ℝ))) x := by
  unfold localSeries series
  rw [Fintype.sum_option]
  rfl

/-- Local nonprincipal coefficients have total L1 exactly theta(r), not 2 theta(r). -/
theorem local_nonprincipal_l1 (r : ℕ) (hr : 1 ≤ r) :
    (∑ j : Fin (r - 1), |-(1 / (r : ℝ))|) = theta r := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, abs_neg,
    abs_div, abs_one, abs_of_nonneg (show (0 : ℝ) ≤ r from Nat.cast_nonneg r)]
  rw [Nat.cast_sub hr, Nat.cast_one]
  unfold theta
  ring

/-- Adding a local projector on the first member of the consecutive pair. -/
def leftCorrelation {F ι κ : Type*} [CommRing F] [Fintype F] [Fintype ι] [Fintype κ]
    (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (η : MulChar F ℂ) (r : ℕ) : ℂ :=
  ∑ x : F, (series χ a x * localSeries η r x) * series ψ b (x + 1)

/-- The new-coordinate error consists solely of the nonprincipal new characters. -/
theorem leftCorrelation_split {F ι κ : Type*} [CommRing F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (η : MulChar F ℂ) (r : ℕ) :
    leftCorrelation χ ψ a b η r = (theta r : ℂ) * correlation χ ψ a b +
      correlation (fun z : ι × Fin (r - 1) => χ z.1 * η ^ (z.2.val + 1)) ψ
        (fun z => a z.1 * -(1 / (r : ℝ))) b := by
  unfold leftCorrelation correlation
  have he (x : F) :
      (series χ a x * localSeries η r x) * series ψ b (x + 1) =
      (theta r : ℂ) * (series χ a x * series ψ b (x + 1)) +
        series (fun z : ι × Fin (r - 1) => χ z.1 * η ^ (z.2.val + 1))
          (fun z => a z.1 * -(1 / (r : ℝ))) x * series ψ b (x + 1) := by
    rw [localSeries_split, ← series_product χ
      (fun j : Fin (r - 1) => η ^ (j.val + 1)) a (fun _ => -(1 / (r : ℝ))) x]
    linear_combination (theta r : ℂ) * series ψ b (x + 1) * (series_mul_principal χ a x)
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum]

/-- Multiplying a prime-order nonprincipal term by a coprime-order character stays nonprincipal. -/
theorem mul_prime_power_ne_one {F : Type*} [CommRing F]
    (χ η : MulChar F ℂ) (r : ℕ) (hr : r.Prime) (hη : orderOf η = r)
    (hc : Nat.Coprime (orderOf χ) r) (j : Fin (r - 1)) :
    χ * η ^ (j.val + 1) ≠ 1 := by
  have hj : j.val + 1 < r := by have := j.isLt; omega
  have hcop : (orderOf η).Coprime (j.val + 1) := by
    rw [hη]
    exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj)
  have ho : orderOf (η ^ (j.val + 1)) = r := hcop.orderOf_pow.trans hη
  intro h
  have hi : η ^ (j.val + 1) = χ⁻¹ := eq_inv_of_mul_eq_one_right h
  have he := congrArg orderOf hi
  rw [ho, orderOf_inv] at he
  have hh : Nat.Coprime r r := by simpa only [← he] using hc
  exact hr.ne_one (by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hh)

/-- Analytic new-prime-coordinate error, with no triangle loss in the principal term. -/
theorem leftCorrelation_error {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (η : MulChar F ℂ) (r : ℕ)
    (hr : r.Prime) (hη : orderOf η = r) (hc : ∀ i, Nat.Coprime (orderOf (χ i)) r) :
    ‖leftCorrelation χ ψ a b η r - (theta r : ℂ) * correlation χ ψ a b‖ ≤
      (∑ i, |a i|) * (∑ j, |b j|) * theta r * Real.sqrt (Fintype.card F : ℝ) := by
  rw [leftCorrelation_split, add_sub_cancel_left]
  have he := correlation_bound
    (fun z : ι × Fin (r - 1) => χ z.1 * η ^ (z.2.val + 1)) ψ
    (fun z => a z.1 * -(1 / (r : ℝ))) b
    (fun z _ => Or.inl (mul_prime_power_ne_one (χ z.1) η r hr hη (hc z.1) z.2))
  have hw : (∑ z : ι × Fin (r - 1), |a z.1 * -(1 / (r : ℝ))|) =
      (∑ i, |a i|) * theta r := by
    rw [Fintype.sum_prod_type]
    simp only [abs_mul]
    calc
      _ = ∑ i, |a i| * (∑ j : Fin (r - 1), |-(1 / (r : ℝ))|) := by
        apply sum_congr rfl
        intro i _
        exact (mul_sum _ _ _).symm
      _ = _ := by rw [local_nonprincipal_l1 r hr.one_lt.le, sum_mul]
  rw [hw] at he
  convert he using 1 <;> ring

/-- Adding a local projector on the successor in the consecutive pair. -/
def rightCorrelation {F ι κ : Type*} [CommRing F] [Fintype F] [Fintype ι] [Fintype κ]
    (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (η : MulChar F ℂ) (r : ℕ) : ℂ :=
  ∑ x : F, series χ a x * (series ψ b (x + 1) * localSeries η r (x + 1))

theorem rightCorrelation_split {F ι κ : Type*} [CommRing F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (η : MulChar F ℂ) (r : ℕ) :
    rightCorrelation χ ψ a b η r = (theta r : ℂ) * correlation χ ψ a b +
      correlation χ (fun z : κ × Fin (r - 1) => ψ z.1 * η ^ (z.2.val + 1))
        a (fun z => b z.1 * -(1 / (r : ℝ))) := by
  unfold rightCorrelation correlation
  have he (x : F) :
      series χ a x * (series ψ b (x + 1) * localSeries η r (x + 1)) =
      (theta r : ℂ) * (series χ a x * series ψ b (x + 1)) +
        series χ a x * series (fun z : κ × Fin (r - 1) => ψ z.1 * η ^ (z.2.val + 1))
          (fun z => b z.1 * -(1 / (r : ℝ))) (x + 1) := by
    rw [localSeries_split, ← series_product ψ
      (fun j : Fin (r - 1) => η ^ (j.val + 1)) b (fun _ => -(1 / (r : ℝ))) (x + 1)]
    linear_combination (theta r : ℂ) * series χ a x * (series_mul_principal ψ b (x + 1))
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum]

theorem rightCorrelation_error {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] (χ : ι → MulChar F ℂ) (ψ : κ → MulChar F ℂ)
    (a : ι → ℝ) (b : κ → ℝ) (η : MulChar F ℂ) (r : ℕ)
    (hr : r.Prime) (hη : orderOf η = r) (hc : ∀ j, Nat.Coprime (orderOf (ψ j)) r) :
    ‖rightCorrelation χ ψ a b η r - (theta r : ℂ) * correlation χ ψ a b‖ ≤
      (∑ i, |a i|) * (∑ j, |b j|) * theta r * Real.sqrt (Fintype.card F : ℝ) := by
  rw [rightCorrelation_split, add_sub_cancel_left]
  have he := correlation_bound χ
    (fun z : κ × Fin (r - 1) => ψ z.1 * η ^ (z.2.val + 1))
    a (fun z => b z.1 * -(1 / (r : ℝ)))
    (fun _ z => Or.inr (mul_prime_power_ne_one (ψ z.1) η r hr hη (hc z.1) z.2))
  have hw : (∑ z : κ × Fin (r - 1), |b z.1 * -(1 / (r : ℝ))|) =
      (∑ j, |b j|) * theta r := by
    rw [Fintype.sum_prod_type]
    simp only [abs_mul]
    calc
      _ = ∑ j, |b j| * (∑ l : Fin (r - 1), |-(1 / (r : ℝ))|) := by
        apply sum_congr rfl
        intro j _
        exact (mul_sum _ _ _).symm
      _ = _ := by rw [local_nonprincipal_l1 r hr.one_lt.le, sum_mul]
  rw [hw] at he
  convert he using 1 <;> ring

/-- Exact local indicator on the whole field, with the trivial character zero at zero. -/
theorem localSeries_value {F : Type*} [Field F]
    (η : MulChar F ℂ) (r : ℕ) (hr : 1 ≤ r) (hη : η ^ r = 1) (x : F) :
    localSeries η r x = if EFree (fun _ : Unit => η) x then 1 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have h0 (ψ : MulChar F ℂ) : ψ 0 = 0 := ψ.map_nonunit not_isUnit_zero
    simp only [localSeries, series, h0, mul_zero, sum_const_zero]
    rw [if_neg (show ¬EFree (fun _ : Unit => η) 0 from fun h => h.1 rfl)]
  · let u : Fˣ := Units.mk0 x hx
    have he := local_factor_value η r hr hη u
    change localSeries η r x = _ at he
    by_cases hy : η x = 1
    · rw [if_neg (show ¬EFree (fun _ : Unit => η) x from fun h => h.2 () hy)]
      have hu : η (u : F) = 1 := hy
      rw [if_pos hu] at he
      exact he
    · rw [if_pos (show EFree (fun _ : Unit => η) x from ⟨hx, fun _ => hy⟩)]
      have hu : η (u : F) ≠ 1 := hy
      rw [if_neg hu] at he
      exact he

/-- N(er,e): add the new prime's kernel exclusion at the first coordinate. -/
def leftPairCount {F ι : Type*} [Field F] [Fintype F]
    (χ : ι → MulChar F ℂ) (η : MulChar F ℂ) : ℕ := by
  classical
  exact (univ.filter (fun x : F => EFree χ x ∧ η x ≠ 1 ∧ EFree χ (x + 1))).card

/-- N(e,er): add the new prime's kernel exclusion at the successor coordinate. -/
def rightPairCount {F ι : Type*} [Field F] [Fintype F]
    (χ : ι → MulChar F ℂ) (η : MulChar F ℂ) : ℕ := by
  classical
  exact (univ.filter (fun x : F => EFree χ x ∧ EFree χ (x + 1) ∧ η (x + 1) ≠ 1)).card

theorem leftPairCount_eq_correlation {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, 1 ≤ r i) (hχ : ∀ i, χ i ^ r i = 1)
    (η : MulChar F ℂ) (t : ℕ) (ht : 1 ≤ t) (hη : η ^ t = 1) :
    (leftPairCount χ η : ℂ) = leftCorrelation (tensorChars r χ) (tensorChars r χ)
      (tensorCoefficient r) (tensorCoefficient r) η t := by
  classical
  unfold leftCorrelation
  simp_rw [tensor_series_value r χ hr hχ, localSeries_value η t ht hη]
  simp only [leftPairCount, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases ha : EFree χ x
  · by_cases hb : EFree χ (x + 1)
    · by_cases he : η x = 1
      · have hex : ¬EFree (fun _ : Unit => η) x := fun h => h.2 () he
        simp [ha, hb, he, hex]
      · have hex : EFree (fun _ : Unit => η) x := ⟨ha.1, fun _ => he⟩
        simp [ha, hb, he, hex]
    · simp [ha, hb]
  · simp [ha]

theorem rightPairCount_eq_correlation {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, 1 ≤ r i) (hχ : ∀ i, χ i ^ r i = 1)
    (η : MulChar F ℂ) (t : ℕ) (ht : 1 ≤ t) (hη : η ^ t = 1) :
    (rightPairCount χ η : ℂ) = rightCorrelation (tensorChars r χ) (tensorChars r χ)
      (tensorCoefficient r) (tensorCoefficient r) η t := by
  classical
  unfold rightCorrelation
  simp_rw [tensor_series_value r χ hr hχ, localSeries_value η t ht hη]
  simp only [rightPairCount, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases ha : EFree χ x
  · by_cases hb : EFree χ (x + 1)
    · by_cases he : η (x + 1) = 1
      · have hex : ¬EFree (fun _ : Unit => η) (x + 1) := fun h => h.2 () he
        simp [ha, hb, he, hex]
      · have hex : EFree (fun _ : Unit => η) (x + 1) := ⟨hb.1, fun _ => he⟩
        simp [ha, hb, he, hex]
    · simp [ha, hb]
  · simp [ha]

/-- Coprimality with a fixed integer is preserved by products of character orders. -/
theorem coprime_order_prod {ι G : Type*} [CommGroup G]
    (s : Finset ι) (f : ι → G) (t : ℕ)
    (hc : ∀ i ∈ s, Nat.Coprime (orderOf (f i)) t) :
    Nat.Coprime (orderOf (∏ i ∈ s, f i)) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have htail := ih (fun j hj => hc j (mem_insert_of_mem hj))
    have hh := Nat.coprime_mul_iff_left.mpr ⟨hc i (mem_insert_self _ _), htail⟩
    exact hh.of_dvd_left (Commute.all _ _).orderOf_mul_dvd_mul_orderOf

theorem tensor_order_coprime {F ι : Type*} [CommRing F] [Fintype ι]
    (r : ι → ℕ) (χ : ι → MulChar F ℂ) (hχ : ∀ i, orderOf (χ i) = r i)
    (t : ℕ) (hc : ∀ i, Nat.Coprime (r i) t) (j : ∀ i, Option (Fin (r i - 1))) :
    Nat.Coprime (orderOf (tensorChars r χ j)) t := by
  apply coprime_order_prod
  intro i _
  exact (hc i).of_dvd_left (localCharacter_order_dvd (χ i) (r i) (hχ i) (j i))

/-- The actual finite-field sieve correction |N(er,e)-theta(r)N(e,e)|. -/
theorem leftPairCount_error {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, (r i).Prime) (hχ : ∀ i, orderOf (χ i) = r i)
    (η : MulChar F ℂ) (t : ℕ) (ht : t.Prime) (hη : orderOf η = t)
    (hc : ∀ i, Nat.Coprime (r i) t) :
    |(leftPairCount χ η : ℝ) - theta t * (pairCount χ χ : ℝ)| ≤
      (∏ i, theta (r i)) ^ 2 * theta t * (2 ^ Fintype.card ι : ℝ) ^ 2 *
        Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hpos : ∀ i, 1 ≤ r i := fun i => (hr i).one_lt.le
  have hpow : ∀ i, χ i ^ r i = 1 := fun i => by rw [← hχ i]; exact pow_orderOf_eq_one _
  have hηpow : η ^ t = 1 := by rw [← hη]; exact pow_orderOf_eq_one _
  have he := leftCorrelation_error (tensorChars r χ) (tensorChars r χ)
    (tensorCoefficient r) (tensorCoefficient r) η t ht hη (tensor_order_coprime r χ hχ t hc)
  rw [← leftPairCount_eq_correlation r χ hpos hpow η t ht.one_lt.le hηpow,
    ← pairCount_eq_correlation r χ hpos hpow r χ hpos hpow] at he
  simp only [tensor_l1 r hpos] at he
  have hh : ((leftPairCount χ η : ℂ) - (theta t : ℂ) * (pairCount χ χ : ℂ)) =
      (((leftPairCount χ η : ℝ) - theta t * (pairCount χ χ : ℝ) : ℝ) : ℂ) := by
    push_cast <;> ring
  rw [hh, Complex.norm_real, Real.norm_eq_abs] at he
  convert he using 1 <;> ring

/-- The actual finite-field sieve correction |N(e,er)-theta(r)N(e,e)|. -/
theorem rightPairCount_error {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (χ : ι → MulChar F ℂ)
    (hr : ∀ i, (r i).Prime) (hχ : ∀ i, orderOf (χ i) = r i)
    (η : MulChar F ℂ) (t : ℕ) (ht : t.Prime) (hη : orderOf η = t)
    (hc : ∀ i, Nat.Coprime (r i) t) :
    |(rightPairCount χ η : ℝ) - theta t * (pairCount χ χ : ℝ)| ≤
      (∏ i, theta (r i)) ^ 2 * theta t * (2 ^ Fintype.card ι : ℝ) ^ 2 *
        Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hpos : ∀ i, 1 ≤ r i := fun i => (hr i).one_lt.le
  have hpow : ∀ i, χ i ^ r i = 1 := fun i => by rw [← hχ i]; exact pow_orderOf_eq_one _
  have hηpow : η ^ t = 1 := by rw [← hη]; exact pow_orderOf_eq_one _
  have he := rightCorrelation_error (tensorChars r χ) (tensorChars r χ)
    (tensorCoefficient r) (tensorCoefficient r) η t ht hη (tensor_order_coprime r χ hχ t hc)
  rw [← rightPairCount_eq_correlation r χ hpos hpow η t ht.one_lt.le hηpow,
    ← pairCount_eq_correlation r χ hpos hpow r χ hpos hpow] at he
  simp only [tensor_l1 r hpos] at he
  have hh : ((rightPairCount χ η : ℂ) - (theta t : ℂ) * (pairCount χ χ : ℂ)) =
      (((rightPairCount χ η : ℝ) - theta t * (pairCount χ χ : ℝ) : ℝ) : ℂ) := by
    push_cast <;> ring
  rw [hh, Complex.norm_real, Real.norm_eq_abs] at he
  convert he using 1 <;> ring

end A397683Counts


end -- noncomputable section


end ExtraCountsLegacy

end

section

namespace A397683Sieve
open Finset
variable {α ι : Type*} [DecidableEq α]

/-- The two coordinates are indexed by Bool; tail indices need not be primes
for the purely combinatorial sieve. -/
def badUnion (tail : Finset ι) (bad : ι → Bool → Finset α) : Finset α :=
  tail.biUnion fun r => bad r false ∪ bad r true

def survivors (A : Finset α) (tail : Finset ι) (bad : ι → Bool → Finset α) : Finset α :=
  A \ badUnion tail bad

@[simp] theorem mem_survivors {A : Finset α} {tail : Finset ι}
    {bad : ι → Bool → Finset α} {x : α} :
    x ∈ survivors A tail bad ↔ x ∈ A ∧ ∀ r ∈ tail, ∀ side, x ∉ bad r side := by
  simp only [survivors, mem_sdiff, badUnion, mem_biUnion, mem_union]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx, ?_⟩
    intro r hr side hb
    cases side with
    | false => exact h ⟨r,hr,Or.inl hb⟩
    | true => exact h ⟨r,hr,Or.inr hb⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨r,hr,hb | hb⟩
    · exact h r hr false hb
    · exact h r hr true hb

/-- The exact two-coordinate union bound, with no disjointness assumptions. -/
theorem card_union_bound (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α) :
    A.card ≤ (survivors A tail bad).card +
      ∑ r ∈ tail, ((bad r false).card + (bad r true).card) := by
  have hu : (badUnion tail bad).card ≤
      ∑ r ∈ tail, ((bad r false).card + (bad r true).card) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro r hr
    exact Finset.card_union_le _ _
  have hc := Finset.card_le_card_sdiff_add_card (s := A) (t := badUnion tail bad)
  change A.card ≤ (survivors A tail bad).card + (badUnion tail bad).card at hc
  omega

theorem real_union_bound (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α) :
    (A.card : ℝ) - ∑ r ∈ tail, ((bad r false).card + (bad r true).card : ℝ) ≤
      (survivors A tail bad).card := by
  have hc : (A.card : ℝ) ≤ (survivors A tail bad).card +
      ∑ r ∈ tail, ((bad r false).card + (bad r true).card : ℝ) := by
    exact_mod_cast card_union_bound A tail bad
  linarith

/-- Standard sieve in passing counts: total >= sum of the single-tail passing
counts minus (twice the tail size minus one) times the core passing count. -/
theorem passing_count_bound (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α)
    (hsub : ∀ r ∈ tail, ∀ side, bad r side ⊆ A) :
    (∑ r ∈ tail, (((A \ bad r false).card : ℝ) + (A \ bad r true).card)) -
      (2 * (tail.card : ℝ) - 1) * A.card ≤ (survivors A tail bad).card := by
  have hc := real_union_bound A tail bad
  have hs : (∑ r ∈ tail, ((bad r false).card + (bad r true).card : ℝ)) =
      (tail.card : ℝ) * (2 * A.card) -
      ∑ r ∈ tail, (((A \ bad r false).card : ℝ) + (A \ bad r true).card) := by
    calc
      _ = ∑ r ∈ tail, (2 * (A.card : ℝ) -
          (((A \ bad r false).card : ℝ) + (A \ bad r true).card)) := by
        apply Finset.sum_congr rfl
        intro r hr
        have h0 : ((A \ bad r false).card : ℝ) + (bad r false).card = A.card := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (hsub r hr false)
        have h1 : ((A \ bad r true).card : ℝ) + (bad r true).card = A.card := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (hsub r hr true)
        linarith
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hs] at hc
  linarith

/-- δ = 1 - 2 Σ(1-θ_r); with θ_r=1-1/r this is the usual two-coordinate
sieve coefficient 1-2 Σ 1/r. -/
def delta (tail : Finset ι) (θ : ι → ℝ) : ℝ := 1 - 2 * ∑ r ∈ tail, (1 - θ r)

/-- Jacobi correction version: after writing each single-tail passing count
as θ_r times the core count plus J_(r,side), the errors cost only their
absolute values. -/
theorem correction_bound (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α) (θ : ι → ℝ) (J : ι → Bool → ℝ)
    (hsub : ∀ r ∈ tail, ∀ side, bad r side ⊆ A)
    (hpass : ∀ r ∈ tail, ∀ side,
      ((A \ bad r side).card : ℝ) = θ r * A.card + J r side) :
    delta tail θ * A.card - ∑ r ∈ tail, (|J r false| + |J r true|) ≤
      (survivors A tail bad).card := by
  have hc := passing_count_bound A tail bad hsub
  have hs : (∑ r ∈ tail, (((A \ bad r false).card : ℝ) + (A \ bad r true).card)) =
      (2 * ∑ r ∈ tail, θ r) * A.card + ∑ r ∈ tail, (J r false + J r true) := by
    calc
      _ = ∑ r ∈ tail, ((2 * θ r) * A.card + (J r false + J r true)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hpass r hr false, hpass r hr true]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hd : delta tail θ = 1 - 2 * ((tail.card : ℝ) - ∑ r ∈ tail, θ r) := by
    simp [delta, Finset.sum_sub_distrib]
  have he : -(∑ r ∈ tail, (|J r false| + |J r true|)) ≤
      ∑ r ∈ tail, (J r false + J r true) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun r hr => by
      have h0 := neg_abs_le (J r false)
      have h1 := neg_abs_le (J r true)
      linarith
  rw [hs] at hc
  rw [hd]
  nlinarith

/-- Normalize the core by θ(q)^2 and each extension by θ(r). The E terms
are arbitrary exact character/Jacobi corrections; this theorem only performs
finite-set sieving and the triangle inequality. -/

@[simp] theorem delta_one_sub (tail : Finset ι) (u : ι → ℝ) :
    delta tail (fun r => 1-u r) = 1 - 2 * ∑ r ∈ tail, u r := by
  unfold delta
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- A cardinal lower bound that is strictly positive produces an actual
witness passing both coordinates for every tail index. -/
theorem exists_survivor_of_lower_bound (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α) (L : ℝ) (hL : 0 < L)
    (hbound : L ≤ (survivors A tail bad).card) :
    ∃ x ∈ A, ∀ r ∈ tail, ∀ side, x ∉ bad r side := by
  have hcard : 0 < (survivors A tail bad).card := by exact_mod_cast lt_of_lt_of_le hL hbound
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x,(mem_survivors.mp hx).1,(mem_survivors.mp hx).2⟩

/-- A generic universe of pairs, filtered by both core-prime conditions.
The type α may itself be a product, or may encode a consecutive pair. -/
noncomputable def coreSet (U : Finset α) (core : Finset ι)
    (free : ι → Bool → α → Prop) : Finset α := by
  classical
  exact U.filter fun x => ∀ r ∈ core, ∀ side, free r side x

noncomputable def tailBad (A : Finset α) (free : ι → Bool → α → Prop)
    (r : ι) (side : Bool) : Finset α := by
  classical
  exact A.filter fun x => ¬ free r side x

omit [DecidableEq α] in
theorem tailBad_subset (A : Finset α) (free : ι → Bool → α → Prop)
    (r : ι) (side : Bool) : tailBad A free r side ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- Sieving the tail after the core is exactly passing the union of the
core and tail conditions. No algebraic or independence assumption is used. -/
theorem mem_core_survivors_iff [DecidableEq ι]
    (U : Finset α) (core tail : Finset ι) (free : ι → Bool → α → Prop) (x : α) :
    x ∈ survivors (coreSet U core free) tail (tailBad (coreSet U core free) free) ↔
      x ∈ U ∧ ∀ r ∈ core ∪ tail, ∀ side, free r side x := by
  classical
  rw [mem_survivors]
  constructor
  · rintro ⟨hxA,htail⟩
    have hcore := (Finset.mem_filter.mp hxA).2
    refine ⟨(Finset.mem_filter.mp hxA).1, ?_⟩
    intro r hr side
    rcases Finset.mem_union.mp hr with hr | hr
    · exact hcore r hr side
    · by_contra hfree
      exact htail r hr side (Finset.mem_filter.mpr ⟨hxA,hfree⟩)
  · rintro ⟨hx,hpass⟩
    have hxA : x ∈ coreSet U core free := by
      apply Finset.mem_filter.mpr
      exact ⟨hx,fun r hr side => hpass r (Finset.mem_union.mpr (Or.inl hr)) side⟩
    refine ⟨hxA, ?_⟩
    intro r hr side hb
    exact (Finset.mem_filter.mp hb).2 (hpass r (Finset.mem_union.mpr (Or.inr hr)) side)

/-- Final combinatorial witness interface for a universe with core/tail
free predicates. A positive numerical lower bound is the only input. -/
theorem exists_core_tail_of_lower_bound [DecidableEq ι]
    (U : Finset α) (core tail : Finset ι) (free : ι → Bool → α → Prop)
    (L : ℝ) (hL : 0 < L)
    (hbound : L ≤ (survivors (coreSet U core free) tail
      (tailBad (coreSet U core free) free)).card) :
    ∃ x ∈ U, ∀ r ∈ core ∪ tail, ∀ side, free r side x := by
  have hcard : 0 < (survivors (coreSet U core free) tail
      (tailBad (coreSet U core free) free)).card := by
    exact_mod_cast lt_of_lt_of_le hL hbound
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x, (mem_core_survivors_iff U core tail free x).mp hx⟩

end A397683Sieve

end

section

namespace A397683Sieve
open Finset

/-- The elementary real inequality behind the two-coordinate sieve threshold.
It is deliberately independent of characters, fields, and prime arithmetic. -/
theorem threshold_scalar (p W s δ : ℝ) (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hlarge : (W * (1 + 2*s/δ) + 2)^2 < p) :
    0 < δ*(p-2) - δ*(W-1)*Real.sqrt p - 2*s*W*Real.sqrt p := by
  let C := W * (1 + 2*s/δ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hW (by positivity)
  have hsq := Real.sq_sqrt hp
  have ht := Real.sqrt_nonneg p
  have hCt : C + 2 < Real.sqrt p := by
    change (C+2)^2 < p at hlarge
    nlinarith
  have hprod : 0 < Real.sqrt p * (Real.sqrt p - C - 2) := by
    apply mul_pos <;> linarith
  have hinner : 0 < p - 2 - (C-1)*Real.sqrt p := by nlinarith
  have hδC : δ*C = δ*W + 2*s*W := by
    dsimp [C]
    field_simp [ne_of_gt hδ]
  calc
    _ = δ*(p-2) - (δ*C-δ)*Real.sqrt p := by rw [hδC]; ring
    _ = δ * (p-2-(C-1)*Real.sqrt p) := by ring
    _ > 0 := mul_pos hδ hinner

variable {α ι : Type*} [DecidableEq α]

/-- Direct character-sum interface: only a lower bound for the core count
and absolute single-tail passing errors are required. -/
theorem direct_card_pos (A : Finset α) (tail : Finset ι)
    (bad : ι → Bool → Finset α) (θ : ι → ℝ) (θq : ℝ) (p k : ℕ)
    (hsub : ∀ r ∈ tail, ∀ side, bad r side ⊆ A)
    (hθ1 : ∀ r ∈ tail, θ r ≤ 1)
    (hδ : 0 < delta tail θ) (hθq : 0 < θq)
    (hbase : θq^2 * ((p : ℝ)-2-((4 : ℝ)^k-1)*Real.sqrt p) ≤ (A.card : ℝ))
    (hpass : ∀ r ∈ tail, ∀ side,
      |((A \ bad r side).card : ℝ) - θ r*A.card| ≤
        θq^2 * θ r * (4 : ℝ)^k * Real.sqrt p)
    (hlarge : ((4 : ℝ)^k * (1+2*(tail.card : ℝ)/delta tail θ)+2)^2 < p) :
    0 < (survivors A tail bad).card := by
  let W : ℝ := 4^k
  let t : ℝ := Real.sqrt p
  let J : ι → Bool → ℝ := fun r side => ((A \ bad r side).card : ℝ)-θ r*A.card
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ht : 0 ≤ t := Real.sqrt_nonneg p
  have hId : ∀ r ∈ tail, ∀ side,
      ((A \ bad r side).card : ℝ) = θ r*A.card + J r side := by
    intro r hr side
    dsimp [J]
    ring
  have hc := correction_bound A tail bad θ J hsub hId
  have herror : (∑ r ∈ tail, (|J r false|+|J r true|)) ≤
      θq^2 * (2*(tail.card : ℝ)*W*t) := by
    calc
      _ ≤ ∑ r ∈ tail, (2*θq^2*W*t) := by
        apply Finset.sum_le_sum
        intro r hr
        have h0 := hpass r hr false
        have h1 := hpass r hr true
        change |J r false| ≤ θq^2*θ r*W*t at h0
        change |J r true| ≤ θq^2*θ r*W*t at h1
        have htθ : θq^2*θ r*W*t ≤ θq^2*W*t := by
          have h := mul_le_mul_of_nonneg_right (hθ1 r hr)
            (show 0 ≤ θq^2*W*t by positivity)
          nlinarith
        linarith
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hδbase := mul_le_mul_of_nonneg_left hbase hδ.le
  have hlower : θq^2 * (delta tail θ*((p : ℝ)-2) -
      delta tail θ*(W-1)*t - 2*(tail.card : ℝ)*W*t) ≤
      (survivors A tail bad).card := by
    calc
      _ = delta tail θ * (θq^2*((p : ℝ)-2-(W-1)*t)) -
          θq^2*(2*(tail.card : ℝ)*W*t) := by ring
      _ ≤ delta tail θ*A.card - ∑ r ∈ tail, (|J r false|+|J r true|) := by
        linarith
      _ ≤ _ := hc
  have hscalar := threshold_scalar (p : ℝ) W (tail.card : ℝ) (delta tail θ)
    (Nat.cast_nonneg p) hW (Nat.cast_nonneg tail.card) hδ hlarge
  have hpositive := mul_pos (sq_pos_of_pos hθq) hscalar
  have hreal : (0 : ℝ) < (survivors A tail bad).card := hpositive.trans_le hlower
  exact_mod_cast hreal

/-- Actual core/tail witness from the direct lower-count and Jacobi-error
inequalities used by the tensor-character component. -/
theorem exists_core_tail_of_direct_threshold [DecidableEq ι]
    (U : Finset α) (core tail : Finset ι) (free : ι → Bool → α → Prop)
    (θ : ι → ℝ) (θq : ℝ) (p k : ℕ)
    (hθ1 : ∀ r ∈ tail, θ r ≤ 1)
    (hδ : 0 < delta tail θ) (hθq : 0 < θq)
    (hbase : θq^2*((p : ℝ)-2-((4 : ℝ)^k-1)*Real.sqrt p) ≤
      ((coreSet U core free).card : ℝ))
    (hpass : ∀ r ∈ tail, ∀ side,
      |(((coreSet U core free) \ tailBad (coreSet U core free) free r side).card : ℝ) -
        θ r*(coreSet U core free).card| ≤ θq^2*θ r*(4 : ℝ)^k*Real.sqrt p)
    (hlarge : ((4 : ℝ)^k*(1+2*(tail.card : ℝ)/delta tail θ)+2)^2 < p) :
    ∃ x ∈ U, ∀ r ∈ core ∪ tail, ∀ side, free r side x := by
  have hc := direct_card_pos (coreSet U core free) tail
    (tailBad (coreSet U core free) free) θ θq p k
    (fun r _ side => tailBad_subset _ _ r side) hθ1 hδ hθq hbase hpass hlarge
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
  exact ⟨x,(mem_core_survivors_iff U core tail free x).mp hx⟩

end A397683Sieve

end

section

namespace A397683LargePrime

/-- A full-order character exists unconditionally; taking its N/r-th powers
supplies every distinct prime-order projector used by the sieve. -/
theorem exists_full_character (p : ℕ) (hp : p.Prime) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hN : p-1 ≠ 0 := by have := hp.two_le; omega
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/(p-1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (p-1) := Complex.isPrimitiveRoot_exp _ hN
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (show p-1 ∣ Fintype.card (ZMod p)-1 by simp) hζ
  exact ⟨χ,hχ⟩

theorem prime_component_order (p : ℕ) (hp : p.Prime)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = p-1)
    (r : ℕ) (hr : r ∈ (p-1).primeFactors) :
    orderOf (χ ^ ((p-1)/r)) = r := by
  have hN : p-1 ≠ 0 := by have := hp.two_le; omega
  have hd : r ∣ p-1 := Nat.dvd_of_mem_primeFactors hr
  have horder : orderOf χ ≠ 0 := by rwa [hχ]
  have hd' : r ∣ orderOf χ := by rwa [hχ]
  simpa only [hχ] using orderOf_pow_orderOf_div horder hd'

/-- The common full character makes kernel avoidance imply exact primitive
order, with no choice of a unit generator or discrete logarithms needed. -/
theorem primitive_order_of_free (p : ℕ) (hp : p.Prime)
    (χ : MulChar (ZMod p) ℂ) (x : ZMod p) (hx : x ≠ 0)
    (hfree : ∀ r ∈ (p-1).primeFactors, (χ ^ ((p-1)/r)) x ≠ 1) :
    orderOf x = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hN : 0 < p-1 := by have := hp.two_le; omega
  apply orderOf_eq_of_pow_and_pow_div_prime hN
    (by simpa using ZMod.pow_card_sub_one_eq_one hx)
  intro r hr hd hpow
  apply hfree r (Nat.mem_primeFactors.mpr ⟨hr,hd,hN.ne'⟩)
  let u : (ZMod p)ˣ := Units.mk0 x hx
  have he : (χ ^ ((p-1)/r)) x = χ (x ^ ((p-1)/r)) := by
    change (χ ^ ((p-1)/r)) (u : ZMod p) = χ ((u : ZMod p) ^ ((p-1)/r))
    rw [MulChar.pow_apply_coe, map_pow]
  rw [he,hpow]
  exact χ.map_one

end A397683LargePrime

end

section

namespace A397683LargePrime
open Finset A397683Sieve A397683Counts A397683Tensor A397683Threshold

noncomputable def pairUniverse {F : Type*} [Zero F] [One F] [Add F] [Fintype F] : Finset F := by
  classical
  exact univ.filter fun x => x ≠ 0 ∧ x+1 ≠ 0

def freeCondition {F : Type*} [CommRing F] (χ : ℕ → MulChar F ℂ)
    (r : ℕ) (side : Bool) (x : F) : Prop := χ r (if side then x+1 else x) ≠ 1

theorem core_count_eq_pairCount {F : Type*} [Field F] [Fintype F]
    (core : Finset ℕ) (χ : ℕ → MulChar F ℂ) :
    (coreSet (pairUniverse : Finset F) core (freeCondition χ)).card =
      pairCount (fun r : core => χ r) (fun r : core => χ r) := by
  classical
  unfold pairCount
  congr 1
  ext x
  simp [coreSet, pairUniverse, freeCondition, EFree, Bool.forall_bool]
  simp only [forall_and]
  tauto

theorem theta_pos {r : ℕ} (hr : r.Prime) : 0 < A397683Tensor.theta r := by
  unfold A397683Tensor.theta
  apply div_pos
  · exact sub_pos.mpr (by exact_mod_cast hr.one_lt)
  · exact_mod_cast hr.pos

theorem theta_le_one {r : ℕ} (hr : r.Prime) : A397683Tensor.theta r ≤ 1 := by
  unfold A397683Tensor.theta
  apply (div_le_one (by exact_mod_cast hr.pos : (0 : ℝ) < r)).mpr
  linarith

theorem sieve_delta_eq (tail : Finset ℕ) (hprime : ∀ r ∈ tail, r.Prime) :
    A397683Sieve.delta tail A397683Tensor.theta =
      1 - 2*∑ r ∈ tail, (1 : ℝ)/r := by
  unfold A397683Sieve.delta
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hprime r hr).ne_zero
  unfold A397683Tensor.theta
  field_simp
  ring

theorem pass_count_eq_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (core : Finset ℕ) (χ : ℕ → MulChar F ℂ) (r : ℕ) :
    ((coreSet (pairUniverse : Finset F) core (freeCondition χ)) \
      tailBad (coreSet pairUniverse core (freeCondition χ)) (freeCondition χ) r false).card =
      leftPairCount (fun i : core => χ i) (χ r) := by
  classical
  unfold leftPairCount
  congr 1
  ext x
  simp [coreSet, pairUniverse, tailBad, freeCondition, EFree, Bool.forall_bool, forall_and]
  tauto

theorem pass_count_eq_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (core : Finset ℕ) (χ : ℕ → MulChar F ℂ) (r : ℕ) :
    ((coreSet (pairUniverse : Finset F) core (freeCondition χ)) \
      tailBad (coreSet pairUniverse core (freeCondition χ)) (freeCondition χ) r true).card =
      rightPairCount (fun i : core => χ i) (χ r) := by
  classical
  unfold rightPairCount
  congr 1
  ext x
  simp [coreSet, pairUniverse, tailBad, freeCondition, EFree, Bool.forall_bool, forall_and]
  tauto

noncomputable def coreTheta (core : Finset ℕ) : ℝ := ∏ r : core, A397683Tensor.theta (r : ℕ)

theorem coreTheta_pos (core : Finset ℕ) (hprime : ∀ r ∈ core, r.Prime) :
    0 < coreTheta core := by
  unfold coreTheta
  exact Finset.prod_pos fun r _ => theta_pos (hprime r r.property)

/-- Actual core lower count from the checked tensor character estimate. -/
theorem core_lower (p : ℕ) [Fact p.Prime] (hp : p.Prime) (χ : MulChar (ZMod p) ℂ)
    (hχ : orderOf χ = p-1) (core : Finset ℕ)
    (hcore : core ⊆ (p-1).primeFactors) :
    (coreTheta core)^2 * ((p : ℝ)-2-((4 : ℝ)^core.card-1)*Real.sqrt p) ≤
      (coreSet (pairUniverse : Finset (ZMod p)) core
        (freeCondition (fun r => χ^((p-1)/r)))).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hprime : ∀ r ∈ core, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (hcore hr)
  have hcop : ∀ i j : core, i ≠ j → Nat.Coprime (i : ℕ) (j : ℕ) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i i.property) (hprime j j.property)).mpr
      (fun he => hij (Subtype.ext he))
  have hc := pairCount_lower (F := ZMod p) (fun r : core => (r : ℕ))
    (fun r : core => χ^((p-1)/(r : ℕ)))
    (fun r => hprime r r.property)
    (fun r => prime_component_order p hp χ hχ r (hcore r.property)) hcop
  have hpow : ((2 : ℝ)^core.card)^2 = (4 : ℝ)^core.card := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [core_count_eq_pairCount]
  simpa only [ZMod.card, Fintype.card_coe, hpow, coreTheta] using hc

/-- Once the direct character count estimates are instantiated, there are
no remaining primitive-order or witness-extraction obligations. -/
theorem primitive_pair_of_sieve_estimates
    (p : ℕ) [Fact p.Prime] (hp : p.Prime) (χ : MulChar (ZMod p) ℂ)
    (core tail : Finset ℕ) (hcore : core ⊆ (p-1).primeFactors)
    (htail : tail ⊆ (p-1).primeFactors)
    (hunion : core ∪ tail = (p-1).primeFactors)
    (hδ : 0 < A397683Sieve.delta tail A397683Tensor.theta)
    (hbase : (coreTheta core)^2 * ((p : ℝ)-2-((4 : ℝ)^core.card-1)*Real.sqrt p) ≤
      (coreSet (pairUniverse : Finset (ZMod p)) core
        (freeCondition (fun r => χ^((p-1)/r)))).card)
    (hpass : ∀ r ∈ tail, ∀ side,
      |(((coreSet (pairUniverse : Finset (ZMod p)) core
          (freeCondition (fun r => χ^((p-1)/r)))) \
        tailBad (coreSet pairUniverse core (freeCondition (fun r => χ^((p-1)/r))))
          (freeCondition (fun r => χ^((p-1)/r))) r side).card : ℝ) -
        A397683Tensor.theta r *
          (coreSet pairUniverse core (freeCondition (fun r => χ^((p-1)/r)))).card| ≤
      (coreTheta core)^2 * A397683Tensor.theta r * (4 : ℝ)^core.card * Real.sqrt p)
    (hlarge : ((4 : ℝ)^core.card *
      (1+2*(tail.card : ℝ)/A397683Sieve.delta tail A397683Tensor.theta)+2)^2 < p) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ orderOf x = p-1 ∧ orderOf (x+1) = p-1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hprime : ∀ r ∈ core, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (hcore hr)
  obtain ⟨x,hx,hfree⟩ := exists_core_tail_of_direct_threshold
    (pairUniverse : Finset (ZMod p)) core tail
    (freeCondition (fun r => χ^((p-1)/r))) A397683Tensor.theta (coreTheta core) p core.card
    (fun r hr => theta_le_one (Nat.prime_of_mem_primeFactors (htail hr)))
    hδ (coreTheta_pos core hprime) hbase hpass hlarge
  have hx0 : x ≠ 0 ∧ x+1 ≠ 0 := by
    simpa only [pairUniverse, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  refine ⟨x,hx0.1,hx0.2,?_,?_⟩
  · apply primitive_order_of_free p hp χ x hx0.1
    intro r hr
    have hm : r ∈ core ∪ tail := by rwa [hunion]
    simpa only [freeCondition, Bool.false_eq_true, if_false] using hfree r hm false
  · apply primitive_order_of_free p hp χ (x+1) hx0.2
    intro r hr
    have hm : r ∈ core ∪ tail := by rwa [hunion]
    simpa only [freeCondition, if_true] using hfree r hm true

/-- The actual two-coordinate passing errors, specialized to all prime
components of one full-order character. -/
theorem passing_error (p : ℕ) [Fact p.Prime] (hp : p.Prime)
    (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = p-1)
    (core tail : Finset ℕ) (hcore : core ⊆ (p-1).primeFactors)
    (htail : tail ⊆ (p-1).primeFactors) (hdisj : Disjoint core tail) :
    ∀ r ∈ tail, ∀ side,
      |(((coreSet (pairUniverse : Finset (ZMod p)) core
          (freeCondition (fun r => χ^((p-1)/r)))) \
        tailBad (coreSet pairUniverse core (freeCondition (fun r => χ^((p-1)/r))))
          (freeCondition (fun r => χ^((p-1)/r))) r side).card : ℝ) -
        A397683Tensor.theta r *
          (coreSet pairUniverse core (freeCondition (fun r => χ^((p-1)/r)))).card| ≤
      (coreTheta core)^2 * A397683Tensor.theta r * (4 : ℝ)^core.card * Real.sqrt p := by
  classical
  have hprime : ∀ r ∈ core, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (hcore hr)
  have hpow : ((2 : ℝ)^core.card)^2 = (4 : ℝ)^core.card := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  intro r hr side
  have hrprime := Nat.prime_of_mem_primeFactors (htail hr)
  have hcop : ∀ i : core, Nat.Coprime (i : ℕ) r := by
    intro i
    apply (Nat.coprime_primes (hprime i i.property) hrprime).mpr
    intro he
    exact Finset.disjoint_left.mp hdisj (he ▸ i.property) hr
  cases side with
  | false =>
    rw [pass_count_eq_left, core_count_eq_pairCount]
    have he := leftPairCount_error (F := ZMod p) (fun i : core => (i : ℕ))
      (fun i : core => χ^((p-1)/(i : ℕ))) (fun i => hprime i i.property)
      (fun i => prime_component_order p hp χ hχ i (hcore i.property))
      (χ^((p-1)/r)) r hrprime (prime_component_order p hp χ hχ r (htail hr)) hcop
    simpa only [ZMod.card, Fintype.card_coe, hpow, coreTheta] using he
  | true =>
    rw [pass_count_eq_right, core_count_eq_pairCount]
    have he := rightPairCount_error (F := ZMod p) (fun i : core => (i : ℕ))
      (fun i : core => χ^((p-1)/(i : ℕ))) (fun i => hprime i i.property)
      (fun i => prime_component_order p hp χ hχ i (hcore i.property))
      (χ^((p-1)/r)) r hrprime (prime_component_order p hp χ hχ r (htail hr)) hcop
    simpa only [ZMod.card, Fintype.card_coe, hpow, coreTheta] using he

/-- Unconditional consecutive primitive roots in the large residue classes
needed by the A397683 argument. There are no character-sum hypotheses. -/
theorem large_prime (p : ℕ) (hp : p.Prime) (hlarge : 260000 ≤ p)
    (hres : p % 20 = 3 ∨ p % 20 = 7) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ orderOf x = p-1 ∧ orderOf (x+1) = p-1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ,hχ⟩ := exists_full_character p hp
  obtain ⟨k,hk,hd,hbound⟩ := primeFactors_real_eligible p hlarge hres
  let core := factorCore (p-1) k
  let tail := factorTail (p-1) k
  have hcore : core ⊆ (p-1).primeFactors := factorCore_subset _ _ hk
  have htail : tail ⊆ (p-1).primeFactors := factorTail_subset _ _
  have hprime : ∀ r ∈ tail, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (htail hr)
  have hδeq := sieve_delta_eq tail hprime
  have hδ : 0 < A397683Sieve.delta tail A397683Tensor.theta := by
    rw [hδeq]
    exact hd
  have hbound' : ((4 : ℝ)^core.card *
      (1+2*(tail.card : ℝ)/A397683Sieve.delta tail A397683Tensor.theta)+2)^2 < p := by
    rw [hδeq]
    exact hbound
  exact primitive_pair_of_sieve_estimates p hp χ core tail hcore htail
    (factorCore_union_factorTail _ _ hk) hδ (core_lower p hp χ hχ core hcore)
    (passing_error p hp χ hχ core tail hcore htail (factorCore_disjoint_factorTail _ _ hk)) hbound'

end A397683LargePrime

end


section

namespace A397683FastFactors

def oddTrial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    match Nat.ble (Nat.mul d d) n with
    | false => true
    | true =>
      match Nat.beq (Nat.mod n d) 0 with
      | true => false
      | false => oddTrial n (Nat.add d 2) fuel

def fastPrime (n : ℕ) : Bool :=
  match Bool.and (Nat.ble 2 n) (Nat.ble n 260000) with
  | false => false
  | true =>
    match Nat.beq n 2 with
    | true => true
    | false =>
      match Nat.beq (Nat.land n 1) 1 with
      | false => false
      | true => oddTrial n 3 256

lemma oddTrial_sound {n d fuel : ℕ} (h : oddTrial n d fuel = true) :
    ∀ j < fuel, (d + 2 * j) ^ 2 ≤ n → ¬ (d + 2 * j) ∣ n := by
  induction fuel generalizing d with
  | zero => intro j hj; omega
  | succ fuel ih =>
    intro j hj hsq hdiv
    unfold oddTrial at h
    cases hle : Nat.ble (Nat.mul d d) n with
    | false =>
      have hlt : n < d * d := by
        by_contra hge
        have : Nat.ble (Nat.mul d d) n = true := Nat.ble_eq_true_of_le (Nat.not_lt.mp hge)
        rw [this] at hle; cases hle
      have hd : d ≤ d + 2 * j := by omega
      nlinarith
    | true =>
      rw [hle] at h; dsimp only at h
      cases hmod : Nat.beq (Nat.mod n d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h; dsimp only at h
        cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero] at hdiv
          have hm0 : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd hdiv
          have : Nat.beq (Nat.mod n d) 0 = true := Nat.beq_eq.mpr hm0
          rw [this] at hmod; cases hmod
        | succ j =>
          have heq : d + 2 * (j + 1) = (d + 2) + 2 * j := by omega
          exact ih h j (by omega) (by simpa only [heq] using hsq) (by simpa only [heq] using hdiv)

theorem fastPrime_sound {n : ℕ} (h : fastPrime n = true) : n.Prime := by
  unfold fastPrime at h
  cases hb : Bool.and (Nat.ble 2 n) (Nat.ble n 260000) with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h; dsimp only at h
    rcases Bool.and_eq_true_iff.mp hb with ⟨h2, hhi⟩
    have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hhi' : n ≤ 260000 := Nat.le_of_ble_eq_true hhi
    cases heq2 : Nat.beq n 2 with
    | true =>
      have : n = 2 := Nat.eq_of_beq_eq_true heq2
      subst this; exact Nat.prime_two
    | false =>
      rw [heq2] at h; dsimp only at h
      cases hodd : Nat.beq (Nat.land n 1) 1 with
      | false => rw [hodd] at h; cases h
      | true =>
        rw [hodd] at h; dsimp only at h
        have hodd' : n % 2 = 1 := by
          have : Nat.land n 1 = 1 := Nat.eq_of_beq_eq_true hodd
          change n &&& 1 = 1 at this
          rwa [Nat.and_one_is_mod] at this
        by_contra hnprime
        let m := n.minFac
        have hmprime : m.Prime := Nat.minFac_prime (by omega : n ≠ 1)
        have hmdiv : m ∣ n := Nat.minFac_dvd n
        have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnprime
        have hm2 : m ≠ 2 := by
          intro hm
          have hh : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (hm ▸ hmdiv)
          omega
        have hmlo : 3 ≤ m := by have := hmprime.two_le; omega
        have hmhi : m ≤ 509 := by nlinarith
        have hmod : m % 2 = 1 := Nat.odd_iff.mp (hmprime.odd_of_ne_two hm2)
        have he : m = 3 + 2 * ((m - 3) / 2) := by omega
        exact oddTrial_sound h ((m - 3) / 2) (by omega)
          (by simpa only [← he] using hmsq) (by simpa only [← he] using hmdiv)

def listProd : List ℕ → ℕ
  | [] => 1
  | a :: t => Nat.mul a (listProd t)

lemma listProd_eq (l : List ℕ) : listProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [listProd, ih]

def factorCert (n : ℕ) (factors : List ℕ) : Bool :=
  Bool.and (Nat.beq (listProd factors) n) (factors.all fastPrime)

lemma prime_dvd_product_mem {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hp : ∀ r ∈ factors, r.Prime) (hdiv : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil =>
    simp only [List.prod_nil] at hdiv
    exact (hq.not_dvd_one hdiv).elim
  | cons a factors ih =>
    simp only [List.prod_cons] at hdiv
    rcases hq.dvd_mul.mp hdiv with ha | ht
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).mp ha))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hp r (by simp [hr])) ht))

theorem factorCert_covers {n q : ℕ} {factors : List ℕ}
    (h : factorCert n factors = true) (hq : q.Prime) (hdiv : q ∣ n) : q ∈ factors := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hprod, hall⟩
  have heq : factors.prod = n := by rw [← listProd_eq]; exact Nat.eq_of_beq_eq_true hprod
  apply prime_dvd_product_mem hq factors (fun r hr => fastPrime_sound (List.all_eq_true.mp hall r hr))
  rwa [heq]

end A397683FastFactors

end

section

namespace ConsecutiveOrder

def modPowAux (p b e acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | f + 1 =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (Nat.land e 1) 0 with
        | true => acc
        | false => Nat.mod (Nat.mul acc b) p
      modPowAux p (Nat.mod (Nat.mul b b) p) (Nat.shiftRight e 1) acc' f

theorem modPowAux_lt {p b e acc f : ℕ} (hp : 0 < p) (hacc : acc < p) :
    modPowAux p b e acc f < p := by
  induction f generalizing b e acc with
  | zero => exact hacc
  | succ f ih =>
    unfold modPowAux
    cases Nat.beq e 0 with
    | true => exact hacc
    | false =>
      apply ih
      cases Nat.beq (Nat.land e 1) 0 with
      | true => exact hacc
      | false => exact Nat.mod_lt _ hp

theorem modPowAux_cast (p f b e acc : ℕ) (he : e < 2 ^ f) :
    (modPowAux p b e acc f : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
  induction f generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [modPowAux]
  | succ f ih =>
    unfold modPowAux
    cases h0 : Nat.beq e 0 with
    | true =>
      have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
      subst he0; simp
    | false =>
      have hsh : Nat.shiftRight e 1 = e / 2 := by
        change e >>> 1 = e / 2; rw [Nat.shiftRight_eq_div_pow]
      have hh : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hmod_eq : Nat.land e 1 = e % 2 := by
        change e &&& 1 = e % 2; exact Nat.and_one_is_mod e
      dsimp only
      rw [hsh, ih _ _ _ hh]
      cases hbit : Nat.beq (Nat.land e 1) 0 with
      | true =>
        have heven : e % 2 = 0 := by rw [← hmod_eq]; exact Nat.eq_of_beq_eq_true hbit
        dsimp only
        change (acc : ZMod p) * ((b * b % p : ℕ) : ZMod p) ^ (e / 2) = _
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      | false =>
        have hodd : e % 2 = 1 := by
          have hne : e % 2 ≠ 0 := by
            intro h; have : Nat.beq (Nat.land e 1) 0 = true := by rw [hmod_eq, h]; rfl
            rw [this] at hbit; cases hbit
          omega
        dsimp only
        change ((acc * b % p : ℕ) : ZMod p) * ((b * b % p : ℕ) : ZMod p) ^ (e / 2) = _
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← sq, ← pow_mul,
          mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

theorem modPowAux_eq_one {p x f n : ℕ} (hp : 1 < p) (hn : n < 2 ^ f) :
    modPowAux p x n 1 f = 1 ↔ (x : ZMod p) ^ n = 1 := by
  have hc := modPowAux_cast p f x n 1 hn
  rw [Nat.cast_one, one_mul] at hc
  rw [← hc]
  constructor
  · intro h; rw [h, Nat.cast_one]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (modPowAux_lt (by omega : 0 < p) hp),
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hv
    exact hv

theorem order_eq_of_factor_tests {G : Type*} [Monoid G] {x : G} {n : ℕ} (hn : 0 < n)
    (hpow : x ^ n = 1) (hfac : ∀ q ∈ n.primeFactors, x ^ (n / q) ≠ 1) : orderOf x = n := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hc₁ : 1 < c := by
    by_contra! h
    have hh : c = 1 := by
      by_cases hc₀ : c = 0
      · simp [hc₀] at hc; omega
      omega
    exact hne (by simpa [hh] using hc.symm)
  obtain ⟨q, hq, ⟨b, hb⟩⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  have hmul : n = (orderOf x * b) * q := by
    rw [hc, hb, mul_comm q b, ← mul_assoc]
  have hqn : q ∣ n := ⟨orderOf x * b, hmul.trans (mul_comm _ _)⟩
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
  apply hfac q hqmem
  rw [hmul, Nat.mul_div_cancel _ hq.pos, pow_mul, pow_orderOf_eq_one, one_pow]

def orderTest (p x : ℕ) (factors : List ℕ) : Bool :=
  Bool.and (Nat.beq (modPowAux p x (Nat.sub p 1) 1 18) 1)
    (factors.all (fun q => Bool.not (Nat.beq (modPowAux p x (Nat.div (Nat.sub p 1) q) 1 18) 1)))

theorem orderTest_sound {p x : ℕ} {factors : List ℕ} (hp : 1 < p) (hb : p ≤ 260000)
    (hf : A397683FastFactors.factorCert (p - 1) factors = true)
    (h : orderTest p x factors = true) : orderOf (x : ZMod p) = p - 1 := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, hall⟩
  have hpow := (modPowAux_eq_one hp (by omega : p - 1 < 2 ^ 18)).mp (Nat.eq_of_beq_eq_true h1)
  apply order_eq_of_factor_tests (by omega) hpow
  intro q hq
  obtain ⟨hq', hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqmem := A397683FastFactors.factorCert_covers hf hq' hqd
  have hq'' := List.all_eq_true.mp hall q hqmem
  have hbound := (Nat.div_le_self (p - 1) q).trans_lt (by omega : p - 1 < 2 ^ 18)
  intro he
  have he1 : modPowAux p x ((p - 1) / q) 1 18 = 1 := (modPowAux_eq_one hp hbound).mpr he
  change Bool.not (Nat.beq (modPowAux p x ((p - 1) / q) 1 18) 1) = true at hq''
  rw [he1] at hq''; cases hq''

def pairTest (p x : ℕ) (factors : List ℕ) : Bool :=
  Bool.and (Nat.ble 1 x) (Bool.and (Nat.ble (Nat.add x 2) p)
    (Bool.and (A397683FastFactors.factorCert (Nat.sub p 1) factors)
      (Bool.and (orderTest p x factors) (orderTest p (Nat.add x 1) factors))))

def isPrime509 (n : ℕ) : Bool :=
  let rec go (d fuel : ℕ) : Bool :=
    match fuel with
    | 0 => true
    | fuel + 1 =>
      match Nat.ble (Nat.mul d d) n with
      | false => true
      | true =>
        match Nat.beq (Nat.mod n d) 0 with
        | true => false
        | false => go (Nat.add d 2) fuel
  match Nat.ble n 2 with
  | true => Nat.beq n 2
  | false =>
    match Nat.beq (Nat.land n 1) 0 with
    | true => false
    | false => go 3 12

def oddPrimes509 : List ℕ :=
  (List.range 510).filter (fun n => Bool.and (Nat.ble 3 n) (isPrime509 n))

def findOddDiv (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs =>
    match Nat.ble (Nat.mul q q) p with
    | false => 0
    | true =>
      match Nat.beq (Nat.mod p q) 0 with
      | true => q
      | false => findOddDiv p qs

def divAll (m q : ℕ) (acc : List ℕ) : ℕ → ℕ × List ℕ
  | 0 => (m, acc)
  | fuel + 1 =>
    match Nat.beq (Nat.mod m q) 0 with
    | true => divAll (Nat.div m q) q (q :: acc) fuel
    | false => (m, acc)

def factorMult (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => match Nat.ble 2 m with | true => m :: acc | false => acc
  | q :: qs, acc =>
    match Nat.ble (Nat.mul q q) m with
    | false => match Nat.ble 2 m with | true => m :: acc | false => acc
    | true =>
      match Nat.beq (Nat.mod m q) 0 with
      | true =>
        let r := divAll (Nat.div m q) q (q :: acc) 18
        factorMult r.1 qs r.2
      | false => factorMult m qs acc

def dedupSorted : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    match Nat.beq a b with
    | true => dedupSorted (b :: t)
    | false => a :: dedupSorted (b :: t)

def isPrimFast (p pm1 x : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    match Nat.beq (modPowAux p x (Nat.div pm1 q) 1 18) 1 with
    | true => false
    | false => isPrimFast p pm1 x qs

def findPairX (p pm1 x : ℕ) (ufacs : List ℕ) (prev : Bool) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    match isPrimFast p pm1 x ufacs with
    | true =>
      match prev with
      | true => Nat.sub x 1
      | false => findPairX p pm1 (Nat.add x 1) ufacs true fuel
    | false => findPairX p pm1 (Nat.add x 1) ufacs false fuel

def checkCand (ps : List ℕ) (p : ℕ) : Bool :=
  match Bool.or (Nat.ble p 169) (Nat.ble 260000 p) with
  | true => true
  | false =>
    let d := findOddDiv p ps
    match Bool.and (Nat.ble 2 d) (Bool.and (Nat.ble (Nat.add d 1) p) (Nat.beq (Nat.mod p d) 0)) with
    | true => true
    | false =>
      let pm1 := Nat.sub p 1
      let r2 := divAll pm1 2 [] 18
      let facs := factorMult r2.1 ps r2.2
      let ufacs := (dedupSorted facs).reverse
      let x := findPairX p pm1 1 ufacs false 125
      pairTest p x facs

theorem checkCand_sound {ps : List ℕ} {p : ℕ} (h : checkCand ps p = true)
    (hp : p.Prime) (h170 : 170 ≤ p) (hb : p < 260000) :
    ∃ x : ℕ, 1 ≤ x ∧ x + 1 < p ∧ orderOf (x : ZMod p) = p - 1 ∧
      orderOf ((x + 1 : ℕ) : ZMod p) = p - 1 := by
  unfold checkCand at h
  have hnot169 : Nat.ble p 169 = false := by
    cases hle : Nat.ble p 169 with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true hle; omega
  have hnot260 : Nat.ble 260000 p = false := by
    cases hle : Nat.ble 260000 p with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true hle; omega
  rw [hnot169, hnot260] at h; dsimp only at h
  set d := findOddDiv p ps
  cases hcomp : Bool.and (Nat.ble 2 d) (Bool.and (Nat.ble (Nat.add d 1) p) (Nat.beq (Nat.mod p d) 0)) with
  | true =>
    rcases Bool.and_eq_true_iff.mp hcomp with ⟨hd2, hrest⟩
    rcases Bool.and_eq_true_iff.mp hrest with ⟨hdp, hmod⟩
    have hd2' : 2 ≤ d := Nat.le_of_ble_eq_true hd2
    have hdp' : d + 1 ≤ p := Nat.le_of_ble_eq_true hdp
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
    have hn := (Nat.prime_def_lt.mp hp).2 d (by omega) hdvd
    omega
  | false =>
    rw [hcomp] at h; dsimp only at h
    unfold pairTest at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hx1, h2⟩
    rcases Bool.and_eq_true_iff.mp h2 with ⟨hxp, h3⟩
    rcases Bool.and_eq_true_iff.mp h3 with ⟨hfac, h4⟩
    rcases Bool.and_eq_true_iff.mp h4 with ⟨ho1, ho2⟩
    have hx1' : 1 ≤ _ := Nat.le_of_ble_eq_true hx1
    have hxp' : _ + 2 ≤ p := Nat.le_of_ble_eq_true hxp
    exact ⟨_, hx1', Nat.lt_of_succ_le hxp',
      orderTest_sound hp.one_lt (by omega) hfac ho1, orderTest_sound hp.one_lt (by omega) hfac ho2⟩

def checkRange (ps : List ℕ) : ℕ → ℕ → Bool
  | 0, k => Bool.and (checkCand ps (Nat.add (Nat.mul 20 k) 3)) (checkCand ps (Nat.add (Nat.mul 20 k) 7))
  | d + 1, k =>
    Bool.and (checkRange ps d k) (checkRange ps d (Nat.add k (Nat.shiftLeft 1 d)))

theorem checkRange_sound {ps : List ℕ} {d k0 : ℕ} (h : checkRange ps d k0 = true) :
    ∀ k, k0 ≤ k → k < k0 + 2 ^ d →
      checkCand ps (20 * k + 3) = true ∧ checkCand ps (20 * k + 7) = true := by
  induction d generalizing k0 with
  | zero =>
    intro k hk1 hk2
    have hk : k = k0 := by simp at hk2; omega
    subst hk
    exact Bool.and_eq_true_iff.mp h
  | succ d ih =>
    unfold checkRange at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
    intro k hk1 hk2
    have hpow : Nat.shiftLeft 1 d = 2 ^ d := by
      change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    rw [hpow] at hr
    by_cases hmid : k < k0 + 2 ^ d
    · exact ih hl k hk1 hmid
    · have hk2' : k < k0 + 2 ^ d + 2 ^ d := by
        simpa [pow_succ, Nat.mul_two, Nat.add_assoc] using hk2
      exact ih hr k (Nat.not_lt.mp hmid) hk2'


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_0 : checkRange oddPrimes509 10 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_1 : checkRange oddPrimes509 10 1024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_2 : checkRange oddPrimes509 10 2048 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_3 : checkRange oddPrimes509 10 3072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_4 : checkRange oddPrimes509 10 4096 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_5 : checkRange oddPrimes509 10 5120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_6 : checkRange oddPrimes509 10 6144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_7 : checkRange oddPrimes509 10 7168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_8 : checkRange oddPrimes509 10 8192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_9 : checkRange oddPrimes509 10 9216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_10 : checkRange oddPrimes509 10 10240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_11 : checkRange oddPrimes509 10 11264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range_ok_12 : checkRange oddPrimes509 10 12288 = true := by decide +kernel

theorem finite_primitive_pair {p : ℕ} (hp : p.Prime) (h170 : 170 ≤ p)
    (hres : p % 20 = 3 ∨ p % 20 = 7) (hb : p < 260000) :
    ∃ x : ℕ, 1 ≤ x ∧ x + 1 < p ∧ orderOf (x : ZMod p) = p - 1 ∧
      orderOf ((x + 1 : ℕ) : ZMod p) = p - 1 := by
  have h1024 : 2 ^ 10 = 1024 := by decide
  have hk_lt : p / 20 < 13000 := by omega
  have hblk : p / 20 / 1024 < 13 := by omega
  have hcand : checkCand oddPrimes509 (20 * (p / 20) + 3) = true ∧
      checkCand oddPrimes509 (20 * (p / 20) + 7) = true := by
    have hq := hblk
    generalize hidx : p / 20 / 1024 = q at hq
    have hlo : 1024 * q ≤ p / 20 := by omega
    have hhi : p / 20 < 1024 * q + 2 ^ 10 := by rw [h1024]; omega
    interval_cases q
    · exact checkRange_sound range_ok_0 _ hlo hhi
    · exact checkRange_sound range_ok_1 _ hlo hhi
    · exact checkRange_sound range_ok_2 _ hlo hhi
    · exact checkRange_sound range_ok_3 _ hlo hhi
    · exact checkRange_sound range_ok_4 _ hlo hhi
    · exact checkRange_sound range_ok_5 _ hlo hhi
    · exact checkRange_sound range_ok_6 _ hlo hhi
    · exact checkRange_sound range_ok_7 _ hlo hhi
    · exact checkRange_sound range_ok_8 _ hlo hhi
    · exact checkRange_sound range_ok_9 _ hlo hhi
    · exact checkRange_sound range_ok_10 _ hlo hhi
    · exact checkRange_sound range_ok_11 _ hlo hhi
    · exact checkRange_sound range_ok_12 _ hlo hhi
  rcases hres with h3 | h7
  · have hp_eq : 20 * (p / 20) + 3 = p := by omega
    exact checkCand_sound (hp_eq ▸ hcand.1) hp h170 (by omega)
  · have hp_eq : 20 * (p / 20) + 7 = p := by omega
    exact checkCand_sound (hp_eq ▸ hcand.2) hp h170 (by omega)


end ConsecutiveOrder

end

section

namespace A397683Finish

def BoundedPrimitivePairs : Prop :=
  ∀ {p : ℕ}, p.Prime → 170 ≤ p → (p%20 = 3 ∨ p%20 = 7) → p < 260000 →
    ∃ x : ℕ, 1 ≤ x ∧ x+1 < p ∧ orderOf (x : ZMod p) = p-1 ∧
      orderOf ((x+1 : ℕ) : ZMod p) = p-1

def LargePrimitivePairs : Prop :=
  ∀ {p : ℕ}, p.Prime → 260000 ≤ p → (p%20 = 3 ∨ p%20 = 7) →
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ orderOf x = p-1 ∧
      orderOf (x+1) = p-1

theorem primeInput (small : BoundedPrimitivePairs) (large : LargePrimitivePairs) :
    A397683PrimePowerLift.PrimeInput := by
  intro p hp ho h3 h7
  apply A397683GoodPrimes.assemble_prime_pair _ hp ho h3 h7
  intro p hp ho h170 hres
  have hprim : ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ orderOf x = p-1 ∧
      orderOf (x+1) = p-1 := by
    by_cases hbound : p < 260000
    · obtain ⟨x, hx, hxp, hd, hd'⟩ := small hp h170 hres hbound
      refine ⟨(x : ZMod p), ?_, ?_, hd, by simpa only [Nat.cast_add, Nat.cast_one] using hd'⟩
      · rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hx (by omega)
      · rw [← Nat.cast_one, ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hxp
    · exact large hp (Nat.le_of_not_gt hbound) hres
  obtain ⟨x, hx, hx', hd, hd'⟩ := hprim
  have heven : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  exact ⟨x, hx, hx', hd.trans hd'.symm, by rw [hd]; exact heven⟩

end A397683Finish

end

theorem OMA.solution : type_of% @OMA.S_oeis_a397683.main := by
  exact A397683CRT.characterization_of_primePowerInput
    (A397683PrimePowerLift.primePowerInput_of_primeInput
      (A397683Finish.primeInput ConsecutiveOrder.finite_primitive_pair
        (fun {p} => A397683LargePrime.large_prime p)))
    A397683CRT.obstruction3 A397683CRT.obstruction7
