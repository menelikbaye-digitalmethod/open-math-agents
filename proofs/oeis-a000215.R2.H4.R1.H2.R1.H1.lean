import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R1

/-! @liangzhang44 previously proved all three prime families in twentyfour_closed
(Left to Solve notes 872374–872424 on OEIS A000215). The order and geometric-sum
lemmas through gcd_level below are theirs, from notes 862696 and 862706.
@BAIPIAOKER with Codex supplied the finite modular certificates below and
assembled this proof for the merged H1 statement. -/

-- Uses note #862696
-- Uses note #862706

namespace HaslerLevels

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩


/-- If v divides 2^(t p^(j+k)) - 1 and p does not divide v, then the part of v inside
    2^(t p^j) - 1 is congruent to v modulo p^(j+1). -/
theorem gcd_level (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
  obtain ⟨w, d, hwd, _, hw, hgd⟩ := split_test t p j k v ht hp hn h
  rw [← hgd]
  have h1 := hw.mul_right d
  rw [one_mul, ← hwd] at h1
  exact h1.symm

end HaslerLevels


namespace Fermat215

abbrev firstModulus : Nat := 16777215

def FirstTests (p k : Nat) : Prop :=
  Nat.gcd (24*p^k-1) firstModulus % p = p-1 ∧
  Nat.gcd (24*p^k+1) firstModulus % p = 1

instance (p k : Nat) : Decidable (FirstTests p k) := by
  unfold FirstTests
  infer_instance

private theorem gcdCongr {x y : Nat} (h : x % firstModulus = y % firstModulus) :
    Nat.gcd x firstModulus = Nat.gcd y firstModulus := by
  rw [Nat.gcd_comm x, Nat.gcd_rec firstModulus x, h, ← Nat.gcd_rec, Nat.gcd_comm]

private theorem predMod (x d : Nat) (hx : 0<x) (hd : 0<d) :
    (x + (d-1))%d = (x-1)%d := by
  rw [show x+(d-1)=(x-1)+d by omega, Nat.add_mod_right]

private theorem firstTestsCongr {p k l : Nat} (hp : 0 < p)
    (h : (24*p^k) % firstModulus = (24*p^l) % firstModulus) :
    FirstTests p k ↔ FirstTests p l := by
  have hk : 0 < 24*p^k := Nat.mul_pos (by decide) (Nat.pow_pos hp)
  have hl : 0 < 24*p^l := Nat.mul_pos (by decide) (Nat.pow_pos hp)
  have hm : (24*p^k-1) % firstModulus = (24*p^l-1) % firstModulus := by
    rw [← predMod _ _ hk (by decide), ← predMod _ _ hl (by decide),
      ← Nat.mod_add_mod, h, Nat.mod_add_mod]
  have ha : (24*p^k+1) % firstModulus = (24*p^l+1) % firstModulus := by
    rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]
  unfold FirstTests
  rw [gcdCongr hm, gcdCongr ha]

private theorem powerPeriod {p : Nat}
    (h : (24*p^241) % firstModulus = (24*p) % firstModulus) (i : Nat) :
    (24*p^(i+240+1)) % firstModulus = (24*p^(i+1)) % firstModulus := by
  rw [show i+240+1=241+i by omega, show i+1=1+i by omega,
    Nat.pow_add, Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem repeatPeriod (f : Nat → Nat) (h : ∀ i, f (i+240) = f i)
    (i q : Nat) : f (i+240*q) = f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i+240*(q+1)=i+240*q+240 by omega, h, ih]

private theorem selectLevelOne {p h r k : Nat} (hp : 0<p) (hk : 0<k)
    (hd : h ∣ 240)
    (per : (24*p^241) % firstModulus = (24*p) % firstModulus)
    (table : ∀ i : Fin 240, FirstTests p (i.val+1) → (i.val+1)%h=r)
    (ht : FirstTests p k) : k%h=r := by
  let j := k-1
  have hj : j+1=k := by dsimp [j]; omega
  let f := fun t => 24*p^(t+1) % firstModulus
  have hf : ∀ i, f (i+240) = f i := powerPeriod per
  have he := repeatPeriod f hf (j%240) (j/240)
  rw [Nat.mod_add_div] at he
  change (24*p^(j+1))%firstModulus = (24*p^(j%240+1))%firstModulus at he
  rw [hj] at he
  have ok := table ⟨j%240,Nat.mod_lt _ (by decide)⟩ ((firstTestsCongr hp he).mp ht)
  change (j%240+1)%h=r at ok
  rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod, hj] at ok
  exact ok


set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem levelOneFive {k : Nat} (hk : 0<k) (ht : FirstTests 5 k) : k%48=1 := by
  exact selectLevelOne (by decide) hk (by decide) (by decide) (by decide) ht

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem levelOneSeven {k : Nat} (hk : 0<k) (ht : FirstTests 7 k) : k%24=19 := by
  exact selectLevelOne (by decide) hk (by decide) (by decide) (by decide) ht

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem levelOneNineteen {k : Nat} (hk : 0<k) (ht : FirstTests 19 k) : k%12=1 := by
  exact selectLevelOne (by decide) hk (by decide) (by decide) (by decide) ht

theorem firstExponentFive : ¬ (24*5^1)^4-1 ∣ 2^(24*5^1)-1 := by
  intro h
  have bad := Nat.dvd_trans (by decide : 121 ∣ (24*5^1)^4-1) h
  exact (by decide : ¬ 121 ∣ 2^(24*5^1)-1) bad

theorem firstExponentNineteen : ¬ (24*19^1)^4-1 ∣ 2^(24*19^1)-1 := by
  intro h
  have bad := Nat.dvd_trans (by decide : 269 ∣ (24*19^1)^4-1) h
  exact (by decide : ¬ 269 ∣ 2^(24*19^1)-1) bad


end Fermat215


namespace OEIS215Level2

private abbrev Cong (m a b : Nat) : Prop := a % m = b % m

private theorem congMul {m a b c d : Nat} (ab : Cong m a b) (cd : Cong m c d) :
    Cong m (a*c) (b*d) := by
  show (a*c)%m = (b*d)%m
  rw [Nat.mul_mod a c, Nat.mul_mod b d, ab, cd]

private theorem congPow {m a b : Nat} (ab : Cong m a b) (e : Nat) :
    Cong m (a^e) (b^e) := by
  show (a^e)%m = (b^e)%m
  rw [Nat.pow_mod a, Nat.pow_mod b, ab]

private theorem congLower {m n a b : Nat} (h : n ∣ m) (ab : Cong m a b) :
    Cong n a b := by
  have w := congrArg (fun z => z % n) ab
  simpa only [Cong, Nat.mod_mod_of_dvd _ h] using w

private theorem congOne {d x : Nat} (hx : 0 < x) (h : d ∣ x-1) : Cong d x 1 := by
  obtain ⟨v,hv⟩ := h
  have hv' : x = 1 + v*d := by rw [Nat.mul_comm] at hv; omega
  simp [Cong, hv']

private theorem dvdPred {d x : Nat} (h : Cong d x 1) : d ∣ x-1 := by
  by_cases hsmall : d ≤ 1
  · have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl
    · have hx : x = 1 := by simpa only [Cong, Nat.mod_zero] using h
      subst x
      decide
    · exact Nat.one_dvd _
  · have hmod : x % d = 1 := by
      simpa only [Cong, Nat.mod_eq_of_lt (show 1 < d by omega)] using h
    refine ⟨x/d, ?_⟩
    have := Nat.mod_add_div x d
    omega

/-- Bounded-depth square-and-multiply; the exponent bound justifies its recursion. -/
private def modPow (m b e : Nat) : Nat → Nat
  | 0 => 1%m
  | f+1 =>
    let s := modPow m b (e/2) f
    (s*s*((b%m)^(e%2)))%m

private theorem modPow_eq (m b : Nat) (f : Nat) :
    ∀ e : Nat, e < 2^f → modPow m b e f = b^e %m := by
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    simp [modPow]
  | succ f ih =>
    intro e he
    have hh : e/2 < 2^f := by rw [Nat.pow_succ] at he; omega
    simp only [modPow, ih _ hh]
    have hrem : e/2 + e/2 + e%2 = e := by omega
    have hbase : Cong m (b%m) b := by simp [Cong]
    have hhalf : Cong m (b^(e/2)%m) (b^(e/2)) := by simp [Cong]
    have hc := congMul (congMul hhalf hhalf) (congPow hbase (e%2))
    simpa only [Cong, ← Nat.pow_add, hrem] using hc

private theorem excludeFactor {a s q e t : Nat}
    (apos : 0 < a) (spos : 0 < s) (hs : Cong q (s^e) 1)
    (ha : Nat.Coprime (a^e %q - 1) q) : Nat.Coprime (a*s^t-1) q := by
  let d := Nat.gcd (a*s^t-1) q
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hx : Cong d (a*s^t) 1 :=
    congOne (Nat.mul_pos apos (Nat.pow_pos spos)) (Nat.gcd_dvd_left _ _)
  have hc : Cong d ((s^e)^t) 1 := by
    simpa using congPow (congLower hdq hs) t
  have hxe : Cong d (a^e*(s^e)^t) 1 := by
    simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t e] using congPow hx e
  have heq : Cong d (a^e*(s^e)^t) (a^e) := by
    simpa using congMul (a:=a^e) (b:=a^e) (m:=d) rfl hc
  have hre : Cong d (a^e %q) 1 := by
    show (a^e%q)%d = 1%d
    rw [Nat.mod_mod_of_dvd _ hdq]
    exact Eq.trans (Eq.symm heq) hxe
  have hd1 : d ∣ 1 := ha.gcd_eq_one ▸ Nat.dvd_gcd (dvdPred hre) hdq
  exact Nat.eq_one_of_dvd_one hd1

private def factorOK (a s : Nat) (qe : Nat × Nat) : Bool :=
  decide (qe.2 < 2^100 ∧ modPow qe.1 s qe.2 100 = 1%qe.1 ∧
    Nat.Coprime (modPow qe.1 a qe.2 100 - 1) qe.1)

private theorem excludeAll {a s : Nat} (apos : 0 < a) (spos : 0 < s)
    (t : Nat) (L : List (Nat × Nat)) (ht : L.all (factorOK a s) = true) :
    Nat.Coprime (a*s^t-1) ((L.map Prod.fst).prod) := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ht
    rcases ht with ⟨hv, hvs⟩
    have hcheck : v.2 < 2^100 ∧ modPow v.1 s v.2 100 = 1%v.1 ∧
        Nat.Coprime (modPow v.1 a v.2 100 - 1) v.1 := of_decide_eq_true hv
    obtain ⟨he, hs, ha⟩ := hcheck
    rw [modPow_eq _ _ _ _ he] at hs ha
    exact (excludeFactor apos spos hs ha).mul_right (ih hvs)

private theorem adjacent {x : Nat} (hx : 0 < x) : Nat.Coprime (x-1) x := by
  show Nat.gcd (x-1) x = 1
  conv => lhs; rhs; rw [show x = (x-1)+1 by omega]
  simp

private theorem smallDivisor {Q B : Nat} (hq : Q < B*B) (hqpos : 0 < Q)
    (check : ∀ i : Fin B, 2 ≤ i.val → ¬ i.val ∣ Q) {d : Nat} (hd : d ∣ Q) :
    d = 1 ∨ d = Q := by
  obtain ⟨z,hz⟩ := hd
  have dp : 0 < d := by cases d <;> simp_all
  have zp : 0 < z := by cases z <;> simp_all
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases h2 : z = 1
  · exact Or.inr (by simpa [h2] using hz.symm)
  by_cases left : d < B
  · exact False.elim (check ⟨d,left⟩ (by simp; omega) ⟨z,hz⟩)
  by_cases right : z < B
  · exact False.elim (check ⟨z,right⟩ (by simp; omega) ⟨d,hz.trans (Nat.mul_comm _ _)⟩)
  have both := Nat.mul_le_mul (Nat.le_of_not_gt left) (Nat.le_of_not_gt right)
  omega

private theorem allowedGcd {a s D c F Q B : Nat} (L : List (Nat × Nat))
    (apos : 0 < a) (spos : 0 < s) (hc : c ∣ a)
    (ha : Cong F a 1) (hs : Cong F s 1)
    (prodEq : D = (c^2*(L.map Prod.fst).prod)*(F*Q))
    (checks : L.all (factorOK a s) = true)
    (qpos : 0 < Q) (qb : Q < B*B)
    (qprime : ∀ i : Fin B, 2 ≤ i.val → ¬ i.val ∣ Q) (t : Nat) :
    Nat.gcd (a*s^t-1) D = F ∨ Nat.gcd (a*s^t-1) D = F*Q := by
  let x := a*s^t
  have cx : c ∣ x := Nat.dvd_trans hc (Nat.dvd_mul_right _ _)
  have hxy := adjacent (Nat.mul_pos apos (Nat.pow_pos spos (n := t)))
  have csq : Nat.Coprime (x-1) (c^2) := (hxy.coprime_dvd_right cx).pow_right 2
  have all := csq.mul_right (excludeAll apos spos t L checks)
  have hdv : F ∣ x-1 := dvdPred (by simpa [x] using congMul ha (congPow hs t))
  obtain ⟨v,hv⟩ := hdv
  change Nat.gcd (x-1) D = F ∨ Nat.gcd (x-1) D = F*Q
  rw [prodEq, all.symm.gcd_mul_left_cancel_right, hv, Nat.gcd_mul_left]
  rcases smallDivisor qb qpos qprime (Nat.gcd_dvd_right v Q) with h | h <;> simp [h]


private def excludes5 : List (Nat × Nat) :=
  [(11,5),
   (13,1),
   (31,1),
   (41,5),
   (61,5),
   (151,25),
   (241,5),
   (1321,55),
   (61681,1285),
   (4562284561,95047595)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem levelTwo5 (k : Nat) (hk : k % 48 = 1) :
    Nat.gcd (24*5^k-1) (2^120-1) % 25 ≠ 24 := by
  let t := k/48
  have hk' : k = 1 + 48*t := by dsimp [t]; omega
  have prodEq : (2^120-1) = (15^2*(excludes5.map Prod.fst).prod)*(119*331) := by decide +kernel
  have checks : excludes5.all (factorOK (24*5^1) (5^48)) = true := by decide +kernel
  have qprime : ∀ i : Fin 19, 2 ≤ i.val → ¬ i.val ∣ 331 := by decide +kernel
  have choices := allowedGcd (a := (24*5^1)) (s := (5^48)) (c := 15) (F := 119)
    (Q := 331) (B := 19) excludes5 (by decide) (by decide) (by decide)
    (by decide) (by decide) prodEq checks (by decide) (by decide) qprime t
  rw [hk', Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc]
  rcases choices with hc | hc <;> rw [hc] <;> decide

private def excludes7 : List (Nat × Nat) :=
  [(5,1),
   (17,2),
   (43,1),
   (113,7),
   (127,21),
   (241,10),
   (337,7),
   (1429,119),
   (3361,7),
   (5419,301),
   (14449,43),
   (15790321,109655),
   (88959882481,1853330885)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem levelTwo7 (k : Nat) (hk : k % 24 = 19) :
    Nat.gcd (24*7^k-1) (2^168-1) % 49 ≠ 48 := by
  let t := k/24
  have hk' : k = 19 + 24*t := by dsimp [t]; omega
  have prodEq : (2^168-1) = (21^2*(excludes7.map Prod.fst).prod)*(13*29) := by decide +kernel
  have checks : excludes7.all (factorOK (24*7^19) (7^24)) = true := by decide +kernel
  have qprime : ∀ i : Fin 6, 2 ≤ i.val → ¬ i.val ∣ 29 := by decide +kernel
  have choices := allowedGcd (a := (24*7^19)) (s := (7^24)) (c := 21) (F := 13)
    (Q := 29) (B := 6) excludes7 (by decide) (by decide) (by decide)
    (by decide) (by decide) prodEq checks (by decide) (by decide) qprime t
  rw [hk', Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc]
  rcases choices with hc | hc <;> rw [hc] <;> decide

private def excludes19 : List (Nat × Nat) :=
  [(17,2),
   (229,19),
   (241,4),
   (457,19),
   (571,95),
   (1217,19),
   (148961,2660),
   (174763,1533),
   (32377,1349),
   (90289,1881),
   (131101,10925),
   (525313,7296),
   (160969,6707),
   (1212847,202141),
   (160465489,6686062),
   (9036489073,376520378),
   (275415303169,425023616),
   (24517014940753,1021542289198),
   (29034057164920993379000074993,604876190935854028729168229)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem levelTwo19 (k : Nat) (hk : k % 12 = 1) :
    Nat.gcd (24*19^k-1) (2^456-1) % 361 ≠ 360 := by
  let t := k/12
  have hk' : k = 1 + 12*t := by dsimp [t]; omega
  have prodEq : (2^456-1) = (3^2*(excludes19.map Prod.fst).prod)*(455*524287) := by decide +kernel
  have checks : excludes19.all (factorOK (24*19^1) (19^12)) = true := by decide +kernel
  have qprime : ∀ i : Fin 725, 2 ≤ i.val → ¬ i.val ∣ 524287 := by decide +kernel
  have choices := allowedGcd (a := (24*19^1)) (s := (19^12)) (c := 3) (F := 455)
    (Q := 524287) (B := 725) excludes19 (by decide) (by decide) (by decide)
    (by decide) (by decide) prodEq checks (by decide) (by decide) qprime t
  rw [hk', Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc]
  rcases choices with hc | hc <;> rw [hc] <;> decide


end OEIS215Level2



namespace Fermat215

/-- HaslerLevels.gcd_level specialized to t=24 and a fixed prime p. -/
def GcdLevel (p : Nat) : Prop :=
  ∀ j l v : Nat, ¬ p ∣ v → v ∣ 2^(24*p^(j+l))-1 →
    Nat.gcd v (2^(24*p^j)-1) % p^(j+1) = v % p^(j+1)

private theorem neighborsDivide (x : Nat) (hx : 0 < x) :
    (x-1) ∣ x^4-1 ∧ (x+1) ∣ x^4-1 := by
  obtain ⟨b, rfl⟩ : ∃ b, x=b+1 := ⟨x-1,by omega⟩
  have e1 : ((b+1)-1)*((b+1)^3+(b+1)^2+(b+1)+1)+1=(b+1)^4 := by
    simp only [Nat.add_sub_cancel]
    grind
  have e2 : ((b+1)+1)*(b*((b+1)^2+1))+1=(b+1)^4 := by grind
  exact ⟨⟨(b+1)^3+(b+1)^2+(b+1)+1,by omega⟩,⟨b*((b+1)^2+1),by omega⟩⟩

private theorem neighborResidues {m x : Nat} (hm : 1 < m) (hx : 0 < x) (hd : m ∣ x) :
    (x - 1) % m = m - 1 ∧ (x + 1) % m = 1 := by
  have h0 := Nat.mod_eq_zero_of_dvd hd
  constructor
  · calc
      (x-1)%m = ((x-1)+m)%m := (Nat.add_mod_right _ _).symm
      _ = (x+(m-1))%m := by rw [show (x-1)+m=x+(m-1) by omega]
      _ = m-1 := by rw [← Nat.mod_add_mod, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [← Nat.mod_add_mod, h0, Nat.zero_add, Nat.mod_eq_of_lt hm]

private theorem powerDivides {p j k : Nat} (h : j≤k) : p^j ∣ 24*p^k :=
  Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow p h) 24

private theorem neighborsPrimeTo {p x : Nat} (hp : 1<p) (hx : 0<x) (hd : p ∣ x) :
    (¬ p ∣ x-1) ∧ (¬ p ∣ x+1) := by
  obtain ⟨hm,ha⟩ := neighborResidues hp hx hd
  exact ⟨fun h => by have := Nat.mod_eq_zero_of_dvd h; omega,
    fun h => by have := Nat.mod_eq_zero_of_dvd h; omega⟩

/-- Both congruences here are definitionally the conjunction FirstTests p k. -/
theorem firstConditions {p k : Nat} (hp : 1<p) (hk : 0<k) (lev : GcdLevel p)
    (ht : (24*p^k)^4-1 ∣ 2^(24*p^k)-1) :
    Nat.gcd (24*p^k-1) 16777215 % p = p-1 ∧
    Nat.gcd (24*p^k+1) 16777215 % p = 1 := by
  have hx : 0<24*p^k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hd : p ∣ 24*p^k := by
    simpa only [Nat.pow_one] using powerDivides (p:=p) (j:=1) (k:=k) hk
  obtain ⟨dm,da⟩ := neighborsDivide _ hx
  obtain ⟨nm,na⟩ := neighborsPrimeTo hp hx hd
  obtain ⟨rm,ra⟩ := neighborResidues hp hx hd
  have cm := lev 0 k _ nm (by simpa only [Nat.zero_add] using Nat.dvd_trans dm ht)
  have ca := lev 0 k _ na (by simpa only [Nat.zero_add] using Nat.dvd_trans da ht)
  simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at cm ca
  exact ⟨cm.trans rm, ca.trans ra⟩

theorem secondCondition {p k : Nat} (hp : 1<p) (hk : 2≤k) (lev : GcdLevel p)
    (ht : (24*p^k)^4-1 ∣ 2^(24*p^k)-1) :
    Nat.gcd (24*p^k-1) (2^(24*p)-1) % p^2 = p^2-1 := by
  have hx : 0<24*p^k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hd : p ∣ 24*p^k := by
    simpa only [Nat.pow_one] using powerDivides (p:=p) (j:=1) (k:=k) (by omega)
  have nm := (neighborsPrimeTo hp hx hd).1
  have dm := Nat.dvd_trans (neighborsDivide _ hx).1 ht
  have cm := lev 1 (k-1) _ nm (by rw [show 1+(k-1)=k by omega]; exact dm)
  have h2 : 1<p^2 := by
    have hb : 2≤p := by omega
    have := Nat.pow_le_pow_left hb 2
    omega
  have rm := (neighborResidues h2 hx (powerDivides (p:=p) hk)).1
  simpa only [Nat.pow_one] using cm.trans rm


end Fermat215

namespace Fermat215

theorem closeFromGcd (p k : Nat) (hp : p=5 ∨ p=7 ∨ p=19) (hk : k≠0) (lev : GcdLevel p) :
    ¬ (24*p^k)^4-1 ∣ 2^(24*p^k)-1 := by
  intro ht
  obtain rfl|rfl|rfl := hp
  · by_cases he : k=1
    · exact firstExponentFive (he ▸ ht)
    have hk' := levelOneFive (by omega) (firstConditions (by decide) (by omega) lev ht)
    exact OEIS215Level2.levelTwo5 k hk' (secondCondition (by decide) (by omega) lev ht)
  · have hk' := levelOneSeven (by omega) (firstConditions (by decide) (by omega) lev ht)
    exact OEIS215Level2.levelTwo7 k hk' (secondCondition (by decide) (by omega) lev ht)
  · by_cases he : k=1
    · exact firstExponentNineteen (he ▸ ht)
    have hk' := levelOneNineteen (by omega) (firstConditions (by decide) (by omega) lev ht)
    exact OEIS215Level2.levelTwo19 k hk' (secondCondition (by decide) (by omega) lev ht)


end Fermat215



theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R1.H1 := by
  intro p k hp hk
  have hprime : Nat.Prime p := by
    rcases hp with rfl | rfl | rfl <;> decide
  apply Fermat215.closeFromGcd p k hp hk
  intro j l v hn h
  exact HaslerLevels.gcd_level 24 p j l v (by decide) hprime hn h
