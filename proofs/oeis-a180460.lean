import OMAStatements.S_oeis_a180460

open ArithmeticFunction
namespace SigmaGap

def q : Nat := 5444724865071564684659
def u : Nat := 406297463655737
def e : Nat := 2*q

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem u_minus_one : u-1 = 2^3*43*269*271*16201831 := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem q_minus_one : q-1 = 2*6700417*u := by decide

def powM (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, n =>
    let z := powM m a f (n/2)
    if n%2=0 then (z*z)%m else (z*z*a)%m

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem mod_powM (m a f n : ℕ) (hn : n < 2^f) : a^n ≡ powM m a f n [MOD m] := by
  induction f generalizing n with
  | zero =>
    simp at hn
    simp [hn, powM, Nat.ModEq]
  | succ f ih =>
    have hn' : n/2 < 2^f := by
      rw [pow_succ] at hn
      omega
    have h := ih _ hn'
    unfold powM
    dsimp only
    split
    · rename_i nh
      have hn0 : n = n/2+n/2 := by omega
      conv_lhs => rw [hn0, pow_add]
      exact (h.mul h).trans (Nat.mod_modEq _ _).symm
    · rename_i nh
      have hn0 : n = n/2+n/2+1 := by omega
      conv_lhs => rw [hn0, pow_succ, pow_add]
      exact ((h.mul h).mul (Nat.ModEq.refl a)).trans (Nat.mod_modEq _ _).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem certPower {m a n r : ℕ} (hn : n < 2^80)
    (hc : powM m a 80 n = r) : (a : ZMod m)^n = (r : ZMod m) := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, ← hc]
  exact mod_powM m a 80 n hn

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_fermat : (3 : ZMod u) ^ (u-1) = 1 := by
  have h := certPower (m := u) (a := 3) (n := (u-1)) (r := 1) (by decide) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_2 : (3 : ZMod u) ^ ((u-1)/2) ≠ 1 := by
  have h := certPower (m := u) (a := 3) (n := ((u-1)/2)) (r := 406297463655736) (by decide) (by decide +kernel)
  rw [show (3 : ZMod u) ^ ((u-1)/2) = 406297463655736 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 406297463655736 1 u).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq u 406297463655736 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_43 : (3 : ZMod u) ^ ((u-1)/43) ≠ 1 := by
  have h := certPower (m := u) (a := 3) (n := ((u-1)/43)) (r := 297129383823407) (by decide) (by decide +kernel)
  rw [show (3 : ZMod u) ^ ((u-1)/43) = 297129383823407 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 297129383823407 1 u).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq u 297129383823407 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_269 : (3 : ZMod u) ^ ((u-1)/269) ≠ 1 := by
  have h := certPower (m := u) (a := 3) (n := ((u-1)/269)) (r := 325911634228596) (by decide) (by decide +kernel)
  rw [show (3 : ZMod u) ^ ((u-1)/269) = 325911634228596 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 325911634228596 1 u).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq u 325911634228596 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_271 : (3 : ZMod u) ^ ((u-1)/271) ≠ 1 := by
  have h := certPower (m := u) (a := 3) (n := ((u-1)/271)) (r := 129978365242780) (by decide) (by decide +kernel)
  rw [show (3 : ZMod u) ^ ((u-1)/271) = 129978365242780 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 129978365242780 1 u).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq u 129978365242780 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem u_16201831 : (3 : ZMod u) ^ ((u-1)/16201831) ≠ 1 := by
  have h := certPower (m := u) (a := 3) (n := ((u-1)/16201831)) (r := 144780828626524) (by decide) (by decide +kernel)
  rw [show (3 : ZMod u) ^ ((u-1)/16201831) = 144780828626524 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 144780828626524 1 u).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq u 144780828626524 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_fermat : (2 : ZMod q) ^ (q-1) = 1 := by
  have h := certPower (m := q) (a := 2) (n := (q-1)) (r := 1) (by decide) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_2 : (2 : ZMod q) ^ ((q-1)/2) ≠ 1 := by
  have h := certPower (m := q) (a := 2) (n := ((q-1)/2)) (r := 5444724865071564684658) (by decide) (by decide +kernel)
  rw [show (2 : ZMod q) ^ ((q-1)/2) = 5444724865071564684658 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 5444724865071564684658 1 q).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq q 5444724865071564684658 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_6700417 : (2 : ZMod q) ^ ((q-1)/6700417) ≠ 1 := by
  have h := certPower (m := q) (a := 2) (n := ((q-1)/6700417)) (r := 4132685887484445058821) (by decide) (by decide +kernel)
  rw [show (2 : ZMod q) ^ ((q-1)/6700417) = 4132685887484445058821 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 4132685887484445058821 1 q).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq q 4132685887484445058821 1) hh
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_u : (2 : ZMod q) ^ ((q-1)/u) ≠ 1 := by
  have h := certPower (m := q) (a := 2) (n := ((q-1)/u)) (r := 1143168283676884612576) (by decide) (by decide +kernel)
  rw [show (2 : ZMod q) ^ ((q-1)/u) = 1143168283676884612576 by exact h]
  intro h
  have hh := (ZMod.natCast_eq_natCast_iff 1143168283676884612576 1 q).1 (by exact h)
  exact (by decide : ¬ Nat.ModEq q 1143168283676884612576 1) hh

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem p16201831 : Nat.Prime 16201831 := by norm_num
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem p6700417 : Nat.Prime 6700417 := by norm_num

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem u_prime : u.Prime := by
  apply lucas_primality u 3
  · exact u_fermat
  intro a ha hd
  rw [u_minus_one] at hd
  rcases ha.dvd_mul.mp hd with hd | hd
  swap
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha p16201831).mp hd
    subst a
    exact u_16201831
  rcases ha.dvd_mul.mp hd with hd | hd
  swap
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha (by norm_num : Nat.Prime 271)).mp hd
    subst a
    exact u_271
  rcases ha.dvd_mul.mp hd with hd | hd
  swap
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha (by norm_num : Nat.Prime 269)).mp hd
    subst a
    exact u_269
  rcases ha.dvd_mul.mp hd with hd | hd
  swap
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha (by norm_num : Nat.Prime 43)).mp hd
    subst a
    exact u_43
  have ha' := (Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp (ha.dvd_of_dvd_pow hd)
  subst a
  exact u_2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem q_prime : q.Prime := by
  apply lucas_primality q 2
  · exact q_fermat
  intro a ha hd
  rw [q_minus_one] at hd
  rcases ha.dvd_mul.mp hd with hd | hd
  swap
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha u_prime).mp hd
    subst a
    exact q_u
  rcases ha.dvd_mul.mp hd with hd | hd
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp hd
    subst a
    exact q_2
  · have ha' := (Nat.prime_dvd_prime_iff_eq ha p6700417).mp hd
    subst a
    exact q_6700417


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem supported {m a b : ℕ} (h : m ∣ 2^a * q^b) :
    ∃ k l : ℕ, m = 2^k * q^l := by
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  obtain ⟨l,_,rfl⟩ := (Nat.dvd_prime_pow q_prime).mp hw
  exact ⟨k,l,rfl⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem supported_qexp (a b : ℕ) : (2^a * q^b).factorization q = b := by
  have hq2 : q ≠ 2 := by decide
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ q_prime.ne_zero)]
  simp [Nat.factorization_pow, Nat.prime_two, q_prime, hq2]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem lift_prime_power
    (hlocal : ∀ p k a b : ℕ, p.Prime → 0 < k → sigma 1 (p^k) = 2^a * q^b → Even b)
    (n : ℕ) : ∀ a b : ℕ, sigma 1 n = 2^a * q^b → Even b := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro a b h
    have hp : 0 < 2^a * q^b := mul_pos (by positivity) (pow_pos q_prime.pos _)
    exfalso
    exact (Nat.ne_of_gt hp) (by simpa using h.symm)
  | one =>
    intro a b h
    simp at h
    have := congrArg (fun t : ℕ => t.factorization q) h
    simp [supported_qexp] at this
    simp [← this]
  | prime_pow p k hp hk =>
    exact fun a b h => hlocal p k a b hp hk h
  | coprime x y hx hy hcop ihx ihy =>
    intro a b heq
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at heq
    have hdx : sigma 1 x ∣ 2^a * q^b := heq ▸ dvd_mul_right _ _
    have hdy : sigma 1 y ∣ 2^a * q^b := heq ▸ dvd_mul_left _ _
    obtain ⟨a₁,b₁,h₁⟩ := supported hdx
    obtain ⟨a₂,b₂,h₂⟩ := supported hdy
    have h₃ : (2:ℕ)^(a₁+a₂)*q^(b₁+b₂) = 2^a*q^b := by
      rw [pow_add, pow_add]
      simpa [h₁,h₂,mul_mul_mul_comm] using heq
    have hb := congrArg (fun t : ℕ => t.factorization q) h₃
    simp only [supported_qexp] at hb
    rw [← hb]
    exact (ihx _ _ h₁).add (ihy _ _ h₂)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem refute_from_prime_power
    (hlocal : ∀ p k a b : ℕ, p.Prime → 0 < k → sigma 1 (p^k) = 2^a * q^b → Even b) :
    ¬ (∀ E : ℕ, 0 < E → Even E → (¬ ∃ k : ℕ, E = 2 ^ k) →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∃ m : ℕ, sigma 1 m = E ^ n) := by
  intro H
  have hn : ¬ ∃ k : ℕ, e = 2^k := by
    rintro ⟨k,hk⟩
    have hd : q ∣ 2^k := by simp [← hk,e]
    have hh := (Nat.prime_dvd_prime_iff_eq q_prime Nat.prime_two).mp (q_prime.dvd_of_dvd_pow hd)
    exact (by decide : q ≠ 2) hh
  obtain ⟨N,_,hN⟩ := H e (by decide) (by decide) hn
  obtain ⟨m,hm⟩ := hN (2*N+1) (by omega)
  have hm' : sigma 1 m = 2^(2*N+1)*q^(2*N+1) := by simpa [e,mul_pow] using hm
  obtain ⟨v,hv⟩ := lift_prime_power hlocal m _ _ hm'
  omega

open Finset

private def S {R : Type*} [Semiring R] (x : R) (n : ℕ) := ∑ i ∈ range n, x^i

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_add {R : Type*} [Semiring R] (x : R) (a b : ℕ) :
    S x (a+b) = S x a + x^a * S x b := by
  induction b with
  | zero => simp [S]
  | succ b ih =>
    rw [show a + (b+1) = (a+b)+1 by omega]
    simp only [S, sum_range_succ] at ih ⊢
    rw [ih, pow_add, mul_add]
    ac_rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_dvd_S (x a b : ℕ) (h : a ∣ b) : S x a ∣ S x b := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [Nat.mul_succ, S_add]
    exact dvd_add ih (dvd_mul_left _ _)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_gt_one {x n : ℕ} (hx : 1 < x) (hn : 1 < n) : 1 < S x n := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = 2+j := ⟨n-2, by omega⟩
  rw [S_add]
  have he : S x 2 = x+1 := geom_sum_two
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_toZ (x n : ℕ) : ((S x n : ℕ) : ℤ) = S (x:ℤ) n := by
  simp [S]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_toZMod (m x n : ℕ) : ((S x n : ℕ) : ZMod m) = S (x:ZMod m) n := by
  simp [S]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_one {R : Type*} [Semiring R] (n : ℕ) : S (1:R) n = n := by
  simp [S]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_neg_one {R : Type*} [Ring R] (n : ℕ) : S (-1:R) n = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    change S (-1:R) (n+1) = _
    rw [show n + 1 = 1+n by omega, S_add, ih]
    rw [show S (-1:R) 1 = 1 by simp [S]]
    have hp : Even (1+n) ↔ ¬Even n := by
      simp only [add_comm 1 n, Nat.even_add_one, Nat.not_even_iff_odd]
    by_cases h : Even n
    · have hn : ¬Even (1+n) := fun h' => hp.mp h' h
      simp [h,hn]
    · have hn := hp.mpr h
      simp [h,hn]

private def coverM : ℕ := 3*5*17*257*65537*641*6700417
private def coverD (r : ℕ) : ℕ :=
  if r%2=1 then 3
  else if r%4=2 then 5
  else if r%8=4 then 17
  else if r%16=8 then 257
  else if r%32=16 then 65537
  else if r%64=32 then 641
  else 6700417

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem cover_table (r : Fin 64) :
    1 < coverD r ∧ coverD r ≤ 6700417 ∧ coverD r ∣ coverM ∧
      (2^r.val*q) % coverD r = 1 := by
  revert r
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem pow2_period (a : ℕ) : (2:ℕ)^a ≡ 2^(a%64) [MOD coverM] := by
  have h : (2:ℕ)^64 ≡ 1 [MOD coverM] := by decide
  have ha : a = 64*(a/64)+a%64 := by omega
  conv_lhs => rw [ha, pow_add, pow_mul]
  simpa using (h.pow (a/64)).mul (Nat.ModEq.refl (2^(a%64)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_odd_period {b : ℕ} (hb : Odd b) : q^b ≡ q [MOD coverM] := by
  obtain ⟨j,rfl⟩ := hb
  have h : q^2 ≡ 1 [MOD coverM] := by decide
  rw [pow_add, pow_mul, pow_one]
  simpa using (h.pow j).mul (Nat.ModEq.refl q)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem cover_prime_exclusion (p a b : ℕ) (hp : p.Prime)
    (hb : Odd b) (heq : p+1 = 2^a*q^b) : False := by
  let r : Fin 64 := ⟨a%64, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hd1,hd2,hdM,hr⟩ := cover_table r
  have hc := ((pow2_period a).mul (q_odd_period hb)).of_dvd hdM
  have hc' : p+1 ≡ 1 [MOD coverD r] := by
    rw [heq]
    exact hc.trans (by change (2^(a%64)*q) % coverD r = 1 % coverD r; rw [hr, Nat.mod_eq_of_lt hd1])
  have hd : coverD r ∣ p := by
    have hh := Nat.ModEq.add_right_cancel' 1 (show p+1 ≡ 0+1 [MOD coverD r] by simpa using hc')
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hh)
  obtain h1 | h2 := (Nat.dvd_prime hp).mp hd
  · omega
  · have hbpos : 0 < b := Odd.pos hb
    have hqle : q ≤ q^b := by
      simpa using (Nat.pow_le_pow_right q_prime.pos (show 1 ≤ b by omega))
    have hm : q^b ≤ 2^a*q^b := by
      simpa using Nat.mul_le_mul_right (q^b) (show 1 ≤ (2:ℕ)^a by exact Nat.succ_le_of_lt (pow_pos (by decide) _))
    have hqbig : 6700418 < q := by decide
    omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem cast_eq_zero_of_dvd {m n : ℕ} (h : m ∣ n) : (n:ZMod m) = 0 :=
  (ZMod.natCast_eq_zero_iff n m).2 h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem exp_base_two {a b K : ℕ} (hK : 1 < K)
    (he : S (2:ℕ) K = 2^a*q^b) : Even b := by
  have ht : S (2:ℕ) K + 1 = 2^K := by
    simpa [S] using (geom_sum_mul_add (1:ℕ) K)
  have haz : a = 0 := by
    by_contra hz
    have h₁ : 2 ∣ 2^a*q^b := dvd_mul_of_dvd_left
      (by simpa using (pow_dvd_pow (2:ℕ) (show 1 ≤ a by omega))) _
    have h₂ : 2 ∣ (2:ℕ)^K :=
      by simpa using (pow_dvd_pow (2:ℕ) (show 1 ≤ K by omega))
    rw [← he] at h₁
    rw [← ht] at h₂
    exact (by decide : ¬ (2:ℕ) ∣ 1) ((Nat.dvd_add_iff_right h₁).2 h₂)
  rw [haz, pow_zero, one_mul] at he
  have hsum : q^b+1 = 2^K := by simpa [he] using ht
  by_contra hb
  have hb' : Odd b := Nat.not_even_iff_odd.mp hb
  have m3 : q^b ≡ 2 [MOD 3] := by
    obtain ⟨j,rfl⟩ := hb'
    rw [pow_add,pow_mul,pow_one]
    simpa using (((show q^2 ≡ 1 [MOD 3] by decide).pow j).mul (show q ≡ 2 [MOD 3] by decide))
  have h3 : 3 ∣ (2:ℕ)^K := by
    rw [← hsum]
    exact Nat.dvd_of_mod_eq_zero (by
      have h := m3.add_right 1
      exact h)
  exact (by decide : ¬ (3:ℕ) ∣ 2)
    ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h3)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_two_mod {p : ℕ} (hp : Odd p) (K : ℕ) : ((S p K : ℕ) : ZMod 2) = (K:ZMod 2) := by
  have hp' : (p:ZMod 2) = 1 :=
    (ZMod.natCast_eq_natCast_iff p 1 2).2 (by obtain ⟨k,h⟩ := hp; unfold Nat.ModEq; omega)
  rw [S_toZMod,hp',S_one]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_dvd_odd_factor {d a b : ℕ} (hd : d ∣ 2^a * q^b)
    (hodd : ¬ 2 ∣ d) (hgt : 1 < d) : q ∣ d := by
  obtain ⟨c,e,rfl⟩ := supported hd
  have hc : c = 0 := by
    by_contra hc
    apply hodd
    exact dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2:ℕ) (show 1 ≤ c by omega))) _
  have he : e ≠ 0 := by intro he; simp [hc,he] at hgt
  simp only [hc,pow_zero,one_mul]
  simpa using (pow_dvd_pow q (show 1 ≤ e by omega))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem q_odd : Odd q := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem p_square_plus_one {p a b K : ℕ} (hp : Odd p) (hp1 : 1 < p)
    (h4 : 4 ∣ K) (he : S p K = 2^a*q^b) : False := by
  have hS4 : S p 4 = (p^2+1)*(p+1) := by
    simp [S, Finset.sum_range_succ]
    ring
  have hD : p^2+1 ∣ 2^a*q^b := by
    rw [← he]
    exact (show p^2+1 ∣ S p 4 from hS4 ▸ dvd_mul_right _ _).trans (S_dvd_S p 4 K h4)
  obtain ⟨c,d,hd⟩ := supported hD
  have hmod : (p^2+1)%4=2 := by
    obtain ⟨s,hs⟩ := hp
    have hr : p%4 = 1 ∨ p%4=3 := by omega
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hr with hr | hr <;> rw [hr]
  have hc : c ≤ 1 := by
    by_contra hc
    have h₁ : (2:ℕ)^2 ∣ p^2+1 := hd ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have h₂ : (p^2+1)%4=0 := Nat.mod_eq_zero_of_dvd h₁
    omega
  have hdpos : d ≠ 0 := by
    intro hd0
    have hs : (2:ℕ)^c ≤ 2^1 := Nat.pow_le_pow_right (by decide) hc
    have hge : p ≤ p^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ 2 by decide)
    simp [hd0] at hd
    omega
  have hq : q ∣ p^2+1 := hd ▸ dvd_mul_of_dvd_right
    (by simpa using (pow_dvd_pow q (show 1 ≤ d by omega))) _
  letI : Fact q.Prime := ⟨q_prime⟩
  have hm := cast_eq_zero_of_dvd hq
  push_cast at hm
  have hh : (p:ZMod q)^2 = -1 := eq_neg_of_add_eq_zero_left hm
  have hnot : (p:ZMod q)^2 ≠ 1 := by
    rw [hh]
    intro heq
    have htwo : (2:ZMod q) = 0 := by linear_combination -heq
    exact (by decide : ¬ q ∣ 2) ((ZMod.natCast_eq_zero_iff 2 q).1 htwo)
  have hp0 : (p:ZMod q) ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hpow : (p:ZMod q)^4 = 1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, hh]
    norm_num
  have h4d := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨j,hj,horder⟩ := (Nat.dvd_prime_pow Nat.prime_two (m:=2)).1 h4d
  have hj2 : j = 2 := by
    by_contra hj'
    have hdiv : orderOf (p:ZMod q) ∣ 2 := by
      rw [horder]
      simpa using pow_dvd_pow (2:ℕ) (show j ≤ 1 by omega)
    exact hnot (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  have hq4 := ZMod.orderOf_dvd_card_sub_one hp0
  rw [horder,hj2] at hq4
  exact (by decide : ¬ 2^2 ∣ q-1) hq4

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem S_gt_index {p t : ℕ} (hp : 1 < p) (ht : 1 < t) : t < S p t := by
  calc
    t = ∑ _ ∈ range t, (1:ℕ) := by simp
    _ < S p t := sum_lt_sum
      (fun i _ => by exact Nat.succ_le_of_lt (pow_pos (by omega) i))
      ⟨1, Finset.mem_range.mpr ht, by simpa⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem odd_two_t {p a b t : ℕ} (hp : Odd p) (hp1 : 1 < p)
    (ht : Odd t) (ht1 : 1 < t) (he : S p (2*t) = 2^a*q^b) : False := by
  let P : ℤ := p
  let z := S (-P) t
  have hz : 1 < z := by
    have hmul : z * (P+1) = P^t + 1 := by
      have hs : z * (-P-1) = (-P)^t-1 := geom_sum_mul _ _
      rw [ht.neg_pow] at hs
      linear_combination -hs
    have hn : p < p^t := by
      simpa using Nat.pow_lt_pow_right hp1 ht1
    have hlt : P < P^t := by
      show (p:ℤ) < (p:ℤ)^t
      exact_mod_cast hn
    by_contra! hz
    have hle := mul_le_mul_of_nonneg_right hz (show 0 ≤ P+1 by dsimp [P]; omega)
    rw [hmul,one_mul] at hle
    omega
  have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have heqZ : ((S p (2*t) : ℕ) : ℤ) = ((S p t : ℕ) : ℤ)*(P+1)*z := by
    rw [S_toZ,S_toZ]
    change S P (2*t) = S P t * (P+1) * z
    apply mul_right_cancel₀ (show P-1 ≠ 0 by dsimp [P]; omega)
    have h1 : S P (2*t)*(P-1) = P^(2*t)-1 := geom_sum_mul _ _
    have h2 : S P t*(P-1) = P^t-1 := geom_sum_mul _ _
    have h3 : z*(-P-1) = (-P)^t-1 := geom_sum_mul _ _
    rw [ht.neg_pow] at h3
    rw [h1]
    rw [show (2:ℕ)*t = t+t by omega,pow_add]
    linear_combination (P^t-1)*h3 - h2*((P+1)*z)
  have heqN : S p (2*t) = S p t*(p+1)*z.toNat := by
    exact_mod_cast (show ((S p (2*t) : ℕ) : ℤ) = ((S p t : ℕ) : ℤ)*((p:ℤ)+1)*(z.toNat:ℤ) by
      simpa [P,hzcast] using heqZ)
  have hd₁ : S p t ∣ 2^a*q^b := by
    rw [← he,heqN]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hd₂ : z.toNat ∣ 2^a*q^b := by
    rw [← he,heqN]
    exact dvd_mul_left _ _
  have h1 : ((S p t : ℕ) : ZMod 2) = 1 := by
    rw [S_two_mod hp]
    exact (ZMod.natCast_eq_natCast_iff t 1 2).2
      (by obtain ⟨_,h⟩ := ht; unfold Nat.ModEq; omega)
  have h2 : (z.toNat : ZMod 2) = 1 := by
    have h' := congrArg (fun x:ℤ => (x:ZMod 2)) hzcast
    have hp' : (P:ZMod 2) = 1 := by
      simp only [P,Int.cast_natCast]
      exact (ZMod.natCast_eq_natCast_iff p 1 2).2
        (by obtain ⟨_,h⟩ := hp; unfold Nat.ModEq; omega)
    change ((z.toNat : ℤ) : ZMod 2) = (z : ZMod 2) at h'
    push_cast at h'
    rw [h']
    rw [show (z:ZMod 2) = S (-(P:ZMod 2)) t by simp [z,S]]
    change S (-(P:ZMod 2)) t = 1
    rw [hp', S_neg_one, if_neg (Nat.not_even_iff_odd.mpr ht)]
  have hq₁ := q_dvd_odd_factor hd₁ (fun h => by
    have hh := cast_eq_zero_of_dvd h
    rw [h1] at hh
    exact one_ne_zero hh) (S_gt_one hp1 ht1)
  have hq₂ := q_dvd_odd_factor hd₂ (fun h => by
    have hh := cast_eq_zero_of_dvd h
    rw [h2] at hh
    exact one_ne_zero hh)
    (by omega : 1 < z.toNat)
  have hh₁ := congrArg (fun x : ℤ => (x:ZMod q)) (show S P t * (P-1) = P^t-1 from geom_sum_mul _ _)
  have hh₂ := congrArg (fun x : ℤ => (x:ZMod q)) (show z*(-P-1) = (-P)^t-1 from geom_sum_mul _ _)
  push_cast at hh₁ hh₂
  have hcast1 : S (P:ZMod q) t = 0 := by
    have hh := cast_eq_zero_of_dvd hq₁
    simpa only [S_toZMod,P,Int.cast_natCast] using hh
  have hcast2 : (z:ZMod q) = 0 := by
    have hr := congrArg (fun v:ℤ => (v:ZMod q)) hzcast
    push_cast at hr
    rw [← hr]
    exact cast_eq_zero_of_dvd hq₂
  simp only [S, Int.cast_sum, Int.cast_pow] at hh₁
  change S (P:ZMod q) t * ((P:ZMod q)-1) = (P:ZMod q)^t-1 at hh₁
  rw [hcast1,zero_mul] at hh₁
  rw [hcast2,zero_mul,ht.neg_pow] at hh₂
  have hh : (2:ZMod q) = 0 := by linear_combination hh₁ + hh₂
  exact (by decide : ¬ q ∣ 2) (by exact (ZMod.natCast_eq_zero_iff 2 q).1 hh)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem prime_div_q_minus_one {l : ℕ} (hl : l.Prime) (hodd : Odd l)
    (hd : l ∣ q-1) : l % 4 = 1 := by
  rw [q_minus_one] at hd
  rcases hl.dvd_mul.mp hd with h | h
  · rcases hl.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl) Nat.prime_two |>.1 h
      exact False.elim ((by decide : ¬ Odd (2:ℕ)) hodd)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl p6700417).1 h
      decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl u_prime).1 h
    decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem mod4_one_of_factors (K : ℕ) (hK : K ≠ 0)
    (hf : ∀ l, l.Prime → l ∣ K → l % 4 = 1) : K % 4 = 1 := by
  induction K using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p hp => exact hf p hp (dvd_refl _)
  | mul a b iha ihb =>
    rw [Nat.mul_mod, iha (by aesop) (fun l hl hd => hf l hl (dvd_mul_of_dvd_left hd _)),
      ihb (by aesop) (fun l hl hd => hf l hl (dvd_mul_of_dvd_right hd _))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem cannot_S_at_one {p : ℕ} (hp : 1 < p) (hP : (p:ZMod q) = 1)
    {v : ℕ} (he : S p q = q^v) : False := by
  have hne : (2:ℕ) ≤ v := by
    have hg := S_gt_index hp q_prime.one_lt
    rw [he] at hg
    by_contra h
    have h' : v ≤ 1 := by omega
    have hd := Nat.pow_le_pow_right q_prime.pos h'
    simp at hd
    omega
  have hdiv1 : q ∣ p-1 := by
    have hmod := (ZMod.natCast_eq_natCast_iff p 1 q).1 hP
    have hmod' : (p-1)+1 ≡ 0+1 [MOD q] := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hmod
    have hab := Nat.ModEq.add_right_cancel' 1 hmod'
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hab)
  obtain ⟨j,hj⟩ := hdiv1
  have hrep : (p:ℤ) = 1+(q:ℤ)*j := by exact_mod_cast (show p = 1+q*j by omega)
  have h := odd_sq_dvd_geom_sum₂_sub (1:ℤ) (j:ℤ) q_odd
  simp only [← hrep, one_pow, mul_one] at h
  change (q:ℤ)^2 ∣ S (p:ℤ) q - (q:ℤ) at h
  have hh : q^2 ∣ S p q := he ▸ pow_dvd_pow _ hne
  have hh' : (q:ℤ)^2 ∣ ((S p q : ℕ) : ℤ) := by exact_mod_cast hh
  rw [← S_toZ] at h
  have hd : (q:ℤ)^2 ∣ (q:ℤ) := by
    have ht := dvd_sub hh' h
    rwa [sub_sub_self] at ht
  have hdn : q^2 ∣ q := by exact_mod_cast hd
  have hle := Nat.le_of_dvd q_prime.pos hdn
  have hh : q < q^2 := by
    simpa using Nat.pow_lt_pow_right q_prime.one_lt (show 1 < 2 by decide)
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem odd_K_case {p a b K : ℕ} (hp : Odd p) (hp1 : 1 < p)
    (hK : Odd K) (he : S p K = 2^a*q^b) : Even b := by
  letI : Fact q.Prime := ⟨q_prime⟩
  have hK4 : K % 4 = 1 := mod4_one_of_factors K (Odd.pos hK).ne' (by
    intro l hl hd
    have hlo : Odd l := Nat.not_even_iff_odd.mp (fun hn =>
      (Nat.not_even_iff_odd.mpr hK) ((even_iff_two_dvd).2 (dvd_trans ((even_iff_two_dvd).1 hn) hd)))
    have hh₁ : S p l ∣ 2^a*q^b := he ▸ S_dvd_S p l K hd
    have hl2 : ¬ 2 ∣ S p l := by
      intro heven
      have hh := cast_eq_zero_of_dvd heven
      rw [S_two_mod hp] at hh
      exact (Nat.not_even_iff_odd.mpr hlo) ((even_iff_two_dvd).2
        ((ZMod.natCast_eq_zero_iff l 2).1 hh))
    have hq := q_dvd_odd_factor hh₁ hl2 (S_gt_one hp1 hl.one_lt)
    have hz := cast_eq_zero_of_dvd hq
    rw [S_toZMod] at hz
    by_cases hp1q : (p:ZMod q) = 1
    · rw [hp1q,S_one] at hz
      obtain rfl := (Nat.prime_dvd_prime_iff_eq q_prime hl).1
        ((ZMod.natCast_eq_zero_iff l q).1 hz)
      obtain ⟨u,v,hv⟩ := supported hh₁
      have hu : u = 0 := by
        by_contra h
        exact hl2 (hv ▸ dvd_mul_of_dvd_left (by
          simpa using pow_dvd_pow (2:ℕ) (show 1 ≤ u by omega)) _)
      exact False.elim (cannot_S_at_one hp1 hp1q (by simpa [hu] using hv))
    · have hmul : S (p:ZMod q) l * ((p:ZMod q)-1) = (p:ZMod q)^l-1 := geom_sum_mul _ _
      rw [hz,zero_mul] at hmul
      have hpowl : (p:ZMod q)^l=1 := by linear_combination -hmul
      have hzero : (p:ZMod q) ≠ 0 := by
        intro h
        simp [h,hl.ne_zero] at hpowl
      rcases (Nat.dvd_prime hl).1 (orderOf_dvd_of_pow_eq_one hpowl) with h | h
      · exact False.elim (hp1q (orderOf_eq_one_iff.mp h))
      · exact prime_div_q_minus_one hl hlo (h ▸ ZMod.orderOf_dvd_card_sub_one hzero))
  have hSa : a = 0 := by
    by_contra ha
    have hh : 2 ∣ S p K := he ▸ dvd_mul_of_dvd_left
      (by simpa using pow_dvd_pow (2:ℕ) (show 1 ≤ a by omega)) _
    have hh := cast_eq_zero_of_dvd hh
    rw [S_two_mod hp] at hh
    exact (Nat.not_even_iff_odd.mpr hK) ((even_iff_two_dvd).2
      ((ZMod.natCast_eq_zero_iff K 2).1 hh))
  rw [hSa,pow_zero,one_mul] at he
  have hS4 : ((S p K : ℕ) : ZMod 4) = 1 := by
    rw [S_toZMod]
    obtain hp4 | hp4 : p%4 = 1 ∨ p%4=3 := by obtain ⟨_,h⟩ := hp; omega
    · rw [show (p:ZMod 4) = 1 from (ZMod.natCast_eq_natCast_iff p 1 4).2 hp4, S_one]
      exact (ZMod.natCast_eq_natCast_iff K 1 4).2 hK4
    · rw [show (p:ZMod 4) = -1 from (ZMod.natCast_eq_natCast_iff p 3 4).2 hp4 |>.trans (by decide)]
      rw [S_neg_one, if_neg (Nat.not_even_iff_odd.mpr hK)]
  by_contra hb
  have hS4' := congrArg (fun n:ℕ => (n:ZMod 4)) he
  change ((S p K : ℕ) : ZMod 4) = ((q^b : ℕ) : ZMod 4) at hS4'
  rw [hS4, Nat.cast_pow] at hS4'
  obtain ⟨j,rfl⟩ := (Nat.not_even_iff_odd.mp hb)
  rw [pow_add,pow_mul,pow_one,show (q:ZMod 4) = -1 by decide] at hS4'
  norm_num at hS4'
  exact (by decide : (1:ZMod 4) ≠ -1) hS4'

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem local_sigma (p k a b : ℕ) (hp : p.Prime) (hk : 0 < k)
    (he : sigma 1 (p^k) = 2^a*q^b) : Even b := by
  have hS : S p (k+1) = 2^a*q^b := by simpa [sigma_apply_prime_pow hp,S] using he
  by_cases hp2 : p = 2
  · subst p
    exact exp_base_two (by omega) hS
  have hodd : Odd p := hp.odd_of_ne_two hp2
  by_cases hK : Even (k+1)
  · obtain ⟨t,ht⟩ := hK
    have htK : k+1 = 2*t := by omega
    rw [htK] at hS
    by_cases ht1 : t=1
    · subst t
      by_contra hb
      exact cover_prime_exclusion p a b hp (Nat.not_even_iff_odd.mp hb)
        (by simpa [S] using hS)
    by_cases ht2 : Even t
    · obtain ⟨j,rfl⟩ := ht2
      exact False.elim (p_square_plus_one hodd hp.one_lt
        (show 4 ∣ 2*(j+j) from ⟨j,by omega⟩) hS)
    · exact False.elim (odd_two_t hodd hp.one_lt (Nat.not_even_iff_odd.mp ht2)
        (by omega) hS)
  · exact odd_K_case hodd hp.one_lt (Nat.not_even_iff_odd.mp hK) hS

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem refutation :
    ¬ (∀ E : ℕ, 0 < E → Even E → (¬ ∃ k : ℕ, E = 2 ^ k) →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∃ m : ℕ, sigma 1 m = E ^ n) :=
  refute_from_prime_power local_sigma

end SigmaGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a180460.main) := SigmaGap.refutation
