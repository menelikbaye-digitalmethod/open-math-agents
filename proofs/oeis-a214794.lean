import OMAStatements.S_oeis_a214794

namespace A214794Proof

open scoped QuadraticAlgebra

abbrev Q (R : Type*) [CommSemiring R] := QuadraticAlgebra R (1 : R) (1 : R)

/- Powers of ω, where ω² = 1 + ω, give consecutive Fibonacci numbers. -/
lemma omega_fib (R : Type*) [CommSemiring R] (n : ℕ) :
    ((ω : Q R) ^ (n+1)).re = Nat.fib n ∧
    ((ω : Q R) ^ (n+1)).im = Nat.fib (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    change _ = _ ∧ _ = (Nat.fib (n+2) : R)
    rw [Nat.fib_add_two]
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ih.1, ih.2]

lemma omega_im_fib (R : Type*) [CommSemiring R] (j : ℕ) :
    ((ω : Q R)^j).im = Nat.fib j := by
  cases j with
  | zero => simp
  | succ j => exact (omega_fib R j).2

lemma omega_frobenius (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hp5 : p ≠ 5) :
    (ω : Q (ZMod p)) ^ p = ω ∨ (ω : Q (ZMod p)) ^ p = 1 - ω := by
  let A := Q (ZMod p)
  let _ : CharP A p := charP_of_injective_algebraMap (R := ZMod p) QuadraticAlgebra.algebraMap_injective p
  let w : A := ω
  let Δ : A := 2*w-1
  have hw : w * w = 1 + w := by
    simpa [w] using (QuadraticAlgebra.omega_mul_omega_eq_add (R := ZMod p) (a := 1) (b := 1))
  have hΔ : Δ^2 = 5 := by
    dsimp [Δ]
    linear_combination 4 * hw
  have hOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hOdd
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 5)).mp this)
  have hsgn : (5 : ZMod p)^k = 1 ∨ (5 : ZMod p)^k = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [← pow_mul, show k*2=p-1 by omega]
    simp [ZMod.pow_card_sub_one_eq_one h5]
  have hd : Δ^p = (5 : A)^k * Δ := by
    calc
      Δ ^ p = Δ ^ (2*k+1) := congrArg (fun i : ℕ => Δ^i) hk
      _ = _ := by rw [pow_succ,pow_mul,hΔ]
  have hf : Δ^p = 2 * w^p-1 := by
    dsimp [Δ]
    rw [sub_pow_char, mul_pow, one_pow]
    have htwo : (2:A)^p = 2 := by
      simpa only [map_pow, map_neg, map_one, map_ofNat] using congrArg (algebraMap (ZMod p) A) (ZMod.pow_card (2 : ZMod p))
    rw [htwo]
  have hu : IsUnit (2:A) := by
    have h : (2 : ZMod p) ≠ 0 := by
      intro h
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      omega
    simpa only [map_ofNat] using h.isUnit.map (algebraMap (ZMod p) A)
  change w^p=w ∨ w^p=1-w
  rcases hsgn with h|h
  · left
    have hh : (5:A)^k = 1 := by simpa only [map_pow, map_neg, map_one, map_ofNat] using congrArg (algebraMap (ZMod p) A) h
    apply hu.mul_left_cancel
    dsimp [Δ] at hd
    rw [hh,one_mul] at hd
    dsimp [Δ] at hf
    linear_combination hd - hf
  · right
    have hh : (5:A)^k = -1 := by simpa only [map_pow, map_neg, map_one, map_ofNat] using congrArg (algebraMap (ZMod p) A) h
    apply hu.mul_left_cancel
    dsimp [Δ] at hd
    rw [hh,neg_one_mul] at hd
    dsimp [Δ] at hf
    linear_combination hd - hf

lemma omega_prime_period (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hp5 : p ≠ 5) :
    (ω : Q (ZMod p)) ^ (p-1) = 1 ∨ (ω : Q (ZMod p)) ^ (p+1) = -1 := by
  let w : Q (ZMod p) := ω
  have hw : w * w = 1 + w := by
    simpa [w] using (QuadraticAlgebra.omega_mul_omega_eq_add (R := ZMod p) (a := 1) (b := 1))
  have hi : w * (w-1) = 1 := by linear_combination hw
  rcases omega_frobenius p hp2 hp5 with h|h
  · left
    change w^(p-1)=1
    calc
      w^(p-1) = w^(p-1)*(w*(w-1)) := by rw [hi,mul_one]
      _ = w^((p-1)+1)*(w-1) := by rw [pow_succ,mul_assoc]
      _ = 1 := by rw [show p-1+1=p by omega]; rw [show w^p=w from h,hi]
  · right
    change w^(p+1)=-1
    rw [pow_succ,show w^p=1-w from h]
    linear_combination -hw

lemma omega_frobenius_iter (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hp5 : p ≠ 5)
    (b : ℕ) :
    (ω : Q (ZMod p)) ^ (p^b) = ω ∨ (ω : Q (ZMod p)) ^ (p^b) = 1 - ω := by
  let _ : CharP (Q (ZMod p)) p :=
    charP_of_injective_algebraMap (R := ZMod p) QuadraticAlgebra.algebraMap_injective p
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ p b, pow_mul]
    rcases ih with h|h
    · rw [h];exact omega_frobenius p hp2 hp5
    · rw [h, sub_pow_char, one_pow]
      rcases omega_frobenius p hp2 hp5 with h|h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, sub_sub_cancel])

lemma lift_pow {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (x : R) (h : (p : R) ∣ x - 1) (a : ℕ) :
    (p : R)^(a+1) ∣ x^(p^a) - 1 := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    let y := x^(p^a) - 1
    have hy : (p : R)^(a+1) ∣ y := ih
    have hd₁ : (p : R)^(a+2) ∣ y^p := by
      apply Dvd.dvd.trans _ (pow_dvd_pow_of_dvd hy p)
      rw [← pow_mul]
      apply pow_dvd_pow
      have h2 := hp.two_le
      nlinarith
    have hd₂ : (p : R)^(a+2) ∣ p*y := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hy
    have hh := hp.dvd_add_pow_sub_pow_of_dvd (x := y) (y := (1:R)) hd₁ hd₂
    simpa only [y, sub_add_cancel, one_pow, ← pow_mul, ← pow_succ] using hh

end A214794Proof

namespace A214794Proof.Trace

def lucas (m : ℤ) := Int.fib (m - 1) + Int.fib (m + 1)

lemma lucas_sq (m : ℤ) :
    lucas m ^ 2 = 5 * Int.fib m ^ 2 + 4 * (-1) ^ m.natAbs := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq m
  have hr : Int.fib (m+1) = Int.fib (m-1) + Int.fib m := by
    simpa only [show m-1+2 = m+1 by omega, sub_add_cancel] using Int.fib_add_two (m-1)
  unfold lucas
  rw [hr] at h ⊢
  linear_combination 4*h

lemma prime_power_trace_choice {p L : ℤ} (hp : Prime p) (h58 : ¬ p ∣ 58)
    (b : ℕ) (h : p^b ∣ L^2 - 29^2) :
    p^b ∣ L-29 ∨ p^b ∣ L+29 := by
  rw [show L^2-29^2=(L-29)*(L+29) by ring] at h
  by_cases hm : p ∣ L-29
  · left
    have hn : ¬ p ∣ L+29 := by
      intro hplus
      apply h58
      rw [show (58 : ℤ) = (L+29) - (L-29) by ring]
      exact dvd_sub hplus hm
    exact ((hp.irreducible.coprime_iff_not_dvd.mpr hn).pow_left).dvd_of_dvd_mul_right h
  · right
    exact ((hp.irreducible.coprime_iff_not_dvd.mpr hm).pow_left).dvd_of_dvd_mul_left h

/-- A Fibonacci endpoint hit at an odd index fixes the trace up to a sign. -/
lemma endpoint_trace_choice {p : ℤ} (hp : Prime p) (h58 : ¬ p ∣ 58)
    (b : ℕ) {m : ℤ} (hodd : Odd m.natAbs) (hit : p^b ∣ Int.fib m + 13) :
    p^b ∣ lucas m - 29 ∨ p^b ∣ lucas m + 29 := by
  apply prime_power_trace_choice hp h58
  rw [lucas_sq, hodd.neg_one_pow]
  rw [show 5 * Int.fib m ^ 2 + 4 * (-1) - 29 ^ 2 = (Int.fib m + 13) * (5 * (Int.fib m - 13)) by ring]
  exact dvd_mul_of_dvd_left hit _

lemma gcd_period {M : Type*} [Monoid M] {x : M} {a b : ℕ}
    (ha : x^a = 1) (hb : x^b = 1) : x ^ a.gcd b = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr ha) (orderOf_dvd_iff_pow_eq_one.mpr hb))

lemma earlier_index_of_short_period {n : ℕ} {m d : ℤ} (hm : Odd m)
    (hd : 0 < d) (hbound : d < 2*m) (hne : d ≠ m)
    (hper : ∀ i : ℤ, (Int.fib (i+d) : ZMod n) = (Int.fib i : ZMod n)) :
    ∃ j : ℤ, 0 < j ∧ j < m ∧ (Int.fib j : ZMod n) = (Int.fib m : ZMod n) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨m-d, by omega, by omega, ?_⟩
    simpa only [sub_add_cancel] using (hper (m-d)).symm
  · refine ⟨d-m, by omega, by omega, ?_⟩
    have hn : ¬ Even m := by
      obtain ⟨k,hk⟩ := hm
      rintro ⟨v,hv⟩
      omega
    have hx : Int.fib (-m) = Int.fib m := by simp [Int.fib_neg, hn]
    simpa only [show -m+d = d-m by omega, hx] using hper (-m)

end A214794Proof.Trace

namespace A214794Proof.Finite

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma residual_cases :
    (Nat.fib (4 * 7^2 - 6) + 13) % 49 = 40 ∧
    (Nat.fib (4 * 7^3 - 6) + 13) % 49 = 35 ∧
    (Nat.fib (20 * 7^2 - 6) + 13) % 49 = 40 ∧
    (Nat.fib (20 * 7^3 - 6) + 13) % 49 = 35 ∧
    (Nat.fib (20 * 13^2 - 6) + 13) % 169 = 117 ∧
    (Nat.fib (20 * 13^3 - 6) + 13) % 169 = 144 ∧
    (Nat.fib (20 * 17^2 - 6) + 13) % 289 = 135 ∧
    (Nat.fib (20 * 17^3 - 6) + 13) % 289 = 102 := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma terminal_exceptions :
    (Nat.fib 134 + 13) % 140 = 70 ∧
    (Nat.fib 254 + 13) % 260 = 170 ∧
    340 ∣ Nat.fib 154 + 13 ∧ 340 ∣ Nat.fib 334 + 13 := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma first_at_28 :
    IsLeast {j : ℕ | 2 ≤ j ∧ 28 ∣ Nat.fib (j - 1) + 13} 23 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [Nat.fib_eq_fastFib]
    decide +kernel
  · intro j hj
    change 2 ≤ j ∧ 28 ∣ Nat.fib (j - 1) + 13 at hj
    by_contra h
    have hfin : ∀ i : Fin 23, 2 ≤ i.val → ¬ 28 ∣ Nat.fib (i.val - 1) + 13 := by
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    exact hfin ⟨j, by omega⟩ hj.1 hj.2

end A214794Proof.Finite

namespace A214794Proof
open scoped QuadraticAlgebra

lemma exclude_earlier {n j : ℕ} (h : OMA.S_oeis_a214794.IsA214793 n (n-5))
    (hj : 0<j) (hm : j<n-6) (hd : n ∣ Nat.fib j+13) : False := by
  have hh : n-5 ≤ j+1 := h.2 (show 2 ≤ j+1 ∧ n ∣ Nat.fib (j+1-1)+13 from ⟨by omega, by simpa using hd⟩)
  omega

lemma endpoint {n : ℕ} (hn : 7 ≤ n) (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) :
    n ∣ Nat.fib (n-6)+13 := by
  simpa only [show n-5-1 = n-6 by omega] using h.1.2

/- Lift periods from p to prime powers, and combine periods for coprime moduli. -/

def reduceQ (n : ℕ) : Q ℤ →+* Q (ZMod n) where
  toFun x := ⟨x.re, x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

lemma reduceQ_omega (n : ℕ) : reduceQ n ω = ω := by ext <;> simp [reduceQ]

lemma reduceQ_eq_zero (n : ℕ) (x : Q ℤ) :
    reduceQ n x = 0 ↔ (n : Q ℤ) ∣ x := by
  constructor
  · intro h
    have hr : (x.re : ZMod n) = 0 := congrArg QuadraticAlgebra.re h
    have hi : (x.im : ZMod n) = 0 := congrArg QuadraticAlgebra.im h
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    exact ⟨⟨r,i⟩, by ext <;> simp [hr, hi]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, map_natCast]
    have hh : (n : Q (ZMod n)) = 0 := by ext <;> simp
    rw [hh, zero_mul]

lemma period_iff (n k : ℕ) :
    (ω : Q (ZMod n))^k = 1 ↔ (n : Q ℤ) ∣ (ω : Q ℤ)^k - 1 := by
  rw [← reduceQ_eq_zero, map_sub, map_pow, reduceQ_omega, map_one, sub_eq_zero]

lemma lift_period {p k : ℕ} (hp : p.Prime) (hk : (ω : Q (ZMod p))^k=1) (a : ℕ) :
    (ω : Q (ZMod (p^(a+1))))^(k*p^a)=1 := by
  apply (period_iff ..).2
  rw [Nat.cast_pow, pow_mul]
  exact lift_pow p hp _ ((period_iff ..).1 hk) a

lemma period_mul_mod {a b d : ℕ} (hab : a.Coprime b)
    (ha : (ω : Q (ZMod a))^d = 1) (hb : (ω : Q (ZMod b))^d = 1) :
    (ω : Q (ZMod (a*b)))^d = 1 := by
  rw [period_iff, Nat.cast_mul]
  apply IsCoprime.mul_dvd
  · exact (hab.isCoprime.map (Int.castRingHom (Q ℤ)))
  · exact (period_iff ..).1 ha
  · exact (period_iff ..).1 hb

abbrev Per (n d : ℕ) := (ω : Q (ZMod n))^d = 1

lemma fib_im (n k : ℕ) : ((ω : Q (ZMod n))^k).im = Nat.fib k := by
  exact omega_im_fib _ k

lemma per_multiple {n a b : ℕ} (h : Per n a) (hd : a ∣ b) : Per n b := by
  obtain ⟨k,rfl⟩ := hd
  unfold Per at *
  rw [pow_mul, h, one_pow]

lemma per_fib_reduce {n d : ℕ} (h : Per n d) (k : ℕ) :
    (Nat.fib (k%d) : ZMod n) = Nat.fib k := by
  rw [← fib_im, ← fib_im]
  apply congrArg QuadraticAlgebra.im
  calc
    (ω : Q (ZMod n))^(k%d) = ω^(k%d) * (ω^d)^(k/d) := by rw [show (ω : Q (ZMod n))^d=1 from h, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma per_int_fib {n d : ℕ} (h : Per n d) (k : ℤ) :
    (Int.fib (k + d) : ZMod n) = Int.fib k := by
  have hz : (Nat.fib d : ZMod n) = 0 := by
    rw [← fib_im, show (ω : Q (ZMod n))^d = 1 from h]
    rfl
  have ho : (Nat.fib (d+1) : ZMod n) = 1 := by
    rw [← fib_im, pow_succ, show (ω : Q (ZMod n))^d = 1 from h, one_mul]
    rfl
  rw [Int.fib_add, show (d : ℤ)+1 = ((d+1 : ℕ) : ℤ) by omega]
  simp only [Int.fib_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, hz, ho, mul_zero, mul_one, zero_add]

lemma transfer_hit {n i j : ℕ} (h : (Nat.fib i : ZMod n) = Nat.fib j)
    (hd : n ∣ Nat.fib j + 13) : n ∣ Nat.fib i + 13 := by
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rwa [h]

lemma short_period {n d : ℕ} (hn : 7 ≤ n) (h : OMA.S_oeis_a214794.IsA214793 n (n-5))
    (hd : 0 < d) (hlt : d < n-6) (hper : Per n d) : False := by
  apply exclude_earlier h (j := n-6-d) (by omega) (by omega)
  apply transfer_hit _ (endpoint hn h)
  rw [← fib_im, ← fib_im]
  apply congrArg QuadraticAlgebra.im
  calc
    (ω : Q (ZMod n))^(n-6-d) = ω^(n-6-d)*ω^d := by rw [show (ω : Q (ZMod n))^d=1 from hper, mul_one]
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

lemma odd_reflect {n d : ℕ} (hn : 13 < n) (ho : Odd n)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5))
    (hd : 0 < d) (hlt : d < 2*(n-6)) (hp : Per n d) : False := by
  have hend := endpoint (by omega) h
  have hne : d ≠ n-6 := by
    intro he
    subst d
    have hz : (Nat.fib (n-6) : ZMod n) = 0 := by
      rw [← fib_im, show (ω : Q (ZMod n))^(n-6)=1 from hp]
      rfl
    rw [← ZMod.natCast_eq_zero_iff] at hend
    push_cast at hend
    rw [hz,zero_add] at hend
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) ((ZMod.natCast_eq_zero_iff 13 n).mp (by simpa using hend))
  have hmo : Odd ((n-6 : ℕ) : ℤ) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨(k : ℤ)-3, by omega⟩
  obtain ⟨j,hj,hjm,heq⟩ := Trace.earlier_index_of_short_period hmo
    (d := (d : ℤ)) (by omega) (by omega) (by omega) (per_int_fib hp)
  have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
  apply exclude_earlier h (j := j.toNat) (by omega) (by omega)
  apply transfer_hit _ hend
  rw [← hcast] at heq
  simpa only [Int.fib_natCast, Int.cast_natCast] using heq

/- For a regular factor q = p^(a+1), use a period 4t with 2t ≤ p^a(p+1). -/

structure Factor where
  p : ℕ
  a : ℕ
  t : ℕ
  prime : p.Prime
  tpos : 0 < t
  bound : 2*t ≤ p^a*(p+1)
  per : Per (p^(a+1)) (4*t)
  modThree : ¬ 3 ∣ p^(a+1) → ¬ 3 ∣ 2*t → 2*t ≡ 2*p^(a+1) [MOD 3]

def Factor.q (f : Factor) := f.p^(f.a+1)

lemma regular_factor (p a : ℕ) (hp : p.Prime) (hp2 : 2<p) (hp5 : p≠5) :
    ∃ f : Factor, f.p=p ∧ f.a=a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv,hper⟩ : ∃ v, (v=p-1 ∨ v=p+1) ∧ Per p (v*2) := by
    rcases omega_prime_period p hp2 hp5 with h | h
    · exact ⟨_, Or.inl rfl, by unfold Per; rw [pow_mul,h,one_pow]⟩
    · exact ⟨_, Or.inr rfl, by unfold Per; rw [pow_mul,h]; norm_num⟩
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have hv2 : v/2*2=v := by rcases hv with hv | hv <;> omega
  have hvpos : 0 < v/2 := by rcases hv with hv | hv <;> omega
  let t := p^a*(v/2)
  have ht : 2*t = p^a*v := by
    dsimp [t]
    calc
      2*(p^a*(v/2)) = p^a*(v/2*2) := by ring
      _ = _ := by rw [hv2]
  refine ⟨⟨p,a,t,hp,Nat.mul_pos (pow_pos hp.pos _) hvpos,?_,?_,?_⟩,rfl,rfl⟩
  · rw [ht]
    exact Nat.mul_le_mul_left _ (by rcases hv with hv | hv <;> omega)
  · have hd := lift_period hp hper a
    have he : 4*t = v*2*p^a := by calc
      4*t = (2*t)*2 := by ring
      _ = _ := by rw [ht]; ring
    rwa [he]
  · rw [ht, pow_succ]
    intro hq hu
    have hp3 : ¬3∣p := fun h => hq (dvd_mul_of_dvd_right h _)
    have hv3 : ¬3∣v := fun h => hu (dvd_mul_of_dvd_right h _)
    have hc : v ≡ 2*p [MOD 3] := by
      unfold Nat.ModEq
      rw [Nat.mul_mod 2 p 3]
      have hr : p%3 = 1 ∨ p%3 = 2 := by omega
      rcases hr with hr|hr <;> rw [hr] <;> rcases hv with hv|hv <;> omega
    simpa [mul_left_comm, mul_assoc] using hc.mul_left (p^a)

def facValue : List Factor → ℕ
  | [] => 1
  | f::l => f.q * facValue l

def facHalf : List Factor → ℕ
  | [] => 1
  | f::l => f.t * facHalf l

lemma regular_decomp (s : ℕ) (hs : 3 ≤ s) (M : ℕ) (hM : 0<M)
    (reg : ∀ p, p.Prime → p∣M → s≤p ∧ p≠5) :
    ∃ l, facValue l=M ∧ Per M (4*facHalf l) ∧ ∀ f∈l, s≤f.p := by
  induction M using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    exact ⟨[],rfl,by unfold Per; exact Subsingleton.elim _ _,by simp⟩
  | prime_pow_mul m p b hp hcop hb ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hd : p ∣ p^(a+1)*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨hsp,hp5⟩ := reg p hp hd
    obtain ⟨f,hfp,hfa⟩ := regular_factor p a hp (by omega) hp5
    have hfq : f.q = p^(a+1) := by simp [Factor.q,hfp,hfa]
    obtain ⟨l,hl,hlper,hls⟩ := ih (Nat.pos_of_mul_pos_left hM)
      (fun q hq hqm => reg q hq (hqm.trans (dvd_mul_left _ _)))
    refine ⟨f::l,by simp [facValue,hfq,hl],?_,by simpa [hfp] using And.intro hsp hls⟩
    apply period_mul_mod ((hp.coprime_iff_not_dvd.mpr hcop).pow_left _)
    · apply per_multiple (by simpa [Factor.q,hfp,hfa] using f.per : Per (p^(a+1)) (4*f.t))
      exact ⟨facHalf l,by simp [facHalf, mul_assoc]⟩
    · apply per_multiple hlper
      exact ⟨f.t,by simp [facHalf]; ring⟩

lemma factor_ratio (f : Factor) (s : ℕ) (hs : s≤f.p) :
    s*(2*f.t) ≤ (s+1)*f.q := by
  calc
    s*(2*f.t) ≤ s*(f.p^f.a*(f.p+1)) := Nat.mul_le_mul_left s f.bound
    _ = f.p^f.a*(s*f.p+s) := by ring
    _ ≤ f.p^f.a*(s*f.p+f.p) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by simp [Factor.q, pow_succ]; ring

lemma facHalf_pos (l : List Factor) : 0 < facHalf l := by
  induction l with
  | nil => decide
  | cons f l ih => exact Nat.mul_pos f.tpos ih

lemma facHalf_le (l : List Factor) : facHalf l ≤ facValue l := by
  induction l with
  | nil => decide
  | cons f l ih =>
    have hf := factor_ratio f 1 (by have := f.prime.two_le; omega)
    exact Nat.mul_le_mul (by omega : f.t ≤ f.q) ih

/- The trace at an odd endpoint supplies a second period modulo each odd prime power. -/

lemma odd_unit_omega (R : Type*) [CommRing R] : IsUnit (ω : Q R) := by
  refine isUnit_iff_exists_inv.mpr ⟨ω-1, ?_⟩
  have hw : (ω : Q R) * ω = 1 + ω := by
    simpa using (QuadraticAlgebra.omega_mul_omega_eq_add (R := R) (a := 1) (b := 1))
  linear_combination hw

lemma odd_lucas_re {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    (Trace.lucas (m : ℤ) : R) = 2*((ω : Q R)^m).re + ((ω : Q R)^m).im := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hf := omega_fib R k
  rw [hf.1, hf.2]
  have he : Trace.lucas (k.succ : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k+2) : ℤ) := by
    unfold Trace.lucas
    congr 1
    · change Int.fib _ = Int.fib (k : ℤ)
      congr 1
      omega
  rw [he, Nat.fib_add_two]
  push_cast
  ring

lemma odd_trace_period {p b m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h29 : p ≠ 29)
    (hm : Odd m) (hm7 : 7 ≤ m) (hit : p^b ∣ Nat.fib m + 13) :
    (ω : Q (ZMod (p^b)))^(2*(m+7)) = 1 ∨
    (ω : Q (ZMod (p^b)))^(2*(m-7)) = 1 := by
  have h58 : ¬ (p : ℤ) ∣ 58 := by
    intro hd
    have hd' : p ∣ 2 * 29 := by exact_mod_cast hd
    rcases hp.dvd_mul.mp hd' with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact h29 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29)).mp h)
  have hit' : (p:ℤ)^b ∣ Int.fib (m:ℤ) + 13 := by
    rw [Int.fib_natCast]
    exact_mod_cast hit
  have ht := Trace.endpoint_trace_choice (Nat.prime_iff_prime_int.mp hp) h58 b
    (m := m) (by simpa using hm) hit'
  let R := ZMod (p^b)
  let w : Q R := ω
  have h2 : IsUnit (2 : R) := by
    exact (ZMod.isUnit_iff_coprime 2 _).mpr (Nat.coprime_two_left.mpr
      ((hp.odd_of_ne_two (by omega)).pow))
  have hi : (w^m).im = -13 := by
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at hzero
    rw [show (w^m).im = (Nat.fib m:R) from omega_im_fib R m]
    exact eq_neg_of_add_eq_zero_left hzero
  have hl := odd_lucas_re (R := R) (m := m) (by omega)
  change _ = 2*(w^m).re + (w^m).im at hl
  rw [hi] at hl
  have h7r : (w^7).re = 8 := by
    have hh := (omega_fib R 6).1
    change (w^7).re = _ at hh
    simpa only [show Nat.fib 6 = 8 by decide, Nat.cast_ofNat] using hh
  have h7i : (w^7).im = 13 := by
    simpa only [show Nat.fib 7 = 13 by decide, Nat.cast_ofNat] using omega_im_fib R 7
  rcases ht with h | h
  · left
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Trace.lucas m-29) (p^b)).mpr
      (by exact_mod_cast h)
    push_cast at hz
    have hr : (w^m).re = 21 := by
      apply h2.mul_left_cancel
      linear_combination hz - hl
    have ha : w^(m+7) = -1 := by
      rw [pow_add]
      apply QuadraticAlgebra.ext <;>
        simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hr, hi, h7r, h7i] <;> norm_num
    change w^_ = _
    rw [mul_comm 2, pow_mul, ha]
    norm_num
  · right
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Trace.lucas m+29) (p^b)).mpr
      (by exact_mod_cast h)
    push_cast at hz
    have hr : (w^m).re = -8 := by
      apply h2.mul_left_cancel
      linear_combination hz - hl
    have hb : w^m = -(w^7) := by
      apply QuadraticAlgebra.ext <;> simp [hr, hi, h7r, h7i]
    have ha : w^(m-7) = -1 := by
      apply ((odd_unit_omega R).pow 7).mul_right_cancel
      rw [← pow_add, show m-7+7=m by omega]
      exact hb.trans (neg_one_mul _).symm
    change w^_ = _
    rw [mul_comm 2, pow_mul, ha]
    norm_num

lemma odd_gcd_bound {p a s t : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (ht : 0 < t) (ht' : t ≤ p+1) (hn : 300 < p^(a+1))
    (hs : s = p^(a+1)-13 ∨ s = p^(a+1)+1) :
    Nat.gcd (2*s) (2*(p^a*t)) < p^(a+1)-6 := by
  have hd := Nat.gcd_dvd_left s (p^a)
  have he : s.gcd (p^a) ∣ p^(a+1) :=
    (Nat.gcd_dvd_right s (p^a)).trans (Nat.pow_dvd_pow p (by omega))
  have hsmall : s.gcd (p^a) ≤ 13 := by
    rcases hs with h | h
    · have hh := Nat.dvd_sub he hd
      rw [show p^(a+1)-s=13 by omega] at hh
      exact Nat.le_of_dvd (by decide) hh
    · have hh := Nat.dvd_sub hd he
      rw [show s-p^(a+1)=1 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
  have hg : s.gcd (p^a*t) ∣ s.gcd (p^a)*s.gcd t := gcd_mul_dvd_mul_gcd .. 
  have pos₁ : 0 < s.gcd (p^a) := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)
  have pos₂ := Nat.gcd_pos_of_pos_right s ht
  have hprod := Nat.le_of_dvd (Nat.mul_pos pos₁ pos₂) hg
  have hlim := Nat.mul_le_mul hsmall ((Nat.gcd_le_right s ht).trans ht')
  rw [Nat.gcd_mul_left]
  have hsq := Nat.pow_le_pow_right hp.pos (show 2 ≤ a+1 by omega)
  rw [pow_two] at hsq
  by_cases hbig : 28 ≤ p
  · have hh := Nat.mul_le_mul_right p hbig
    omega
  by_cases htiny : p ≤ 10
  · omega
  by_cases hexp : 2 ≤ a
  · have h₁ : 11^3 ≤ p^3 := Nat.pow_le_pow_left (by omega) _
    have h₂ := Nat.pow_le_pow_right hp.pos (show 3 ≤ a+1 by omega)
    omega
  have ha1 : a=1 := by omega
  subst a
  have hp13 : 13 < p := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    change 300 < p^2 at hn
    omega
  have hdiv : s.gcd (p^1) ∣ p := by simpa using Nat.gcd_dvd_right s p
  have hg1 := (Nat.dvd_prime hp).mp hdiv
  rcases hg1 with hg1|hg1
  · rw [hg1,one_mul] at hprod
    have h₂ := Nat.gcd_le_right s ht
    omega
  · omega


lemma odd_29_step : (ω : Q (ZMod 29))^28 = 1 := by
  apply QuadraticAlgebra.ext
  · rw [(omega_fib (ZMod 29) 27).1]
    decide +kernel
  · rw [(omega_fib (ZMod 29) 27).2]
    decide +kernel

lemma odd_power_case {p b n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp5 : p ≠ 5)
    (hb : 2 ≤ b) (hn : n = p^b) (hn7 : 7 ≤ n) (hlarge : 300 < n)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) : False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by omega : 0 < b))
  subst n
  change 300 < p^(a+1) at hlarge
  have ha : 1 ≤ a := by omega
  have : Fact p.Prime := ⟨hp⟩
  by_cases h29 : p = 29
  · subst p
    have hper := lift_period hp odd_29_step a
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 29) ha
    simp only [pow_one] at hpow
    apply short_period hn7 h (d := 28*29^a) (by positivity) _ hper
    rw [pow_succ]
    omega
  have hnodd : Odd (p^(a+1)) := (hp.odd_of_ne_two (by omega)).pow
  have hm : Odd (p^(a+1)-6) := by
    obtain ⟨k,hk⟩ := hnodd
    exact ⟨k-3, by omega⟩
  have hm7 : 7 ≤ p^(a+1)-6 := by omega
  obtain ⟨s, hs, hsp⟩ :
      ∃ s, (s=p^(a+1)-13 ∨ s=p^(a+1)+1) ∧
        (ω : Q (ZMod (p^(a+1))))^(2*s)=1 := by
    rcases odd_trace_period hp hp2 h29 hm hm7 (endpoint hn7 h) with h1|h2
    · exact ⟨_, Or.inr (by omega), h1⟩
    · exact ⟨_, Or.inl (by omega), h2⟩
  obtain ⟨t, ht, ht', htp⟩ :
      ∃ t, 0 < t ∧ t ≤ p+1 ∧ (ω : Q (ZMod p))^(t*2)=1 := by
    rcases omega_prime_period p hp2 hp5 with h1|h2
    · exact ⟨p-1, by omega, by omega, by rw [pow_mul, h1, one_pow]⟩
    · refine ⟨p+1, by omega, by omega, ?_⟩
      rw [pow_mul, h2]
      norm_num
  have hper := lift_period hp htp a
  rw [show t*2*p^a = 2*(p^a*t) by ring] at hper
  apply short_period hn7 h _ (odd_gcd_bound hp ha ht ht' hlarge hs)
    (Trace.gcd_period hsp hper)
  apply Nat.gcd_pos_of_pos_left
  rcases hs with h|h <;> omega

/- For a single regular prime in an even modulus, Frobenius leaves four possible families. -/

lemma even_shift (p c b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (hn : n = c*p^b) (hn6 : 6 ≤ n) :
    (ω : Q (ZMod p))^(n-6) = ω^c*(ω-1)^6 ∨
    (ω : Q (ZMod p))^(n-6) = (1-ω)^c*(ω-1)^6 := by
  let w : Q (ZMod p) := ω
  have hw : w*w = 1+w := by
    simpa [w] using (QuadraticAlgebra.omega_mul_omega_eq_add (R := ZMod p) (a := 1) (b := 1))
  have hi : w*(w-1) = 1 := by linear_combination hw
  have hback : w^(n-6) = w^n*(w-1)^6 := by
    rw [← Nat.sub_add_cancel hn6, pow_add, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    congr 1
  have hpow : w^n = w^c ∨ w^n = (1-w)^c := by
    rw [hn, mul_comm c, pow_mul]
    rcases omega_frobenius_iter p (by omega) (by omega) b with hh | hh
    · exact Or.inl (congrArg (fun x : Q (ZMod p) => x^c) hh)
    · exact Or.inr (congrArg (fun x : Q (ZMod p) => x^c) hh)
  change w^(n-6) = w^c*(w-1)^6 ∨ w^(n-6) = (1-w)^c*(w-1)^6
  rw [hback]
  rcases hpow with h | h <;> simp [h]

set_option maxHeartbeats 2000000 in
lemma even_coeffs (R : Type*) [CommRing R] :
    (((ω : Q R)^2*(ω-1)^6).im + 13 = 10 ∧
      (((1-ω : Q R)^2)*(ω-1)^6).im + 13 = -8) ∧
    (((ω : Q R)^4*(ω-1)^6).im + 13 = 12 ∧
      (((1-ω : Q R)^4)*(ω-1)^6).im + 13 = -42) ∧
    (((ω : Q R)^20*(ω-1)^6).im + 13 = 390 ∧
      (((1-ω : Q R)^20)*(ω-1)^6).im + 13 = -121380) := by
  norm_num [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

lemma even_support {p c b n : ℕ} (hc : c=2 ∨ c=4 ∨ c=20) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hb : 1 ≤ b) (hn : n=c*p^b) (hn6 : 6 ≤ n)
    (hit : n ∣ Nat.fib (n-6)+13) :
    (c=4 ∧ p=7) ∨ (c=20 ∧ (p=7 ∨ p=13 ∨ p=17)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpdiv : p ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (hpdiv.trans hit)
  push_cast at hz
  rw [← omega_im_fib] at hz
  have hs := even_shift p c b n hp7 hn hn6
  have hmem (k : ℕ) (hk : k ≠ 0) (h : (k : ZMod p) = 0) :
      p ∈ k.primeFactorsList :=
    (Nat.mem_primeFactorsList hk).mpr ⟨hp, (ZMod.natCast_eq_zero_iff _ _).mp h⟩
  obtain ⟨h₂,h₄,h₂₀⟩ := even_coeffs (ZMod p)
  rcases hc with rfl | rfl | rfl
  · rcases hs with he | he
    · rw [he,h₂.1] at hz
      have hm := hmem 10 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 10 = [2,5] by decide +kernel] at hm
      simp at hm
      omega
    · rw [he,h₂.2,neg_eq_zero] at hz
      have hm := hmem 8 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 8 = [2,2,2] by decide +kernel] at hm
      simp at hm
      omega
  · rcases hs with he | he
    · rw [he,h₄.1] at hz
      have hm := hmem 12 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 12 = [2,2,3] by decide +kernel] at hm
      simp at hm
      omega
    · rw [he,h₄.2,neg_eq_zero] at hz
      have hm := hmem 42 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 42 = [2,3,7] by decide +kernel] at hm
      simp at hm
      exact Or.inl ⟨rfl, by omega⟩
  · right
    refine ⟨rfl,?_⟩
    rcases hs with he | he
    · rw [he,h₂₀.1] at hz
      have hm := hmem 390 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 390 = [2,3,5,13] by decide +kernel] at hm
      simp at hm
      omega
    · rw [he,h₂₀.2,neg_eq_zero] at hz
      have hm := hmem 121380 (by decide) (by simpa using hz)
      rw [show Nat.primeFactorsList 121380 = [2,2,3,5,7,17,17] by decide +kernel] at hm
      simp at hm
      omega

lemma even_exp_cycle {k c p b : ℕ} (hcyc : c*p^4 ≡ c*p^2 [MOD k]) (hb : 2 ≤ b) :
    c*p^b ≡ c*p^2 [MOD k] ∨ c*p^b ≡ c*p^3 [MOD k] := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction a with
  | zero => exact Or.inl (by rfl)
  | succ a ih =>
    rcases ih with h | h
    · right
      simpa only [Nat.add_succ, pow_succ p (2+a), show p^3 = p^2*p by ring, mul_assoc]
        using h.mul_right p
    · left
      apply Nat.ModEq.trans _ hcyc
      simpa only [Nat.add_succ, pow_succ p (2+a), show p^4 = p^3*p by ring, mul_assoc]
        using h.mul_right p

lemma even_sq_cycle {p c b k : ℕ} (hb : 2 ≤ b)
    (hk : (ω : Q (ZMod (p^2)))^k = 1)
    (hcyc : c*p^4 ≡ c*p^2 [MOD k])
    (hn6 : 6 ≤ c*p^b) (h6₂ : 6 ≤ c*p^2) (h6₃ : 6 ≤ c*p^3)
    (e₂ : (Nat.fib (c*p^2-6)+13) % (p^2) ≠ 0)
    (e₃ : (Nat.fib (c*p^3-6)+13) % (p^2) ≠ 0)
    (hit : c*p^b ∣ Nat.fib (c*p^b-6)+13) : False := by
  have hd : p^2 ∣ c*p^b := dvd_mul_of_dvd_right (pow_dvd_pow p hb) c
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hit)
  push_cast at hz
  rw [← omega_im_fib] at hz
  have hh (i : ℕ) (hi : 6 ≤ c*p^i) (he : (Nat.fib (c*p^i-6)+13) % (p^2) ≠ 0)
      (hm : c*p^b ≡ c*p^i [MOD k]) : False := by
    have hw := pow_eq_pow_of_modEq (hm.sub_right hn6 hi) hk
    rw [hw, omega_im_fib] at hz
    apply he
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hz
  rcases even_exp_cycle hcyc hb with hm | hm
  · exact hh 2 h6₂ e₂ hm
  · exact hh 3 h6₃ e₃ hm

lemma even_period_number {k j : ℕ}
    (h : Nat.fib j % k = 1 ∧ Nat.fib (j+1) % k = 0) :
    (ω : Q (ZMod k))^(j+1) = 1 := by
  apply QuadraticAlgebra.ext
  · rw [(omega_fib _ _).1, ← ZMod.natCast_mod, h.1]
    simp
  · rw [(omega_fib _ _).2, ← ZMod.natCast_mod, h.2]
    simp

lemma even_large_exclusions {c p b n : ℕ}
    (hb : 2 ≤ b) (hn : n = c*p^b) (hn6 : 6 ≤ n)
    (hs : (c=4 ∧ p=7) ∨ (c=20 ∧ (p=7 ∨ p=13 ∨ p=17)))
    (hit : n ∣ Nat.fib (n-6)+13) : False := by
  subst n
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈⟩ := Finite.residual_cases
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩
  · apply even_sq_cycle (k:=112) hb _ (by decide) hn6 (by decide) (by decide) _ _ hit
    · apply even_period_number (j:=111)
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    · simp only [show 7^2=49 by decide] at e₁ ⊢
      rw [e₁]
      decide
    · simp only [show 7^2=49 by decide] at e₂ ⊢
      rw [e₂]
      decide
  · apply even_sq_cycle (k:=112) hb _ (by decide) hn6 (by decide) (by decide) _ _ hit
    · apply even_period_number (j:=111)
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    · simp only [show 7^2=49 by decide] at e₃ ⊢
      rw [e₃]
      decide
    · simp only [show 7^2=49 by decide] at e₄ ⊢
      rw [e₄]
      decide
  · apply even_sq_cycle (k:=364) hb _ (by decide) hn6 (by decide) (by decide) _ _ hit
    · apply even_period_number (j:=363)
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    · simp only [show 13^2=169 by decide] at e₅ ⊢
      rw [e₅]
      decide
    · simp only [show 13^2=169 by decide] at e₆ ⊢
      rw [e₆]
      decide
  · apply even_sq_cycle (k:=612) hb _ (by decide) hn6 (by decide) (by decide) _ _ hit
    · apply even_period_number (j:=611)
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    · simp only [show 17^2=289 by decide] at e₇ ⊢
      rw [e₇]
      decide
    · simp only [show 17^2=289 by decide] at e₈ ⊢
      rw [e₈]
      decide

lemma even_power_case {c p b n : ℕ} (hc : c=2 ∨ c=4 ∨ c=20) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hb : 1 ≤ b) (hn : n=c*p^b) (hne : n≠28)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) : False := by
  have hcb : 1 ≤ c := by omega
  have hpn : p ≤ p^b := by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega) hb
  have hn7 : 7 ≤ n := by rw [hn]; nlinarith
  have hit := endpoint hn7 h
  have hs := even_support hc hp hp7 hb hn (by omega) hit
  by_cases hb' : 2 ≤ b
  · exact even_large_exclusions hb' hn (by omega) hs hit
  have he : b=1 := by omega
  subst b
  simp only [pow_one] at hn
  obtain ⟨h₁,h₂,h₃,_⟩ := Finite.terminal_exceptions
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;> subst n
  · exact hne rfl
  · exact (by decide : 70 ≠ 0) (h₁.symm.trans (Nat.mod_eq_zero_of_dvd hit))
  · exact (by decide : 170 ≠ 0) (h₂.symm.trans (Nat.mod_eq_zero_of_dvd hit))
  · exact exclude_earlier h (j:=154) (by decide) (by decide) h₃

lemma small_div_obstructions {n : ℕ} (hn : 7 ≤ n)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) :
    (¬ 8 ∣ n) ∧ (¬ 6 ∣ n) ∧ (5 ∣ n → 4 ∣ n) ∧ ¬ 100 ∣ n := by
  have hit := endpoint hn h
  have hp {q d : ℕ} (hd : q ∣ n) (hper : Per q d) :
      q ∣ Nat.fib ((n-6)%d)+13 :=
    transfer_hit (per_fib_reduce hper _) (hd.trans hit)
  refine ⟨?_,?_,?_,?_⟩
  · intro h8
    have hd := hp h8 (d:=12) (even_period_number (j:=11) (by decide))
    have hs : (n-6)%12 = 2 ∨ (n-6)%12 = 6 ∨ (n-6)%12 = 10 := by omega
    rcases hs with h|h|h <;> rw [h] at hd <;> revert hd <;> decide
  · intro h6
    have hd := hp (q:=2) (d:=3) (by omega) (even_period_number (j:=2) (by decide))
    rw [show (n-6)%3=0 by omega] at hd
    revert hd
    decide
  · intro h5
    by_contra h4
    have hd := hp h5 (d:=20) (even_period_number (j:=19) (by decide))
    have hs : (n-6)%20 = 19 ∨ (n-6)%20 = 4 ∨ (n-6)%20 = 9 := by omega
    rcases hs with h|h|h <;> rw [h] at hd <;> revert hd <;> decide
  · intro h100
    have hd := hp (q:=25) (d:=100) (by omega) (even_period_number (j:=99) (by
      rw [Nat.fib_eq_fastFib]
      decide))
    rw [show (n-6)%100=94 by omega] at hd
    revert hd
    rw [Nat.fib_eq_fastFib]
    decide

lemma split_shape {n : ℕ} (hn : 300 < n)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) :
    ∃ c M : ℕ, n = c*M ∧ (c=1 ∨ c=2 ∨ c=4 ∨ c=20) ∧
      (¬2∣M) ∧ (¬5∣M) ∧ (c≠1 → ¬3∣n) ∧ c.Coprime M := by
  obtain ⟨h8,h6,h5,h100⟩ := small_div_obstructions (by omega) h
  by_cases h2 : 2 ∣ n
  · have h3 : ¬3 ∣ n := by omega
    by_cases h4 : 4 ∣ n
    · by_cases hv : 5 ∣ n
      · have hd : 20 ∣ n := by omega
        obtain ⟨M,he⟩ := hd
        have hM2 : ¬2 ∣ M := by omega
        have hM5 : ¬5 ∣ M := by omega
        refine ⟨20,M,he,by omega,hM2,hM5,fun _ => h3,?_⟩
        rw [show 20 = 2*2*5 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
        have h₂ := Nat.prime_two.coprime_iff_not_dvd.mpr hM2
        exact ⟨⟨h₂,h₂⟩,(by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hM5⟩
      · obtain ⟨M,he⟩ := h4
        have hM2 : ¬2 ∣ M := by omega
        have hM5 : ¬5 ∣ M := by omega
        refine ⟨4,M,he,by omega,hM2,hM5,fun _ => h3,?_⟩
        rw [show 4 = 2*2 by decide, Nat.coprime_mul_iff_left]
        exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr hM2,Nat.prime_two.coprime_iff_not_dvd.mpr hM2⟩
    · obtain ⟨M,he⟩ := h2
      have hM2 : ¬2 ∣ M := by omega
      have hM5 : ¬5 ∣ M := by omega
      exact ⟨2,M,he,by omega,hM2,hM5,fun _ => h3,Nat.prime_two.coprime_iff_not_dvd.mpr hM2⟩
  · refine ⟨1,n,by simp,by omega,h2,by omega,by simp,by simp⟩

/- With several regular primes, the product period is short enough to produce an earlier hit. -/

lemma multi_ratio_cons {f : Factor} {l : List Factor} {A B : ℕ} (hf : 7 ≤ f.p)
    (ht : A*facHalf l ≤ B*facValue l) :
    (7*A)*facHalf (f::l) ≤ (4*B)*facValue (f::l) := by
  have hh := factor_ratio f 7 hf
  have hf' : 7*f.t ≤ 4*f.q := by omega
  calc
    _ = (7*f.t)*(A*facHalf l) := by simp [facHalf]; ring
    _ ≤ (4*f.q)*(B*facValue l) := Nat.mul_le_mul hf' ht
    _ = _ := by simp [facValue]; ring

lemma multi_ratio_two {f g : Factor} {l : List Factor} (hf : 7 ≤ f.p) (hg : 7 ≤ g.p) :
    49*facHalf (f::g::l) ≤ 16*facValue (f::g::l) := by
  have ht : 1 * facHalf l ≤ 1 * facValue l := by simpa using facHalf_le l
  exact multi_ratio_cons hf (multi_ratio_cons hg ht)

lemma twice_period_hit {M d n : ℕ} (hn : n=2*M) (hcop : Nat.Coprime 2 M)
    (hn7 : 7 ≤ n) (hd : 0 < d) (hlt : d < n-6) (hper : Per M d)
    (h3 : ¬3∣n-6-d) (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) : False := by
  let j := n-6-d
  have hj : j+d=n-6 := by dsimp [j]; omega
  have he : (ω : Q (ZMod M))^(n-6) = ω^j := by
    rw [← hj, pow_add, show (ω : Q (ZMod M))^d=1 from hper, mul_one]
  have hf := congrArg QuadraticAlgebra.im he
  simp only [fib_im] at hf
  have hMn : M ∣ n := by rw [hn]; exact dvd_mul_left _ _
  have hMhit := transfer_hit hf.symm (hMn.trans (endpoint hn7 h))
  have h2hit : 2 ∣ Nat.fib j+13 := by
    apply transfer_hit (per_fib_reduce (even_period_number (j:=2) (k:=2) (by decide)) j).symm
    have hmod : j%3=1 ∨ j%3=2 := by dsimp [j]; omega
    rcases hmod with he|he <;> rw [he] <;> decide
  apply exclude_earlier h (j:=j) (by dsimp [j]; omega) (by dsimp [j]; omega)
  rw [hn]
  exact hcop.mul_dvd_of_dvd_of_dvd h2hit hMhit

lemma twice_pair_mod {f g : Factor} {M d n : ℕ} (hn : n=2*M) (h3 : ¬3∣n)
    (hM : f.q*g.q=M) (hD : d=(2*f.t)*(2*g.t)) (hlt : d < n-6) :
    ¬3∣n-6-d := by
  by_cases h3d : 3∣d
  · omega
  have h3M : ¬3∣f.q*g.q := fun hd => h3 (hn ▸ hM ▸ dvd_mul_of_dvd_right hd _)
  have hfq : ¬3∣f.q := fun hd => h3M (dvd_mul_of_dvd_left hd _)
  have hgq : ¬3∣g.q := fun hd => h3M (dvd_mul_of_dvd_right hd _)
  have hft : ¬3∣2*f.t := fun hd => h3d (hD ▸ dvd_mul_of_dvd_left hd _)
  have hgt : ¬3∣2*g.t := fun hd => h3d (hD ▸ dvd_mul_of_dvd_right hd _)
  have hmod := (f.modThree hfq hft).mul (g.modThree hgq hgt)
  change (2*f.t)*(2*g.t)%3=((2*f.q)*(2*g.q))%3 at hmod
  rw [← hD, show (2*f.q)*(2*g.q)=4*M by rw [← hM]; ring] at hmod
  omega

lemma even_multi {c M n : ℕ} {f g : Factor} {l : List Factor}
    (hc : c=2 ∨ c=4 ∨ c=20) (hn : n=c*M) (hcop : c.Coprime M)
    (h3 : ¬3∣n) (hM : facValue (f::g::l)=M) (hper : Per M (4*facHalf (f::g::l)))
    (hseven : ∀ v∈f::g::l, 7≤v.p) (hlarge : 300<n)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) : False := by
  have hf := hseven f (by simp)
  have hg := hseven g (by simp)
  have ratio := multi_ratio_two (l:=l) hf hg
  rw [hM] at ratio
  have hpos := facHalf_pos (f::g::l)
  rcases hc with rfl|rfl|rfl
  · cases l with
    | nil =>
      have hpair : f.q*g.q=M := by simpa [facValue] using hM
      have hD : 4*facHalf [f,g] = (2*f.t)*(2*g.t) := by simp [facHalf]; ring
      apply twice_period_hit hn hcop (by omega) (by omega) (by omega) hper _ h
      exact twice_pair_mod hn h3 hpair hD (by omega)
    | cons v l =>
      have hv := hseven v (by simp)
      have r3 := multi_ratio_cons hf (multi_ratio_two (l:=l) hg hv)
      rw [hM] at r3
      have hbound : 2*(4*facHalf (f::g::v::l)) < n-6 := by omega
      by_cases hd : 3 ∣ n-6-4*facHalf (f::g::v::l)
      · apply twice_period_hit hn hcop (by omega) (by omega) hbound
          (per_multiple hper (dvd_mul_left _ 2)) (by omega) h
      · exact twice_period_hit hn hcop (by omega) (by omega) (by omega) hper hd h
  · have hp4 : Per 4 6 := even_period_number (j:=5) (by decide)
    apply short_period (by omega) h (d:=12*facHalf (f::g::l)) (by omega) (by omega)
    rw [hn]
    apply period_mul_mod hcop
    · apply per_multiple hp4
      exact ⟨2*facHalf (f::g::l), by ring⟩
    · apply per_multiple hper
      exact ⟨3, by ring⟩
  · have hp20 : Per 20 60 := even_period_number (j:=59) (by rw [Nat.fib_eq_fastFib]; decide)
    apply short_period (by omega) h (d:=60*facHalf (f::g::l)) (by omega) (by omega)
    rw [hn]
    apply period_mul_mod hcop
    · apply per_multiple hp20
      exact ⟨facHalf (f::g::l), rfl⟩
    · apply per_multiple hper
      exact ⟨15, by ring⟩

lemma odd_multi {n : ℕ} {f g : Factor} {l : List Factor}
    (hn : 300 < n) (ho : Odd n) (hv : facValue (f::g::l) = n)
    (hp : Per n (4*facHalf (f::g::l))) (hs : ∀ v∈f::g::l, 3≤v.p)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) : False := by
  have hf := factor_ratio f 3 (hs f (by simp))
  have hg := factor_ratio g 3 (hs g (by simp))
  have hf' : 3*f.t ≤ 2*f.q := by omega
  have hg' : 3*g.t ≤ 2*g.q := by omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hf' hg') (facHalf_le l)
  apply odd_reflect (by omega) ho h (d := 4*facHalf (f::g::l)) (by have := facHalf_pos (f::g::l); omega) _ hp
  simp only [facValue, facHalf] at hv ⊢
  ring_nf at hprod hv ⊢
  omega

lemma prime_lower {M s : ℕ} (h2 : ¬2∣M) (h5 : ¬5∣M)
    (hs : s=3 ∨ (s=7 ∧ ¬3∣M)) (p : ℕ) (hp : p.Prime) (hd : p∣M) : s≤p ∧ p≠5 := by
  have hp2 : p≠2 := fun he => h2 (he ▸ hd)
  have hp5 : p≠5 := fun he => h5 (he ▸ hd)
  refine ⟨?_,hp5⟩
  rcases hs with rfl | ⟨rfl,h3⟩
  · have := hp.two_le
    omega
  · have hp3 : p≠3 := fun he => h3 (he ▸ hd)
    by_contra! hh
    interval_cases p <;> contradiction

lemma classify_large {n : ℕ} (hn : 300<n) (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) (hne : n≠28) :
    n.Prime := by
  obtain ⟨c,M,he,hc,h2,h5,h3,hcop⟩ := split_shape hn h
  have hm : 0<M := by by_contra! hm; simp [Nat.eq_zero_of_le_zero hm] at he; omega
  by_cases hc1 : c=1
  · subst c
    simp only [one_mul] at he
    subst M
    obtain ⟨l,hv,hper,hs⟩ := regular_decomp 3 (by decide) n hm
      (prime_lower h2 h5 (Or.inl rfl))
    cases l with
    | nil => simp [facValue] at hv; omega
    | cons f l =>
      cases l with
      | nil =>
        simp only [facValue, mul_one, Factor.q] at hv
        by_cases ha : f.a=0
        · simpa [← hv, ha] using f.prime
        · have hp5 : f.p ≠ 5 := by
            intro hh
            apply h5
            rw [← hv, ← hh]
            exact dvd_pow_self _ (by omega)
          exact (odd_power_case f.prime (by have := hs f (by simp); omega)
            hp5 (by omega) hv.symm (by omega) hn h).elim
      | cons g l =>
        exact (odd_multi hn (Nat.odd_iff.mpr (by omega)) hv hper hs h).elim
  · have hc' : c=2 ∨ c=4 ∨ c=20 := hc.resolve_left hc1
    have h3n := h3 hc1
    have h3M : ¬3∣M := fun hd => h3n (he ▸ dvd_mul_of_dvd_right hd c)
    obtain ⟨l,hv,hper,hs⟩ := regular_decomp 7 (by decide) M hm
      (prime_lower h2 h5 (Or.inr ⟨rfl,h3M⟩))
    cases l with
    | nil => simp [facValue] at hv; rcases hc' with rfl|rfl|rfl <;> omega
    | cons f l =>
      cases l with
      | nil =>
        simp only [facValue, mul_one, Factor.q] at hv
        exact (even_power_case hc' f.prime (hs f (by simp)) (by omega)
          (he.trans (congrArg (c*·) hv.symm)) hne h).elim
      | cons g l => exact (even_multi hc' he hcop h3n hv hper hs hn h).elim

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma small_endpoints : ∀ i : Fin 301, 7 ≤ i.val → i.val ∣ Nat.fastFib (i.val-6)+13 →
    i.val = 28 ∨ i.val.Prime := by decide +kernel

lemma small_case {n : ℕ} (hn : 7 ≤ n) (hs : n ≤ 300)
    (h : OMA.S_oeis_a214794.IsA214793 n (n-5)) (hne : n ≠ 28) : n.Prime := by
  apply Or.resolve_left (small_endpoints ⟨n,by omega⟩ hn _) hne
  simpa only [Nat.fastFib_eq] using endpoint hn h

end A214794Proof

open A214794Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a214794.main := by
  intro n hn h hne
  by_cases hsmall : n ≤ 300
  · exact small_case hn hsmall h hne
  · exact classify_large (by omega) h hne
