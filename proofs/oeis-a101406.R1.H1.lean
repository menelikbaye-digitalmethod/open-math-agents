import OMAReductions.R_oeis_a101406_R1

/-!
The Gaussian Frobenius and reduction lemmas below are adapted from
MBMMurad's accepted proof of oeis-a304916.R1.H2 (PR #135728).
-/

namespace A101406

abbrev Quad (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem omega_sq (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem omega_four (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 4 = 1 := by
  calc
    (QuadraticAlgebra.omega : Quad p) ^ 4 =
        ((QuadraticAlgebra.omega : Quad p) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [omega_sq]; simp

theorem omega_pow_of_mod_four_one (p : ℕ) (hp : p % 4 = 1) :
    (QuadraticAlgebra.omega : Quad p) ^ p = QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 1 := by omega
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 1) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = QuadraticAlgebra.omega := by rw [pow_add, pow_mul, omega_four]; simp

theorem omega_pow_of_mod_four_three (p : ℕ) (hp : p % 4 = 3) :
    (QuadraticAlgebra.omega : Quad p) ^ p = -QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 3 := by omega
  have hthree : (QuadraticAlgebra.omega : Quad p) ^ 3 = -QuadraticAlgebra.omega := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]
    simp
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 3) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add, pow_mul, omega_four, hthree]
      simp

theorem decompose {p : ℕ} (z : Quad p) :
    z = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega := by
  ext <;> simp

theorem pow_prime {p : ℕ} (hp : p.Prime) (z : Quad p) :
    z ^ p = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * (QuadraticAlgebra.omega : Quad p) ^ p := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z ^ p = (algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega) ^ p :=
      congrArg (fun w : Quad p => w ^ p) (decompose z)
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem pow_prime_of_mod_four_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) : z ^ p = z := by
  rw [pow_prime hp, omega_pow_of_mod_four_one p hmod]
  exact (decompose z).symm

theorem pow_prime_of_mod_four_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) : z ^ p = star z := by
  rw [pow_prime hp, omega_pow_of_mod_four_three p hmod]
  ext <;> simp

theorem mul_star_eq_one {p : ℕ} (z : Quad p) (hz : z.norm = 1) :
    z * star z = 1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]

theorem norm_one_pow_pred {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 := by
  have hnorm := mul_star_eq_one z hz
  calc
    z ^ (p - 1) = z ^ (p - 1) * (z * star z) := by rw [hnorm, mul_one]
    _ = (z ^ (p - 1) * z) * star z := by rw [mul_assoc]
    _ = z ^ p * star z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [pow_prime_of_mod_four_one hp hmod, hnorm]

theorem norm_one_pow_succ {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p + 1) = 1 := by
  rw [pow_succ, pow_prime_of_mod_four_three hp hmod, mul_comm]
  exact mul_star_eq_one z hz

theorem norm_one_pow_pred_or_pow_succ {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (norm_one_pow_pred hp hmod z hz)
  · exact Or.inr (norm_one_pow_succ hp hmod z hz)

theorem norm_one_pow_pred_or_pow_succ_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 :=
  norm_one_pow_pred_or_pow_succ hp (hp.odd_of_ne_two hp2) z hz

def reduce {N p : ℕ} (h : p ∣ N) : Quad N →+* Quad p where
  toFun z := ⟨ZMod.castHom h (ZMod p) z.re, ZMod.castHom h (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, -ZMod.castHom_apply]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

theorem norm_reduce {N p : ℕ} (h : p ∣ N) (z : Quad N) :
    (reduce h z).norm = ZMod.castHom h (ZMod p) z.norm := by
  simp [reduce, QuadraticAlgebra.norm_def, -ZMod.castHom_apply]

/-- A norm-one Gaussian residue certifies primality of `x*(x-1)-1`
when its image at every prime divisor has prime-power order `x`. -/
theorem prime_of_gaussian (k n x N : ℕ) (hk : k.Prime) (hn : 0 < n)
    (hx : x = k ^ n) (hx3 : 3 ≤ x) (hN : N + 1 = x * (x - 1))
    (z : Quad N) (hnorm : z.norm = 1) (hpow : z ^ x = 1)
    (hg : Nat.Coprime N (z ^ (x / k) - 1).norm.val) : N.Prime := by
  have hmin : 6 ≤ x * (x - 1) := Nat.mul_le_mul hx3 (by omega : 2 ≤ x - 1)
  have hNgt : 1 < N := by omega
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hp2 : p ≠ 2 := by
    intro htwo
    rw [htwo] at hd
    have heven : 2 ∣ x * (x - 1) := by
      by_cases he : 2 ∣ x
      · exact dvd_mul_of_dvd_left he _
      · exact dvd_mul_of_dvd_right (by omega : 2 ∣ x - 1) _
    rw [← hN] at heven
    omega
  let w : Quad p := reduce hd z
  have hwnorm : w.norm = 1 := by
    change (reduce hd z).norm = 1
    rw [norm_reduce, hnorm, map_one]
  have hwpow : w ^ x = 1 := by
    simpa only [w, map_pow, map_one] using congrArg (reduce hd) hpow
  have hwshort : w ^ (x / k) ≠ 1 := by
    intro hone
    let : NeZero N := ⟨by omega⟩
    let a := (z ^ (x / k) - 1).norm
    have hzero : ZMod.castHom hd (ZMod p) a = 0 := by
      change ZMod.castHom hd (ZMod p) (z ^ (x / k) - 1).norm = 0
      rw [← norm_reduce, map_sub, map_pow, map_one, ← show w = reduce hd z from rfl,
        hone, sub_self]
      simp
    have hcast : (a.val : ZMod p) = 0 := by
      rw [← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val, hzero]
    have hgcd : Nat.gcd N a.val = 1 := hg
    have hpone : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    exact hp.ne_one (Nat.dvd_one.mp hpone)
  have horder : orderOf w = x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hdiv : x / k = k ^ m := by rw [hx, pow_succ, Nat.mul_div_cancel _ hk.pos]
    rw [hdiv] at hwshort
    let : Fact k.Prime := ⟨hk⟩
    rw [hx] at hwpow ⊢
    exact orderOf_eq_prime_pow hwshort hwpow
  have hxle : x ≤ p + 1 := by
    rcases norm_one_pow_pred_or_pow_succ_of_ne_two hp hp2 w hwnorm with h | h
    · have hdiv := orderOf_dvd_of_pow_eq_one h
      rw [horder] at hdiv
      have hpred : 0 < p - 1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hpred hdiv
      omega
    · exact Nat.le_of_dvd (by omega) (horder ▸ orderOf_dvd_of_pow_eq_one h)
  have hplt : p < x := by
    by_contra! hxp
    have hle := Nat.pow_le_pow_left hxp 2
    have hlt : x * (x - 1) < x ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have heq : x - 1 = p := by omega
  have hsucc : p ∣ N + 1 := by rw [hN, heq]; exact Nat.dvd_mul_left p x
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub hsucc hd
  exact hp.ne_one (Nat.dvd_one.mp hone)

end A101406

namespace A101406

/-- Natural coordinates, reduced after each Gaussian multiplication. -/
def value (N : ℕ) (u : ℕ × ℕ) : Quad N := ⟨(u.1 : ZMod N), (u.2 : ZMod N)⟩

def times (N : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + N - (u.2 * v.2) % N) % N,
   (u.1 * v.2 + u.2 * v.1) % N)

theorem value_times (N : ℕ) (hN : 0 < N) (u v : ℕ × ℕ) :
    value N (times N u v) = value N u * value N v := by
  have hlt := Nat.mod_lt (u.2 * v.2) hN
  have hle : (u.2 * v.2) % N ≤ u.1 * v.1 + N := by omega
  ext <;> simp [value, times, ZMod.natCast_mod, Nat.cast_sub hle]
  ring

theorem value_one (N : ℕ) : value N (1, 0) = 1 := by
  ext <;> simp [value, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Normalize a residue before it is reused in the binary powering loop. -/
def forceNat {α : Type} (a : ℕ) (f : ℕ → α) : α :=
  match a with
  | 0 => f 0
  | a + 1 => f (a + 1)

theorem forceNat_eq {α : Type} (a : ℕ) (f : ℕ → α) : forceNat a f = f a := by
  cases a <;> rfl

def forcePair {α : Type} (u : ℕ × ℕ) (f : ℕ × ℕ → α) : α :=
  forceNat u.1 fun a => forceNat u.2 fun b => f (a, b)

theorem forcePair_eq {α : Type} (u : ℕ × ℕ) (f : ℕ × ℕ → α) : forcePair u f = f u := by
  simp only [forcePair, forceNat_eq]

/-- Binary exponentiation with accumulator u, running base v and remaining exponent e. -/
def powerLoop (N : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, u, _ => u
  | bits + 1, e, u, v =>
    forceNat (e / 2) fun half =>
      forcePair (times N v v) fun square =>
        if e % 2 = 0 then powerLoop N bits half u square
        else forcePair (times N u v) fun uv => powerLoop N bits half uv square

theorem powerLoop_spec (N : ℕ) (hN : 0 < N) (bits e : ℕ) (u v : ℕ × ℕ)
    (hb : e < 2 ^ bits) :
    value N (powerLoop N bits e u v) = value N u * value N v ^ e := by
  induction bits generalizing e u v with
  | zero =>
    have he : e = 0 := by simpa using hb
    simp [powerLoop, he]
  | succ bits ih =>
    have hhalf : e / 2 < 2 ^ bits := by rw [pow_succ] at hb; omega
    simp only [powerLoop, forceNat_eq, forcePair_eq]
    split
    next h =>
      have he : 2 * (e / 2) = e := by omega
      rw [ih _ _ _ hhalf, value_times N hN, ← pow_two, ← pow_mul, he]
    next h =>
      have he : 2 * (e / 2) + 1 = e := by omega
      rw [ih _ _ _ hhalf, value_times N hN, value_times N hN, ← pow_two, ← pow_mul]
      calc
        _ = value N u * (value N v) ^ (2 * (e / 2) + 1) := by rw [pow_succ]; ac_rfl
        _ = _ := by rw [he]

def natNorm (N : ℕ) (v : ℕ × ℕ) : ℕ := (v.1 ^ 2 + v.2 ^ 2) % N

theorem natNorm_spec (N : ℕ) (v : ℕ × ℕ) :
    (natNorm N v : ZMod N) = (value N v).norm := by
  simp [natNorm, ZMod.natCast_mod, value, QuadraticAlgebra.norm_def, pow_two]

def deltaNorm (N : ℕ) (v : ℕ × ℕ) : ℕ := ((v.1 + N - 1) ^ 2 + v.2 ^ 2) % N

theorem deltaNorm_spec (N : ℕ) (hN : 0 < N) (v : ℕ × ℕ) :
    ((value N v - 1).norm).val = deltaNorm N v := by
  have h : (deltaNorm N v : ZMod N) = (value N v - 1).norm := by
    simp [deltaNorm, ZMod.natCast_mod, value, QuadraticAlgebra.norm_def,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Nat.cast_sub (by omega : 1 ≤ v.1 + N),
      pow_two]
  rw [← h, ZMod.val_natCast]
  exact Nat.mod_mod _ _

/-- The first power checks the proper quotient of the order, then the small kth power
completes the order check. Both loops use the explicit bit bounds tested here. -/
def checkGaussian (k n bitsK bitsY : ℕ) (v : ℕ × ℕ) : Bool :=
  forceNat (k ^ n) fun x =>
    forceNat (x * (x - 1) - 1) fun N =>
      forceNat (x / k) fun y =>
        decide (0 < n ∧ 3 ≤ x ∧ 0 < N ∧ N + 1 = x * (x - 1) ∧
          y * k = x ∧ y < 2 ^ bitsY ∧ k < 2 ^ bitsK ∧ natNorm N v = 1) &&
        forcePair (powerLoop N bitsY y (1, 0) v) fun w =>
          decide (Nat.gcd N (deltaNorm N w) = 1 ∧ powerLoop N bitsK k (1, 0) w = (1, 0))

theorem rowFromCheck (k n bitsK bitsY : ℕ) (v : ℕ × ℕ) (hk : k.Prime)
    (h : checkGaussian k n bitsK bitsY v = true) :
    ∃ t : ℕ, (t ^ n * (t ^ n - 1) - 1).Prime := by
  let x := k ^ n
  let N := x * (x - 1) - 1
  let y := x / k
  let w := powerLoop N bitsY y (1, 0) v
  simp only [checkGaussian, forceNat_eq, forcePair_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  change (0 < n ∧ 3 ≤ x ∧ 0 < N ∧ N + 1 = x * (x - 1) ∧ y * k = x ∧
    y < 2 ^ bitsY ∧ k < 2 ^ bitsK ∧ natNorm N v = 1) ∧
    Nat.gcd N (deltaNorm N w) = 1 ∧ powerLoop N bitsK k (1, 0) w = (1, 0) at h
  obtain ⟨⟨hn, hx3, hNpos, hN, hyk, hybits, hkbits, hnv⟩, hg, hfull⟩ := h
  have hy : value N w = value N v ^ y := by
    simpa only [w, value_one, one_mul] using powerLoop_spec N hNpos bitsY y (1, 0) v hybits
  have hkpow : value N w ^ k = 1 := by
    have hh := powerLoop_spec N hNpos bitsK k (1, 0) w hkbits
    rw [hfull, value_one, one_mul] at hh
    exact hh.symm
  refine ⟨k, prime_of_gaussian k n x N hk hn rfl hx3 hN (value N v) ?_ ?_ ?_⟩
  · rw [← natNorm_spec, hnv, Nat.cast_one]
  · rw [← hyk, pow_mul, ← hy, hkpow]
  · change Nat.gcd N ((value N v ^ y - 1).norm.val) = 1
    rw [← hy, deltaNorm_spec N hNpos]
    exact hg

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_1 : ∃ k : ℕ, (k ^ 1 * (k ^ 1 - 1) - 1).Prime :=
  rowFromCheck 5 1 3 1 (7, 16)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_2 : ∃ k : ℕ, (k ^ 2 * (k ^ 2 - 1) - 1).Prime :=
  rowFromCheck 5 2 3 3 (360, 119)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_3 : ∃ k : ℕ, (k ^ 3 * (k ^ 3 - 1) - 1).Prime :=
  rowFromCheck 53 3 6 12 (10694795140, 14678993101)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_4 : ∃ k : ℕ, (k ^ 4 * (k ^ 4 - 1) - 1).Prime :=
  rowFromCheck 5 4 3 7 (370861, 19033)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_5 : ∃ k : ℕ, (k ^ 5 * (k ^ 5 - 1) - 1).Prime :=
  rowFromCheck 29 5 5 20 (234527757743101, 213172772424398)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_6 : ∃ k : ℕ, (k ^ 6 * (k ^ 6 - 1) - 1).Prime :=
  rowFromCheck 17 6 5 21 (380997154501860, 154968498014015)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_7 : ∃ k : ℕ, (k ^ 7 * (k ^ 7 - 1) - 1).Prime :=
  rowFromCheck 269 7 9 49 (8937259974135136056398420821374694, 2184125114835902949355561752735472)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_8 : ∃ k : ℕ, (k ^ 8 * (k ^ 8 - 1) - 1).Prime :=
  rowFromCheck 37 8 6 37 (2305302355540540589239876, 891136839993390929817427)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_9 : ∃ k : ℕ, (k ^ 9 * (k ^ 9 - 1) - 1).Prime :=
  rowFromCheck 401 9 9 70 (70582335909343010875848724920040810275750199671, 31176323221253934892100076265051677259833185573)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_10 : ∃ k : ℕ, (k ^ 10 * (k ^ 10 - 1) - 1).Prime :=
  rowFromCheck 13 10 4 34 (4399074468464073646274, 4359401968688589584860)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_11 : ∃ k : ℕ, (k ^ 11 * (k ^ 11 - 1) - 1).Prime :=
  rowFromCheck 1609 11 11 107 (22388525539013485101338255980997952000714529364400711351364399351441843, 21251518111151155158883841019669222983694250637743091950224432079615068)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_12 : ∃ k : ℕ, (k ^ 12 * (k ^ 12 - 1) - 1).Prime :=
  rowFromCheck 113 12 7 76 (10145544836259871539890767945328654224137849644993, 17427558954071343342433172332327160982788972075662)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_13 : ∃ k : ℕ, (k ^ 13 * (k ^ 13 - 1) - 1).Prime :=
  rowFromCheck 41 13 6 65 (263147286497586592143049581694919052876889, 179351194582205127727055002460730793130564)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_14 : ∃ k : ℕ, (k ^ 14 * (k ^ 14 - 1) - 1).Prime :=
  rowFromCheck 313 14 9 108 (5542556786282059078781857450859658135827987864272834464540253687712240, 733485241885391591359900093649376294247507695600022380345489038734325)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_15 : ∃ k : ℕ, (k ^ 15 * (k ^ 15 - 1) - 1).Prime :=
  rowFromCheck 5 15 3 33 (126737530824976599601, 760680722513058230605)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_16 : ∃ k : ℕ, (k ^ 16 * (k ^ 16 - 1) - 1).Prime :=
  rowFromCheck 5 16 3 35 (6336182290080074137905, 22769436177917945829961)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_17 : ∃ k : ℕ, (k ^ 17 * (k ^ 17 - 1) - 1).Prime :=
  rowFromCheck 937 17 10 158 (40264704390806710160186015209190029960928988730285912452762074823533846538499282542719719050119021438, 1171406153751946276597656051677267380166575949837826386128523138417633754118387139332354960498585136)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_18 : ∃ k : ℕ, (k ^ 18 * (k ^ 18 - 1) - 1).Prime :=
  rowFromCheck 353 18 9 144 (47911713460736847652108189970060595823316449680397963397363159877893934784951434037906891780, 24337225175832658908482840025363601110221977948396093144345288951377960645030175417710978968)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_19 : ∃ k : ℕ, (k ^ 19 * (k ^ 19 - 1) - 1).Prime :=
  rowFromCheck 1049 19 11 181 (4626938524758163535719223568933843912953304004508160766262677337721557528402971417470722944827409522559113443801807, 1080197020168891926084988099910419633000252484195934890122379668348650032826104752194737742788328673408359315439670)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_20 : ∃ k : ℕ, (k ^ 20 * (k ^ 20 - 1) - 1).Prime :=
  rowFromCheck 1289 20 11 197 (12992860769743318672210882858422232300664365192151531973545940198752492578349296738329905501263535244789798627199012963331471, 18098772999775853030992994463788555057605015842358554345209166654364024299194649669127857286540889096623836961633607500852890)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_21 : ∃ k : ℕ, (k ^ 21 * (k ^ 21 - 1) - 1).Prime :=
  rowFromCheck 409 21 9 174 (16062918569782871752961145324484034081313686331714389561735545134255915640688233167932969193503242158662039620, 12654028600009142122641012731669488012026759279259471775432836672270435577394918968955808748038839093267414976)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_22 : ∃ k : ℕ, (k ^ 22 * (k ^ 22 - 1) - 1).Prime :=
  rowFromCheck 337 22 9 177 (1531414563428347883175382455766076900664359342626878122481444486962456516351072911278324952226097057291301606851, 512996672337293658961372039259947247138369125539280582503851288749371388770772560726083861686778238044015751518)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_23 : ∃ k : ℕ, (k ^ 23 * (k ^ 23 - 1) - 1).Prime :=
  rowFromCheck 661 23 10 207 (5322569501217546245397796383830333988373377279122801714500970351552783766174552341918091520165913710865493766285460790629806131804, 4641163275291601270535704138585602751322871183857688137707450403126176880998910985971678763123341291907338350040583524206408597221)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_24 : ∃ k : ℕ, (k ^ 24 * (k ^ 24 - 1) - 1).Prime :=
  rowFromCheck 5 24 3 54 (2490132723793718613818690932324312, 904790869981661284303912587586452)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_25 : ∃ k : ℕ, (k ^ 25 * (k ^ 25 - 1) - 1).Prime :=
  rowFromCheck 61 25 6 143 (127718093750136535966738254451423453583506637135460255282401896084683820436518079771496069, 147012096053175072160504883242767610028150160554279452583013563716758637235001078148264097)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_26 : ∃ k : ℕ, (k ^ 26 * (k ^ 26 - 1) - 1).Prime :=
  rowFromCheck 709 26 10 237 (10508466452939232696797201262716417067396209011691389590411703308417958503619536728571179380981859582307720122338287404192433745899563220226680973800, 4550391936497439863311032691195565505733175683396100860815498955075926589957896795329637625094408393453254579671132975752116034136850920580403577423)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_27 : ∃ k : ℕ, (k ^ 27 * (k ^ 27 - 1) - 1).Prime :=
  rowFromCheck 1033 27 11 261 (5096276928340566607452891626248862909974696317911348820797355089129889695777506663075594327804373878762515813016147349721414533389414721468848063757307640541305679, 4030387220401633854359135309154259698561092459775151816733440089164590784719308941664155696074713843643674293676841414443316988564471801835692722529354198068608313)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_28 : ∃ k : ℕ, (k ^ 28 * (k ^ 28 - 1) - 1).Prime :=
  rowFromCheck 37 28 6 141 (2484367457181875744164118093135495176967821228849390640971099693912130234431307017190424, 298343567178286113105661969940475697558459150736592162800718703252920852509167805884212)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_29 : ∃ k : ℕ, (k ^ 29 * (k ^ 29 - 1) - 1).Prime :=
  rowFromCheck 3041 29 12 324 (9577631154855782802528979577908890288149054438659071180258244119890020313992711131950793072860595740258488569829939967889373134982406771526412670689136747133135415531237763163742445497179881701990565835, 3822391139405675542005981011890240265386109726676321992170833157202607000510708166523938257747821540468703971563572164596756044101369192719177490324317866317803289932916720291990094735288051125451162551)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_30 : ∃ k : ℕ, (k ^ 30 * (k ^ 30 - 1) - 1).Prime :=
  rowFromCheck 673 30 10 273 (11212642909686880359106535558442528953533002876583842082408195902704660196199797381320047227715885332545159878456218318704921434519927568006164752653996921329724352351832, 6315669702415475409741460268584412658614624224347082590480397790617871930229942122333238097314123029374120971454576125363138882829530145166510837196541261573695376589701)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_31 : ∃ k : ℕ, (k ^ 31 * (k ^ 31 - 1) - 1).Prime :=
  rowFromCheck 3301 31 12 351 (11772129305390429109900931582074500008902766325765176974768016786299952358574079935586840114834332156626196659782626779183850789676917976103490613943604857563084154587192204512760372856577046628156153263722219781681250, 24307921716597136662901758228887831526482011821374565224440326454860412474948936067595484423425689711727646305662688975566611211839724696825768942942355575479687484384551761540698804296695647514968967003959313543267460)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_32 : ∃ k : ℕ, (k ^ 32 * (k ^ 32 - 1) - 1).Prime :=
  rowFromCheck 6329 32 13 392 (191458786961356267488686060736960065070023463467850840738225287323753815382814196111086299000500200611441207175150485744180162355410931363219846968669826271804951842839798068114568915894553102503902322307256251003175084342070614612459804372165, 1795423024373428991554351727905495512782621700755234712502860249295185420630181855830910718209108648449381275179297826988396229088080120731050421903757414149530766948357750066068441926380817726430587043223119745584540837381920846570305533840178)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_33 : ∃ k : ℕ, (k ^ 33 * (k ^ 33 - 1) - 1).Prime :=
  rowFromCheck 1621 33 11 342 (30280207172435442048490253165040877042475655381551923417923612213468940308675048589456745936657866400033149234452397453218751006865616162901356706396406325396739584270394787783686564692553039042505934792670176289, 11113507580981383952690677571877819838856908785095557830710629993325098717192381492794315684388060412393669401170602003551642258166628610877510436908896113941234689087017155017169464429039023372611563895211198810)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_34 : ∃ k : ℕ, (k ^ 34 * (k ^ 34 - 1) - 1).Prime :=
  rowFromCheck 109 34 7 224 (3030575114186674498032012062412934802147960142495945805555452465112876253379231588771176491406961714714752179402424852590038167141014827040, 2478771027877076849233766565507997661222304659715820168710398783605252142531853922878065837762411270607361739710744539615027780989182270318)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_35 : ∃ k : ℕ, (k ^ 35 * (k ^ 35 - 1) - 1).Prime :=
  rowFromCheck 1013 35 10 340 (1643749701536337660335398495343928961766403706512963048162258359136973633833109659274686592645620334208277635274283324758636102587113194467704969691845629801170720858719971485911613053350365789770450926890743467, 413756975532552494429964909615755230529776206928182381708941990081052686418556629917493937816115557877145890075971646454587147292360569168328535289832721344691996715467237727898791070766309613470685588713285851)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_36 : ∃ k : ℕ, (k ^ 36 * (k ^ 36 - 1) - 1).Prime :=
  rowFromCheck 461 36 9 310 (485392164990860708972300497026610335179479495941478672335031736044417164103445114879415215907639801145372444504306291106169081398464208142929427878147964297961598759118269701366226372120496540, 113680607241902297527302156466406142815704409918732582833483123874526408029493584068113023558095716375597541421031665409839806551719884633248892445468385565233748323233986456073662234353443591)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_37 : ∃ k : ℕ, (k ^ 37 * (k ^ 37 - 1) - 1).Prime :=
  rowFromCheck 401 37 9 312 (3409029562002876210471171710710595856374286080333452942794360051866589400926399734878896065555218558340476552869136859620839855229750075694370044671887548780239754717529818078763776445467521155, 3753409448384432435195143059213596539869885173289053774620602056186431257683141353564590108174545486765353603637914974131478997543612798419292526505725761159092718392296154910112966555666945165)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_38 : ∃ k : ℕ, (k ^ 38 * (k ^ 38 - 1) - 1).Prime :=
  rowFromCheck 673 38 10 348 (39440101686274949900201463571081383151991023039498749344718410581975970484900423068456408845345436904241449074317970303403149454181226866092197639754744720725081496193035110248597167161828409460114869083015059144674, 29610055982624012012044418324596190471030463357332760778228872045224065563239651509296891342158157658781813045215864206441165165257377020242338357256006311176527557209329235079785698374685271279499077239769070683650)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_39 : ∃ k : ℕ, (k ^ 39 * (k ^ 39 - 1) - 1).Prime :=
  rowFromCheck 1381 39 11 397 (30519548995765475028593359311229034923219721122962416750834094470589455486961603211605388818563885813948964584502381902742976319064421701768257183594429808358487165993456102516227958469446393793539138208227874155832897329411118153059101940153437, 72698341025665330170119297622153903204908882341318769412010785796353490860507917768752658808167537696697358655966560772187143979574907139022919222684879507433056542677488364083391413988890145132184142035207097345083127397239757065873869415225863)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_40 : ∃ k : ℕ, (k ^ 40 * (k ^ 40 - 1) - 1).Prime :=
  rowFromCheck 3209 40 12 455 (2877733379362340289899060527386959995619482233369806372693239480875810143222062422995622660103946965225922433341156241004455690548347938655359834346139421248980183258955600612919530637253441258395755582125637964881886611674365607876338969627870715666528848433815521978801593062958, 1352581829440399812875546845795337318069926474631135111166121386070322260029323792754124573030979851726757687311617777643449712501318983247029710653356546971663795056019691628322439668937056748612870022719029991263259726204926257007634804430800324339438593861214115996449032041666)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_41 : ∃ k : ℕ, (k ^ 41 * (k ^ 41 - 1) - 1).Prime :=
  rowFromCheck 2029 41 11 440 (4719447005261534659807395974408271087778210728080717366249225241142759518086742662790832396687293110489679653631125259230208361807928473487491435123535374173131573742533482957863259231686600157393071609557098987504267524839562477325509868082882401544358518294595724159229, 10410479771392315594569065939660051185027146700768407594803737582673499878999669498667373644715407502061886568918915048278288365375003843325322455961428883543605605551153552391422054103387043920398203796121502674359895582429469812257360621843380766667890075051142190950257)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_42 : ∃ k : ℕ, (k ^ 42 * (k ^ 42 - 1) - 1).Prime :=
  rowFromCheck 1621 42 11 438 (52358460772340539417854361419883605583274612292047239753384611101558911255115272789924811899513806517102895876890059961216022078766171343841769505633776179771750115660369671036378793727700030203764457945711702489125558158723109794655576884670978400680274819617147077024, 287861076250233215408932886953588268473239900143450255907604838561499287374715469624556707406973585587931444997303692562270235034777502781913495277771016730865909179193010436359795012628649964668300856277646385763600389551139726598923496485285394171672444160165448989844)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_43 : ∃ k : ℕ, (k ^ 43 * (k ^ 43 - 1) - 1).Prime :=
  rowFromCheck 1709 43 11 452 (63573563911558936588406727123194053752760679360799746474231898062293199368538859692674348741157368552579745305429602079525863758372004046603992371735660465478703377095818446595892555635425553497049042461569647694265406836191119935649436470431494235452315573918674539115653185787, 43527569277226126429982035561342826132880302982156088569495183550692380720696372806563283786162455580638856021063996994475211794768028700688365428582518205878651750553841439181985483284408210601396286611954712182890360072831661028828037238659721383308838798452680572148236471277)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_44 : ∃ k : ℕ, (k ^ 44 * (k ^ 44 - 1) - 1).Prime :=
  rowFromCheck 1993 44 11 472 (35527992122378764425968849650941894085821505962567940215573504446052496841777670831760877397257006200000943552591409423726680819955880319910924550985752149782466697323102628152603777633775365330442830314635602229698287534426940810772583861337659185983234867163945108894489718493723315143419, 27546988172436350965409641660706964435383273426989249242867794828539363074427811951344429579567956276754685774219385213363979549232896372402778170583505254137030783300209329235382828410748766424862343210915852124511212740690865105127839833395707859035742272652649107517991663246161739675217)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_45 : ∃ k : ℕ, (k ^ 45 * (k ^ 45 - 1) - 1).Prime :=
  rowFromCheck 2549 45 12 498 (764153903255192417926719684048872465361204012020541574164359664672786427430478382263736098683817289375021467263845323766675323548587471503967445141180066563716510535113416193992756506772107561334513052479940559238093961700403692117080088277410934291905965234660333133376424860471916433582003383315007208614, 343262519947565756665168088805355066048646675821089203902377728270728303482388572426561231479834055389335338470399914154621154267288949120174923446910783957175187861596225337324073597439560691365484704308533570774749055856171967226867873344309378841320303674443664732081908539566036430566495316621594065596)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_46 : ∃ k : ℕ, (k ^ 46 * (k ^ 46 - 1) - 1).Prime :=
  rowFromCheck 13 46 4 167 (2409412758290766301056017149609274903131408934126156330142319585490227543474005885803917286203885390033, 322150755565866890141896924245107156564991101278937273000043302441888578082771152980578327904480159287)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_47 : ∃ k : ℕ, (k ^ 47 * (k ^ 47 - 1) - 1).Prime :=
  rowFromCheck 2309 47 12 514 (10895883340997112047562918251869087085445304046544942171338768056452531367605165005765393433462364259529014276343283731405917017443498741960112594886019462662492460715689834888509130874256686507396984832270237783144402274896205538196534313335549543146237692254441502473100306575033000753779462119289354349989384224117, 14360162652185154880532930125376365713382076921366187036322722435712847245361889752368896554083512782346000678396229982726150568032243118384475760179587348047835770207441334133392941453643440752383163219760403557020440856720855244804737195187247942865285433848793053526689338254314041723839157264869736413914656596387)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_48 : ∃ k : ℕ, (k ^ 48 * (k ^ 48 - 1) - 1).Prime :=
  rowFromCheck 97 48 7 311 (36131063982521957933021515749636333200122921013330907720804041995522397341268758872725698122978271804182565721623194373879874384520471008556975954810555119903622746230835464708726680345759531, 2530829425255542800056121560609395159188286598852860085007464965276129615964921802755860224935789027611793965361267034428163754954550040330632114024515689462985935750876471724909930156679135)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_49 : ∃ k : ℕ, (k ^ 49 * (k ^ 49 - 1) - 1).Prime :=
  rowFromCheck 857 49 10 468 (95969941417822736033048223277375697673155253498493624690682926947505785268006742340896969002262269575012203629092181042557571924250955305276676498006599272913985479267759577483032633285245912662247516398506203922180118475523298746616899439197960340825717408869523515763780235352454096744, 9351962476537950499511506945340484943895332274130768963738038340235065957143539575266864087085755069747855085836180699886125471872588976126024907516916411019529469401081057690689891778860551703150740119163778604743329688580725454235999936917482474616028386924156045873817774781712664342)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_50 : ∃ k : ℕ, (k ^ 50 * (k ^ 50 - 1) - 1).Prime :=
  rowFromCheck 269 50 9 396 (732818003671088953159129786782043191012930435554595204141767491279743570545556225920493415478895672679965364348803494756581014242598277449425485834172932233940187826130051238057724880495046417116800956467291689115319014789934076769482065506339, 317252345515608123779168316170824207100232256634423414480954934128094838759619133516702910151592939426853817114070715508057430121361225111753437672156780613086829503263753808970595738700654782291864415004333736162495504495862614898416875060296)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_51 : ∃ k : ℕ, (k ^ 51 * (k ^ 51 - 1) - 1).Prime :=
  rowFromCheck 449 51 9 441 (2538867439589943711855032509348917125935268140040894219327452311392284027787733059131830125217452718555780077544004236155765665220652890509571539294349981145088308705449091384988576749110944754092855090975718735509911516274849440923673251768240894571236294315091960949005, 2296273313418688220809391362346640057916517856092696847716285861037622117735433975903826266682817991061347952060003961919722730695314461701858878668798696655590119991610914116719544648276773652201304636791754261665930526601587849836139035684095042990569276761061600850886)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_52 : ∃ k : ℕ, (k ^ 52 * (k ^ 52 - 1) - 1).Prime :=
  rowFromCheck 41 52 6 274 (255689545693679134323843260061341999431612935050781115463857810360294339891670436383375584338167853299771596308615982038856070504312533224560415634869240848761888872998, 205194552787060391750782691672617372942138294902186838751241701533020852457187678964939750883377287678429698883578074549814914686224723818666350314987171781068818062993)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_53 : ∃ k : ℕ, (k ^ 53 * (k ^ 53 - 1) - 1).Prime :=
  rowFromCheck 157 53 8 380 (28124917637719198606695854781051553722006352347707501102249226731310722790837177107808111718462330798906514975040241303586278345423964945689925061769140510890972949128797445071228199458327565770205806226014316401742427600162339109005, 57915302751657357293869504837402591710076444693559374780974907737522902893517325425547350943318475619897615926757711969679333207049996421700627531090424280687347904467820857136935923988893162592159404609999072390297621366217340692218)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_54 : ∃ k : ℕ, (k ^ 54 * (k ^ 54 - 1) - 1).Prime :=
  rowFromCheck 277 54 9 431 (303175543527829739176393762953696191263942778037431674240132744537106874558889588988684249217923954587241665654246200510749147315893688169279938048018219914664393764313676348872618908129404260180117906481357976412244183059045689528850177305392232150388496418433381, 276059800723093241955436213631228286278244405674958825309255705536747903714759430442316347489039855216978739009553955129275787669262314323622023302885024886088756374757981913878926489238654625742068257587891464579862627362004298027532294783023608550354154526908716)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_55 : ∃ k : ℕ, (k ^ 55 * (k ^ 55 - 1) - 1).Prime :=
  rowFromCheck 149 55 8 390 (40974220711598485075198238298585297387535480544047659736300010203649365632607825931970740519758415275429121765482130701622825973765329072734149897255681599194307979898495548722408912780272328634479750085540371291050851976782273687944627461, 80110101979870946296420631774829736050945010196881742204685501720514435825375699502747637601048285092169843931992864729323437594526260250107128760258069750813016923119840230881807971289919235549004057998989772256263306886236259081270382495)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_56 : ∃ k : ℕ, (k ^ 56 * (k ^ 56 - 1) - 1).Prime :=
  rowFromCheck 13 56 4 204 (2052133623342185529872422208118211938235029815188631171248411800810553221111387930474343401319886313813821360686651405477519, 27231310250869368643576432632232004383316607919552203606386958759690231525828398197634808851644727104591222327478746665859237)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_57 : ∃ k : ℕ, (k ^ 57 * (k ^ 57 - 1) - 1).Prime :=
  rowFromCheck 5 57 3 131 (30052275641126848811636926599342889677004722405966890868778697869102242198934903, 20581625465550560194925820497233822553504048177585268357358703215609191189647418)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_58 : ∃ k : ℕ, (k ^ 58 * (k ^ 58 - 1) - 1).Prime :=
  rowFromCheck 1613 58 11 608 (742892931189274616302202140618768518236912063301023919573293960099457394165439070785745968169157404963902948484575407561904021653401160732671258655919717539742098178516392996655652129777344899551469110636702653253001931726567990514547757026446309415702844217284784762125977727558934353183145724006623418150950263962903205658952359892271309648012724728218344809784644667911, 578146333688801633890687389266640043732497666417525724469373290155752858612456266510645564900673694567613525618369084158012879988229124857312735456560643796871129646787316494112492567282231035033157056237940105026021628118602902092119563731160370754106482552561578637972298736638872446231051019203042557658285128783240647627406063942477571650256217427902184225783511786386)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_59 : ∃ k : ℕ, (k ^ 59 * (k ^ 59 - 1) - 1).Prime :=
  rowFromCheck 541 59 10 527 (26259378446370671737133512294167616953346411731123742012082772016014431147536384243222325810483318462363343445067191406422765773117600358527533317625415072829924021952040952898953523423316621420520398042653658276536854128364049960238942099600123205633086289933923709413422655284135379747455935742771966199220578824876293881, 167366047370450018641138936834354380603282146596408563945170864071863526969346653775358732003113397196076449401316339310755798743823540626685800416980927325733526225751918669538258532764939954735960126885065164700794170546305513601541305793216318098810734677427373468454188798052876754581207259877916686521387239692060879)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_60 : ∃ k : ℕ, (k ^ 60 * (k ^ 60 - 1) - 1).Prime :=
  rowFromCheck 701 60 10 558 (41633033633991518984497275473761405876433001263445791843542599805384231112668814086434423026083452406046756226867415187990996774657022033389472194349514506527518398384245618350809042602315566597549833421562902953522648430935188110207750047037872274693186609571903478542402780468348274883686891120604080573315351937033257862434807506902861614, 281879171049757060633682808596662440183135725090460913057884895113577882754848848732759937806911480571186593245108584053966443358609464660502160298021341024894457831744314902263839814079787470354033843363025277940661768158181656025908785162915045041223706657335174394104030955269755523302083070178734454147281248847914567735582856556331203528)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_61 : ∃ k : ℕ, (k ^ 61 * (k ^ 61 - 1) - 1).Prime :=
  rowFromCheck 61 61 6 356 (7720108282709782898632783664533601220452813354912920453523530341082531991714373575112707168874808518630658138063648358099961841655632016358335455373401088549434372177228814368530987677857769365695557828074039534007893, 59192524796993980349823003721856383405797846726278693455015435028736441974292679544959796547874697111589495124378204443542081652359316598174095099295514391535976175968572216735393032734931256105662619678318926842605351)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_62 : ∃ k : ℕ, (k ^ 62 * (k ^ 62 - 1) - 1).Prime :=
  rowFromCheck 17117 62 15 858 (247422870856003924470259956663250579388042240524866320410900303917943762803496635513437932665687786671852183922144653068852397103968132521120694115610402967764620949361703795633675251279699839404325041117913107879266408493223089978700221425100234717473351510520926154765993355758891844205848067339171318506682255732286179093789600921149898618404388361844630888035550665082539028752534156110435730447277029692158749199120841844414142482051141678983026595163954809360556234681008927375038250816297467186544913585001311634087365, 576210529166278602007692702163449388839031607561567252996258165255589884356142347630137938449653407785489131658312805493255250958144309436385475780058925040148489042996549848513392555238819516503671025556612355598928438914794747997864272626173479434227467748612211100551360497708792760813076415678225494098033819144287446594581421194271919249665995195515444805663226433863985591131855264925861115660758427890970487869566201729272849538849320267870065502490519986470948821811936866969129925652868048949510263622174333676476690)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_63 : ∃ k : ℕ, (k ^ 63 * (k ^ 63 - 1) - 1).Prime :=
  rowFromCheck 193 63 8 471 (723168680208880710978591631816109423073230385014244824034679329656024287691695525970685265189004448776852938367723670580630094618929040440835161784177594394976201375292022223772555341889714260107407043705040147944611626382633359009934344926866281117678673462350088814288757707808524509724, 207218090369712543012880958824412351640947605401734667829679927595017543763607750080828378200403542901164539998634359020877458524706448339622138424450229411598027336104466381229794970520912330658798262931108720638925058613179122747974260325135402672422975858955279805829505044400316311185)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_64 : ∃ k : ℕ, (k ^ 64 * (k ^ 64 - 1) - 1).Prime :=
  rowFromCheck 2129 64 12 697 (519223434165411299284097982852846950661122651968858928351295054857626932853765623866479680645520588423332770518682370422108841907122023247841388290035197009523323128485463114018558518773731478257498990982768770881403210929852798383260284751990842024224951059901674735390808325219289649039950434559772562847746723488395362785329092201871268319424614074673283176122148509407702668309541473706776973927449015716599703295290095894, 36833184517582251227629517221148877275004622612105314502356051150203144453210519848831945121063379504830223281805790088531421499744521075352840671264449150243691849361570612214754643090983662536750647438943994910453638618541371234836712085352628947949393487483539267076354380970102119378584999374878096386747106902555067931555046958275557418007147025868053919860781462659586631982066376996123909540837888082418031514228192740)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_65 : ∃ k : ℕ, (k ^ 65 * (k ^ 65 - 1) - 1).Prime :=
  rowFromCheck 8681 65 14 838 (23101720665184095658439117907868269118689007202150476436640970065272873297749372508621897920640304843899111856531355312279925865984809529766994725844278653778086410910709646464885158486001386536132859216068747829612815911412636775173491124310774270464122063692020352721154803295438082136883458189446477518801920350069037757772079500165328641014364657702064197069810141978047211296218062316332143686671849877969556051965415106619672595216146429879812113709223129160969788157934222591284178425410148362883832452080, 77232653712371324607014839459355628730099351816815727927358555653385727754701744165100706100843919714242076347539676455718160312672377785571779578447667146319482833392318807526378178038044372680024621813655427639710724038496344844123490724518706375873296316241493574648501866868283612832742575479153559429853738843435241024915229274867005284597706763457377142623048917645483169117919590588030129035186393693792015277849600859985386853147000027651268870671285648908659219791320819503124146415914427665415563331980)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_66 : ∃ k : ℕ, (k ^ 66 * (k ^ 66 - 1) - 1).Prime :=
  rowFromCheck 1009 66 10 649 (1884738332933138339850267317697173089295042900433904724109103672495823000895533102473903656584273377027992325039571068526311269660687248329973834835661524510480300936754227313417967077941322614414423271357849410037387461585641870377665224000611134160600886528399320970859775569668374001360048688167117389586784119065186006214610097350972596298282141820551462944846859016803701730219284652537178118, 1069773090628782119565755394810237081978335717125411388482465889832744218844853469496991363517059521404239934405092293415140490568889568107270889061389238282719002665584923846174066094581297721189466364168441838762417302258675119827762869546544595366891602723769722233160834128688963443308851251394372049471137561296032685708410798574232737934089184966904115012493988877759576876562541357244596708)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_67 : ∃ k : ℕ, (k ^ 67 * (k ^ 67 - 1) - 1).Prime :=
  rowFromCheck 7793 67 13 854 (12833131032598307706971390012417340203786185085444008943362415535299488512992026970868711029287188716392014694203180310442834446037971120033094801952338320429464491078656199426223888336277317584738300106401758697451544962500156178251872659645815448561132557442586704711934350305312951098457940664959806198546002006152222190562026659975242834546212837933194701534370373707439663658561301926020914850848409004669340890994338755687027473773934020867628105921930417843913843450358852538063285697240999009783278963322700501597, 303536494249977464966036546108580057880019640407184244590683800162833347872057486182064370019912771847136431439232211972382613497698859117998349888945437448473037505909741151072733059389653401191825674756864265597364741134812137840673594609362536162734299019551974933444131934601474111959810927244709484111701150351881414642656881756058910057525781577923688487711070200295130002788265591747328072988225452262218446377874111167774602626641987771520121992505238625047026120391435640361867863361317804198268286118087085189378)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_68 : ∃ k : ℕ, (k ^ 68 * (k ^ 68 - 1) - 1).Prime :=
  rowFromCheck 1021 68 10 670 (11190744169723152538167640436654052201288915826521940536798352842478453179980370510019205710992171458958514910594690690669720102836959467712802268517523974913184816876900700483317244221573609009936039980028657642747869994827454163590743869041105064120283270306645282732082105539692658609541009143923557107921871226883913201285178821789402947432588727472662781602047689143281724330562235851991203445622652233627, 9394098907344098356958291434344638149429284115396506575335954977713700942833156612137732267938895631817335577387310211205605480390642878357577878748190142629356981506342903338575192655446077286487570642007259971363971226439911928737879055490577046988932545302284572878963062253856754661008545684527199278349027053233022899578988230512235053894057283695550396196621201643620693176953338641204843356967431038075)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_69 : ∃ k : ℕ, (k ^ 69 * (k ^ 69 - 1) - 1).Prime :=
  rowFromCheck 3181 69 12 792 (2114441508330317218364331730989364323828659008694757529761646820695294741156398869576592894277285934691520701256900266126110848796284263837595762162646784746777404776118266407842977166630247656085829978883301399814004871567113117713127227371181684709547219682158488887201133567812552885245328559939231091205786968209852380447519763695247595717990430549419663993119730792837100497584348187223234194640013842411698918912456063888725607203440970650760275171254225815514099199639546320912, 195878837621546943479249990702593435039101176378854681761110763599207037137722481279356355200552761874163384409169822491991642382319474627835392350099553086495554215477782673155504759129993116806107824915471204611114401794773174462694437579588015744199689930237764729639389887347519855970209729357279686202961327856284439717820027559046518115417796713399698455884137395545096941855825688775180194447543452636041168434173945721741642650490830497744162198885757344430400048582647008378)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_70 : ∃ k : ℕ, (k ^ 70 * (k ^ 70 - 1) - 1).Prime :=
  rowFromCheck 1453 70 11 725 (25813471191327770951053360037294637829825567424217679584873872521797037568326030968205749714566188620168828818250846268969710472054248855029025783672615626233769824123320117513775331453244741963496318348387416308590726287222735172130805786229018586488313282603628176462903999061236870961954260497943854686299849394989689315967301499653235445853626376209618877971409407048798722752260479925520543260142584515588217238436664009199988422687603356, 38793925577434080832373917210207018370844646462405514140431539772727692936809538445991476286362329789575482195665370017851226575951859751613257633563439983328879260520872850853609669334233833553491967527449243865343591989962222616159227551815651292162609640773755582999842054628602946800201823982017952724819091572356789984706786564206167782021068926279291138303076006540416433981923155522018710198146191893565899525800514480324078971758980856)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_71 : ∃ k : ℕ, (k ^ 71 * (k ^ 71 - 1) - 1).Prime :=
  rowFromCheck 7193 71 13 897 (36512102659602048761137872932400967774523917186278862794688282870670591940042108868522664819899380102237176692806617528955366364069496466159776808427320269748681137620133845125410809531952413538785791283172274658028906169040171653598382364160065578751193522370971132331946626595515109796032153560931180553119727182162424313269950380376751311520497115515070397515824124847256205224612391712901248396080397090559205781733543664737744394100219139707885606531913266615108777450606676289069573192133368517733694433273370436991673107786587788665224893853, 32356017668636321663176464677421713367138233857930972208964945269318402000013182306034217656170641820018413912962962152441500207525301921166902344913560239903249537947611653384673544593186506103713168300795785523869916543841053150926362850236709937231385938474166162601971067126789029239643501909648248785739568478806345346393679355673276610351015729672960763299328626787323012990088552999289651431640885855819374398839865677086095527397774351610095954954427587620067427578891077277231948937044472215125309186312060642201420956964447180713578728236)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_72 : ∃ k : ℕ, (k ^ 72 * (k ^ 72 - 1) - 1).Prime :=
  rowFromCheck 197 72 8 542 (1287282838703730659675369534284785469074531214470332782330063332586932295178385160679082180197312240267538895884683044431832478061378526563483093850192516184779828164630212368543450388377666679348874416644835561627811036492606604973234765202829387278195193311082373605203181579620981448918411113934042539933647923871980339355915988, 1303918647263333684908850509163874660070025770603503394485126346333278122551023476620186967343622440455593463294563481881800001155880541667204749839230143483815930939536558533495950399357943021746426884186679983682407624368058661888392475780579864521915568634749039328150927305707504181627041703510784193212573815634388660957974167)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_73 : ∃ k : ℕ, (k ^ 73 * (k ^ 73 - 1) - 1).Prime :=
  rowFromCheck 1097 73 11 728 (327088635816552188927275637812810600932458263781516031826126665167923921678332267876498743208055353368067027911507351872480887379073505706100524988616334458619490100705563862987104727847900590955775786264987017324871117382835225098517388780276704182277052088629683489905320061170472352322154814828561803502712946865746234918663569816175148968994765678960668261516850607625165289031619156901767846005740847213419778375023632944167549942109949443, 339325620015216456644547078658406471106126425806618298197375547438531572246475689665359364112743324407046970521397514323201108321465936739123446208409916018808663145579723527955906101767143280648923414829189498647273913495098180489007387028996878921687727213234184439042293846168530779648526811454123523642888801102451030446145417338013414989250773250299696166051974624161471132657705960469970608151083652487072896825942013131645346987736988248)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_74 : ∃ k : ℕ, (k ^ 74 * (k ^ 74 - 1) - 1).Prime :=
  rowFromCheck 929 74 10 720 (15808825913930602207071045815276083188690190673685274149166303176623805564679322907221690306143226337352797244358482659071967382291722014765083097127256391592547426294712323642540491634728986530178908354281161804741627466335488262965508755590182361937004916643132637264308163608737484146433324094395297323464589569654534946031845097488265830963282369565285293271051542862977397234947800119588625227198259626824285561748603667351946620362627, 1437947607517858734424492576100183901392407022433421728233192360960565664690799293456927391017992859028303102554806485585836094515700796520426198842850200007256423157700125071691745428759981195857710718755125166884265006022570726609547788740959935360747716923173727419484408187872745757294436259422964755200080612092048290248657303435682834178439901744800737036210100190224034189229786127478005143989734407124113571642294671429409328130365)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_75 : ∃ k : ℕ, (k ^ 75 * (k ^ 75 - 1) - 1).Prime :=
  rowFromCheck 6961 75 13 945 (2172550512656667837386153595316683706918656433636086321578817448997456975063461310109066247496277597785461713607606274225639233055384746758888526296087546626659986213311012392353799019056752923685622718221877455977134532391769334560246475106611215283483076248153371636996282303441678818253474243409641001374339679130178778260715853094945544254961490722957277258256922968497647510738088071140668646754200039504564225954853469778608439104049459422440429047983411119257584860719120316053843447027169028351339980857241100854322515403000454547776405301602068868936515907370822584443, 1650988849902843946951874260331408727973474339408158967151483381165457532410629051707650427820161281198801167084352316066132702974753895945809448636731908671554433216490430154968028369188151178121938835712468306601941802766770317170187895995963332096379718000456291120406470244638624364100705591518820565983537793658345916960136385408666326060381737425846839161423731711765993641603652754676150453688453535542537979060763010676862804696214386988338207049259400942389616240737298680472980109112478236520434931647897067887783511992240818332359237441673497278982570914882379879453)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_76 : ∃ k : ℕ, (k ^ 76 * (k ^ 76 - 1) - 1).Prime :=
  rowFromCheck 2909 76 12 863 (12836496495392214089779606202278525610619689611625678882074027937966028069209179655071927950200217256702917207679772732841893133403453363399585303219545416039624430891561873616877470450547364682791904685456922838377251596567479651536578076436292467910114775972255631534479990983856745553318389824518655875539330319660380774857978672155027905487026273323596318794851337022616528957142055760187829426718891486312078604460643059062566064505253433568793576824158512806208023940097960737500709884303970340888296603685928353701765445, 13354275091109326163105448046963739761301818328546249810798012449925650368112797709696797031834909052984472166512798557703374204799150048485372863648474032513171756033417539776206974092949382526891380311501612594313784313288890723363758556724686784736318605103134597797559849603854581946114194069467603954818374281260863240199081063549177679356460070430355549127599329104457527549890334970520956155930653118092692074372751860712173483686121058043781392241227011765862414427641728600765845075890576423675126290958681740817247799)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_77 : ∃ k : ℕ, (k ^ 77 * (k ^ 77 - 1) - 1).Prime :=
  rowFromCheck 1721 77 11 817 (1899356359884987866250190035107035383224753793322304681383895457875108664980784821747325158116171018081050745390995126035990616843536834178972812093780474444323197738000537427636478672440386247198416662191552065146667707456925358075488291263443182383177793501434617730340096515960236983699945382697156999761784746924443069668250220923558919176182099000743731884898323569823884425165578219791511149420377524138857389135455802075703997634795192895226506514832327304943345429674640693378172225691684390, 1442004888343311070970335517138505520502700534012364514248181224685346161590299029639240803100555342442771228836006896427012640403205696362091325097526318913355341656168476543707223622876333767469828018375641784259830201451842933439983164416703653699699563783935410296849655607450228604634433044928862483930183294797254056284471172852466202986828643055777040393314149088932945193383811480885947078298153319657217079526319724576518378751248886510134538660118355027518978725655875080806188506946795352)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_78 : ∃ k : ℕ, (k ^ 78 * (k ^ 78 - 1) - 1).Prime :=
  rowFromCheck 7481 78 13 991 (13598343748542007519995861259284067996809663414885165463489389612435187288473846732539065344188830771838595371821917146889138733015313395413703112255554255529671206345779425079669427096394558502275175132012830279177449082744133386434046202508788590075716841244265496892025391484599714991023280023694561875552266917195430993856043883718702154896761495739945493500882896730013200000358214422012945656163333891360235839719573400072635704384907521487214451049492125377444436757321838638973487414561834493032570536948160451262790390139101614820570350934855937709534388781102467268655490273254126476442242255773, 5225200772352271353834106844864481016395161391230591558657739552493002370946958469675736207688148206747879503164842857952149982616781429748522242630079688779213891222317351540465660212972988492368010433299625705851968711599987481657105907964043616707425166000347708717163968773704049911856616455987786319482179544207809027232690480543754887359147056197097206512776603334655069814356682934234630673406685417174256453747479804573406624706903046413720654401409383152543185081004020455968483713918364206797782455469286434346752504376412696615857434162707622471356401456996932839681687573473951239173170740514)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_79 : ∃ k : ℕ, (k ^ 79 * (k ^ 79 - 1) - 1).Prime :=
  rowFromCheck 4813 79 13 955 (55728111643073185057901810285971033233221175217316090986007852232434999694910902638284446495019100768160191751888473125270670103925224457938342608302602741624418825283354567102956306089403429504820702602398587487151033416055214054734433102416696551112261009396871923779660338120808118505521750115396339149942776300956962178723293242046423543308856019626695147520791877355528067943050465311385739860916186849589179087548965194600171549698381766587213425577180294489297993118595125440049993740267878104808559987478373655668635654436086922449137212778520186626848677050863726974811626, 57624935290032208570371930494205288208912591582004975387591960436130556134132979314413451190031598630103515117664198690867711487226951896692896123844986566398626210160720933386888370593864385662431210783156206608606320111632325090535495508073983102042001344978529007236985774609804226504890303625192609316826498249085970807464642031593202942788407689510635370552010382402249389427734504129195280389685640992688329622277204260610014969081719910958857738189965686303636904177079225979497104473932471445839721153446415893318666659879020842293968504555455393051666155952677331856605093)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_80 : ∃ k : ℕ, (k ^ 80 * (k ^ 80 - 1) - 1).Prime :=
  rowFromCheck 2477 80 12 891 (396362917719447604378282921677248200350032711631011009749169667182438769743046218453595248088173645337755497842078624414675937390319120108407890490094242435359908451138991264843270045125427203642893755243287186573384398730217690403222883159669575202820098445615957444312205795468918964524036621154450347083416765116498732903081267362312732421688662871393643890993411029766135202846984612203106563351953208669505667372399607304339254123618387427039438408300694152881957725410292802743766631114856892969590683873796762493072490800007568212447489, 228176371555287723032917382937323045010310834029243520078752591261406390479104985616067230661014323720623815529906575400763978598324905320037288385344382767135006446860451161970602750418207476725508825737671256005841654546203535967204555298610762181009479319425404116545076210537150660626319176793321510435652637258099216256626312688561410100513269506112403802155660475013020171574804360060728563751629575187913517266069107829414606830134474672690980378638208400707838783835772343087728810878513864895254525156499461141158099269710868371648549)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_81 : ∃ k : ℕ, (k ^ 81 * (k ^ 81 - 1) - 1).Prime :=
  rowFromCheck 2137 81 12 885 (56326535846387852845051381471689384099538353180785761340469825938561303366763946415720057443525845897612057851768456665165439588812077570108999287756763696602423956269498097022400221901847636905699908755748552381371697971408499920496856120342527241626348123972217302048053735169884326223242469621624814357417126011587460406905291717769377613722070293164245207104666164109735204267266883978710554186615367041812604333212089215512315965127151256864506154897503786057083287912403240587048253096373749962243986736642655390814479275065469719498, 266919208752961039807807893695220978541336026503422358569642747362780093829781907281380395657120693967995159471610008977965181190556535008527250774351657961619048101007378997724756264109049537112588236617347739656514810468714950110613732937563323750624164689701798304773859367326322668490582486509439443903562078024943968372488135855567327809776877680483268516864291074176312836924297328533559330020863523990028513471542838031218462371036641762345771477896452282869029854002147120998465877494540977953069901718564894764803640711072645588621)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_82 : ∃ k : ℕ, (k ^ 82 * (k ^ 82 - 1) - 1).Prime :=
  rowFromCheck 6073 82 13 1019 (286897285931492322751029113248874215569734629683388334009572545147807571128663497688508531377345255921638983089239580848698435900749941266045897891079525333196661932044138863663032440336485089812694134061038635828714196936163825692034599737098851841925623848877099555219106651914064943765775016731066356179012672506813877861424790079281631146819741715943102732673240228729145584577769387141493034166205347958436864071880588863558793145991884898330303960783210533442201223716268637127359881501055791110695649538570723089700135130451828419243150982055969132039868449597855407182960216299196319716085865539064220045081154274, 300485818966845611441447437398336998198374350422295003004560293041445602666429409774796778912743032869201285003286988271341142093719005876356635776609596496974863481575060135514687876069597308096057812093291201986080390915546865736000451160913266181366689216707330204230588798463843014825197184255578646180385395428078221150934336912699824059935159101892357055461500006470371656137594888519227266616376237592300104291892288975867206718697444574148069711731621625246795293046767409136795964593113382828664497327716923010105402466064903962180229042733823157966419434762057597637093788389701984315494767204440597143415158791)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_83 : ∃ k : ℕ, (k ^ 83 * (k ^ 83 - 1) - 1).Prime :=
  rowFromCheck 1801 83 11 887 (58977016413634939198598121235301119045816999181473202101765566634155759832011609202585501539733819662764915186567642638532424889571871804838561369210937523412569807250734772934200560129134959000586539386173191030190434811284158544333422769874359387726102984596617529498697014026943387734210651997457483799455764363744932267479560229524278266989752773260206939009269563238774669533736883194095131786130254925969016068697225575926224495026224334464168785772205946112504017086308171549558497921776510429043450149837126389419301948104912996890, 1168945482599606328390352195664868108701494604685574677662476292743201183066758127008080692040970190256932303427294237787660701882714765330805373319613331501988510476634524973892666206983357063121972166864984776003478350888275072197004645260707414991426001697363236820953686242924977494805373686230503403753070226372130888941223562207758185887543792093447506037042499211800555760810973126168854998645841946168724076402174964769819797992618581013155733272588768733704564581262974655676475043387780737932930340740213101935103792945953036976000)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_84 : ∃ k : ℕ, (k ^ 84 * (k ^ 84 - 1) - 1).Prime :=
  rowFromCheck 457 84 9 734 (215082047903537551994329645368444392783932692643330962101840280990656899609005377332575921956561331005316358043901229258700327673014586104785255396214410575700606908272101638871056133042242490996538918605572619565833859844400510503935843948904193078408176527548311316788442285967086033564605107954729438683648415297651203093593161029428819038940162943232080489455728687207153141204697234776566391674218916219660626572296118850576106659438603503527, 725697869774032099954713816948883558430864467270157263974149463706881262358759919451354182272646105456643984122737566924809484994275780723767768748042635331623742487920280401541621492144335998605664219132279378824112109578178370885895263958089733232745522481073075765623025171821965056306105552560443355584505632849233711984536388942854160946680497670875447833385615924542436161860869220180875876344717586642079526540798400016830964932394062415186)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_85 : ∃ k : ℕ, (k ^ 85 * (k ^ 85 - 1) - 1).Prime :=
  rowFromCheck 3821 85 12 1000 (129950563304555177553988834813190351348848811434032810429408306076422157799332935544610827854716015809367139507311965777494371630524500873528212581905233513464693049990286763193898498172209289555299731374195823107865855829386924761402497653759389807833963268491134491051629317204254882030220023520293965709904559213390563427755586609540833768717750844383836066347469775103880270899195774015761874179035188622575796731168303845386908298880226475043848919028133899584063475392971881469994806591206541747670956217345376948793965751648448147819104461738913898366569989027780858611000697274836682032674321352953340, 360523560955239944924920618007802708211275013599072825589996615938945483875052466519477655939054668787241255602077701274973177256953480375760134146673897844307218213480488051431552528622470688923454204810461565959276024113501773664260146724351667043943921002249927680252710490343952835339405115124677388351069948427351839278381844250923738640690772272947295040615767449714922065010909233730420203377418642456745306636439467508882928825407118056599368381802714813910916690971620927121036769306274182891361535869994825883823132959633724347234451618206291009982699627449230068831626152324984594350557214483799131)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_86 : ∃ k : ℕ, (k ^ 86 * (k ^ 86 - 1) - 1).Prime :=
  rowFromCheck 4621 86 13 1035 (1626327915043994959763388664617469699779822997169151861901002778213425523298444242984327308037751338208270300392173534997215205750386432336618923394544639375069340110242299214606443063303855249447589966391049078597414258486359631576477827258933371672210266779618646737120842929376921953773521885820180086225664897156725362131175544862493910639291065944357207732733218035107289037210108153484698090875355773743798792923327801580679024326034003016731577280925871284427799264348557942895780986798530925623932169761811175109547165565827534120379830408200885754991515999517680624068575148346671897966527815014777543146406169282076148436, 673076322662956142001373478278876401582196342790820955939301035743849281886354636082136827238772416992761075704848965314925427967348710740359534886760184469494463082636479973892189926023472824025000202129039722036432568066916048030398098132565056746221988833669425519913784402245759162913180777650934295728609931234325345613268640718866531768668772161097426357379474030285604311501286583114767987956572086047576940053468721368694917274714458457752099937145195234598675599232156094965424693537987198980398350284493645294311216367723998900282507297790829565086486866143134524541115057849719558499820783751977158161097057453673990906)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_87 : ∃ k : ℕ, (k ^ 87 * (k ^ 87 - 1) - 1).Prime :=
  rowFromCheck 5813 87 13 1076 (724314085893238618285896954161323980261644441046425606987300289975601947889427708882667757441226026203888708743213888803028543365273826337574155292495710464167102704309805467008904324037299988939645501063135429938125882141424544767202205244694463303109899280168834295892052425268811980758910773826403915368859741163535311606962297241782733170060361688611282142836118856957617564088125259342956591451380705081627846179791512925423610358634403737877242777591059199916501155046045421607264790778883930750511756987348565085255350908026574871919865911802140460030193414487202809233031401218688911383073883636033697557215649391863100154511052802902641450843617, 377179191038452563482375443066550066362406037008328184838087197351500504469559145155709537126986811211079233318986158222681626727800208524342673561247678584015582531456978534708785403304367273557865532001260018163242926380166951653931902234681022236949337743053733733918204796342482772156692632573742702687842742714791977837262592436816877988139073607009842479306283254975943764298158616704663083303773256326790908282275681642414657910677298167642876981433709214442303312249400885808499677315709812661291280593338809853124123234373310702808216994111447905451968244452528985151889023176082552499931953983896988065357885829291279793227215189274188788118391)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_88 : ∃ k : ℕ, (k ^ 88 * (k ^ 88 - 1) - 1).Prime :=
  rowFromCheck 13421 88 14 1193 (1732465521488673628711555630470248217017427780331051667889779046970616280509195878595440815464258056159714823659626429023035740757777858958300623008069255687346419284607401418628591854439025065644807440984523446291850138816935586414109137755583658030867689541205613666459383082938226459393914065293848636522872057947821648695329347999804036849303101418910873742003862770025973385777589568458213904949287016547674080873699344042883455083058850618660357150395172692579376793241757610436292851570014598215409755406036028600251764722586329645227620798163500721523817284283645919400697079642188571453259416077778935477920448773392340048502258731440059883286563037026286159859877516540259089693847467860653305660616466627137153670225, 1037125621131498124810375207342636037471474233753597515679918380689708617879939571848676274492626450296937786356525159146275421803435068519292587780741368731516271911909671441804750267391500288940732271262090175114043090942918275765344479660162174326271498481592038029569608811833071533229036316658906370438929075223828041697381601887755660661446302511517085975487397763329271122030728737601671635080145696361938952481937126099263963811699654377422562172377615348309719971757893819925362031767744165476643263667314624677167270534700796111257070176887239288569858072465696488421527697614934692820972578865550395805393167483292488884832459598529540734447915434022174895942854944412342437973820009554338962391937942986791330877008)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_89 : ∃ k : ℕ, (k ^ 89 * (k ^ 89 - 1) - 1).Prime :=
  rowFromCheck 7541 89 13 1134 (304682884138249896933147169669850783736438703803941701909532340357866677053063081801942714471970398740423726884104895491252487616576373700983463574210677719491586485011532100400590848433866906628137995700612946563735788027529390434334895714808355235054523911059471669423876178548915968585229245859485775540722133781800375910895311577259206579618174437839574238602465785830383147617081440488067660502342615581097097852987536980263166836449609151718999134512568892449407002611968944402711666102102088888499865032672863768729584344751427436561527850873617701178516310236385089166506640980779637548491457706294504954137172203465832141925393455769030379243284373276033692096915288258746208830251, 462265804124223206208727094053373119856895854033062046903933931888831873357354560460226181470375452703195792984877989857735977971541709045012254968486465936495365133268356067698682768603033805049702630049594120280555842852929832350320060659411571130167399351558756575563452228612188100845876341158370192194879301986912566997908467476430633440025449052652684646407663659047974714840503723878714090848287586453848116527694177136550540064044495796114336201157158839339159495514703518527101575049976322785365801448850640532445809441662481260947127079729431352096460828972026535533333284456218524570737523664705083320316960778026771696613010759155503981906068644554542998422625556480419450055425)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_90 : ∃ k : ℕ, (k ^ 90 * (k ^ 90 - 1) - 1).Prime :=
  rowFromCheck 5273 90 13 1101 (4494841070684462879750942992654346158322264773035005847140741045142707043758718072304598822323769795011160644804604789786929993299535337294887352355374919018678446116522600998488040466308495052829898446319072989876815165793952139789972566929363590577227810809587923396217022746109137742431165642169534189932169067878931542676041877843844560505951391099715363182070112814326950383950130074839192124657055814284679413971622988030265840577945726094903528047028205821326134598930518235519662196324291464468804008808875632971640874786940801556005475062665100050948349865089799710882164514923859427089972304186501482377264066423127263624708939930501554374421701833261565877076, 2508621618143399057752573682064027398982275991423908517471593786665589523835786433792894804589033541484573409781314690555132718673111073600051889927599074585990921976968887434361559350445873552378585734800514996772768344660880789550540807491539318135949906839182225297401870171264701040838569714142914778873736235699317722371468034779278739907345132588219018353157540484138685578025903216230027879918345410016795602464838434133287811274612544004987609471585605316518101910920835095708058990637855950830343368787572051436351314899706376683710977011935757015245845402724023274174863066779965340556065896551242460540482844547537817916551425524735776665178792243425716354233)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_91 : ∃ k : ℕ, (k ^ 91 * (k ^ 91 - 1) - 1).Prime :=
  rowFromCheck 1289 91 11 930 (77908013361615662244009438465559852236775275711405112997658230097856979356484842012058173231268968125996685788305996565200687281548749028033849466983096313414170620468351544601772694816618452749222889711240625247752060560497157392333471594634392422245386617956496089131116961002818405085926986389260607468709960973952842979460654748028706418053338737752466253384668892124693614781767933964426634721897824793601215888768872359326396553919966806741650645400892103963446399900944658107512707039928368920772785603873489730209608714156031054334145846838081664449653517717, 100954587374133514412080008485057559288701318147589929572363807604902321832006025075908845995050279597668446023172106160217134652654638045631072087671121678715618033203806870857489605649620901050213247913231093522230682979450416300574357624775496596939065023402191583770701792855510471304127893044296434464334390807076601112296438515401552975527444797796784783264926168633418973208548989711460690568177904279754046474843417619112197634123650240648228972597530822139890413034242873778632945198064403283610429594377147728154985916013362538529761797846973923494065708467)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_92 : ∃ k : ℕ, (k ^ 92 * (k ^ 92 - 1) - 1).Prime :=
  rowFromCheck 19961 92 15 1300 (19597959202357954362744269618073048835408629705019780443032224104098670805527161062820572023895046204010305163899192237991580916524268651772327298776231443340763628946752777431523741478930916962054112751141105139491066950418788759008897448886093170744668269218262593317472164687287625310785986122241127361364397574010094272682548034587246119300945816218844726871720577187316796508758741684329823449056866152561360510398500266016229019987357572678043514848083787987841762601017152628426615044689479804696693832451768302046576991150745321702498898461659415346252208683780580895879105438824083245274443283158230502325932518491528882263517227168061600669052514598983503255014412753018528315989691245516081472311606331310700808310375731687292377347452265972922411488098592410527321524867564794826, 80869101521959142000130339419780655576159800004926069681034965047816160439947668780908475430254681507864727050855940228330471953289432157116627578396728629438236384881028502815403174742684419488386266942634548908594754222644446291403457359188176631123631442267978457694265883723880186040612223725426792736554844744881518914812089483972601378364840884181129392505072241187818122897309348136581575065590445134839735631352801137075977169399676448767802602425619863303222644754673539644773510941604105305133026427667728881102595742082198615435093540837106564841569418012759128210300099716444503264287660840164302327690382586662037391946508434156550422706622379751814061930625862577088077308554014221010464273094201727112638936045582022536461773051908302408180780794822522814797813841117361728451)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_93 : ∃ k : ℕ, (k ^ 93 * (k ^ 93 - 1) - 1).Prime :=
  rowFromCheck 281 93 9 749 (207305333949162997305091749371481127300860136534313397609170852722669594548502028143373990603874700723767541244656956517966171703571650549980775428610494212760674478573139179537792636688223540008751469998011765288063572658363380552380069230005934927651188257956087390020282211510656459628354070125390589779252440878328468631825557142396476420805574427505509942536460104994252548177167161322093822175114336348521702310252376240193706727387130759731941844658, 47014461969940756968786195367594134800548601488119833374767723640315103672142375621800757018563883799493894235449429652954963417680551637405051294660816855363233121401952304435594900308718365237704401018425891221227634305768214341836310748483282255789155929961669570909336322409761473256410786935746545532936351143844880508120077073796026118160531767048256550960504324435615480272774912469220635531480053728866362907670299390607780269245228946150656960195)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_94 : ∃ k : ℕ, (k ^ 94 * (k ^ 94 - 1) - 1).Prime :=
  rowFromCheck 3109 94 12 1080 (189904098071102527294605773586940044305979839948735660318947575046081572838578622629026935917222207414120025888001843462564308771505714657089085893440380116319796032548506485109483825845817497895782782294856806066358293368732612029079955650605781555473198755052759184646757109657785569510567353487654975195111620896969541665042552606787926169797011466137050567752284066731030574464687324676694919175121404119842119251049249198731438479210691986400442028643257218449896304008534956598749821591090817575334610766813280966809538033199163379288518335940472455162533342797509451873524535761602338745652743173507751464634078556011474006550100951870127129907188702, 207092932590284930948081547515261684448779505592458582224542344692329620665503783723004624660787707514170478906371459720049659613741368782235343831154692177219180850891684336186396303203109833456612482893805914369397226813143997198607757534065905042648352006176097031218888731580333201299710872823862027816317642144307550347977107046336266384361061862440717844672559048645342348966268641481008875193158455462232940845516365667671219642322985570466700937172098976404001215035249711802308656129270608224908959193744680508563146026990638849794663924377939744487568422941675755295108607045090970927917385952541101398680439492354423113096746233597045555480280270)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_95 : ∃ k : ℕ, (k ^ 95 * (k ^ 95 - 1) - 1).Prime :=
  rowFromCheck 1553 95 11 997 (835050607928079880436768447294318031917371321703195290533287995547588298394154102701696440599180689595520745675493784351112254490022301551478575836999515220347476394020041860115785591296914447560018893074586093572544769932329037359235676872840439706316971535330895071411847520564497515808775198739613715531202451121464153337417768239464528625916991509074223856957854506979511126533211843372376324340219538836706758206316300039715026381227162511808945868412395388081104116365956535278120694037216491429613733843185451913064011708949904660143423945285711599802870583444118647917624534217844787139757339246325, 831394378444933746770019420223947217756092717874817004123917720540921864830263454684555012373534844439486712716109865003780678458488514422817443458430374564509192275840020274905274816963516059474035459281164638161355954268986392540856154628530939665525025288124178886865492663454603900139080438410817302706298494230073241351057686742522431380999207122574648006718543663882856936929858290135508929286575028285930515836705515371806736230075275847148498595687199548013425411861645615922786690688940661838174444397131802534301603116037618279811961814156818044470205705746858333683588291256378202678504544204780)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_96 : ∃ k : ℕ, (k ^ 96 * (k ^ 96 - 1) - 1).Prime :=
  rowFromCheck 349 96 9 803 (7812780385538582719411857604073774866134066522938064369688496643817579212650648501222871180847082476947112522555772989768137478422167244433802407517625786863191077981719716270512551870740460507762263430516714843896075878170995488182838797097449512054060436511893483999316790449634912826407741796751222480981639946275609458194278866067866284363971638497403670684173364902113811859879735984886841532054396638484428859195620678771037227361389564839124661186339481633246678152217393832476578, 147452464163909582783666077060326646296036499519370051083008113679569359846866513420937261181696488198322539567877839243073059976239803545424820391827714489187518807888806013118656423521882773603276330639030360232831313703628284383226699051143178894467039228537553638503131124163573935550882994103452648256809664948309625583383002108599453890765377761463651934822547188330258998990477812812366484884404686722693672721181021202950389017794164714230837959586019167038122823651664532748718100)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_97 : ∃ k : ℕ, (k ^ 97 * (k ^ 97 - 1) - 1).Prime :=
  rowFromCheck 709 97 10 910 (4503279562414082341778218011423466535941792727615116867329267866107395183111385287732629215462873031876148895618147854244155948344667702738862456784169974870302113298186560753286332767210082202118694299166507312536410101519958794261472781906680141908041319191192518298270722551198347710901956790029977288877986780808966061616003192509684576349726135548007762089815978868626886716274352824291960154647319132525885996250826460961916314149612775901497770224235282067710691156837195266985187142905174330365581564878752121987214708683537993232579284855080114, 855218695662267708086766316757203156143738074234085478919966800051145710380818166355274168360364150504944583389681165986351873627803977003757303493472017466635382358114352508204936181176570528085231633891400764775504478086884813234592735144220155189548561853946802613073830779417838706889038446217218301156240523944903313140883387772601450593516211351760017577159039301832790992578884350436257161312440490991120690005014065050445612741874681811540476220015589410085915616271610964389172541437898288442902109706072147956282238057239251252802296638948063)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_98 : ∃ k : ℕ, (k ^ 98 * (k ^ 98 - 1) - 1).Prime :=
  rowFromCheck 641 98 10 905 (7742149742623150435280748460906653458293091497963639947682618307521785625890833170979062397595714707531631556857836594322418722696329964203614232133312486834297954965340549082866901234219448421441432535064610703660962447923570120430773462773747933351592373815311885642244118789123648257092370842879931648525078957016930807984007862546152675046089847225896824799376514511123830957032770072998085909988625277572454253006172322786320899189720508289837449459324089031726982875925421319301469750498413654842455002690492150295886241938617040881648406026555, 5877575418827257302534447318436286013856984463851538123068072105238227949340472522127843866512694584789163181812071763058998480958047560117730759282700682779336528180238708814643118039614339389542506491891518868056726503360693227346167247098977403986106330021884689574017151575707316090689563907830974870445871529450386922852635106704455436494997658932399113361389998337202751639108111178710681020088478645988470843647272999310102156397496496636031698421961250820449969170649787059890160560450458642437235694786266260965853329696500867645726722561246)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_99 : ∃ k : ℕ, (k ^ 99 * (k ^ 99 - 1) - 1).Prime :=
  rowFromCheck 5849 99 13 1227 (61957280422254967413586542955857136392524231344222498618562047134288036614546704049568277894189148378411447456489302561364322510930250655345410955993378855808393439292288874507030275460077942919723197166385970307616757780237422386339144092028364507099414026532825290946290423880186318831443357680595467320662852246824566645997741989732377780631294720906103210538184185315689306878955096095876791056780263852998455403650292015116001922787517896542574350933193243078032578526651641742446761018776937435102918713770345677383819104971413171864920533357509720562288048074875014952635401595176238628817410080293043992386154137607842452065261629050237366932895983429500713348926749043282662577131075022337398268127102014796775587655592717708049769002751, 574665221669500435285837609449507773144416741854668872485843394171766291708155678009435280964327599247901127145685553206196639792061402130455429801027366222872920714284913942978691051150949536581152776108446852498901023290916308364181565453639981186522711907702214953834928621497339343738128626598382959792906616942924006272882672380764158550121165710005992682818075948559629043212095177748446023909110960569931248238483142039387889028016623033187350619699725106658869092320763865522862947227705666746880193303087368922535868911127733369310579559309058607307194436511509104421630237211427963044904675985271108943233393822145654332733208151671928342939925104776097040323983946458507855980999829763116361616755498392693255167610837125246775880312)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem row_100 : ∃ k : ℕ, (k ^ 100 * (k ^ 100 - 1) - 1).Prime :=
  rowFromCheck 229 100 8 777 (955891125117197344143740615231026289618500483794280275027271741358942677344386920454452746698112285136922322435023961374823251486072600771503797112265296535366495706580082511637823412892030597766519778605263554611547064694367167826510727051830646575891681475396068546001869294616726958949195288541220563990379059366583468915729527806262436377129845744690321291974388411831904345125842215123357651470654125693762006966464613022381289427794775653017341433774318205642939409, 5966456767740300413285213201156703462402487040610402562053092093599535821558010216088540015173090758066585160168878997304556423071781045038124679151023842768766332292212328021318433201041806827278601941881360207578300533611921726054831738654930037664864515794997236889449985521688952865509799526553651634752893643358367726353954503177708395092958240776604984423899038766655858167069076414204735942122703754644392291725829319614739472991296327374282926646383108823934927686)
    (by norm_num) (by decide +kernel)

set_option maxHeartbeats 10000000 in
theorem certified_range (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 100) :
    ∃ k : ℕ, (k ^ n * (k ^ n - 1) - 1).Prime := by
  interval_cases n
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66
  · exact row_67
  · exact row_68
  · exact row_69
  · exact row_70
  · exact row_71
  · exact row_72
  · exact row_73
  · exact row_74
  · exact row_75
  · exact row_76
  · exact row_77
  · exact row_78
  · exact row_79
  · exact row_80
  · exact row_81
  · exact row_82
  · exact row_83
  · exact row_84
  · exact row_85
  · exact row_86
  · exact row_87
  · exact row_88
  · exact row_89
  · exact row_90
  · exact row_91
  · exact row_92
  · exact row_93
  · exact row_94
  · exact row_95
  · exact row_96
  · exact row_97
  · exact row_98
  · exact row_99
  · exact row_100

end A101406

theorem OMA.solution : OMA.R_oeis_a101406_R1.H1 := by
  exact A101406.certified_range
