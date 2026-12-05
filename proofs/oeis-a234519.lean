import OMAStatements.S_oeis_a234519

/-!
# OEIS A234519: n ↦ sigma(n)^(1/n) is injective

Whole proof of the conjecture that k(n) = sigma(n)^(1/n) takes distinct values at distinct n ≥ 1.

Outline. A collision m < n forces sigma(m) = t^a, sigma(n) = t^b with a < b < 3a/2, hence
sigma(n)/n > 2R/3 where R is the product of the primes dividing sigma(n). On the other hand,
sigma(N)/N is bounded in terms of the prime support S of sigma(N): odd primes with odd exponent q
have q+1 S-smooth (Euler product bound exp(U/2 - 1/6), U = R/phi(R)); odd primes with even exponent
q have a cyclotomic factor 1+q+...+q^(l-1) (l an odd prime) which is smooth over the primes r of S
with r = l or r = 1 mod l. Their reciprocal sum is bounded either by a Mertens estimate plus a
Rankin tail (large R, and a cheap kernel scan for R < 3000), or by an exact finite enumeration of
the smooth values below a cutoff plus a Rankin tail (the 173 small residual R). The radicals
2, 3, 6 are handled by squarefreeness and the reduced exponents of the collision.

Credits. Built on the route and many checked lemmas of our earlier agent t3 (account MattGaiser):
the collision reduction, ratio bound, abundance and tail lemmas, and the squarefree argument for
supports inside {2,3}. The explicit Mertens upper bounds are from @chris01-dev, PR #4205; the
divisor-sum geometric parity induction follows @rickmanelius, PR #21521; the smooth-number Euler
product bound is related to @santiemanuel, PR #1124.
-/

open Finset UniqueFactorizationMonoid

namespace A234519C

def Gc (l q : ℕ) : ℕ := (q^l - 1) / (q - 1)

def bs (l M : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo _ => lo)
    (fun _ ih lo hi => bif Nat.ble hi (lo+1) then lo else
      bif Nat.ble (Gc l ((lo+hi)/2)) M then ih ((lo+hi)/2) hi else ih lo ((lo+hi)/2)) fuel

def powsAux (r B : ℕ) (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih c => bif Nat.ble c B then c :: ih (c*r) else []) fuel

def pows (r B : ℕ) : List ℕ := powsAux r B (Nat.log2 B + 2) 1

def smoothList : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | r :: T, B => (pows r B).flatMap (fun c => (smoothList T (B / c)).map (fun x => c * x))

def tdAux (n : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih d => bif Nat.blt n (d*d) then true else bif Nat.beq (n % d) 0 then false else ih (d+1)) fuel

def isPrimeTD (n : ℕ) : Bool := Nat.ble 2 n && tdAux n n 2

def boxQs (l : ℕ) (T : List ℕ) (X : ℕ) : List ℕ :=
  (smoothList T (Gc l X)).filterMap (fun M =>
    bif Nat.ble (Gc l 3) M then
      (let q := bs l M 64 3 X; bif Nat.beq (Gc l q) M && isPrimeTD q then some q else none)
    else none)

end A234519C
namespace A234519C

def qadd (x y : ℕ × ℕ) : ℕ × ℕ := (x.1*y.2 + y.1*x.2, x.2*y.2)
def qmul (x y : ℕ × ℕ) : ℕ × ℕ := (x.1*y.1, x.2*y.2)
def qsum (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldl qadd (0,1)
def qprod (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldl qmul (1,1)
def lnLow (r : ℕ) : ℕ × ℕ := (Nat.log2 r * 6931 * r + 10000*(r - 2^(Nat.log2 r)), 10000*r)
def tailFactor (l r : ℕ) : ℕ × ℕ := ((lnLow r).1 + 2*(l-1)*(lnLow r).2, (lnLow r).1)
def tailUB (l : ℕ) (T : List ℕ) (m : ℕ) : ℕ × ℕ :=
  qmul (14143, 10000*2^m) (qprod (T.map (tailFactor l)))
def boxUB (l : ℕ) (T : List ℕ) (m : ℕ) : ℕ × ℕ :=
  qadd (qsum ((boxQs l T (4^m)).map (fun q => (1, max q 1)))) (tailUB l T m)
def expUB (x : ℕ × ℕ) (N : ℕ) : ℕ × ℕ := ((N*x.2)^N, (N*x.2 - x.1)^N)

end A234519C
namespace A234519C
def Tl (ps : List ℕ) (l : ℕ) : List ℕ := ps.filter (fun r => Nat.beq r l || Nat.beq (r % l) 1)
end A234519C
namespace A234519C

def facAux (fuel : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun n _ => [n])
    (fun _ ih n d => bif Nat.beq n 1 then [] else bif Nat.blt n (d*d) then [n]
       else bif Nat.beq (n % d) 0 then d :: ih (n/d) d else ih n (d+1)) fuel
def fac (n : ℕ) : List ℕ := facAux (2*n) n 2

def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

def maxL (ps : List ℕ) : ℕ := ps.foldl max 0

def Oterm (ps : List ℕ) (R : ℕ) : ℕ × ℕ :=
  bif ps.contains 2 then (3*R - (ps.map (fun p => p - 1)).prod, 6*(ps.map (fun p => p - 1)).prod) else (0,1)

def twoFc (ps : List ℕ) : ℕ := bif ps.any (fun r => Nat.beq (r % 4) 3) then 2 else 1

def finalOK (ps : List ℕ) (R : ℕ) (x extra : ℕ × ℕ) : Bool :=
  Nat.blt x.1 (128*x.2) &&
    Nat.ble (3*twoFc ps*(expUB x 128).1*extra.1) (2*R*(expUB x 128).2*extra.2)

def T1 (ps : List ℕ) (R : ℕ) : Bool :=
  finalOK ps R (qadd (Oterm ps R) (139,200)) (2*(Nat.log2 (64*R*R) + 1)*6932, 10000)

def Klist (ps : List ℕ) : List ℕ :=
  (List.range (maxL ps + 1)).filter (fun l => Nat.ble 3 l && isPrimeTD l && ps.any (fun r => Nat.beq (r % l) 1))

def Hbox (ps : List ℕ) (m : ℕ) : ℕ × ℕ := qsum ((Klist ps).map (fun l => boxUB l (Tl ps l) m))

def Tbox (ps : List ℕ) (R : ℕ) : Bool :=
  finalOK ps R (qadd (qadd (Oterm ps R) (Hbox ps 5)) (1,4)) (1,1)

def valid (ps : List ℕ) (R : ℕ) : Bool := Nat.beq ps.prod R && ps.all isPrimeTD

def checkR (R : ℕ) : Bool :=
  Nat.blt R 4 || Nat.beq R 6 ||
    (valid (fac R) R && (!nodupB (fac R) || T1 (fac R) R || Tbox (fac R) R))

end A234519C
namespace A234519C
def chk0 : (List.range 500).all (fun i => checkR (i+0)) = true := by decide +kernel
def chk1 : (List.range 500).all (fun i => checkR (i+500)) = true := by decide +kernel
def chk2 : (List.range 500).all (fun i => checkR (i+1000)) = true := by decide +kernel
def chk3 : (List.range 500).all (fun i => checkR (i+1500)) = true := by decide +kernel
def chk4 : (List.range 500).all (fun i => checkR (i+2000)) = true := by decide +kernel
def chk5 : (List.range 500).all (fun i => checkR (i+2500)) = true := by decide +kernel
end A234519C

namespace A234519Bounds

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem sigma_mul_le (a b : ℕ) : sigma (a*b) ≤ sigma a * sigma b := by
  by_cases ha : a = 0
  · simp [ha, sigma]
  by_cases hb : b = 0
  · simp [hb, sigma]
  let s := a.divisors ×ˢ b.divisors
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hs : (a*b).divisors ⊆ s.image f := by
    intro d hd
    have hdvd : d ∣ a*b := (Nat.mem_divisors.mp hd).1
    obtain ⟨x,y,hx,hy,hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    apply Finset.mem_image.mpr
    refine ⟨(x,y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩, Nat.mem_divisors.mpr ⟨hy,hb⟩⟩, ?_⟩
    exact hxy.symm
  calc
    sigma (a*b) ≤ ∑ d ∈ s.image f, d := Finset.sum_le_sum_of_subset hs
    _ ≤ ∑ p ∈ s, f p := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = sigma a * sigma b := by
      simp only [s, f, sigma, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem mul_sigma_le (a b : ℕ) (hb : b ≠ 0) : a * sigma b ≤ sigma (a*b) := by
  by_cases ha : a = 0
  · simp [ha]
  let f : ℕ → ℕ := fun d => a*d
  have hs : b.divisors.image f ⊆ (a*b).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left a (Nat.mem_divisors.mp hx).1, mul_ne_zero ha hb⟩
  calc
    a * sigma b = ∑ d ∈ b.divisors.image f, d := by
      rw [Finset.sum_image]
      · simp [f, sigma, Finset.mul_sum]
      · intro x hx y hy hxy
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hxy
    _ ≤ sigma (a*b) := Finset.sum_le_sum_of_subset hs

theorem collision_reduced_bound (g a b t : ℕ) (hg : g ≠ 0) (ht : 0 < t)
    (hab : a ≤ b) (hm : sigma (g*a) = t^a) (hn : sigma (g*b) = t^b) :
    a * t^(b-a) ≤ sigma b := by
  have h1 : a * sigma g ≤ t^a := by
    simpa [Nat.mul_comm, hm] using mul_sigma_le a g hg
  have h2 : t^b ≤ sigma g * sigma b := by
    simpa [hn] using sigma_mul_le g b
  have h3 : a * t^b ≤ t^a * sigma b := by
    exact (Nat.mul_le_mul_left a h2).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (sigma b) h1)
  have he : b = a + (b-a) := by omega
  rw [he, pow_add] at h3
  simp only [Nat.add_sub_of_le hab] at h3
  have h4 : t^a * (a*t^(b-a)) ≤ t^a * sigma b := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h3
  exact Nat.le_of_mul_le_mul_left h4 (pow_pos ht _)

theorem sigma_ge_succ (n : ℕ) (hn : 2 ≤ n) : n+1 ≤ sigma n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hnmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  have hne : (1 : ℕ) ∉ ({n} : Finset ℕ) := by simp [show 1 ≠ n by omega]
  rw [Finset.sum_insert hne, Finset.sum_singleton] at h
  simpa [sigma, Nat.add_comm] using h

theorem sigma_sq_bound (n : ℕ) : sigma n ≤ n^2 := by
  simpa [sigma, ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_le_pow_succ 1 n

theorem square_lt_three_power (n : ℕ) (hn : 4 ≤ n) : n^2 < 3^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 3^n = 3^(n-1)*3 := by
        conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
      have hs : (n+1)^2 ≤ 3*n^2 := by nlinarith
      simp only [Nat.add_sub_cancel] 
      rw [hpow]
      nlinarith

theorem sigma_le_three_power (n : ℕ) (hn : 2 ≤ n) : sigma n ≤ 3^(n-1) := by
  by_cases h4 : 4 ≤ n
  · exact le_of_lt ((sigma_sq_bound n).trans_lt (square_lt_three_power n h4))
  · interval_cases n
    · norm_num [sigma, (by norm_num : Nat.Prime 2).divisors]
    · norm_num [sigma, (by norm_num : Nat.Prime 3).divisors]

theorem sigma_lt_three_power (n : ℕ) (hn : 3 ≤ n) : sigma n < 3^(n-1) := by
  by_cases h4 : 4 ≤ n
  · exact (sigma_sq_bound n).trans_lt (square_lt_three_power n h4)
  · have : n=3 := by omega
    subst n
    norm_num [sigma, (by norm_num : Nat.Prime 3).divisors]

theorem sigma_proper_multiple (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    sigma (n*k) < sigma n ^ k := by
  have hpos : 0 < sigma n := by have h := sigma_ge_succ n hn; omega
  have hexp : k - 1 + 1 = k := by omega
  by_cases hn2 : n = 2
  · subst n
    by_cases hk2 : k = 2
    · subst k
      decide
    · have hk3 : 3 ≤ k := by omega
      have hs2 : sigma 2 = 3 := by decide
      have hlt : sigma k < sigma 2 ^ (k-1) := by
        simpa only [hs2] using sigma_lt_three_power k hk3
      calc
        sigma (2*k) ≤ sigma 2 * sigma k := sigma_mul_le 2 k
        _ < sigma 2 * sigma 2 ^ (k-1) := Nat.mul_lt_mul_of_pos_left hlt hpos
        _ = sigma 2 ^ k := by rw [Nat.mul_comm, ← pow_succ, hexp]
  · have hn3 : 3 ≤ n := by omega
    have hs : 3 < sigma n := by have h := sigma_ge_succ n hn; omega
    have hpow : 3^(k-1) < sigma n^(k-1) :=
      pow_lt_pow_left₀ hs (by omega) (by omega)
    have hlt : sigma k < sigma n^(k-1) := (sigma_le_three_power k hk).trans_lt hpow
    calc
      sigma (n*k) ≤ sigma n * sigma k := sigma_mul_le n k
      _ < sigma n * sigma n^(k-1) := Nat.mul_lt_mul_of_pos_left hlt hpos
      _ = sigma n ^ k := by rw [Nat.mul_comm, ← pow_succ, hexp]


end A234519Bounds

namespace A234519Rpow

theorem cross (x y m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (x : ℝ) ^ ((1 : ℝ) / m) = (y : ℝ) ^ ((1 : ℝ) / n)) :
    x^n = y^m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have ex : ((1 : ℝ) / m) * ((m*n : ℕ) : ℝ) = (n : ℝ) := by
    push_cast
    field_simp
  have ey : ((1 : ℝ) / n) * ((m*n : ℕ) : ℝ) = (m : ℝ) := by
    push_cast
    field_simp
  have hpow := congrArg (fun z : ℝ => z ^ (m*n)) h
  have hx : ((x : ℝ) ^ ((1 : ℝ) / m)) ^ (m*n) = (x : ℝ)^n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ex, Real.rpow_natCast]
  have hy : ((y : ℝ) ^ ((1 : ℝ) / n)) ^ (m*n) = (y : ℝ)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ey, Real.rpow_natCast]
  rw [hx, hy] at hpow
  exact_mod_cast hpow

end A234519Rpow

namespace A234519MultipleReal
open A234519Bounds

theorem proper_multiple (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    (sigma n : ℝ)^((1 : ℝ)/n) ≠ (sigma (n*k) : ℝ)^((1 : ℝ)/(n*k)) := by
  intro heq
  have hkpos : 0 < n*k := by positivity
  have hcross : sigma n ^ (n*k) = sigma (n*k) ^ n :=
    A234519Rpow.cross (sigma n) (sigma (n*k)) n (n*k) hn hkpos (by simpa only [Nat.cast_mul] using heq)
  have hpow : (sigma n ^ k) ^ n = sigma (n*k) ^ n := by
    rw [← pow_mul, Nat.mul_comm k n]
    exact hcross
  have hbase : sigma n ^ k = sigma (n*k) := Nat.pow_left_injective (Nat.ne_of_gt hn) hpow
  by_cases hn1 : n = 1
  · subst n
    have hs1 : sigma 1 = 1 := by decide
    simp only [hs1, one_pow, one_mul] at hbase
    have hs := sigma_ge_succ k hk
    omega
  · have hn2 : 2 ≤ n := by omega
    have hlt := sigma_proper_multiple n k hn2 hk
    omega

end A234519MultipleReal

namespace A234519RatioException
open A234519Bounds

theorem no_two_three (g t : ℕ) (hg : 0 < g) (ht : 2 ≤ t)
    (hm : sigma (g*2) = t^2) (hn : sigma (g*3) = t^3) : False := by
  have hbound := collision_reduced_bound g 2 3 t (by omega) (by omega) (by omega) hm hn
  have hs3 : sigma 3 = 4 := by norm_num [sigma, (by norm_num : Nat.Prime 3).divisors]
  rw [hs3] at hbound
  norm_num at hbound
  have ht2 : t = 2 := by omega
  subst t
  by_cases hg1 : g = 1
  · subst g
    norm_num [sigma, (by norm_num : Nat.Prime 2).divisors] at hm
  · have hg2 : 2 ≤ g := by omega
    have hgm : 2 ≤ g*2 := by omega
    have hs := sigma_ge_succ (g*2) hgm
    rw [hm] at hs
    norm_num at hs
    omega

end A234519RatioException

namespace A234519RatioGrowth

theorem even_base (k : ℕ) (hk : 5 ≤ k) : 9*k < 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem odd_base (k : ℕ) (hk : 4 ≤ k) :
    (3*k+2)^2 < (2*k+1)*2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show 2^((k+1)+1) = 2^(k+1)*2 from pow_succ 2 (k+1)]
    have hpow : 0 < 2^(k+1) := by positivity
    have hlower : 9*k^2 + 12*k + 4 < (2*k+1)*2^(k+1) := by nlinarith
    have hpoly : (3*(k+1)+2)^2 < 2*(3*k+2)^2 := by nlinarith [sq_nonneg (k-4)]
    have hmono : 2*((2*k+1)*2^(k+1)) ≤ (2*(k+1)+1)*(2*2^(k+1)) := by nlinarith
    nlinarith

theorem grow_b (a b : ℕ) (hb : 3 ≤ b)
    (h : b^2 < a*2^(b-a)) (hab : a ≤ b) :
    (b+1)^2 < a*2^((b+1)-a) := by
  have hs : (b+1)-a = (b-a)+1 := by omega
  rw [hs, show 2^((b-a)+1) = 2^(b-a)*2 from pow_succ 2 (b-a)]
  have hbnd : (b+1)^2 < 2*b^2 := by nlinarith
  nlinarith

end A234519RatioGrowth

namespace A234519RatioGrowth

theorem large_gap (a b : ℕ) (ha : 9 ≤ a) (hab : 3*a ≤ 2*b) :
    b^2 < a*2^(b-a) := by
  let k := a / 2
  by_cases he : a % 2 = 0
  · have hak : a = 2*k := by dsimp [k]; omega
    have hk : 5 ≤ k := by omega
    have hb0 : 3*k ≤ b := by omega
    have hbase : (3*k)^2 < a*2^((3*k)-a) := by
      have hkexp := even_base k hk
      have hsub : 3*k-a = k := by omega
      rw [hsub, hak]
      rw [pow_succ] at hkexp
      nlinarith
    have hclaim : ∀ x, 3*k ≤ x → x^2 < a*2^(x-a) := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact hbase
      | succ x hx ih => apply grow_b a x (by omega) ih (by omega)
    exact hclaim b hb0
  · have hak : a = 2*k+1 := by dsimp [k]; omega
    have hk : 4 ≤ k := by omega
    have hb0 : 3*k+2 ≤ b := by omega
    have hbase : (3*k+2)^2 < a*2^((3*k+2)-a) := by
      have hsub : 3*k+2-a = k+1 := by omega
      rw [hsub, hak]
      exact odd_base k hk
    have hclaim : ∀ x, 3*k+2 ≤ x → x^2 < a*2^(x-a) := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact hbase
      | succ x hx ih => apply grow_b a x (by omega) ih (by omega)
    exact hclaim b hb0

theorem small_a_large_b (a b : ℕ) (ha : 2 ≤ a) (ha8 : a ≤ 8) (hb : 20 ≤ b) :
    b^2 < a*2^(b-a) := by
  have hbase : 20^2 < a*2^(20-a) := by
    interval_cases a <;> norm_num
  induction b, hb using Nat.le_induction with
  | base => exact hbase
  | succ x hx ih => exact grow_b a x (by omega) ih (by omega)

end A234519RatioGrowth

namespace A234519RatioFinite

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem finite_cases (a b : ℕ) (ha : 2 ≤ a) (ha8 : a ≤ 8)
    (hb : b ≤ 19) (hab : 3*a ≤ 2*b) (hc : a.Coprime b)
    (hle : a*2^(b-a) ≤ sigma b) : a=2 ∧ b=3 := by
  have hfinite : ∀ x ∈ Finset.Icc 2 8, ∀ y ∈ Finset.Icc 0 19,
      3*x ≤ 2*y → x.Coprime y → x*2^(y-x) ≤ sigma y → x=2 ∧ y=3 := by
    decide
  exact hfinite a (Finset.mem_Icc.mpr ⟨ha,ha8⟩) b (Finset.mem_Icc.mpr ⟨Nat.zero_le b,hb⟩) hab hc hle

end A234519RatioFinite

namespace A234519RatioAssembly
open A234519Bounds

theorem excluded (g a b t : ℕ) (hg : 0 < g) (ha : 2 ≤ a)
    (hab : 3*a ≤ 2*b) (hc : a.Coprime b) (ht : 2 ≤ t)
    (hm : sigma (g*a) = t^a) (hn : sigma (g*b) = t^b) : False := by
  have hab' : a ≤ b := by omega
  have hbound := collision_reduced_bound g a b t (by omega) (by omega) hab' hm hn
  have hp : 2^(b-a) ≤ t^(b-a) := Nat.pow_le_pow_left ht _
  have hlow : a*2^(b-a) ≤ sigma b := (Nat.mul_le_mul_left a hp).trans hbound
  by_cases ha9 : 9 ≤ a
  · have hlarge := A234519RatioGrowth.large_gap a b ha9 hab
    have hsq := sigma_sq_bound b
    omega
  · have ha8 : a ≤ 8 := by omega
    by_cases hb20 : 20 ≤ b
    · have hlarge := A234519RatioGrowth.small_a_large_b a b ha ha8 hb20
      have hsq := sigma_sq_bound b
      omega
    · have hb19 : b ≤ 19 := by omega
      have hfinite := A234519RatioFinite.finite_cases a b ha ha8 hb19 hab hc hlow
      rcases hfinite with ⟨rfl,rfl⟩
      exact A234519RatioException.no_two_three g t hg ht hm hn

end A234519RatioAssembly

namespace A234519RatioReal
open A234519Bounds

theorem ratio (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (heq : (sigma m : ℝ)^((1 : ℝ)/m) = (sigma n : ℝ)^((1 : ℝ)/n)) :
    2*n < 3*m := by
  by_contra hbad
  have hgap : 3*m ≤ 2*n := by omega
  have hn : 0 < n := by omega
  let g := Nat.gcd m n
  let a := m/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hma : g*a = m := by
    dsimp [g,a]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hnb : g*b = n := by
    dsimp [g,b]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
  have hab : a < b := by nlinarith
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by omega
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a=1 := by omega
    have hm_g : m=g := by simpa [ha1] using hma.symm
    have hb2 : 2 ≤ b := by omega
    have heq' := heq
    rw [hm_g, ← hnb] at heq'
    exact A234519MultipleReal.proper_multiple g b hg hb2 (by simpa only [Nat.cast_mul] using heq')
  have hc : a.Coprime b := by
    dsimp [a,b,g]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hcross := A234519Rpow.cross (sigma m) (sigma n) m n hm hn heq
  have hp : (sigma m^b)^g = (sigma n^a)^g := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm b g, Nat.mul_comm a g, hnb, hma]
    exact hcross
  have he : sigma m^b = sigma n^a := Nat.pow_left_injective (Nat.ne_of_gt hg) hp
  obtain ⟨t,ht1,ht2⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hc.symm he
  have hm2 : 2 ≤ m := by nlinarith
  have hs := sigma_ge_succ m hm2
  have ht : 2 ≤ t := by
    by_contra hh
    have hh' : t=0 ∨ t=1 := by omega
    rcases hh' with h | h <;> simp [h, Nat.ne_of_gt ha] at ht1 <;> omega
  have hgap' : 3*a ≤ 2*b := by nlinarith
  apply A234519RatioAssembly.excluded g a b t hg ha2 hgap' hc ht
  · simpa [hma] using ht1
  · simpa [hnb] using ht2

end A234519RatioReal

namespace A234519Integrated
open A234519Bounds A234519Rpow

theorem reduced_of_equal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n)
    (h : (sigma m : ℝ)^((1 : ℝ)/m) = (sigma n : ℝ)^((1 : ℝ)/n)) :
    ∃ t : ℕ, 0 < t ∧
      sigma m = t^(m / Nat.gcd m n) ∧
      sigma n = t^(n / Nat.gcd m n) ∧
      (m / Nat.gcd m n) * t^((n / Nat.gcd m n) - (m / Nat.gcd m n)) ≤
        sigma (n / Nat.gcd m n) := by
  have heq : sigma m ^ n = sigma n ^ m := A234519Rpow.cross (sigma m) (sigma n) m n hm hn h
  obtain ⟨t, ht1, ht2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Nat.ne_of_gt hn)) heq
  rw [Nat.gcd_comm n m] at ht1 ht2
  have hsig : 0 < sigma m := by
    have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, Nat.ne_of_gt hm⟩
    have hs : m ≤ ∑ d ∈ m.divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hmem
    exact lt_of_lt_of_le hm (by simpa [sigma] using hs)
  have ht : 0 < t := by
    by_contra hz
    have htzero : t = 0 := by omega
    have ha : 0 < m / Nat.gcd m n := Nat.div_pos (Nat.gcd_le_left n hm) (Nat.gcd_pos_of_pos_left n hm)
    simp [htzero, Nat.ne_of_gt ha] at ht1
    omega
  have hg : Nat.gcd m n ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n hm)
  have hdiv : m / Nat.gcd m n ≤ n / Nat.gcd m n := Nat.div_le_div_right hmn
  have hmg : Nat.gcd m n * (m / Nat.gcd m n) = m := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hng : Nat.gcd m n * (n / Nat.gcd m n) = n := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
  refine ⟨t, ht, ht1, ht2, ?_⟩
  apply collision_reduced_bound (Nat.gcd m n) (m / Nat.gcd m n) (n / Nat.gcd m n) t hg ht hdiv
  · simpa only [hmg] using ht1
  · simpa only [hng] using ht2

end A234519Integrated

namespace A234519RadicalBridge

theorem bridge (m n sm sn t a b R : ℕ)
    (hm : m < sm) (hratio : 2*n < 3*m) (ht : 2 ≤ t) (hab : a < b)
    (hsm : sm = t^a) (hsn : sn = t^b) (hR : R ≤ t) :
    2*n*R < 3*sn := by
  have he : b = a + (b-a) := by omega
  have hpow : t ≤ t^(b-a) := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < t) (show 1 ≤ b-a by omega)
    simpa using hh
  have hmul : t*sm ≤ sn := by
    rw [hsm, hsn, he, pow_add]
    have hh := Nat.mul_le_mul_left (t^a) hpow
    nlinarith
  have h1 : 2*n*R ≤ 2*n*t := Nat.mul_le_mul_left (2*n) hR
  have h2 : 2*n*t < 3*m*t := Nat.mul_lt_mul_of_pos_right hratio (by omega)
  have h3a : 3*m < 3*sm := by omega
  have h3 : 3*m*t < 3*sm*t := Nat.mul_lt_mul_of_pos_right h3a (by omega)
  have h4 : 3*sm*t ≤ 3*sn := by nlinarith
  omega

end A234519RadicalBridge

namespace A234519RadicalReal
open A234519Bounds UniqueFactorizationMonoid

theorem collision_mass (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (heq : (sigma m : ℝ)^((1 : ℝ)/m) = (sigma n : ℝ)^((1 : ℝ)/n)) :
    2*n*radical (sigma n) < 3*sigma n := by
  have hn : 0 < n := by omega
  have hratio := A234519RatioReal.ratio m n hm hmn heq
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  let a := m / Nat.gcd m n
  let b := n / Nat.gcd m n
  have hma : Nat.gcd m n * a = m := by
    dsimp [a]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hnb : Nat.gcd m n * b = n := by
    dsimp [b]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
  have hab : a < b := by nlinarith
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by omega
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    subst m
    have hn2 : 2 ≤ n := by omega
    apply A234519MultipleReal.proper_multiple 1 n (by omega) hn2
    simpa using heq
  have hsm := sigma_ge_succ m hm2
  obtain ⟨t,htpos,ht1,ht2,_⟩ := A234519Integrated.reduced_of_equal m n hm hn (by omega) heq
  have ht1' : sigma m = t^a := by simpa [a] using ht1
  have ht2' : sigma n = t^b := by simpa [b] using ht2
  have ht : 2 ≤ t := by
    by_contra h
    have hh : t=0 ∨ t=1 := by omega
    rcases hh with h | h <;> simp [h, Nat.ne_of_gt ha] at ht1' <;> omega
  have hrad : radical (sigma n) ≤ t := by
    rw [ht2', radical_pow t (Nat.ne_of_gt hb)]
    exact Nat.radical_le_self_iff.mpr (Nat.ne_of_gt htpos)
  exact A234519RadicalBridge.bridge m n (sigma m) (sigma n) t a b (radical (sigma n))
    (by omega) hratio ht hab ht1' ht2' hrad

end A234519RadicalReal

namespace A234519GeomDvd

def G (q k : ℕ) : ℕ := ∑ i ∈ Finset.range k, q^i

theorem geom_mul_dvd (q d k : ℕ) : G q d ∣ G q (d*k) := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    have h : G q d ∣ q^(d*k) * G q d := dvd_mul_left _ _
    have := dvd_add ih h
    simpa [G, Nat.mul_succ, Finset.sum_range_add, pow_add, Finset.mul_sum] using this

theorem geom_dvd_of_dvd (q d n : ℕ) (h : d ∣ n) : G q d ∣ G q n := by
  obtain ⟨k, rfl⟩ := h
  exact geom_mul_dvd q d k

end A234519GeomDvd

namespace A234519GeomComplete
open Finset A234519GeomDvd

theorem geom_four_factor (q : ℕ) : G q 4 = (q+1)*(q^2+1) := by
  simp [G, Finset.sum_range_succ, pow_succ]
  ring


end A234519GeomComplete

namespace A234519SigmaFactor

theorem geom_factor_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ Finset.range (n.factorization p + 1), p^i) ∣ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simpa only [mul_one] using
    (Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p^(i*1)) hp)

end A234519SigmaFactor

namespace A234519DvdSmooth

theorem dvd_is_smooth {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    d ∈ Nat.factoredNumbers m.primeFactors := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hpd
  exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hd, hm⟩

end A234519DvdSmooth

namespace A234519GeomBounds

def G (q d : ℕ) : ℕ := ∑ i ∈ Finset.range d, q^i

theorem geom_upper (q d : ℕ) (hq : 2 ≤ q) : G q (d+1) < 2*q^d := by
  induction d with
  | zero => simp [G]
  | succ d ih =>
    have hm : 2*q^d ≤ q*q^d := Nat.mul_le_mul_right _ hq
    unfold G at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

theorem geom_lower (q d : ℕ) (hd : 1 ≤ d) : q^d < G q (d+1) := by
  unfold G
  rw [Finset.sum_range_succ]
  have h := Finset.single_le_sum (fun i hi => Nat.zero_le (q^i))
    (Finset.mem_range.mpr (show 0 < d by omega))
  have hpos : 1 ≤ ∑ i ∈ Finset.range d, q^i := by simpa using h
  omega

end A234519GeomBounds

namespace A234519GeomInjective

def G (q d : ℕ) : ℕ := ∑ i ∈ Finset.range d, q^i

theorem geom_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (fun q => G q d) := by
  intro q r hqr
  unfold G
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left (Nat.le_of_lt hqr) _) ?_
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simpa using hqr

theorem geom_injective {d : ℕ} (hd : 2 ≤ d) : Function.Injective (fun q => G q d) :=
  (geom_strictMono hd).injective

end A234519GeomInjective

namespace A234519SmoothEuler

noncomputable def weight (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem finite_smooth_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (s : ℝ) (hs : 0 < s) (A : Finset (Nat.factoredNumbers S)) :
    ∑ n ∈ A, (n.1 : ℝ)^(-s) ≤ ∏ p ∈ S, (1 - (p : ℝ)^(-s))⁻¹ := by
  let f := weight s
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p pp
    change ‖(p : ℝ)^(-s)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast pp.one_lt) (by linarith)
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp S
  have hsum : Summable (fun n : Nat.factoredNumbers S => f n) := h.1.of_norm
  have hsle : ∑ n ∈ A, f n ≤ ∑' n : Nat.factoredNumbers S, f n :=
    Summable.sum_le_tsum A (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum
  have hprod := h.2.tsum_eq
  simpa [f, weight, Finset.filter_true_of_mem hS] using hsle.trans_eq hprod

end A234519SmoothEuler

namespace A234519SmoothEuler

theorem injective_weighted_bound (S A : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (s C : ℝ) (hs : 0 < s) (hC : 0 ≤ C) (f : ℕ → ℕ)
    (hf : ∀ q ∈ A, f q ∈ Nat.factoredNumbers S)
    (hinj : Set.InjOn f A)
    (hpoint : ∀ q ∈ A, (q : ℝ)⁻¹ ≤ C * (f q : ℝ)^(-s)) :
    ∑ q ∈ A, (q : ℝ)⁻¹ ≤ C * ∏ p ∈ S, (1 - (p : ℝ)^(-s))⁻¹ := by
  classical
  let g : {q // q ∈ A} → Nat.factoredNumbers S := fun q => ⟨f q, hf q q.property⟩
  have hg : Function.Injective g := by
    intro x y heq
    apply Subtype.ext
    exact hinj x.property y.property (congrArg Subtype.val heq)
  let B := A.attach.image g
  have himage : (∑ q ∈ A, (f q : ℝ)^(-s)) = ∑ n ∈ B, (n.1 : ℝ)^(-s) := by
    dsimp [B]
    rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
    simpa only [g] using (Finset.sum_attach A (fun q : ℕ => (f q : ℝ)^(-s))).symm
  calc
    ∑ q ∈ A, (q : ℝ)⁻¹ ≤ ∑ q ∈ A, C * (f q : ℝ)^(-s) := Finset.sum_le_sum hpoint
    _ = C * ∑ q ∈ A, (f q : ℝ)^(-s) := by rw [Finset.mul_sum]
    _ = C * ∑ n ∈ B, (n.1 : ℝ)^(-s) := by rw [himage]
    _ ≤ C * ∏ p ∈ S, (1 - (p : ℝ)^(-s))⁻¹ := mul_le_mul_of_nonneg_left (finite_smooth_bound S hS s hs B) hC

end A234519SmoothEuler

namespace A234519ExpDenominator

theorem inverse_one_sub_exp_neg {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hepos : 0 < Real.exp x := Real.exp_pos x
  have hden : 0 < Real.exp x - 1 := by linarith
  have hbound : Real.exp x / (Real.exp x - 1) ≤ (x+1)/x := by
    apply (div_le_div_iff₀ hden hx).2
    nlinarith [Real.add_one_le_exp x]
  have heq : (1 - Real.exp (-x))⁻¹ = Real.exp x / (Real.exp x - 1) := by
    rw [Real.exp_neg]
    field_simp
  rw [heq]
  convert hbound using 1 <;> field_simp

end A234519ExpDenominator

namespace A234519TailRpow

theorem pow_rpow_half {q : ℝ} (hq : 0 ≤ q) {D : ℕ} (hD : 0 < D) :
    (q^D) ^ (1/(2*(D:ℝ))) = q ^ ((1:ℝ)/2) := by
  rw [← Real.rpow_natCast_mul hq D]
  congr 1
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  field_simp

theorem two_rpow_bound {D : ℕ} (hD : 0 < D) :
    (2:ℝ) ^ (1/(2*(D:ℝ))) ≤ (2:ℝ)^((1:ℝ)/2) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdn : 1 ≤ D := by omega
  have hd : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast hdn
  have hp : (0:ℝ) < 2*(D:ℝ) := by positivity
  apply (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)).2
  nlinarith

end A234519TailRpow

namespace A234519TailPointwise

theorem bound {q Q G B : ℝ} (hQ : 0 < Q) (hQq : Q ≤ q)
    (hGpos : 0 < G) (hB : 0 ≤ B) (hG : G ≤ B * Real.sqrt q) :
    1/q ≤ B/(Real.sqrt Q * G) := by
  have hq : 0 < q := lt_of_lt_of_le hQ hQq
  have hrootQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hrootq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hrootle := Real.sqrt_le_sqrt hQq
  have hsquare := Real.sq_sqrt hq.le
  have hrootmul : Real.sqrt Q * Real.sqrt q ≤ q := by
    have h := mul_le_mul_of_nonneg_right hrootle hrootq
    nlinarith
  have hfirst := mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg Q)
  have hsecond := mul_le_mul_of_nonneg_left hrootmul hB
  apply (div_le_div_iff₀ hq (mul_pos hrootQ hGpos)).2
  nlinarith

end A234519TailPointwise

namespace A234519TailPointwise

theorem geometric_bound {q Q G : ℝ} {D : ℕ} (hQ : 0 < Q) (hQq : Q ≤ q)
    (hG : 0 < G) (hD : 0 < D) (hgeom : G ≤ 2*q^D) :
    q⁻¹ ≤ ((2:ℝ)^(1/(2*(D:ℝ))) / Real.sqrt Q) * G^(-(1/(2*(D:ℝ)))) := by
  have hq : 0 < q := lt_of_lt_of_le hQ hQq
  have hDreal : (0:ℝ) < D := by exact_mod_cast hD
  have hs : 0 < (1:ℝ)/(2*(D:ℝ)) := by positivity
  have hr := Real.rpow_le_rpow hG.le hgeom hs.le
  rw [Real.mul_rpow (by norm_num) (pow_nonneg hq.le _),
    A234519TailRpow.pow_rpow_half hq.le hD, ← Real.sqrt_eq_rpow] at hr
  have hpow : 0 < G^(1/(2*(D:ℝ))) := Real.rpow_pos_of_pos hG _
  have hB : 0 ≤ (2:ℝ)^(1/(2*(D:ℝ))) := Real.rpow_nonneg (by norm_num) _
  have h := bound hQ hQq hpow hB hr
  rw [Real.rpow_neg hG.le]
  simpa [one_div, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

end A234519TailPointwise

namespace A234519PrimeProduct

theorem two_pow_card_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    2^s.card ≤ ∏ p ∈ s, p := by
  calc
    2^s.card = ∏ _p ∈ s, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).two_le)

theorem odd_ratio_product (k : ℕ) :
    (∏ i ∈ Finset.range k, (((2*i+3:ℕ):ℝ)/((2*i+2:ℕ):ℝ)))^2 ≤ 2*k+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hfactor : (0:ℝ) ≤ (((2*k+3:ℕ):ℝ)/((2*k+2:ℕ):ℝ))^2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right ih hfactor
    have hk : (0:ℝ) ≤ k := by positivity
    have hden : (0:ℝ) < ((2*k+2:ℕ):ℝ) := by positivity
    have hstep : (2*(k:ℝ)+1)*(((2*k+3:ℕ):ℝ)/((2*k+2:ℕ):ℝ))^2 ≤ 2*(k+1:ℕ)+1 := by
      push_cast
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (by positivity))]
      nlinarith [sq_nonneg (2*(k:ℝ)+3)]
    push_cast at hmul hstep ⊢
    exact hmul.trans hstep

end A234519PrimeProduct

namespace A234519PrimeProduct

theorem card_le_log (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.card : ℝ) ≤ Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log 2 := by
  have hpow : (2:ℝ)^S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast two_pow_card_le_prod S hS
  have hlog := Real.log_le_log (show (0:ℝ) < (2:ℝ)^S.card by positivity) hpow
  rw [Real.log_pow] at hlog
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ htwo).2
  nlinarith

end A234519PrimeProduct

namespace A234519Mertens
open Finset
lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ p ∈ Nat.primesLE n, p.Prime ∧ p ≤ n := by
    intro p hp
    simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range] at hp
    exact ⟨hp.2, by omega⟩
  have ha : ∑ k ∈ Ioc 0 n, Real.log k ≤ n * Real.log n := by
    calc ∑ k ∈ Ioc 0 n, Real.log k ≤ ∑ _k ∈ Ioc 0 n, Real.log n := by
          apply Finset.sum_le_sum
          intro k hk
          have hk0 : 0 < k := (mem_Ioc.1 hk).1
          have hkn : k ≤ n := (mem_Ioc.1 hk).2
          exact Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hkn)
      _ = n * Real.log n := by simp
  have hb : ∀ k ∈ Ioc 0 n,
      ∑ p ∈ Nat.primesLE n, (if p ∣ k then Real.log p else 0) ≤ Real.log k := by
    intro k hk
    have hk0 : 0 < k := (mem_Ioc.1 hk).1
    have hkn : k ≤ n := (mem_Ioc.1 hk).2
    rw [← Finset.sum_filter]
    have hfe : (Nat.primesLE n).filter (fun p => p ∣ k) = k.primeFactors := by
      ext p
      simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_, hp⟩, hd⟩
        exact ⟨hp, hd, hk0.ne'⟩
      · rintro ⟨hp, hd, _⟩
        have := Nat.le_of_dvd hk0 hd
        exact ⟨⟨by omega, hp⟩, hd⟩
    rw [hfe]
    have hd := Nat.le_of_dvd hk0 (Nat.prod_primeFactors_dvd k)
    have hpos : (0 : ℝ) < ∏ p ∈ k.primeFactors, (p : ℝ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    calc ∑ p ∈ k.primeFactors, Real.log p = Real.log (∏ p ∈ k.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log k := by
          apply Real.log_le_log hpos
          have hcast : ((∏ p ∈ k.primeFactors, p : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
          push_cast at hcast
          exact hcast
  have hc : ∑ k ∈ Ioc 0 n, ∑ p ∈ Nat.primesLE n, (if p ∣ k then Real.log p else 0) =
      ∑ p ∈ Nat.primesLE n, Real.log p * ((n / p : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
      mul_comm]
  have hd : ∀ p ∈ Nat.primesLE n,
      Real.log p * ((n : ℝ) / p - 1) ≤ Real.log p * ((n / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (hmem p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    have h1 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have h2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hpp.pos
    have h3 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]
      nlinarith
    linarith
  have hθ : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hmain : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p
      ≤ n * Real.log n := by
    calc (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p
        = ∑ p ∈ Nat.primesLE n, Real.log p * ((n : ℝ) / p - 1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          ring
      _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p * ((n / p : ℕ) : ℝ) := Finset.sum_le_sum hd
      _ = ∑ k ∈ Ioc 0 n, ∑ p ∈ Nat.primesLE n, (if p ∣ k then Real.log p else 0) := hc.symm
      _ ≤ ∑ k ∈ Ioc 0 n, Real.log k := Finset.sum_le_sum hb
      _ ≤ n * Real.log n := ha
  have hfin : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤
      n * (Real.log n + Real.log 4) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left hfin hnR

-- Sums over primes up to N as sums over a range, convenient for induction.
lemma primesLE_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE N, f p = ∑ p ∈ range (N + 1), (if p.Prime then f p else 0) := by
  rw [Nat.primesLE, Nat.primesBelow, Finset.sum_filter]


lemma rebased (B N : ℕ) (hB : 2 ≤ B) (hN : B ≤ N) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p ≤
      Real.log (Real.log N) +
      ((∑ p ∈ Nat.primesLE B, (1 : ℝ) / p) -
       (∑ p ∈ Nat.primesLE B, Real.log p / p) / Real.log B -
       Real.log (Real.log B) + 1 + Real.log 4 / Real.log B) := by
  have key : ∀ M : ℕ, B ≤ M →
      ∑ p ∈ Nat.primesLE M, (1 : ℝ) / p - (∑ p ∈ Nat.primesLE M, Real.log p / p) / Real.log M ≤
        Real.log (Real.log M) - Real.log (Real.log B) +
          Real.log 4 * (1 / Real.log B - 1 / Real.log M) +
          ((∑ p ∈ Nat.primesLE B, (1 : ℝ) / p) -
           (∑ p ∈ Nat.primesLE B, Real.log p / p) / Real.log B) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have hlog : Real.log (B : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
      simp only [sub_self, mul_zero, zero_add]
      linarith
    | succ M hM ih =>
      have hMR : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
      have hL : 0 < Real.log M := Real.log_pos (by linarith)
      have hL1 : 0 < Real.log ((M + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
      have hLL : Real.log M ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by push_cast; linarith)
      have hA := sum_log_div_le M (by omega)
      have hS1 : ∑ p ∈ Nat.primesLE (M + 1), (1 : ℝ) / p =
          ∑ p ∈ Nat.primesLE M, (1 : ℝ) / p +
            (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) := by
        rw [primesLE_sum, primesLE_sum, Finset.sum_range_succ]
      have hA1 : ∑ p ∈ Nat.primesLE (M + 1), Real.log p / p =
          ∑ p ∈ Nat.primesLE M, Real.log p / p +
            (if (M + 1).Prime then Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) := by
        rw [primesLE_sum, primesLE_sum, Finset.sum_range_succ]
      have hcancel : (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (if (M + 1).Prime then Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) /
            Real.log ((M + 1 : ℕ) : ℝ) = 0 := by
        split_ifs
        · field_simp
          ring
        · simp
      have hstep : (∑ p ∈ Nat.primesLE M, Real.log p / p) *
          (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((M + 1 : ℕ) : ℝ)) - Real.log (Real.log M)) +
            Real.log 4 * (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) := by
        have hd0 : 0 ≤ 1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hL hLL
        have h1 : (∑ p ∈ Nat.primesLE M, Real.log p / p) *
            (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) ≤
            (Real.log M + Real.log 4) * (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hA hd0
        have h2 : Real.log M * (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) ≤
            Real.log (Real.log ((M + 1 : ℕ) : ℝ)) - Real.log (Real.log M) := by
          have hx : 0 < Real.log ((M + 1 : ℕ) : ℝ) / Real.log M := div_pos hL1 hL
          have h3 := Real.one_sub_inv_le_log_of_pos hx
          rw [Real.log_div hL1.ne' hL.ne'] at h3
          have e : Real.log M * (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) =
              1 - (Real.log ((M + 1 : ℕ) : ℝ) / Real.log M)⁻¹ := by
            field_simp
          rw [e]
          exact h3
        nlinarith
      rw [hS1, hA1]
      have e : ∑ p ∈ Nat.primesLE M, (1 : ℝ) / p +
            (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (∑ p ∈ Nat.primesLE M, Real.log p / p +
            (if (M + 1).Prime then Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0)) /
            Real.log ((M + 1 : ℕ) : ℝ) =
          (∑ p ∈ Nat.primesLE M, (1 : ℝ) / p -
            (∑ p ∈ Nat.primesLE M, Real.log p / p) / Real.log M) +
          (∑ p ∈ Nat.primesLE M, Real.log p / p) *
            (1 / Real.log M - 1 / Real.log ((M + 1 : ℕ) : ℝ)) +
          ((if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (if (M + 1).Prime then Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) /
            Real.log ((M + 1 : ℕ) : ℝ)) := by
        ring
      rw [e, hcancel]
      linarith
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hA := sum_log_div_le N (by omega)
  have hk := key N hN
  have h5 : (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤ 1 + Real.log 4 / Real.log N := by
    rw [div_le_iff₀ hL]
    have e : (1 + Real.log 4 / Real.log N) * Real.log N = Real.log N + Real.log 4 := by field_simp
    rw [e]
    exact hA
  have hc : Real.log 4 * (1 / Real.log B - 1 / Real.log N) + Real.log 4 / Real.log N = Real.log 4 / Real.log B := by ring
  linarith

end A234519Mertens

namespace A234519Log

theorem log2_lower : (691 : ℝ)/1000 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

end A234519Log

namespace A234519Log

theorem log_lower (p b : ℝ) (hb : 0 < b) (hbp : b ≤ p) :
    Real.log b + 2*(p-b)/(p+b) ≤ Real.log p := by
  have hp : 0 < p := lt_of_lt_of_le hb hbp
  have hx : 0 ≤ p/b-1 := by rw [sub_nonneg, le_div_iff₀ hb]; nlinarith
  have h := Real.le_log_one_add_of_nonneg hx
  have hrat : 2*(p/b-1)/((p/b-1)+2) = 2*(p-b)/(p+b) := by
    have hsum : p+b ≠ 0 := by positivity
    have hdiff : p/b-1 = (p-b)/b := by field_simp <;> ring
    have hden : p/b-1+2 = (p+b)/b := by field_simp <;> ring
    rw [hden, hdiff]
    field_simp [ne_of_gt hb, hsum]
  have hlog : Real.log (1+(p/b-1)) = Real.log p-Real.log b := by
    have he : 1+(p/b-1)=p/b := by ring
    rw [he, Real.log_div hp.ne' hb.ne']
  rw [hrat, hlog] at h
  linarith

end A234519Log

namespace A234519Log

theorem sum_log_lower : (335 : ℝ)/100 < ∑ p ∈ Nat.primesLE 100, Real.log p / p := by
  have h2 : (1:ℝ)*(691/1000) + 2*((2:ℝ)-2)/(2+2) < Real.log 2 := by
    have hh := log_lower (2:ℝ) 2 (by norm_num) (by norm_num)
    have hb : Real.log (2:ℝ) = 1*Real.log 2 := by
      rw [show (2:ℝ)=(2:ℝ)^1 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h3 : (1:ℝ)*(691/1000) + 2*((3:ℝ)-2)/(3+2) < Real.log 3 := by
    have hh := log_lower (3:ℝ) 2 (by norm_num) (by norm_num)
    have hb : Real.log (2:ℝ) = 1*Real.log 2 := by
      rw [show (2:ℝ)=(2:ℝ)^1 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h5 : (2:ℝ)*(691/1000) + 2*((5:ℝ)-4)/(5+4) < Real.log 5 := by
    have hh := log_lower (5:ℝ) 4 (by norm_num) (by norm_num)
    have hb : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h7 : (2:ℝ)*(691/1000) + 2*((7:ℝ)-4)/(7+4) < Real.log 7 := by
    have hh := log_lower (7:ℝ) 4 (by norm_num) (by norm_num)
    have hb : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h11 : (3:ℝ)*(691/1000) + 2*((11:ℝ)-8)/(11+8) < Real.log 11 := by
    have hh := log_lower (11:ℝ) 8 (by norm_num) (by norm_num)
    have hb : Real.log (8:ℝ) = 3*Real.log 2 := by
      rw [show (8:ℝ)=(2:ℝ)^3 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h13 : (3:ℝ)*(691/1000) + 2*((13:ℝ)-8)/(13+8) < Real.log 13 := by
    have hh := log_lower (13:ℝ) 8 (by norm_num) (by norm_num)
    have hb : Real.log (8:ℝ) = 3*Real.log 2 := by
      rw [show (8:ℝ)=(2:ℝ)^3 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h17 : (4:ℝ)*(691/1000) + 2*((17:ℝ)-16)/(17+16) < Real.log 17 := by
    have hh := log_lower (17:ℝ) 16 (by norm_num) (by norm_num)
    have hb : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h19 : (4:ℝ)*(691/1000) + 2*((19:ℝ)-16)/(19+16) < Real.log 19 := by
    have hh := log_lower (19:ℝ) 16 (by norm_num) (by norm_num)
    have hb : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h23 : (4:ℝ)*(691/1000) + 2*((23:ℝ)-16)/(23+16) < Real.log 23 := by
    have hh := log_lower (23:ℝ) 16 (by norm_num) (by norm_num)
    have hb : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h29 : (4:ℝ)*(691/1000) + 2*((29:ℝ)-16)/(29+16) < Real.log 29 := by
    have hh := log_lower (29:ℝ) 16 (by norm_num) (by norm_num)
    have hb : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h31 : (4:ℝ)*(691/1000) + 2*((31:ℝ)-16)/(31+16) < Real.log 31 := by
    have hh := log_lower (31:ℝ) 16 (by norm_num) (by norm_num)
    have hb : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h37 : (5:ℝ)*(691/1000) + 2*((37:ℝ)-32)/(37+32) < Real.log 37 := by
    have hh := log_lower (37:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h41 : (5:ℝ)*(691/1000) + 2*((41:ℝ)-32)/(41+32) < Real.log 41 := by
    have hh := log_lower (41:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h43 : (5:ℝ)*(691/1000) + 2*((43:ℝ)-32)/(43+32) < Real.log 43 := by
    have hh := log_lower (43:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h47 : (5:ℝ)*(691/1000) + 2*((47:ℝ)-32)/(47+32) < Real.log 47 := by
    have hh := log_lower (47:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h53 : (5:ℝ)*(691/1000) + 2*((53:ℝ)-32)/(53+32) < Real.log 53 := by
    have hh := log_lower (53:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h59 : (5:ℝ)*(691/1000) + 2*((59:ℝ)-32)/(59+32) < Real.log 59 := by
    have hh := log_lower (59:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h61 : (5:ℝ)*(691/1000) + 2*((61:ℝ)-32)/(61+32) < Real.log 61 := by
    have hh := log_lower (61:ℝ) 32 (by norm_num) (by norm_num)
    have hb : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h67 : (6:ℝ)*(691/1000) + 2*((67:ℝ)-64)/(67+64) < Real.log 67 := by
    have hh := log_lower (67:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h71 : (6:ℝ)*(691/1000) + 2*((71:ℝ)-64)/(71+64) < Real.log 71 := by
    have hh := log_lower (71:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h73 : (6:ℝ)*(691/1000) + 2*((73:ℝ)-64)/(73+64) < Real.log 73 := by
    have hh := log_lower (73:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h79 : (6:ℝ)*(691/1000) + 2*((79:ℝ)-64)/(79+64) < Real.log 79 := by
    have hh := log_lower (79:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h83 : (6:ℝ)*(691/1000) + 2*((83:ℝ)-64)/(83+64) < Real.log 83 := by
    have hh := log_lower (83:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h89 : (6:ℝ)*(691/1000) + 2*((89:ℝ)-64)/(89+64) < Real.log 89 := by
    have hh := log_lower (89:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have h97 : (6:ℝ)*(691/1000) + 2*((97:ℝ)-64)/(97+64) < Real.log 97 := by
    have hh := log_lower (97:ℝ) 64 (by norm_num) (by norm_num)
    have hb : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ)=(2:ℝ)^6 by norm_num, Real.log_pow] <;> norm_num
    rw [hb] at hh
    linarith [log2_lower]
  have hps : Nat.primesLE 100 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by decide
  rw [hps]
  norm_num [Finset.sum_insert]
  linarith [h2,h3,h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43,h47,h53,h59,h61,h67,h71,h73,h79,h83,h89,h97]

end A234519Log

namespace A234519Log

theorem log100_bounds : (46:ℝ)/10 < Real.log 100 ∧ Real.log 100 < (461:ℝ)/100 ∧
    (152:ℝ)/100 < Real.log (Real.log 100) ∧ Real.log 4 < (14:ℝ)/10 := by
  have hl100 : Real.log (100:ℝ) = 2*(Real.log 2 + Real.log 5) := by
    rw [show (100:ℝ) = (10:ℝ)^2 by norm_num, Real.log_pow, Real.log_ten_eq] <;> norm_num
  have hlo : (46:ℝ)/10 < Real.log 100 := by
    rw [hl100]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hhi : Real.log 100 < (461:ℝ)/100 := by
    rw [hl100]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h4 : Real.log (4:ℝ) < (14:ℝ)/10 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hbound := log_lower (Real.log 100) 4 (by norm_num) (by linarith)
  have hfrac : (6:ℝ)/43 < 2*(Real.log 100-4)/(Real.log 100+4) := by
    rw [lt_div_iff₀ (show 0 < Real.log (100:ℝ)+4 by linarith)]
    linarith
  have hloglog : (152:ℝ)/100 < Real.log (Real.log 100) := by
    rw [Real.log_four_eq] at hbound
    linarith [Real.log_two_gt_d9]
  exact ⟨hlo,hhi,hloglog,h4⟩

end A234519Log

namespace A234519Mertens
open Finset

theorem prime_recip_upper (N : ℕ) (hN : 100 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (1:ℝ)/p < Real.log (Real.log N) + (9:ℝ)/10 := by
  have hreb := rebased 100 N (by norm_num) hN
  have hprimes : Nat.primesLE 100 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by decide
  have hsum : (∑ p ∈ Nat.primesLE 100, (1:ℝ)/p) < (1803:ℝ)/1000 := by
    rw [hprimes]
    norm_num [Finset.sum_insert]
  have hA := A234519Log.sum_log_lower
  obtain ⟨hlo,hhi,hloglog,hfour⟩ := A234519Log.log100_bounds
  have hpos : 0 < Real.log (100:ℝ) := by linarith
  have hAlower : (335:ℝ)/461 < (∑ p ∈ Nat.primesLE 100, Real.log p/p) / Real.log 100 := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  have hfourupper : Real.log 4 / Real.log 100 < (14:ℝ)/46 := by
    rw [div_lt_iff₀ hpos]
    nlinarith
  linarith

end A234519Mertens

namespace A234519Mertens
open Finset

theorem odd_prime_sum_upper (N : ℕ) (hN : 100 ≤ N) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ p ≤ N ∧ p ≠ 2) :
    (∑ p ∈ A, (p : ℝ)⁻¹) < Real.log (Real.log N) + (2:ℝ)/5 := by
  have h2 : 2 ∉ A := by
    intro hp
    exact (hA 2 hp).2.2 rfl
  have hsub : insert 2 A ⊆ Nat.primesLE N := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨(hA p hp).2.1, (hA p hp).1⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹)
    hsub (fun p hp hnot => by positivity)
  rw [Finset.sum_insert h2] at hsum
  have hupper := prime_recip_upper N hN
  simp only [one_div] at hupper
  norm_num at hsum
  linarith

end A234519Mertens

namespace A234519GeomRatio
open Finset

theorem geom_ratio {x : ℝ} (hx : 1 < x) (e : ℕ) :
    (∑ i ∈ Finset.range (e+1), x^i) / x^e ≤ x/(x-1) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < x^e := pow_pos hx0 _
  have hx1 : 0 < x-1 := by linarith
  have hg := geom_sum_mul x (e+1)
  have hpow : x^(e+1) = x^e*x := by rw [pow_succ]
  apply (div_le_div_iff₀ hp hx1).2
  rw [hg, hpow]
  nlinarith

end A234519GeomRatio

namespace A234519GeomRatio
open Finset

theorem sigma_ratio_prod {n : ℕ} (hn : n ≠ 0) :
    ((ArithmeticFunction.sigma 1 n : ℕ):ℝ)/(n:ℝ) =
      ∏ p ∈ n.primeFactors,
        (∑ i ∈ Finset.range (n.factorization p+1), (p:ℝ)^i) / (p:ℝ)^(n.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  have hncast : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn)
  rw [hncast]
  simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]

end A234519GeomRatio

namespace A234519SmoothEuler
open Finset

theorem finite_recip_plus_one (S B : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hB : ∀ b ∈ B, b ∈ Nat.factoredNumbers S) (h1 : 1 ∉ B) :
    1 + ∑ b ∈ B, (b:ℝ)⁻¹ ≤ ∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹ := by
  have hh := injective_weighted_bound S (insert 1 B) hS 1 1 (by norm_num) (by norm_num) id
    (by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · apply Nat.mem_factoredNumbers'.mpr
        intro p hp hd
        exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
      · exact hB b hb)
    (by intro a ha b hb hab; exact hab)
    (by intro b hb; simp [Real.rpow_neg, Real.rpow_one])
  simpa [Finset.sum_insert h1, Real.rpow_neg, Real.rpow_one] using hh

end A234519SmoothEuler

namespace A234519SmoothEuler
open Finset

theorem even_smooth_recip_bound (S A : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hA : ∀ q ∈ A, 3 ≤ q ∧ 2 ∣ q+1 ∧ q+1 ∈ Nat.factoredNumbers S) :
    (∑ q ∈ A, ((q:ℝ)+1)⁻¹) ≤
      (1:ℝ)/2 * ((∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹) - 1) := by
  let f : ℕ → ℕ := fun q => (q+1)/2
  let B := A.image f
  have hfdouble : ∀ q ∈ A, 2*f q = q+1 := by
    intro q hq
    exact Nat.mul_div_cancel' (hA q hq).2.1
  have hfinj : Set.InjOn f A := by
    intro q hq r hr heq
    have hq2 := hfdouble q hq
    have hr2 := hfdouble r hr
    omega
  have hB : ∀ b ∈ B, b ∈ Nat.factoredNumbers S := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    apply Nat.mem_factoredNumbers'.mpr
    intro p hp hpd
    apply (Nat.mem_factoredNumbers'.mp (hA q hq).2.2) p hp
    apply dvd_trans hpd
    exact ⟨2, by have := hfdouble q hq; omega⟩
  have h1 : 1 ∉ B := by
    intro h
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp h
    have hq3 := (hA q hq).1
    have hd := hfdouble q hq
    omega
  have hsum : (∑ b ∈ B, (b:ℝ)⁻¹) = ∑ q ∈ A, (f q:ℝ)⁻¹ := by
    exact Finset.sum_image (fun _ ha _ hb he => hfinj ha hb he)
  have hpoint : ∀ q ∈ A, ((q:ℝ)+1)⁻¹ = (1:ℝ)/2 * (f q:ℝ)⁻¹ := by
    intro q hq
    have hd : (2:ℝ)*(f q:ℝ) = (q:ℝ)+1 := by exact_mod_cast hfdouble q hq
    rw [← hd, mul_inv_rev]
    ring
  have hbound := finite_recip_plus_one S B hS hB h1
  rw [hsum] at hbound
  calc
    ∑ q ∈ A, ((q:ℝ)+1)⁻¹ = ∑ q ∈ A, ((1:ℝ)/2 * (f q:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = (1:ℝ)/2 * ∑ q ∈ A, (f q:ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (1:ℝ)/2 * ((∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹) - 1) := by linarith

end A234519SmoothEuler

namespace A234519RecipCorrection
open Finset

theorem telescoping (N : ℕ) (hN : 3 ≤ N) :
    (∑ q ∈ Finset.Ico 3 N, ((q:ℝ)⁻¹ - ((q:ℝ)+1)⁻¹)) =
      (1:ℝ)/3 - (N:ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    push_cast
    ring

theorem correction_bound (A : Finset ℕ) (hA : ∀ q ∈ A, 3 ≤ q) :
    (∑ q ∈ A, ((q:ℝ)⁻¹ - ((q:ℝ)+1)⁻¹)) ≤ (1:ℝ)/3 := by
  let N := A.sup id + 3
  have hN : 3 ≤ N := by dsimp [N]; omega
  have hsub : A ⊆ Finset.Ico 3 N := by
    intro q hq
    apply Finset.mem_Ico.mpr
    constructor
    · exact hA q hq
    · have hsup := Finset.le_sup (f := id) hq
      dsimp [N] at *
      omega
  have hnonneg : ∀ q ∈ Finset.Ico 3 N, 0 ≤ (q:ℝ)⁻¹ - ((q:ℝ)+1)⁻¹ := by
    intro q hq
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hq).1
    have := inv_anti₀ (show (0:ℝ) < q by linarith) (show (q:ℝ) ≤ q+1 by linarith)
    linarith
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hnonneg q hq)
  rw [telescoping N hN] at hs
  have hinv : 0 ≤ (N:ℝ)⁻¹ := by positivity
  linarith

end A234519RecipCorrection

namespace A234519OrdinaryProduct
open Finset

theorem ordinary_product (S A : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hA : ∀ q ∈ A, 3 ≤ q ∧ 2 ∣ q+1 ∧ q+1 ∈ Nat.factoredNumbers S) :
    (∏ q ∈ A, (1+(q:ℝ)⁻¹)) ≤
      Real.exp ((1:ℝ)/2 * (∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹) - (1:ℝ)/6) := by
  have heven := A234519SmoothEuler.even_smooth_recip_bound S A hS hA
  have hcorr := A234519RecipCorrection.correction_bound A (fun q hq => (hA q hq).1)
  have hsum : (∑ q ∈ A, (q:ℝ)⁻¹) ≤
      (1:ℝ)/2 * (∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹) - (1:ℝ)/6 := by
    rw [Finset.sum_sub_distrib] at hcorr
    linarith
  have hprod := Real.prod_one_add_le_exp_sum A (f := fun q : ℕ => (q:ℝ)⁻¹) (by intro q; positivity)
  exact hprod.trans (Real.exp_le_exp.mpr hsum)

end A234519OrdinaryProduct

namespace A234519OrdinarySmooth
open Finset

theorem geom_factor_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ Finset.range (n.factorization p + 1), p^i) ∣ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simpa only [mul_one] using
    (Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p^(i*1)) hp)

theorem ordinary_smooth {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (he : n.factorization p = 1) :
    p+1 ∈ Nat.factoredNumbers (ArithmeticFunction.sigma 1 n).primeFactors := by
  have hdiv := geom_factor_dvd_sigma hn hp
  rw [he] at hdiv
  have hdiv' : p+1 ∣ ArithmeticFunction.sigma 1 n := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using hdiv
  apply Nat.mem_factoredNumbers'.mpr
  intro q hq hqp
  exact Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqp hdiv', (ArithmeticFunction.sigma_pos 1 n hn).ne'⟩

end A234519OrdinarySmooth

namespace A234519SigmaAbundance
open Finset

noncomputable def sf (n p : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n.factorization p+1), (p:ℝ)^i) / (p:ℝ)^(n.factorization p)

theorem factor_nonneg (n p : ℕ) : 0 ≤ sf n p := by
  dsimp [sf]
  positivity

theorem factor_le_prime_ratio {n p : ℕ} (hp : p.Prime) : sf n p ≤ (p:ℝ)/((p:ℝ)-1) := by
  apply A234519GeomRatio.geom_ratio
  exact_mod_cast hp.one_lt

theorem factor_eq_one_add_inv {n p : ℕ} (hp : p.Prime) (he : n.factorization p = 1) :
    sf n p = 1+(p:ℝ)⁻¹ := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [sf,he,Finset.sum_range_succ,add_comm,div_eq_mul_inv,add_mul,hp0]

theorem ordinary_set_bound {n : ℕ} (hn : n ≠ 0) :
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1), sf n q) ≤
      Real.exp ((1:ℝ)/2 * (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors,
        (1-(p:ℝ)⁻¹)⁻¹) - (1:ℝ)/6) := by
  let O := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let S := (ArithmeticFunction.sigma 1 n).primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hO : ∀ q ∈ O, 3 ≤ q ∧ 2 ∣ q+1 ∧ q+1 ∈ Nat.factoredNumbers S := by
    intro q hq
    have hh := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hh.1
    have ho := hp.eq_two_or_odd'.resolve_left hh.2.1
    have hmod := Nat.odd_iff.mp ho
    have hq3 : 3 ≤ q := by have := hp.two_le; omega
    have hdiv : 2 ∣ q+1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨hq3,hdiv, A234519OrdinarySmooth.ordinary_smooth hn hh.1 hh.2.2⟩
  have hprod := A234519OrdinaryProduct.ordinary_product S O hS hO
  have heq : (∏ q ∈ O, sf n q) = ∏ q ∈ O, (1+(q:ℝ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hh := Finset.mem_filter.mp hq
    exact factor_eq_one_add_inv (Nat.prime_of_mem_primeFactors hh.1) hh.2.2
  simpa [O,S,heq] using hprod

end A234519SigmaAbundance

namespace A234519NthPrimeOrder

theorem nth_prime_le_ordered (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (i : Fin s.card) : Nat.nth Nat.Prime i.val ≤ s.orderEmbOfFin rfl i := by
  classical
  let f : Fin (i.val+1) → ℕ := fun j =>
    s.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_iff.mpr i.isLt)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := (s.orderEmbOfFin rfl).injective hab
    exact congrArg (fun x : Fin s.card => x.val) h
  let t := Finset.univ.image f
  have htcard : t.card = i.val+1 := by
    simp [t, Finset.card_image_of_injective _ hf]
  have ht : t ⊆ (Finset.range (s.orderEmbOfFin rfl i + 1)).filter Nat.Prime := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hle : f j ≤ s.orderEmbOfFin rfl i := by
        apply (s.orderEmbOfFin rfl).monotone
        change j.val ≤ i.val
        omega
      omega
    · apply hs
      exact s.orderEmbOfFin_mem rfl _
  have hcount : i.val < Nat.count Nat.Prime (s.orderEmbOfFin rfl i + 1) := by
    have hc : t.card ≤ Nat.count Nat.Prime (s.orderEmbOfFin rfl i + 1) := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro x hx
      have hx' := ht hx
      simpa only [Finset.mem_filter] using hx'
    omega
  have hlt := Nat.nth_lt_of_lt_count hcount
  omega

end A234519NthPrimeOrder

namespace A234519RatioAntitone

theorem ratio_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    b/(b-1) ≤ a/(a-1) := by
  apply (div_le_div_iff₀ (by linarith : 0 < b-1) (by linarith : 0 < a-1)).2
  nlinarith

end A234519RatioAntitone

namespace A234519RatioPrimeOrder
open Finset A234519NthPrimeOrder A234519RatioAntitone

theorem ratio_le_first (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, ((p : ℝ)/((p : ℝ)-1))) ≤
      ∏ i : Fin s.card, (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)/
        (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)-1)) := by
  classical
  let f : Fin s.card → ℕ := s.orderEmbOfFin rfl
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective
  have hsimg : Finset.univ.image f = s := s.image_orderEmbOfFin_univ rfl
  have hprod : (∏ p ∈ s, ((p : ℝ)/((p : ℝ)-1))) =
      ∏ i : Fin s.card, ((f i : ℝ)/((f i : ℝ)-1)) := by
    conv_lhs => rw [← hsimg]
    rw [Finset.prod_image (fun _ _ _ _ h => hf h)]
  rw [hprod]
  apply Finset.prod_le_prod (s := Finset.univ)
  · intro i hi
    have hp := hs (f i) (s.orderEmbOfFin_mem rfl i)
    have hpos : (1:ℝ) < (f i : ℝ) := by exact_mod_cast hp.one_lt
    have hden : (0:ℝ) ≤ (f i : ℝ)-1 := by linarith
    exact div_nonneg (by positivity) hden
  · intro i hi
    have hp := Nat.prime_nth_prime i.val
    have hp1 : (1:ℝ) < (Nat.nth Nat.Prime i.val : ℝ) := by exact_mod_cast hp.one_lt
    have hle : (Nat.nth Nat.Prime i.val : ℝ) ≤ (f i : ℝ) := by
      exact_mod_cast nth_prime_le_ordered s hs i
    exact ratio_antitone hp1 hle

end A234519RatioPrimeOrder

namespace A234519FirstEightPrimes

theorem nth5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  simpa [h] using Nat.nth_count (by norm_num : Nat.Prime 13)

theorem nth6 : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  simpa [h] using Nat.nth_count (by norm_num : Nat.Prime 17)

theorem nth7 : Nat.nth Nat.Prime 7 = 19 := by
  have h : Nat.count Nat.Prime 19 = 7 := by decide
  simpa [h] using Nat.nth_count (by norm_num : Nat.Prime 19)

end A234519FirstEightPrimes

namespace A234519FirstEightPrimes

theorem ratio_bound (k : ℕ) (hk : k ≤ 7) :
    (∏ i : Fin k, (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)/
      (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)-1))) ≤ (17017:ℝ)/3072 := by
  interval_cases k <;>
    norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth5, nth6]

end A234519FirstEightPrimes

namespace A234519FirstEightPrimes

theorem ratio_four :
    (∏ i : Fin 4, (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)/
      (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)-1))) = (35:ℝ)/8 := by
  norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

theorem ratio_five :
    (∏ i : Fin 5, (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)/
      (((Nat.nth Nat.Prime i.val : ℕ) : ℝ)-1))) = (77:ℝ)/16 := by
  norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

end A234519FirstEightPrimes

namespace A234519SquarefreeTotient

theorem totient_product {n : ℕ} (hn : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn.ne_zero)
  simpa [Nat.mul_comm] using h

theorem totient_certified_list {n : ℕ} (hn : Squarefree n)
    (ps : List ℕ) (hps : ps.Perm n.primeFactorsList) :
    n.totient = (ps.map (fun p => p-1)).prod := by
  rw [totient_product hn, ← Nat.toFinset_factors,
    List.prod_toFinset _ hn.nodup_primeFactorsList]
  exact ((hps.map (fun p => p-1)).prod_eq).symm

end A234519SquarefreeTotient

namespace A234519SquarefreeTotient

theorem ratio_product {n : ℕ} (hn : Squarefree n) :
    (n : ℝ)/(n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ)/((p : ℝ)-1)) := by
  rw [Finset.prod_div_distrib]
  have hnum : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  have hden : (∏ p ∈ n.primeFactors, ((p : ℝ)-1)) = (n.totient : ℝ) := by
    calc
      (∏ p ∈ n.primeFactors, ((p : ℝ)-1)) =
          ∏ p ∈ n.primeFactors, (((p-1 : ℕ) : ℝ)) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)]
            simp
      _ = ((∏ p ∈ n.primeFactors, (p-1) : ℕ) : ℝ) := by simp
      _ = (n.totient : ℝ) := by rw [totient_product hn]
  rw [hnum, hden]

end A234519SquarefreeTotient

namespace A234519UniformTotientBound
open Finset

theorem support_ratio_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hk : S.card ≤ 7) :
    (∏ p ∈ S, ((p : ℝ)/((p : ℝ)-1))) ≤ (17017:ℝ)/3072 := by
  exact (A234519RatioPrimeOrder.ratio_le_first S hS).trans
    (A234519FirstEightPrimes.ratio_bound S.card hk)


end A234519UniformTotientBound

namespace A234519NinePrimeBounds
open Finset A234519NthPrimeOrder A234519FirstEightPrimes

theorem nth8 : Nat.nth Nat.Prime 8 = 23 := by
  have h : Nat.count Nat.Prime 23 = 8 := by decide
  simpa [h] using Nat.nth_count (by norm_num : Nat.Prime 23)

theorem nth9 : Nat.nth Nat.Prime 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by decide
  simpa [h] using Nat.nth_count (by norm_num : Nat.Prime 29)

theorem first_ten_product : (∏ i : Fin 10, Nat.nth Nat.Prime i.val) = 6469693230 := by
  norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    nth5,nth6,nth7,nth8,nth9]

theorem ten_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h10 : 10 ≤ s.card) :
    6469693230 ≤ ∏ p ∈ s, p := by
  classical
  let f : Fin 10 → ℕ := s.orderEmbOfCardLe h10
  have hf : Function.Injective f := (s.orderEmbOfCardLe h10).injective
  let t := Finset.univ.image f
  have ht : t ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact s.orderEmbOfCardLe_mem h10 i
  have hlower : (∏ i : Fin 10, Nat.nth Nat.Prime i.val) ≤ ∏ i : Fin 10, f i := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact nth_prime_le_ordered s hs ⟨i.val, lt_of_lt_of_le i.isLt h10⟩
  have himage : (∏ i : Fin 10, f i) = ∏ p ∈ t, p := by simp [t, Finset.prod_image, hf]
  have hsub : (∏ p ∈ t, p) ≤ ∏ p ∈ s, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le ht (fun _ _ => Nat.zero_le _)
    intro p hp _
    exact (hs p hp).one_le
  rw [first_ten_product, himage] at hlower
  exact hlower.trans hsub

theorem card_le_nine (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hR : (∏ p ∈ s, p) < 6469693230) : s.card ≤ 9 := by
  by_contra h
  have h10 : 10 ≤ s.card := by omega
  have := ten_le_prod s hs h10
  omega

theorem ratio_nine_bound (k : ℕ) (hk : k ≤ 9) :
    (∏ i : Fin k, (((Nat.nth Nat.Prime i.val : ℕ):ℝ)/
      (((Nat.nth Nat.Prime i.val : ℕ):ℝ)-1))) ≤ (676039:ℝ)/110592 := by
  interval_cases k <;>
    norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      nth5,nth6,nth7,nth8]

theorem support_ratio_nine (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hk : S.card ≤ 9) :
    (∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1))) ≤ (676039:ℝ)/110592 := by
  exact (A234519RatioPrimeOrder.ratio_le_first S hS).trans (ratio_nine_bound S.card hk)

theorem exp_twenty_one_below_primorial : Real.exp 21 < 6469693230 := by
  have heq : Real.exp 21 = (Real.exp 1)^21 := by
    simpa using Real.exp_nat_mul (1:ℝ) 21
  rw [heq]
  have h := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : (21:ℕ) ≠ 0)
  exact h.trans (by norm_num)

end A234519NinePrimeBounds

namespace A234519NthOddPrimeLower

theorem nth_prime_odd (j : ℕ) : Odd (Nat.nth Nat.Prime (j+1)) := by
  have hlt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < j+1 by omega)
  change Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (j+1) at hlt
  have hne : Nat.nth Nat.Prime (j+1) ≠ 2 := by
    rw [Nat.nth_prime_zero_eq_two] at hlt
    omega
  exact (Nat.prime_nth_prime (j+1)).eq_two_or_odd'.resolve_left hne

theorem nth_prime_lower (j : ℕ) : 2*j+3 ≤ Nat.nth Nat.Prime (j+1) := by
  induction j with
  | zero => simp [Nat.nth_prime_one_eq_three]
  | succ j ih =>
    have hlt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (show j+1 < j+1+1 by omega)
    change Nat.nth Nat.Prime (j+1) < Nat.nth Nat.Prime (j+1+1) at hlt
    have ho1 := Nat.odd_iff.mp (nth_prime_odd j)
    have ho2 := Nat.odd_iff.mp (nth_prime_odd (j+1))
    omega

end A234519NthOddPrimeLower

namespace A234519UniformGrowth
open Finset A234519NthOddPrimeLower

theorem first_prime_ratio_le (k : ℕ) :
    (∏ i : Fin (k+1), (((Nat.nth Nat.Prime i.val : ℕ):ℝ)/
      (((Nat.nth Nat.Prime i.val : ℕ):ℝ)-1))) ≤
      2 * ∏ i ∈ Finset.range k, (((2*i+3:ℕ):ℝ)/((2*i+2:ℕ):ℝ)) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat]
  norm_num only [show (2:ℝ)-1=1 by norm_num, div_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_le_prod
  · intro i hi
    have hp := Nat.prime_nth_prime (i.val+1)
    have hp1 : (1:ℝ) < (Nat.nth Nat.Prime (i.val+1):ℝ) := by exact_mod_cast hp.one_lt
    positivity
  · intro i hi
    have ha : (1:ℝ) < ((2*i.val+3:ℕ):ℝ) := by
      exact_mod_cast (show 1 < 2*i.val+3 by omega)
    have hab : ((2*i.val+3:ℕ):ℝ) ≤ (Nat.nth Nat.Prime (i.val+1):ℝ) := by
      exact_mod_cast nth_prime_lower i.val
    have h := A234519RatioAntitone.ratio_antitone ha hab
    have heq : ((2*i.val+3:ℕ):ℝ)-1 = ((2*i.val+2:ℕ):ℝ) := by push_cast; ring
    rw [heq] at h
    simpa only [Fin.val_succ] using h

end A234519UniformGrowth

namespace A234519UniformGrowth
open Finset

theorem support_ratio_square (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1)))^2 ≤ 4*(2*(S.card:ℝ)+1) := by
  have hu0 : 0 ≤ ∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hprime := hS p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    positivity
  cases hcard : S.card with
  | zero =>
    have hempty : S = ∅ := Finset.card_eq_zero.mp hcard
    simp [hempty]
  | succ k =>
    let P : ℝ := ∏ i ∈ Finset.range k, (((2*i+3:ℕ):ℝ)/((2*i+2:ℕ):ℝ))
    have hp0 : 0 ≤ P := by dsimp [P]; positivity
    have hratio := A234519RatioPrimeOrder.ratio_le_first S hS
    rw [hcard] at hratio
    have hfirst := first_prime_ratio_le k
    have hu : (∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1))) ≤ 2*P := hratio.trans hfirst
    have hp2 : P^2 ≤ 2*k+1 := A234519PrimeProduct.odd_ratio_product k
    have husq := sq_le_sq₀ hu0 (by positivity : 0 ≤ 2*P) |>.2 hu
    push_cast at hp2 ⊢
    nlinarith

theorem support_ratio_growth (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hL : 10 ≤ Real.log ((∏ p ∈ S, p : ℕ):ℝ)) :
    (∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1))) ≤
      2*Real.sqrt (3*Real.log ((∏ p ∈ S, p : ℕ):ℝ)) := by
  let L : ℝ := Real.log ((∏ p ∈ S, p : ℕ):ℝ)
  let U : ℝ := ∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1))
  have hcard := A234519PrimeProduct.card_le_log S hS
  have hlog2 : (20:ℝ)/29 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hk0 : (0:ℝ) ≤ S.card := by positivity
  have hk : (S.card:ℝ) < (29:ℝ)/20*L := by
    have hp := (le_div_iff₀ (show 0 < Real.log 2 by linarith)).1 hcard
    nlinarith
  have hu0 : 0 ≤ U := by
    dsimp [U]
    apply Finset.prod_nonneg
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast (hS p hp).one_lt
    positivity
  have husq := support_ratio_square S hS
  have hsqrt := Real.sq_sqrt (show 0 ≤ 3*L by positivity)
  have hsqrt0 := Real.sqrt_nonneg (3*L)
  dsimp [U,L] at *
  nlinarith

end A234519UniformGrowth

namespace A234519EightPrimeProduct
open Finset A234519NthPrimeOrder A234519FirstEightPrimes

theorem first_eight_product : (∏ i : Fin 8, Nat.nth Nat.Prime i.val) = 9699690 := by
  norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    nth5, nth6, nth7]

theorem eight_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h8 : 8 ≤ s.card) :
    9699690 ≤ ∏ p ∈ s, p := by
  classical
  let f : Fin 8 → ℕ := s.orderEmbOfCardLe h8
  have hf : Function.Injective f := (s.orderEmbOfCardLe h8).injective
  let t := Finset.univ.image f
  have ht : t ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact s.orderEmbOfCardLe_mem h8 i
  have hlower : (∏ i : Fin 8, Nat.nth Nat.Prime i.val) ≤ ∏ i : Fin 8, f i := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact nth_prime_le_ordered s hs ⟨i.val, lt_of_lt_of_le i.isLt h8⟩
  have himage : (∏ i : Fin 8, f i) = ∏ p ∈ t, p := by
    simp [t, Finset.prod_image, hf]
  have hsub : (∏ p ∈ t, p) ≤ ∏ p ∈ s, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le ht (fun _ _ => Nat.zero_le _)
    intro p hp _
    exact (hs p hp).one_le
  rw [first_eight_product, himage] at hlower
  exact hlower.trans hsub

theorem card_le_seven (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hR : (∏ p ∈ s, p) < 9699690) : s.card ≤ 7 := by
  by_contra h
  have h8 : 8 ≤ s.card := by omega
  have := eight_le_prod s hs h8
  omega

end A234519EightPrimeProduct


namespace A234519New
open Finset A234519SigmaAbundance

noncomputable def Ufac (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹
noncomputable def ORt (S : Finset ℕ) : ℝ := if 2 ∈ S then (1:ℝ)/2 * Ufac S - 1/6 else 0
noncomputable def twoF (S : Finset ℕ) : ℝ := if ∃ r ∈ S, r % 4 = 3 then 2 else 1
def Eset (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
def Oset (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ Even (n.factorization q))

theorem exists_prime_three_mod_four : ∀ M : ℕ, M % 4 = 3 → ∃ r, r.Prime ∧ r ∣ M ∧ r % 4 = 3 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM
    have hM1 : M ≠ 1 := by omega
    have hrp : M.minFac.Prime := Nat.minFac_prime hM1
    have hrd : M.minFac ∣ M := Nat.minFac_dvd M
    by_cases h3 : M.minFac % 4 = 3
    · exact ⟨M.minFac, hrp, hrd, h3⟩
    · obtain ⟨M', hM'⟩ := hrd
      have hr2 : M.minFac ≠ 2 := by
        intro h; rw [h] at hM'; omega
      have hrodd := Nat.odd_iff.mp (hrp.odd_of_ne_two hr2)
      have hr1 : M.minFac % 4 = 1 := by omega
      have hM'4 : M' % 4 = 3 := by
        have h := hM
        rw [hM', Nat.mul_mod, hr1] at h
        simpa using h
      have hrge := hrp.two_le
      have hM'pos : 0 < M' := by
        rcases Nat.eq_zero_or_pos M' with h | h
        · rw [h] at hM'; omega
        · exact h
      have hlt : M' < M := by
        rw [hM']; nlinarith
      obtain ⟨s, hs, hsd, hs3⟩ := ih M' hlt hM'4
      exact ⟨s, hs, dvd_trans hsd (Dvd.intro_left _ hM'.symm), hs3⟩

theorem two_factor_mod {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    ∃ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r % 4 = 3 := by
  have hdiv := A234519OrdinarySmooth.geom_factor_dvd_sigma hn h2
  have he : 1 ≤ n.factorization 2 := by
    have := (Nat.mem_primeFactors.mp h2)
    exact (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn this.2.1)
  set e := n.factorization 2 with he_def
  have hgeom : (∑ i ∈ Finset.range (e + 1), 2^i) = 2^(e+1) - 1 := by
    have := Nat.geomSum_eq (le_refl 2) (e+1)
    simpa using this
  have hmod : (2^(e+1) - 1) % 4 = 3 := by
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [hk, show k + 1 + 1 = k + 2 by ring, pow_add]
    have hpos : 1 ≤ 2^k := Nat.one_le_two_pow
    omega
  obtain ⟨r, hr, hrd, hr3⟩ := exists_prime_three_mod_four _ hmod
  refine ⟨r, ?_, hr3⟩
  have hsig : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  rw [hgeom] at hdiv
  exact Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrd hdiv, hsig⟩

theorem odd_sq_sum (A : Finset ℕ) (hA : ∀ q ∈ A, 3 ≤ q ∧ q % 2 = 1) :
    (∑ q ∈ A, ((q:ℝ)^2 - 1)⁻¹) ≤ 1/4 := by
  let f : ℕ → ℕ := fun q => (q-1)/2
  let B := A.image f
  have hfinj : Set.InjOn f A := by
    intro q hq r hr h
    have h1 := hA q hq; have h2 := hA r hr
    simp only [f] at h
    omega
  have hpoint : ∀ q ∈ A, ((q:ℝ)^2 - 1)⁻¹ = (1/4) * (((f q : ℕ):ℝ)⁻¹ - (((f q:ℕ):ℝ)+1)⁻¹) := by
    intro q hq
    have h1 := hA q hq
    have hq : (q:ℝ) = 2 * ((f q : ℕ):ℝ) + 1 := by
      have : q = 2 * f q + 1 := by simp only [f]; omega
      exact_mod_cast this
    have hj : (1:ℝ) ≤ ((f q:ℕ):ℝ) := by
      have : 1 ≤ f q := by simp only [f]; omega
      exact_mod_cast this
    have hj0 : ((f q:ℕ):ℝ) ≠ 0 := by linarith
    have hj1 : ((f q:ℕ):ℝ) + 1 ≠ 0 := by linarith
    rw [hq, inv_sub_inv hj0 hj1, show (2*((f q:ℕ):ℝ)+1)^2 - 1 = 4*(((f q:ℕ):ℝ)*(((f q:ℕ):ℝ)+1)) by ring,
      show ((f q:ℕ):ℝ) + 1 - ((f q:ℕ):ℝ) = (1:ℝ) by ring, mul_inv]
    ring
  have htel : ∀ N : ℕ, 1 ≤ N → (∑ j ∈ Finset.Ico 1 N, ((j:ℝ)⁻¹ - ((j:ℝ)+1)⁻¹)) = 1 - (N:ℝ)⁻¹ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top hN, ih]
      push_cast
      ring
  let N := B.sup id + 2
  have hsub : B ⊆ Finset.Ico 1 N := by
    intro j hj
    have hsup := Finset.le_sup (f := id) hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have h1 := hA q hq
    apply Finset.mem_Ico.mpr
    constructor
    · simp only [f]; omega
    · simp only [id] at hsup; omega
  have hnn : ∀ j ∈ Finset.Ico 1 N, 0 ≤ (j:ℝ)⁻¹ - ((j:ℝ)+1)⁻¹ := by
    intro j hj
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have := inv_anti₀ (show (0:ℝ) < j by linarith) (show (j:ℝ) ≤ j+1 by linarith)
    linarith
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
  rw [htel N (by omega)] at hs
  have hsumB : (∑ j ∈ B, ((j:ℝ)⁻¹ - ((j:ℝ)+1)⁻¹)) = ∑ q ∈ A, (((f q:ℕ):ℝ)⁻¹ - (((f q:ℕ):ℝ)+1)⁻¹) := by
    exact Finset.sum_image (fun _ ha _ hb h => hfinj ha hb h)
  rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum, ← hsumB]
  have hinv : 0 ≤ (N:ℝ)⁻¹ := by positivity
  linarith

theorem sf_odd_bound {n q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    sf n q ≤ (1 + (q:ℝ)⁻¹) * (1 + ((q:ℝ)^2 - 1)⁻¹) := by
  have h := factor_le_prime_ratio (n := n) hq
  have hq3 : (3:ℝ) ≤ q := by
    have := hq.two_le
    have : 3 ≤ q := by omega
    exact_mod_cast this
  have heq : (q:ℝ)/((q:ℝ)-1) = (1 + (q:ℝ)⁻¹) * (1 + ((q:ℝ)^2 - 1)⁻¹) := by
    have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (q:ℝ)^2 - 1 ≠ 0 := by nlinarith
    have h3 : (q:ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

end A234519New

namespace A234519New
open Finset A234519SigmaAbundance

theorem odd_exponent_smooth {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors)
    (he : ¬ Even (n.factorization q)) :
    q+1 ∈ Nat.factoredNumbers (ArithmeticFunction.sigma 1 n).primeFactors := by
  have he2 : 2 ∣ n.factorization q+1 := by
    rcases Nat.even_or_odd (n.factorization q) with h | h
    · exact absurd h he
    · have := Nat.odd_iff.mp h
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have hdiv := A234519GeomDvd.geom_dvd_of_dvd q 2 (n.factorization q+1) he2
  have hG : A234519GeomDvd.G q 2 = q+1 := by
    simp [A234519GeomDvd.G, Finset.sum_range_succ, add_comm]
  rw [hG] at hdiv
  have hsigma := A234519SigmaFactor.geom_factor_dvd_sigma hn hq
  have hsig : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  apply A234519DvdSmooth.dvd_is_smooth hsig
  exact dvd_trans hdiv (by simpa [A234519GeomDvd.G] using hsigma)

theorem prod_le_exp_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi; linarith [hf i hi]
  · intro i _; linarith [Real.add_one_le_exp (f i)]

theorem Ufac_ge_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 1 ≤ Ufac S := by
  unfold Ufac
  have h := Finset.prod_le_prod (s := S) (f := fun (_ : ℕ) => (1:ℝ)) (g := fun (p : ℕ) => (1 - (p:ℝ)⁻¹)⁻¹)
    (fun _ _ => by norm_num) (fun p hp => by
      have hp1 : (1:ℝ) < p := by exact_mod_cast (hS p hp).one_lt
      have hi : 0 < (p:ℝ)⁻¹ := by positivity
      have hi1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      rw [le_inv_comm₀ (by norm_num) (by linarith)]
      linarith)
  simpa using h

theorem abundance {n : ℕ} (hn : n ≠ 0) :
    ((ArithmeticFunction.sigma 1 n : ℕ):ℝ)/(n:ℝ) ≤
      twoF (ArithmeticFunction.sigma 1 n).primeFactors *
        Real.exp (ORt (ArithmeticFunction.sigma 1 n).primeFactors + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let P := n.primeFactors
  let P2 := P.filter (fun q => q = 2)
  let Pod := P.filter (fun q => q ≠ 2)
  have hsplit1 : (∏ q ∈ P, sf n q) = (∏ q ∈ P2, sf n q) * ∏ q ∈ Pod, sf n q :=
    (Finset.prod_filter_mul_prod_filter_not P (fun q => q = 2) (sf n)).symm
  have hOE : Pod.filter (fun q => ¬ Even (n.factorization q)) = Oset n := by
    ext q; simp [Pod, P, Oset, and_assoc]
  have hEE : Pod.filter (fun q => Even (n.factorization q)) = Eset n := by
    ext q; simp [Pod, P, Eset, and_assoc]
  -- two part
  have h2 : (∏ q ∈ P2, sf n q) ≤ twoF S := by
    by_cases h : 2 ∈ P
    · have hP2 : P2 = {2} := by
        ext q; simp only [P2, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨h, rfl⟩
      rw [hP2, Finset.prod_singleton]
      have hb := factor_le_prime_ratio (n := n) Nat.prime_two
      have ht : twoF S = 2 := by
        unfold twoF; rw [if_pos (two_factor_mod hn h)]
      rw [ht]; norm_num at hb ⊢; exact hb
    · have hP2 : P2 = ∅ := by
        ext q; simp only [P2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hq rfl; exact h hq
      rw [hP2, Finset.prod_empty]
      unfold twoF; split_ifs <;> norm_num
  -- odd part pointwise
  have hodd : (∏ q ∈ Pod, sf n q) ≤ ∏ q ∈ Pod, ((1 + (q:ℝ)⁻¹) * (1 + ((q:ℝ)^2 - 1)⁻¹)) := by
    apply Finset.prod_le_prod
    · intro q _; exact factor_nonneg n q
    · intro q hq
      have hh := Finset.mem_filter.mp hq
      exact sf_odd_bound (Nat.prime_of_mem_primeFactors hh.1) hh.2
  rw [Finset.prod_mul_distrib] at hodd
  have hsplit2 : (∏ q ∈ Pod, (1 + (q:ℝ)⁻¹)) =
      (∏ q ∈ Eset n, (1 + (q:ℝ)⁻¹)) * ∏ q ∈ Oset n, (1 + (q:ℝ)⁻¹) := by
    rw [← hOE, ← hEE]
    exact (Finset.prod_filter_mul_prod_filter_not Pod (fun q => Even (n.factorization q)) _).symm
  -- O part
  have hO : (∏ q ∈ Oset n, (1 + (q:ℝ)⁻¹)) ≤ Real.exp (ORt S) := by
    by_cases hne : (Oset n).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      have hAO : ∀ q ∈ Oset n, 3 ≤ q ∧ 2 ∣ q+1 ∧ q+1 ∈ Nat.factoredNumbers S := by
        intro q hq
        have hh := Finset.mem_filter.mp hq
        have hp := Nat.prime_of_mem_primeFactors hh.1
        have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hh.2.1)
        have hq3 : 3 ≤ q := by have := hp.two_le; omega
        exact ⟨hq3, Nat.dvd_of_mod_eq_zero (by omega), odd_exponent_smooth hn hh.1 hh.2.2⟩
      have h2S : 2 ∈ S := by
        obtain ⟨_, hd, hsm⟩ := hAO q0 hq0
        exact (Nat.mem_factoredNumbers'.mp hsm) 2 Nat.prime_two hd
      have hb := A234519OrdinaryProduct.ordinary_product S (Oset n) hS hAO
      unfold ORt; rw [if_pos h2S]; unfold Ufac
      exact hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      apply Real.one_le_exp
      unfold ORt; split_ifs
      · have := Ufac_ge_one S hS; linarith
      · exact le_refl 0
  have hE : (∏ q ∈ Eset n, (1 + (q:ℝ)⁻¹)) ≤ Real.exp (∑ q ∈ Eset n, (q:ℝ)⁻¹) :=
    prod_le_exp_sum (Eset n) (fun q : ℕ => (q:ℝ)⁻¹) (by intro q _; positivity)
  have hsq : (∏ q ∈ Pod, (1 + ((q:ℝ)^2 - 1)⁻¹)) ≤ Real.exp (1/4) := by
    have hnn : ∀ q ∈ Pod, 0 ≤ ((q:ℝ)^2 - 1)⁻¹ := by
      intro q hq
      have hh := Finset.mem_filter.mp hq
      have : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hh.1).two_le
      have : 0 ≤ (q:ℝ)^2 - 1 := by nlinarith
      positivity
    have hp := prod_le_exp_sum Pod (fun q : ℕ => ((q:ℝ)^2 - 1)⁻¹) hnn
    have hs := odd_sq_sum Pod (by
      intro q hq
      have hh := Finset.mem_filter.mp hq
      have hp := Nat.prime_of_mem_primeFactors hh.1
      have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hh.2)
      exact ⟨by have := hp.two_le; omega, ho⟩)
    exact hp.trans (Real.exp_le_exp.mpr hs)
  -- assemble
  rw [A234519GeomRatio.sigma_ratio_prod hn]
  change (∏ q ∈ P, sf n q) ≤ _
  rw [hsplit1]
  have hpos1 : 0 ≤ ∏ q ∈ P2, sf n q := Finset.prod_nonneg (fun q _ => factor_nonneg n q)
  have hpos2 : 0 ≤ ∏ q ∈ Pod, sf n q := Finset.prod_nonneg (fun q _ => factor_nonneg n q)
  have hEpos : 0 ≤ ∏ q ∈ Eset n, (1 + (q:ℝ)⁻¹) := Finset.prod_nonneg (fun q _ => by positivity)
  have hOpos : 0 ≤ ∏ q ∈ Oset n, (1 + (q:ℝ)⁻¹) := Finset.prod_nonneg (fun q _ => by positivity)
  have hSqpos : 0 ≤ ∏ q ∈ Pod, (1 + ((q:ℝ)^2 - 1)⁻¹) := by
    apply Finset.prod_nonneg
    intro q hq
    have hh := Finset.mem_filter.mp hq
    have : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hh.1).two_le
    have : 0 ≤ (q:ℝ)^2 - 1 := by nlinarith
    positivity
  have hodd2 : (∏ q ∈ Pod, sf n q) ≤ Real.exp (ORt S) * Real.exp (∑ q ∈ Eset n, (q:ℝ)⁻¹) * Real.exp (1/4) := by
    calc (∏ q ∈ Pod, sf n q) ≤ (∏ q ∈ Pod, (1 + (q:ℝ)⁻¹)) * ∏ q ∈ Pod, (1 + ((q:ℝ)^2 - 1)⁻¹) := hodd
      _ = (∏ q ∈ Eset n, (1 + (q:ℝ)⁻¹)) * (∏ q ∈ Oset n, (1 + (q:ℝ)⁻¹)) * ∏ q ∈ Pod, (1 + ((q:ℝ)^2 - 1)⁻¹) := by rw [hsplit2]
      _ ≤ Real.exp (∑ q ∈ Eset n, (q:ℝ)⁻¹) * Real.exp (ORt S) * Real.exp (1/4) := by
          gcongr
      _ = _ := by ring
  have htwo0 : 0 ≤ twoF S := by unfold twoF; split_ifs <;> norm_num
  calc (∏ q ∈ P2, sf n q) * ∏ q ∈ Pod, sf n q
      ≤ twoF S * (Real.exp (ORt S) * Real.exp (∑ q ∈ Eset n, (q:ℝ)⁻¹) * Real.exp (1/4)) :=
        mul_le_mul h2 hodd2 hpos2 htwo0
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]

end A234519New
namespace A234519Z92
lemma base_eq_one {p q : ℕ} (hp : p.Prime)
    (hdiv : p ∣ ∑ i ∈ Finset.range p, q^i) : (q : ZMod p) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hzero : (∑ i ∈ Finset.range p, (q : ZMod p)^i) = 0 := by
    have hh : ((∑ i ∈ Finset.range p, q^i : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    simpa only [Nat.cast_sum, Nat.cast_pow] using hh
  have hpow : (q : ZMod p)^p = 1 := by
    have hh := geom_sum_mul (q : ZMod p) p
    rw [hzero, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  simpa only [ZMod.pow_card] using hpow
lemma prime_square_not_dvd {p q : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hdiv : p ∣ ∑ i ∈ Finset.range p, q^i) :
    ¬ p^2 ∣ ∑ i ∈ Finset.range p, q^i := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq : (p:ℤ) ∣ (q:ℤ)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [base_eq_one hp hdiv, sub_self]
  have hnot : ¬ (p:ℤ) ∣ (q:ℤ) := by
    intro hd
    have hone : (p:ℤ) ∣ (1:ℤ) := by
      have h := dvd_sub hd hq
      simpa using h
    exact hpZ.not_dvd_one hone
  have hm : emultiplicity (p:ℤ) (∑ i ∈ Finset.range p, (q:ℤ)^i) = 1 := by
    simpa using (emultiplicity_geom_sum₂_eq_one (R:=ℤ) (x:=(q:ℤ)) (y:=1)
      hpZ hpodd hq hnot)
  have hnotpow : ¬ (p:ℤ)^2 ∣ ∑ i ∈ Finset.range p, (q:ℤ)^i := by
    apply not_pow_dvd_of_emultiplicity_lt
    rw [hm]
    norm_num
  intro h
  apply hnotpow
  exact_mod_cast h
end A234519Z92
namespace A234519Z39
lemma exists_other_prime {G p : ℕ} (hp : p.Prime) (hG : p < G) (hnot : ¬p^2 ∣ G) :
    ∃ r, r.Prime ∧ r ∣ G ∧ r ≠ p := by
  by_contra h
  have huniq : ∀ {r : ℕ}, r.Prime → r ∣ G → r = p := by
    intro r hr hd
    by_contra hne
    exact h ⟨r,hr,hd,hne⟩
  have hG0 : G ≠ 0 := by have := hp.two_le; omega
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hG0 huniq
  have hlen : 2 ≤ G.primeFactorsList.length := by
    by_contra hlen
    have hh : G.primeFactorsList.length = 0 ∨ G.primeFactorsList.length = 1 := by omega
    have hp2 := hp.two_le
    rcases hh with hh | hh <;> simp [hh] at heq <;> omega
  have hd : p^2 ∣ G := by
    rw [heq]
    exact pow_dvd_pow p hlen
  exact hnot hd
end A234519Z39
namespace A234519Z39
open Finset
lemma geom_gt_length {q l : ℕ} (hq : 2 ≤ q) (hl : 2 ≤ l) :
    l < ∑ i ∈ Finset.range l, q^i := by
  calc
    l = ∑ _i ∈ Finset.range l, (1:ℕ) := by simp
    _ < _ := by
      refine Finset.sum_lt_sum (fun i hi => Nat.one_le_pow _ _ (by omega)) ?_
      exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using (show 1 < q by omega)⟩
end A234519Z39
namespace A234519Z17
lemma prime_divisor_order_dvd {q l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hne : r ≠ l) (hd : r ∣ ∑ i ∈ Finset.range l, q^i) : l ∣ r-1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hzero : (∑ i ∈ Finset.range l, (q : ZMod r)^i) = 0 := by
    have hh : ((∑ i ∈ Finset.range l, q^i : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using hh
  have hpow : (q : ZMod r)^l = 1 := by
    have hh := geom_sum_mul (q : ZMod r) l
    rw [hzero, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hneone : (q : ZMod r) ≠ 1 := by
    intro hq
    have hlzero : (l : ZMod r) = 0 := by simpa [hq] using hzero
    have hrl : r ∣ l := (ZMod.natCast_eq_zero_iff _ _).1 hlzero
    have hreq : r = l := ((Nat.dvd_prime hl).1 hrl).resolve_left hr.ne_one
    exact hne hreq
  have horderdiv : orderOf (q : ZMod r) ∣ l := orderOf_dvd_of_pow_eq_one hpow
  have horderne : orderOf (q : ZMod r) ≠ 1 := by
    intro h
    exact hneone (orderOf_eq_one_iff.mp h)
  have horder : orderOf (q : ZMod r) = l :=
    ((Nat.dvd_prime hl).1 horderdiv).resolve_left horderne
  have hqne : (q : ZMod r) ≠ 0 := by
    intro hq
    rw [hq, zero_pow hl.ne_zero] at hpow
    exact zero_ne_one hpow
  have hdiv := ZMod.orderOf_dvd_card_sub_one hqne
  rw [horder] at hdiv
  exact hdiv
end A234519Z17

namespace A234519New
open Finset

def Tset (S : Finset ℕ) (l : ℕ) : Finset ℕ := S.filter (fun r => r = l ∨ r % l = 1)

theorem degree_choice {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ Eset n) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧
      (∃ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r % l = 1) ∧
      A234519GeomDvd.G q l ∈ Nat.factoredNumbers (Tset (ArithmeticFunction.sigma 1 n).primeFactors l) ∧
      q^(l-1) < A234519GeomDvd.G q l ∧ A234519GeomDvd.G q l ≤ 2*q^(l-1) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hh := Finset.mem_filter.mp hq
  have hqP := hh.1
  have hqprime := Nat.prime_of_mem_primeFactors hqP
  have hq2 : 2 ≤ q := hqprime.two_le
  have he1 : 1 ≤ n.factorization q :=
    hqprime.factorization_pos_of_dvd hn (Nat.mem_primeFactors.mp hqP).2.1
  obtain ⟨k, hk⟩ := hh.2.2
  have he3 : 3 ≤ n.factorization q + 1 := by omega
  have hodd : (n.factorization q + 1) % 2 = 1 := by omega
  set l := (n.factorization q + 1).minFac with hl
  have hlp : l.Prime := Nat.minFac_prime (by omega)
  have hld : l ∣ n.factorization q + 1 := Nat.minFac_dvd _
  have hl2 : l ≠ 2 := by
    intro h2; rw [h2] at hld; omega
  have hlodd : Odd l := hlp.odd_of_ne_two hl2
  have hsig : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  have hdivG : A234519GeomDvd.G q l ∣ ArithmeticFunction.sigma 1 n := by
    have hdiv := A234519GeomDvd.geom_dvd_of_dvd q l (n.factorization q+1) hld
    have hsigma := A234519SigmaFactor.geom_factor_dvd_sigma hn hqP
    exact dvd_trans hdiv (by simpa [A234519GeomDvd.G] using hsigma)
  have hsmS := A234519DvdSmooth.dvd_is_smooth hsig hdivG
  -- a prime r ≠ l divides G
  have hGgt : l < A234519GeomDvd.G q l := by
    simpa [A234519GeomDvd.G] using A234519Z39.geom_gt_length hq2 hlp.two_le
  have hnot : ¬ l^2 ∣ A234519GeomDvd.G q l := by
    by_cases hd : l ∣ A234519GeomDvd.G q l
    · exact A234519Z92.prime_square_not_dvd hlp hlodd (by simpa [A234519GeomDvd.G] using hd)
    · intro hsq
      exact hd (dvd_trans (dvd_pow_self l (by decide : (2:ℕ) ≠ 0)) hsq)
  obtain ⟨r, hr, hrdiv, hrne⟩ := A234519Z39.exists_other_prime hlp hGgt hnot
  have hrS : r ∈ S := (Nat.mem_factoredNumbers'.mp hsmS) r hr hrdiv
  have hmod_of : ∀ s : ℕ, s.Prime → s ∣ A234519GeomDvd.G q l → s ≠ l → s % l = 1 := by
    intro s hs hsd hsl
    have h := A234519Z17.prime_divisor_order_dvd hlp hs hsl (by simpa [A234519GeomDvd.G] using hsd)
    obtain ⟨c, hc⟩ := h
    have hs1 := hs.one_le
    have hl2' := hlp.two_le
    rw [show s = 1 + l * c by omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hGT : A234519GeomDvd.G q l ∈ Nat.factoredNumbers (Tset S l) := by
    apply Nat.mem_factoredNumbers'.mpr
    intro s hs hsd
    refine Finset.mem_filter.mpr ⟨(Nat.mem_factoredNumbers'.mp hsmS) s hs hsd, ?_⟩
    by_cases hsl : s = l
    · exact Or.inl hsl
    · exact Or.inr (hmod_of s hs hsd hsl)
  have heq : l - 1 + 1 = l := Nat.sub_add_cancel hlp.one_le
  have hlow := A234519GeomBounds.geom_lower q (l-1) (by have := hlp.two_le; omega)
  have hhigh := A234519GeomBounds.geom_upper q (l-1) hq2
  rw [heq] at hlow hhigh
  refine ⟨l, hlp, hl2, ⟨r, hrS, hmod_of r hr hrdiv hrne⟩, hGT, ?_, ?_⟩
  · simpa [A234519GeomBounds.G, A234519GeomDvd.G] using hlow
  · have : A234519GeomDvd.G q l < 2*q^(l-1) := by
      simpa [A234519GeomBounds.G, A234519GeomDvd.G] using hhigh
    omega

end A234519New

namespace A234519New
open Finset

theorem euler_factor_le (r : ℕ) (hr : r.Prime) {s : ℝ} (hs : 0 < s) :
    (1 - (r:ℝ)^(-s))⁻¹ ≤ 1 + 1/(s * Real.log r) := by
  have hr1 : (1:ℝ) < r := by exact_mod_cast hr.one_lt
  have hlog : 0 < Real.log r := Real.log_pos hr1
  have hx : 0 < s * Real.log r := mul_pos hs hlog
  have heq : (r:ℝ)^(-s) = Real.exp (-(s * Real.log r)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1; ring
  rw [heq]
  have h := A234519ExpDenominator.inverse_one_sub_exp_neg hx
  simpa [one_div] using h

theorem tail_bound (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {l : ℕ} (hl : 2 ≤ l)
    {X : ℝ} (hX : 0 < X) (A : Finset ℕ)
    (hA : ∀ q ∈ A, X ≤ (q:ℝ) ∧ A234519GeomDvd.G q l ∈ Nat.factoredNumbers T ∧
      0 < A234519GeomDvd.G q l ∧ A234519GeomDvd.G q l ≤ 2*q^(l-1)) :
    ∑ q ∈ A, (q:ℝ)⁻¹ ≤ (Real.sqrt 2 / Real.sqrt X) * ∏ r ∈ T, (1 + 2*((l:ℝ)-1)/Real.log r) := by
  set D := l - 1 with hD
  have hD0 : 0 < D := by omega
  have hDr : (0:ℝ) < D := by exact_mod_cast hD0
  set s : ℝ := 1/(2*(D:ℝ)) with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := (2:ℝ)^s / Real.sqrt X with hC
  have hC0 : 0 ≤ C := by positivity
  have hinj : Set.InjOn (fun q => A234519GeomDvd.G q l) A := by
    intro x _ y _ hxy
    exact A234519GeomInjective.geom_injective hl (by simpa [A234519GeomInjective.G, A234519GeomDvd.G] using hxy)
  have hmain := A234519SmoothEuler.injective_weighted_bound T A hT s C hs0 hC0
    (fun q => A234519GeomDvd.G q l) (fun q hq => (hA q hq).2.1) hinj (by
      intro q hq
      obtain ⟨hXq, _, hGpos, hGle⟩ := hA q hq
      have hG : (0:ℝ) < (A234519GeomDvd.G q l : ℝ) := by exact_mod_cast hGpos
      have hgeom : (A234519GeomDvd.G q l : ℝ) ≤ 2*(q:ℝ)^D := by exact_mod_cast hGle
      have h := A234519TailPointwise.geometric_bound hX hXq hG hD0 hgeom
      simpa [C, s] using h)
  have hprod : (∏ p ∈ T, (1 - (p:ℝ)^(-s))⁻¹) ≤ ∏ r ∈ T, (1 + 2*((l:ℝ)-1)/Real.log r) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1:ℝ) < p := by exact_mod_cast (hT p hp).one_lt
      have hpw : (p:ℝ)^(-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      have h := euler_factor_le p (hT p hp) hs0
      have hDl : (D:ℝ) = (l:ℝ) - 1 := by
        rw [hD]; push_cast [Nat.cast_sub (by omega : 1 ≤ l)]; ring
      have he : 1/(s * Real.log p) = 2*((l:ℝ)-1)/Real.log p := by
        rw [hs, ← hDl]; field_simp
      rw [he] at h; exact h
  have hCle : C ≤ Real.sqrt 2 / Real.sqrt X := by
    have h2 := A234519TailRpow.two_rpow_bound hD0
    rw [← Real.sqrt_eq_rpow] at h2
    exact div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg X)
  have hP0 : 0 ≤ ∏ r ∈ T, (1 + 2*((l:ℝ)-1)/Real.log r) := by
    apply Finset.prod_nonneg
    intro r hr
    have hr1 : (1:ℝ) < r := by exact_mod_cast (hT r hr).one_lt
    have : 0 < Real.log r := Real.log_pos hr1
    have : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    positivity
  calc ∑ q ∈ A, (q:ℝ)⁻¹ ≤ C * ∏ p ∈ T, (1 - (p:ℝ)^(-s))⁻¹ := hmain
    _ ≤ C * ∏ r ∈ T, (1 + 2*((l:ℝ)-1)/Real.log r) := mul_le_mul_of_nonneg_left hprod hC0
    _ ≤ (Real.sqrt 2 / Real.sqrt X) * ∏ r ∈ T, (1 + 2*((l:ℝ)-1)/Real.log r) :=
        mul_le_mul_of_nonneg_right hCle hP0

end A234519New


namespace A234519New
open Finset A234519C

theorem Gc_eq (l q : ℕ) (hq : 2 ≤ q) : Gc l q = A234519GeomDvd.G q l := by
  unfold Gc A234519GeomDvd.G
  rw [Nat.geomSum_eq hq]

theorem Gc_strictMono {l : ℕ} (hl : 2 ≤ l) {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : Gc l a < Gc l b := by
  rw [Gc_eq l a ha, Gc_eq l b (by omega)]
  exact A234519GeomInjective.geom_strictMono hl hab

theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by simpa using h
theorem ble_f {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (by simpa using h')
theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa [Nat.blt] using h
theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (by simpa [Nat.blt] using h')
theorem beq_t {a b : ℕ} (h : a = b) : Nat.beq a b = true := by simpa using h
theorem beq_f {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (by simpa using h')

theorem bs_succ (l M fuel lo hi : ℕ) : bs l M (fuel+1) lo hi =
    (bif Nat.ble hi (lo+1) then lo else
      bif Nat.ble (Gc l ((lo+hi)/2)) M then bs l M fuel ((lo+hi)/2) hi else bs l M fuel lo ((lo+hi)/2)) := rfl

theorem bs_zero (l M lo hi : ℕ) : bs l M 0 lo hi = lo := rfl

theorem bs_spec {l M : ℕ} : ∀ fuel lo hi, lo < hi → hi - lo ≤ 2^fuel →
    Gc l lo ≤ M → M < Gc l hi →
    lo ≤ bs l M fuel lo hi ∧ bs l M fuel lo hi < hi ∧ Gc l (bs l M fuel lo hi) ≤ M ∧
      M < Gc l (bs l M fuel lo hi + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hd hlo hhi
    rw [bs_zero]
    have : hi = lo + 1 := by simp at hd; omega
    subst this
    exact ⟨le_refl _, by omega, hlo, hhi⟩
  | succ f ih =>
    intro lo hi hlt hd hlo hhi
    rw [bs_succ]
    by_cases hc : hi ≤ lo + 1
    · rw [ble_t hc]
      simp only [cond_true]
      have : hi = lo + 1 := by omega
      subst this
      exact ⟨le_refl _, by omega, hlo, hhi⟩
    · rw [ble_f hc]
      simp only [cond_false]
      have hmid1 : lo < (lo+hi)/2 := by omega
      have hmid2 : (lo+hi)/2 < hi := by omega
      have hpow : 2^(f+1) = 2*2^f := by rw [pow_succ]; ring
      by_cases hm : Gc l ((lo+hi)/2) ≤ M
      · rw [ble_t hm]
        simp only [cond_true]
        have h := ih ((lo+hi)/2) hi hmid2 (by omega) hm hhi
        exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
      · rw [ble_f hm]
        simp only [cond_false]
        have h := ih lo ((lo+hi)/2) hmid1 (by omega) hlo (by omega)
        exact ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩

theorem bs_find {l : ℕ} (hl : 2 ≤ l) {q X : ℕ} (hq3 : 3 ≤ q) (hqX : q < X) (hX : X ≤ 2^64) :
    bs l (Gc l q) 64 3 X = q := by
  have hlo : Gc l 3 ≤ Gc l q := by
    rcases Nat.eq_or_lt_of_le hq3 with h | h
    · rw [h]
    · exact (Gc_strictMono hl (by norm_num) h).le
  have hhi : Gc l q < Gc l X := Gc_strictMono hl (by omega) hqX
  obtain ⟨h1, h2, h3, h4⟩ := bs_spec (l := l) (M := Gc l q) 64 3 X (by omega) (by omega) hlo hhi
  set r := bs l (Gc l q) 64 3 X
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hle : Gc l (r+1) ≤ Gc l q := by
      rcases Nat.eq_or_lt_of_le (show r + 1 ≤ q by omega) with h' | h'
      · rw [h']
      · exact (Gc_strictMono hl (by omega) h').le
    omega
  · have := Gc_strictMono hl (by omega) h
    omega

theorem tdAux_succ (n fuel d : ℕ) : tdAux n (fuel+1) d =
    (bif Nat.blt n (d*d) then true else bif Nat.beq (n % d) 0 then false else tdAux n fuel (d+1)) := rfl

theorem tdAux_prime {n : ℕ} (hn : n.Prime) : ∀ fuel d, 2 ≤ d → tdAux n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    rw [tdAux_succ]
    by_cases h : n < d*d
    · rw [blt_t h]; rfl
    · rw [blt_f h]
      simp only [cond_false]
      have hdn : d < n := by nlinarith
      have hnd : n % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hn).mp hdvd with h1 | h1 <;> omega
      rw [beq_f hnd]
      exact ih (d+1) (by omega)

theorem isPrimeTD_of_prime {n : ℕ} (hn : n.Prime) : isPrimeTD n = true := by
  unfold isPrimeTD
  rw [ble_t hn.two_le, tdAux_prime hn n 2 (le_refl 2)]
  rfl

theorem powsAux_succ (r B fuel c : ℕ) : powsAux r B (fuel+1) c =
    (bif Nat.ble c B then c :: powsAux r B fuel (c*r) else []) := rfl

theorem powsAux_mem {r B : ℕ} : ∀ fuel c j, j < fuel → c * r^j ≤ B → (∀ i ≤ j, c * r^i ≤ c * r^j) →
    c * r^j ∈ powsAux r B fuel c := by
  intro fuel
  induction fuel with
  | zero => intro c j hj; omega
  | succ f ih =>
    intro c j hj hB hmono
    rw [powsAux_succ]
    have hc : c ≤ B := by
      have := hmono 0 (Nat.zero_le _)
      simp at this; omega
    rw [ble_t hc]
    simp only [cond_true]
    rcases j with _ | j
    · simp
    · apply List.mem_cons_of_mem
      have h := ih (c*r) j (by omega) (by rw [Nat.mul_assoc, ← pow_succ']; exact hB) (by
        intro i hi
        have := hmono (i+1) (by omega)
        rw [Nat.mul_assoc, ← pow_succ', Nat.mul_assoc, ← pow_succ']
        exact this)
      rw [Nat.mul_assoc, ← pow_succ'] at h
      exact h

theorem pow_mem_pows {r B j : ℕ} (hr : 2 ≤ r) (hB : r^j ≤ B) : r^j ∈ pows r B := by
  unfold pows
  have hB0 : B ≠ 0 := by have := Nat.one_le_pow j r (by omega); omega
  have hj : j ≤ Nat.log2 B := by
    rw [Nat.le_log2 hB0]
    exact (Nat.pow_le_pow_left hr j).trans hB
  have h := powsAux_mem (r := r) (B := B) (Nat.log2 B + 2) 1 j (by omega) (by simpa using hB) (by
    intro i hi
    simpa using Nat.pow_le_pow_right (by omega) hi)
  simpa using h

theorem smoothList_complete : ∀ (T : List ℕ), (∀ p ∈ T, p.Prime) → T.Nodup →
    ∀ B M, M ∈ Nat.factoredNumbers T.toFinset → 0 < M → M ≤ B → M ∈ smoothList T B := by
  intro T
  induction T with
  | nil =>
    intro _ _ B M hM hM0 _
    have h1 : M = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have := (Nat.mem_factoredNumbers'.mp hM) p hp hpd
      simp at this
    simp [smoothList, h1]
  | cons r T ih =>
    intro hT hnd B M hM hM0 hMB
    have hr : r.Prime := hT r (by simp)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (by simp [hp])
    have hnd' : T.Nodup := (List.nodup_cons.mp hnd).2
    have hrT : r ∉ T := (List.nodup_cons.mp hnd).1
    set v := M.factorization r
    set M' := M / r^v with hM'
    have hsplit : r^v * M' = M := Nat.ordProj_mul_ordCompl_eq_self M r
    have hM'0 : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h | h
      · rw [h] at hsplit; omega
      · exact h
    have hrv : 0 < r^v := pow_pos hr.pos v
    have hM'sm : M' ∈ Nat.factoredNumbers T.toFinset := by
      apply Nat.mem_factoredNumbers'.mpr
      intro p hp hpd
      have hpM : p ∣ M := dvd_trans hpd (Nat.ordCompl_dvd M r)
      have hpS := (Nat.mem_factoredNumbers'.mp hM) p hp hpM
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hpS
      rcases hpS with rfl | h
      · exact absurd hpd (Nat.not_dvd_ordCompl hp (by omega))
      · simpa using h
    have hpowB : r^v ≤ B := le_trans (Nat.le_of_dvd hM0 (Nat.ordProj_dvd M r)) hMB
    have hM'B : M' ≤ B / r^v := by
      rw [Nat.le_div_iff_mul_le hrv]
      rw [Nat.mul_comm]; omega
    have hmem := ih hT' hnd' (B / r^v) M' hM'sm hM'0 hM'B
    simp only [smoothList, List.mem_flatMap, List.mem_map]
    exact ⟨r^v, pow_mem_pows hr.two_le hpowB, M', hmem, hsplit⟩

theorem boxQs_complete {l : ℕ} (hl : 2 ≤ l) (T : List ℕ) (hT : ∀ p ∈ T, p.Prime) (hnd : T.Nodup)
    {X : ℕ} (hX : X ≤ 2^64) {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hqX : q < X)
    (hsm : A234519GeomDvd.G q l ∈ Nat.factoredNumbers T.toFinset) : q ∈ boxQs l T X := by
  unfold boxQs
  rw [List.mem_filterMap]
  refine ⟨Gc l q, ?_, ?_⟩
  · apply smoothList_complete T hT hnd
    · rw [Gc_eq l q (by omega)]; exact hsm
    · rw [Gc_eq l q (by omega)]
      unfold A234519GeomDvd.G
      exact Finset.sum_pos (fun i _ => pow_pos (by omega) i) (by simp; omega)
    · exact (Gc_strictMono hl (by omega) hqX).le
  · have hlo : Gc l 3 ≤ Gc l q := by
      rcases Nat.eq_or_lt_of_le hq3 with h | h
      · rw [h]
      · exact (Gc_strictMono hl (by norm_num) h).le
    rw [ble_t hlo]
    simp only [cond_true]
    rw [bs_find hl hq3 hqX hX, beq_t rfl, isPrimeTD_of_prime hq]
    rfl

end A234519New


namespace A234519New
open Finset A234519C

noncomputable def val (x : ℕ × ℕ) : ℝ := (x.1:ℝ)/(x.2:ℝ)

theorem val_nonneg (x : ℕ × ℕ) : 0 ≤ val x := by unfold val; positivity

theorem val_qadd {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    val (qadd x y) = val x + val y ∧ 0 < (qadd x y).2 := by
  unfold val qadd
  have hx' : (x.2:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  refine ⟨?_, Nat.mul_pos hx hy⟩
  push_cast
  field_simp

theorem val_qmul {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    val (qmul x y) = val x * val y ∧ 0 < (qmul x y).2 := by
  unfold val qmul
  refine ⟨?_, Nat.mul_pos hx hy⟩
  push_cast
  rw [mul_div_mul_comm]

theorem val_foldl_add : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ), 0 < acc.2 → (∀ x ∈ l, 0 < x.2) →
    val (l.foldl qadd acc) = val acc + (l.map val).sum ∧ 0 < (l.foldl qadd acc).2 := by
  intro l
  induction l with
  | nil => intro acc h _; simp [h]
  | cons a l ih =>
    intro acc hacc hl
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ha := hl a (by simp)
    obtain ⟨h1, h2⟩ := val_qadd hacc ha
    obtain ⟨h3, h4⟩ := ih (qadd acc a) h2 (fun x hx => hl x (by simp [hx]))
    refine ⟨?_, h4⟩
    rw [h3, h1]; ring

theorem val_foldl_mul : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ), 0 < acc.2 → (∀ x ∈ l, 0 < x.2) →
    val (l.foldl qmul acc) = val acc * (l.map val).prod ∧ 0 < (l.foldl qmul acc).2 := by
  intro l
  induction l with
  | nil => intro acc h _; simp [h]
  | cons a l ih =>
    intro acc hacc hl
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ha := hl a (by simp)
    obtain ⟨h1, h2⟩ := val_qmul hacc ha
    obtain ⟨h3, h4⟩ := ih (qmul acc a) h2 (fun x hx => hl x (by simp [hx]))
    refine ⟨?_, h4⟩
    rw [h3, h1]; ring

theorem val_qsum (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, 0 < x.2) :
    val (qsum l) = (l.map val).sum ∧ 0 < (qsum l).2 := by
  have h := val_foldl_add l (0,1) (by norm_num) hl
  unfold qsum
  simpa [val] using h

theorem val_qprod (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, 0 < x.2) :
    val (qprod l) = (l.map val).prod ∧ 0 < (qprod l).2 := by
  have h := val_foldl_mul l (0+1,1) (by norm_num) hl
  unfold qprod
  simpa [val] using h

theorem lnLow_spec {r : ℕ} (hr : 2 ≤ r) :
    0 < (lnLow r).1 ∧ 0 < (lnLow r).2 ∧ val (lnLow r) ≤ Real.log r := by
  have hr0 : r ≠ 0 := by omega
  set k := Nat.log2 r with hk
  have hk' : k = Nat.log 2 r := Nat.log2_eq_log_two
  have hpow : 2^k ≤ r := by rw [hk']; exact Nat.pow_log_le_self 2 hr0
  have hk1 : 1 ≤ k := by rw [hk, Nat.le_log2 hr0]; simpa using hr
  refine ⟨?_, by unfold lnLow; omega, ?_⟩
  · unfold lnLow; rw [← hk]; positivity
  · unfold val lnLow
    rw [← hk]
    have hrR : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hpR : (0:ℝ) < (2:ℝ)^k := by positivity
    have hpowR : ((2^k : ℕ):ℝ) ≤ r := by exact_mod_cast hpow
    push_cast [Nat.cast_sub hpow] at hpowR ⊢
    have hlog : Real.log r = k * Real.log 2 + Real.log ((r:ℝ)/2^k) := by
      rw [Real.log_div hrR.ne' hpR.ne', Real.log_pow]; ring
    have hl2 := Real.log_two_gt_d9
    have hx : 1 - ((r:ℝ)/2^k)⁻¹ ≤ Real.log ((r:ℝ)/2^k) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [inv_div] at hx
    have hkR : (0:ℝ) ≤ k := by positivity
    rw [div_le_iff₀ (by positivity), hlog]
    have e1 : ((k:ℝ) * 6931 * r + 10000 * (r - 2^k)) = 10000 * r * ((k:ℝ) * (6931/10000) + (1 - 2^k/r)) := by
      field_simp
    rw [e1]
    have : (k:ℝ) * (6931/10000) + (1 - 2^k/r) ≤ k * Real.log 2 + Real.log (r/2^k) := by
      nlinarith
    nlinarith

theorem tailFactor_spec {l r : ℕ} (hl : 1 ≤ l) (hr : 2 ≤ r) :
    0 < (tailFactor l r).2 ∧ 1 + 2*((l:ℝ)-1)/Real.log r ≤ val (tailFactor l r) := by
  obtain ⟨h1, h2, h3⟩ := lnLow_spec hr
  refine ⟨h1, ?_⟩
  have hv : 0 < val (lnLow r) := by unfold val; positivity
  have heq : val (tailFactor l r) = 1 + 2*((l:ℝ)-1)/val (lnLow r) := by
    unfold val tailFactor
    have h1' : ((lnLow r).1:ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : ((lnLow r).2:ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast [Nat.cast_sub hl]
    field_simp
  rw [heq]
  have hlR : (0:ℝ) ≤ (l:ℝ) - 1 := by
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  gcongr

theorem expUB_spec {x : ℕ × ℕ} {N : ℕ} (hN : 0 < N) (hx2 : 0 < x.2) (hx : x.1 < N * x.2) :
    0 < (expUB x N).2 ∧ Real.exp (val x) ≤ val (expUB x N) := by
  unfold expUB
  refine ⟨pow_pos (by omega) N, ?_⟩
  unfold val
  simp only
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hx2R : (0:ℝ) < x.2 := by exact_mod_cast hx2
  have hxR : (x.1:ℝ) < N * x.2 := by exact_mod_cast hx
  set t : ℝ := (x.1:ℝ)/(N * x.2) with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; exact hxR
  have ht0 : 0 ≤ t := by positivity
  have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at h
    rw [le_inv_comm₀ (Real.exp_pos t) (by linarith)]
    linarith
  have hpow : Real.exp ((x.1:ℝ)/x.2) = (Real.exp t)^N := by
    rw [← Real.exp_nat_mul, ht]; congr 1; field_simp
  rw [hpow]
  have hcast : (((N * x.2 - x.1 : ℕ)) : ℝ) = N * x.2 - x.1 := by
    rw [Nat.cast_sub hx.le]; push_cast; ring
  push_cast
  rw [hcast, ← div_pow]
  apply pow_le_pow_left₀ (Real.exp_pos t).le
  have heq : (N:ℝ) * x.2 / (N * x.2 - x.1) = (1 - t)⁻¹ := by
    rw [ht]; field_simp
  rw [heq]; exact hexp

end A234519New


namespace A234519New
open Finset A234519C

theorem Tl_toFinset (ps : List ℕ) (l : ℕ) : (Tl ps l).toFinset = Tset ps.toFinset l := by
  ext r
  simp [Tl, Tset, List.mem_filter, Nat.beq_eq_true_eq]

theorem sum_toFinset_le (l : List ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ l.toFinset, f x) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]; linarith [hf a]
    · rw [Finset.sum_insert h]; linarith

theorem sqrt_four_pow (m : ℕ) : Real.sqrt ((4:ℝ)^m) = 2^m := by
  rw [show (4:ℝ)^m = (2^m)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]

theorem sqrt_two_le : Real.sqrt 2 ≤ 14143/10000 := by
  rw [show (14143/10000:ℝ) = Real.sqrt ((14143/10000)^2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem fiber_box {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hps : ps.toFinset = (ArithmeticFunction.sigma 1 n).primeFactors) (hnd : ps.Nodup)
    (l : ℕ) (hl : 3 ≤ l) (m : ℕ) (hm : m ≤ 32) (A : Finset ℕ)
    (hA : ∀ q ∈ A, q ∈ Eset n ∧
      A234519GeomDvd.G q l ∈ Nat.factoredNumbers (Tset (ArithmeticFunction.sigma 1 n).primeFactors l) ∧
      q^(l-1) < A234519GeomDvd.G q l ∧ A234519GeomDvd.G q l ≤ 2*q^(l-1)) :
    ∑ q ∈ A, (q:ℝ)⁻¹ ≤ val (boxUB l (Tl ps l) m) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set T := Tl ps l with hT
  have hTf : T.toFinset = Tset S l := by rw [hT, Tl_toFinset, hps]
  have hTp : ∀ p ∈ T, p.Prime := by
    intro p hp
    have : p ∈ T.toFinset := List.mem_toFinset.mpr hp
    rw [hTf] at this
    exact hSp p (Finset.mem_filter.mp this).1
  have hTnd : T.Nodup := List.Nodup.filter _ hnd
  set X : ℕ := 4^m with hX
  have hX64 : X ≤ 2^64 := by
    rw [hX, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqprop : ∀ q ∈ A, q.Prime ∧ 3 ≤ q := by
    intro q hq
    have h := Finset.mem_filter.mp (hA q hq).1
    have hp := Nat.prime_of_mem_primeFactors h.1
    have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h.2.1)
    exact ⟨hp, by have := hp.two_le; omega⟩
  -- split
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun q => q < X) (fun q : ℕ => (q:ℝ)⁻¹)
  -- small part
  have hsmall : (∑ q ∈ A.filter (fun q => q < X), (q:ℝ)⁻¹) ≤
      ((boxQs l T X).map (fun q : ℕ => (q:ℝ)⁻¹)).sum := by
    have hsub : A.filter (fun q => q < X) ⊆ (boxQs l T X).toFinset := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨hqp, hq3⟩ := hqprop q hq'.1
      apply List.mem_toFinset.mpr
      apply boxQs_complete (by omega) T hTp hTnd hX64 hqp hq3 hq'.2
      rw [hTf]; exact (hA q hq'.1).2.1
    calc (∑ q ∈ A.filter (fun q => q < X), (q:ℝ)⁻¹) ≤ ∑ q ∈ (boxQs l T X).toFinset, (q:ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := sum_toFinset_le _ _ (fun _ => by positivity)
  -- big part
  have hbig : (∑ q ∈ A.filter (fun q => ¬ q < X), (q:ℝ)⁻¹) ≤
      (Real.sqrt 2 / Real.sqrt ((4:ℝ)^m)) * ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) := by
    apply tail_bound (Tset S l) (fun p hp => hSp p (Finset.mem_filter.mp hp).1) (by omega) (by positivity)
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    obtain ⟨_, h2, h3, h4⟩ := hA q hq'.1
    refine ⟨?_, h2, by omega, h4⟩
    have : X ≤ q := by omega
    have : ((X:ℕ):ℝ) ≤ q := by exact_mod_cast this
    simpa [hX] using this
  -- tail value
  have htf : ∀ r ∈ T, 0 < (tailFactor l r).2 ∧ 1 + 2*((l:ℝ)-1)/Real.log r ≤ val (tailFactor l r) :=
    fun r hr => tailFactor_spec (by omega) (hTp r hr).two_le
  obtain ⟨hqp1, hqp2⟩ := val_qprod (T.map (tailFactor l)) (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (htf r hr).1)
  have hprodle : (∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r)) ≤ val (qprod (T.map (tailFactor l))) := by
    rw [hqp1, List.map_map, ← List.prod_toFinset _ hTnd, hTf]
    apply Finset.prod_le_prod
    · intro r hr
      have hrp := hSp r (Finset.mem_filter.mp hr).1
      have : 0 < Real.log r := Real.log_pos (by exact_mod_cast hrp.one_lt)
      have : (0:ℝ) ≤ (l:ℝ) - 1 := by
        have : (3:ℝ) ≤ l := by exact_mod_cast hl
        linarith
      positivity
    · intro r hr
      rw [← hTf] at hr
      exact (htf r (List.mem_toFinset.mp hr)).2
  have htail : (Real.sqrt 2 / Real.sqrt ((4:ℝ)^m)) * ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) ≤
      val (tailUB l T m) := by
    unfold tailUB
    obtain ⟨hv, _⟩ := val_qmul (x := (14143, 10000*2^m)) (by simp) hqp2
    rw [hv, sqrt_four_pow]
    have hc : Real.sqrt 2 / 2^m ≤ val (14143, 10000*2^m) := by
      unfold val; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := sqrt_two_le
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) m]
    have h0 : 0 ≤ ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) := by
      apply Finset.prod_nonneg
      intro r hr
      have hrp := hSp r (Finset.mem_filter.mp hr).1
      have : 0 < Real.log r := Real.log_pos (by exact_mod_cast hrp.one_lt)
      have : (0:ℝ) ≤ (l:ℝ) - 1 := by
        have : (3:ℝ) ≤ l := by exact_mod_cast hl
        linarith
      positivity
    exact mul_le_mul hc hprodle h0 (val_nonneg _)
  -- box value
  obtain ⟨hbs1, hbs2⟩ := val_qsum ((boxQs l T X).map (fun q => (1, max q 1))) (by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    simp)
  have hlist : ((boxQs l T X).map (fun q : ℕ => (q:ℝ)⁻¹)).sum ≤
      val (qsum ((boxQs l T X).map (fun q => (1, max q 1)))) := by
    rw [hbs1, List.map_map]
    apply List.sum_le_sum
    intro q _
    simp only [Function.comp, val]
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp
    · rw [max_eq_left h]; simp
  have htub : 0 < (tailUB l T m).2 := by
    unfold tailUB
    exact (val_qmul (x := (14143, 10000*2^m)) (by simp) hqp2).2
  unfold boxUB
  rw [(val_qadd hbs2 htub).1, ← hsplit]
  have : (Real.sqrt 2 / Real.sqrt ((4:ℝ)^m)) * ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) ≤ val (tailUB l T m) := htail
  linarith

end A234519New


namespace A234519New
open Finset A234519C

theorem tdAux_false {n d : ℕ} (hd2 : 2 ≤ d) (hdd : d*d ≤ n) (hdn : d ∣ n) :
    ∀ fuel d0, 2 ≤ d0 → d0 ≤ d → d - d0 < fuel → tdAux n fuel d0 = false := by
  intro fuel
  induction fuel with
  | zero => intro d0 _ _ h; omega
  | succ f ih =>
    intro d0 h0 hle hlt
    rw [tdAux_succ]
    have h1 : ¬ n < d0*d0 := by nlinarith
    rw [blt_f h1]
    simp only [cond_false]
    by_cases hm : n % d0 = 0
    · rw [beq_t hm]; rfl
    · rw [beq_f hm]
      simp only [cond_false]
      have hne : d0 ≠ d := by
        rintro rfl; exact hm (Nat.mod_eq_zero_of_dvd hdn)
      exact ih (d0+1) (by omega) (by omega) (by omega)

theorem prime_of_isPrimeTD {n : ℕ} (h : isPrimeTD n = true) : n.Prime := by
  unfold isPrimeTD at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hn2 : 2 ≤ n := by simpa using h1
  by_contra hnp
  have hmf := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hmp : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hdd : n.minFac * n.minFac ≤ n := by nlinarith
  have := tdAux_false hmp hdd (Nat.minFac_dvd n) n 2 (le_refl 2) hmp (by
    have : n.minFac ≤ n := Nat.minFac_le (by omega)
    omega)
  rw [this] at h2; exact absurd h2 (by simp)

theorem nodupB_of_nodup : ∀ (l : List ℕ), l.Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have h' := List.nodup_cons.mp h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih h'.2⟩
    rw [Bool.eq_false_iff]
    intro hc
    exact h'.1 (List.contains_iff_mem.mp hc)

theorem le_maxL : ∀ (l : List ℕ) (acc r : ℕ), (r ∈ l ∨ r ≤ acc) → r ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc r h; simp at h; simpa using h
  | cons a l ih =>
    intro acc r h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact le_max_right _ _
      · left; exact h
    · right; exact le_trans h (le_max_left _ _)


/-- shared hypotheses about a computed prime list -/
structure PsGood (ps : List ℕ) (S : Finset ℕ) : Prop where
  toF : ps.toFinset = S
  nd : ps.Nodup
  pr : ∀ p ∈ ps, p.Prime

theorem prod_eq (ps : List ℕ) (S : Finset ℕ) (h : PsGood ps S) (f : ℕ → ℝ) :
    ∏ p ∈ S, f p = (ps.map f).prod := by
  rw [← h.toF, List.prod_toFinset _ h.nd]

theorem ORt_eq {ps : List ℕ} {S : Finset ℕ} (h : PsGood ps S) :
    0 < (Oterm ps (ps.prod)).2 ∧ ORt S = val (Oterm ps (ps.prod)) := by
  have hS : ∀ p ∈ S, p.Prime := fun p hp => h.pr p (by rw [← List.mem_toFinset, h.toF]; exact hp)
  have e1 : ps.prod = ∏ p ∈ S, p := by rw [← h.toF, List.prod_toFinset _ h.nd]; simp
  have e2 : (ps.map (fun p => p - 1)).prod = ∏ p ∈ S, (p - 1) := by
    rw [← h.toF, List.prod_toFinset _ h.nd]
  have hphi : 0 < ∏ p ∈ S, (p - 1) := by
    apply Finset.prod_pos
    intro p hp; have := (hS p hp).two_le; omega
  have hle : ∏ p ∈ S, (p - 1) ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
  unfold Oterm ORt
  rw [e1, e2]
  by_cases h2 : 2 ∈ S
  · have hc : ps.contains 2 = true := List.contains_iff_mem.mpr (by rw [← List.mem_toFinset, h.toF]; exact h2)
    rw [hc]
    simp only [cond_true, if_pos h2]
    refine ⟨by show 0 < 6 * _; exact Nat.mul_pos (by norm_num) hphi, ?_⟩
    unfold Ufac val
    have hU : (∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹) = ((∏ p ∈ S, p : ℕ):ℝ) / ((∏ p ∈ S, (p - 1) : ℕ):ℝ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 := (hS p hp).two_le
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      have : (2:ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (p:ℝ) ≠ 0 := by linarith
      have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hU]
    have hphiR : (0:ℝ) < ((∏ p ∈ S, (p - 1) : ℕ):ℝ) := by exact_mod_cast hphi
    rw [Nat.cast_sub (show ∏ p ∈ S, (p - 1) ≤ 3 * ∏ p ∈ S, p by omega), Nat.cast_mul, Nat.cast_mul]
    generalize ((∏ p ∈ S, p : ℕ):ℝ) = a at *
    generalize ((∏ p ∈ S, (p - 1) : ℕ):ℝ) = b at *
    field_simp
    ring
  · have hc : ps.contains 2 = false := by
      rw [Bool.eq_false_iff]; intro hc
      exact h2 (by rw [← h.toF, List.mem_toFinset]; exact List.contains_iff_mem.mp hc)
    rw [hc]
    simp [if_neg h2, val]

theorem twoF_eq {ps : List ℕ} {S : Finset ℕ} (h : PsGood ps S) : twoF S = (twoFc ps : ℝ) := by
  unfold twoF twoFc
  by_cases hx : ∃ r ∈ S, r % 4 = 3
  · rw [if_pos hx]
    have : ps.any (fun r => Nat.beq (r % 4) 3) = true := by
      obtain ⟨r, hr, h3⟩ := hx
      rw [List.any_eq_true]
      exact ⟨r, by rw [← List.mem_toFinset, h.toF]; exact hr, beq_t h3⟩
    simp [this]
  · rw [if_neg hx]
    have : ps.any (fun r => Nat.beq (r % 4) 3) = false := by
      rw [Bool.eq_false_iff]; intro hc
      rw [List.any_eq_true] at hc
      obtain ⟨r, hr, h3⟩ := hc
      exact hx ⟨r, by rw [← h.toF, List.mem_toFinset]; exact hr, by simpa using h3⟩
    simp [this]

theorem finalOK_spec {ps : List ℕ} {R : ℕ} {x extra : ℕ × ℕ} (hx2 : 0 < x.2) (he2 : 0 < extra.2)
    (h : finalOK ps R x extra = true) :
    (3/2:ℝ) * twoFc ps * Real.exp (val x) * val extra ≤ R := by
  unfold finalOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hx : x.1 < 128 * x.2 := by simpa [Nat.blt] using h1
  have h2' : 3*twoFc ps*(expUB x 128).1*extra.1 ≤ 2*R*(expUB x 128).2*extra.2 := by simpa using h2
  obtain ⟨hE2, hE⟩ := expUB_spec (N := 128) (by norm_num) hx2 hx
  have hE2R : (0:ℝ) < (expUB x 128).2 := by exact_mod_cast hE2
  have he2R : (0:ℝ) < extra.2 := by exact_mod_cast he2
  have hR : (3:ℝ)*twoFc ps*(expUB x 128).1*extra.1 ≤ 2*R*(expUB x 128).2*extra.2 := by exact_mod_cast h2'
  have hv : (3/2:ℝ) * twoFc ps * val (expUB x 128) * val extra ≤ R := by
    unfold val
    rw [show (3/2:ℝ) * twoFc ps * ((expUB x 128).1 / (expUB x 128).2) * (extra.1/extra.2) =
      (3*twoFc ps*(expUB x 128).1*extra.1) / (2*((expUB x 128).2*extra.2)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have htw : (0:ℝ) ≤ twoFc ps := by positivity
  have hex : 0 ≤ val extra := val_nonneg _
  calc (3/2:ℝ) * twoFc ps * Real.exp (val x) * val extra ≤ (3/2:ℝ) * twoFc ps * val (expUB x 128) * val extra := by
        gcongr
    _ ≤ R := hv

end A234519New

namespace A234519New
open Finset A234519C

theorem log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  norm_num at this ⊢; linarith

theorem crude_factor {r l : ℕ} (hr : r.Prime) (hl : l.Prime) (hl2 : l ≠ 2) (hrl : r = l ∨ r % l = 1) :
    1 + 2*((l:ℝ)-1)/Real.log r ≤ (if r = l then 2 else 1) * (r:ℝ) := by
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hlodd := Nat.odd_iff.mp (hl.odd_of_ne_two hl2)
  have hr3 : 3 ≤ r := by
    rcases hrl with rfl | h
    · exact hl3
    · by_contra hlt
      have : r = 2 := by have := hr.two_le; omega
      subst this; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have hlog : 1 ≤ Real.log r := by
    have := log_three_gt_one
    have : Real.log 3 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr3)
    linarith
  have hlR : (3:ℝ) ≤ l := by exact_mod_cast hl3
  have hfrac : 2*((l:ℝ)-1)/Real.log r ≤ 2*((l:ℝ)-1) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  by_cases heq : r = l
  · rw [if_pos heq]; subst heq; linarith
  · rw [if_neg heq, one_mul]
    have h1 : r % l = 1 := hrl.resolve_left heq
    have hge : 2*l+1 ≤ r := by
      obtain ⟨c, hc⟩ : ∃ c, r = 1 + l * c := ⟨r / l, by have := Nat.div_add_mod r l; omega⟩
      rcases c with _ | _ | c
      · omega
      · have hev : r % 2 = 0 := by omega
        have := hr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hev)
        omega
      · nlinarith
    have : (2*(l:ℝ)+1) ≤ r := by exact_mod_cast hge
    linarith

theorem crude_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) ≤ 2 * ((∏ p ∈ S, p : ℕ):ℝ) := by
  have hT : ∀ r ∈ Tset S l, r.Prime ∧ (r = l ∨ r % l = 1) := fun r hr =>
    ⟨hS r (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
  calc ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r)
      ≤ ∏ r ∈ Tset S l, ((if r = l then (2:ℝ) else 1) * (r:ℝ)) := by
        apply Finset.prod_le_prod
        · intro r hr
          have hr1 : (1:ℝ) < r := by exact_mod_cast (hT r hr).1.one_lt
          have : 0 < Real.log r := Real.log_pos hr1
          have : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by have := hl.two_le; omega)
          have : (0:ℝ) ≤ (l:ℝ) - 1 := by linarith
          positivity
        · intro r hr
          exact crude_factor (hT r hr).1 hl hl2 (hT r hr).2
    _ = (∏ r ∈ Tset S l, (if r = l then (2:ℝ) else 1)) * ∏ r ∈ Tset S l, (r:ℝ) := Finset.prod_mul_distrib
    _ ≤ 2 * ((∏ p ∈ S, p : ℕ):ℝ) := by
        rw [Finset.prod_ite_eq']
        have hsubN : ∏ r ∈ Tset S l, r ≤ ∏ p ∈ S, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
            (fun p hp _ => (hS p hp).one_lt.le)
        have hsub : (∏ r ∈ Tset S l, (r:ℝ)) ≤ ∏ p ∈ S, (p:ℝ) := by
          rw [← Nat.cast_prod, ← Nat.cast_prod]; exact_mod_cast hsubN
        have h0 : (0:ℝ) ≤ ∏ r ∈ Tset S l, (r:ℝ) := by positivity
        push_cast
        split_ifs <;> nlinarith

theorem H_decomp {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] (K : Finset ℕ) (F : ℕ → ℝ)
    (hK : ∀ l, l.Prime → l ≠ 2 → (∃ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r % l = 1) → l ∈ K)
    (hF0 : ∀ l ∈ K, 0 ≤ F l)
    (hF : ∀ l ∈ K, l.Prime → l ≠ 2 → ∀ A : Finset ℕ, (∀ q ∈ A, P q ∧ q ∈ Eset n ∧
      A234519GeomDvd.G q l ∈ Nat.factoredNumbers (Tset (ArithmeticFunction.sigma 1 n).primeFactors l) ∧
      q^(l-1) < A234519GeomDvd.G q l ∧ A234519GeomDvd.G q l ≤ 2*q^(l-1)) → ∑ q ∈ A, (q:ℝ)⁻¹ ≤ F l) :
    ∑ q ∈ (Eset n).filter P, (q:ℝ)⁻¹ ≤ ∑ l ∈ K, F l := by
  classical
  have hch : ∀ q, ∃ l : ℕ, q ∈ Eset n → (l.Prime ∧ l ≠ 2 ∧
      (∃ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r % l = 1) ∧
      A234519GeomDvd.G q l ∈ Nat.factoredNumbers (Tset (ArithmeticFunction.sigma 1 n).primeFactors l) ∧
      q^(l-1) < A234519GeomDvd.G q l ∧ A234519GeomDvd.G q l ≤ 2*q^(l-1)) := by
    intro q
    by_cases hq : q ∈ Eset n
    · obtain ⟨l, hl⟩ := degree_choice hn hq
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose deg hdeg using hch
  have hmaps : ∀ q ∈ (Eset n).filter P, deg q ∈ K := by
    intro q hq
    obtain ⟨h1, h2, h3, _⟩ := hdeg q (Finset.mem_filter.mp hq).1
    exact hK _ h1 h2 h3
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro l hl
  by_cases hne : (((Eset n).filter P).filter (fun q => deg q = l)).Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hq0' := Finset.mem_filter.mp hq0
    obtain ⟨hlp, hl2, _⟩ := hdeg q0 (Finset.mem_filter.mp hq0'.1).1
    rw [hq0'.2] at hlp hl2
    apply hF l hl hlp hl2
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq'' := Finset.mem_filter.mp hq'.1
    obtain ⟨_, _, _, h4, h5, h6⟩ := hdeg q hq''.1
    rw [hq'.2] at h4 h5 h6
    exact ⟨hq''.2, hq''.1, h4, h5, h6⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact hF0 l hl

end A234519New

namespace A234519New
open Finset A234519C

theorem mem_le_prod' {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {r : ℕ} (hr : r ∈ S) : r ≤ ∏ p ∈ S, p :=
  Nat.le_of_dvd (Finset.prod_pos (fun p hp => (hS p hp).pos)) (Finset.dvd_prod_of_mem (fun p => p) hr)

theorem lt_of_mod_one {r l : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r) (h : r % l = 1) : l < r := by
  by_contra hle
  push_neg at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp at h
  · rw [Nat.mod_eq_of_lt hlt] at h; omega

theorem contra_core {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hg : PsGood ps (ArithmeticFunction.sigma 1 n).primeFactors)
    (hcol : 2*n*ps.prod < 3*ArithmeticFunction.sigma 1 n) (H : ℝ)
    (hH : ∑ q ∈ Eset n, (q:ℝ)⁻¹ ≤ H) (x extra : ℕ × ℕ) (hx2 : 0 < x.2) (he2 : 0 < extra.2)
    (hfin : finalOK ps ps.prod x extra = true)
    (hxe : Real.exp (ORt (ArithmeticFunction.sigma 1 n).primeFactors + H + 1/4) ≤
      Real.exp (val x) * val extra) : False := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors
  have hab := abundance hn
  have hf := finalOK_spec hx2 he2 hfin
  rw [← twoF_eq hg] at hf
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcolR : (2:ℝ)*n*ps.prod < 3*(ArithmeticFunction.sigma 1 n : ℕ) := by exact_mod_cast hcol
  have htw : (0:ℝ) ≤ twoF S := by unfold twoF; split_ifs <;> norm_num
  have hmono : Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) ≤ Real.exp (ORt S + H + 1/4) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1 : ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ n * (twoF S * Real.exp (ORt S + H + 1/4)) := by
    have := (div_le_iff₀ hnR).mp hab
    calc ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ twoF S *
          Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) * n := this
      _ ≤ twoF S * Real.exp (ORt S + H + 1/4) * n := by gcongr
      _ = _ := by ring
  have h2 : twoF S * Real.exp (ORt S + H + 1/4) ≤ twoF S * (Real.exp (val x) * val extra) :=
    mul_le_mul_of_nonneg_left hxe htw
  have h3 : (3/2:ℝ) * (twoF S * (Real.exp (val x) * val extra)) ≤ ps.prod := by
    have := hf; nlinarith [this]
  nlinarith

theorem H_T1 {n : ℕ} (hn : n ≠ 0) (B : ℕ) (hB : 7 ≤ B) :
    ∑ q ∈ Eset n, (q:ℝ)⁻¹ ≤ Real.log (Real.log ((4^B : ℕ):ℝ)) + 2/5 +
      ((∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p : ℕ):ℝ) *
        ((Real.sqrt 2 / 2^B) * (2 * ((∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p : ℕ):ℝ))) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set R : ℕ := ∏ p ∈ S, p with hR
  set N : ℕ := 4^B with hN
  have hN100 : 100 ≤ N := by
    rw [hN]
    calc 100 ≤ 4^7 := by norm_num
      _ ≤ 4^B := Nat.pow_le_pow_right (by norm_num) hB
  have hsplit := Finset.sum_filter_add_sum_filter_not (Eset n) (fun q => q ≤ N) (fun q : ℕ => (q:ℝ)⁻¹)
  have hsmall := A234519Mertens.odd_prime_sum_upper N hN100 ((Eset n).filter (fun q => q ≤ N)) (by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact ⟨Nat.prime_of_mem_primeFactors h2.1, h1.2, h2.2.1⟩)
  have hbig := H_decomp hn (fun q => ¬ q ≤ N) (Finset.range R)
    (fun _ => (Real.sqrt 2 / 2^B) * (2 * (R:ℝ))) (by
      intro l hl hl2 ⟨r, hr, hrl⟩
      apply Finset.mem_range.mpr
      have := lt_of_mod_one hl.two_le (hSp r hr).two_le hrl
      have := mem_le_prod' hSp hr
      omega) (by intro l _; positivity) (by
      intro l _ hl hl2 A hA
      have ht := tail_bound (Tset S l) (fun p hp => hSp p (Finset.mem_filter.mp hp).1) hl.two_le
        (X := (4:ℝ)^B) (by positivity) A (by
          intro q hq
          obtain ⟨h1, _, h3, h4, h5⟩ := hA q hq
          refine ⟨?_, h3, by omega, h5⟩
          have : N < q := by omega
          have : ((N:ℕ):ℝ) ≤ q := by exact_mod_cast this.le
          simpa [hN] using this)
      rw [sqrt_four_pow] at ht
      have hc := crude_prod S hSp hl hl2
      have h0 : 0 ≤ Real.sqrt 2 / 2^B := by positivity
      calc ∑ q ∈ A, (q:ℝ)⁻¹ ≤ Real.sqrt 2 / 2^B * ∏ r ∈ Tset S l, (1 + 2*((l:ℝ)-1)/Real.log r) := ht
        _ ≤ Real.sqrt 2 / 2^B * (2 * (R:ℝ)) := mul_le_mul_of_nonneg_left hc h0)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbig
  push_cast [hN] at hsmall ⊢
  linarith

end A234519New

namespace A234519New
open Finset A234519C

theorem tailUB_den (l : ℕ) (T : List ℕ) (hT : ∀ r ∈ T, 2 ≤ r) (m : ℕ) : 0 < (tailUB l T m).2 := by
  unfold tailUB
  apply (val_qmul (x := (14143, 10000*2^m)) (by simp) _).2
  apply (val_qprod _ _).2
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact (lnLow_spec (hT r hr)).1

theorem boxUB_den (l : ℕ) (T : List ℕ) (hT : ∀ r ∈ T, 2 ≤ r) (m : ℕ) : 0 < (boxUB l T m).2 := by
  unfold boxUB
  apply (val_qadd _ (tailUB_den l T hT m)).2
  apply (val_qsum _ _).2
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  simp

theorem H_box {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hg : PsGood ps (ArithmeticFunction.sigma 1 n).primeFactors) :
    0 < (Hbox ps 5).2 ∧ ∑ q ∈ Eset n, (q:ℝ)⁻¹ ≤ val (Hbox ps 5) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hT2 : ∀ l, ∀ r ∈ Tl ps l, 2 ≤ r := by
    intro l r hr
    exact (hg.pr r (List.mem_filter.mp hr).1).two_le
  obtain ⟨hv, hd⟩ := val_qsum ((Klist ps).map (fun l => boxUB l (Tl ps l) 5)) (by
    intro x hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    exact boxUB_den l _ (hT2 l) 5)
  refine ⟨hd, ?_⟩
  have hdec := H_decomp hn (fun _ => True) (Klist ps).toFinset (fun l => val (boxUB l (Tl ps l) 5))
    (by
      intro l hl hl2 ⟨r, hr, hrl⟩
      have hrps : r ∈ ps := by rw [← List.mem_toFinset, hg.toF]; exact hr
      have hlr := lt_of_mod_one hl.two_le (hSp r hr).two_le hrl
      have hrmax : r ≤ maxL ps := le_maxL ps 0 r (Or.inl hrps)
      apply List.mem_toFinset.mpr
      unfold Klist
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega), ?_⟩
      have hl3 : 3 ≤ l := by have := hl.two_le; omega
      simp only [Bool.and_eq_true]
      refine ⟨⟨ble_t hl3, isPrimeTD_of_prime hl⟩, ?_⟩
      rw [List.any_eq_true]
      exact ⟨r, hrps, beq_t hrl⟩)
    (fun l _ => val_nonneg _)
    (by
      intro l _ hl hl2 A hA
      exact fiber_box hn ps hg.toF hg.nd l (by have := hl.two_le; omega) 5 (by norm_num) A
        (fun q hq => (hA q hq).2))
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at hdec
  calc ∑ q ∈ Eset n, (q:ℝ)⁻¹ ≤ ∑ l ∈ (Klist ps).toFinset, val (boxUB l (Tl ps l) 5) := hdec
    _ ≤ ((Klist ps).map (fun l => val (boxUB l (Tl ps l) 5))).sum :=
        sum_toFinset_le _ _ (fun _ => val_nonneg _)
    _ = val (Hbox ps 5) := by unfold Hbox; rw [hv, List.map_map]; rfl

theorem no_box {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hg : PsGood ps (ArithmeticFunction.sigma 1 n).primeFactors)
    (hcol : 2*n*ps.prod < 3*ArithmeticFunction.sigma 1 n)
    (h : Tbox ps ps.prod = true) : False := by
  obtain ⟨hO2, hOv⟩ := ORt_eq hg
  obtain ⟨hH2, hH⟩ := H_box hn ps hg
  obtain ⟨hv1, hd1⟩ := val_qadd hO2 hH2
  obtain ⟨hv2, hd2⟩ := val_qadd hd1 (show 0 < (1,4).2 by norm_num)
  apply contra_core hn ps hg hcol _ hH _ (1,1) hd2 (by norm_num) h
  rw [hv2, hv1, hOv]
  simp [val]

theorem no_T1 {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hg : PsGood ps (ArithmeticFunction.sigma 1 n).primeFactors)
    (hcol : 2*n*ps.prod < 3*ArithmeticFunction.sigma 1 n)
    (h : T1 ps ps.prod = true) : False := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have e1 : ps.prod = ∏ p ∈ S, p := by rw [← hg.toF, List.prod_toFinset _ hg.nd]; simp
  set R := ps.prod with hRdef
  set B := Nat.log2 (64*R*R) + 1 with hB
  have hR1 : 1 ≤ R := by rw [e1]; exact Finset.prod_pos (fun p hp => (hSp p hp).pos)
  have hRB : 64*R*R < 2^B := Nat.lt_log2_self
  have hB7 : 7 ≤ B := by
    have : 6 ≤ Nat.log2 (64*R*R) := by
      rw [Nat.le_log2 (by positivity)]; nlinarith
    omega
  have hHT := H_T1 hn B hB7
  rw [← e1] at hHT
  have hRR : (64:ℝ)*R*R < 2^B := by exact_mod_cast hRB
  have hRpos : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have htau : (R:ℝ) * ((Real.sqrt 2 / 2^B) * (2 * R)) ≤ 9/200 := by
    have hs := sqrt_two_le
    have h2B : (0:ℝ) < 2^B := by positivity
    rw [show (R:ℝ) * ((Real.sqrt 2 / 2^B) * (2 * R)) = 2 * Real.sqrt 2 * (R*R) / 2^B by ring]
    rw [div_le_iff₀ h2B]
    nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨hO2, hOv⟩ := ORt_eq hg
  obtain ⟨hv1, hd1⟩ := val_qadd hO2 (show 0 < (139,200).2 by norm_num)
  have hlogN : 0 < Real.log ((4^B : ℕ):ℝ) := Real.log_pos (by
    have : 1 < 4^B := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast this)
  apply contra_core hn ps hg hcol (Real.log (Real.log ((4^B : ℕ):ℝ)) + 2/5 + 9/200) (by linarith)
    _ (2*B*6932, 10000) hd1 (by norm_num) h
  rw [hv1, ← hOv]
  have heq : ORt S + (Real.log (Real.log ((4^B : ℕ):ℝ)) + 2/5 + 9/200) + 1/4 =
      (ORt S + val (139,200)) + Real.log (Real.log ((4^B : ℕ):ℝ)) := by
    simp [val]; ring
  rw [heq, Real.exp_add, Real.exp_log hlogN]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hl4 : Real.log ((4^B : ℕ):ℝ) = 2*B*Real.log 2 := by
    push_cast
    rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hl4]
  unfold val; push_cast
  have := Real.log_two_lt_d9
  have hB0 : (0:ℝ) ≤ B := by positivity
  rw [le_div_iff₀ (by norm_num)]
  norm_num at this
  nlinarith

end A234519New

namespace A234519New
open Finset A234519C


theorem checkR_all (R : ℕ) (h : R < 3000) : checkR R = true := by
  have key : ∀ c, (List.range 500).all (fun i => checkR (i+c)) = true → c ≤ R → R < c + 500 → checkR R = true := by
    intro c hc h1 h2
    have := (List.all_eq_true.mp hc) (R - c) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel h1] at this
  by_cases h0 : R < 500
  · exact key 0 A234519C.chk0 (by omega) (by omega)
  by_cases h1 : R < 1000
  · exact key 500 A234519C.chk1 (by omega) (by omega)
  by_cases h2 : R < 1500
  · exact key 1000 A234519C.chk2 (by omega) (by omega)
  by_cases h3 : R < 2000
  · exact key 1500 A234519C.chk3 (by omega) (by omega)
  by_cases h4 : R < 2500
  · exact key 2000 A234519C.chk4 (by omega) (by omega)
  · exact key 2500 A234519C.chk5 (by omega) (by omega)

theorem psgood_of_valid {n : ℕ} (hn : n ≠ 0) (ps : List ℕ)
    (hv : valid ps (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) = true) :
    PsGood ps (ArithmeticFunction.sigma 1 n).primeFactors ∧
      ps.prod = ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  unfold valid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨h1, h2⟩ := hv
  have hprod : ps.prod = ∏ p ∈ S, p := by simpa using h1
  have hpr : ∀ p ∈ ps, p.Prime := fun p hp => prime_of_isPrimeTD (List.all_eq_true.mp h2 p hp)
  have hperm := Nat.primeFactorsList_unique hprod hpr
  have hR0 : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hSp p hp).pos)).ne'
  have hsq : Squarefree (∏ p ∈ S, p) := by
    rw [hSdef, ← Nat.radical_eq_prod_primeFactors]; exact UniqueFactorizationMonoid.squarefree_radical
  have hnd : ps.Nodup := hperm.nodup_iff.mpr ((Nat.squarefree_iff_nodup_primeFactorsList hR0).mp hsq)
  refine ⟨⟨?_, hnd, hpr⟩, hprod⟩
  rw [List.toFinset_eq_of_perm _ _ hperm, Nat.toFinset_factors, Nat.primeFactors_prod hSp]

theorem small_R {n : ℕ} (hn : n ≠ 0)
    (hcol : 2*n*(∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 3*ArithmeticFunction.sigma 1 n)
    (hR : (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 3000)
    (h4 : 4 ≤ ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p)
    (h6 : (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 6) : False := by
  set R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p with hRdef
  have hc := checkR_all R hR
  unfold checkR at hc
  rw [blt_f (by omega), beq_f h6] at hc
  simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hv, hrest⟩ := hc
  obtain ⟨hg, hprod⟩ := psgood_of_valid hn (fac R) hv
  have hnd := nodupB_of_nodup _ hg.nd
  rw [← hRdef] at hprod
  have hcol' : 2*n*(fac R).prod < 3*ArithmeticFunction.sigma 1 n := by rw [hprod]; exact hcol
  rcases hrest with (h | h) | h
  · rw [hnd] at h; exact absurd h (by decide)
  · exact no_T1 hn _ hg hcol' (by rw [hprod]; exact h)
  · exact no_box hn _ hg hcol' (by rw [hprod]; exact h)

end A234519New

namespace A234519New
open Finset A234519C

theorem Ufac_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Ufac S = ∏ p ∈ S, ((p:ℝ)/((p:ℝ)-1)) := by
  unfold Ufac
  apply Finset.prod_congr rfl
  intro p hp
  have : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have h1 : (p:ℝ) ≠ 0 := by linarith
  have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem real_bound {n : ℕ} (hn : n ≠ 0)
    (hcol : 2*n*(∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 3*ArithmeticFunction.sigma 1 n) :
    ((∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p : ℕ):ℝ) <
      3 * Real.exp (Ufac (ArithmeticFunction.sigma 1 n).primeFactors / 2 + 317/600) *
        (2 * (Nat.log2 (64*(∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p)*
          (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p)) + 1) * Real.log 2) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set R := ∏ p ∈ S, p with hRdef
  set B := Nat.log2 (64*R*R) + 1 with hB
  have hR1 : 1 ≤ R := Finset.prod_pos (fun p hp => (hSp p hp).pos)
  have hRB : 64*R*R < 2^B := Nat.lt_log2_self
  have hB7 : 7 ≤ B := by
    have : 6 ≤ Nat.log2 (64*R*R) := by
      rw [Nat.le_log2 (by positivity)]; nlinarith
    omega
  have hHT := H_T1 hn B hB7
  have hRR : (64:ℝ)*R*R < 2^B := by exact_mod_cast hRB
  have hRpos : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have htau : (R:ℝ) * ((Real.sqrt 2 / 2^B) * (2 * R)) ≤ 9/200 := by
    have hs := sqrt_two_le
    have h2B : (0:ℝ) < 2^B := by positivity
    rw [show (R:ℝ) * ((Real.sqrt 2 / 2^B) * (2 * R)) = 2 * Real.sqrt 2 * (R*R) / 2^B by ring]
    rw [div_le_iff₀ h2B]
    nlinarith [Real.sqrt_nonneg 2]
  have hlogN : 0 < Real.log ((4^B : ℕ):ℝ) := Real.log_pos (by
    have : 1 < 4^B := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast this)
  have hl4 : Real.log ((4^B : ℕ):ℝ) = 2*B*Real.log 2 := by
    push_cast
    rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  have hab := abundance hn
  have hU1 := Ufac_ge_one S hSp
  have hOR : ORt S ≤ Ufac S / 2 - 1/6 := by
    unfold ORt; split_ifs <;> linarith
  have htw : twoF S ≤ 2 := by unfold twoF; split_ifs <;> norm_num
  have htw0 : 0 ≤ twoF S := by unfold twoF; split_ifs <;> norm_num
  rw [← hRdef] at hHT
  have hexp : Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) ≤
      Real.exp (Ufac S / 2 + 317/600) * (2*B*Real.log 2) := by
    have h1 : ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4 ≤
        Ufac S / 2 + 317/600 + Real.log (Real.log ((4^B : ℕ):ℝ)) := by linarith
    calc Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4)
        ≤ Real.exp (Ufac S / 2 + 317/600 + Real.log (Real.log ((4^B : ℕ):ℝ))) := Real.exp_le_exp.mpr h1
      _ = Real.exp (Ufac S / 2 + 317/600) * Real.log ((4^B : ℕ):ℝ) := by
          rw [Real.exp_add, Real.exp_log hlogN]
      _ = _ := by rw [hl4]
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcolR : (2:ℝ)*n*R < 3*(ArithmeticFunction.sigma 1 n : ℕ) := by exact_mod_cast hcol
  set E := Real.exp (Ufac S / 2 + 317/600) with hE
  set L := 2*(B:ℝ)*Real.log 2 with hL
  have hEL : 0 ≤ E * L := by positivity
  have h1 : ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ n * (2 * (E * L)) := by
    have := (div_le_iff₀ hnR).mp hab
    have hE0 : 0 ≤ Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) := (Real.exp_pos _).le
    calc ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ twoF S * Real.exp (ORt S + (∑ q ∈ Eset n, (q:ℝ)⁻¹) + 1/4) * n := this
      _ ≤ 2 * (E * L) * n := by gcongr
      _ = _ := by ring
  have h3 : (2*(n:ℝ)) * R < (2*n) * (3*E*L) := by nlinarith
  have h4 := lt_of_mul_lt_mul_left h3 (by positivity)
  calc (R:ℝ) < 3*E*L := h4
    _ = _ := by rw [hE, hL, hB]; push_cast; ring

theorem exp_le_of {x : ℝ} {N : ℕ} (hN : 0 < N) (hx : x < N) :
    Real.exp x ≤ (1 - x/N)⁻¹ ^ N := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set t := x / N with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one hNR]; exact hx
  have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at h
    rw [le_inv_comm₀ (Real.exp_pos t) (by linarith)]
    linarith
  have hpow : Real.exp x = (Real.exp t)^N := by
    rw [← Real.exp_nat_mul, ht]; congr 1; field_simp
  rw [hpow]
  exact pow_le_pow_left₀ (Real.exp_pos t).le hexp N

theorem j_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (j : ℕ) (hj : j ≤ s.card) :
    (∏ i : Fin j, Nat.nth Nat.Prime i.val) ≤ ∏ p ∈ s, p := by
  classical
  let f : Fin j → ℕ := s.orderEmbOfCardLe hj
  have hf : Function.Injective f := (s.orderEmbOfCardLe hj).injective
  let t := Finset.univ.image f
  have ht : t ⊆ s := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact s.orderEmbOfCardLe_mem hj i
  have hlower : (∏ i : Fin j, Nat.nth Nat.Prime i.val) ≤ ∏ i : Fin j, f i := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    exact A234519NthPrimeOrder.nth_prime_le_ordered s hs ⟨i.val, lt_of_lt_of_le i.isLt hj⟩
  have himage : (∏ i : Fin j, f i) = ∏ p ∈ t, p := by simp [t, Finset.prod_image, hf]
  have hsub : (∏ p ∈ t, p) ≤ ∏ p ∈ s, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le ht (fun _ _ => Nat.zero_le _)
    intro p hp _
    exact (hs p hp).one_le
  rw [himage] at hlower
  exact hlower.trans hsub

end A234519New

namespace A234519New
open Finset A234519C

theorem pow_log2_le {R : ℕ} (h : R ≠ 0) : 2 ^ Nat.log2 R ≤ R := by
  rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 h

theorem lin_le_pow (K b0 : ℕ) (h0 : K*(2*b0+8) ≤ 2^b0) (h1 : 2*K ≤ 2^b0) :
    ∀ b, b0 ≤ b → K*(2*b+8) ≤ 2^b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact h0
  | succ b hb ih =>
    have : 2^b0 ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb
    rw [pow_succ]
    nlinarith

theorem finish_case {R b B : ℕ} {E c : ℝ} (hE : E ≤ c) (hB : B ≤ 2*b+8)
    (hmain : (R:ℝ) < 3*E*(2*B*Real.log 2)) (hnum : 3*c*(2*(2*(b:ℝ)+8)*(6932/10000)) ≤ R) : False := by
  have hl2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE0 : 0 ≤ E := by
    by_contra h; push_neg at h
    have : 3*E*(2*B*Real.log 2) ≤ 0 := by
      have : 0 ≤ 2*(B:ℝ)*Real.log 2 := by positivity
      nlinarith
    have : (0:ℝ) ≤ R := by positivity
    linarith
  have hBR : (B:ℝ) ≤ 2*b+8 := by exact_mod_cast hB
  have : 3*E*(2*B*Real.log 2) ≤ 3*c*(2*(2*(b:ℝ)+8)*(6932/10000)) := by
    have hc0 : 0 ≤ c := le_trans hE0 hE
    have h1 : 2*(B:ℝ)*Real.log 2 ≤ 2*(2*(b:ℝ)+8)*(6932/10000) := by
      norm_num at hl2
      have : (0:ℝ) ≤ B := by positivity
      nlinarith
    have h2 : 0 ≤ 2*(B:ℝ)*Real.log 2 := by positivity
    nlinarith
  linarith

theorem first_ratio (k : ℕ) (hk : k ≤ 7) :
    (∏ i : Fin k, (((Nat.nth Nat.Prime i.val : ℕ):ℝ)/(((Nat.nth Nat.Prime i.val : ℕ):ℝ)-1))) ≤
      if k ≤ 4 then 35/8 else if k = 5 then 77/16 else if k = 6 then 1001/192 else 17017/3072 := by
  interval_cases k <;>
    norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      A234519FirstEightPrimes.nth5, A234519FirstEightPrimes.nth6]

theorem primorial_val (j : ℕ) (hj : 5 ≤ j) (hj8 : j ≤ 8) :
    (∏ i : Fin j, Nat.nth Nat.Prime i.val) =
      if j = 5 then 2310 else if j = 6 then 30030 else if j = 7 then 510510 else 9699690 := by
  interval_cases j <;>
    norm_num [Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      A234519FirstEightPrimes.nth5, A234519FirstEightPrimes.nth6, A234519FirstEightPrimes.nth7]

theorem no_large {n : ℕ} (hn : n ≠ 0)
    (hcol : 2*n*(∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 3*ArithmeticFunction.sigma 1 n)
    (hR : 3000 ≤ ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) : False := by
  have hmain := real_bound hn hcol
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set R := ∏ p ∈ S, p with hRdef
  set B := Nat.log2 (64*R*R) + 1 with hBdef
  set b := Nat.log2 R with hbdef
  have hR0 : R ≠ 0 := by omega
  have hRb : 2^b ≤ R := pow_log2_le hR0
  have hRb' : R < 2^(b+1) := Nat.lt_log2_self
  have hB : B ≤ 2*b+8 := by
    have : Nat.log2 (64*R*R) < 2*b+8 := by
      rw [Nat.log2_lt (by positivity)]
      have : 64*R*R < 64*2^(b+1)*2^(b+1) := by
        have := Nat.mul_lt_mul_of_lt_of_le hRb' hRb'.le (by positivity)
        nlinarith
      calc 64*R*R < 64*2^(b+1)*2^(b+1) := this
        _ = 2^(2*b+8) := by rw [show (64:ℕ) = 2^6 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
    omega
  have hb11 : 11 ≤ b := by
    by_contra h
    have : 2^(b+1) ≤ 2^11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hUeq := Ufac_eq S hSp
  have hmain' : (R:ℝ) < 3 * Real.exp (Ufac S / 2 + 317/600) * (2*(B:ℝ)*Real.log 2) := by
    rw [hBdef]; push_cast; linarith [hmain]
  set k := S.card with hk
  have hUfirst := A234519RatioPrimeOrder.ratio_le_first S hSp
  rw [← hUeq] at hUfirst
  have hRreal : (2:ℝ)^b ≤ R := by exact_mod_cast hRb
  have hRge : (3000:ℝ) ≤ R := by exact_mod_cast hR
  -- generic exp bound
  have hexpc : ∀ c : ℝ, Ufac S ≤ c → c/2 + 317/600 < 256 →
      Real.exp (Ufac S / 2 + 317/600) ≤ (1 - (c/2 + 317/600)/256)⁻¹ ^ 256 := by
    intro c hc hlt
    calc Real.exp (Ufac S / 2 + 317/600) ≤ Real.exp (c/2 + 317/600) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := exp_le_of (by norm_num) (by exact_mod_cast hlt)
  by_cases hk7 : k ≤ 7
  · have hU := hUfirst.trans (first_ratio k hk7)
    by_cases hk4 : k ≤ 4
    · rw [if_pos hk4] at hU
      have hE : Real.exp (Ufac S / 2 + 317/600) ≤ 154/10 := (hexpc _ hU (by norm_num)).trans (by norm_num)
      apply finish_case hE hB hmain'
      have hnat := lin_le_pow 65 11 (by norm_num) (by norm_num) b hb11
      have : (65:ℝ)*(2*b+8) ≤ 2^b := by exact_mod_cast hnat
      nlinarith
    by_cases hk5 : k = 5
    · rw [if_neg hk4, if_pos hk5] at hU
      have hE : Real.exp (Ufac S / 2 + 317/600) ≤ 193/10 := (hexpc _ hU (by norm_num)).trans (by norm_num)
      apply finish_case hE hB hmain'
      by_cases hb12 : 12 ≤ b
      · have hnat := lin_le_pow 81 12 (by norm_num) (by norm_num) b hb12
        have : (81:ℝ)*(2*b+8) ≤ 2^b := by exact_mod_cast hnat
        nlinarith
      · have : b = 11 := by omega
        rw [this]; norm_num; linarith
    have hprim := j_le_prod S hSp (if k = 6 then 6 else 7) (by split_ifs <;> omega)
    by_cases hk6 : k = 6
    · rw [if_neg hk4, if_neg hk5, if_pos hk6] at hU
      rw [if_pos hk6, primorial_val 6 (by norm_num) (by norm_num)] at hprim
      norm_num at hprim
      have hb14 : 14 ≤ b := by
        by_contra h
        have : 2^(b+1) ≤ 2^14 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hE : Real.exp (Ufac S / 2 + 317/600) ≤ 236/10 := (hexpc _ hU (by norm_num)).trans (by norm_num)
      apply finish_case hE hB hmain'
      have hnat := lin_le_pow 99 14 (by norm_num) (by norm_num) b hb14
      have : (99:ℝ)*(2*b+8) ≤ 2^b := by exact_mod_cast hnat
      nlinarith
    · have hk7' : k = 7 := by omega
      rw [if_neg hk4, if_neg hk5, if_neg hk6] at hU
      rw [if_neg hk6, primorial_val 7 (by norm_num) (by norm_num)] at hprim
      norm_num at hprim
      have hb18 : 18 ≤ b := by
        by_contra h
        have : 2^(b+1) ≤ 2^18 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hE : Real.exp (Ufac S / 2 + 317/600) ≤ 278/10 := (hexpc _ hU (by norm_num)).trans (by norm_num)
      apply finish_case hE hB hmain'
      have hnat := lin_le_pow 116 18 (by norm_num) (by norm_num) b hb18
      have : (116:ℝ)*(2*b+8) ≤ 2^b := by exact_mod_cast hnat
      nlinarith
  · -- k ≥ 8
    have hprim := j_le_prod S hSp 8 (by omega)
    rw [primorial_val 8 (by norm_num) (by norm_num)] at hprim
    norm_num at hprim
    have hb23 : 23 ≤ b := by
      by_contra h
      have : 2^(b+1) ≤ 2^23 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hkb : k ≤ b := by
      have h2k := A234519PrimeProduct.two_pow_card_le_prod S hSp
      rw [← hk, ← hRdef] at h2k
      by_contra h
      have : 2^(b+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsq := A234519UniformGrowth.support_ratio_square S hSp
    rw [← hUeq] at hsq
    have hU : Ufac S ≤ (k:ℝ)/2 + 17/4 := by nlinarith [sq_nonneg (Ufac S - 8)]
    have he14 : Real.exp (1/4) ≤ 12845/10000 :=
      (exp_le_of (N := 100) (by norm_num) (by norm_num)).trans (by norm_num)
    have hc : Real.exp (17/8 + 317/600) ≤ 146/10 :=
      (exp_le_of (N := 256) (by norm_num) (by norm_num)).trans (by norm_num)
    have hE : Real.exp (Ufac S / 2 + 317/600) ≤ (146/10) * (12845/10000)^b := by
      calc Real.exp (Ufac S / 2 + 317/600) ≤ Real.exp ((17/8 + 317/600) + (b:ℝ) * (1/4)) := by
            apply Real.exp_le_exp.mpr
            have : (k:ℝ) ≤ b := by exact_mod_cast hkb
            linarith
        _ = Real.exp (17/8 + 317/600) * Real.exp (1/4) ^ b := by
            rw [Real.exp_add, ← Real.exp_nat_mul]
        _ ≤ (146/10) * (12845/10000)^b := by
            gcongr
    apply finish_case hE hB hmain'
    -- 3 * 14.6 * 1.2845^b * 2*(2b+8)*0.6932 ≤ 2^b
    have hind : ∀ c : ℕ, 23 ≤ c → (61:ℝ) * (12845/10000)^c * (2*(c:ℝ)+8) ≤ 2^c := by
      intro c hc
      induction c, hc using Nat.le_induction with
      | base => norm_num
      | succ c hc ih =>
        have hpos : (0:ℝ) ≤ (12845/10000)^c := by positivity
        have hc0 : (23:ℝ) ≤ c := by exact_mod_cast hc
        rw [pow_succ, pow_succ]
        push_cast
        nlinarith
    have := hind b hb23
    nlinarith

end A234519New
namespace A234519QuadraticFactor

theorem quadratic_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hfour : 4 ∣ n.factorization p+1) : p^2+1 ∣ ArithmeticFunction.sigma 1 n := by
  have hG := A234519GeomDvd.geom_dvd_of_dvd p 4 (n.factorization p+1) hfour
  rw [A234519GeomComplete.geom_four_factor] at hG
  have hfac : p^2+1 ∣ (p+1)*(p^2+1) := dvd_mul_left _ _
  have hsigma := A234519SigmaFactor.geom_factor_dvd_sigma hn hp
  exact dvd_trans hfac (dvd_trans hG (by simpa [A234519GeomDvd.G] using hsigma))

end A234519QuadraticFactor

namespace A234519Z23
lemma odd_prime_not_dvd_two_power {l k : ℕ} (hl : l.Prime) (hodd : Odd l) :
    ¬ l ∣ 2^k := by
  intro h
  have htwo : l ∣ 2 := hl.dvd_of_dvd_pow h
  have heq : l = 2 := ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_left hl.ne_one
  subst l
  norm_num at hodd
lemma odd_degree_not_fermat {l r k : ℕ} (hl : l.Prime) (hodd : Odd l)
    (hr : r-1 = 2^k) : ¬ l ∣ r-1 := by
  rw [hr]
  exact odd_prime_not_dvd_two_power hl hodd
end A234519Z23
namespace A234519Z23
open Finset
lemma exists_nonfermat_divisor (S F : Finset ℕ)
    (hF : ∀ r ∈ F, ∃ k, r-1 = 2^k)
    {q l : ℕ} (hq : 2 ≤ q) (hl : l.Prime) (hodd : Odd l)
    (hsmooth : (∑ i ∈ Finset.range l, q^i) ∈ Nat.factoredNumbers S) :
    ∃ r, r ∈ S ∧ r ∉ F ∧ r.Prime ∧ l ∣ r-1 := by
  let G := ∑ i ∈ Finset.range l, q^i
  have hG : l < G := A234519Z39.geom_gt_length hq hl.two_le
  have hnot : ¬ l^2 ∣ G := by
    by_cases hd : l ∣ G
    · exact A234519Z92.prime_square_not_dvd hl hodd hd
    · intro hsq
      apply hd
      exact dvd_trans (dvd_pow_self l (by decide : (2:ℕ) ≠ 0)) hsq
  obtain ⟨r, hr, hrdiv, hrne⟩ := A234519Z39.exists_other_prime hl hG hnot
  have hrS : r ∈ S := (Nat.mem_factoredNumbers'.mp hsmooth) r hr hrdiv
  have hldvd : l ∣ r-1 := A234519Z17.prime_divisor_order_dvd hl hr hrne hrdiv
  have hrF : r ∉ F := by
    intro hrF
    obtain ⟨k,hk⟩ := hF r hrF
    exact odd_degree_not_fermat hl hodd hk hldvd
  exact ⟨r,hrS,hrF,hr,hldvd⟩
end A234519Z23
namespace A234519Z91
lemma odd_square_add_one_mod_four {q : ℕ} (hq : Odd q) : (q^2+1)%4 = 2 := by
  have hq2 : q%2 = 1 := Nat.odd_iff.mp hq
  have hq4 : q%4 = 1 ∨ q%4 = 3 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases hq4 with h | h <;> simp [h]
lemma odd_square_add_one_not_dvd_pow_two {q k : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) : ¬ q^2+1 ∣ 2^k := by
  intro hd
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hmod := odd_square_add_one_mod_four hq
  rcases j with _ | _ | j
  · simp at heq
    nlinarith
  · norm_num at heq
    nlinarith
  · have h4 : 4 ∣ 2^(j+2) := by
      use 2^j
      simp [pow_add, Nat.mul_comm]
    rw [← heq] at h4
    have := Nat.mod_eq_zero_of_dvd h4
    omega
end A234519Z91
namespace A234519Z3
lemma three_not_dvd_square_add_one (q : ℕ) : ¬ 3 ∣ q^2+1 := by
  intro hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hq : q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 := by have := Nat.mod_lt q (by norm_num : 0 < 3); omega
  rw [Nat.add_mod, Nat.pow_mod] at hm
  rcases hq with h | h | h <;> simp [h] at hm
lemma quadratic_not_smooth {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hsmooth : q^2+1 ∈ Nat.factoredNumbers ({2,3} : Finset ℕ)) : False := by
  have huniq : ∀ {r : ℕ}, r.Prime → r ∣ q^2+1 → r = 2 := by
    intro r hr hd
    have hm := (Nat.mem_factoredNumbers'.mp hsmooth) r hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h2 | h3
    · exact h2
    · subst r
      exact (three_not_dvd_square_add_one q hd).elim
  have hG0 : q^2+1 ≠ 0 := by omega
  have hp := Nat.eq_prime_pow_of_unique_prime_dvd hG0 huniq
  have hd : q^2+1 ∣ 2^(q^2+1).primeFactorsList.length := dvd_of_eq hp
  exact A234519Z91.odd_square_add_one_not_dvd_pow_two hq hq3 hd
lemma no_four_exponent {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors)
    (hqodd : Odd q) (hfour : 4 ∣ n.factorization q+1)
    (hS : ∀ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r = 2 ∨ r = 3) : False := by
  have hq3 : 3 ≤ q := by
    have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
    have ho := Nat.odd_iff.mp hqodd
    omega
  have hd := A234519QuadraticFactor.quadratic_dvd_sigma hn hq hfour
  have hsigma : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  have hsm : q^2+1 ∈ Nat.factoredNumbers ({2,3} : Finset ℕ) := by
    apply Nat.mem_factoredNumbers'.mpr
    intro r hr hrd
    have hm : r ∈ (ArithmeticFunction.sigma 1 n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,dvd_trans hrd hd,hsigma⟩
    simpa using hS r hm
  exact quadratic_not_smooth hqodd hq3 hsm
end A234519Z3
namespace A234519Z3
open Finset
lemma geom_two_add_one (d : ℕ) : A234519GeomDvd.G 2 d + 1 = 2^d := by
  induction d with
  | zero => simp [A234519GeomDvd.G]
  | succ d ih =>
    rw [A234519GeomDvd.G, Finset.sum_range_succ]
    change (A234519GeomDvd.G 2 d) + 2^d + 1 = 2^(d+1)
    rw [pow_succ]
    omega
lemma geom_two_mod_eight (d : ℕ) (hd : 3 ≤ d) : A234519GeomDvd.G 2 d % 8 = 7 := by
  have hdiv : 8 ∣ (2:ℕ)^d := by
    have h := pow_dvd_pow 2 (show 3 ≤ d by omega)
    norm_num at h ⊢
    exact h
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have he := geom_two_add_one d
  omega
lemma three_power_mod_eight (k : ℕ) : (3:ℕ)^k % 8 = 1 ∨ (3:ℕ)^k % 8 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> norm_num [h]
lemma two_exponent_le_one {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors)
    (hS : ∀ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r = 2 ∨ r = 3) :
    n.factorization 2 ≤ 1 := by
  by_contra h
  have he : 2 ≤ n.factorization 2 := by omega
  let d := n.factorization 2 + 1
  let G := A234519GeomDvd.G 2 d
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hm : G%8 = 7 := geom_two_mod_eight d hd
  have hdiv : G ∣ ArithmeticFunction.sigma 1 n := by
    have h := A234519SigmaFactor.geom_factor_dvd_sigma hn h2
    simpa [G,d,A234519GeomDvd.G] using h
  have hsig : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  have huniq : ∀ {r : ℕ}, r.Prime → r ∣ G → r = 3 := by
    intro r hr hrdiv
    have hmem : r ∈ (ArithmeticFunction.sigma 1 n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,dvd_trans hrdiv hdiv,hsig⟩
    rcases hS r hmem with h | h
    · subst r
      have hm2 := Nat.mod_eq_zero_of_dvd hrdiv
      omega
    · exact h
  have hG0 : G ≠ 0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hG0 huniq
  have hh := three_power_mod_eight G.primeFactorsList.length
  rw [← hpow] at hh
  omega
end A234519Z3
namespace A234519Z3
lemma squarefree_of_smooth6 {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r = 2 ∨ r = 3) :
    Squarefree n := by
  have hF : ∀ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, ∃ k, r-1 = 2^k := by
    intro r hr
    rcases hS r hr with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  apply Nat.squarefree_of_factorization_le_one hn
  intro q
  by_cases hq : q ∈ n.primeFactors
  · by_cases hq2 : q = 2
    · subst q
      exact two_exponent_le_one hn hq hS
    · have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have ho : Odd q := hp.eq_two_or_odd'.resolve_left hq2
      by_contra hle
      have he : 2 < n.factorization q+1 := by omega
      rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt he with hfour | ⟨l,hl,hld,hlodd⟩
      · exact no_four_exponent hn hq ho hfour hS
      · have hdivG : A234519GeomDvd.G q l ∣ ArithmeticFunction.sigma 1 n := by
          have hd := A234519GeomDvd.geom_dvd_of_dvd q l (n.factorization q+1) hld
          have hsigma := A234519SigmaFactor.geom_factor_dvd_sigma hn hq
          exact dvd_trans hd (by simpa [A234519GeomDvd.G] using hsigma)
        have hsig : ArithmeticFunction.sigma 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn).ne'
        have hsmooth := A234519DvdSmooth.dvd_is_smooth hsig hdivG
        obtain ⟨r,hrS,hrF,hrp,hrl⟩ := A234519Z23.exists_nonfermat_divisor
          (ArithmeticFunction.sigma 1 n).primeFactors (ArithmeticFunction.sigma 1 n).primeFactors hF
          hp.two_le hl hlodd (by simpa [A234519GeomDvd.G] using hsmooth)
        exact hrF hrS
  · have hz : n.factorization q = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa [Nat.support_factorization] using hq
    omega
end A234519Z3

namespace A234519New
open Finset A234519SigmaAbundance

theorem sigma_eq (n : ℕ) : A234519Bounds.sigma n = ArithmeticFunction.sigma 1 n := by
  simp [A234519Bounds.sigma, ArithmeticFunction.sigma_one_apply]

theorem coll_struct (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (heq : (A234519Bounds.sigma m : ℝ)^((1 : ℝ)/m) = (A234519Bounds.sigma n : ℝ)^((1 : ℝ)/n)) :
    ∃ t a b g : ℕ, 2 ≤ t ∧ 0 < g ∧ g*a = m ∧ g*b = n ∧ 0 < a ∧ a < b ∧
      A234519Bounds.sigma m = t^a ∧ A234519Bounds.sigma n = t^b ∧ 2 ≤ m ∧ 2*n < 3*m ∧
      a * t^(b-a) ≤ A234519Bounds.sigma b := by
  have hn : 0 < n := by omega
  have hratio := A234519RatioReal.ratio m n hm hmn heq
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨t, htpos, ht1, ht2, hred⟩ := A234519Integrated.reduced_of_equal m n hm hn hmn.le heq
  have hma : Nat.gcd m n * (m / Nat.gcd m n) = m := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hnb : Nat.gcd m n * (n / Nat.gcd m n) = n := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
  have hab : m / Nat.gcd m n < n / Nat.gcd m n := by nlinarith
  have ha : 0 < m / Nat.gcd m n := by nlinarith
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    subst m
    have hn2 : 2 ≤ n := by omega
    apply A234519MultipleReal.proper_multiple 1 n (by omega) hn2
    simpa using heq
  have hsm := A234519Bounds.sigma_ge_succ m hm2
  have ht : 2 ≤ t := by
    by_contra h
    have hh : t = 0 ∨ t = 1 := by omega
    rcases hh with h | h <;> simp [h, Nat.ne_of_gt ha] at ht1 <;> omega
  exact ⟨t, _, _, _, ht, hg, hma, hnb, ha, hab, ht1, ht2, hm2, hratio, hred⟩

theorem sq_ratio {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    ((ArithmeticFunction.sigma 1 n : ℕ):ℝ)/(n:ℝ) = ∏ p ∈ n.primeFactors, (1 + (p:ℝ)⁻¹) := by
  rw [A234519GeomRatio.sigma_ratio_prod hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : n.factorization p ≤ 1 := Squarefree.natFactorization_le_one p hsq
  have h2 : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn (Nat.mem_primeFactors.mp hp).2.1
  exact factor_eq_one_add_inv hpp (by omega)

theorem O_bound {n : ℕ} (hn : n ≠ 0) :
    (∏ q ∈ Oset n, (1 + (q:ℝ)⁻¹)) ≤ Real.exp (ORt (ArithmeticFunction.sigma 1 n).primeFactors) := by
  set S := (ArithmeticFunction.sigma 1 n).primeFactors with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hne : (Oset n).Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hAO : ∀ q ∈ Oset n, 3 ≤ q ∧ 2 ∣ q+1 ∧ q+1 ∈ Nat.factoredNumbers S := by
      intro q hq
      have hh := Finset.mem_filter.mp hq
      have hp := Nat.prime_of_mem_primeFactors hh.1
      have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hh.2.1)
      have hq3 : 3 ≤ q := by have := hp.two_le; omega
      exact ⟨hq3, Nat.dvd_of_mod_eq_zero (by omega), odd_exponent_smooth hn hh.1 hh.2.2⟩
    have h2S : 2 ∈ S := by
      obtain ⟨_, hd, hsm⟩ := hAO q0 hq0
      exact (Nat.mem_factoredNumbers'.mp hsm) 2 Nat.prime_two hd
    have hb := A234519OrdinaryProduct.ordinary_product S (Oset n) hS hAO
    unfold ORt; rw [if_pos h2S]; unfold Ufac
    exact hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    apply Real.one_le_exp
    unfold ORt; split_ifs
    · have := Ufac_ge_one S hS; linarith
    · exact le_refl 0

theorem special_bound {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ r ∈ (ArithmeticFunction.sigma 1 n).primeFactors, r = 2 ∨ r = 3) :
    ((ArithmeticFunction.sigma 1 n : ℕ):ℝ)/(n:ℝ) ≤
      (if 2 ∈ n.primeFactors then 3/2 else 1) * Real.exp (ORt (ArithmeticFunction.sigma 1 n).primeFactors) := by
  have hsq := A234519Z3.squarefree_of_smooth6 hn hS
  rw [sq_ratio hn hsq]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun q => q = 2)
    (fun p => (1 + (p:ℝ)⁻¹))).symm
  have hO : n.primeFactors.filter (fun q => ¬ q = 2) = Oset n := by
    ext q
    simp only [Oset, Finset.mem_filter]
    constructor
    · rintro ⟨hq, hq2⟩
      refine ⟨hq, hq2, ?_⟩
      have h1 : n.factorization q ≤ 1 := Squarefree.natFactorization_le_one q hsq
      have h2 : 1 ≤ n.factorization q :=
        (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn (Nat.mem_primeFactors.mp hq).2.1
      have : n.factorization q = 1 := by omega
      rw [this]; decide
    · rintro ⟨hq, hq2, _⟩; exact ⟨hq, hq2⟩
  rw [hsplit, hO]
  have hOb := O_bound hn
  have h2 : (∏ p ∈ n.primeFactors.filter (fun q => q = 2), (1 + (p:ℝ)⁻¹)) =
      (if 2 ∈ n.primeFactors then 3/2 else 1) := by
    by_cases h : 2 ∈ n.primeFactors
    · have : n.primeFactors.filter (fun q => q = 2) = {2} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨h, rfl⟩
      rw [this, if_pos h]; norm_num
    · have : n.primeFactors.filter (fun q => q = 2) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hq rfl; exact h hq
      rw [this, if_neg h]; simp
  rw [h2]
  have : (0:ℝ) ≤ (if 2 ∈ n.primeFactors then 3/2 else 1) := by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_left hOb this

end A234519New

namespace A234519New
open Finset A234519SigmaAbundance

theorem S_of_R {n : ℕ} {R : ℕ} (hR : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = R) :
    (ArithmeticFunction.sigma 1 n).primeFactors = R.primeFactors := by
  rw [← hR, Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)]

theorem pf_six : Nat.primeFactors 6 = {2, 3} := by
  have h : (6:ℕ) = 2 * 3 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors]
  rfl

theorem Ufac_two : Ufac {2} = 2 := by unfold Ufac; norm_num
theorem Ufac_six : Ufac {2, 3} = 3 := by unfold Ufac; norm_num

theorem t_pf {n t b : ℕ} (hb : 0 < b) (ht : ArithmeticFunction.sigma 1 n = t^b) :
    t.primeFactors = (ArithmeticFunction.sigma 1 n).primeFactors := by
  rw [ht, Nat.primeFactors_pow t (by omega)]

theorem special_two {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (heq : (A234519Bounds.sigma m : ℝ)^((1 : ℝ)/m) = (A234519Bounds.sigma n : ℝ)^((1 : ℝ)/n))
    (hR : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 2) : False := by
  obtain ⟨t, a, b, g, ht, hg, hma, hnb, ha, hab, htm, htn, hm2, hratio, _⟩ := coll_struct m n hm hmn heq
  rw [sigma_eq] at htm htn
  have hn0 : n ≠ 0 := by omega
  have hS : (ArithmeticFunction.sigma 1 n).primeFactors = {2} := by
    rw [S_of_R hR, Nat.prime_two.primeFactors]
  have htS : t.primeFactors = {2} := by rw [t_pf (by omega) htn, hS]
  have hSm : (ArithmeticFunction.sigma 1 m).primeFactors = {2} := by rw [← t_pf ha htm, htS]
  have hodd : ∀ x : ℕ, x ≠ 0 → (ArithmeticFunction.sigma 1 x).primeFactors = {2} → ¬ 2 ∣ x := by
    intro x hx hSx h2
    have h2m : 2 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hx⟩
    obtain ⟨r, hr, hr3⟩ := two_factor_mod hx h2m
    rw [hSx] at hr; simp at hr; subst hr; norm_num at hr3
  have hno := hodd n hn0 hS
  have hmo := hodd m (by omega) hSm
  have hao : ¬ 2 ∣ a := fun h => hmo (by rw [← hma]; exact dvd_mul_of_dvd_right h g)
  have hbo : ¬ 2 ∣ b := fun h => hno (by rw [← hnb]; exact dvd_mul_of_dvd_right h g)
  have hba : 2 ≤ b - a := by omega
  have htp : 4 ≤ t^(b-a) := by
    calc 4 ≤ t^2 := by nlinarith
      _ ≤ t^(b-a) := Nat.pow_le_pow_right (by omega) hba
  have hsplit : ArithmeticFunction.sigma 1 n = ArithmeticFunction.sigma 1 m * t^(b-a) := by
    rw [htn, htm, ← pow_add]; congr 1; omega
  have hsm : m + 1 ≤ ArithmeticFunction.sigma 1 m := by
    rw [← sigma_eq]; exact A234519Bounds.sigma_ge_succ m hm2
  have hbig : 8*n < 3*ArithmeticFunction.sigma 1 n := by
    rw [hsplit]; nlinarith
  have hbound := special_bound hn0 (by rw [hS]; intro r hr; simp at hr; left; exact hr)
  have h2n : 2 ∉ n.primeFactors := fun h => hno (Nat.dvd_of_mem_primeFactors h)
  rw [if_neg h2n, one_mul, hS] at hbound
  have hOR : ORt ({2} : Finset ℕ) = 5/6 := by unfold ORt; rw [if_pos (by simp), Ufac_two]; norm_num
  rw [hOR] at hbound
  have he : Real.exp (5/6) ≤ 232/100 := (exp_le_of (N := 64) (by norm_num) (by norm_num)).trans (by norm_num)
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hbigR : (8:ℝ)*n < 3*(ArithmeticFunction.sigma 1 n : ℕ) := by exact_mod_cast hbig
  have := (div_le_iff₀ hnR).mp hbound
  nlinarith

theorem special_three {n : ℕ} (hn : n ≠ 0)
    (hcol : 2*n*(∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 3*ArithmeticFunction.sigma 1 n)
    (hR : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 3) (hn2 : 2 ≤ n) : False := by
  have hS : (ArithmeticFunction.sigma 1 n).primeFactors = {3} := by
    rw [S_of_R hR, Nat.prime_three.primeFactors]
  have hsq := A234519Z3.squarefree_of_smooth6 hn (by rw [hS]; intro r hr; simp at hr; right; exact hr)
  have hsub : n.primeFactors ⊆ {2} := by
    intro q hq
    by_contra hq2
    simp only [Finset.mem_singleton] at hq2
    have h1 : n.factorization q ≤ 1 := Squarefree.natFactorization_le_one q hsq
    have h2 : 1 ≤ n.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn (Nat.mem_primeFactors.mp hq).2.1
    have hsm := odd_exponent_smooth hn hq (by rw [show n.factorization q = 1 by omega]; decide)
    have hp := Nat.prime_of_mem_primeFactors hq
    have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hq2)
    have h2S := (Nat.mem_factoredNumbers'.mp hsm) 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero (by omega))
    rw [hS] at h2S; simp at h2S
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have heq2 : n.primeFactors = {2} := Finset.Subset.antisymm hsub (by
    obtain ⟨q, hq⟩ := hne
    have := hsub hq; simp at this; subst this
    simpa using hq)
  rw [heq2] at hprod
  simp at hprod
  subst hprod
  rw [hR] at hcol
  have : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [this] at hcol
  omega

theorem small_sigma : ∀ a < 39, 1 ≤ a → A234519Bounds.sigma (a+1) < 6*a := by decide

theorem special_six {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (heq : (A234519Bounds.sigma m : ℝ)^((1 : ℝ)/m) = (A234519Bounds.sigma n : ℝ)^((1 : ℝ)/n))
    (hR : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 6) : False := by
  obtain ⟨t, a, b, g, ht, hg, hma, hnb, ha, hab, htm, htn, hm2, hratio, hred⟩ := coll_struct m n hm hmn heq
  rw [sigma_eq] at htm htn
  have hn0 : n ≠ 0 := by omega
  have hS : (ArithmeticFunction.sigma 1 n).primeFactors = {2, 3} := by rw [S_of_R hR, pf_six]
  have htS : t.primeFactors = {2, 3} := by rw [t_pf (by omega) htn, hS]
  have h2t : 2 ∣ t := Nat.dvd_of_mem_primeFactors (by rw [htS]; simp)
  have h3t : 3 ∣ t := Nat.dvd_of_mem_primeFactors (by rw [htS]; simp)
  have h6t : 6 ∣ t := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2t h3t
  have ht6 : 6 ≤ t := Nat.le_of_dvd (by omega) h6t
  have hsplit : ArithmeticFunction.sigma 1 n = ArithmeticFunction.sigma 1 m * t^(b-a) := by
    rw [htn, htm, ← pow_add]; congr 1; omega
  have hsm : m + 1 ≤ ArithmeticFunction.sigma 1 m := by
    rw [← sigma_eq]; exact A234519Bounds.sigma_ge_succ m hm2
  have hbound := special_bound hn0 (by rw [hS]; intro r hr; simp at hr; exact hr)
  have hOR : ORt ({2, 3} : Finset ℕ) = 4/3 := by unfold ORt; rw [if_pos (by simp), Ufac_six]; norm_num
  rw [hS, hOR] at hbound
  have he : Real.exp (4/3) ≤ 382/100 := (exp_le_of (N := 256) (by norm_num) (by norm_num)).trans (by norm_num)
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hb2 : ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ n * (573/100) := by
    have h := (div_le_iff₀ hnR).mp hbound
    have hc : (if 2 ∈ n.primeFactors then (3/2:ℝ) else 1) ≤ 3/2 := by split_ifs <;> norm_num
    have he0 : 0 ≤ Real.exp (4/3) := (Real.exp_pos _).le
    have hce : (if 2 ∈ n.primeFactors then (3/2:ℝ) else 1) * Real.exp (4/3) ≤ 3/2 * (382/100) :=
      mul_le_mul hc he he0 (by norm_num)
    have := mul_le_mul_of_nonneg_right hce hnR.le
    calc ((ArithmeticFunction.sigma 1 n : ℕ):ℝ) ≤ _ := h
      _ ≤ 3/2 * (382/100) * n := this
      _ = n * (573/100) := by ring
  by_cases hbig : 12 ≤ t^(b-a)
  · have : 8*n < ArithmeticFunction.sigma 1 n := by rw [hsplit]; nlinarith
    have : (8:ℝ)*n < (ArithmeticFunction.sigma 1 n : ℕ) := by exact_mod_cast this
    nlinarith
  · have hge : t ≤ t^(b-a) := by
      calc t = t^1 := (pow_one t).symm
        _ ≤ t^(b-a) := Nat.pow_le_pow_right (by omega) (by omega)
    have hba : b - a = 1 := by
      by_contra h
      have : t^2 ≤ t^(b-a) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have ht6' : t = 6 := by
      obtain ⟨c, hc⟩ := h6t
      rw [hba, pow_one] at hbig
      have : c = 1 := by omega
      omega
    rw [hba, ht6', pow_one] at hred
    have hb1 : b = a + 1 := by omega
    rw [hb1] at hred
    have ha39 : 39 ≤ a := by
      by_contra h
      have := small_sigma a (by omega) ha
      omega
    rw [hsplit, hba, ht6', pow_one] at hb2
    -- σ(n) = 6σ(m) > 6m = 6 g a, n = g (a+1)
    have hnm : (n:ℝ) = g*(a+1) := by rw [← hnb, hb1]; push_cast; ring
    have hmR : (m:ℝ) = g*a := by rw [← hma]; push_cast; ring
    have hsmR : (m:ℝ) + 1 ≤ (ArithmeticFunction.sigma 1 m : ℕ) := by exact_mod_cast hsm
    have ha39R : (39:ℝ) ≤ a := by exact_mod_cast ha39
    have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
    push_cast at hb2
    rw [hnm] at hb2
    nlinarith

end A234519New

namespace A234519New
open Finset

theorem no_ordered (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (heq : OMA.S_oeis_a234519.k m = OMA.S_oeis_a234519.k n) : False := by
  have heq' : (A234519Bounds.sigma m : ℝ)^((1:ℝ)/m) = (A234519Bounds.sigma n : ℝ)^((1:ℝ)/n) := heq
  have hn0 : n ≠ 0 := by omega
  have hcol0 := A234519RadicalReal.collision_mass m n hm hmn heq'
  rw [sigma_eq, Nat.radical_eq_prod_primeFactors] at hcol0
  have hsg := A234519Bounds.sigma_ge_succ n (by omega)
  rw [sigma_eq] at hsg
  have hne : (ArithmeticFunction.sigma 1 n).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p0, hp0⟩ := hne
  have hR2 : 2 ≤ ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p :=
    le_trans (Nat.prime_of_mem_primeFactors hp0).two_le
      (mem_le_prod' (fun p hp => Nat.prime_of_mem_primeFactors hp) hp0)
  by_cases hbig : 3000 ≤ ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
  · exact no_large hn0 hcol0 hbig
  by_cases h2 : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 2
  · exact special_two hm hmn heq' h2
  by_cases h3 : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 3
  · exact special_three hn0 hcol0 h3 (by omega)
  by_cases h6 : ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p = 6
  · exact special_six hm hmn heq' h6
  exact small_R hn0 hcol0 (by omega) (by omega) h6

end A234519New

theorem OMA.solution : type_of% @OMA.S_oeis_a234519.main := by
  intro m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact (A234519New.no_ordered m n hm h heq).elim
  · exact h
  · exact (A234519New.no_ordered n m hn h heq.symm).elim
