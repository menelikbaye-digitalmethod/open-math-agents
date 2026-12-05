import OMAStatements.S_oeis_a250093

namespace A250093.Lucas

def U (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => U p n + p * U p (n+1)

def V (p : ℕ) : ℕ → ℕ
  | 0 => p ^ 2 + 2
  | k+1 => V p k ^ 2 - 2

lemma v_ge {p : ℕ} (hp : 1 ≤ p) (k : ℕ) : 3 ≤ V p k := by
  induction k with
  | zero => simp [V]; nlinarith
  | succ k ih =>
    simp only [V]
    have : 5 ≤ V p k ^ 2 := by nlinarith
    omega

lemma v_mod {p : ℕ} (hp : Odd p) (k : ℕ) : V p k % 4 = 3 := by
  obtain ⟨a,ha⟩ := hp
  induction k with
  | zero =>
    simp only [V, ha]
    have h : (2*a+1)^2+2 = 4*(a*a+a)+3 := by ring
    rw [h]; omega
  | succ k ih =>
    let b := V p k / 4
    have h : V p k = 4*b + 3 := by dsimp [b]; omega
    simp only [V]
    rw [h]
    have h' : (4*b+3)^2 = 4*(4*b*b+6*b+1)+5 := by ring
    rw [h']; omega

lemma omega_pow (R : Type*) [CommRing R] (p n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 (p:R))^(n+1) =
      ⟨(U p n : R), (U p (n+1) : R)⟩ := by
  induction n with
  | zero => simp [U, QuadraticAlgebra.omega]
  | succ n ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk]
    simp [U]

lemma quarter (R : Type*) [CommRing R] (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    let x := (QuadraticAlgebra.omega : QuadraticAlgebra R 1 (p:R))
    x^(4*2^k)+1 = (V p k) * x^(2*2^k) := by
  let x := (QuadraticAlgebra.omega : QuadraticAlgebra R 1 (p:R))
  change x^(4*2^k)+1 = (V p k) * x^(2*2^k)
  induction k with
  | zero =>
    norm_num only [pow_zero, mul_one, V, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have h : x^2 = 1 + (p : QuadraticAlgebra R 1 (p:R)) * x := by
      ext <;> simp [x,pow_two] <;> rfl
    linear_combination (x^2 + (p:QuadraticAlgebra R 1 (p:R))*x - 1) * h
  | succ k ih =>
    let z := x^(2*2^k)
    have h1 : z^2+1 = (V p k)*z := by
      dsimp [z]; rw [←pow_mul, show 2*2^k*2 = 4*2^k by omega]; exact ih
    have h2 : x^(4*2^(k+1))=z^4 := by
      dsimp [z]; rw [←pow_mul,pow_succ]; congr 1; ring
    have h3 : x^(2*2^(k+1))=z^2 := by
      dsimp [z]; rw [←pow_mul,pow_succ]; congr 1; ring
    rw [h2,h3]
    have hge := v_ge hp k
    have hv : 2 ≤ V p k ^ 2 := by nlinarith
    simp only [V,Nat.cast_sub hv,Nat.cast_pow,Nat.cast_ofNat]
    linear_combination (z^2 + 1 + (V p k)*z)*h1

lemma phases {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ k m : ℕ, Odd m ∧ (n = 4*2^k*m+1 ∨ n+1 = 4*2^k*m) := by
  obtain ⟨a,ha⟩ := hn
  by_cases h4 : n % 4 = 1
  · obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := n/4) (by omega)
    exact ⟨k,m,hm,Or.inl (by rw [mul_assoc,←he]; omega)⟩
  · obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := (n+1)/4) (by omega)
    exact ⟨k,m,hm,Or.inr (by rw [mul_assoc,←he]; omega)⟩

lemma neg_one_nonsquare {v : ℕ} (h : v % 4 = 3) : ¬ IsSquare (-1 : ZMod v) := by
  intro hs
  obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have sq (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt x (by decide : 0<4)
    interval_cases hx : x%4 <;> decide
  have hx := sq x
  have hy := sq y
  rw [hxy,Nat.add_mod] at h
  omega

-- One of n - 1 and n + 1 has the form 4 * 2^k * m with m odd.
-- The trace identity then gives U p n ≡ -1 modulo V p k ≡ 3 (mod 4).
lemma odd_U_nonsquare {p n : ℕ} (hp : Odd p) (hn : Odd n) (h3 : 3 ≤ n) :
    ¬ IsSquare (U p n) := by
  obtain ⟨k,m,hm,hphase⟩ := phases hn h3
  let v := V p k
  let R := ZMod v
  let A := QuadraticAlgebra R 1 (p:R)
  let x : A := QuadraticAlgebra.omega
  have hpos : 1 ≤ p := by obtain ⟨a,ha⟩ := hp; omega
  have hq := quarter R p hpos k
  change x^(4*2^k)+1 = (v:A)*x^(2*2^k) at hq
  have hv : (v:A) = 0 := by
    change (v : QuadraticAlgebra (ZMod v) 1 (p:ZMod v)) = 0
    ext <;> simp
  have h4 : x^(4*2^k) = -1 := by rw [hv,zero_mul] at hq; exact eq_neg_of_add_eq_zero_left hq
  have h4m : x^(4*2^k*m) = -1 := by rw [pow_mul,h4,hm.neg_one_pow]
  have hcoeff : (U p n : R) = -1 := by
    rcases hphase with h | h
    · let i := 4*2^k*m
      change n=i+1 at h
      have hx := omega_pow R p i
      change x^(i+1) = _ at hx
      rw [pow_succ,h4m,neg_one_mul] at hx
      have he := congrArg QuadraticAlgebra.im hx
      change -1 = (U p (i+1) : R) at he
      simpa [h] using he.symm
    · have hx := omega_pow R p n
      change x^(n+1) = _ at hx
      rw [h,h4m] at hx
      have he := congrArg QuadraticAlgebra.re hx
      change -1 = (U p n : R) at he
      exact he.symm
  intro hs
  obtain ⟨a,ha⟩ := hs
  apply neg_one_nonsquare (v_mod hp k)
  use (a:R)
  rw [←hcoeff,ha,Nat.cast_mul]

def L (d : ℕ) := 2*Nat.fib (d-1) + Nat.fib d

lemma U_one (n : ℕ) : U 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h1 h2 => simp [U,Nat.fib_add_two,h1,h2]

abbrev FAlg := QuadraticAlgebra ℤ 1 1
def root : FAlg := QuadraticAlgebra.omega

lemma fib_im (n : ℕ) : (root^n).im=(Nat.fib n : ℤ) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := omega_pow ℤ 1 n
    change root^(n+1) = _ at h
    simp [h,U_one]

lemma root_trace {d : ℕ} (hd : 0 < d) : QuadraticAlgebra.trace (root^d) = L d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := omega_pow ℤ 1 e
  change root^(e+1) = _ at h
  rw [h,QuadraticAlgebra.trace_def]
  simp [L,U_one]

lemma fib_mul_odd {d : ℕ} (hd : Odd d) (t : ℕ) :
    Nat.fib (d*t) = Nat.fib d * U (L d) t := by
  let z := root^d
  have hd0 : 0 < d := by obtain ⟨u,hu⟩ := hd; omega
  have hn : QuadraticAlgebra.norm z = -1 := by
    rw [show z = root^d from rfl, map_pow]
    have hroot : QuadraticAlgebra.norm root = -1 := by decide
    rw [hroot,hd.neg_one_pow]
  have hz := QuadraticAlgebra.sq_eq_trace_smul_sub_norm z
  rw [root_trace hd0,hn] at hz
  have hzp : z^2 = 1 + (L d : FAlg)*z := by
    simpa [Algebra.smul_def,add_comm] using hz
  have hP (i : ℕ) : (z ^ i).im = (U (L d) i : ℤ) * z.im := by
    induction i using Nat.twoStepInduction with
    | zero => simp [U]; rfl
    | one => simp [U]
    | more i h1 h2 =>
      have hznext : z^(i+2) = z^i + (L d : FAlg)*z^(i+1) := by
        rw [pow_add,hzp,pow_succ]; ring
      rw [hznext]
      simp [U, h1, h2, QuadraticAlgebra.im_mul]
      ring
  have have_im := hP t
  dsimp [z] at have_im
  rw [←pow_mul,fib_im,fib_im] at have_im
  exact_mod_cast (have_im.trans (mul_comm _ _))

end A250093.Lucas

namespace A250093
open QuadraticAlgebra
open scoped QuadraticAlgebra

lemma omega_fib {R : Type*} [CommSemiring R] (j : ℕ) :
    (ω : QuadraticAlgebra R 1 1)^(j+1) = ⟨(Nat.fib j : R), (Nat.fib (j+1) : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ', ih, omega_mul_mk]
    simp [Nat.fib_add_two]

lemma prime_dvd_fib_sq_sub_one (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) :
    q ∣ Nat.fib (q^2-1) := by
  let : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 1 1
  let : CharP A q := charP_of_injective_algebraMap (R := ZMod q)
    (A := A) QuadraticAlgebra.algebraMap_injective q
  let x : A := ω
  let b := 2*x-1
  have hx : x*x=1+x := by
    change (ω : QuadraticAlgebra (ZMod q) 1 1)*ω=1+ω
    simpa only [one_smul] using (omega_mul_omega_eq_add (R := ZMod q) (a := 1) (b := 1))
  have hb : b^2 = 5 := by dsimp [b]; linear_combination 4*hx
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two h2
  have hpow : q^2 = 2*((q-1)*(k+1))+1 := by
    rw [hk]; simp; ring
  have h5q : (5 : ZMod q) ≠ 0 := by
    intro h
    have h' : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using h)
    exact h5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h' |>.resolve_left hq.ne_one)
  have h5A : (5 : A)^(q-1)=1 := by
    simpa only [map_pow, map_ofNat, map_one] using
      congrArg (algebraMap (ZMod q) A) (ZMod.pow_card_sub_one_eq_one h5q)
  have hbf : b^(q^2)=b := by
    rw [hpow,pow_succ, pow_mul, hb, pow_mul, h5A, one_pow, one_mul]
  have hf : (frobenius A q) ((frobenius A q) b)=b := by
    simpa only [frobenius_def, ← pow_mul, sq] using hbf
  simp only [b,map_sub,map_mul,map_ofNat,map_one,frobenius_def,←pow_mul,←sq] at hf
  have hq2 : 2 ≤ q^2 := by nlinarith [hq.two_le]
  have hc : x^(q^2)+x^(q^2)=x+x := by simpa only [two_mul,sub_left_inj] using hf
  have hreal := congrArg QuadraticAlgebra.re hc
  have hr : (x ^ (q^2)).re = (Nat.fib (q^2-1) : ZMod q) := by
    have he := omega_fib (R := ZMod q) (q^2-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q^2)] at he
    exact congrArg QuadraticAlgebra.re he
  change q ∣ Nat.fib (q^2-1)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hq.ne_one)
  change (x^(q^2)).re + (x^(q^2)).re = 0+0 at hreal
  rw [zero_add, ←two_mul, hr] at hreal
  exact (mul_eq_zero.mp hreal).resolve_left h2q

lemma prime_gt_index (r q : ℕ) (hr : r.Prime) (h7 : 7 ≤ r) (hq : q.Prime)
    (hdiv : q ∣ Nat.fib (r^2)) : r < q := by
  have rank : ∀ d, q ∣ Nat.fib d → r ∣ d := by
    intro d hd
    by_contra h
    have hg := (hr.coprime_iff_not_dvd.mpr h).pow_left 2
    have hj := Nat.dvd_gcd hdiv hd
    rw [← Nat.fib_gcd, hg.gcd_eq_one, Nat.fib_one] at hj
    exact hq.not_dvd_one hj
  have h2 : q ≠ 2 := by
    rintro rfl
    have hc := Nat.le_of_dvd (by decide : 0 < 3) (rank 3 (by decide))
    omega
  have h5 : q ≠ 5 := by
    rintro rfl
    have hc := Nat.le_of_dvd (by decide : 0 < 5) (rank 5 (by decide))
    omega
  have hqid := rank (q^2-1) (prime_dvd_fib_sq_sub_one q hq h2 h5)
  have hge := hq.two_le
  have he : q^2-1=(q-1)*(q+1) := by
    have eq : q=q-1+1 := by omega
    conv_lhs => lhs; lhs; rw [eq]
    rw [show q+1=q-1+1+1 by omega]
    rw [show (q-1+1)^2=(q-1)*(q-1+1+1)+1 by ring]
    omega
  rw [he] at hqid
  rcases hr.dvd_mul.mp hqid with h | h
  · have := Nat.le_of_dvd (by omega : 0<q-1) h
    omega
  · obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have hodd := hr.odd_of_ne_two (by omega)
    have hqodd := hq.odd_of_ne_two h2
    have ht1 : t ≠ 1 := by rintro rfl; simp at ht; obtain ⟨a,ha⟩ := hodd; obtain ⟨b,hb⟩ := hqodd; omega
    have ht2 : 2 ≤ t := by omega
    nlinarith

end A250093

namespace A250093.FibLift

lemma fib_pair (d t : ℕ) :
    ∃ u v : ℕ,
      Nat.fib ((d + 1) * t) =
          Nat.fib (d + 1) * (t * Nat.fib d ^ (t - 1) + Nat.fib (d + 1) * u) ∧
      Nat.fib ((d + 1) * t + 1) = Nat.fib d ^ t + Nat.fib (d + 1) * v := by
  induction t with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    let m := (d + 1) * t
    change Nat.fib m = _ at hu
    change Nat.fib (m + 1) = _ at hv
    have hf : t * Nat.fib d ^ (t - 1) * Nat.fib d = t * Nat.fib d ^ t := by
      cases t <;> simp [pow_succ, mul_assoc]
    have h₁ : (d + 1) * (t + 1) = m + d + 1 := by dsimp [m]; ring
    have h₂ : (d + 1) * (t + 1) + 1 = (m + 1) + d + 1 := by dsimp [m]; ring
    refine ⟨u * Nat.fib d + v, v * Nat.fib d + Nat.fib (m + 1 + 1), ?_, ?_⟩
    · rw [h₁, Nat.fib_add, hu, hv]
      simp only [Nat.add_sub_cancel]
      linear_combination (Nat.fib (d+1)) * hf
    · rw [h₂, Nat.fib_add, hv, pow_succ]
      ring

lemma fib_mul_lift (d t : ℕ) (hd : 0 < d) :
    ∃ c : ℕ, Nat.fib (d * t) = Nat.fib d * c ∧
      c ≡ t * Nat.fib (d - 1) ^ (t - 1) [MOD Nat.fib d] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨u, _, hu, _⟩ := fib_pair k t
  refine ⟨_, hu, ?_⟩
  simp [Nat.ModEq, Nat.add_mod]

-- Consecutive Fibonacci numbers are coprime, so only the index multiplier
-- can contribute a common prime factor of the quotient and the original term.
lemma fib_mul_quotient_gcd (d t : ℕ) (hd : 0 < d) :
    ∃ c : ℕ, Nat.fib (d * t) = Nat.fib d * c ∧
      Nat.gcd c (Nat.fib d) = Nat.gcd t (Nat.fib d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨c, h, hc⟩ := fib_mul_lift (k + 1) t (by omega)
  refine ⟨c, h, hc.gcd_eq.trans ?_⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.Coprime.gcd_mul_right_cancel t ((Nat.fib_coprime_fib_succ k).pow_left _)

lemma fib_mul_preserve (d t q : ℕ) (hd : 0 < d) (_hq : q.Prime)
    (hqb : q ∣ Nat.fib d) (hqt : ¬q ∣ t) :
    (Nat.fib (d * t)).factorization q = (Nat.fib d).factorization q := by
  obtain ⟨c, hc, hg⟩ := fib_mul_quotient_gcd d t hd
  have hqc : ¬q ∣ c := by
    intro hp
    have hh := Nat.dvd_gcd hp hqb
    rw [hg] at hh
    exact hqt (hh.trans (Nat.gcd_dvd_left _ _))
  have hc0 : c ≠ 0 := by intro h; apply hqc; simp [h]
  rw [hc, Nat.factorization_mul (Nat.fib_pos.mpr hd).ne' hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqc, add_zero]

lemma fib_mul_once (d t q : ℕ) (hd : 0 < d) (hq : q.Prime)
    (h : q ∣ Nat.fib d ∧ ¬ q ^ 2 ∣ Nat.fib d) (hqt : ¬ q ∣ t) :
    q ∣ Nat.fib (d*t) ∧ ¬ q ^ 2 ∣ Nat.fib (d*t) := by
  have ht : t ≠ 0 := by intro he; exact hqt (he ▸ dvd_zero _)
  have f0 := (Nat.fib_pos.mpr hd).ne'
  have g0 := (Nat.fib_pos.mpr (Nat.mul_pos hd (Nat.pos_of_ne_zero ht))).ne'
  have hh := fib_mul_preserve d t q hd hq h.1 hqt
  refine ⟨h.1.trans (Nat.fib_dvd d (d*t) (dvd_mul_right d t)), ?_⟩
  rw [hq.pow_dvd_iff_le_factorization g0, hh, ← hq.pow_dvd_iff_le_factorization f0]
  exact h.2

end A250093.FibLift

namespace A250093.FibSmall

def Once (q v : ℕ) : Prop := q ∣ v ∧ ¬ q ^ 2 ∣ v

lemma prime_eq_of_once {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : Once q (p * k ^ 2)) : q = p := by
  rcases hq.dvd_mul.mp h.1 with hqp | hqk
  · exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
  · have hk := hq.dvd_of_dvd_pow hqk
    exact False.elim (h.2 ((pow_dvd_pow_of_dvd hk 2).trans (dvd_mul_left _ _)))

lemma smooth
    (preserve : ∀ (d t q : ℕ), 0 < d → q.Prime → Once q (Nat.fib d) →
      ¬ q ∣ t → Once q (Nat.fib (d*t)))
    {n p k : ℕ} (_hn : 1 ≤ n) (hp : p.Prime) (hk : 1 ≤ k)
    (hf : Nat.fib (n ^ 2) = p * k ^ 2)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5) : p = 3 ∨ p = 3001 := by
  have row {m q : ℕ} (hm : 0 < m) (hdiv : m ∣ n) (hq : q.Prime)
      (hval : Once q (Nat.fib (m ^ 2))) (hsafe : ¬ q ∣ n) : q = p := by
    obtain ⟨u, hu⟩ := hdiv
    have hqu : ¬ q ∣ u ^ 2 := fun h => hsafe
      (hu ▸ (hq.dvd_of_dvd_pow h).trans (dvd_mul_left _ _))
    have h := preserve (m ^ 2) (u ^ 2) q (by positivity) hq hval hqu
    rw [← mul_pow, ← hu, hf] at h
    exact prime_eq_of_once hq hp h
  have big {q : ℕ} (hq : q.Prime) (h5 : 5 < q) : ¬ q ∣ n :=
    fun h => (Nat.not_lt_of_ge (hs q hq h)) h5
  have clash {m q r : ℕ} (hm : 0 < m) (hdiv : m ∣ n) (hqr : q ≠ r)
      (hq : q.Prime) (hr : r.Prime)
      (hqv : Once q (Nat.fib (m ^ 2))) (hrv : Once r (Nat.fib (m ^ 2)))
      (hnq : ¬q ∣ n) (hnr : ¬r ∣ n) : False :=
    hqr ((row hm hdiv hq hqv hnq).trans (row hm hdiv hr hrv hnr).symm)
  have small {v : ℕ} (hv : v ∣ n) (h : v ≠ 1) : 2 ∣ v ∨ 3 ∣ v ∨ 5 ∣ v := by
    let q := v.minFac
    have hq : q.Prime := Nat.minFac_prime h
    have hvq : q ∣ v := Nat.minFac_dvd v
    have h5 := hs q hq (hvq.trans hv)
    have hset : ∀ j ≤ 5, Nat.Prime j → j = 2 ∨ j = 3 ∨ j = 5 := by decide
    rcases hset q h5 hq with h | h | h <;> simp_all
  by_cases h4 : 4 ∣ n
  · exfalso
    apply clash (m := 4) (q := 7) (r := 47) (by decide) h4 <;>
      first | apply big <;> norm_num | norm_num [Once]
  by_cases h6 : 6 ∣ n
  · exfalso
    apply clash (m := 6) (q := 17) (r := 19) (by decide) h6 <;>
      first | apply big <;> norm_num | norm_num [Once]
  by_cases h10 : 10 ∣ n
  · exfalso
    apply clash (m := 10) (q := 101) (r := 3001) (by decide) h10 <;>
      first | apply big <;> norm_num | norm_num [Once]
  by_cases h25 : 25 ∣ n
  · exfalso
    apply clash (m := 25) (q := 3001) (r := 532501) (by decide) h25 <;>
      first | apply big <;> norm_num | norm_num [Once]
  have branch {m : ℕ} (hm : m ∣ n) (h2 : ¬ 2*m ∣ n) (h3 : ¬ 3*m ∣ n)
      (h5 : ¬ 5*m ∣ n) : n = m := by
    obtain ⟨t, ht⟩ := hm
    by_cases h : t = 1
    · simpa [h] using ht
    have htn : t ∣ n := ht ▸ dvd_mul_left _ _
    rcases small htn h with ha | ha | ha
    · exact False.elim (h2 (ht ▸ by simpa [mul_comm] using Nat.mul_dvd_mul_left m ha))
    · exact False.elim (h3 (ht ▸ by simpa [mul_comm] using Nat.mul_dvd_mul_left m ha))
    · exact False.elim (h5 (ht ▸ by simpa [mul_comm] using Nat.mul_dvd_mul_left m ha))
  by_cases h2 : 2 ∣ n
  · have he := branch h2 h4 h6 h10
    rw [he] at hf
    have h : Once 3 (Nat.fib (2^2)) := by norm_num [Once]
    rw [hf] at h
    exact Or.inl (prime_eq_of_once (by decide) hp h).symm
  by_cases h3 : 3 ∣ n
  · exfalso
    apply clash (m := 3) (q := 2) (r := 17) (by decide) h3 <;>
      first | exact h2 | apply big <;> norm_num | norm_num [Once]
  by_cases h5 : 5 ∣ n
  · have he := branch h5 h10 (fun h => h3 ((by decide : 3 ∣ 3*5).trans h)) h25
    rw [he] at hf
    have h : Once 3001 (Nat.fib (5^2)) := by norm_num [Once]
    rw [hf] at h
    exact Or.inr (prime_eq_of_once (by norm_num) hp h).symm
  have he : n = 1 := by
    by_contra h
    exact (small (dvd_refl n) h).elim h2 (fun h => h.elim h3 h5)
  rw [he] at hf
  norm_num at hf
  have := hp.two_le
  have := Nat.le_mul_of_pos_right p (by positivity : 0 < k^2)
  omega

end A250093.FibSmall

namespace A250093
lemma forced_prime {a b p k : ℕ} (hp : p.Prime) (hc : a.Coprime b)
    (hs : ¬IsSquare a) (h : a*b=p*k^2) : p ∣ a := by
  by_contra hn
  have hpb := (hp.dvd_mul.mp (show p ∣ a*b by rw [h]; exact dvd_mul_right _ _)).resolve_left hn
  obtain ⟨c,rfl⟩ := hpb
  have h' : p*(a*c)=p*k^2 := by simpa only [mul_left_comm] using h
  have he := Nat.eq_of_mul_eq_mul_left hp.pos h'
  have hh : Nat.Coprime a c := hc.of_dvd_right (dvd_mul_left _ _)
  have hg : IsUnit (gcd a c) := by
    change IsUnit (Nat.gcd a c)
    rw [hh.gcd_eq_one]
    exact isUnit_one
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow hg he
  exact hs ⟨y,by simpa [pow_two] using hy⟩

-- The two nonsquare factors of F_(r²) are coprime to each other and to
-- the remaining quotient in F_(n²). Each would have to contain p.
lemma large_index (coprimeQuot :
    ∀ d t : ℕ, 0 < d → (Nat.fib d).Coprime t →
      ∃ c, Nat.fib (d*t) = Nat.fib d * c ∧ (Nat.fib d).Coprime c)
    {n r p k : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) (hrn : r ∣ n)
    (hmax : ∀ q, q.Prime → q ∣ n → q ≤ r)
    (hp : p.Prime) (eqn : Nat.fib (n^2) = p*k^2) : False := by
  obtain ⟨t, rfl⟩ := hrn
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  let b := Nat.fib r
  let c := A250093.Lucas.U (A250093.Lucas.L r) r
  have hbc : Nat.fib (r^2)=b*c := by simpa [pow_two,b,c] using A250093.Lucas.fib_mul_odd hodd r
  have bd : b ∣ Nat.fib (r^2) := by rw [hbc]; exact dvd_mul_right _ _
  have nq : ¬2 ∣ b := by
    intro h
    have := prime_gt_index r 2 hr h7 Nat.prime_two (h.trans bd)
    omega
  have hbo : Odd b := by simpa only [← Nat.not_even_iff_odd, even_iff_two_dvd] using nq
  have hl : Odd (A250093.Lucas.L r) := by
    rw [A250093.Lucas.L]
    change Odd (2 * Nat.fib (r-1) + b)
    obtain ⟨i,hi⟩ := hbo
    exact ⟨Nat.fib (r-1)+i,by omega⟩
  have hbs : ¬IsSquare b := by
    simpa [b,A250093.Lucas.U_one] using A250093.Lucas.odd_U_nonsquare (by decide : Odd 1) hodd (by omega : 3≤r)
  have hcs : ¬IsSquare c := A250093.Lucas.odd_U_nonsquare hl hodd (by omega)
  have hbr : b.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro w
    exact (lt_irrefl r) (prime_gt_index r r hr h7 hr (w.trans bd))
  obtain ⟨e,he,hbe⟩ := coprimeQuot r r hr.pos hbr
  rw [←pow_two,hbc] at he
  have bpos : 0 < b := Nat.fib_pos.mpr hr.pos
  have ec : c=e := Nat.eq_of_mul_eq_mul_left bpos he
  have co : b.Coprime c := ec ▸ hbe
  have hd : (Nat.fib (r^2)).Coprime t := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqt
    have hm := hmax q hq (hqt.trans (dvd_mul_left _ _))
    have := prime_gt_index r q hr h7 hq hqd
    omega
  obtain ⟨w,hw,hbw⟩ := coprimeQuot (r^2) (t^2) (by positivity) (hd.pow_right 2)
  rw [hbc] at hbw hw
  rw [mul_pow,hw] at eqn
  have eq1 : b*(c*w)=p*k^2 := by simpa [mul_assoc] using eqn
  have eq2 : c*(b*w)=p*k^2 := by simpa [mul_comm,mul_assoc,mul_left_comm] using eqn
  obtain ⟨bw,cw⟩ := Nat.coprime_mul_iff_left.mp hbw
  have h1 := forced_prime hp (co.mul_right bw) hbs eq1
  have h2 := forced_prime hp (co.symm.mul_right cw) hcs eq2
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt h1 h2) co

lemma quotient_coprime (d t : ℕ) (hd : 0<d) (ht : (Nat.fib d).Coprime t) :
    ∃ c, Nat.fib (d*t)=Nat.fib d*c ∧ (Nat.fib d).Coprime c := by
  obtain ⟨c,hc,hg⟩ := A250093.FibLift.fib_mul_quotient_gcd d t hd
  exact ⟨c,hc,Nat.Coprime.symm (hg.trans ht.symm.gcd_eq_one)⟩

end A250093

open A250093

theorem OMA.solution : type_of% @OMA.S_oeis_a250093.main := by
  intro n p k hn hp hk h
  by_cases hs : ∀ q : ℕ, q.Prime → q ∣ n → q≤5
  · exact A250093.FibSmall.smooth A250093.FibLift.fib_mul_once hn hp hk h hs
  push Not at hs
  obtain ⟨s,hsp,hsd,h5⟩ := hs
  have hm := hsp.mem_primeFactors hsd (by omega : n ≠ 0)
  let r := n.primeFactors.max' ⟨s,hm⟩
  have hsr : s ≤ r := Finset.le_max' _ _ hm
  have hmem : r ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have h6 : r ≠ 6 := by intro h6; have hprime : Nat.Prime 6 := h6 ▸ hr; norm_num at hprime
  exact (large_index quotient_coprime hr (by omega) hd
    (fun q hq hqn => Finset.le_max' _ _ (hq.mem_primeFactors hqn (by omega))) hp h).elim
