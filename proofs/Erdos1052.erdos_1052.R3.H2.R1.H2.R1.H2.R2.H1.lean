import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Unitary perfect numbers with five distinct prime factors

`upq1052_five`: a unitary perfect number with exactly five distinct prime factors is `87360`.
The unitary parts `q = p ^ e` are pairwise coprime, at least `2`, and satisfy
`∏ (1 + q) = 2 ∏ q`. A certified kernel enumeration of all sorted solutions
`2 ≤ q1 < ... < q5` (674 of them) shows that only `(3, 5, 7, 13, 64)` is pairwise coprime.
-/

/-!
# No unitary perfect number has exactly six distinct prime factors

`upr1052_six`: the unitary parts `q = p ^ e` of a unitary perfect number are pairwise coprime,
at least `2`, and satisfy `∏ (1 + q) = 2 ∏ q`. A certified kernel enumeration of the sorted
solutions `2 ≤ q1 < ... < q6`, pruned as soon as a new part shares a factor with the earlier
ones, shows that no pairwise coprime solution with six parts exists.
-/

/-! Five or six distinct prime factors: the five-part classification gives `87360`, and the
six-part enumeration rules out six prime factors. -/

namespace OMA.Helpers

/-- Loop over `q, q + 1, ...` with fuel: stops with `true` once `(q + 1) ^ k * D < N * q ^ k`,
otherwise requires `f q`. -/
def upq1052_lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 1))) fuel

theorem upq1052_lp_succ (k N D : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    upq1052_lp k N D f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true
        (f q && upq1052_lp k N D f fuel (q + 1)) := rfl

theorem upq1052_ratio (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) k

theorem upq1052_lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    upq1052_lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [upq1052_lp])
  | succ fuel ih =>
    intro q h hq x hqx hx
    rw [upq1052_lp_succ] at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exfalso
      have h1 := upq1052_ratio k q x hqx
      have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
      have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
      have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
        calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
          _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
          _ = (q + 1) ^ k * D * x ^ k := by ring
      have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hxk
      have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
      omega
    · have hb : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
        cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
        · rfl
        · rw [Nat.blt_eq] at hh; exact absurd hh hc
      rw [hb, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 1) h.2 (by omega) x hlt hx

theorem upq1052_key (j x N D P Q : ℕ) (hQ : 0 < Q) (h : (1 + x) * P * D = N * x * Q)
    (hPQ : P * x ^ j ≤ (1 + x) ^ j * Q) : N * x ^ (j + 1) ≤ (x + 1) ^ (j + 1) * D := by
  apply Nat.le_of_mul_le_mul_right (c := Q) _ hQ
  calc N * x ^ (j + 1) * Q = (N * x * Q) * x ^ j := by ring
    _ = (1 + x) * P * D * x ^ j := by rw [h]
    _ = (1 + x) * D * (P * x ^ j) := by ring
    _ ≤ (1 + x) * D * ((1 + x) ^ j * Q) := Nat.mul_le_mul_left _ hPQ
    _ = (x + 1) ^ (j + 1) * D * Q := by ring

theorem upq1052_strict (x N D P Q : ℕ) (hD : 0 < D) (hQP : Q < P)
    (h : (1 + x) * P * D = N * x * Q) : (x + 1) * D < N * x := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : N * x * Q ≤ (x + 1) * D * Q := Nat.mul_le_mul_right _ hc
  have h2 : (x + 1) * D * Q < (x + 1) * D * P :=
    Nat.mul_lt_mul_of_pos_left hQP (Nat.mul_pos (by omega) hD)
  have h3 : (x + 1) * D * P = (1 + x) * P * D := by ring
  omega

theorem upq1052_one (x y : ℕ) (h : x ≤ y) : (1 + y) * x ^ 1 ≤ (1 + x) ^ 1 * y := by
  rw [pow_one, pow_one]; nlinarith

theorem upq1052_pm (x P1 Q1 P2 Q2 i j : ℕ) (h1 : P1 * x ^ i ≤ (1 + x) ^ i * Q1)
    (h2 : P2 * x ^ j ≤ (1 + x) ^ j * Q2) : P1 * P2 * x ^ (i + j) ≤ (1 + x) ^ (i + j) * (Q1 * Q2) := by
  calc P1 * P2 * x ^ (i + j) = (P1 * x ^ i) * (P2 * x ^ j) := by ring
    _ ≤ ((1 + x) ^ i * Q1) * ((1 + x) ^ j * Q2) := Nat.mul_le_mul h1 h2
    _ = (1 + x) ^ (i + j) * (Q1 * Q2) := by ring

/-- Leaf test: not pairwise coprime, or the tuple `(3, 5, 7, 13, 64)`. -/
def upq1052_leaf (a b c d e : ℕ) : Bool :=
  !(Nat.beq (Nat.gcd a b) 1 && Nat.beq (Nat.gcd a c) 1 && Nat.beq (Nat.gcd a d) 1 &&
    Nat.beq (Nat.gcd a e) 1 && Nat.beq (Nat.gcd b c) 1 && Nat.beq (Nat.gcd b d) 1 &&
    Nat.beq (Nat.gcd b e) 1 && Nat.beq (Nat.gcd c d) 1 && Nat.beq (Nat.gcd c e) 1 &&
    Nat.beq (Nat.gcd d e) 1) ||
  (Nat.beq a 3 && Nat.beq b 5 && Nat.beq c 7 && Nat.beq d 13 && Nat.beq e 64)

/-- Last part, from the linear equation `(1 + e) D = N e`. -/
def upq1052_L1 (a b c d m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (upq1052_leaf a b c d (D / (N - D))) true

def upq1052_L2 (a b c m N D : ℕ) : Bool :=
  upq1052_lp 2 N D (fun d => cond (Nat.blt ((d + 1) * D) (N * d))
    (upq1052_L1 a b c d (d + 1) (N * d) (D * (d + 1))) true) 100000 m

def upq1052_L3 (a b m N D : ℕ) : Bool :=
  upq1052_lp 3 N D (fun c => cond (Nat.blt ((c + 1) * D) (N * c))
    (upq1052_L2 a b c (c + 1) (N * c) (D * (c + 1))) true) 100000 m

def upq1052_L4 (a m N D : ℕ) : Bool :=
  upq1052_lp 4 N D (fun b => cond (Nat.blt ((b + 1) * D) (N * b))
    (upq1052_L3 a b (b + 1) (N * b) (D * (b + 1))) true) 100000 m

def upq1052_L5 : Bool :=
  upq1052_lp 5 2 1 (fun a => cond (Nat.blt ((a + 1) * 1) (2 * a))
    (upq1052_L4 a (a + 1) (2 * a) (1 * (a + 1))) true) 100000 2

theorem upq1052_L5_true : upq1052_L5 = true := by decide +kernel

theorem upq1052_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem upq1052_L1_sound (a b c d m N D : ℕ) (hL : upq1052_L1 a b c d m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (he : 1 ≤ e) (h : (1 + e) * D = N * e) :
    upq1052_leaf a b c d e = true := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  unfold upq1052_L1 at hL
  rw [hs, hdiv, hmod, upq1052_blt_true hND, Nat.ble_eq_true_of_le hme] at hL
  simpa using hL

theorem upq1052_L2_sound (a b c m N D : ℕ) (hL : upq1052_L2 a b c m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (d e : ℕ) (hmd : m ≤ d) (hde : d < e)
    (h : (1 + d) * (1 + e) * D = N * d * e) : upq1052_leaf a b c d e = true := by
  have hb : N * d ^ 2 ≤ (d + 1) ^ 2 * D :=
    upq1052_key 1 d N D (1 + e) e (by omega) h (upq1052_one d e hde.le)
  have hf := upq1052_lp_sound 2 N D _ 100000 m hL hm d hmd hb
  have hs := upq1052_strict d N D (1 + e) e hD (by omega) h
  simp only [upq1052_blt_true hs, cond_true] at hf
  exact upq1052_L1_sound a b c d (d + 1) (N * d) (D * (d + 1)) hf
    (Nat.mul_pos hD (by omega)) e hde (by omega) (by linarith)

theorem upq1052_L3_sound (a b m N D : ℕ) (hL : upq1052_L3 a b m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (c d e : ℕ) (hmc : m ≤ c) (hcd : c < d) (hde : d < e)
    (h : (1 + c) * ((1 + d) * (1 + e)) * D = N * c * (d * e)) :
    upq1052_leaf a b c d e = true := by
  have hQ : 0 < d * e := Nat.mul_pos (by omega) (by omega)
  have hPQ : (1 + d) * (1 + e) * c ^ 2 ≤ (1 + c) ^ 2 * (d * e) :=
    upq1052_pm c _ _ _ _ 1 1 (upq1052_one c d hcd.le) (upq1052_one c e (by omega))
  have hb : N * c ^ 3 ≤ (c + 1) ^ 3 * D := upq1052_key 2 c N D _ _ hQ h hPQ
  have hf := upq1052_lp_sound 3 N D _ 100000 m hL hm c hmc hb
  have hs := upq1052_strict c N D _ _ hD (by nlinarith) h
  simp only [upq1052_blt_true hs, cond_true] at hf
  exact upq1052_L2_sound a b c (c + 1) (N * c) (D * (c + 1)) hf (by omega)
    (Nat.mul_pos hD (by omega)) d e hcd hde (by linarith)

theorem upq1052_L4_sound (a m N D : ℕ) (hL : upq1052_L4 a m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (b c d e : ℕ) (hmb : m ≤ b) (hbc : b < c) (hcd : c < d)
    (hde : d < e)
    (h : (1 + b) * ((1 + c) * (1 + d) * (1 + e)) * D = N * b * (c * d * e)) :
    upq1052_leaf a b c d e = true := by
  have hQ : 0 < c * d * e := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hPQ : (1 + c) * (1 + d) * (1 + e) * b ^ 3 ≤ (1 + b) ^ 3 * (c * d * e) :=
    upq1052_pm b _ _ _ _ 2 1
      (upq1052_pm b _ _ _ _ 1 1 (upq1052_one b c hbc.le) (upq1052_one b d (by omega)))
      (upq1052_one b e (by omega))
  have hb : N * b ^ 4 ≤ (b + 1) ^ 4 * D := upq1052_key 3 b N D _ _ hQ h hPQ
  have hf := upq1052_lp_sound 4 N D _ 100000 m hL hm b hmb hb
  have hlt : c * d * e < (1 + c) * (1 + d) * (1 + e) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
  have hs := upq1052_strict b N D _ _ hD hlt h
  simp only [upq1052_blt_true hs, cond_true] at hf
  exact upq1052_L3_sound a b (b + 1) (N * b) (D * (b + 1)) hf (by omega)
    (Nat.mul_pos hD (by omega)) c d e hbc hcd hde (by linarith)

theorem upq1052_L5_sound (a b c d e : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) * (1 + e) = 2 * (a * b * c * d * e)) :
    upq1052_leaf a b c d e = true := by
  have h' : (1 + a) * ((1 + b) * (1 + c) * (1 + d) * (1 + e)) * 1
      = 2 * a * (b * c * d * e) := by linarith
  have hQ : 0 < b * c * d * e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + b) * (1 + c) * (1 + d) * (1 + e) * a ^ 4 ≤ (1 + a) ^ 4 * (b * c * d * e) :=
    upq1052_pm a _ _ _ _ 3 1
      (upq1052_pm a _ _ _ _ 2 1
        (upq1052_pm a _ _ _ _ 1 1 (upq1052_one a b hab.le) (upq1052_one a c (by omega)))
        (upq1052_one a d (by omega)))
      (upq1052_one a e (by omega))
  have hb : 2 * a ^ 5 ≤ (a + 1) ^ 5 * 1 := upq1052_key 4 a 2 1 _ _ hQ h' hPQ
  have hf := upq1052_lp_sound 5 2 1 _ 100000 2 upq1052_L5_true (by omega) a ha hb
  have hlt : b * c * d * e < (1 + b) * (1 + c) * (1 + d) * (1 + e) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega))
      (by omega)
  have hs := upq1052_strict a 2 1 _ _ (by omega) hlt h'
  simp only [upq1052_blt_true hs, cond_true] at hf
  exact upq1052_L4_sound a (a + 1) (2 * a) (1 * (a + 1)) hf (by omega) (by omega)
    b c d e hab hbc hcd hde (by linarith)

theorem upq1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upq1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upq1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upq1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upq1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upq1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upq1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upq1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upq1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upq1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upq1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upq1052_pf_prod n T hT
  · intro d hd
    exact upq1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upq1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upq1052_sum_eq_prod n h.2, upq1052_sum_all n h.2, h.1]
  ring

theorem upq1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upq1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upq1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne


theorem upq1052_sorted (a b c d e : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e)
    (c1 : Nat.Coprime a b) (c2 : Nat.Coprime a c) (c3 : Nat.Coprime a d) (c4 : Nat.Coprime a e)
    (c5 : Nat.Coprime b c) (c6 : Nat.Coprime b d) (c7 : Nat.Coprime b e)
    (c8 : Nat.Coprime c d) (c9 : Nat.Coprime c e) (c10 : Nat.Coprime d e)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) * (1 + e) = 2 * (a * b * c * d * e)) :
    a * b * c * d * e = 87360 := by
  have hl := upq1052_L5_sound a b c d e ha hab hbc hcd hde h
  unfold upq1052_leaf at hl
  rw [Nat.Coprime] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] at hl
  simp only [Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Nat.beq_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨h3, h5⟩, h7⟩, h13⟩, h64⟩ := hl
  rw [Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h7,
    Nat.eq_of_beq_eq_true h13, Nat.eq_of_beq_eq_true h64]

theorem upq1052_five : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 5 →
    n = 87360 := by
  intro n hn hc
  have hf := upq1052_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upq1052_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upq1052_part_ge n q hq
    omega
  have hS : (n.primeFactors.image (fun p => p ^ n.factorization p)).card = 5 := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have hge : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upq1052_part_ge n p hp
  have hcop : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      ∀ y ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upq1052_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  have h1 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), (1 + x) = 2 * n := by
    rw [Finset.prod_image hinj]; exact hf
  have h2 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
    rw [Finset.prod_image hinj]; exact hnp
  set S := n.primeFactors.image (fun p => p ^ n.factorization p) with hSdef
  have hprod : ∀ F : ℕ → ℕ, ∏ x ∈ S, F x = ∏ i : Fin 5, F (S.orderEmbOfFin hS i) := by
    intro F
    calc ∏ x ∈ S, F x = ∏ x ∈ Finset.univ.image (S.orderEmbOfFin hS), F x := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∏ i : Fin 5, F (S.orderEmbOfFin hS i) :=
          Finset.prod_image (fun i _ j _ hij => (S.orderEmbOfFin hS).injective hij)
  rw [hprod, Fin.prod_univ_five] at h1 h2
  have hm : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  have hlt : ∀ i j : Fin 5, i < j → S.orderEmbOfFin hS i < S.orderEmbOfFin hS j :=
    fun i j hij => (S.orderEmbOfFin hS).strictMono hij
  have hcp : ∀ i j : Fin 5, i < j →
      Nat.Coprime (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j) :=
    fun i j hij => hcop _ (hm i) _ (hm j) (hlt i j hij).ne
  have key := upq1052_sorted _ _ _ _ _ (hge _ (hm 0)) (hlt 0 1 (by decide)) (hlt 1 2 (by decide))
    (hlt 2 3 (by decide)) (hlt 3 4 (by decide)) (hcp 0 1 (by decide)) (hcp 0 2 (by decide))
    (hcp 0 3 (by decide)) (hcp 0 4 (by decide)) (hcp 1 2 (by decide)) (hcp 1 3 (by decide))
    (hcp 1 4 (by decide)) (hcp 2 3 (by decide)) (hcp 2 4 (by decide)) (hcp 3 4 (by decide))
    (by rw [h1, h2])
  rw [← h2, key]


/-- Loop over `q, q + 1, ...` with fuel: stops with `true` once `(q + 1) ^ k * D < N * q ^ k`,
otherwise requires `f q`. -/
def upr1052_lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 1))) fuel

theorem upr1052_lp_succ (k N D : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    upr1052_lp k N D f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true
        (f q && upr1052_lp k N D f fuel (q + 1)) := rfl

theorem upr1052_ratio (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) k

theorem upr1052_lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    upr1052_lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [upr1052_lp])
  | succ fuel ih =>
    intro q h hq x hqx hx
    rw [upr1052_lp_succ] at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exfalso
      have h1 := upr1052_ratio k q x hqx
      have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
      have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
      have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
        calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
          _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
          _ = (q + 1) ^ k * D * x ^ k := by ring
      have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hxk
      have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
      omega
    · have hb : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
        cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
        · rfl
        · rw [Nat.blt_eq] at hh; exact absurd hh hc
      rw [hb, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 1) h.2 (by omega) x hlt hx

theorem upr1052_key (j x N D P Q : ℕ) (hQ : 0 < Q) (h : (1 + x) * P * D = N * x * Q)
    (hPQ : P * x ^ j ≤ (1 + x) ^ j * Q) : N * x ^ (j + 1) ≤ (x + 1) ^ (j + 1) * D := by
  apply Nat.le_of_mul_le_mul_right (c := Q) _ hQ
  calc N * x ^ (j + 1) * Q = (N * x * Q) * x ^ j := by ring
    _ = (1 + x) * P * D * x ^ j := by rw [h]
    _ = (1 + x) * D * (P * x ^ j) := by ring
    _ ≤ (1 + x) * D * ((1 + x) ^ j * Q) := Nat.mul_le_mul_left _ hPQ
    _ = (x + 1) ^ (j + 1) * D * Q := by ring

theorem upr1052_strict (x N D P Q : ℕ) (hD : 0 < D) (hQP : Q < P)
    (h : (1 + x) * P * D = N * x * Q) : (x + 1) * D < N * x := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : N * x * Q ≤ (x + 1) * D * Q := Nat.mul_le_mul_right _ hc
  have h2 : (x + 1) * D * Q < (x + 1) * D * P :=
    Nat.mul_lt_mul_of_pos_left hQP (Nat.mul_pos (by omega) hD)
  have h3 : (x + 1) * D * P = (1 + x) * P * D := by ring
  omega

theorem upr1052_one (x y : ℕ) (h : x ≤ y) : (1 + y) * x ^ 1 ≤ (1 + x) ^ 1 * y := by
  rw [pow_one, pow_one]; nlinarith

theorem upr1052_pm (x P1 Q1 P2 Q2 i j : ℕ) (h1 : P1 * x ^ i ≤ (1 + x) ^ i * Q1)
    (h2 : P2 * x ^ j ≤ (1 + x) ^ j * Q2) : P1 * P2 * x ^ (i + j) ≤ (1 + x) ^ (i + j) * (Q1 * Q2) := by
  calc P1 * P2 * x ^ (i + j) = (P1 * x ^ i) * (P2 * x ^ j) := by ring
    _ ≤ ((1 + x) ^ i * Q1) * ((1 + x) ^ j * Q2) := Nat.mul_le_mul h1 h2
    _ = (1 + x) ^ (i + j) * (Q1 * Q2) := by ring

theorem upr1052_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- Last part, from the linear equation `(1 + e) D = N e`: fails only for a part coprime to `P`. -/
def upr1052_L1 (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (!(Nat.beq (Nat.gcd (D / (N - D)) P) 1)) true

/-- One level: loop over the next part `q`, skipping parts that share a factor with `P`. -/
def upr1052_lev (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  upr1052_lp k N D (fun q => cond (Nat.beq (Nat.gcd q P) 1 && Nat.blt ((q + 1) * D) (N * q))
    (g (P * q) (q + 1) (N * q) (D * (q + 1))) true) 100000 m

def upr1052_L2 (P m N D : ℕ) : Bool := upr1052_lev 2 upr1052_L1 P m N D
def upr1052_L3 (P m N D : ℕ) : Bool := upr1052_lev 3 upr1052_L2 P m N D
def upr1052_L4 (P m N D : ℕ) : Bool := upr1052_lev 4 upr1052_L3 P m N D
def upr1052_L5 (P m N D : ℕ) : Bool := upr1052_lev 5 upr1052_L4 P m N D
def upr1052_L6 (P m N D : ℕ) : Bool := upr1052_lev 6 upr1052_L5 P m N D

theorem upr1052_L6_true : upr1052_L6 1 2 2 1 = true := by decide +kernel

theorem upr1052_L1_sound (P m N D : ℕ) (hL : upr1052_L1 P m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (h : (1 + e) * D = N * e)
    (hc : Nat.Coprime e P) : False := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold upr1052_L1 at hL
  rw [hs, hdiv, hmod, upr1052_blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  simp at hL

theorem upr1052_lev_sound (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hL : upr1052_lev k g P m N D = true) (hm : 1 ≤ m) (x : ℕ) (hmx : m ≤ x)
    (hb : N * x ^ k ≤ (x + 1) ^ k * D) (hc : Nat.Coprime x P) (hs : (x + 1) * D < N * x) :
    g (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold upr1052_lev at hL
  have hf := upr1052_lp_sound k N D _ 100000 m hL hm x hmx hb
  have hc' : Nat.gcd x P = 1 := hc
  simp only [hc', Nat.beq_refl, upr1052_blt_true hs, Bool.and_self, cond_true] at hf
  exact hf

theorem upr1052_L2_sound (P m N D : ℕ) (hL : upr1052_L2 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (d e : ℕ) (hmd : m ≤ d) (hde : d < e)
    (c1 : Nat.Coprime d P) (c2 : Nat.Coprime e (P * d))
    (h : (1 + d) * (1 + e) * D = N * d * e) : False := by
  have hb : N * d ^ 2 ≤ (d + 1) ^ 2 * D :=
    upr1052_key 1 d N D (1 + e) e (by omega) h (upr1052_one d e hde.le)
  have hs := upr1052_strict d N D (1 + e) e hD (by omega) h
  have hf := upr1052_lev_sound 2 upr1052_L1 P m N D hL hm d hmd hb c1 hs
  exact upr1052_L1_sound _ _ _ _ hf (Nat.mul_pos hD (by omega)) e hde
    (by linarith) c2

theorem upr1052_L3_sound (P m N D : ℕ) (hL : upr1052_L3 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (c d e : ℕ) (hmc : m ≤ c) (hcd : c < d) (hde : d < e)
    (c1 : Nat.Coprime c P) (c2 : Nat.Coprime d (P * c)) (c3 : Nat.Coprime e (P * c * d))
    (h : (1 + c) * ((1 + d) * (1 + e)) * D = N * c * (d * e)) : False := by
  have hQ : 0 < d * e := Nat.mul_pos (by omega) (by omega)
  have hPQ : (1 + d) * (1 + e) * c ^ 2 ≤ (1 + c) ^ 2 * (d * e) :=
    upr1052_pm c _ _ _ _ 1 1 (upr1052_one c d hcd.le) (upr1052_one c e (by omega))
  have hb : N * c ^ 3 ≤ (c + 1) ^ 3 * D := upr1052_key 2 c N D _ _ hQ h hPQ
  have hs := upr1052_strict c N D _ _ hD (by nlinarith) h
  have hf := upr1052_lev_sound 3 upr1052_L2 P m N D hL hm c hmc hb c1 hs
  exact upr1052_L2_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) d e hcd hde
    c2 c3 (by linarith)

theorem upr1052_L4_sound (P m N D : ℕ) (hL : upr1052_L4 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (b c d e : ℕ) (hmb : m ≤ b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (c1 : Nat.Coprime b P) (c2 : Nat.Coprime c (P * b))
    (c3 : Nat.Coprime d (P * b * c)) (c4 : Nat.Coprime e (P * b * c * d))
    (h : (1 + b) * ((1 + c) * (1 + d) * (1 + e)) * D = N * b * (c * d * e)) : False := by
  have hQ : 0 < c * d * e := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hPQ : (1 + c) * (1 + d) * (1 + e) * b ^ 3 ≤ (1 + b) ^ 3 * (c * d * e) :=
    upr1052_pm b _ _ _ _ 2 1
      (upr1052_pm b _ _ _ _ 1 1 (upr1052_one b c hbc.le) (upr1052_one b d (by omega)))
      (upr1052_one b e (by omega))
  have hb : N * b ^ 4 ≤ (b + 1) ^ 4 * D := upr1052_key 3 b N D _ _ hQ h hPQ
  have hlt : c * d * e < (1 + c) * (1 + d) * (1 + e) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
  have hs := upr1052_strict b N D _ _ hD hlt h
  have hf := upr1052_lev_sound 4 upr1052_L3 P m N D hL hm b hmb hb c1 hs
  exact upr1052_L3_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) c d e hbc hcd hde
    c2 c3 c4 (by linarith)

theorem upr1052_L5_sound (P m N D : ℕ) (hL : upr1052_L5 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (b c d e f : ℕ) (hmb : m ≤ b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (c1 : Nat.Coprime b P) (c2 : Nat.Coprime c (P * b))
    (c3 : Nat.Coprime d (P * b * c)) (c4 : Nat.Coprime e (P * b * c * d))
    (c5 : Nat.Coprime f (P * b * c * d * e))
    (h : (1 + b) * ((1 + c) * (1 + d) * (1 + e) * (1 + f)) * D = N * b * (c * d * e * f)) :
    False := by
  have hQ : 0 < c * d * e * f :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + c) * (1 + d) * (1 + e) * (1 + f) * b ^ 4 ≤ (1 + b) ^ 4 * (c * d * e * f) :=
    upr1052_pm b _ _ _ _ 3 1
      (upr1052_pm b _ _ _ _ 2 1
        (upr1052_pm b _ _ _ _ 1 1 (upr1052_one b c hbc.le) (upr1052_one b d (by omega)))
        (upr1052_one b e (by omega)))
      (upr1052_one b f (by omega))
  have hb : N * b ^ 5 ≤ (b + 1) ^ 5 * D := upr1052_key 4 b N D _ _ hQ h hPQ
  have hlt : c * d * e * f < (1 + c) * (1 + d) * (1 + e) * (1 + f) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega))
      (by omega)
  have hs := upr1052_strict b N D _ _ hD hlt h
  have hf := upr1052_lev_sound 5 upr1052_L4 P m N D hL hm b hmb hb c1 hs
  exact upr1052_L4_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) c d e f hbc hcd hde hef
    c2 c3 c4 c5 (by linarith)

theorem upr1052_L6_sound (P m N D : ℕ) (hL : upr1052_L6 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a b c d e f : ℕ) (hma : m ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hef : e < f) (c1 : Nat.Coprime a P)
    (c2 : Nat.Coprime b (P * a)) (c3 : Nat.Coprime c (P * a * b))
    (c4 : Nat.Coprime d (P * a * b * c)) (c5 : Nat.Coprime e (P * a * b * c * d))
    (c6 : Nat.Coprime f (P * a * b * c * d * e))
    (h : (1 + a) * ((1 + b) * (1 + c) * (1 + d) * (1 + e) * (1 + f)) * D
      = N * a * (b * c * d * e * f)) : False := by
  have hQ : 0 < b * c * d * e * f :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)) (by omega)
  have hPQ : (1 + b) * (1 + c) * (1 + d) * (1 + e) * (1 + f) * a ^ 5
      ≤ (1 + a) ^ 5 * (b * c * d * e * f) :=
    upr1052_pm a _ _ _ _ 4 1
      (upr1052_pm a _ _ _ _ 3 1
        (upr1052_pm a _ _ _ _ 2 1
          (upr1052_pm a _ _ _ _ 1 1 (upr1052_one a b hab.le) (upr1052_one a c (by omega)))
          (upr1052_one a d (by omega)))
        (upr1052_one a e (by omega)))
      (upr1052_one a f (by omega))
  have hb : N * a ^ 6 ≤ (a + 1) ^ 6 * D := upr1052_key 5 a N D _ _ hQ h hPQ
  have hlt : b * c * d * e * f < (1 + b) * (1 + c) * (1 + d) * (1 + e) * (1 + f) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega)
      (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upr1052_strict a N D _ _ hD hlt h
  have hf := upr1052_lev_sound 6 upr1052_L5 P m N D hL hm a hma hb c1 hs
  exact upr1052_L5_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) b c d e f hab hbc hcd
    hde hef c2 c3 c4 c5 c6 (by linarith)

theorem upr1052_sorted (a b c d e f : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hef : e < f)
    (cab : Nat.Coprime b a) (cac : Nat.Coprime c a) (cad : Nat.Coprime d a)
    (cae : Nat.Coprime e a) (caf : Nat.Coprime f a) (cbc : Nat.Coprime c b)
    (cbd : Nat.Coprime d b) (cbe : Nat.Coprime e b) (cbf : Nat.Coprime f b)
    (ccd : Nat.Coprime d c) (cce : Nat.Coprime e c) (ccf : Nat.Coprime f c)
    (cde : Nat.Coprime e d) (cdf : Nat.Coprime f d) (cef : Nat.Coprime f e)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) * (1 + e) * (1 + f)
      = 2 * (a * b * c * d * e * f)) : False :=
  upr1052_L6_sound 1 2 2 1 upr1052_L6_true (by omega) (by omega) a b c d e f ha hab hbc hcd
    hde hef (Nat.coprime_one_right a) ((Nat.coprime_one_right b).mul_right cab)
    (((Nat.coprime_one_right c).mul_right cac).mul_right cbc)
    ((((Nat.coprime_one_right d).mul_right cad).mul_right cbd).mul_right ccd)
    (((((Nat.coprime_one_right e).mul_right cae).mul_right cbe).mul_right cce).mul_right cde)
    ((((((Nat.coprime_one_right f).mul_right caf).mul_right cbf).mul_right ccf).mul_right
      cdf).mul_right cef)
    (by linarith)

theorem upr1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upr1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upr1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upr1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upr1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upr1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upr1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upr1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upr1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upr1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upr1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upr1052_pf_prod n T hT
  · intro d hd
    exact upr1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upr1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upr1052_sum_eq_prod n h.2, upr1052_sum_all n h.2, h.1]
  ring

theorem upr1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upr1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upr1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

theorem upr1052_six : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 6 := by
  intro n hn hc
  have hf := upr1052_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upr1052_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upr1052_part_ge n q hq
    omega
  have hS : (n.primeFactors.image (fun p => p ^ n.factorization p)).card = 6 := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have hge : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upr1052_part_ge n p hp
  have hcop : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      ∀ y ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upr1052_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  have h1 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), (1 + x) = 2 * n := by
    rw [Finset.prod_image hinj]; exact hf
  have h2 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
    rw [Finset.prod_image hinj]; exact hnp
  set S := n.primeFactors.image (fun p => p ^ n.factorization p) with hSdef
  have hprod : ∀ F : ℕ → ℕ, ∏ x ∈ S, F x = ∏ i : Fin 6, F (S.orderEmbOfFin hS i) := by
    intro F
    calc ∏ x ∈ S, F x = ∏ x ∈ Finset.univ.image (S.orderEmbOfFin hS), F x := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∏ i : Fin 6, F (S.orderEmbOfFin hS i) :=
          Finset.prod_image (fun i _ j _ hij => (S.orderEmbOfFin hS).injective hij)
  rw [hprod, Fin.prod_univ_six] at h1 h2
  have hm : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  have hlt : ∀ i j : Fin 6, i < j → S.orderEmbOfFin hS i < S.orderEmbOfFin hS j :=
    fun i j hij => (S.orderEmbOfFin hS).strictMono hij
  have hcp : ∀ i j : Fin 6, i < j →
      Nat.Coprime (S.orderEmbOfFin hS j) (S.orderEmbOfFin hS i) :=
    fun i j hij => hcop _ (hm j) _ (hm i) (hlt i j hij).ne'
  exact upr1052_sorted _ _ _ _ _ _ (hge _ (hm 0)) (hlt 0 1 (by decide)) (hlt 1 2 (by decide))
    (hlt 2 3 (by decide)) (hlt 3 4 (by decide)) (hlt 4 5 (by decide))
    (hcp 0 1 (by decide)) (hcp 0 2 (by decide)) (hcp 0 3 (by decide)) (hcp 0 4 (by decide))
    (hcp 0 5 (by decide)) (hcp 1 2 (by decide)) (hcp 1 3 (by decide)) (hcp 1 4 (by decide))
    (hcp 1 5 (by decide)) (hcp 2 3 (by decide)) (hcp 2 4 (by decide)) (hcp 2 5 (by decide))
    (hcp 3 4 (by decide)) (hcp 3 5 (by decide)) (hcp 4 5 (by decide))
    (by rw [h1, h2])

theorem upq1052_five_or_six (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ≤ n.primeFactors.card) (h6 : n.primeFactors.card ≤ 6) : n = 87360 := by
  rcases (show n.primeFactors.card = 5 ∨ n.primeFactors.card = 6 by omega) with hc | hc
  · exact upq1052_five n hn hc
  · exact absurd hc (upr1052_six n hn)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.Helpers.upq1052_five_or_six
-- Re-run after the statement or reduction merged upstream.
