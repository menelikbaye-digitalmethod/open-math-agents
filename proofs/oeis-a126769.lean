import OMAStatements.S_oeis_a126769

/-!
# Xordan's conjecture on prime sums of squares and fourth powers

Replacing four ones by a two increases the fourth-power sum by twelve.
We find the required prime in the same residue class modulo twelve by
elementary products along arithmetic progressions and four finite chains of primes.
The bounds on progression products use the elementary method of Erdős and Moree
(P. Moree, Comput. Math. Appl. 26 (1993), 35–43).
-/

namespace A126769

open Finset

/-- Product of the first n terms in the progression starting at a with difference 12. -/
def progressionProduct (a n : ℕ) : ℕ := ∏ j ∈ range n, (12 * j + a)

/-- Part of n! coprime to 12. -/
def factorialPart (n : ℕ) : ℕ := ordCompl[3] (ordCompl[2] n.factorial)

/-- Quotient of the progression product by the part of the factorial coprime to 12. -/
def normalizedProduct (a n : ℕ) : ℕ := progressionProduct a n / factorialPart n

theorem progressionProduct_pos {a n : ℕ} (ha : 0 < a) : 0 < progressionProduct a n :=
  Finset.prod_pos fun _ _ => by omega

theorem factorialPart_pos (n : ℕ) : 0 < factorialPart n :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 n.factorial_ne_zero).ne'

theorem factorial_eq_parts (n : ℕ) :
    2 ^ (n.factorial.factorization 2) * 3 ^ (n.factorial.factorization 3) * factorialPart n = n.factorial := by
  have h : (ordCompl[2] n.factorial).factorization 3 = n.factorial.factorization 3 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : 3 ≠ 2)]
  rw [← h, mul_assoc, factorialPart, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

/-- In a block of `n` consecutive progression terms, each invertible modulus divides
    either floor(n / d) or floor(n / d) + 1 terms. -/
theorem count_dvd_bounds {a n d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 12 d) :
    let count := ((range n).filter fun j => d ∣ 12 * j + a).card
    n / d ≤ count ∧ count ≤ n / d + 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.unitOfCoprime 12 hc
  let z : ZMod d := (↑u⁻¹ : ZMod d) * -(a : ZMod d)
  have eqv (j : ℕ) : d ∣ 12 * j + a ↔ j ≡ z.val [MOD d] := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      Nat.cast_add, Nat.cast_mul, add_eq_zero_iff_eq_neg]
    change (u : ZMod d) * j = -(a : ZMod d) ↔ (j : ZMod d) = z
    exact (Units.eq_inv_mul_iff_mul_eq u).symm
  have he : (range n).filter (fun j => d ∣ 12 * j + a) =
      (range n).filter (fun j => j ≡ z.val [MOD d]) :=
    Finset.filter_congr fun j _ => eqv j
  dsimp only
  rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  split <;> omega

private theorem progressionProduct_factorization {a n p b : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hb : ∀ j < n, 12 * j + a < p ^ b) :
    (progressionProduct a n).factorization p =
      ∑ i ∈ Ico 1 b, ((range n).filter fun j => p ^ i ∣ 12 * j + a).card := by
  rw [progressionProduct, Nat.factorization_prod_apply (fun j _ => by omega)]
  calc
    ∑ j ∈ range n, (12 * j + a).factorization p =
        ∑ j ∈ range n, ∑ i ∈ Ico 1 b, if p ^ i ∣ 12 * j + a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) (hb j (mem_range.mp hj)),
        Finset.sum_boole]
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id]

private theorem valuation_bounds {a n p m : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : Nat.Coprime 12 p)
    (hn : n ≤ m) (hm : ∀ j < n, 12 * j + a ≤ m) :
    n.factorial.factorization p ≤ (progressionProduct a n).factorization p ∧
    (progressionProduct a n).factorization p ≤ n.factorial.factorization p + Nat.log p m := by
  let b := Nat.log p m + 1
  have hn' : Nat.log p n < b := Nat.lt_add_one_of_le (Nat.log_mono_right hn)
  have hb (j : ℕ) (hj : j < n) : 12 * j + a < p ^ b :=
    (hm j hj).trans_lt (Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _))
  rw [progressionProduct_factorization ha hp hb, Nat.factorization_factorial hp hn']
  have h i := count_dvd_bounds (a := a) (n := n) (d := p ^ i) (pow_pos hp.pos _) (hc.pow_right i)
  constructor
  · exact Finset.sum_le_sum fun i _ => (h i).1
  · calc
      _ ≤ ∑ i ∈ Ico 1 b, (n / p ^ i + 1) := Finset.sum_le_sum fun i _ => (h i).2
      _ = _ := by simp [Finset.sum_add_distrib, b]

private theorem coprime_twelve_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : p ≠ 3) : Nat.Coprime 12 p := by
  have htwo := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  have hthree := (Nat.coprime_primes Nat.prime_three hp).mpr h3.symm
  exact (htwo.mul_left htwo).mul_left hthree

theorem factorialPart_dvd {a n : ℕ} (ha : 0 < a) : factorialPart n ∣ progressionProduct a n := by
  rw [← Nat.factorization_le_iff_dvd (factorialPart_pos n).ne' (progressionProduct_pos ha).ne']
  intro p
  change ((ordCompl[3] (ordCompl[2] n.factorial)).factorization p) ≤ _
  rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl]
  by_cases h3 : p = 3
  · simp [h3]
  rw [Finsupp.erase_ne h3]
  by_cases h2 : p = 2
  · simp [h2]
  rw [Finsupp.erase_ne h2]
  by_cases hp : p.Prime
  · exact (valuation_bounds (m := 12 * n + a) ha hp (coprime_twelve_of_prime hp h2 h3)
      (by omega) (by intros; omega)).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem normalizedProduct_mul_factorialPart {a n : ℕ} (ha : 0 < a) :
    normalizedProduct a n * factorialPart n = progressionProduct a n :=
  Nat.div_mul_cancel (factorialPart_dvd ha)

theorem normalizedProduct_dvd_progressionProduct {a n : ℕ} (ha : 0 < a) : normalizedProduct a n ∣ progressionProduct a n :=
  ⟨factorialPart n, (normalizedProduct_mul_factorialPart ha).symm⟩

theorem normalizedProduct_pos {a n : ℕ} (ha : 0 < a) : 0 < normalizedProduct a n :=
  Nat.div_pos (Nat.le_of_dvd (progressionProduct_pos ha) (factorialPart_dvd ha)) (factorialPart_pos n)

theorem factorization_normalizedProduct_le_log {a n p : ℕ} (ha : 0 < a) (ha12 : a < 12) (hac : a.Coprime 12)
    (hp : p.Prime) : (normalizedProduct a n).factorization p ≤ Nat.log p (12 * n) := by
  by_cases hdiv : p ∣ 12
  · have hno : ¬ p ∣ a := hp.coprime_iff_not_dvd.mp (hac.coprime_dvd_right hdiv).symm
    have hv : (progressionProduct a n).factorization p = 0 := by
      rw [progressionProduct, Nat.factorization_prod_apply (fun j _ => by omega)]
      apply Finset.sum_eq_zero
      intro j _
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact hno ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdiv j)).mpr h)
    rw [normalizedProduct, Nat.factorization_div (factorialPart_dvd ha), Finsupp.tsub_apply, hv]
    simp
  · have hc := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    have h2 : p ≠ 2 := fun he => hdiv (he ▸ (by decide : 2 ∣ 12))
    have h3 : p ≠ 3 := fun he => hdiv (he ▸ (by decide : 3 ∣ 12))
    have h := (valuation_bounds (n := n) (m := 12 * n) ha hp hc (by omega) (by intros; omega)).2
    rw [normalizedProduct, Nat.factorization_div (factorialPart_dvd ha), Finsupp.tsub_apply, factorialPart,
      Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_ne h3, Finsupp.erase_ne h2]
    omega

theorem factor_witness {a n p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ normalizedProduct a n) :
    ∃ j < n, p ∣ 12 * j + a := by
  have h : p ∣ progressionProduct a n := hd.trans (normalizedProduct_dvd_progressionProduct ha)
  obtain ⟨j, hj, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact ⟨j, Finset.mem_range.mp hj, hdiv⟩

theorem prime_dvd_normalizedProduct {a x p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hpx : p ≤ x) (har : p % 12 = a) (hlo : x / 12 + 1 < p) : p ∣ normalizedProduct a (x / 12 + 1) := by
  let n := x / 12 + 1
  have hdiv : p ∣ progressionProduct a n := by
    apply (hp.prime.dvd_finsetProd_iff _).mpr
    refine ⟨p / 12, Finset.mem_range.mpr (by dsimp [n]; omega), ?_⟩
    have he : 12 * (p / 12) + a = p := by omega
    rw [he]
  rw [← normalizedProduct_mul_factorialPart ha] at hdiv
  apply (hp.dvd_mul.mp hdiv).resolve_right
  intro hs
  have hf : p ∣ n.factorial :=
    hs.trans ((Nat.ordCompl_dvd _ 3).trans (Nat.ordCompl_dvd _ 2))
  exact (Nat.not_le_of_gt hlo) (hp.dvd_factorial.mp hf)

/-! Uniform exponential bounds for a normalized product in an arithmetic progression. -/

private theorem progressionProduct_succ (a n : ℕ) :
    progressionProduct a (n + 1) = progressionProduct a n * (12 * n + a) := by
  simp [progressionProduct, Finset.prod_range_succ]

private theorem progressionProduct_upper {a : ℕ} (ha : a ≤ 12) (n : ℕ) :
    progressionProduct a n ≤ 12 ^ n * n.factorial := by
  calc
    progressionProduct a n ≤ ∏ j ∈ Finset.range n, (12 * (j + 1)) := Finset.prod_le_prod' fun j _ => by omega
    _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial]

private theorem progressionProduct_lower {a : ℕ} (ha : 0 < a) (k : ℕ) :
    11 ^ k * (k + 10).factorial ≤ progressionProduct a (k + 10) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_eq_prod_range_add_one]
    exact Finset.prod_le_prod' fun j _ => by omega
  | succ k ih =>
    rw [show k + 1 + 10 = (k + 10) + 1 by omega, progressionProduct_succ, Nat.factorial_succ, pow_succ]
    calc
      _ = (11 ^ k * (k + 10).factorial) * (11 * ((k + 10) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

/-- The square of the normalized product is at most 1728 to the length. -/
theorem normalizedProduct_sq_le {a n : ℕ} (ha : a ≤ 12) : normalizedProduct a n ^ 2 ≤ 1728 ^ n := by
  let e := n.factorial.factorization 2
  let f := n.factorial.factorization 3
  have he : e ≤ n := by simpa [e] using Nat.factorization_factorial_le_div_pred Nat.prime_two n
  have hf : f ≤ n / 2 := by simpa [f] using Nat.factorization_factorial_le_div_pred Nat.prime_three n
  have hT : normalizedProduct a n ≤ 12 ^ n * (2 ^ e * 3 ^ f) := by
    apply Nat.div_le_of_le_mul
    calc
      progressionProduct a n ≤ 12 ^ n * n.factorial := progressionProduct_upper ha n
      _ = 12 ^ n * (2 ^ e * 3 ^ f * factorialPart n) := by rw [factorial_eq_parts]
      _ = _ := by ac_rfl
  calc
    (normalizedProduct a n) ^ 2 ≤ (12 ^ n * (2 ^ e * 3 ^ f)) ^ 2 := Nat.pow_le_pow_left hT 2
    _ = (12 ^ 2) ^ n * (2 ^ (e * 2) * 3 ^ (f * 2)) := by simp only [mul_pow, ← pow_mul]; ac_rfl
    _ ≤ (12 ^ 2) ^ n * (2 ^ (2 * n) * 3 ^ n) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega : e * 2 ≤ 2 * n))
        (Nat.pow_le_pow_right (by decide) (by omega : f * 2 ≤ n)))
    _ = 1728 ^ n := by rw [pow_mul, ← mul_pow, ← mul_pow]; rfl

/-- The multiples of p in n! contribute ⌊n / p⌋ factors of p, plus the factors in ⌊n / p⌋!. -/
private theorem factorial_val_step (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n / p).factorial.factorization p + n / p ≤ n.factorial.factorization p := by
  rw [← Nat.factorization_factorial_mul hp]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p

/-- Three elementary estimates give more than fourteen binary digits per three terms:
eleven to the seventh exceeds two to the twenty-fourth, three squared exceeds eight,
and even multiples contribute at least ⌊n / 2⌋ + ⌊n / 4⌋ powers of two. -/
theorem pow_le_normalizedProduct {a n : ℕ} (ha : 0 < a) (hn : 10000 ≤ n) : 2 ^ ((14 * n) / 3) ≤ normalizedProduct a n := by
  let u := (n-10) / 7
  let v := n / 6
  have htwo := factorial_val_step n Nat.prime_two
  have hfour := factorial_val_step (n / 2) Nat.prime_two
  have hthree := factorial_val_step n Nat.prime_three
  have h11 := Nat.pow_le_pow_left (by decide : 2 ^ 24 ≤ 11 ^ 7) u
  have h3 := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) v
  simp only [← pow_mul] at h11 h3
  apply (Nat.le_div_iff_mul_le (factorialPart_pos n)).2
  calc
    2 ^ ((14 * n) / 3) * factorialPart n ≤
        (2 ^ (24 * u) * (2 ^ (n.factorial.factorization 2) * 2 ^ (3 * v))) * factorialPart n := by
      simp only [← pow_add]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      dsimp [u, v]
      omega
    _ ≤ (11 ^ (7 * u) * (2 ^ (n.factorial.factorization 2) * 3 ^ (2 * v))) * factorialPart n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h11 (Nat.mul_le_mul_left _ h3))
    _ ≤ (11 ^ (n-10) * (2 ^ (n.factorial.factorization 2) * 3 ^ (n.factorial.factorization 3))) *
        factorialPart n := by gcongr <;> omega
    _ = 11 ^ (n-10) * n.factorial := by rw [Nat.mul_assoc, factorial_eq_parts]
    _ ≤ progressionProduct a n := by
      convert progressionProduct_lower ha (n-10) using 1 <;> rw [Nat.sub_add_cancel (by omega : 10 ≤ n)]

/-- Primes up to x in the residue class a modulo twelve. -/
def classPrimes (a x : ℕ) := (Nat.primesLE x).filter (fun p => p % 12 = a)

def classProduct (a x : ℕ) := ∏ p ∈ classPrimes a x, p

@[simp] theorem mem_classPrimes {p a x : ℕ} :
    p ∈ classPrimes a x ↔ p.Prime ∧ p ≤ x ∧ p % 12 = a := by
  simp [classPrimes, Nat.mem_primesLE, and_assoc, and_left_comm]

theorem classProduct_pos (a x : ℕ) : 0 < classProduct a x :=
  prod_pos (fun _ hp => (mem_classPrimes.mp hp).1.pos)

/-- Cover the primes in (⌊x / 12⌋+1,x] by one normalized progression product. -/
theorem classProduct_upper {a : ℕ} (ha : 0 < a) (hlt : a < 12) (x : ℕ) :
    classProduct a x ^ 20 ≤ 2 ^ (11 * x + 4000) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 132
    · have h0 : classProduct a x ≤ primorial x := by
        rw [classProduct, primorial_eq_prod_primesLE]
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (by simp)
        intro p hp _
        exact (Nat.prime_of_mem_primesLE hp).one_le
      calc
        classProduct a x ^ 20 ≤ (4 ^ x) ^ 20 := Nat.pow_le_pow_left (h0.trans (primorial_le_four_pow x)) _
        _ = 2 ^ (40 * x) := by rw [show (4:ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 1; omega
        _ ≤ 2 ^ (11 * x + 4000) := Nat.pow_le_pow_right (by decide) (by omega)
    · let n := x / 12 + 1
      have hn : n < x := by dsimp [n]; omega
      have hsub : classPrimes a n ⊆ classPrimes a x := by
        intro p hp
        obtain ⟨pp, pn, pa⟩ := mem_classPrimes.mp hp
        exact mem_classPrimes.mpr ⟨pp, pn.trans hn.le, pa⟩
      have hdiv : (∏ p ∈ classPrimes a x \ classPrimes a n, p) ∣ normalizedProduct a n := by
        apply dvd_trans (Finset.prod_dvd_prod_of_subset _ (normalizedProduct a n).primeFactors id ?_)
          (Nat.prod_primeFactors_dvd _)
        intro p hp
        obtain ⟨hx', hn'⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨pp, px, pa⟩ := mem_classPrimes.mp hx'
        have pn : n < p := by
          by_contra! hle
          exact hn' (mem_classPrimes.mpr ⟨pp, hle, pa⟩)
        exact Nat.mem_primeFactors.mpr ⟨pp, prime_dvd_normalizedProduct ha pp px pa pn, (normalizedProduct_pos ha).ne'⟩
      have hprod : classProduct a x ≤ normalizedProduct a n * classProduct a n := by
        unfold classProduct
        rw [← Finset.prod_sdiff hsub]
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (normalizedProduct_pos ha) hdiv)
      have size : normalizedProduct a n ^ 2 ≤ 2 ^ (11 * n) := calc
        normalizedProduct a n ^ 2 ≤ 1728 ^ n := normalizedProduct_sq_le hlt.le
        _ ≤ (2 ^ 11) ^ n := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (11 * n) := (pow_mul _ _ _).symm
      calc
        classProduct a x ^ 20 ≤ (normalizedProduct a n * classProduct a n) ^ 20 := Nat.pow_le_pow_left hprod _
        _ = (normalizedProduct a n ^ 2) ^ 10 * classProduct a n ^ 20 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 ^ (11 * n)) ^ 10 * 2 ^ (11 * n + 4000) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left size _) (ih n hn)
        _ = 2 ^ (121 * n + 4000) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg (fun e : ℕ => 2 ^ e) (by omega)
        _ ≤ 2 ^ (11 * x + 4000) := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)

private lemma linear_le_exp {k : ℕ} (hk : 16 ≤ k) : 256 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- The prime powers with base at most √(12n) together contribute at most 2 ^ (n / 8). -/
theorem smallPrimeContribution {n : ℕ} (hn : 2 ^ 21 ≤ n) :
    (12 * n) ^ ((12 * n).sqrt) ≤ 2 ^ (n / 8) := by
  let s := (12 * n).sqrt
  let j := s / 256
  have hs : s * s ≤ 12 * n := Nat.sqrt_le _
  have hs' : 12 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hbig : 4096 ≤ s := by
    by_contra! h
    have := Nat.mul_le_mul (show s + 1 ≤ 4096 by omega) (show s + 1 ≤ 4096 by omega)
    norm_num at hn
    omega
  have hj : 16 ≤ j := by dsimp [j]; omega
  have hbase : s + 1 ≤ 2 ^ j := by
    have := linear_le_exp hj
    dsimp [j] at *
    omega
  have h256 : j * 256 ≤ s := Nat.div_mul_le_self _ _
  have he : j * 2 * s ≤ n / 8 := by
    have ht := (Nat.mul_le_mul_right s h256).trans hs
    have : 128 * (j * 2 * s) ≤ 12 * n := by nlinarith only [ht]
    omega
  change (12 * n) ^ s ≤ _
  calc
    (12 * n) ^ s ≤ ((s + 1) ^ 2) ^ s := by
      apply Nat.pow_le_pow_left
      simpa only [pow_two] using hs'.le
    _ ≤ ((2 ^ j) ^ 2) ^ s := by gcongr
    _ = 2 ^ (j * 2 * s) := by rw [pow_mul, pow_mul]
    _ ≤ 2 ^ (n / 8) := Nat.pow_le_pow_right (by decide) he

private lemma pos_of_coprime {a : ℕ} (h : a.Coprime 12) : 0 < a := by
  by_contra! ha
  simp [show a = 0 by omega] at h

/-- The four products bounding the large prime factors, grouped by cofactor residue. -/
private def largeBound (a n q : ℕ) : ℕ :=
  classProduct a q * classProduct ((a * 5) % 12) (12 * n / 5) *
  classProduct ((a * 7) % 12) (12 * n / 7) * classProduct ((a * 11) % 12) (12 * n / 11)

/-- Every unit modulo twelve is its own inverse. -/
private lemma residue_table : ∀ u v : Fin 12, let a := (u.val * v.val) % 12
    a.Coprime 12 →
     (u.val = a ∧ v.val = 1) ∨ (u.val = (a * 5) % 12 ∧ v.val = 5) ∨
     (u.val = (a * 7) % 12 ∧ v.val = 7) ∨ (u.val = (a * 11) % 12 ∧ v.val = 11) := by
  decide +kernel

private lemma classify {q p j : ℕ} (hca : (q % 12).Coprime 12) (hp : p.Prime)
    (hj : j < q / 3) (hj' : p ∣ 12 * j + q % 12)
    (hno : ¬ ∃ r : ℕ, r.Prime ∧ q < r ∧ r < 4 * q ∧ r % 12 = q % 12) :
    p ∣ largeBound (q % 12) (q / 3) q := by
  let a := q % 12
  let n := q / 3
  have ha : 0 < a := pos_of_coprime hca
  have hjmax : 12 * j + a < 12 * n := by dsimp [a,n]; omega
  obtain ⟨k,hk⟩ := hj'
  change 12 * j + a = p * k at hk
  have hmod : p % 12 * (k % 12) % 12 = a := by
    rw [← Nat.mul_mod, ← hk]
    dsimp [a]
    omega
  have h := residue_table ⟨p % 12, Nat.mod_lt _ (by decide)⟩ ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [hmod] at h
  have member {c x : ℕ} (hle : p ≤ x) (heq : p % 12 = c) : p ∣ classProduct c x :=
    Finset.dvd_prod_of_mem (fun i : ℕ => i) (mem_classPrimes.mpr ⟨hp,hle,heq⟩)
  have by_cofactor {c : ℕ} (hc : 0 < c) (hc' : k % 12 = c) : p ≤ 12 * n / c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    have hk' : c ≤ k := by rw [← hc']; exact Nat.mod_le _ _
    exact (Nat.mul_le_mul_left p hk').trans (hk ▸ hjmax.le)
  rcases h hca with ⟨h1,-⟩|⟨h5,hk5⟩|⟨h7,hk7⟩|⟨h11,hk11⟩
  · have hp' : p ≤ 12 * j + a := Nat.le_of_dvd (by omega) ⟨k,hk⟩
    have hpq : p ≤ q := by
      by_contra! hgt
      apply hno
      refine ⟨p,hp,hgt,?_,h1⟩
      dsimp [n] at hjmax
      omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (member hpq h1) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk5) h5) _) _) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk7) h7) _) _
  · exact dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk11) h11) _

/-- The complete factor bound when the target residue is missing in (q,4q).
The four classes are indexed by the residues of the cofactor of a prime. -/
theorem decompose {q W : ℕ} (hca : (q % 12).Coprime 12) (hq : 3 ≤ q) (hW : 0 < W)
    (hval : ∀ p : ℕ, p.Prime → W.factorization p ≤ Nat.log p (12 * (q / 3)))
    (hfactor : ∀ p : ℕ, p.Prime → p ∣ W → ∃ j < q / 3, p ∣ 12 * j + q % 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12) :
    let n := q / 3
    let a := q % 12
    W ≤ (12 * n) ^ (12 * n).sqrt * (classProduct a q * classProduct ((a * 5) % 12) (12 * n / 5) *
      classProduct ((a * 7) % 12) (12 * n / 7) * classProduct ((a * 11) % 12) (12 * n / 11)) := by
  let X := 12 * (q / 3)
  let s := X.sqrt
  let small := W.primeFactors.filter (fun p => p ≤ s)
  let large := W.primeFactors.filter (fun p => ¬p ≤ s)
  let B := largeBound (q % 12) (q / 3) q
  have hX : 0 < X := by dsimp [X]; omega
  have hB : 0 < B := by
    dsimp [B,largeBound]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (classProduct_pos _ _)
      (classProduct_pos _ _)) (classProduct_pos _ _)) (classProduct_pos _ _)
  have hS : (∏ p ∈ small, p ^ W.factorization p) ≤ X ^ s := by
    have hsub : small ⊆ Icc 1 s := by
      intro p h
      rcases mem_filter.mp h with ⟨h,hp⟩
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,hp⟩
    have hcard : small.card ≤ s := by simpa using card_le_card hsub
    calc
      (∏ p ∈ small, p ^ W.factorization p) ≤ ∏ _p ∈ small, X := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p h
        have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
        exact (Nat.pow_le_pow_right hp.pos (hval p hp)).trans (Nat.pow_log_le_self p hX.ne')
      _ ≤ X ^ s := by rw [prod_const]; exact Nat.pow_le_pow_right hX hcard
  have hL : (∏ p ∈ large, p ^ W.factorization p) ≤ B := by
    have hsub : large ⊆ B.primeFactors := by
      intro p h
      obtain ⟨hp,hpd,-⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
      obtain ⟨j,hj,hj'⟩ := hfactor p hp hpd
      exact Nat.mem_primeFactors.mpr ⟨hp,classify hca hp hj hj' hno,hB.ne'⟩
    calc
      (∏ p ∈ large, p ^ W.factorization p) ≤ ∏ p ∈ large, p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p h
        obtain ⟨hpf,hp'⟩ := mem_filter.mp h
        have hp := Nat.prime_of_mem_primeFactors hpf
        have hlt : X < p ^ 2 := by simpa only [pow_two] using Nat.sqrt_lt.mp (not_le.mp hp')
        have hll := Nat.log_lt_of_lt_pow hX.ne' hlt
        have hv : W.factorization p ≤ 1 := (hval p hp).trans (Nat.le_of_lt_succ hll)
        simpa using Nat.pow_le_pow_right hp.pos hv
      _ ≤ B := Nat.le_of_dvd hB ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
          (Nat.prod_primeFactors_dvd B))
  have he := (Nat.prod_primeFactors_pow_factorization hW.ne').trans
    (prod_filter_mul_prod_filter_not W.primeFactors (fun p => p ≤ s)
      (fun p => p ^ W.factorization p)).symm
  exact he.symm ▸ Nat.mul_le_mul hS hL

/-- Without a prime in the required class, the normalized product is too small.
The four class products and the factor from small primes are estimated separately. -/
theorem incompatible_bounds {q n W small A B C D : ℕ}
    (hbig : 10_000_000 ≤ q) (hn : n = q / 3)
    (lo : 2 ^ ((14 * n) / 3) ≤ W) (hi : W ≤ small * (A * B * C * D))
    (hs : small ≤ 2 ^ (n / 8)) (hA : A ^ 20 ≤ 2 ^ (11 * q + 4000))
    (hB : B ^ 20 ≤ 2 ^ (11 * (12 * n / 5) + 4000))
    (hC : C ^ 20 ≤ 2 ^ (11 * (12 * n / 7) + 4000))
    (hD : D ^ 20 ≤ 2 ^ (11 * (12 * n / 11) + 4000)) : False := by
  have h := (Nat.pow_le_pow_left (lo.trans hi) 20).trans <| show
      (small * (A * B * C * D)) ^ 20 ≤
        (2 ^ (n / 8)) ^ 20 * (2 ^ (11 * q + 4000) * 2 ^ (11 * (12 * n / 5) + 4000) *
          2 ^ (11 * (12 * n / 7) + 4000) * 2 ^ (11 * (12 * n / 11) + 4000)) by
    simp only [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) <|
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC) hD
  simp only [← pow_mul, ← pow_add] at h
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-! Finite, kernel-checked same-class prime intervals for OEIS A126769. -/

/-- Each prime in a residue class covers left endpoints back to the preceding prime. -/
private def check (a cap : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => cap ≤ lo
  | lo, p::ps => (p.Prime ∧ p < 4 * lo ∧ p % 12 = a) ∧ check a cap p ps

private theorem of_check {a cap lo q : ℕ} {ps : List ℕ} (h : check a cap lo ps)
    (hl : lo ≤ q) (hu : q < cap) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = a := by
  induction ps generalizing lo with
  | nil => simp [check] at h; omega
  | cons p ps ih =>
    change (_ ∧ _ ∧ _) ∧ _ at h
    by_cases hq : q < p
    · exact ⟨p, h.1.1, hq, by omega, h.1.2.2⟩
    · exact ih h.2 (by omega)

private def primeChain : ℕ → List ℕ
  | 1 => [13, 37, 109, 433, 1693, 6733, 26893, 107509, 430009, 1719901, 6879589, 10000141]
  | 5 => [17, 53, 197, 773, 3089, 12329, 49277, 197033, 788129, 3152489, 10000121]
  | 7 => [19, 67, 223, 883, 3511, 14011, 55987, 223939, 895651, 3582559, 10000303]
  | 11 => [11, 23, 83, 311, 1223, 4871, 19463, 77783, 311123, 1244483, 4977767, 10000019]
  | _ => []

private theorem checked : ∀ a : Fin 12, a.val.Coprime 12 → check a.val 10_000_000 5 (primeChain a.val) := by
  intro a ha
  fin_cases a <;> norm_num [primeChain, check, Nat.Coprime] at *

theorem finite_interval {q : ℕ} (hc : q.Coprime 12) (hlo : 5 ≤ q) (hhi : q < 10_000_000) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12 :=
  of_check (checked ⟨q % 12, Nat.mod_lt _ (by decide)⟩ ((ZMod.coprime_mod_iff_coprime q 12).mpr hc)) hlo hhi

/-- Every reduced residue modulo twelve contains a prime between q and 4q
when the left endpoint q is at least five and belongs to that residue. -/
theorem prime_in_interval {q : ℕ} (hcq : q.Coprime 12) (h5 : 5 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12 := by
  by_cases hsmall : q < 10_000_000
  · exact finite_interval hcq h5 hsmall
  let a := q % 12
  let n := q / 3
  have hc : a.Coprime 12 := (ZMod.coprime_mod_iff_coprime q 12).2 hcq
  have hpos := pos_of_coprime hc
  have hlt : a < 12 := Nat.mod_lt q (by decide)
  have hu {c : ℕ} (hc' : c.Coprime 12) (x : ℕ) :
      classProduct ((a * c) % 12) x ^ 20 ≤ 2 ^ (11 * x + 4000) := by
    exact classProduct_upper (pos_of_coprime ((ZMod.coprime_mod_iff_coprime (a * c) 12).2
      (Nat.coprime_mul_iff_left.mpr ⟨hc, hc'⟩))) (Nat.mod_lt _ (by decide)) x
  by_contra hno
  have hdec := decompose (W := normalizedProduct a n) hc (by omega) (normalizedProduct_pos hpos)
    (fun _ hp => factorization_normalizedProduct_le_log hpos hlt hc hp)
    (fun _ hp hd => factor_witness hpos hp hd) hno
  exact incompatible_bounds (by omega) (show n = q / 3 from rfl)
    (pow_le_normalizedProduct hpos (by dsimp [n]; omega)) hdec
    (smallPrimeContribution (by dsimp [n]; omega))
    (classProduct_upper hpos hlt _) (hu (c := 5) (by decide) _)
    (hu (c := 7) (by decide) _) (hu (c := 11) (by decide) _)

/-- Use (p − q) / 12 twos and fill the rest of the square sum with ones. -/
theorem realize : ∀ q p : ℕ, q < p → p < 4 * q → p % 12 = q % 12 →
    ∃ l : List ℕ, 2 ≤ l.length ∧ (∀ k ∈ l, 1 ≤ k) ∧ (∃ k ∈ l, 1 < k) ∧
      (l.map (fun k => k ^ 2)).sum = q ∧ (l.map (fun k => k ^ 4)).sum = p := by
  intro q p hlo hhi hmod
  let m := (p - q) / 12
  let r := q - 4 * m
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [r, m]; omega
  refine ⟨List.replicate m 2 ++ List.replicate r 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · intro k hk
    simp only [List.mem_append, List.mem_replicate] at hk
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · exact ⟨2, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by decide⟩
  · simp [List.sum_replicate, r, m]
    omega
  · simp [List.sum_replicate, r, m]
    omega

end A126769

theorem OMA.solution : type_of% @OMA.S_oeis_a126769.main := by
  intro q hq h3
  have h5 : 5 ≤ q := by
    rcases hq.eq_two_or_odd' with he | ⟨k, hk⟩ <;> omega
  have hcq : q.Coprime 12 := hq.coprime_iff_not_dvd.mpr fun hd => by
    rcases hq.dvd_mul.mp (show q ∣ 4 * 3 from hd) with h4 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
  obtain ⟨p, hp, hlo, hhi, hmod⟩ := A126769.prime_in_interval hcq h5
  obtain ⟨l, hlen, hpos, htwo, hs, hf⟩ := A126769.realize q p hlo hhi hmod
  exact ⟨l, hlen, hpos, htwo, hs, hf ▸ hp⟩
