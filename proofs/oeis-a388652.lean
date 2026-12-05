import OMAStatements.S_oeis_a388652

namespace PairProof

open OMA.S_oeis_a388652

/-- `x` has the prime exponent `d`. -/
def HasExp (x d : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ x.factorization p = d

/-- `x` has the pair `(p, d)`: the prime `p` divides `x` and `d` is a prime exponent of `x`. -/
def HasPair (x p d : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ HasExp x d

theorem hasExp_pos {x d : ℕ} (h : HasExp x d) (hx : 0 < x) : 1 ≤ d := by
  obtain ⟨p, hp, hd, rfl⟩ := h
  exact hp.factorization_pos_of_dvd hx.ne' hd

theorem two_pow_le {x d : ℕ} (h : HasExp x d) (hx : 0 < x) : 2 ^ d ≤ x := by
  obtain ⟨p, hp, _, rfl⟩ := h
  have h1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have h2 := Nat.le_of_dvd hx h1
  have h3 : 2 ^ x.factorization p ≤ p ^ x.factorization p := Nat.pow_le_pow_left hp.two_le _
  omega

theorem hasPair_of_two_le (x : ℕ) (hx : 2 ≤ x) : ∃ p d, HasPair x p d :=
  ⟨Nat.minFac x, _, Nat.minFac_prime (by omega), Nat.minFac_dvd x,
    Nat.minFac x, Nat.minFac_prime (by omega), Nat.minFac_dvd x, rfl⟩

/-- Exponent of a prime `r` in `A * r^d` when `r` does not divide `A`. -/
theorem fact_iso (A r d : ℕ) (hr : r.Prime) (hA : 0 < A) (hnd : ¬ r ∣ A) :
    (A * r ^ d).factorization r = d := by
  rw [Nat.factorization_mul hA.ne' (pow_ne_zero _ hr.ne_zero), hr.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd hnd]

theorem hasExp_iso (A r d : ℕ) (hr : r.Prime) (hA : 0 < A) (hnd : ¬ r ∣ A) (hd : 1 ≤ d) :
    HasExp (A * r ^ d) d :=
  ⟨r, hr, Dvd.dvd.mul_left (dvd_pow_self r (by omega)) _, fact_iso A r d hr hA hnd⟩

theorem not_dvd_of_lt_prime {r x : ℕ} (hx : 0 < x) (h : x < r) : ¬ r ∣ x :=
  Nat.not_dvd_of_pos_of_lt hx h

theorem pow_ge (p c : ℕ) (hp : 2 ≤ p) : p * 2 ^ c ≤ p ^ (c + 1) := by
  rw [pow_succ, Nat.mul_comm (p ^ c) p]
  exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp c)

/-- If `p`, `q` are distinct primes dividing `y` and `d` is a prime exponent of `y`, then
`q * (p * 2^(d-1)) ≤ y`. -/
theorem L1 {y p q d : ℕ} (hy : 0 < y) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpy : p ∣ y) (hqy : q ∣ y) (hd : HasExp y d) : q * (p * 2 ^ (d - 1)) ≤ y := by
  have hd1 := hasExp_pos hd hy
  obtain ⟨s, hs, _, hsd⟩ := hd
  have hsy : s ^ d ∣ y := by
    rw [← hsd]
    exact Nat.ordProj_dvd y s
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have e0 : c + 1 - 1 = c := by omega
  rw [e0]
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  by_cases h1 : s = p
  · rw [h1] at hsy
    have hcop : Nat.Coprime (p ^ (c + 1)) q := Nat.Coprime.pow_left _ cpq
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd hsy hqy
    have a3 := Nat.le_of_dvd hy hdvd
    have a2 : (p * 2 ^ c) * q ≤ p ^ (c + 1) * q := Nat.mul_le_mul_right q (pow_ge p c hp.two_le)
    rw [Nat.mul_comm]
    exact le_trans a2 a3
  · by_cases h2 : s = q
    · rw [h2] at hsy
      have hcop : Nat.Coprime (q ^ (c + 1)) p := Nat.Coprime.pow_left _ cpq.symm
      have hdvd := hcop.mul_dvd_of_dvd_of_dvd hsy hpy
      have a3 := Nat.le_of_dvd hy hdvd
      have a2 : (q * 2 ^ c) * p ≤ q ^ (c + 1) * p := Nat.mul_le_mul_right p (pow_ge q c hq.two_le)
      have e : q * (p * 2 ^ c) = (q * 2 ^ c) * p := by ring
      rw [e]
      exact le_trans a2 a3
    · have csp : Nat.Coprime s p := (Nat.coprime_primes hs hp).2 h1
      have csq : Nat.Coprime s q := (Nat.coprime_primes hs hq).2 h2
      have hcop : Nat.Coprime (s ^ (c + 1)) (p * q) :=
        Nat.Coprime.pow_left _ (Nat.Coprime.mul_right csp csq)
      have hpqy : p * q ∣ y := cpq.mul_dvd_of_dvd_of_dvd hpy hqy
      have hdvd := hcop.mul_dvd_of_dvd_of_dvd hsy hpqy
      have a3 := Nat.le_of_dvd hy hdvd
      have a1 : 2 ^ c ≤ s ^ (c + 1) :=
        le_trans (Nat.pow_le_pow_left hs.two_le c) (Nat.pow_le_pow_right hs.pos (by omega))
      have a2 : 2 ^ c * (p * q) ≤ s ^ (c + 1) * (p * q) := Nat.mul_le_mul_right _ a1
      have e : q * (p * 2 ^ c) = 2 ^ c * (p * q) := by ring
      rw [e]
      exact le_trans a2 a3

/-- If `p` divides `y` and `d ≠ e` are prime exponents of `y`, then `p * 2^(d+e-1) ≤ y`. -/
theorem L2 {y p d e : ℕ} (hy : 0 < y) (hp : p.Prime) (hpy : p ∣ y)
    (hd : HasExp y d) (he : HasExp y e) (hne : d ≠ e) : p * 2 ^ (d + e - 1) ≤ y := by
  have hd1 := hasExp_pos hd hy
  have he1 := hasExp_pos he hy
  obtain ⟨s, hs, _, hsd⟩ := hd
  obtain ⟨t, ht, _, hte⟩ := he
  have hst : s ≠ t := by
    rintro rfl
    exact hne (by rw [← hsd, ← hte])
  have hsy : s ^ d ∣ y := by
    rw [← hsd]
    exact Nat.ordProj_dvd y s
  have hty : t ^ e ∣ y := by
    rw [← hte]
    exact Nat.ordProj_dvd y t
  have cst : Nat.Coprime s t := (Nat.coprime_primes hs ht).2 hst
  have hcop : Nat.Coprime (s ^ d) (t ^ e) := Nat.Coprime.pow _ _ cst
  have hdvd := hcop.mul_dvd_of_dvd_of_dvd hsy hty
  by_cases h1 : p = s
  · obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    have a3 := Nat.le_of_dvd hy hdvd
    have a1 : s * 2 ^ c ≤ s ^ (c + 1) := pow_ge s c hs.two_le
    have a2 : 2 ^ e ≤ t ^ e := Nat.pow_le_pow_left ht.two_le e
    have a4 : (s * 2 ^ c) * 2 ^ e ≤ s ^ (c + 1) * t ^ e := Nat.mul_le_mul a1 a2
    have e1 : c + 1 + e - 1 = c + e := by omega
    rw [e1, h1, pow_add]
    have e2 : s * (2 ^ c * 2 ^ e) = (s * 2 ^ c) * 2 ^ e := by ring
    rw [e2]
    exact le_trans a4 a3
  · by_cases h2 : p = t
    · obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
      have a3 := Nat.le_of_dvd hy hdvd
      have a1 : t * 2 ^ c ≤ t ^ (c + 1) := pow_ge t c ht.two_le
      have a2 : 2 ^ d ≤ s ^ d := Nat.pow_le_pow_left hs.two_le d
      have a4 : 2 ^ d * (t * 2 ^ c) ≤ s ^ d * t ^ (c + 1) := Nat.mul_le_mul a2 a1
      have e1 : d + (c + 1) - 1 = d + c := by omega
      rw [e1, h2, pow_add]
      have e2 : t * (2 ^ d * 2 ^ c) = 2 ^ d * (t * 2 ^ c) := by ring
      rw [e2]
      exact le_trans a4 a3
    · have cps : Nat.Coprime p s := (Nat.coprime_primes hp hs).2 h1
      have cpt : Nat.Coprime p t := (Nat.coprime_primes hp ht).2 h2
      have hcop2 : Nat.Coprime p (s ^ d * t ^ e) :=
        Nat.Coprime.mul_right (Nat.Coprime.pow_right _ cps) (Nat.Coprime.pow_right _ cpt)
      have hdvd2 := hcop2.mul_dvd_of_dvd_of_dvd hpy hdvd
      have a3 := Nat.le_of_dvd hy hdvd2
      have a1 : 2 ^ d * 2 ^ e ≤ s ^ d * t ^ e :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hs.two_le d) (Nat.pow_le_pow_left ht.two_le e)
      have a2 : p * (2 ^ d * 2 ^ e) ≤ p * (s ^ d * t ^ e) := Nat.mul_le_mul_left p a1
      have a5 : 2 ^ (d + e - 1) ≤ 2 ^ (d + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a6 : p * 2 ^ (d + e - 1) ≤ p * 2 ^ (d + e) := Nat.mul_le_mul_left p a5
      rw [pow_add] at a6
      exact le_trans a6 (le_trans a2 a3)

def Sset (n : ℕ) : Set ℕ :=
  {y : ℕ | 0 < y ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ y) ∧
    1 < Nat.gcd y (a (n - 1)) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a (n - 1) ∧ q ∣ y ∧
      (a (n - 1)).factorization p = y.factorization q}

/-- The two conditions of the definition amount to a common pair. -/
theorem link (x y : ℕ) (hx : 0 < x) :
    (1 < Nat.gcd y x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ y ∧
      x.factorization p = y.factorization q) ↔
    ∃ p d, HasPair x p d ∧ HasPair y p d := by
  constructor
  · rintro ⟨hg, p, q, hp, hq, hpx, hqy, h⟩
    have hr : (Nat.minFac (Nat.gcd y x)).Prime := Nat.minFac_prime (by omega)
    have hrg : Nat.minFac (Nat.gcd y x) ∣ Nat.gcd y x := Nat.minFac_dvd _
    exact ⟨_, _, ⟨hr, dvd_trans hrg (Nat.gcd_dvd_right _ _), p, hp, hpx, rfl⟩,
      ⟨hr, dvd_trans hrg (Nat.gcd_dvd_left _ _), q, hq, hqy, h.symm⟩⟩
  · rintro ⟨r, d, ⟨hr, hrx, p, hp, hpx, h1⟩, ⟨_, hry, q, hq, hqy, h2⟩⟩
    refine ⟨?_, p, q, hp, hq, hpx, hqy, by rw [h1, h2]⟩
    have h3 : r ∣ Nat.gcd y x := Nat.dvd_gcd hry hrx
    have h4 : 0 < Nat.gcd y x := Nat.gcd_pos_of_pos_right y hx
    have := Nat.le_of_dvd h4 h3
    have := hr.two_le
    omega

theorem a_small (n : ℕ) (h : n ≤ 2) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_def (n : ℕ) (h : 3 ≤ n) : a n = sInf (Sset n) := by
  rw [a]
  rw [dif_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem basic : ∀ n, 2 ≤ n → 2 ≤ a n ∧ (3 ≤ n → a n ∈ Sset n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h | h
    · refine ⟨?_, fun h3 => by omega⟩
      rw [a_small n (by omega)]
      exact hn
    · have hprev := (ih (n - 1) (by omega) (by omega)).1
      obtain ⟨p, d, hp, hpx, hd⟩ := hasPair_of_two_le _ hprev
      have hd1 := hasExp_pos hd (by omega)
      obtain ⟨r, hrge, hr⟩ :=
        Nat.exists_infinite_primes ((∑ t ∈ Finset.range n, a t) + a (n - 1) + 1)
      have hple : p ≤ a (n - 1) := Nat.le_of_dvd (by omega) hpx
      have hnd : ¬ r ∣ p := not_dvd_of_lt_prime hp.pos (by omega)
      have hne : (Sset n).Nonempty := by
        refine ⟨p * r ^ d, Nat.mul_pos hp.pos (pow_pos hr.pos _), ?_, ?_⟩
        · intro i _ hi
          have h1 := le_sum n i i.isLt
          have h2 : r ^ 1 ≤ r ^ d := Nat.pow_le_pow_right hr.pos hd1
          rw [pow_one] at h2
          have h3 : 1 * r ^ d ≤ p * r ^ d := Nat.mul_le_mul_right _ hp.pos
          omega
        · exact (link _ _ (by omega)).2 ⟨p, d, ⟨hp, hpx, hd⟩,
            ⟨hp, Dvd.intro _ rfl, hasExp_iso p r d hr hp.pos hnd hd1⟩⟩
      have hmem : a n ∈ Sset n := by
        rw [a_def n h]
        exact Nat.sInf_mem hne
      refine ⟨?_, fun _ => hmem⟩
      have h1 := hmem.1
      have h2 : a 1 ≠ a n := hmem.2.1 ⟨1, by omega⟩ (by norm_num)
      have h3 : a 1 = 1 := a_small 1 (by norm_num)
      omega

theorem a_two_le (n : ℕ) (hn : 2 ≤ n) : 2 ≤ a n := (basic n hn).1

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [a_small n (by omega)]
    exact hn
  · have := a_two_le n h
    omega

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · rw [a_small n (by omega), a_small i (by omega)]
    omega
  · exact ((basic n (by omega)).2 h3).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_common (n : ℕ) (h : 2 ≤ n) : ∃ p d, HasPair (a n) p d ∧ HasPair (a (n + 1)) p d := by
  have h1 := ((basic (n + 1) (by omega)).2 (by omega)).2.2
  have e : n + 1 - 1 = n := by omega
  rw [e] at h1
  exact (link (a n) (a (n + 1)) (a_pos n (by omega))).1 h1

theorem a_min (n y : ℕ) (h : 2 ≤ n) (hy : 0 < y) (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ y)
    (p d : ℕ) (h1 : HasPair (a n) p d) (h2 : HasPair y p d) : a (n + 1) ≤ y := by
  rw [a_def (n + 1) (by omega)]
  apply Nat.sInf_le
  refine ⟨hy, fun i hi => hnew i hi (by have := i.isLt; omega), ?_⟩
  have e : n + 1 - 1 = n := by omega
  rw [e]
  exact (link (a n) y (a_pos n (by omega))).2 ⟨p, d, h1, h2⟩

/-- If a pair occurs in infinitely many terms, every positive integer with that pair occurs. -/
theorem propagate (p d : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) p d)
    (v : ℕ) (hv : 0 < v) (hdv : HasPair v p d) : ∃ n, 0 < n ∧ a n = v := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 2 ≤ n ∧ HasPair (a n) p d}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hd⟩ := hinf (B + 2)
    have := hB (show n ∈ {n | 2 ≤ n ∧ HasPair (a n) p d} from ⟨by omega, hd⟩)
    omega
  have hinj : Set.InjOn (fun n => a (n + 1)) {n | 2 ≤ n ∧ HasPair (a n) p d} := by
    intro i _ j _ hij
    have := a_inj (i + 1) (j + 1) (by omega) (by omega) hij
    omega
  apply hS.image hinj
  apply (Set.finite_Iio v).subset
  rintro y ⟨n, ⟨hn2, hd⟩, rfl⟩
  have h1 := a_min n v hn2 hv (fun i hi _ => hcon i hi) p d hd hdv
  have h2 := hcon (n + 1) (by omega)
  show a (n + 1) < v
  omega

/-- Some pair occurs in infinitely many terms. -/
theorem exists_inf : ∃ p d : ℕ, ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) p d := by
  by_contra hcon
  push Not at hcon
  choose B hB using hcon
  obtain ⟨BB, hBB⟩ : ∃ BB : ℕ → ℕ,
      BB = fun K => ∑ p ∈ Finset.range (K + 1), ∑ d ∈ Finset.range (K + 1), B p d := ⟨_, rfl⟩
  have hBle : ∀ K p d, p ≤ K → d ≤ K → B p d ≤ BB K := by
    intro K p d hpK hdK
    rw [hBB]
    have h1 : B p d ≤ ∑ d ∈ Finset.range (K + 1), B p d :=
      Finset.single_le_sum (f := fun d => B p d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    have h2 : (∑ d ∈ Finset.range (K + 1), B p d)
        ≤ ∑ p ∈ Finset.range (K + 1), ∑ d ∈ Finset.range (K + 1), B p d :=
      Finset.single_le_sum (f := fun p => ∑ d ∈ Finset.range (K + 1), B p d)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    exact le_trans h1 h2
  -- terms with the pair (2, 1) are bounded
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t ∈ Finset.range (B 2 1), a t := ⟨_, rfl⟩
  have hone : ∀ i, HasPair (a i) 2 1 → a i ≤ E := by
    intro i hi
    have hlt : i < B 2 1 := by
      by_contra hc
      exact hB 2 1 i (by omega) hi
    rw [hE]
    exact le_sum (B 2 1) i hlt
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = 2 + BB E := ⟨_, rfl⟩
  -- after Bs, the next term is at most 3 * p * 2^d for a common pair (p, d)
  have hstep : ∀ n, Bs ≤ n → ∃ p d, HasPair (a n) p d ∧ HasPair (a (n + 1)) p d ∧
      a (n + 1) ≤ 2 ^ d * (3 * p) := by
    intro n hn
    obtain ⟨p, d, h1, h2⟩ := a_common n (by omega)
    obtain ⟨hp, hpx, hdx⟩ := h1
    have hdpos := hasExp_pos hdx (a_pos n (by omega))
    refine ⟨p, d, ⟨hp, hpx, hdx⟩, h2, ?_⟩
    obtain ⟨r, hrdef⟩ : ∃ r, r = if p = 2 then 3 else p := ⟨_, rfl⟩
    have hr : r.Prime := by
      rw [hrdef]
      split_ifs
      · exact Nat.prime_three
      · exact hp
    have hr2 : r ≠ 2 := by
      rw [hrdef]
      split_ifs with h
      · norm_num
      · exact h
    have hrle : r ≤ 3 * p := by
      rw [hrdef]
      have := hp.two_le
      split_ifs <;> omega
    have hpr : p ≤ r := by
      rw [hrdef]
      split_ifs <;> omega
    have hpW : p ∣ 2 ^ d * r ^ 1 := by
      by_cases h : p = 2
      · rw [h]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      · have : r = p := by rw [hrdef, if_neg h]
        rw [this, pow_one]
        exact Dvd.intro_left _ rfl
    have h2nd : ¬ r ∣ 2 ^ d := by
      intro hdv
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hdv)
      exact hr2 this
    have hnd2 : ¬ 2 ∣ r ^ 1 := by
      intro hdv
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 (Nat.prime_two.dvd_of_dvd_pow hdv)
      exact hr2 this.symm
    have hW1 : HasExp (2 ^ d * r ^ 1) 1 := hasExp_iso (2 ^ d) r 1 hr (by positivity) h2nd (le_refl _)
    have hWd : HasExp (2 ^ d * r ^ 1) d := by
      have := hasExp_iso (r ^ 1) 2 d Nat.prime_two (pow_pos hr.pos _) hnd2 hdpos
      rw [Nat.mul_comm] at this
      exact this
    have h2W : 2 ∣ 2 ^ d * r ^ 1 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hle : 2 ^ d * r ^ 1 ≤ 2 ^ d * (3 * p) := by
      rw [pow_one]
      exact Nat.mul_le_mul_left _ hrle
    refine le_trans ?_ hle
    apply a_min n _ (by omega) (Nat.mul_pos (by positivity) (pow_pos hr.pos _)) ?_ p d
      ⟨hp, hpx, hdx⟩ ⟨hp, hpW, hWd⟩
    intro i hi _ hai
    have h3 := hone i (by rw [hai]; exact ⟨Nat.prime_two, h2W, hW1⟩)
    rw [hai] at h3
    have h4 : d < 2 ^ d := Nat.lt_two_pow_self
    have h5 : 2 ^ d ≤ 2 ^ d * r ^ 1 := Nat.le_mul_of_pos_right _ (pow_pos hr.pos _)
    have h6 : r ≤ 2 ^ d * r ^ 1 := by
      rw [pow_one]
      exact Nat.le_mul_of_pos_left r (by positivity)
    have hpE : p ≤ E := le_trans hpr (le_trans h6 h3)
    have hdE : d ≤ E := le_of_lt (lt_of_lt_of_le h4 (le_trans h5 h3))
    have h7 := hBle E p d hpE hdE
    exact hB p d n (by omega) ⟨hp, hpx, hdx⟩
  -- all primes and exponents after Bs are bounded
  obtain ⟨K, hK⟩ : ∃ K, K = a Bs + 6 := ⟨_, rfl⟩
  have hbound : ∀ k, (∀ q, q.Prime → q ∣ a (Bs + k) → q ≤ K) ∧
      (∀ e, HasExp (a (Bs + k)) e → e ≤ K) := by
    intro k
    induction k with
    | zero =>
      have hpos : 0 < a Bs := a_pos _ (by omega)
      show (∀ q, q.Prime → q ∣ a Bs → q ≤ K) ∧ (∀ e, HasExp (a Bs) e → e ≤ K)
      refine ⟨fun q _ hq => ?_, fun e he => ?_⟩
      · have := Nat.le_of_dvd hpos hq
        omega
      · have h1 := two_pow_le he hpos
        have h2 : e < 2 ^ e := Nat.lt_two_pow_self
        omega
    | succ k ih =>
      obtain ⟨ihq, ihe⟩ := ih
      obtain ⟨p, d, ⟨hp, hpx, hdx⟩, ⟨_, hpy, hdy⟩, hle⟩ := hstep (Bs + k) (by omega)
      have hy : 0 < a (Bs + k + 1) := a_pos _ (by omega)
      have hdpos := hasExp_pos hdy hy
      have hpK := ihq p hp hpx
      have hdK := ihe d hdx
      obtain ⟨c, hc⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
      have e2 : 2 ^ d * (3 * p) = 6 * (p * 2 ^ c) := by
        rw [hc, pow_succ]
        ring
      refine ⟨fun q hq hqy => ?_, fun e he => ?_⟩
      · by_cases hqp : q = p
        · omega
        · have h1 := L1 hy hp hq (Ne.symm hqp) hpy hqy hdy
          have e3 : d - 1 = c := by omega
          rw [e3] at h1
          have h2 : q * (p * 2 ^ c) ≤ 6 * (p * 2 ^ c) := by omega
          have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hp.pos (by positivity))
          omega
      · by_cases hed : e = d
        · omega
        · by_cases he2 : e ≤ 2
          · omega
          · exfalso
            have h1 := L2 hy hp hpy hdy he (Ne.symm hed)
            have h2 : 2 ^ (c + 3) ≤ 2 ^ (d + e - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h3 : p * 2 ^ (c + 3) ≤ p * 2 ^ (d + e - 1) := Nat.mul_le_mul_left p h2
            have e4 : p * 2 ^ (c + 3) = 8 * (p * 2 ^ c) := by
              rw [pow_add]
              ring
            have h5 : 0 < p * 2 ^ c := Nat.mul_pos hp.pos (by positivity)
            omega
  -- a late term has a pair that no longer occurs
  obtain ⟨k, hk⟩ : ∃ k, k = BB K := ⟨_, rfl⟩
  obtain ⟨p, d, hp, hpx, hdx⟩ := hasPair_of_two_le (a (Bs + k)) (a_two_le _ (by omega))
  have h1 := (hbound k).1 p hp hpx
  have h2 := (hbound k).2 d hdx
  have h3 := hBle K p d h1 h2
  exact hB p d (Bs + k) (by omega) ⟨hp, hpx, hdx⟩

theorem inf_all (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) q e := by
  obtain ⟨p, d, hpd⟩ := exists_inf
  obtain ⟨n0, hn0, hp, hpx0, hd0⟩ := hpd 1
  have hd1 : 1 ≤ d := hasExp_pos hd0 (a_pos n0 (by omega))
  intro N
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (p + q + 1)
  obtain ⟨s, hsge, hs⟩ := Nat.exists_infinite_primes (r + 1)
  obtain ⟨l, hlge, hl⟩ :=
    Nat.exists_infinite_primes (s + (∑ t ∈ Finset.range N, a t) + 1)
  -- the number p * q * s^e * l * r^d has both pairs
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrp : ¬ r ∣ p := not_dvd_of_lt_prime hppos (by omega)
  have hrq : ¬ r ∣ q := not_dvd_of_lt_prime hqpos (by omega)
  have hsp : ¬ s ∣ p := not_dvd_of_lt_prime hppos (by omega)
  have hsq : ¬ s ∣ q := not_dvd_of_lt_prime hqpos (by omega)
  have hrs : ¬ r ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr hs).1 h
    omega
  have hsr : ¬ s ∣ r := not_dvd_of_lt_prime hr.pos (by omega)
  have hrl : ¬ r ∣ l := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr hl).1 h
    omega
  have hsl : ¬ s ∣ l := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hs hl).1 h
    omega
  have hA1 : ¬ r ∣ p * q * s ^ e * l := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact hrp h
        · exact hrq h
      · exact hrs (hr.dvd_of_dvd_pow h)
    · exact hrl h
  have hA2 : ¬ s ∣ p * q * r ^ d * l := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
        · exact hsp h
        · exact hsq h
      · exact hsr (hs.dvd_of_dvd_pow h)
    · exact hsl h
  have hApos1 : 0 < p * q * s ^ e * l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hppos hqpos) (pow_pos hs.pos _)) hl.pos
  have hApos2 : 0 < p * q * r ^ d * l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hppos hqpos) (pow_pos hr.pos _)) hl.pos
  have hEd : HasExp (p * q * s ^ e * l * r ^ d) d := hasExp_iso _ r d hr hApos1 hA1 hd1
  have hEe : HasExp (p * q * s ^ e * l * r ^ d) e := by
    have := hasExp_iso _ s e hs hApos2 hA2 he
    have e1 : p * q * r ^ d * l * s ^ e = p * q * s ^ e * l * r ^ d := by ring
    rw [e1] at this
    exact this
  have hpdv : p ∣ p * q * s ^ e * l * r ^ d := ⟨q * s ^ e * l * r ^ d, by ring⟩
  have hqdv : q ∣ p * q * s ^ e * l * r ^ d := ⟨p * s ^ e * l * r ^ d, by ring⟩
  have hvpos : 0 < p * q * s ^ e * l * r ^ d := Nat.mul_pos hApos1 (pow_pos hr.pos _)
  obtain ⟨n, hn0', hn⟩ := propagate p d hpd _ hvpos ⟨hp, hpdv, hEd⟩
  refine ⟨n, ?_, ?_⟩
  · by_contra hc
    have h1 := le_sum N n (by omega)
    have h2 : l ∣ p * q * s ^ e * l * r ^ d := ⟨p * q * s ^ e * r ^ d, by ring⟩
    have h3 := Nat.le_of_dvd hvpos h2
    omega
  · rw [hn]
    exact ⟨hq, hqdv, hEe⟩

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with h1 | h1
  · exact ⟨1, by norm_num, by rw [a_small 1 (by norm_num)]; exact h1⟩
  · obtain ⟨q, e, hq, hqm, he⟩ := hasPair_of_two_le m (by omega)
    exact propagate q e (inf_all q e hq (hasExp_pos he hm)) m hm ⟨hq, hqm, he⟩

end PairProof

theorem OMA.solution : type_of% @OMA.S_oeis_a388652.main :=
  ⟨PairProof.surj, PairProof.a_inj⟩
