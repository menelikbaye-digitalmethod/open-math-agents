import OMAStatements.S_oeis_a388651

namespace ExpProof

open OMA.S_oeis_a388651

/-- `x` has the prime exponent `d`. -/
def HasExp (x d : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ x.factorization p = d

theorem hasExp_pos {x d : ℕ} (h : HasExp x d) (hx : 0 < x) : 1 ≤ d := by
  obtain ⟨p, hp, hd, rfl⟩ := h
  exact hp.factorization_pos_of_dvd hx.ne' hd

theorem two_pow_le {x d : ℕ} (h : HasExp x d) (hx : 0 < x) : 2 ^ d ≤ x := by
  obtain ⟨p, hp, _, rfl⟩ := h
  have h1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have h2 := Nat.le_of_dvd hx h1
  have h3 : 2 ^ x.factorization p ≤ p ^ x.factorization p := Nat.pow_le_pow_left hp.two_le _
  omega

theorem hasExp_of_two_le (x : ℕ) (hx : 2 ≤ x) : ∃ d, HasExp x d :=
  ⟨_, Nat.minFac x, Nat.minFac_prime (by omega), Nat.minFac_dvd x, rfl⟩

theorem hasExp_prime_pow (r d : ℕ) (hr : r.Prime) (hd : 1 ≤ d) : HasExp (r ^ d) d := by
  refine ⟨r, hr, dvd_pow_self r (by omega), ?_⟩
  rw [hr.factorization_pow]
  simp

theorem fact_two (d r e : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 ^ d * r ^ e).factorization 2 = d := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hr.ne_zero),
    Nat.prime_two.factorization_pow, hr.factorization_pow]
  simp [hr2]

theorem fact_r (d r e : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 ^ d * r ^ e).factorization r = e := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hr.ne_zero),
    Nat.prime_two.factorization_pow, hr.factorization_pow]
  simp [hr2.symm]

theorem hasExp_two (d r e : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hd : 1 ≤ d) :
    HasExp (2 ^ d * r ^ e) d :=
  ⟨2, Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _, fact_two d r e hr hr2⟩

theorem hasExp_r (d r e : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (he : 1 ≤ e) :
    HasExp (2 ^ d * r ^ e) e :=
  ⟨r, hr, Dvd.dvd.mul_left (dvd_pow_self r (by omega)) _, fact_r d r e hr hr2⟩

/-- Two different exponents sit at different primes, so the number is at least `2^(d+e)`. -/
theorem two_exps {y d e : ℕ} (hy : 0 < y) (hd : HasExp y d) (he : HasExp y e) (hne : d ≠ e) :
    2 ^ (d + e) ≤ y := by
  obtain ⟨p, hp, _, rfl⟩ := hd
  obtain ⟨q, hq, _, rfl⟩ := he
  have hpq : p ≠ q := by
    rintro rfl
    exact hne rfl
  have hcop : Nat.Coprime (p ^ y.factorization p) (q ^ y.factorization q) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hdvd : p ^ y.factorization p * q ^ y.factorization q ∣ y :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd y p) (Nat.ordProj_dvd y q)
  have h1 := Nat.le_of_dvd hy hdvd
  have h2 : 2 ^ y.factorization p * 2 ^ y.factorization q
      ≤ p ^ y.factorization p * q ^ y.factorization q :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le _) (Nat.pow_le_pow_left hq.two_le _)
  rw [pow_add]
  omega

def Sset (n : ℕ) : Set ℕ :=
  {y : ℕ | 0 < y ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ y) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a (n - 1) ∧ q ∣ y ∧
      (a (n - 1)).factorization p = y.factorization q}

theorem link (x y : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ y ∧ x.factorization p = y.factorization q) ↔
    ∃ d, HasExp x d ∧ HasExp y d := by
  constructor
  · rintro ⟨p, q, hp, hq, hpx, hqy, h⟩
    exact ⟨_, ⟨p, hp, hpx, rfl⟩, ⟨q, hq, hqy, h.symm⟩⟩
  · rintro ⟨d, ⟨p, hp, hpx, h1⟩, ⟨q, hq, hqy, h2⟩⟩
    exact ⟨p, q, hp, hq, hpx, hqy, by rw [h1, h2]⟩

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
      obtain ⟨d, hd⟩ := hasExp_of_two_le _ hprev
      have hd1 := hasExp_pos hd (by omega)
      obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes ((∑ t ∈ Finset.range n, a t) + 1)
      have hne : (Sset n).Nonempty := by
        refine ⟨r ^ d, pow_pos hr.pos _, ?_, (link _ _).2 ⟨d, hd, hasExp_prime_pow r d hr hd1⟩⟩
        intro i _ hi
        have h1 := le_sum n i i.isLt
        have h2 : r ^ 1 ≤ r ^ d := Nat.pow_le_pow_right hr.pos hd1
        rw [pow_one] at h2
        omega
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

theorem a_common (n : ℕ) (h : 2 ≤ n) : ∃ d, HasExp (a n) d ∧ HasExp (a (n + 1)) d := by
  have := ((basic (n + 1) (by omega)).2 (by omega)).2.2
  rw [link] at this
  simpa using this

theorem a_min (n y : ℕ) (h : 2 ≤ n) (hy : 0 < y) (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ y)
    (d : ℕ) (hd1 : HasExp (a n) d) (hd2 : HasExp y d) : a (n + 1) ≤ y := by
  rw [a_def (n + 1) (by omega)]
  apply Nat.sInf_le
  refine ⟨hy, fun i hi => hnew i hi (by have := i.isLt; omega), ?_⟩
  rw [link]
  exact ⟨d, by simpa using hd1, hd2⟩

/-- If an exponent occurs in infinitely many terms, every positive integer with that exponent
occurs. -/
theorem propagate (d : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ HasExp (a n) d)
    (v : ℕ) (hv : 0 < v) (hdv : HasExp v d) : ∃ n, 0 < n ∧ a n = v := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 2 ≤ n ∧ HasExp (a n) d}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hd⟩ := hinf (B + 2)
    have := hB (show n ∈ {n | 2 ≤ n ∧ HasExp (a n) d} from ⟨by omega, hd⟩)
    omega
  have hinj : Set.InjOn (fun n => a (n + 1)) {n | 2 ≤ n ∧ HasExp (a n) d} := by
    intro i _ j _ hij
    have := a_inj (i + 1) (j + 1) (by omega) (by omega) hij
    omega
  apply hS.image hinj
  apply (Set.finite_Iio v).subset
  rintro y ⟨n, ⟨hn2, hd⟩, rfl⟩
  have h1 := a_min n v hn2 hv (fun i hi _ => hcon i hi) d hd hdv
  have h2 := hcon (n + 1) (by omega)
  show a (n + 1) < v
  omega

/-- Some exponent occurs in infinitely many terms. -/
theorem exists_inf : ∃ d : ℕ, ∀ N, ∃ n, N ≤ n ∧ HasExp (a n) d := by
  by_contra hcon
  push Not at hcon
  choose B hB using hcon
  obtain ⟨Bmax, hBmax⟩ : ∃ Bmax : ℕ → ℕ, Bmax = fun K => ∑ d ∈ Finset.range (K + 1), B d :=
    ⟨_, rfl⟩
  have hBle : ∀ K d, d ≤ K → B d ≤ Bmax K := by
    intro K d hdK
    rw [hBmax]
    exact Finset.single_le_sum (f := fun d => B d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  -- terms with exponent 1 are bounded
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t ∈ Finset.range (B 1), a t := ⟨_, rfl⟩
  have hone : ∀ i, HasExp (a i) 1 → a i ≤ E := by
    intro i hi
    have hlt : i < B 1 := by
      by_contra hc
      exact hB 1 i (by omega) hi
    rw [hE]
    exact le_sum (B 1) i hlt
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = 2 + Bmax E := ⟨_, rfl⟩
  -- after Bs, the next term is at most 3 * 2^d for a common exponent d
  have hstep : ∀ n, Bs ≤ n → ∃ d, HasExp (a n) d ∧ HasExp (a (n + 1)) d ∧
      a (n + 1) ≤ 2 ^ d * 3 ^ 1 := by
    intro n hn
    obtain ⟨d, hd1, hd2⟩ := a_common n (by omega)
    have hdpos := hasExp_pos hd1 (a_pos n (by omega))
    refine ⟨d, hd1, hd2, ?_⟩
    have hW1 : HasExp (2 ^ d * 3 ^ 1) 1 := hasExp_r d 3 1 Nat.prime_three (by norm_num) (le_refl _)
    have hWd : HasExp (2 ^ d * 3 ^ 1) d := hasExp_two d 3 1 Nat.prime_three (by norm_num) hdpos
    apply a_min n _ (by omega) (by positivity) ?_ d hd1 hWd
    intro i hi _ hai
    have h1 := hone i (by rw [hai]; exact hW1)
    rw [hai] at h1
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : 2 ^ d * 1 ≤ 2 ^ d * 3 ^ 1 := Nat.mul_le_mul_left _ (by norm_num)
    have h4 := hBle E d (by omega)
    exact hB d n (by omega) hd1
  -- all exponents after Bs are bounded
  obtain ⟨K, hK⟩ : ∃ K, K = a Bs + 1 := ⟨_, rfl⟩
  have hbound : ∀ k e, HasExp (a (Bs + k)) e → e ≤ K := by
    intro k
    induction k with
    | zero =>
      intro e he
      have h1 := two_pow_le he (a_pos _ (by omega))
      have h2 : e < 2 ^ e := Nat.lt_two_pow_self
      have h3 : Bs + 0 = Bs := rfl
      rw [h3] at h1
      omega
    | succ k ih =>
      intro e he
      obtain ⟨d, hd1, hd2, hle⟩ := hstep (Bs + k) (by omega)
      have hdK := ih d hd1
      by_cases hed : e = d
      · omega
      · by_cases he1 : e ≤ 1
        · omega
        · exfalso
          have hy : 0 < a (Bs + k + 1) := a_pos _ (by omega)
          have h1 := two_exps hy hd2 he (Ne.symm hed)
          have h2 : 2 ^ (d + e) = 2 ^ d * 2 ^ e := pow_add 2 d e
          have h3 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : 2 ^ d * 2 ^ 2 ≤ 2 ^ d * 2 ^ e := Nat.mul_le_mul_left _ h3
          have h5 : 0 < 2 ^ d := by positivity
          have h6 : 2 ^ d * 3 ^ 1 = 2 ^ d * 3 := by norm_num
          have h7 : 2 ^ d * 2 ^ 2 = 2 ^ d * 4 := by norm_num
          omega
  -- a late term has an exponent that no longer occurs
  obtain ⟨k, hk⟩ : ∃ k, k = Bmax K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hasExp_of_two_le (a (Bs + k)) (a_two_le _ (by omega))
  have h1 := hbound k d hd
  have h2 := hBle K d h1
  exact hB d (Bs + k) (by omega) hd

theorem inf_all (e : ℕ) (he : 1 ≤ e) : ∀ N, ∃ n, N ≤ n ∧ HasExp (a n) e := by
  obtain ⟨d, hd⟩ := exists_inf
  have hd1 : 1 ≤ d := by
    obtain ⟨n, hn, h⟩ := hd 1
    exact hasExp_pos h (a_pos n (by omega))
  intro N
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes ((∑ t ∈ Finset.range N, a t) + 3)
  have hr2 : r ≠ 2 := by omega
  obtain ⟨n, hn0, hn⟩ := propagate d hd (2 ^ d * r ^ e)
    (Nat.mul_pos (by positivity) (pow_pos hr.pos _)) (hasExp_two d r e hr hr2 hd1)
  refine ⟨n, ?_, ?_⟩
  · by_contra hc
    have h1 := le_sum N n (by omega)
    have h2 : r ^ 1 ≤ r ^ e := Nat.pow_le_pow_right hr.pos he
    rw [pow_one] at h2
    have h3 : 1 * r ^ e ≤ 2 ^ d * r ^ e := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    omega
  · rw [hn]
    exact hasExp_r d r e hr hr2 he

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with h1 | h1
  · exact ⟨1, by norm_num, by rw [a_small 1 (by norm_num)]; exact h1⟩
  · obtain ⟨e, he⟩ := hasExp_of_two_le m (by omega)
    exact propagate e (inf_all e (hasExp_pos he hm)) m hm he

end ExpProof

theorem OMA.solution : type_of% @OMA.S_oeis_a388651.main :=
  ⟨ExpProof.surj, ExpProof.a_inj⟩
