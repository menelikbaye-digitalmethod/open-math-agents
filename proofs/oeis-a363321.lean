import OMAStatements.S_oeis_a363321

namespace A363321Aux

lemma pow4_le_16 (e : ℕ) : (e + 1) ^ 4 ≤ 16 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    have h : e + 1 + 1 ≤ 2 * (e + 1) := by omega
    have := Nat.pow_le_pow_left h 4
    rw [mul_pow] at this
    calc (e + 1 + 1) ^ 4 ≤ 2 ^ 4 * (e + 1) ^ 4 := this
      _ ≤ 16 * 16 ^ e := by rw [show (2:ℕ) ^ 4 = 16 by norm_num]; exact Nat.mul_le_mul_left _ ih
      _ = 16 ^ (e + 1) := by ring

lemma pow4_le_64 (e : ℕ) : (e + 1) ^ 4 ≤ 64 * 2 ^ e := by
  rcases Nat.lt_or_ge e 6 with h | h
  · interval_cases e <;> norm_num
  · induction e, h using Nat.le_induction with
    | base => norm_num
    | succ e he ih =>
      have h6 : 6 * (e + 1 + 1) ≤ 7 * (e + 1) := by omega
      have := Nat.pow_le_pow_left h6 4
      rw [mul_pow, mul_pow] at this
      have h2 : (e + 1 + 1) ^ 4 ≤ 2 * (e + 1) ^ 4 := by
        norm_num at this
        omega
      calc (e + 1 + 1) ^ 4 ≤ 2 * (e + 1) ^ 4 := h2
        _ ≤ 2 * (64 * 2 ^ e) := Nat.mul_le_mul_left _ ih
        _ = 64 * 2 ^ (e + 1) := by ring

lemma prime_pow4 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1) ^ 4 ≤ (if p < 16 then 64 else 1) * p ^ e := by
  split_ifs with h
  · exact (pow4_le_64 e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le e))
  · rw [one_mul]
    exact (pow4_le_16 e).trans (Nat.pow_le_pow_left (by omega) e)

lemma card_divisors_pow4 {m : ℕ} (hm : m ≠ 0) : m.divisors.card ^ 4 ≤ 64 ^ 16 * m := by
  rw [Nat.card_divisors hm]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  calc ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ 4
      ≤ ∏ p ∈ m.primeFactors, ((if p < 16 then 64 else 1) * p ^ m.factorization p) :=
        Finset.prod_le_prod (fun _ _ => by positivity)
          (fun p hp => prime_pow4 (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ m.primeFactors, (if p < 16 then 64 else 1)) *
          ∏ p ∈ m.primeFactors, p ^ m.factorization p := Finset.prod_mul_distrib
    _ ≤ 64 ^ 16 * ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply Nat.mul_le_mul_right
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply Nat.pow_le_pow_right (by norm_num)
        calc (m.primeFactors.filter (· < 16)).card ≤ (Finset.range 16).card :=
              Finset.card_le_card (fun x hx => by simp at hx ⊢; omega)
          _ = 16 := by simp

lemma prod_primes_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, p ≤ 2 * ∏ p ∈ S, (p - 1) ^ 2 := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (· = 2)]
  have h1 : ∏ p ∈ S.filter (· = 2), p ≤ 2 := by
    calc ∏ p ∈ S.filter (· = 2), p ≤ ∏ p ∈ ({2} : Finset ℕ), p :=
          Finset.prod_le_prod_of_subset_of_one_le (fun x hx => by simp at hx ⊢; exact hx.2)
            (fun _ _ => Nat.zero_le _) (fun i hi _ => by simp at hi; omega)
      _ = 2 := by simp
  have h2 : ∏ p ∈ S.filter (¬ · = 2), p ≤ ∏ p ∈ S, (p - 1) ^ 2 := by
    calc ∏ p ∈ S.filter (¬ · = 2), p ≤ ∏ p ∈ S.filter (¬ · = 2), (p - 1) ^ 2 := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro p hp
          simp only [Finset.mem_filter] at hp
          have h2 := (hS p hp.1).two_le
          have h3 : 3 ≤ p := by omega
          obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
          simp only [show q + 3 - 1 = q + 2 by omega]
          nlinarith
      _ ≤ ∏ p ∈ S, (p - 1) ^ 2 :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
            (fun _ _ => Nat.zero_le _)
            (fun i hi _ => by
              have := (hS i hi).two_le
              exact Nat.one_le_pow _ _ (by omega))
  calc (∏ p ∈ S.filter (· = 2), p) * ∏ p ∈ S.filter (¬ · = 2), p
      ≤ 2 * ∏ p ∈ S, (p - 1) ^ 2 := Nat.mul_le_mul h1 h2

lemma le_two_totient_sq {k : ℕ} (hk : 0 < k) : k ≤ 2 * k.totient ^ 2 := by
  have h1 := Nat.totient_mul_prod_primeFactors k
  have hPk : ∏ p ∈ k.primeFactors, p ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
  have hP0 : 0 < ∏ p ∈ k.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hPQ := prod_primes_le (S := k.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_pow] at hPQ
  set P := ∏ p ∈ k.primeFactors, p
  set Q := ∏ p ∈ k.primeFactors, (p - 1)
  have : k * P ^ 2 ≤ 2 * k.totient ^ 2 * P ^ 2 := by
    calc k * P ^ 2 = k * P * P := by ring
      _ ≤ k * k * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPk)
      _ ≤ k * k * (2 * Q ^ 2) := Nat.mul_le_mul_left _ hPQ
      _ = 2 * (k * Q) ^ 2 := by ring
      _ = 2 * (k.totient * P) ^ 2 := by rw [h1]
      _ = 2 * k.totient ^ 2 * P ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right this (by positivity)

end A363321Aux

namespace A363321Aux
open OMA.S_oeis_a363321

lemma mem_fareySet {n : ℕ} {x : ℚ} :
    x ∈ fareySet n ↔ ∃ q, (1 ≤ q ∧ q ≤ n) ∧ ∃ p, p < q + 1 ∧ (p : ℚ) / q = x := by
  simp [fareySet]

lemma num_den_of_coprime {p k : ℕ} (hk : 0 < k) (h : Nat.Coprime p k) :
    ((p : ℚ) / k).num = p ∧ ((p : ℚ) / k).den = k := by
  have h' : Nat.Coprime (p : ℤ).natAbs (k : ℤ).natAbs := by simpa using h
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have e1 := Rat.num_div_eq_of_coprime hk' h'
  have e2 := Rat.den_div_eq_of_coprime hk' h'
  push_cast at e1 e2
  exact ⟨e1, by exact_mod_cast e2⟩

lemma den_le_of_mem {n : ℕ} {x : ℚ} (hx : x ∈ fareySet n) :
    x.den ≤ n ∧ 0 ≤ x.num ∧ x.num ≤ x.den := by
  obtain ⟨q, ⟨hq1, hqn⟩, p, hp, rfl⟩ := mem_fareySet.1 hx
  have hd : (((p : ℚ) / q).den : ℤ) ∣ (q : ℤ) := by
    have := Rat.den_dvd (p : ℤ) (q : ℤ)
    rwa [← Rat.intCast_div_eq_divInt] at this
  have hd' : ((p : ℚ) / q).den ∣ q := by exact_mod_cast hd
  have hden : ((p : ℚ) / q).den ≤ q := Nat.le_of_dvd (by omega) hd'
  refine ⟨hden.trans hqn, ?_, ?_⟩
  · exact Rat.num_nonneg.2 (by positivity)
  · have hle : (p : ℚ) / q ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < q by omega))]
      exact_mod_cast (show p ≤ q by omega)
    have := Rat.num_div_den ((p : ℚ) / q)
    set r := (p : ℚ) / q
    have hpos : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have : (r.num : ℚ) ≤ r.den := by
      rw [← div_le_one hpos, this]; exact hle
    exact_mod_cast this

lemma two_le_card {n : ℕ} (hn : 1 ≤ n) : 2 ≤ (fareySet n).card := by
  apply Finset.one_lt_card.2
  refine ⟨0, mem_fareySet.2 ⟨1, ⟨le_refl _, hn⟩, 0, by omega, by simp⟩,
    1, mem_fareySet.2 ⟨1, ⟨le_refl _, hn⟩, 1, by omega, by simp⟩, by norm_num⟩

lemma sum_totient_le (n : ℕ) :
    ∑ k ∈ Finset.Ioc (n / 2) n, k.totient ≤ (fareySet n).card := by
  have : ∑ k ∈ Finset.Ioc (n / 2) n, k.totient =
      ((Finset.Ioc (n / 2) n).sigma fun k => (Finset.range k).filter (Nat.Coprime k)).card := by
    rw [Finset.card_sigma]; rfl
  rw [this]
  apply Finset.card_le_card_of_injOn (fun x => (x.2 : ℚ) / x.1)
  · intro x hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ioc, Set.mem_Ioc,
      Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    exact mem_fareySet.2 ⟨x.1, ⟨by omega, hx.1.2⟩, x.2, by omega, rfl⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ioc, Set.mem_Ioc,
      Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    have ex := num_den_of_coprime (show 0 < x.1 by omega) hx.2.2.symm
    have ey := num_den_of_coprime (show 0 < y.1 by omega) hy.2.2.symm
    simp only at hxy
    have h1 : x.1 = y.1 := by rw [← ex.2, ← ey.2, hxy]
    have h2 : (x.2 : ℤ) = y.2 := by rw [← ex.1, ← ey.1, hxy]
    have h2' : x.2 = y.2 := by exact_mod_cast h2
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp only at h1 h2'
    subst h1; subst h2'; rfl

lemma lower (n : ℕ) : n ^ 3 ≤ 16 * (fareySet n).card ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set S := Finset.Ioc (n / 2) n
  have hS : S.Nonempty := ⟨n, by simp [S]; omega⟩
  obtain ⟨k0, hk0, hmin⟩ := S.exists_min_image Nat.totient hS
  have hk0' : n / 2 < k0 ∧ k0 ≤ n := by simpa [S] using hk0
  have hm : n ≤ 4 * k0.totient ^ 2 := by
    have := le_two_totient_sq (show 0 < k0 by omega)
    omega
  have hsum : S.card * k0.totient ≤ ∑ k ∈ S, k.totient := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum S _ _ hmin
  have hcard : S.card = n - n / 2 := by simp [S]
  have hc2 : n ≤ 2 * S.card := by omega
  have hL := (hsum.trans (sum_totient_le n))
  set L := (fareySet n).card
  set m := k0.totient
  set c := S.card
  have h1 : c * m ≤ L := hL
  have h2 : (c * m) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : n ^ 2 ≤ 4 * c ^ 2 := by nlinarith
  calc n ^ 3 = n ^ 2 * n := by ring
    _ ≤ (4 * c ^ 2) * (4 * m ^ 2) := Nat.mul_le_mul h3 hm
    _ = 16 * (c * m) ^ 2 := by ring
    _ ≤ 16 * L ^ 2 := Nat.mul_le_mul_left _ h2

lemma upper {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ ((farey n).length - 1).divisors.card * (n + 1) := by
  have hlen : (farey n).length = (fareySet n).card := Finset.length_sort _
  have h2 := two_le_card hn
  unfold a
  set l := farey n with hl
  set M := l.length - 1 with hMdef
  have hM0 : M ≠ 0 := by omega
  have hMq : ((l.length : ℚ) - 1) = (M : ℚ) := by
    rw [hMdef, Nat.cast_sub (by omega)]; simp
  have hMq0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
  rw [hMq, ← Finset.card_range (n + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn
    (fun i : ℕ => ((((i : ℚ) / M).den), (((i : ℚ) / M).num.toNat)))
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    obtain ⟨hi1, hi2⟩ := hi
    have hmem : (i : ℚ) / M ∈ fareySet n := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      exact List.mem_of_getElem? hi2
    obtain ⟨hd, hn0, hnd⟩ := den_le_of_mem hmem
    have hdvd : (((i : ℚ) / M).den : ℤ) ∣ (M : ℤ) := by
      have := Rat.den_dvd (i : ℤ) (M : ℤ)
      rwa [← Rat.intCast_div_eq_divInt] at this
    have hdvd' : ((i : ℚ) / M).den ∣ M := by exact_mod_cast hdvd
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors,
      Finset.mem_range]
    refine ⟨⟨hdvd', hM0⟩, ?_⟩
    omega
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    have hmi : (i : ℚ) / M ∈ fareySet n := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      exact List.mem_of_getElem? hi.2
    have hmj : (j : ℚ) / M ∈ fareySet n := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      exact List.mem_of_getElem? hj.2
    have ni := (den_le_of_mem hmi).2.1
    have nj := (den_le_of_mem hmj).2.1
    simp only [Prod.mk.injEq] at hij
    have hnum : ((i : ℚ) / M).num = ((j : ℚ) / M).num := by
      rw [← Int.toNat_of_nonneg ni, ← Int.toNat_of_nonneg nj, hij.2]
    have hq : (i : ℚ) / M = (j : ℚ) / M := Rat.ext hnum hij.1
    rw [div_left_inj' hMq0] at hq
    exact_mod_cast hq

end A363321Aux

namespace A363321Aux
open OMA.S_oeis_a363321

lemma key {n : ℕ} (hn : 1 ≤ n) :
    a n ^ 8 * n ≤ ((64 ^ 16) ^ 2 * 16 ^ 3 * 256) * A005728 n ^ 8 := by
  have hlen : (farey n).length = (fareySet n).card := Finset.length_sort _
  have hA : A005728 n = (fareySet n).card := hlen
  have h2 := two_le_card hn
  have hup := upper hn
  have hlow := lower n
  rw [hlen] at hup
  rw [hA]
  set L := (fareySet n).card
  set M := L - 1
  have hM0 : M ≠ 0 := by omega
  have hτ := card_divisors_pow4 hM0
  set τ := M.divisors.card
  have hML : M ≤ L := Nat.sub_le _ _
  have hτL : τ ^ 4 ≤ 64 ^ 16 * L := hτ.trans (Nat.mul_le_mul_left _ hML)
  have ha8 : a n ^ 8 ≤ (64 ^ 16 * L) ^ 2 * (n + 1) ^ 8 := by
    calc a n ^ 8 ≤ (τ * (n + 1)) ^ 8 := Nat.pow_le_pow_left hup 8
      _ = (τ ^ 4) ^ 2 * (n + 1) ^ 8 := by ring
      _ ≤ (64 ^ 16 * L) ^ 2 * (n + 1) ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hτL 2)
  have hn8 : (n + 1) ^ 8 * n ≤ 256 * n ^ 9 := by
    have : (n + 1) ^ 8 ≤ (2 * n) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    calc (n + 1) ^ 8 * n ≤ (2 * n) ^ 8 * n := Nat.mul_le_mul_right _ this
      _ = 256 * n ^ 9 := by ring
  have hn9 : n ^ 9 ≤ 16 ^ 3 * L ^ 6 := by
    calc n ^ 9 = (n ^ 3) ^ 3 := by ring
      _ ≤ (16 * L ^ 2) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = 16 ^ 3 * L ^ 6 := by ring
  calc a n ^ 8 * n ≤ (64 ^ 16 * L) ^ 2 * (n + 1) ^ 8 * n := Nat.mul_le_mul_right _ ha8
    _ = (64 ^ 16 * L) ^ 2 * ((n + 1) ^ 8 * n) := by ring
    _ ≤ (64 ^ 16 * L) ^ 2 * (256 * (16 ^ 3 * L ^ 6)) :=
        Nat.mul_le_mul_left _ (hn8.trans (Nat.mul_le_mul_left _ hn9))
    _ = ((64 ^ 16) ^ 2 * 16 ^ 3 * 256) * L ^ 8 := by ring

lemma A005728_pos {n : ℕ} (hn : 1 ≤ n) : 0 < A005728 n := by
  have hlen : (farey n).length = (fareySet n).card := Finset.length_sort _
  have h2 := two_le_card hn
  show 0 < (farey n).length
  omega

end A363321Aux

open OMA.S_oeis_a363321 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363321.main := by
  set K : ℕ := (64 ^ 16) ^ 2 * 16 ^ 3 * 256
  have hbound : ∀ n : ℕ, 1 ≤ n → ((a n : ℝ) / (A005728 n : ℝ)) ^ 8 ≤ (K : ℝ) / n := by
    intro n hn
    have hk := A363321Aux.key hn
    have hL : (0 : ℝ) < A005728 n := by exact_mod_cast A363321Aux.A005728_pos hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_pow, div_le_div_iff₀ (by positivity) hn']
    exact_mod_cast hk
  have hK : Filter.Tendsto (fun n : ℕ => (K : ℝ) / n) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [tendsto_order]
  refine ⟨fun b hb => Filter.Eventually.of_forall fun n => lt_of_lt_of_le hb (by positivity),
    fun ε hε => ?_⟩
  have hev := (tendsto_order.1 hK).2 (ε ^ 8) (by positivity)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n h1 h2
  have hx : 0 ≤ (a n : ℝ) / (A005728 n : ℝ) := by positivity
  exact lt_of_pow_lt_pow_left₀ 8 hε.le ((hbound n h2).trans_lt h1)

-- The statement statements/oeis-a363321.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
