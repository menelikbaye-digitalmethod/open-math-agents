import OMAStatements.S_oeis_a309235
import Mathlib

namespace A309235

open OMA.S_oeis_a309235

theorem den_dvd_of_mul_eq (q : ℚ) (m : ℕ) (z : ℤ) (h : (m : ℚ) * q = z) : q.den ∣ m := by
  have h1 : (m : ℚ) * q.num = z * q.den := by
    rw [← Rat.mul_den_eq_num q, ← h]
    ring
  have h2 : (m : ℤ) * q.num = z * q.den := by exact_mod_cast h1
  have h3 : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨z, by rw [h2]; ring⟩
  have h4 : q.den ∣ m * q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h3
    simpa [Int.natAbs_mul] using this
  exact Nat.Coprime.dvd_of_dvd_mul_right q.reduced.symm h4

theorem mul_eq_of_den_dvd (q : ℚ) (m : ℕ) (h : q.den ∣ m) : ∃ z : ℤ, (m : ℚ) * q = z := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * q.num, ?_⟩
  have h1 := Rat.mul_den_eq_num q
  push_cast
  rw [← h1]
  ring

theorem iff_dvd (m : ℕ) (hm : m ≠ 0) : A309132 m ∣ m ↔ m ∣ (bernoulli (m - 1)).den := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hF : (m : ℚ) * bernoulliFrac m
      = (bernoulli (m - 1)).num + ((bernoulli (m - 1)).den : ℚ) / m := by
    unfold bernoulliFrac
    field_simp
  constructor
  · intro h
    have h' : (bernoulliFrac m).den ∣ m := h
    obtain ⟨z, hz⟩ := mul_eq_of_den_dvd _ m h'
    rw [hF] at hz
    have h2 : ((bernoulli (m - 1)).den : ℚ) / m = z - (bernoulli (m - 1)).num := by linarith
    have h3 := (div_eq_iff hm0).mp h2
    have h4 : ((bernoulli (m - 1)).den : ℤ) = (z - (bernoulli (m - 1)).num) * m := by
      exact_mod_cast h3
    exact Int.natCast_dvd_natCast.mp ⟨z - (bernoulli (m - 1)).num, by rw [h4]; ring⟩
  · rintro ⟨c, hc⟩
    show (bernoulliFrac m).den ∣ m
    refine den_dvd_of_mul_eq _ m ((bernoulli (m - 1)).num + c) ?_
    rw [hF, hc]
    push_cast
    rw [mul_div_cancel_left₀ _ hm0]

theorem even_case (m : ℕ) (hm2 : 2 < m) (he : Even m) :
    ¬ m ∣ (bernoulli (m - 1)).den ∧ ¬ IsCarmichael m := by
  constructor
  · have hodd : Odd (m - 1) := by
      obtain ⟨c, hc⟩ := he
      exact ⟨c - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    intro h
    have h1 : m ∣ 1 := by simpa using h
    have := Nat.le_of_dvd one_pos h1
    omega
  · rintro ⟨-, -, h⟩
    have h1 := h (m - 1)
    have h2 : (((m - 1) ^ m : ℕ) : ZMod m) = ((m - 1 : ℕ) : ZMod m) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    have h3 : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_pred (by omega), ZMod.natCast_self]
      ring
    rw [Nat.cast_pow, h3, he.neg_one_pow] at h2
    have h4 : (2 : ZMod m) = 0 := by linear_combination h2
    have h5 : ((2 : ℕ) : ZMod m) = 0 := by
      push_cast
      exact h4
    have h6 := (ZMod.natCast_eq_zero_iff 2 m).mp h5
    have := Nat.le_of_dvd (by norm_num) h6
    omega

theorem mem_of_dvd_prod (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (p : ℕ) (hp : p.Prime)
    (h : p ∣ ∏ q ∈ T, q) : p ∈ T := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  have e : p = q := (Nat.prime_dvd_prime_iff_eq hp (hT q hq)).mp hpq
  rw [e]
  exact hq

abbrev S (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

theorem S_prime (k : ℕ) : ∀ q ∈ S k, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1

theorem vsc (k : ℕ) : ∃ n : ℤ, bernoulli (2 * k) + ∑ p ∈ S k, (1 : ℚ) / p = n := by
  obtain ⟨n, hn⟩ := Bernoulli.vonStaudt_clausen k
  exact ⟨n, hn.symm⟩

theorem sum_mul (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    ((∏ q ∈ T, q : ℕ) : ℚ) * ∑ q ∈ T, (1 : ℚ) / q
      = ((∑ q ∈ T, (∏ r ∈ T, r) / q : ℕ) : ℚ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hT q hq).ne_zero
  have hd : q ∣ ∏ r ∈ T, r := Finset.dvd_prod_of_mem (fun r => r) hq
  rw [Nat.cast_div hd hq0, mul_one_div]

theorem den_dvd_prod (k : ℕ) : (bernoulli (2 * k)).den ∣ ∏ q ∈ S k, q := by
  obtain ⟨n, hn⟩ := vsc k
  refine den_dvd_of_mul_eq _ _
    ((∏ q ∈ S k, q : ℕ) * n - (∑ q ∈ S k, (∏ r ∈ S k, r) / q : ℕ)) ?_
  have h1 := sum_mul (S k) (S_prime k)
  have h2 : bernoulli (2 * k) = n - ∑ p ∈ S k, (1 : ℚ) / p := by linarith
  rw [h2, mul_sub, h1]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]

theorem alg (B D N P s t pq nq : ℚ) (hpq : pq ≠ 0) (h1 : B * D = N) (h2 : P * t = s)
    (h3 : B + (1 / pq + t) = nq) : D * P = pq * (D * P * nq - N * P - D * s) := by
  subst h1 h2 h3
  have h4 : pq * (1 / pq) = 1 := mul_one_div_cancel hpq
  linear_combination (-(D * P)) * h4

theorem prime_dvd_den (k p : ℕ) (hp : p ∈ S k) : p ∣ (bernoulli (2 * k)).den := by
  have hpp := S_prime k p hp
  by_contra hnd
  obtain ⟨n, hn⟩ := vsc k
  have hT : ∀ q ∈ (S k).erase p, q.Prime :=
    fun q hq => S_prime k q (Finset.mem_of_mem_erase hq)
  have h1 := sum_mul ((S k).erase p) hT
  have hsplit := Finset.add_sum_erase (S k) (fun q : ℕ => (1 : ℚ) / q) hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hB := Rat.mul_den_eq_num (bernoulli (2 * k))
  have hn' : bernoulli (2 * k) + (1 / (p : ℚ) + ∑ q ∈ (S k).erase p, (1 : ℚ) / q) = n := by
    rw [hsplit]
    exact hn
  have key := alg _ _ _ _ _ _ _ _ hp0 hB h1 hn'
  have key2 : (((bernoulli (2 * k)).den : ℤ) * ((∏ q ∈ (S k).erase p, q : ℕ) : ℤ)) =
      (p : ℤ) * (((bernoulli (2 * k)).den : ℤ) * ((∏ q ∈ (S k).erase p, q : ℕ) : ℤ) * n
        - (bernoulli (2 * k)).num * ((∏ q ∈ (S k).erase p, q : ℕ) : ℤ)
        - ((bernoulli (2 * k)).den : ℤ)
          * ((∑ q ∈ (S k).erase p, (∏ r ∈ (S k).erase p, r) / q : ℕ) : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    exact key
  have h5 : (p : ℤ) ∣ (((bernoulli (2 * k)).den * ∏ q ∈ (S k).erase p, q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact ⟨_, key2⟩
  have h6 : p ∣ (bernoulli (2 * k)).den * ∏ q ∈ (S k).erase p, q :=
    Int.natCast_dvd_natCast.mp h5
  rcases (Nat.Prime.dvd_mul hpp).mp h6 with h7 | h7
  · exact hnd h7
  · have h8 := mem_of_dvd_prod ((S k).erase p) hT p hpp h7
    exact (Finset.mem_erase.mp h8).1 rfl

theorem fermat_like (p a j : ℕ) (hp : p.Prime) (hd : p - 1 ∣ j) : a ^ (j + 1) ≡ a [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, zero_pow (by omega)]
  · obtain ⟨c, rfl⟩ := hd
    rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

theorem carm_of_dvd (k : ℕ) (hk : 0 < k) (h : (2 * k + 1) ∣ (bernoulli (2 * k)).den) (a : ℕ) :
    a ^ (2 * k + 1) ≡ a [MOD (2 * k + 1)] := by
  have hP : (2 * k + 1) ∣ ∏ q ∈ S k, q := h.trans (den_dvd_prod k)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ 2 * k + 1 → p ∈ S k := fun p hp hd =>
    mem_of_dvd_prod (S k) (S_prime k) p hp (hd.trans hP)
  have hsq : Squarefree (2 * k + 1) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h1 : p * p ∣ ∏ q ∈ S k, q := hpp.trans hP
    have hpS : p ∈ S k := hmem p hp (Dvd.dvd.trans (Dvd.intro _ rfl) hpp)
    have e := Finset.mul_prod_erase (S k) (fun q : ℕ => q) hpS
    have h1' : p * p ∣ p * ∏ q ∈ (S k).erase p, q := by
      rw [e]
      exact h1
    have h2 : p ∣ ∏ q ∈ (S k).erase p, q := Nat.dvd_of_mul_dvd_mul_left hp.pos h1'
    have h3 := mem_of_dvd_prod ((S k).erase p)
      (fun q hq => S_prime k q (Finset.mem_of_mem_erase hq)) p hp h2
    exact (Finset.mem_erase.mp h3).1 rfl
  have hle : a ≤ a ^ (2 * k + 1) := Nat.le_self_pow (by omega) a
  refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  have key : ∀ p ∈ (2 * k + 1).primeFactors, p ∣ a ^ (2 * k + 1) - a := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hS := hmem p hpp hpd
    have hd : p - 1 ∣ 2 * k := (Finset.mem_filter.mp hS).2.2
    exact (Nat.modEq_iff_dvd' hle).mp (fermat_like p a (2 * k) hpp hd).symm
  have hfin := Finset.prod_primes_dvd (a ^ (2 * k + 1) - a) (s := (2 * k + 1).primeFactors)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) key
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hfin

theorem dvd_of_carm (k : ℕ) (hk : 0 < k)
    (h : ∀ a : ℕ, a ^ (2 * k + 1) ≡ a [MOD (2 * k + 1)]) :
    (2 * k + 1) ∣ (bernoulli (2 * k)).den := by
  have hsq : Squarefree (2 * k + 1) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h1 : p ^ (2 * k + 1) ≡ p [MOD p * p] := (h p).of_dvd hpp
    have h2 : p * p ∣ p ^ (2 * k + 1) := by
      refine ⟨p ^ (2 * k - 1), ?_⟩
      rw [← pow_two, ← pow_add]
      congr 1
      omega
    have h3 : p * p ∣ p :=
      Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
    have h4 := Nat.le_of_dvd hp.pos h3
    have h5 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
    have h6 : 2 * p ≤ p := le_trans h5 h4
    have := hp.two_le
    omega
  have key : ∀ p ∈ (2 * k + 1).primeFactors, p ∣ (bernoulli (2 * k)).den := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    apply prime_dvd_den
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpp, ?_⟩
    · have := Nat.le_of_dvd (by omega) hpd
      omega
    · haveI : Fact p.Prime := ⟨hpp⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hog : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
      have hval : (((g : ZMod p).val : ℕ) : ZMod p) = g := ZMod.natCast_zmod_val _
      have h1 := (h (g : ZMod p).val).of_dvd hpd
      have h2 : (g : ZMod p) ^ (2 * k + 1) = g := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        rwa [Nat.cast_pow, hval] at this
      have h3 : g ^ (2 * k) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        have hg0 : (g : ZMod p) ≠ 0 := g.ne_zero
        have h4 : (g : ZMod p) ^ (2 * k) * g = 1 * g := by rw [← pow_succ, h2, one_mul]
        exact mul_right_cancel₀ hg0 h4
      rw [← hog]
      exact orderOf_dvd_of_pow_eq_one h3
  have hfin := Finset.prod_primes_dvd (bernoulli (2 * k)).den (s := (2 * k + 1).primeFactors)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) key
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hfin

end A309235

open OMA.S_oeis_a309235 in
/-- A composite `m` has `A309132 m ∣ m` exactly when `m` is a Carmichael number: the condition says
`m` divides the denominator of the Bernoulli number `B_(m-1)`, which by von Staudt-Clausen is
Korselt's criterion. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a309235.main := by
  intro m hm hnp
  rw [A309235.iff_dvd m (by omega)]
  rcases Nat.even_or_odd m with he | ho
  · have hm2 : 2 < m := by
      rcases Nat.lt_or_ge 2 m with h | h
      · exact h
      · exfalso
        apply hnp
        have e2 : m = 2 := by omega
        rw [e2]
        exact Nat.prime_two
    obtain ⟨h1, h2⟩ := A309235.even_case m hm2 he
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · obtain ⟨k, rfl⟩ := ho
    have hk : 0 < k := by omega
    have e : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e]
    unfold IsCarmichael
    constructor
    · intro h
      exact ⟨hm, hnp, A309235.carm_of_dvd k hk h⟩
    · rintro ⟨-, -, h⟩
      exact A309235.dvd_of_carm k hk h
