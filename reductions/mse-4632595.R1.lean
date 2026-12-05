import OMAStatements.S_mse_4632595

-- Reduction mse-4632595.R1 of Conjecture about difference of Fibonacci numbers and primes
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mse_4632595_R1

private theorem not_prime_cast_product {n a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hprod : (n : ℤ) = (a : ℤ) * b) : ¬ n.Prime := by
  have he : n = a * b := by exact_mod_cast hprod
  rw [he]
  exact Nat.not_prime_mul ha.ne' hb.ne'

private theorem not_prime_halves (t : ℕ) (ht : 4 ≤ t) :
    ¬ (Nat.fib (2 * t) - 1).Prime ∧ ¬ (Nat.fib (2 * t + 1) - 1).Prime := by
  let a := Nat.fib (t - 1)
  let b := Nat.fib t
  have hab : a ≤ b := Nat.fib_mono (by omega)
  have ha : 1 < a := (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega))
  have hb : 1 < b := ha.trans_le hab
  have hc : Nat.fib (t + 1) = a + b := Nat.fib_add_one (by omega)
  have hpred : (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) := by omega
  have hsucc : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
  have hCassini : ((a : ℤ) + b) * a - (b : ℤ) ^ 2 = (-1 : ℤ) ^ t := by
    have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (t : ℤ)
    rw [hpred, hsucc] at h
    simp only [Int.fib_natCast, Int.natAbs_natCast] at h
    rw [hc, Nat.cast_add] at h
    exact h
  have hEvenPos : 1 ≤ Nat.fib (2 * t) := Nat.fib_pos.mpr (by omega)
  have hOddPos : 1 ≤ Nat.fib (2 * t + 1) := Nat.fib_pos.mpr (by omega)
  have hEven :
      ((Nat.fib (2 * t) - 1 : ℕ) : ℤ) = (b : ℤ) * (2 * a + b) - 1 := by
    rw [Nat.cast_sub hEvenPos, Nat.fib_two_mul, hc]
    change ((b * (2 * (a + b) - b) : ℕ) : ℤ) - 1 = _
    rw [Nat.cast_mul, Nat.cast_sub (by omega : b ≤ 2 * (a + b))]
    push_cast
    ring
  have hOdd :
      ((Nat.fib (2 * t + 1) - 1 : ℕ) : ℤ) = ((a : ℤ) + b) ^ 2 + (b : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hOddPos, Nat.fib_two_mul_add_one, hc]
    change (( (a + b) ^ 2 + b ^ 2 : ℕ) : ℤ) - 1 = _
    push_cast
    norm_num
  rcases Nat.even_or_odd t with hParity | hParity
  · have hs : ((a : ℤ) + b) * a - (b : ℤ) ^ 2 = 1 := by
      rw [hCassini, hParity.neg_pow, one_pow]
    refine ⟨not_prime_cast_product (a := a + b) (b := 2*b - a) (by omega) (by omega) ?_,
      not_prime_cast_product (a := b) (b := a + 3*b) hb (by omega) ?_⟩
    · rw [hEven, Nat.cast_sub (by omega : a ≤ 2*b)]
      push_cast
      nlinarith
    · rw [hOdd]
      push_cast
      nlinarith
  · have hs : ((a : ℤ) + b) * a - (b : ℤ) ^ 2 = -1 := by
      rw [hCassini, hParity.neg_pow, one_pow]
    refine ⟨not_prime_cast_product (a := a) (b := a + 3*b) ha (by omega) ?_,
      not_prime_cast_product (a := a + b) (b := 2*a + b) (by omega) (by omega) ?_⟩
    · rw [hEven]
      push_cast
      nlinarith
    · rw [hOdd]
      push_cast
      nlinarith

/-- Neither of the initial differences is prime for an odd offset at least seven. -/
private theorem initial_not_prime (m : ℕ) (hm : 7 ≤ m) (hodd : m % 2 = 1) :
    ¬ (Nat.fib (m + 1) - Nat.fib 1).Prime ∧
      ¬ (Nat.fib (m + 2) - Nat.fib 2).Prime := by
  let t := (m + 1) / 2
  have ht : 4 ≤ t := by dsimp [t]; omega
  have hm₁ : m + 1 = 2 * t := by dsimp [t]; omega
  have hm₂ : m + 2 = 2 * t + 1 := by omega
  simpa [hm₁, hm₂] using not_prime_halves t ht

private theorem gap_greater_two {m n : ℕ} (hm : 4 < m) (hn : 1 ≤ n) :
    2 < (Nat.fib (m + n) - Nat.fib n) := by
  have h₁ := Nat.fib_mono (show n + 4 ≤ m + n by omega)
  have h₂ := Nat.fib_mono (show n ≤ n + 2 by omega)
  have h₃ := Nat.fib_mono (show 4 ≤ n + 3 by omega)
  have hsum : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
    Nat.fib_add_two (n := n + 2)
  change 3 ≤ Nat.fib (n + 3) at h₃
  omega

private theorem fib_even_iff (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  constructor
  · intro hd
    by_contra h
    have hc : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.2 h
    have hg : (2 : ℕ).gcd (Nat.fib n) = 1 := by
      have hg := (Nat.fib_gcd 3 n).symm
      rw [show Nat.fib 3 = 2 by decide, show (3 : ℕ).gcd n = 1 from hc, Nat.fib_one] at hg
      exact hg
    exact (by decide : ¬ 2 ∣ 1) (hg ▸ Nat.dvd_gcd dvd_rfl hd)
  · intro hd
    exact Nat.fib_dvd 3 n hd

private theorem gap_even_iff {m : ℕ} (h₃ : ¬ 3 ∣ m) (n : ℕ) :
    2 ∣ (Nat.fib (m + n) - Nat.fib n) ↔ n % 3 = m % 3 := by
  have hmono := Nat.fib_mono (Nat.le_add_left n m)
  have hm : m % 3 ≠ 0 := fun h => h₃ (Nat.dvd_iff_mod_eq_zero.mpr h)
  have h₁ : Nat.fib n % 2 = 0 ↔ n % 3 = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero, fib_even_iff]
  have h₂ : Nat.fib (m + n) % 2 = 0 ↔ (m + n) % 3 = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero, fib_even_iff]
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

private theorem gap_primes_skip_class {m n : ℕ} (hm : 4 < m) (hm₃ : ¬ 3 ∣ m)
    (hn : 1 ≤ n) (hp : (Nat.fib (m + n) - Nat.fib n).Prime) : n % 3 ≠ m % 3 := by
  intro h
  have hd := (gap_even_iff hm₃ n).mpr h
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
  exact (gap_greater_two hm hn).ne he

private theorem pattern_sum (k i : ℕ) :
    ((((List.range k).reverse.map (fun j => i + 3 + 2 * j)) ++ [i]).map Nat.fib).sum
      + Nat.fib (i + 1) = Nat.fib (i + 2 * k + 2) := by
  induction k with
  | zero =>
    simpa using (Nat.fib_add_two (n := i)).symm
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.nil_append, List.map_cons, List.cons_append,
      List.sum_cons]
    rw [add_assoc, ih, show i + 2 * (k + 1) + 2 = (i + 2*k+2) + 2 by omega,
      show i + 3 + 2 * k = (i + 2 * k + 2) + 1 by omega]
    exact (add_comm _ _).trans (Nat.fib_add_two (n := i + 2*k+2)).symm

private theorem pattern_rep (k i : ℕ) (hi : 2 ≤ i) :
    List.IsZeckendorfRep ((List.range k).reverse.map (fun j => i + 3 + 2 * j) ++ [i]) := by
  letI : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨by intro a b c h₁ h₂; omega⟩
  induction k with
  | zero =>
    simpa [List.IsZeckendorfRep]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.nil_append, List.map_cons, List.cons_append,
      List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_cons] at *
    refine ⟨?_, ih⟩
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
        exact (by simp at hl; omega)
      · simp at hj
        omega
    · simp at hj
      omega

private theorem zeckendorf_gap (k i : ℕ) (hi : 2 ≤ i) :
    (Nat.fib ((2 * k + 1) + (i + 1)) - Nat.fib (i + 1)).zeckendorf =
      (List.range k).reverse.map (fun j => i + 3 + 2 * j) ++ [i] := by
  have h := pattern_sum k i
  have he : Nat.fib ((2 * k + 1) + (i + 1)) - Nat.fib (i + 1) =
      ((((List.range k).reverse.map (fun j => i + 3 + 2 * j)) ++ [i]).map Nat.fib).sum := by
    rw [show (2 * k + 1) + (i+1) = i + 2*k+2 by omega]
    omega
  rw [he]
  exact Nat.zeckendorf_sum_fib (pattern_rep k i hi)

private theorem gap_prime_implies_coprime (m n : ℕ) (hm : 5 ≤ m) (hn : 1 ≤ n)
    (hm₂ : ¬ 2 ∣ m) (hp : (Nat.fib (m + n) - Nat.fib n).Prime) :
    Nat.Coprime m n := by
  let d := m.gcd n
  change d = 1
  by_contra hdne
  have hdM : d ∣ m := Nat.gcd_dvd_left m n
  have hdN : d ∣ n := Nat.gcd_dvd_right m n
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left n (by omega : 0 < m)
  have hd₂ : d ≠ 2 := fun h ↦ hm₂ (h ▸ hdM)
  have hdge : 3 ≤ d := by omega
  have hdiv : Nat.fib d ∣ Nat.fib (m + n) - Nat.fib n :=
    Nat.dvd_sub (Nat.fib_dvd d (m + n) (dvd_add hdM hdN)) (Nat.fib_dvd d n hdN)
  have hFge : 2 ≤ Nat.fib d := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono hdge)
  have hFle : Nat.fib d ≤ Nat.fib m := Nat.fib_mono (Nat.le_of_dvd (by omega) hdM)
  have hdiff : Nat.fib m < Nat.fib (m + n) - Nat.fib n := by
    have hsplit := Nat.fib_add (m - 1) n
    rw [show m - 1 + n + 1 = m + n by omega, show m - 1 + 1 = m by omega] at hsplit
    have ha : Nat.fib m ≤ Nat.fib m * Nat.fib (n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.fib_pos.mpr (by omega))
    have hb : Nat.fib n < Nat.fib (m - 1) * Nat.fib n :=
      lt_mul_of_one_lt_left (Nat.fib_pos.mpr (by omega))
        ((by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega)))
    omega
  rcases hp.eq_one_or_self_of_dvd (Nat.fib d) hdiv with h | h <;> omega

private theorem prime_pattern_iff (k : ℕ) (hk : 3 ≤ k) (h₃ : ¬ 3 ∣ (2*k+1)) :
    (∃ n : ℕ, 1 ≤ n ∧ (Nat.fib ((2*k+1) + n) - Nat.fib n).Prime) ↔
    ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ Nat.Coprime (2*k+1) (i+1) ∧
      (i + 1) % 3 ≠ (2*k+1) % 3 ∧
      p.zeckendorf = (List.range k).reverse.map (fun j => i + 3 + 2*j) ++ [i] := by
  constructor
  · rintro ⟨n, hn, hp⟩
    have hinit := initial_not_prime (2*k+1) (by omega) (by omega)
    have hn₃ : 3 ≤ n := by
      by_contra! h
      interval_cases n
      · exact hinit.1 hp
      · exact hinit.2 hp
    let i := n - 1
    have hi : 2 ≤ i := by dsimp [i]; omega
    have hin : i + 1 = n := by dsimp [i]; omega
    refine ⟨_, i, hp, hi, ?_, ?_, ?_⟩
    · rw [hin]
      exact gap_prime_implies_coprime (2*k+1) n (by omega) hn (by omega) hp
    · rw [hin]
      exact gap_primes_skip_class (by omega) h₃ hn hp
    · simpa only [hin] using zeckendorf_gap k i hi
  · rintro ⟨p, i, hp, hi, _, _, hz⟩
    have he := (zeckendorf_gap k i hi).trans hz.symm
    have hsum := congrArg (fun l : List ℕ => (l.map Nat.fib).sum) he
    simp only [Nat.sum_zeckendorf_fib] at hsum
    exact ⟨i + 1, by omega, by rwa [hsum]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_witnesses (m : ℕ) (hm : 4 < m) (hmax : m ≤ 29)
    (h₂ : ¬ 2 ∣ m) (h₃ : ¬ 3 ∣ m) :
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime := by
  interval_cases m
  all_goals norm_num [Nat.dvd_iff_mod_eq_zero] at h₂
  all_goals norm_num [Nat.dvd_iff_mod_eq_zero] at h₃
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩

/-- Certify the bounded witness table reported with the MathOverflow question.
The largest listed witness is 38049, at offset 2087. -/
def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → m < 3000 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- Prime Zeckendorf representations with the specified alternating prefix
and a final gap of three, beyond the range of the witness table. -/
def H2 : Prop :=
  ∀ k : ℕ, 1500 ≤ k → ¬ 3 ∣ (2*k+1) →
    ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ Nat.Coprime (2*k+1) (i+1) ∧
      (i + 1) % 3 ≠ (2*k+1) % 3 ∧
      p.zeckendorf = (List.range k).reverse.map (fun j => i + 3 + 2*j) ++ [i]

theorem main : H1 → H2 → type_of% @OMA.S_mse_4632595.main := by
  intro htable hpattern m hm h₂ h₃
  by_cases hsmall : m ≤ 29
  · exact small_witnesses m hm hsmall h₂ h₃
  by_cases htableBound : m < 3000
  · obtain ⟨n, hn, _, hp⟩ := htable m (by omega) htableBound h₂ h₃
    exact ⟨n, hn, hp⟩
  let k := m / 2
  have hmod : m % 2 = 1 := by
    have hn : m % 2 ≠ 0 := fun h => h₂ (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hk : 1500 ≤ k := by dsimp [k]; omega
  have he : m = 2*k+1 := by dsimp [k]; omega
  rw [he] at h₃ ⊢
  exact (prime_pattern_iff k (by omega) h₃).mpr (hpattern k hk h₃)

end OMA.R_mse_4632595_R1
