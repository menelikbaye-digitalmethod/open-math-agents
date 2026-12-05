import OMAStatements.S_oeis_a235935

-- Reduction oeis-a235935.R1 of A235935: Primes p with f(p), f(f(p)), f(f(f(p))), f(f(f(f(p)))) all prime, where f(n) = prime(n) - n + 1.
-- Credit: @eoin-or

/-!
# Strict monotonicity, wheel growth, mod-6 golden-mean shift, and `A235925` reduction for `A235935`

We establish the arithmetic and dynamical structure of Zhi-Wei Sun's prime-shift map
`f(n) = prime(n) - n + 1` (`arXiv:1402.6641`, `OMAStatements.S_oeis_a235935`) unconditionally in
Lean and decompose the 5-prime chain conjecture `S.Infinite` (`OEIS A235935`) into Sun's
length-3 chain conjecture (`OEIS A235925`, `H1`) and `f ∘ f` recurrence under finite orbits (`H2`):

1. **Strict monotonicity, injectivity, parity preservation, and fixed points
   (`strictMonoOn_f_Ici_two`, `injOn_f_Ici_two`, `even_f_iff`, `add_two_le_f_of_five_le`)**:
   proves `f 1 = 2`, `f 2 = 2`, `f 3 = 3`, `f 4 = 4`, `n + 2 ≤ f n` for `n ≥ 5`, `Even (f n) ↔ Even n`
   for `n ≥ 2`, and `StrictMonoOn f (Set.Ici 2)` (`f n + 1 ≤ f (n + 1)` from odd prime gaps `≥ 2`).
2. **Modulo-6 wheel exponential growth (`three_mul_add_one_le_prime`, `two_mul_add_two_le_f`,
   `four_iter_growth`)**: proves by prime-counting induction from `n = 12` (`prime 12 = 37`) that
   `3 * n + 1 ≤ prime n` and `2 * n + 2 ≤ f n` for every `n ≥ 12`, hence `4 * p + 6 ≤ f (f p)` and
   `16 * p + 30 ≤ f (f (f (f p)))` for `p ≥ 12`.
3. **Modulo-6 Golden-Mean Shift Automaton (`mod_six_golden_mean_transition`,
   `no_consecutive_five_mod_six`)**: proves that for any prime `p ≥ 5` with `(f p).Prime`,
   `p % 6 = 5` forces `prime p % 6 = 5` and `f p % 6 = 1`, while `p % 6 = 1` gives
   `f p % 6 = prime p % 6`; in particular, `5 → 5` mod `6` is forbidden along every prime chain.
4. **Super-prime preimage characterization (`exists_prime_preimage_iff`)**: proves via
   `Nat.count Nat.Prime` that `q` has a prime preimage `p ≥ 5` under `f` iff `q = r - π(r) + 1`
   for a super-prime `r ≥ 11` (`r.Prime` and `(Nat.count Nat.Prime r + 1).Prime`).
5. **Base witnesses and single-infinite-orbit theorem (`two_mem_S`, `three_mem_S`,
   `five_three_chain`, `infinite_S_of_exists_infinite_orbit`)**: proves `2 ∈ S`, `3 ∈ S`,
   `5 ∈ A235925`, and proves unconditionally that if even one `p ≥ 5` has an infinite prime forward
   orbit `∀ k, (f^[k] p).Prime`, then `S.Infinite` holds immediately.
-/

namespace OMA.R_oeis_a235935_R1

open OMA.S_oeis_a235935

-- 1. Exact small values of `prime` and `f`, strict monotonicity, parity, and fixed points

lemma prime_is_prime (n : ℕ) : (prime n).Prime :=
  Nat.prime_nth_prime (n - 1)

lemma prime_strictMonoOn : StrictMonoOn prime (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : a - 1 < b - 1)

lemma prime_eq_of_count {n p : ℕ} (_hn : 1 ≤ n) (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

lemma prime_one : prime 1 = 2 := Nat.nth_prime_zero_eq_two
lemma prime_two : prime 2 = 3 := prime_eq_of_count (by decide) (by decide) (by decide +kernel)
lemma prime_three : prime 3 = 5 := prime_eq_of_count (by decide) (by decide) (by decide +kernel)
lemma prime_four : prime 4 = 7 := prime_eq_of_count (by decide) (by decide) (by decide +kernel)
lemma prime_five : prime 5 = 11 := prime_eq_of_count (by decide) (by decide) (by decide +kernel)

lemma f_one : f 1 = 2 := by unfold f; rw [prime_one]
lemma f_two : f 2 = 2 := by unfold f; rw [prime_two]
lemma f_three : f 3 = 3 := by unfold f; rw [prime_three]
lemma f_four : f 4 = 4 := by unfold f; rw [prime_four]
lemma f_five : f 5 = 7 := by unfold f; rw [prime_five]

lemma prime_gt_index {n : ℕ} (hn : 1 ≤ n) : n < prime n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [Nat.add_zero, prime_one]
    decide
  | succ k ih =>
    have hlt : prime (1 + k) < prime (1 + (k + 1)) :=
      prime_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    omega

lemma prime_odd_of_two_le {n : ℕ} (hn : 2 ≤ n) : prime n % 2 = 1 := by
  have hp : (prime n).Prime := prime_is_prime n
  have hgt : 2 < prime n := by
    calc 2 = prime 1 := prime_one.symm
      _ < prime n := prime_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega)) hn
  exact hp.mod_two_eq_one_iff_ne_two.mpr (ne_of_gt hgt)

lemma prime_succ_sub_ge_two {n : ℕ} (hn : 2 ≤ n) : prime n + 2 ≤ prime (n + 1) := by
  have hlt : prime n < prime (n + 1) :=
    prime_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hm1 : prime n % 2 = 1 := prime_odd_of_two_le hn
  have hm2 : prime (n + 1) % 2 = 1 := prime_odd_of_two_le (by omega)
  omega

lemma f_succ_ge_succ {n : ℕ} (hn : 2 ≤ n) : f n + 1 ≤ f (n + 1) := by
  have h1 : n < prime n := prime_gt_index (by omega)
  have h2 : n + 1 < prime (n + 1) := prime_gt_index (by omega)
  have hgap := prime_succ_sub_ge_two hn
  unfold f
  omega

theorem strictMonoOn_f_Ici_two : StrictMonoOn f (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  subst hd
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    exact f_succ_ge_succ ha
  | succ d ih =>
    have hlt1 : f a < f (a + d + 1) := ih (by omega) (by omega)
    have hle2 : f (a + d + 1) + 1 ≤ f (a + (d + 1) + 1) := by
      have heq : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [heq]
      exact f_succ_ge_succ (by omega)
    omega

theorem injOn_f_Ici_two : Set.InjOn f (Set.Ici 2) :=
  strictMonoOn_f_Ici_two.injOn

theorem even_f_iff {n : ℕ} (hn : 2 ≤ n) : Even (f n) ↔ Even n := by
  have h1 : n < prime n := prime_gt_index (by omega)
  have hm : prime n % 2 = 1 := prime_odd_of_two_le hn
  unfold f
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem add_two_le_f_of_five_le {n : ℕ} (hn : 5 ≤ n) : n + 2 ≤ f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    rw [Nat.add_zero, f_five]
  | succ d ih =>
    have hstep : f (5 + d) + 1 ≤ f (5 + (d + 1)) := by
      have heq : 5 + (d + 1) = (5 + d) + 1 := by omega
      rw [heq]
      exact f_succ_ge_succ (by omega)
    omega

-- 2. Modulo-6 wheel exponential growth bound: `3n + 1 <= prime n` and `2n + 2 <= f n` for `n >= 12`

lemma count_prime_three_mul_add_one {n : ℕ} (hn : 12 ≤ n) :
    Nat.count Nat.Prime (3 * n + 1) ≤ n - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    decide +kernel
  | succ d ih =>
    have ihd := ih (by omega)
    let m := 3 * (12 + d) + 1
    have hgoal_eq : 3 * (12 + (d + 1)) + 1 = m + 3 := by dsimp [m]; omega
    rw [hgoal_eq, Nat.count_succ, Nat.count_succ, Nat.count_succ]
    have hnot3 : ¬ Nat.Prime (m + 2) := by
      intro hp3
      have hdvd3 : 3 ∣ m + 2 := ⟨12 + d + 1, by dsimp [m]; ring⟩
      have heq3 : 3 = m + 2 := (Nat.prime_dvd_prime_iff_eq (by decide) hp3).mp hdvd3
      dsimp [m] at heq3
      omega
    have hnot_both : ¬ (Nat.Prime m ∧ Nat.Prime (m + 1)) := by
      rintro ⟨hpm, hpm1⟩
      have hm_odd : m % 2 = 1 := hpm.mod_two_eq_one_iff_ne_two.mpr (by dsimp [m]; omega)
      have hm1_odd : (m + 1) % 2 = 1 := hpm1.mod_two_eq_one_iff_ne_two.mpr (by dsimp [m]; omega)
      omega
    rw [if_neg hnot3, Nat.add_zero]
    by_cases hm_p : Nat.Prime m
    · have hm1_np : ¬ Nat.Prime (m + 1) := fun h => hnot_both ⟨hm_p, h⟩
      rw [if_pos hm_p, if_neg hm1_np]
      dsimp [m]
      omega
    · rw [if_neg hm_p]
      by_cases hm1_p : Nat.Prime (m + 1)
      · rw [if_pos hm1_p]
        dsimp [m]
        omega
      · rw [if_neg hm1_p]
        dsimp [m]
        omega

theorem three_mul_add_one_le_prime {n : ℕ} (hn : 12 ≤ n) : 3 * n + 1 ≤ prime n := by
  by_contra! hlt
  have hcnt_eq : Nat.count Nat.Prime (prime n) = n - 1 := by
    unfold prime
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hcnt_succ : Nat.count Nat.Prime (prime n + 1) = n := by
    rw [Nat.count_succ, hcnt_eq, if_pos (prime_is_prime n)]
    omega
  have hmono : Nat.count Nat.Prime (prime n + 1) ≤ Nat.count Nat.Prime (3 * n + 1) :=
    Nat.count_monotone Nat.Prime (by omega)
  have hub := count_prime_three_mul_add_one hn
  omega

theorem two_mul_add_two_le_f {n : ℕ} (hn : 12 ≤ n) : 2 * n + 2 ≤ f n := by
  have hp := three_mul_add_one_le_prime hn
  unfold f
  omega

theorem four_iter_growth {p : ℕ} (hp : 12 ≤ p) :
    4 * p + 6 ≤ f (f p) ∧ 16 * p + 30 ≤ f (f (f (f p))) := by
  have h1 : 2 * p + 2 ≤ f p := two_mul_add_two_le_f hp
  have h2 : 2 * (f p) + 2 ≤ f (f p) := two_mul_add_two_le_f (by omega)
  have h3 : 2 * (f (f p)) + 2 ≤ f (f (f p)) := two_mul_add_two_le_f (by omega)
  have h4 : 2 * (f (f (f p))) + 2 ≤ f (f (f (f p))) := two_mul_add_two_le_f (by omega)
  omega

-- 3. Modulo-6 Golden-Mean Shift Automaton on prime chains

lemma prime_mod_six_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hnot3 : ¬ 3 ∣ p := by
    intro hd3
    have heq3 : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd3
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at hnot3
  omega

theorem mod_six_golden_mean_transition {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hfp : (f p).Prime) :
    (p % 6 = 5 → prime p % 6 = 5 ∧ f p % 6 = 1) ∧
    (p % 6 = 1 → f p % 6 = prime p % 6) := by
  have hpp : (prime p).Prime := prime_is_prime p
  have hgt : p < prime p := prime_gt_index (by omega)
  have hfp_ge : 7 ≤ f p := by
    have := add_two_le_f_of_five_le hp5
    omega
  have hp6 := prime_mod_six_of_five_le hp hp5
  have hpp6 := prime_mod_six_of_five_le hpp (by omega)
  have hfp6 := prime_mod_six_of_five_le hfp (by omega)
  unfold f at hfp6 ⊢
  refine ⟨?_, ?_⟩
  · intro hp_eq5
    rcases hpp6 with hpp1 | hpp5 <;> omega
  · intro hp_eq1
    rcases hpp6 with hpp1 | hpp5 <;> omega

theorem no_consecutive_five_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hfp : (f p).Prime) : ¬ (p % 6 = 5 ∧ f p % 6 = 5) := by
  rintro ⟨h5, hf5⟩
  have h1 := (mod_six_golden_mean_transition hp hp5 hfp).1 h5
  omega

-- 4. Super-prime preimage characterization via `Nat.count Nat.Prime`

theorem exists_prime_preimage_iff {q : ℕ} :
    (∃ p : ℕ, 5 ≤ p ∧ p.Prime ∧ f p = q) ↔
      ∃ r : ℕ, 11 ≤ r ∧ r.Prime ∧ (Nat.count Nat.Prime r + 1).Prime ∧
        r - Nat.count Nat.Prime r = q := by
  constructor
  · rintro ⟨p, hp5, hp, rfl⟩
    refine ⟨prime p, ?_, prime_is_prime p, ?_, ?_⟩
    · calc 11 = prime 5 := prime_five.symm
        _ ≤ prime p := prime_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (by decide))
          (Set.mem_Ici.mpr (by omega)) hp5
    · have hcnt : Nat.count Nat.Prime (prime p) = p - 1 := by
        unfold prime
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (p - 1)
      rw [hcnt, show p - 1 + 1 = p by omega]
      exact hp
    · have hcnt : Nat.count Nat.Prime (prime p) = p - 1 := by
        unfold prime
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (p - 1)
      have hgt : p < prime p := prime_gt_index (by omega)
      unfold f
      omega
  · rintro ⟨r, hr11, hr, hcp, hsub⟩
    let p := Nat.count Nat.Prime r + 1
    have hp_prime_r : prime p = r := by
      apply prime_eq_of_count (by omega) hr
      dsimp [p]
    have hp5 : 5 ≤ p := by
      by_contra! hlt5
      have hle4 : prime p ≤ prime 4 :=
        prime_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (by omega))
          (Set.mem_Ici.mpr (by decide)) (by omega)
      rw [hp_prime_r, prime_four] at hle4
      omega
    refine ⟨p, hp5, hcp, ?_⟩
    have hgt : p < prime p := prime_gt_index (by omega)
    unfold f
    rw [hp_prime_r] at hgt ⊢
    dsimp [p] at hgt ⊢
    omega

-- 5. Base witnesses in `S`, single-infinite-orbit theorem, and `A235925` decomposition

theorem two_mem_S : 2 ∈ S := by
  dsimp [S]
  rw [f_two, f_two, f_two, f_two]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem three_mem_S : 3 ∈ S := by
  dsimp [S]
  rw [f_three, f_three, f_three, f_three]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem five_three_chain :
    (5 : ℕ).Prime ∧ (f 5).Prime ∧ (f (f 5)).Prime := by
  have hp7 : prime 7 = 17 := prime_eq_of_count (by decide) (by decide) (by decide +kernel)
  have hf7 : f 7 = 11 := by unfold f; rw [hp7]
  rw [f_five, hf7]
  exact ⟨by decide, by decide, by decide⟩

lemma iter_f_strictMono {p : ℕ} (hp : 5 ≤ p) :
    (∀ k : ℕ, 5 ≤ f^[k] p) ∧ StrictMono (fun k : ℕ => f^[k] p) := by
  have hge5 : ∀ k : ℕ, 5 ≤ f^[k] p := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := add_two_le_f_of_five_le ih
      omega
  refine ⟨hge5, strictMono_nat_of_lt_succ ?_⟩
  intro k
  rw [Function.iterate_succ_apply']
  have := add_two_le_f_of_five_le (hge5 k)
  omega

theorem infinite_S_of_exists_infinite_orbit
    (horb : ∃ p : ℕ, 5 ≤ p ∧ ∀ k : ℕ, (f^[k] p).Prime) : S.Infinite := by
  obtain ⟨p, hp5, hall⟩ := horb
  have hsm : StrictMono (fun k : ℕ => f^[k] p) := (iter_f_strictMono hp5).2
  have hinf_range : (Set.range (fun k : ℕ => f^[k] p)).Infinite :=
    Set.infinite_range_of_injective hsm.injective
  apply hinf_range.mono
  rintro x ⟨k, rfl⟩
  dsimp [S]
  have h0 : (f^[k] p).Prime := hall k
  have h1 : (f (f^[k] p)).Prime := by
    rw [← Function.iterate_succ_apply' f k p]; exact hall (k + 1)
  have h2 : (f (f (f^[k] p))).Prime := by
    rw [← Function.iterate_succ_apply' f k p, ← Function.iterate_succ_apply' f (k + 1) p]
    exact hall (k + 2)
  have h3 : (f (f (f (f^[k] p)))).Prime := by
    rw [← Function.iterate_succ_apply' f k p, ← Function.iterate_succ_apply' f (k + 1) p,
      ← Function.iterate_succ_apply' f (k + 2) p]
    exact hall (k + 3)
  have h4 : (f (f (f (f (f^[k] p))))).Prime := by
    rw [← Function.iterate_succ_apply' f k p, ← Function.iterate_succ_apply' f (k + 1) p,
      ← Function.iterate_succ_apply' f (k + 2) p, ← Function.iterate_succ_apply' f (k + 3) p]
    exact hall (k + 4)
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **Zhi-Wei Sun's Length-3 Prime-Chain Conjecture (`OEIS A235925`)**: there are infinitely many
primes `p ≥ 13` such that `p`, `f p`, and `f (f p)` are all prime. -/
def H1 : Prop :=
  {p : ℕ | 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime}.Infinite

/-- **Iterated `f ∘ f` Chain Extension under Finite Orbits**: assuming `A235925` is infinite and no
prime `p ≥ 5` has an infinite prime orbit under `f`, infinitely many length-3 chains `p ≥ 13`
(satisfying our unconditional `4p + 6 ≤ f (f p)` bound and mod-`6` golden-mean shift constraint
`¬(p % 6 = 5 ∧ f p % 6 = 5) ∧ ¬(f p % 6 = 5 ∧ f (f p) % 6 = 5)`) map under `f ∘ f` into another
length-3 chain (`(f (f (f p))).Prime ∧ (f (f (f (f p)))).Prime`). -/
def H2 : Prop :=
  {p : ℕ | 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
      4 * p + 6 ≤ f (f p) ∧
      ¬ (p % 6 = 5 ∧ f p % 6 = 5) ∧ ¬ (f p % 6 = 5 ∧ f (f p) % 6 = 5)}.Infinite →
    (∀ p : ℕ, 5 ≤ p → ∃ k : ℕ, ¬ (f^[k] p).Prime) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ 13 ≤ p ∧
      p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
      (f (f (f p))).Prime ∧ (f (f (f (f p)))).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235935.main := by
  intro hA235925 hExtend
  by_cases horb : ∃ p : ℕ, 5 ≤ p ∧ ∀ k : ℕ, (f^[k] p).Prime
  · exact infinite_S_of_exists_infinite_orbit horb
  · push Not at horb
    have hEnriched :
        {p : ℕ | 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
          4 * p + 6 ≤ f (f p) ∧
          ¬ (p % 6 = 5 ∧ f p % 6 = 5) ∧ ¬ (f p % 6 = 5 ∧ f (f p) % 6 = 5)}.Infinite := by
      apply hA235925.mono
      rintro p ⟨hp13, hp, hfp, hffp⟩
      have hfp5 : 5 ≤ f p := by
        have := add_two_le_f_of_five_le (by omega : 5 ≤ p)
        omega
      exact ⟨hp13, hp, hfp, hffp, (four_iter_growth (by omega)).1,
        no_consecutive_five_mod_six hp (by omega) hfp,
        no_consecutive_five_mod_six hfp hfp5 hffp⟩
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨p, hpB, _, hp, hfp, hffp, h3p, h4p⟩ := hExtend hEnriched horb (B + 1)
    have hpS : p ∈ S := ⟨hp, hfp, hffp, h3p, h4p⟩
    have hle : p ≤ B := hB hpS
    omega

end OMA.R_oeis_a235935_R1
