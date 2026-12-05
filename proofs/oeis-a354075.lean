import OMAStatements.S_oeis_a354075

namespace OMA.S_oeis_a354075

private theorem fs_as_sum (n : ℕ) :
    factorSum n = n.factorization.sum (fun p e => p * e) := by
  simp [factorSum, Finsupp.sum, Nat.support_factorization]

private theorem fs_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    factorSum (a * b) = factorSum a + factorSum b := by
  simp only [fs_as_sum, Nat.factorization_mul ha hb]
  apply Finsupp.sum_add_index
  · intros
    simp
  · intros
    simp [Nat.mul_add]

private theorem fs_prime {p : ℕ} (hp : p.Prime) : factorSum p = p := by
  simp [factorSum, hp.primeFactors, hp.factorization_self]

private theorem fs_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    factorSum (p ^ e) = p * e := by
  simp [factorSum, Nat.primeFactors_prime_pow he hp, Nat.factorization_pow, hp.factorization_self]

private theorem fs_bounds (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ factorSum n ∧ factorSum n ≤ n := by
  revert hn
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  obtain ⟨b, hb⟩ := hd
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hb
    omega
  by_cases hb1 : b = 1
  · subst b
    simp only [mul_one] at hb
    subst n
    rw [fs_prime hp]
    exact ⟨hp.two_le, le_rfl⟩
  have hb2 : 2 ≤ b := by omega
  have hpb : b < p * b := by
    have := mul_lt_mul_of_pos_right hp.one_lt (show 0 < b by omega)
    simpa using this
  have hb_lt : b < n := by
    rw [hb]
    exact hpb
  obtain ⟨hlo, hhi⟩ := ih b hb_lt hb2
  have hsum : p + b ≤ p * b := by
    by_cases h : p ≤ b
    · have h' := Nat.mul_le_mul_right b hp.two_le
      omega
    · have h' := Nat.mul_le_mul_left p hb2
      omega
  rw [hb, fs_mul hp.ne_zero hb0, fs_prime hp]
  omega

private theorem pow_gt (p e : ℕ) (hp : 2 ≤ p) : e < p ^ e :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp e)

private theorem prefix_bound (a : ℕ → ℕ) (N : ℕ) :
    ∃ M : ℕ, 3 ≤ M ∧ ∀ j ≤ N, a j ≤ M := by
  induction N with
  | zero =>
    refine ⟨max 3 (a 0), le_max_left _ _, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    exact le_max_right _ _
  | succ N ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨max M (a (N + 1)), hM.trans (le_max_left _ _), ?_⟩
    intro j hj
    by_cases hj' : j ≤ N
    · exact (h j hj').trans (le_max_left _ _)
    · have : j = N + 1 := by omega
      subst j
      exact le_max_right _ _

private theorem not_dvd_of_coprime {p x y : ℕ} (hp : p.Prime)
    (h : x.Coprime y) (hx : p ∣ x) : ¬ p ∣ y := by
  intro hy
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hx, hy⟩) h

private theorem choices_nonempty (a : ℕ → ℕ) (i : ℕ)
    (h0 : 2 ≤ a i) (h1 : 2 ≤ a (i + 1))
    (hc : (factorSum (a i)).Coprime (factorSum (a (i + 1)))) :
    (nextChoices a i).Nonempty := by
  obtain ⟨M, hM, hbound⟩ := prefix_bound a (i + 1)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd
    (n := factorSum (a i)) (by have := (fs_bounds _ h0).1; omega)
  obtain ⟨q, hqM, hq⟩ := Nat.exists_infinite_primes (M + 1)
  have hqgt : M < q := by omega
  have hqpow := pow_gt r q hr.two_le
  have hqnot : ¬ q ∣ factorSum (a (i + 1)) := by
    intro hd
    have := Nat.le_of_dvd (show 0 < factorSum (a (i + 1)) by have := (fs_bounds _ h1).1; omega) hd
    have := (fs_bounds _ h1).2
    have := hbound (i + 1) (le_refl _)
    omega
  have hrnot := not_dvd_of_coprime hr hc hrd
  refine ⟨r ^ q, ?_⟩
  change 2 ≤ r ^ q ∧ (∀ j ≤ i + 1, r ^ q ≠ a j) ∧ _ ∧ _
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j hj heq
    have := hbound j hj
    omega
  · rw [fs_pow hr hq.ne_zero, Nat.coprime_mul_iff_left]
    exact ⟨hr.coprime_iff_not_dvd.mpr hrnot, hq.coprime_iff_not_dvd.mpr hqnot⟩
  · rw [fs_pow hr hq.ne_zero]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, ⟨q, rfl⟩, hrd⟩

private noncomputable def stage : ℕ → (ℕ → ℕ)
  | 0 => fun j => if j = 0 then 2 else 3
  | i + 1 =>
    let a := stage i
    fun j => if j = i + 2 then sInf (nextChoices a i) else a j

private noncomputable def greedy (j : ℕ) : ℕ := stage j j

private theorem stage_stable (i j : ℕ) (hj : j ≤ i + 1) :
    stage (i + 1) j = stage i j := by
  simp [stage, show j ≠ i + 2 by omega]

private theorem stage_agree (i j : ℕ) (hj : j ≤ i + 1) :
    stage i j = greedy j := by
  induction i generalizing j with
  | zero =>
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  | succ i ih =>
    by_cases h : j = i + 2
    · subst j
      exact (stage_stable (i + 1) (i + 2) (by omega)).symm
    · have hle : j ≤ i + 1 := by omega
      exact (stage_stable i j hle).trans (ih j hle)

private theorem stage_choices (i : ℕ) : nextChoices (stage i) i = nextChoices greedy i := by
  ext m
  simp only [nextChoices, Set.mem_setOf_eq]
  rw [stage_agree i i (by omega), stage_agree i (i + 1) (le_refl _)]
  constructor
  · rintro ⟨h, hf, hc, hd⟩
    refine ⟨h, ?_, hc, hd⟩
    intro j hj
    rw [← stage_agree i j hj]
    exact hf j hj
  · rintro ⟨h, hf, hc, hd⟩
    refine ⟨h, ?_, hc, hd⟩
    intro j hj
    rw [stage_agree i j hj]
    exact hf j hj

private theorem greedy_step (i : ℕ) : greedy (i + 2) = sInf (nextChoices greedy i) := by
  calc
    greedy (i + 2) = stage (i + 1) (i + 2) := stage_stable (i + 1) (i + 2) (by omega)
    _ = sInf (nextChoices (stage i) i) := by simp [stage]
    _ = _ := by rw [stage_choices]

private theorem greedy_zero : greedy 0 = 2 := rfl
private theorem greedy_one : greedy 1 = 3 := rfl

private theorem least_of_pair (i : ℕ) (h0 : 2 ≤ greedy i) (h1 : 2 ≤ greedy (i + 1))
    (hc : (factorSum (greedy i)).Coprime (factorSum (greedy (i + 1)))) :
    IsLeast (nextChoices greedy i) (greedy (i + 2)) := by
  rw [greedy_step]
  refine ⟨Nat.sInf_mem (choices_nonempty greedy i h0 h1 hc), ?_⟩
  intro m hm
  exact Nat.sInf_le hm

private theorem greedy_good (i : ℕ) :
    2 ≤ greedy i ∧ 2 ≤ greedy (i + 1) ∧
    (factorSum (greedy i)).Coprime (factorSum (greedy (i + 1))) ∧
    IsLeast (nextChoices greedy i) (greedy (i + 2)) := by
  induction i with
  | zero =>
    have h0 : 2 ≤ greedy 0 := by rw [greedy_zero]
    have h1 : 2 ≤ greedy (0 + 1) := by change 2 ≤ greedy 1; rw [greedy_one] <;> decide
    have hc : (factorSum (greedy 0)).Coprime (factorSum (greedy (0 + 1))) := by
      change (factorSum (greedy 0)).Coprime (factorSum (greedy 1))
      rw [greedy_zero, greedy_one]
      rw [fs_prime Nat.prime_two, fs_prime (by decide : Nat.Prime 3)] <;> decide
    exact ⟨h0, h1, hc, least_of_pair 0 h0 h1 hc⟩
  | succ i ih =>
    obtain ⟨h0, h1, hc, hl⟩ := ih
    have hh : greedy (i + 2) ∈ nextChoices greedy i := hl.1
    change 2 ≤ greedy (i + 2) ∧ (∀ j ≤ i + 1, greedy (i + 2) ≠ greedy j) ∧ _ ∧ _ at hh
    obtain ⟨h2, hf, hc2, hd⟩ := hh
    exact ⟨h1, h2, hc2.symm, least_of_pair (i + 1) h1 h2 hc2.symm⟩

private theorem gmin (i : ℕ) : IsLeast (nextChoices greedy i) (greedy (i + 2)) :=
  (greedy_good i).2.2.2

private theorem gbound (i : ℕ) : 2 ≤ greedy i := (greedy_good i).1
private theorem fbound (i : ℕ) : 2 ≤ factorSum (greedy i) ∧ factorSum (greedy i) ≤ greedy i :=
  fs_bounds _ (gbound i)
private theorem gadj (i : ℕ) : (factorSum (greedy i)).Coprime (factorSum (greedy (i + 1))) :=
  (greedy_good i).2.2.1

private theorem gmem (i : ℕ) :
    2 ≤ greedy (i + 2) ∧ (∀ j ≤ i + 1, greedy (i + 2) ≠ greedy j) ∧
    (factorSum (greedy (i + 2))).Coprime (factorSum (greedy (i + 1))) ∧
    ¬ (factorSum (greedy (i + 2))).Coprime (factorSum (greedy i)) := (gmin i).1

private theorem greedy_ne {i j : ℕ} (hij : i < j) : greedy j ≠ greedy i := by
  by_cases hj : j ≤ 1
  · have : i = 0 := by omega
    have : j = 1 := by omega
    subst i
    subst j
    rw [greedy_zero, greedy_one] <;> decide
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
    subst j
    exact (gmem k).2.1 i (by omega)

private theorem greedy_inj : Function.Injective greedy := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (greedy_ne hij h.symm)
  · exact hij
  · exact False.elim (greedy_ne hij h)

private theorem eventual_large (B : ℕ) : ∃ N : ℕ, ∀ i, N ≤ i → B < greedy i := by
  have hf : {i : ℕ | greedy i ≤ B}.Finite := by
    exact (Set.finite_le_nat B).preimage (f := greedy) greedy_inj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N + 1, ?_⟩
  intro i hi
  by_contra hn
  have hle : greedy i ≤ B := by omega
  have h' : i ≤ N := hN (show i ∈ {i : ℕ | greedy i ≤ B} from hle)
  omega

private theorem small_choice (i m : ℕ) (hm : 2 ≤ m)
    (hnew : ∀ j ≤ i + 1, m ≠ greedy j)
    (hc : (factorSum m).Coprime (factorSum (greedy (i + 1))))
    (hd : ¬ (factorSum m).Coprime (factorSum (greedy i))) : greedy (i + 2) ≤ m :=
  (gmin i).2 (show m ∈ nextChoices greedy i from ⟨hm, hnew, hc, hd⟩)

private theorem overlap (i : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ∣ factorSum (greedy i) ∧ r ∣ factorSum (greedy (i + 2)) := by
  exact Nat.Prime.not_coprime_iff_dvd.mp (fun h => (gmem i).2.2.2 h.symm)

private theorem even_candidate (N M i r e : ℕ)
    (hN : ∀ j, N ≤ j → ¬ 2 ∣ factorSum (greedy j))
    (hM : ∀ j ≤ N + 1, greedy j ≤ M)
    (hi : N ≤ i) (hr : r.Prime) (hrd : r ∣ factorSum (greedy i))
    (he : 0 < e) (hbig : M < r ^ (2 ^ e)) (hM2 : 3 ≤ M) :
    greedy (i + 2) ≤ r ^ (2 ^ e) := by
  have hpow : 2 ^ e ≠ 0 := by positivity
  have hfs := fs_pow hr hpow
  have htwo : 2 ∣ factorSum (r ^ (2 ^ e)) := by
    rw [hfs]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, e = k + 1 := ⟨e - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨r * 2 ^ k, by ring⟩
  have hrc := hr.coprime_iff_not_dvd.mpr (not_dvd_of_coprime hr (gadj i) hrd)
  have h2c := Nat.prime_two.coprime_iff_not_dvd.mpr (hN (i + 1) (by omega))
  apply small_choice i (r ^ (2 ^ e)) (by omega)
  · intro j hj heq
    by_cases hjN : j ≤ N + 1
    · have := hM j hjN
      omega
    · exact hN j (by omega) (heq ▸ htwo)
  · rw [hfs, Nat.coprime_mul_iff_left]
    exact ⟨hrc, h2c.pow_left e⟩
  · rw [hfs]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, ⟨2 ^ e, rfl⟩, hrd⟩

private theorem even_recurrent (N : ℕ) : ∃ i, N ≤ i ∧ 2 ∣ factorSum (greedy i) := by
  by_contra! hN
  obtain ⟨M, hM3, hM⟩ := prefix_bound greedy (N + 1)
  let K : ℕ := 2 ^ (M + 1)
  let C : ℕ := M ^ K
  have hK : M < K := by
    dsimp [K]
    have h := Nat.lt_two_pow_self (n := M + 1)
    omega
  have hC : M ≤ C := by
    dsimp [C]
    exact Nat.le_pow (by omega : 0 < K)
  have hsmall (r : ℕ) (hr : r.Prime) (hrM : r ≤ M) :
      M < r ^ K ∧ r ^ K ≤ C := by
    exact ⟨lt_trans hK (pow_gt r K hr.two_le), Nat.pow_le_pow_left hrM K⟩
  have cap (j : ℕ) : ∀ q, q.Prime → q ∣ factorSum (greedy j) → q ≤ C := by
    refine Nat.strong_induction_on j ?_
    intro j ih q hq hqd
    by_cases hj : j ≤ N + 1
    · have hqle := Nat.le_of_dvd (show 0 < factorSum (greedy j) by have := (fbound j).1; omega) hqd
      exact hqle.trans ((fbound j).2.trans ((hM j hj).trans hC))
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, j = i + 2 := ⟨j - 2, by omega⟩
      subst j
      obtain ⟨r, hr, hrd, hr2⟩ := overlap i
      have hrC : r ≤ C := ih i (by omega) r hr hrd
      by_contra! hqC
      have hql := Nat.le_of_dvd (show 0 < factorSum (greedy (i + 2)) by have := (fbound (i + 2)).1; omega) hqd
      have hqg := hql.trans (fbound (i + 2)).2
      by_cases hrM : r ≤ M
      · obtain ⟨hbig, hlim⟩ := hsmall r hr hrM
        have hh := even_candidate N M i r (M + 1) hN hM (by omega) hr hrd (by omega) hbig hM3
        change greedy (i + 2) ≤ r ^ K at hh
        omega
      · have hbig : M < r ^ (2 ^ (1 : ℕ)) := by
          change M < r ^ 2
          have hh := Nat.le_pow (a := r) (b := 2) (by decide)
          omega
        have hh := even_candidate N M i r 1 hN hM (by omega) hr hrd (by decide) hbig hM3
        change greedy (i + 2) ≤ r ^ 2 at hh
        have hrq : r.Coprime q := hr.coprime_iff_not_dvd.mpr (by
          intro hd
          have h := (Nat.dvd_prime hq).mp hd
          have hr2le := hr.two_le
          rcases h with h | h <;> omega)
        have hprod := hrq.mul_dvd_of_dvd_of_dvd hr2 hqd
        have hprodle := (Nat.le_of_dvd (show 0 < factorSum (greedy (i + 2)) by have := (fbound (i + 2)).1; omega) hprod).trans (fbound (i + 2)).2
        have hlt : r * r < r * q := mul_lt_mul_of_pos_left (by omega) hr.pos
        simp only [pow_two] at hh
        omega
  obtain ⟨T, hT⟩ := eventual_large (max C (C ^ 2))
  let i := max N T
  have hiN : N ≤ i := le_max_left _ _
  have hiT : T ≤ i + 2 := by dsimp [i]; have := le_max_right N T; omega
  obtain ⟨r, hr, hrd, hr2⟩ := overlap i
  have hrC := cap i r hr hrd
  have hg := hT (i + 2) hiT
  by_cases hrM : r ≤ M
  · obtain ⟨hbig, hlim⟩ := hsmall r hr hrM
    have hh := even_candidate N M i r (M + 1) hN hM hiN hr hrd (by omega) hbig hM3
    change greedy (i + 2) ≤ r ^ K at hh
    exact (not_lt_of_ge (hh.trans (hlim.trans (le_max_left _ _)))) hg
  · have hbig : M < r ^ (2 ^ (1 : ℕ)) := by
      change M < r ^ 2
      have hh := Nat.le_pow (a := r) (b := 2) (by decide)
      omega
    have hh := even_candidate N M i r 1 hN hM hiN hr hrd (by decide) hbig hM3
    change greedy (i + 2) ≤ r ^ 2 at hh
    have hlim := Nat.pow_le_pow_left hrC 2
    exact (not_lt_of_ge (hh.trans (hlim.trans (le_max_right _ _)))) hg

private theorem prime_recurrent (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ i, N ≤ i ∧ p ∣ factorSum (greedy i) := by
  by_contra! hN
  obtain ⟨M, hM3, hM⟩ := prefix_bound greedy N
  let E : ℕ := p * 2 ^ (M + 1)
  let m : ℕ := 2 ^ E
  have hE : M < E := by
    have h := Nat.lt_two_pow_self (n := M + 1)
    have h' := Nat.mul_le_mul_right (2 ^ (M + 1)) (show 1 ≤ p by have := hp.two_le; omega)
    dsimp [E]
    omega
  have hm : M < m := lt_trans hE (pow_gt 2 E (by decide))
  have hfs : factorSum m = 2 * (p * 2 ^ (M + 1)) := by
    dsimp [m, E]
    exact fs_pow Nat.prime_two (Nat.mul_ne_zero hp.ne_zero (by positivity))
  have hpd : p ∣ factorSum m := by
    rw [hfs]
    exact ⟨2 * 2 ^ (M + 1), by ring⟩
  have h2d : 2 ∣ factorSum m := by rw [hfs]; exact ⟨_, rfl⟩
  have hnew : ∀ j : ℕ, m ≠ greedy j := by
    intro j hj
    by_cases hjN : j ≤ N
    · have := hM j hjN
      omega
    · exact hN j (by omega) (hj ▸ hpd)
  obtain ⟨T, hT⟩ := eventual_large m
  obtain ⟨i, hi, hid⟩ := even_recurrent (max N T)
  have hiN : N ≤ i := (le_max_left _ _).trans hi
  have hiT : T ≤ i := (le_max_right _ _).trans hi
  have h2c := Nat.prime_two.coprime_iff_not_dvd.mpr (not_dvd_of_coprime Nat.prime_two (gadj i) hid)
  have hpc := hp.coprime_iff_not_dvd.mpr (hN (i + 1) (by omega))
  have hcop : (factorSum m).Coprime (factorSum (greedy (i + 1))) := by
    rw [hfs, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨h2c, hpc, h2c.pow_left (M + 1)⟩
  have hnot := Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, h2d, hid⟩
  have hle := small_choice i m (by omega) (fun j _ => hnew j) hcop hnot
  exact (not_lt_of_ge hle) (hT (i + 2) (by omega))

private theorem prime_occurs (p : ℕ) (hp : p.Prime) : ∃ i, greedy i = p := by
  by_contra! h
  obtain ⟨T, hT⟩ := eventual_large p
  obtain ⟨i, hi, hd⟩ := prime_recurrent p hp T
  have hcop : (factorSum p).Coprime (factorSum (greedy (i + 1))) := by
    rw [fs_prime hp]
    exact hp.coprime_iff_not_dvd.mpr (not_dvd_of_coprime hp (gadj i) hd)
  have hnot : ¬ (factorSum p).Coprime (factorSum (greedy i)) := by
    rw [fs_prime hp]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_refl p, hd⟩
  have hle := small_choice i p hp.two_le (fun j _ => Ne.symm (h j)) hcop hnot
  exact (not_lt_of_ge hle) (hT (i + 2) (by omega))

private theorem coverage (m : ℕ) (hm : 2 ≤ m) : ∃ i, greedy i = m := by
  by_contra! h
  obtain ⟨T, hT⟩ := eventual_large m
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
    (n := factorSum m) (by have := (fs_bounds m hm).1; omega)
  obtain ⟨i, hi, hid⟩ := prime_recurrent p hp T
  have start : ¬ (factorSum m).Coprime (factorSum (greedy i)) :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hid⟩
  have persistent (k : ℕ) : ¬ (factorSum m).Coprime (factorSum (greedy (i + k))) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      intro hc
      have hc' : (factorSum m).Coprime (factorSum (greedy (i + k + 1))) := hc
      have hle := small_choice (i + k) m hm (fun j _ => Ne.symm (h j)) hc' ih
      exact (not_lt_of_ge hle) (hT (i + k + 2) (by omega))
  obtain ⟨M, hM3, hM⟩ := prefix_bound greedy i
  obtain ⟨q, hqgt, hq⟩ := Nat.exists_infinite_primes (max M (factorSum m) + 1)
  obtain ⟨j, hj⟩ := prime_occurs q hq
  have hji : i ≤ j := by
    by_contra! hn
    have hb := hM j (by omega)
    rw [hj] at hb
    have := le_max_left M (factorSum m)
    omega
  have hcop : (factorSum m).Coprime (factorSum (greedy j)) := by
    rw [hj, fs_prime hq]
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (show 0 < factorSum m by have := (fs_bounds m hm).1; omega) hd
    have := le_max_right M (factorSum m)
    omega
  have hbad := persistent (j - i)
  have hindex : i + (j - i) = j := by omega
  rw [hindex] at hbad
  exact hbad hcop

end OMA.S_oeis_a354075

open OMA.S_oeis_a354075 in
theorem OMA.solution : type_of% @OMA.S_oeis_a354075.main := by
  classical
  exact ⟨greedy, greedy_zero, greedy_one, gmin, coverage⟩
