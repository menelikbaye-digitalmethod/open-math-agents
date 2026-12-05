import OMAStatements.S_oeis_a277056

open scoped BigOperators

namespace OMA.A277056Proof

open OMA.S_oeis_a277056

/-! ### Base-`n` digit and repunit helpers -/

private def dig (n x i : ℕ) : ℕ := (x / n ^ i) % n

private lemma repunit_succ (n L : ℕ) : repunit n (L + 1) = repunit n L + n ^ L := by
  unfold repunit
  rw [Finset.sum_range_succ]

private lemma repunit_succ' (n L : ℕ) : repunit n (L + 1) = 1 + n * repunit n L := by
  unfold repunit
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']

private lemma repunit_mul_pred {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    (n - 1) * repunit n L = n ^ L - 1 := by
  induction L with
  | zero => simp [repunit]
  | succ k ih =>
    rw [repunit_succ, mul_add, ih]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    have h2 : (n - 1) * n ^ k = n ^ (k + 1) - n ^ k := by
      rw [pow_succ, Nat.mul_sub_right_distrib, one_mul, mul_comm]
    rw [h2]
    have h3 : n ^ k ≤ n ^ (k + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma repunit_eq_div {n : ℕ} (hn : 2 ≤ n) (L : ℕ) :
    (n ^ L - 1) / (n - 1) = repunit n L := by
  rw [← repunit_mul_pred (by omega) L, Nat.mul_div_cancel_left _ (by omega)]

private lemma repunit_split {n t L : ℕ} (ht : t ≤ L) :
    repunit n L = repunit n t + n ^ t * repunit n (L - t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  clear ht
  induction k with
  | zero => simp [repunit]
  | succ j ih =>
    rw [← Nat.add_assoc, repunit_succ, ih, repunit_succ, mul_add, ← pow_add]
    ring

private lemma repunit_lt_pow {n : ℕ} (hn : 2 ≤ n) (L : ℕ) :
    (n - 1) * repunit n L < n ^ L := by
  rw [repunit_mul_pred (by omega)]
  have : 1 ≤ n ^ L := Nat.one_le_pow L n (by omega)
  omega

private lemma mul_repunit_lt_pow {n r : ℕ} (hn : 2 ≤ n) (hr : r < n) (L : ℕ) :
    r * repunit n L < n ^ L :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : r ≤ n - 1)) (repunit_lt_pow hn L)

private lemma mem_digits_iff {n x d : ℕ} (hn : 2 ≤ n) (hx : 0 < x) :
    d ∈ Nat.digits n x ↔ ∃ i : ℕ, n ^ i ≤ x ∧ dig n x i = d := by
  induction x using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.digits_def' (by omega) hx, List.mem_cons]
    by_cases hdiv : m / n = 0
    · have hlt : m < n := (Nat.div_eq_zero_iff.mp hdiv).resolve_left (by omega)
      simp only [hdiv, Nat.digits_zero, List.not_mem_nil, or_false]
      constructor
      · intro h; subst h; exact ⟨0, by simpa using (by omega : 1 ≤ m), by simp [dig]⟩
      · rintro ⟨i, hle, hdig⟩
        cases i with
        | zero => simpa [dig] using hdig.symm
        | succ j =>
          have h1 : n ≤ n ^ (j + 1) := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
          omega
    · have hpos : 0 < m / n := Nat.pos_of_ne_zero hdiv
      have hlt_m : m / n < m := Nat.div_lt_self hx (by omega)
      rw [ih (m / n) hlt_m hpos]
      constructor
      · rintro (rfl | ⟨j, hle, hdig⟩)
        · exact ⟨0, by simpa using (by omega : 1 ≤ m), by simp [dig]⟩
        · refine ⟨j + 1, ?_, ?_⟩
          · rw [pow_succ, ← Nat.le_div_iff_mul_le (by omega)]
            exact hle
          · unfold dig at hdig ⊢
            rwa [pow_succ', ← Nat.div_div_eq_div_mul]
      · rintro ⟨i, hle, hdig⟩
        cases i with
        | zero => left; simpa [dig] using hdig.symm
        | succ j =>
          right
          refine ⟨j, ?_, ?_⟩
          · rw [pow_succ, ← Nat.le_div_iff_mul_le (by omega)] at hle
            exact hle
          · unfold dig at hdig ⊢
            rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hdig

private lemma dig_add_mul_pow_lt {n a b K i : ℕ} (hn : 2 ≤ n) (hb : b < n ^ K) (hi : i < K) :
    dig n (a * n ^ K + b) i = dig n b i := by
  unfold dig
  have hpow : n ^ K = n ^ i * n ^ (K - i) := by rw [← pow_add, show i + (K - i) = K by omega]
  have hge1 : 1 ≤ K - i := by omega
  have hdvd : n ∣ n ^ (K - i) := dvd_pow_self n (by omega)
  rcases hdvd with ⟨c, hc⟩
  rw [show a * n ^ K = n ^ i * (a * n ^ (K - i)) by rw [hpow]; ring,
    Nat.mul_add_div (Nat.pow_pos (by omega)), hc,
    show a * (n * c) = n * (a * c) by ring, Nat.mul_add_mod]

private lemma dig_add_mul_pow_ge {n a b K i : ℕ} (hn : 2 ≤ n) (hb : b < n ^ K) (hi : K ≤ i) :
    dig n (a * n ^ K + b) i = dig n a (i - K) := by
  unfold dig
  have hpow : n ^ i = n ^ K * n ^ (i - K) := by rw [← pow_add, show K + (i - K) = i by omega]
  rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm a (n ^ K), Nat.mul_add_div (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt hb, add_zero]

private lemma dig_repunit_mul {n r L i : ℕ} (hn : 2 ≤ n) (hr : r < n) (hi : i < L) :
    dig n (r * repunit n L) i = r := by
  rw [repunit_split (le_of_lt hi), mul_add, mul_left_comm, mul_comm (n ^ i), add_comm]
  rw [dig_add_mul_pow_ge hn (mul_repunit_lt_pow hn hr i) (le_refl i), Nat.sub_self]
  unfold dig
  rw [pow_zero, Nat.div_one]
  have hpos : 1 ≤ L - i := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
  rw [show L - i = k + 1 by omega, repunit_succ', mul_add, mul_one, mul_left_comm,
    add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma sum_dig_mul_pow {n x K : ℕ} (hn : 2 ≤ n) (hx : x < n ^ K) :
    ∑ i ∈ Finset.range K, dig n x i * n ^ i = x := by
  induction K generalizing x with
  | zero => simp at hx ⊢; omega
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hdiv : x / n < n ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hx
    have hstep : ∀ i ∈ Finset.range k,
        dig n x (i + 1) * n ^ (i + 1) = (dig n (x / n) i * n ^ i) * n := by
      intro i _
      unfold dig
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, ih hdiv]
    simp only [dig, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x n
    linarith

private lemma mod_pred_sum_dig {n x K : ℕ} (hn : 2 ≤ n) (hx : x < n ^ K) :
    x ≡ ∑ i ∈ Finset.range K, dig n x i [MOD n - 1] := by
  conv_lhs => rw [← sum_dig_mul_pow hn hx]
  have h1 : ∀ i : ℕ, n ^ i ≡ 1 [MOD n - 1] := by
    intro i
    have hmod : n ≡ 1 [MOD n - 1] := by
      have htmp : (n - 1) + 1 ≡ 1 [MOD n - 1] := by rw [Nat.ModEq, Nat.add_mod_left]
      rwa [show (n - 1) + 1 = n by omega] at htmp
    simpa [one_pow] using hmod.pow i
  have hsum : ∀ s : Finset ℕ,
      ∑ i ∈ s, dig n x i * n ^ i ≡ ∑ i ∈ s, dig n x i [MOD n - 1] := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [Nat.ModEq]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha1 : dig n x a * n ^ a ≡ dig n x a [MOD n - 1] := by
        simpa using (Nat.ModEq.refl (dig n x a)).mul (h1 a)
      exact ha1.add ih
  exact hsum (Finset.range K)

private lemma dig_sum_base {n K : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ) (hf : ∀ i < K, f i < n)
    {j : ℕ} (hj : j < K) :
    dig n (∑ i ∈ Finset.range K, f i * n ^ i) j = f j := by
  induction K generalizing j with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range k, f i * n ^ i < n ^ k := by
      have hle : ∑ i ∈ Finset.range k, f i * n ^ i ≤ ∑ i ∈ Finset.range k, (n - 1) * n ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_right _ (by have := hf i (by have := Finset.mem_range.mp hi; omega); omega)
      rw [← Finset.mul_sum] at hle
      exact lt_of_le_of_lt hle (repunit_lt_pow hn k)
    by_cases hjk : j < k
    · rw [add_comm, dig_add_mul_pow_lt hn hlt hjk]
      exact ih (fun i hi => hf i (by omega)) hjk
    · have hjeq : j = k := by omega
      subst hjeq
      rw [add_comm, dig_add_mul_pow_ge hn hlt (le_refl j), Nat.sub_self]
      unfold dig
      rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hf j (by omega))]

private lemma dig_complement {n t x i : ℕ} (hn : 2 ≤ n) (hx : x < n ^ t) (hi : i < t) :
    dig n (n ^ t - 1 - x) i = n - 1 - dig n x i := by
  have hsum : ∑ j ∈ Finset.range t, (n - 1 - dig n x j) * n ^ j = n ^ t - 1 - x := by
    have hadd : ∑ j ∈ Finset.range t, (n - 1 - dig n x j) * n ^ j +
        ∑ j ∈ Finset.range t, dig n x j * n ^ j = (n - 1) * repunit n t := by
      rw [← Finset.sum_add_distrib]
      unfold repunit
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hd : dig n x j < n := Nat.mod_lt _ (by omega)
      rw [← add_mul, show n - 1 - dig n x j + dig n x j = n - 1 by omega]
    rw [sum_dig_mul_pow hn hx, repunit_mul_pred (by omega)] at hadd
    omega
  rw [← hsum]
  exact dig_sum_base hn _ (fun j _ => by omega) hi

/-! ### Explicit candidate `Q0 m` and upper bound -/

private def q0Dig (m j : ℕ) : ℕ :=
  if j = m - 1 then 1
  else if j = m - 2 then 0
  else m - 1 - j

private def Q0Sub1 (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, q0Dig m j * (2 * m) ^ j

private def Q0 (m : ℕ) : ℕ := Q0Sub1 m + 1

private lemma q0Dig_lt {m j : ℕ} (hm : 3 ≤ m) (hj : j < m) : q0Dig m j < 2 * m := by
  unfold q0Dig
  split_ifs <;> omega

private lemma Q0Sub1_lt {m : ℕ} (hm : 3 ≤ m) : Q0Sub1 m < (2 * m) ^ m := by
  unfold Q0Sub1
  have hle : ∑ j ∈ Finset.range m, q0Dig m j * (2 * m) ^ j ≤
      ∑ j ∈ Finset.range m, (2 * m - 1) * (2 * m) ^ j := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.mul_le_mul_right _ (by have := q0Dig_lt hm (Finset.mem_range.mp hj); omega)
  rw [← Finset.mul_sum] at hle
  exact lt_of_le_of_lt hle (repunit_lt_pow (by omega) m)

private lemma Q0Sub1_ge {m : ℕ} (hm : 3 ≤ m) : (2 * m) ^ (m - 1) ≤ Q0Sub1 m := by
  unfold Q0Sub1
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun j => q0Dig m j * (2 * m) ^ j)
    (fun _ _ => Nat.zero_le _) hmem
  simpa [q0Dig] using hle

private lemma Q0_lt_top {m : ℕ} (hm : 3 ≤ m) :
    Q0 m < (2 * m) ^ (m - 1) + (2 * m) ^ (m - 2) := by
  unfold Q0 Q0Sub1
  have hsplit : Finset.range m =
      insert (m - 1) (insert (m - 2) (Finset.range (m - 2))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert Finset.notMem_range_self]
  simp only [q0Dig, ↓reduceIte, show m - 2 ≠ m - 1 by omega, one_mul, zero_mul, zero_add]
  have htail : ∑ j ∈ Finset.range (m - 2), (m - 1 - j) * (2 * m) ^ j + 1 < (2 * m) ^ (m - 2) := by
    have hle : ∑ j ∈ Finset.range (m - 2), (m - 1 - j) * (2 * m) ^ j ≤
        ∑ j ∈ Finset.range (m - 2), (m - 1) * (2 * m) ^ j := by
      apply Finset.sum_le_sum; intro j _; exact Nat.mul_le_mul_right _ (by omega)
    rw [← Finset.mul_sum] at hle
    have hrep := repunit_mul_pred (n := 2 * m) (by omega) (m - 2)
    have h1 : 1 ≤ (2 * m) ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : (m - 1) * repunit (2 * m) (m - 2) + 1 < (2 * m - 1) * repunit (2 * m) (m - 2) := by
      have hrpos : 1 ≤ repunit (2 * m) (m - 2) := by
        unfold repunit
        have h0 : 0 ∈ Finset.range (m - 2) := Finset.mem_range.mpr (by omega)
        have := Finset.single_le_sum (f := fun i => (2 * m) ^ i) (fun _ _ => Nat.zero_le _) h0
        simpa using this
      zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega] at hrpos ⊢
      nlinarith
    unfold repunit at hrep h2
    omega
  have hsum_eq : ∑ j ∈ Finset.range (m - 2),
      (if j = m - 1 then 1 else if j = m - 2 then 0 else m - 1 - j) * (2 * m) ^ j =
      ∑ j ∈ Finset.range (m - 2), (m - 1 - j) * (2 * m) ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    simp [show j ≠ m - 1 by omega, show j ≠ m - 2 by omega]
  rw [hsum_eq]
  omega

private lemma dig_Q0Sub1 {m j : ℕ} (hm : 3 ≤ m) (hj : j < m) :
    dig (2 * m) (Q0Sub1 m) j = q0Dig m j :=
  dig_sum_base (by omega) (q0Dig m) (fun i hi => q0Dig_lt hm hi) hj

private lemma K_eq_mul_Q0 {m : ℕ} (hm : 3 ≤ m) :
    (2 * m - 2) * (2 * m) ^ (m - 1) + (2 * m) ^ (m - 2) +
      ((2 * m) ^ m - 1) / (2 * m - 1) + m - 1 = (2 * m - 1) * Q0 m := by
  set n := 2 * m
  have hn : 6 ≤ n := by omega
  rw [repunit_eq_div (by omega)]
  -- Compute (n - 1) * Q0Sub1 m via telescoping!
  have htail_tel :
      (n - 1) * (∑ j ∈ Finset.range (m - 2), (m - 1 - j) * n ^ j) + (m - 1) =
        n ^ (m - 2) + repunit n (m - 1) - 1 := by
    have hgen : ∀ k : ℕ, 1 ≤ k →
        (n - 1) * (∑ j ∈ Finset.range k, (k + 1 - j) * n ^ j) + (k + 1) =
          n ^ k + repunit n (k + 1) - 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero =>
          simp [repunit]
          omega
        | succ r' =>
          have ihr := ih (by omega)
          rw [Finset.sum_range_succ']
          have hshift : ∑ j ∈ Finset.range (r' + 1), (r' + 1 + 1 + 1 - (j + 1)) * n ^ (j + 1) =
              n * ∑ j ∈ Finset.range (r' + 1), (r' + 1 + 1 - j) * n ^ j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_succ', show r' + 1 + 1 + 1 - (j + 1) = r' + 1 + 1 - j by omega]
            ring
          rw [hshift, Nat.sub_zero, pow_zero, mul_one, mul_add]
          rw [show (n - 1) * (n * ∑ j ∈ Finset.range (r' + 1), (r' + 1 + 1 - j) * n ^ j) =
              n * ((n - 1) * ∑ j ∈ Finset.range (r' + 1), (r' + 1 + 1 - j) * n ^ j) by ring]
          have hrep1 : repunit n (r' + 1 + 1 + 1) = 1 + n * repunit n (r' + 1 + 1) :=
            repunit_succ' n _
          have hpow1 : n ^ (r' + 1 + 1) = n * n ^ (r' + 1) := pow_succ' n _
          have h1 : 1 ≤ repunit n (r' + 1 + 1) := by
            rw [repunit_succ']; omega
          have h2 : 1 ≤ n ^ (r' + 1) + repunit n (r' + 1 + 1) := by omega
          rw [hrep1, hpow1]
          zify [h1, h2, show 1 ≤ n by omega, show 1 ≤ n * n ^ (r' + 1) + (1 + n * repunit n (r' + 1 + 1)) by omega] at ihr ⊢
          push_cast
          linear_combination (n : ℤ) * ihr
    have h := hgen (m - 2) (by omega)
    rwa [show m - 2 + 1 = m - 1 by omega] at h
  -- Expand Q0 m = n^(m-1) + sum_{j < m-2} (m-1-j)*n^j + 1
  have hQ0 : Q0 m = n ^ (m - 1) + (∑ j ∈ Finset.range (m - 2), (m - 1 - j) * n ^ j) + 1 := by
    unfold Q0 Q0Sub1
    have hsplit : Finset.range m =
        insert (m - 1) (insert (m - 2) (Finset.range (m - 2))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert Finset.notMem_range_self]
    simp only [q0Dig, ↓reduceIte, show m - 2 ≠ m - 1 by omega, one_mul, zero_mul, zero_add]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    simp only [show j ≠ m - 1 by omega, show j ≠ m - 2 by omega, ↓reduceIte]
    rfl
  rw [hQ0]
  have hrep_m : repunit n m = repunit n (m - 1) + n ^ (m - 1) := by
    have := repunit_succ n (m - 1)
    rwa [show m - 1 + 1 = m by omega] at this
  have h1 : 1 ≤ repunit n (m - 1) := by
    have := repunit_succ' n (m - 2)
    rw [show m - 2 + 1 = m - 1 by omega] at this
    omega
  rw [hrep_m]
  have hnm : (n : ℤ) = 2 * (m : ℤ) := by dsimp only [n]; push_cast; ring
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ m by omega,
    show 1 ≤ n ^ (m - 2) + repunit n (m - 1) by omega,
    show 1 ≤ (n - 2) * n ^ (m - 1) + n ^ (m - 2) + (repunit n (m - 1) + n ^ (m - 1)) + m by omega] at htail_tel ⊢
  linarith

private lemma upper_bound_pandigital {m L : ℕ} (hm : 3 ≤ m) (hL : m + 1 ≤ L) :
    IsPandigital (2 * m) (((2 * m - 1) * Q0 m) * repunit (2 * m) L) := by
  set n := 2 * m
  have hn : 6 ≤ n := by omega
  intro d hd
  have hQ0_pos : 1 ≤ Q0 m := by unfold Q0; omega
  have hQ0_lt : Q0 m < n ^ m := by
    have h1 : Q0 m < n ^ (m - 1) + n ^ (m - 2) := Q0_lt_top hm
    have h2 : n ^ (m - 1) + n ^ (m - 2) < n ^ m := by
      have : n ^ m = n * n ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      have : n ^ (m - 2) ≤ n ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 0 < n ^ (m - 1) := Nat.pow_pos (by omega)
      nlinarith
    omega
  have hprod : ((n - 1) * Q0 m) * repunit n L =
      Q0Sub1 m * n ^ L + ((n ^ L - n ^ m) + (n ^ m - 1 - Q0Sub1 m)) := by
    have h1 : ((n - 1) * Q0 m) * repunit n L = Q0 m * (n ^ L - 1) := by
      rw [mul_comm (n - 1) (Q0 m), mul_assoc, repunit_mul_pred (by omega)]
    rw [h1]
    have hpowL : n ^ m ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have h1L : 1 ≤ n ^ L := Nat.one_le_pow _ _ (by omega)
    have h1m : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega)
    have hQsub : Q0Sub1 m ≤ n ^ m - 1 := by have hlt : Q0Sub1 m < n ^ m := Q0Sub1_lt hm; omega
    unfold Q0
    zify [hpowL, h1L, h1m, hQsub]
    ring
  have hbot_lt : (n ^ L - n ^ m) + (n ^ m - 1 - Q0Sub1 m) < n ^ L := by
    have hpowL : n ^ m ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have h1m : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega)
    omega
  have hM_pos : 0 < ((n - 1) * Q0 m) * repunit n L := by
    rw [hprod]
    have : 0 < Q0Sub1 m := lt_of_lt_of_le (Nat.pow_pos (by omega)) (Q0Sub1_ge hm)
    have : 0 < n ^ L := Nat.pow_pos (by omega)
    positivity
  rw [mem_digits_iff (by omega) hM_pos]
  by_cases hdm : d < m
  · -- Find position j < m where q0Dig m j = d
    obtain ⟨j, hj, hjd⟩ : ∃ j < m, q0Dig m j = d := by
      by_cases h0 : d = 0
      · exact ⟨m - 2, by omega, by simp [q0Dig, h0, show m - 2 ≠ m - 1 by omega]⟩
      · by_cases h1 : d = 1
        · exact ⟨m - 1, by omega, by simp [q0Dig, h1]⟩
        · exact ⟨m - 1 - d, by omega, by
            unfold q0Dig
            rw [if_neg (by omega), if_neg (by omega)]
            omega⟩
    refine ⟨L + j, ?_, ?_⟩
    · rw [hprod]
      calc n ^ (L + j) ≤ n ^ (L + (m - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = n ^ (m - 1) * n ^ L := by rw [pow_add, mul_comm]
        _ ≤ Q0Sub1 m * n ^ L := Nat.mul_le_mul_right _ (Q0Sub1_ge hm)
        _ ≤ Q0Sub1 m * n ^ L + ((n ^ L - n ^ m) + (n ^ m - 1 - Q0Sub1 m)) := Nat.le_add_right _ _
    · rw [hprod, dig_add_mul_pow_ge (by omega) hbot_lt (by omega), Nat.add_sub_cancel_left,
        dig_Q0Sub1 hm hj, hjd]
  · -- Complement digit d' = n - 1 - d < m appears at position j < m
    set d' := n - 1 - d
    have hd' : d' < m := by omega
    obtain ⟨j, hj, hjd'⟩ : ∃ j < m, q0Dig m j = d' := by
      by_cases h0 : d' = 0
      · exact ⟨m - 2, by omega, by simp [q0Dig, h0, show m - 2 ≠ m - 1 by omega]⟩
      · by_cases h1 : d' = 1
        · exact ⟨m - 1, by omega, by simp [q0Dig, h1]⟩
        · exact ⟨m - 1 - d', by omega, by
            unfold q0Dig
            rw [if_neg (by omega), if_neg (by omega)]
            omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [hprod]
      have h1 : n ^ j ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ Q0Sub1 m := le_trans (Nat.one_le_pow _ _ (by omega)) (Q0Sub1_ge hm)
      calc n ^ j ≤ 1 * n ^ L := by simpa using h1
        _ ≤ Q0Sub1 m * n ^ L := Nat.mul_le_mul_right _ h2
        _ ≤ _ := Nat.le_add_right _ _
    · rw [hprod, dig_add_mul_pow_lt (by omega) hbot_lt (by omega)]
      have hsub_pow : n ^ L - n ^ m = (n ^ (L - m) - 1) * n ^ m := by
        rw [Nat.mul_sub_right_distrib, one_mul, ← pow_add, show L - m + m = L by omega]
      have h1m : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega)
      have hQlt : Q0Sub1 m < n ^ m := Q0Sub1_lt hm
      rw [hsub_pow, dig_add_mul_pow_lt (by omega) (by omega : n ^ m - 1 - Q0Sub1 m < n ^ m) hj,
        dig_complement (by omega) hQlt hj, dig_Q0Sub1 hm hj, hjd']
      omega

/-! ### Lower bound: no `k < (2*m - 1) * Q0 m` works -/

private lemma card_digits_lt_of_lt_Q0Sub1 {m X : ℕ} (hm : 3 ≤ m)
    (hX_ge : (2 * m) ^ (m - 1) ≤ X) (hX : X < Q0Sub1 m) :
    ((Finset.range m).image (dig (2 * m) X)).card < m := by
  set n := 2 * m
  have hn : 6 ≤ n := by omega
  by_contra hge
  push_neg at hge
  have hcard : ((Finset.range m).image (dig n X)).card = m :=
    le_antisymm (le_trans Finset.card_image_le (by simp)) hge
  have hinj : ∀ a < m, ∀ b < m, dig n X a = dig n X b → a = b := by
    intro a ha b hb hab
    have hfun : Set.InjOn (dig n X) (Finset.range m) :=
      Finset.injOn_of_card_image_eq (by simpa using hcard)
    exact hfun (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) hab
  have hne_exists : ∃ j ∈ Finset.range m, dig n X j ≠ q0Dig m j := by
    by_contra hall
    push_neg at hall
    have hX_lt : X < n ^ m := lt_trans hX (Q0Sub1_lt hm)
    have heq : X = Q0Sub1 m := by
      rw [← sum_dig_mul_pow (by omega) hX_lt]
      unfold Q0Sub1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hall j hj]
    omega
  set Sdiff := (Finset.range m).filter (fun j => dig n X j ≠ q0Dig m j)
  have hne : Sdiff.Nonempty := by
    rcases hne_exists with ⟨j, hj, hneq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hneq⟩⟩
  set j := Sdiff.max' hne
  have hj_mem : j ∈ Sdiff := Finset.max'_mem Sdiff hne
  have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hj_neq : dig n X j ≠ q0Dig m j := (Finset.mem_filter.mp hj_mem).2
  have hhi_eq : ∀ i, j < i → i < m → dig n X i = q0Dig m i := by
    intro i hij him
    by_contra hne_i
    have hi_mem : i ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hne_i⟩
    have := Finset.le_max' Sdiff i hi_mem
    omega
  have hj_dig_lt : dig n X j < q0Dig m j := by
    by_contra hnotlt
    have hgt : q0Dig m j < dig n X j := by omega
    have hX_lt : X < n ^ m := lt_trans hX (Q0Sub1_lt hm)
    have hX_sum := sum_dig_mul_pow (by omega) hX_lt
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.range m, f i * n ^ i =
          (∑ i ∈ Finset.range j, f i * n ^ i) + f j * n ^ j +
            ∑ i ∈ (Finset.range m).filter (j < ·), f i * n ^ i := by
      intro f
      have h1 : Finset.range m = (Finset.range (j + 1)) ∪ ((Finset.range m).filter (j < ·)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range (j + 1)) ((Finset.range m).filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_filter] at hi2; omega
      conv_lhs => rw [h1]
      rw [Finset.sum_union hdisj, Finset.sum_range_succ]
    have htop_eq : ∑ i ∈ (Finset.range m).filter (j < ·), dig n X i * n ^ i =
        ∑ i ∈ (Finset.range m).filter (j < ·), q0Dig m i * n ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [hhi_eq i hi.2 hi.1]
    have htail_lt : ∑ i ∈ Finset.range j, q0Dig m i * n ^ i < n ^ j := by
      have hle : ∑ i ∈ Finset.range j, q0Dig m i * n ^ i ≤
          ∑ i ∈ Finset.range j, (n - 1) * n ^ i := by
        apply Finset.sum_le_sum; intro i hi
        exact Nat.mul_le_mul_right _ (by have := q0Dig_lt hm (lt_trans (Finset.mem_range.mp hi) hj_lt); omega)
      rw [← Finset.mul_sum] at hle
      exact lt_of_le_of_lt hle (repunit_lt_pow (by omega) j)
    have hstep : q0Dig m j * n ^ j + n ^ j ≤ dig n X j * n ^ j := by
      rw [show q0Dig m j * n ^ j + n ^ j = (q0Dig m j + 1) * n ^ j by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hQ0_sum : Q0Sub1 m = ∑ i ∈ Finset.range m, q0Dig m i * n ^ i := rfl
    rw [hsplit (dig n X)] at hX_sum
    rw [hsplit (q0Dig m)] at hQ0_sum
    omega
  by_cases hj1 : j = m - 1
  · rw [hj1] at hj_dig_lt
    have hq : q0Dig m (m - 1) = 1 := by simp [q0Dig]
    rw [hq] at hj_dig_lt
    have htop0 : dig n X (m - 1) = 0 := by omega
    have hX_lt2 : X < 2 * n ^ (m - 1) := by
      have h1 : Q0 m < n ^ (m - 1) + n ^ (m - 2) := Q0_lt_top hm
      have h2 : n ^ (m - 2) ≤ n ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      unfold Q0 at h1
      omega
    have hdiv1 : X / n ^ (m - 1) = 1 := by
      have ha : 1 ≤ X / n ^ (m - 1) := Nat.div_pos hX_ge (Nat.pow_pos (by omega))
      have hb : X / n ^ (m - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
        simpa [mul_comm] using hX_lt2
      omega
    unfold dig at htop0
    rw [hdiv1, Nat.mod_eq_of_lt (by omega)] at htop0
    omega
  · by_cases hj2 : j = m - 2
    · rw [hj2] at hj_dig_lt
      have hq : q0Dig m (m - 2) = 0 := by simp [q0Dig, show m - 2 ≠ m - 1 by omega]
      omega
    · have hq : q0Dig m j = m - 1 - j := by
        unfold q0Dig; rw [if_neg hj1, if_neg hj2]
      rw [hq] at hj_dig_lt
      set d := dig n X j
      by_cases hd0 : d = 0
      · have h1 := hhi_eq (m - 2) (by omega) (by omega)
        have h2 : q0Dig m (m - 2) = 0 := by simp [q0Dig, show m - 2 ≠ m - 1 by omega]
        have := hinj j hj_lt (m - 2) (by omega) (by omega)
        omega
      · by_cases hd1 : d = 1
        · have h1 := hhi_eq (m - 1) (by omega) (by omega)
          have h2 : q0Dig m (m - 1) = 1 := by simp [q0Dig]
          have := hinj j hj_lt (m - 1) (by omega) (by omega)
          omega
        · set i := m - 1 - d
          have hi_gt : j < i := by omega
          have hi_lt : i < m - 2 := by omega
          have h1 := hhi_eq i hi_gt (by omega)
          have h2 : q0Dig m i = d := by
            unfold q0Dig; rw [if_neg (by omega), if_neg (by omega)]; omega
          have := hinj j hj_lt i (by omega) (by omega)
          omega

/-- Helper: if `Finset.range n ⊆ U` and `U.card < n`, contradiction. -/
private lemma not_pandigital_of_subset {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (U : Finset ℕ) (hU : ∀ i : ℕ, n ^ i ≤ M → dig n M i ∈ U) (hcard : U.card < n) :
    ¬ IsPandigital n M := by
  intro hp
  have hsub : Finset.range n ⊆ U := by
    intro d hd
    have hmem := hp d (Finset.mem_range.mp hd)
    rcases (mem_digits_iff hn hM).mp hmem with ⟨i, hle, hdig⟩
    rw [← hdig]
    exact hU i hle
  have := Finset.card_le_card hsub
  simp only [Finset.card_range] at this
  omega

/-- Helper: digits of `A * n^L + r * (repunit n L - repunit n t) + B` (when `A < n^s`, `B < n^t`, `t ≤ L`). -/
private lemma dig_three_block {n A B r s t L i : ℕ} (hn : 2 ≤ n)
    (hA : A < n ^ s) (hB : B < n ^ t) (hr : r < n) (htL : t ≤ L)
    (hle : n ^ i ≤ A * n ^ L + (r * (repunit n L - repunit n t) + B)) :
    dig n (A * n ^ L + (r * (repunit n L - repunit n t) + B)) i ∈
      ((Finset.range s).image (dig n A)) ∪ {r} ∪ ((Finset.range t).image (dig n B)) := by
  have hrep_sub : repunit n L - repunit n t = n ^ t * repunit n (L - t) := by
    rw [repunit_split htL, Nat.add_sub_cancel_left]
  have hmid_lt : r * (repunit n L - repunit n t) + B < n ^ L := by
    rw [hrep_sub]
    have h1 : r * repunit n (L - t) ≤ n ^ (L - t) - 1 := by
      have := mul_repunit_lt_pow hn hr (L - t); omega
    have h2 : n ^ t * (r * repunit n (L - t)) + B < n ^ t * n ^ (L - t) := by
      calc n ^ t * (r * repunit n (L - t)) + B
          < n ^ t * (r * repunit n (L - t)) + n ^ t := Nat.add_lt_add_left hB _
        _ = n ^ t * (r * repunit n (L - t) + 1) := by ring
        _ ≤ n ^ t * n ^ (L - t) := Nat.mul_le_mul_left _ (by
            have : 1 ≤ n ^ (L - t) := Nat.one_le_pow _ _ (by omega); omega)
    rw [← pow_add, show t + (L - t) = L by omega] at h2
    linarith
  by_cases hiL : L ≤ i
  · rw [dig_add_mul_pow_ge hn hmid_lt hiL]
    have hi_lt : i - L < s := by
      by_contra hge; push_neg at hge
      have hM_lt : A * n ^ L + (r * (repunit n L - repunit n t) + B) < n ^ (L + s) := by
        calc A * n ^ L + (r * (repunit n L - repunit n t) + B)
            < A * n ^ L + n ^ L := Nat.add_lt_add_left hmid_lt _
          _ = (A + 1) * n ^ L := by ring
          _ ≤ n ^ s * n ^ L := Nat.mul_le_mul_right _ (by omega)
          _ = n ^ (L + s) := by rw [pow_add, mul_comm]
      have hpow : n ^ (L + s) ≤ n ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i - L, Finset.mem_range.mpr hi_lt, rfl⟩))
  · push_neg at hiL
    rw [dig_add_mul_pow_lt hn hmid_lt hiL, hrep_sub, mul_left_comm, mul_comm (n ^ t)]
    by_cases hit : i < t
    · rw [dig_add_mul_pow_lt hn hB hit]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hit, rfl⟩)
    · push_neg at hit
      rw [dig_add_mul_pow_ge hn hB hit, dig_repunit_mul hn hr (by omega)]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self r))

private lemma lower_bound_not_good {m k : ℕ} (hm : 3 ≤ m) (hk : k < (2 * m - 1) * Q0 m) :
    ¬ (∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → IsPandigital (2 * m) (k * repunit (2 * m) L)) := by
  set n := 2 * m
  have hn : 6 ≤ n := by omega
  rintro ⟨L0, hL0⟩
  set L := max L0 (m + 2)
  have hL_ge : m + 2 ≤ L := le_max_right _ _
  have hpan : IsPandigital n (k * repunit n L) := hL0 L (le_max_left _ _)
  by_cases hk0 : k = 0
  · subst hk0
    have h0 := hpan 0 (by omega)
    simp at h0
  set Q := k / (n - 1)
  set R := k % (n - 1)
  have hR_lt : R < n - 1 := Nat.mod_lt k (by omega)
  have hk_eq : k = Q * (n - 1) + R := by
    have h := Nat.div_add_mod k (n - 1)
    rw [mul_comm] at h
    exact h.symm
  have hQ_lt : Q < Q0 m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rwa [mul_comm]
  have hM_pos : 0 < k * repunit n L := by
    have hrpos : 0 < repunit n L := by
      rw [show L = (L - 1) + 1 by omega, repunit_succ']; omega
    positivity
  have hM_eq : k * repunit n L = Q * n ^ L + R * repunit n L - Q := by
    have h1 : k * repunit n L = Q * (n ^ L - 1) + R * repunit n L := by
      rw [hk_eq, add_mul, mul_assoc, repunit_mul_pred (by omega)]
    have hQ_le : Q ≤ Q * n ^ L := Nat.le_mul_of_pos_right Q (Nat.pow_pos (by omega))
    have h1L : 1 ≤ n ^ L := Nat.one_le_pow _ _ (by omega)
    rw [h1, Nat.mul_sub_left_distrib, mul_one]
    omega
  -- Split on R = 0 vs 1 <= R
  by_cases hR0 : R = 0
  · -- Subcase R = 0: Q >= 1, M = (Q - 1) * n^L + (n - 1) * (repunit n L - repunit n t) + (n^t - 1 - (Q - 1))
    have hQ_pos : 1 ≤ Q := by
      have hkQ : k = Q * (n - 1) := by rw [hk_eq, hR0, add_zero]
      apply Nat.pos_of_ne_zero
      intro hQ0
      rw [hQ0, zero_mul] at hkQ
      exact hk0 hkQ
    by_cases hQ_small : Q ≤ n ^ (m - 1)
    · -- Q - 1 < n^(m-1), use t = s = m - 1 -> at most (m-1) + 1 + (m-1) = n - 1 digits!
      have hQ1_lt : Q - 1 < n ^ (m - 1) := by omega
      have hB_lt : n ^ (m - 1) - 1 - (Q - 1) < n ^ (m - 1) := by
        have : 1 ≤ n ^ (m - 1) := Nat.one_le_pow _ _ (by omega); omega
      have hM3 : k * repunit n L =
          (Q - 1) * n ^ L + ((n - 1) * (repunit n L - repunit n (m - 1)) + (n ^ (m - 1) - 1 - (Q - 1))) := by
        rw [hM_eq, hR0, zero_mul, add_zero]
        have h1 : (n - 1) * (repunit n L - repunit n (m - 1)) = n ^ L - n ^ (m - 1) := by
          rw [Nat.mul_sub_left_distrib, repunit_mul_pred (by omega), repunit_mul_pred (by omega)]
          have : 1 ≤ n ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
          have : n ^ (m - 1) ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1]
        have : 1 ≤ n ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
        have : n ^ (m - 1) ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        zify [hQ_pos, this, show 1 ≤ n ^ (m - 1) by omega,
          show Q - 1 ≤ n ^ (m - 1) - 1 by omega, show Q ≤ Q * n ^ L by exact Nat.le_mul_of_pos_right Q (Nat.pow_pos (by omega))]
        ring
      set U := ((Finset.range (m - 1)).image (dig n (Q - 1))) ∪ {n - 1} ∪
        ((Finset.range (m - 1)).image (dig n (n ^ (m - 1) - 1 - (Q - 1))))
      have hU_card : U.card < n := by
        calc U.card ≤ (((Finset.range (m - 1)).image (dig n (Q - 1))) ∪ {n - 1}).card +
              ((Finset.range (m - 1)).image (dig n (n ^ (m - 1) - 1 - (Q - 1)))).card := Finset.card_union_le _ _
          _ ≤ ((Finset.range (m - 1)).image (dig n (Q - 1))).card + ({n - 1} : Finset ℕ).card +
              ((Finset.range (m - 1)).image (dig n (n ^ (m - 1) - 1 - (Q - 1)))).card := by
                have := Finset.card_union_le ((Finset.range (m - 1)).image (dig n (Q - 1))) {n - 1}; omega
          _ ≤ (m - 1) + 1 + (m - 1) := by
                have h1 : ((Finset.range (m - 1)).image (dig n (Q - 1))).card ≤ m - 1 :=
                  le_trans Finset.card_image_le (by simp)
                have h2 : ((Finset.range (m - 1)).image (dig n (n ^ (m - 1) - 1 - (Q - 1)))).card ≤ m - 1 :=
                  le_trans Finset.card_image_le (by simp)
                simp only [Finset.card_singleton]; omega
          _ < n := by omega
      exact not_pandigital_of_subset (by omega) hM_pos U
        (fun i hle => by
          rw [hM3] at hle ⊢
          exact dig_three_block (by omega) hQ1_lt hB_lt (by omega) (by omega) hle)
        hU_card hpan
    · -- n^(m-1) < Q < Q0 m, so n^(m-1) <= Q - 1 < Q0Sub1 m!
      push_neg at hQ_small
      have hQ1_ge : n ^ (m - 1) ≤ Q - 1 := by omega
      have hQ1_ltQ0 : Q - 1 < Q0Sub1 m := by unfold Q0 at hQ_lt; omega
      have hQ1_lt : Q - 1 < n ^ m := lt_trans hQ1_ltQ0 (Q0Sub1_lt hm)
      have hB_lt : n ^ m - 1 - (Q - 1) < n ^ m := by
        have : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega); omega
      have hM3 : k * repunit n L =
          (Q - 1) * n ^ L + ((n - 1) * (repunit n L - repunit n m) + (n ^ m - 1 - (Q - 1))) := by
        rw [hM_eq, hR0, zero_mul, add_zero]
        have h1 : (n - 1) * (repunit n L - repunit n m) = n ^ L - n ^ m := by
          rw [Nat.mul_sub_left_distrib, repunit_mul_pred (by omega), repunit_mul_pred (by omega)]
          have : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega)
          have : n ^ m ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1]
        have : 1 ≤ n ^ m := Nat.one_le_pow _ _ (by omega)
        have : n ^ m ≤ n ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        zify [hQ_pos, this, show 1 ≤ n ^ m by omega,
          show Q - 1 ≤ n ^ m - 1 by omega, show Q ≤ Q * n ^ L by exact Nat.le_mul_of_pos_right Q (Nat.pow_pos (by omega))]
        ring
      set S := (Finset.range m).image (dig n (Q - 1))
      have hS_lt : S.card < m := card_digits_lt_of_lt_Q0Sub1 hm hQ1_ge hQ1_ltQ0
      have hB_img : (Finset.range m).image (dig n (n ^ m - 1 - (Q - 1))) = S.image (fun d => n - 1 - d) := by
        ext d
        simp only [Finset.mem_image, Finset.mem_range, S]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨dig n (Q - 1) i, ⟨i, hi, rfl⟩, (dig_complement (by omega) hQ1_lt hi).symm⟩
        · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, dig_complement (by omega) hQ1_lt hi⟩
      set U := S ∪ {n - 1} ∪ ((Finset.range m).image (dig n (n ^ m - 1 - (Q - 1))))
      have hU_card : U.card < n := by
        have h1 : U.card ≤ (S ∪ {n - 1}).card + ((Finset.range m).image (dig n (n ^ m - 1 - (Q - 1)))).card :=
          Finset.card_union_le _ _
        have h2 : (S ∪ {n - 1}).card ≤ S.card + 1 := by
          simpa using Finset.card_union_le S {n - 1}
        have h3 : ((Finset.range m).image (dig n (n ^ m - 1 - (Q - 1)))).card ≤ S.card := by
          rw [hB_img]; exact Finset.card_image_le
        omega
      exact not_pandigital_of_subset (by omega) hM_pos U
        (fun i hle => by
          rw [hM3] at hle ⊢
          exact dig_three_block (by omega) hQ1_lt hB_lt (by omega) (by omega) hle)
        hU_card hpan
  · -- Subcase 1 <= R < n - 1
    have hR_pos : 1 ≤ R := by omega
    by_cases hQ_small : Q < n ^ (m - 1)
    · -- Case 1: Q < n^(m-1)
      by_cases hnoborrow : Q ≤ R * repunit n (m - 1)
      · -- Subcase 1b: no borrow!
        set B := R * repunit n (m - 1) - Q
        have hB_lt : B < n ^ (m - 1) := lt_of_le_of_lt (Nat.sub_le _ _) (mul_repunit_lt_pow (by omega) (by omega) (m - 1))
        have hM3 : k * repunit n L = Q * n ^ L + (R * (repunit n L - repunit n (m - 1)) + B) := by
          rw [hM_eq]
          have hrep : repunit n (m - 1) ≤ repunit n L := by
            rw [repunit_split (by omega : m - 1 ≤ L)]; exact Nat.le_add_right _ _
          have hmul_sub : R * (repunit n L - repunit n (m - 1)) = R * repunit n L - R * repunit n (m - 1) :=
            Nat.mul_sub_left_distrib _ _ _
          have hRle : R * repunit n (m - 1) ≤ R * repunit n L := Nat.mul_le_mul_left R hrep
          omega
        set U := ((Finset.range (m - 1)).image (dig n Q)) ∪ {R} ∪
          ((Finset.range (m - 1)).image (dig n B))
        have hU_card : U.card < n := by
          have h1 : U.card ≤ (((Finset.range (m - 1)).image (dig n Q)) ∪ {R}).card +
              ((Finset.range (m - 1)).image (dig n B)).card := Finset.card_union_le _ _
          have h2 := Finset.card_union_le ((Finset.range (m - 1)).image (dig n Q)) {R}
          have h3 : ((Finset.range (m - 1)).image (dig n Q)).card ≤ m - 1 := le_trans Finset.card_image_le (by simp)
          have h4 : ((Finset.range (m - 1)).image (dig n B)).card ≤ m - 1 := le_trans Finset.card_image_le (by simp)
          simp only [Finset.card_singleton] at h2
          omega
        exact not_pandigital_of_subset (by omega) hM_pos U
          (fun i hle => by
            rw [hM3] at hle ⊢
            exact dig_three_block (by omega) hQ_small hB_lt (by omega) (by omega) hle)
          hU_card hpan
      · -- Subcase 1c: borrow of 1 from position m - 1!
        push_neg at hnoborrow
        set B := n ^ (m - 1) + R * repunit n (m - 1) - Q
        have hB_lt : B < n ^ (m - 1) := by omega
        have hQB : Q + B = n ^ (m - 1) + R * repunit n (m - 1) := by omega
        -- M = Q * n^L + R * (repunit n L - repunit n m) + ((R - 1) * n^(m-1) + B)
        set B2 := (R - 1) * n ^ (m - 1) + B
        have hB2_lt : B2 < n ^ m := by
          have h1 : (R - 1 + 1) * n ^ (m - 1) ≤ n * n ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : n * n ^ (m - 1) = n ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
          dsimp only [B2]; linarith
        have hM3 : k * repunit n L = Q * n ^ L + (R * (repunit n L - repunit n m) + B2) := by
          rw [hM_eq]
          have hrep1 : repunit n m = repunit n (m - 1) + n ^ (m - 1) := by
            have := repunit_succ n (m - 1); rwa [show m - 1 + 1 = m by omega] at this
          have hrep2 : repunit n m ≤ repunit n L := by
            rw [repunit_split (by omega : m ≤ L)]; exact Nat.le_add_right _ _
          have hmul_sub : R * (repunit n L - repunit n m) = R * repunit n L - R * repunit n m :=
            Nat.mul_sub_left_distrib _ _ _
          have hRle : R * repunit n m ≤ R * repunit n L := Nat.mul_le_mul_left R hrep2
          dsimp only [B2, B]
          zify [hR_pos, hrep2, hRle, show Q ≤ Q * n ^ L + R * repunit n L by
            have : Q ≤ Q * n ^ L := Nat.le_mul_of_pos_right Q (Nat.pow_pos (by omega)); omega,
            show Q ≤ n ^ (m - 1) + R * repunit n (m - 1) by omega]
          rw [hrep1]; push_cast; ring
        set S_top := (Finset.range (m - 1)).image (dig n Q)
        set S_bot := (Finset.range (m - 1)).image (dig n B)
        set S_mid : Finset ℕ := {R, R - 1}
        -- Every digit of M lies in S_top ∪ S_mid ∪ S_bot
        have hM_digs : ∀ i : ℕ, n ^ i ≤ k * repunit n L → dig n (k * repunit n L) i ∈ S_top ∪ S_mid ∪ S_bot := by
          intro i hle
          rw [hM3] at hle ⊢
          have hmem := dig_three_block (by omega) hQ_small hB2_lt (by omega) (by omega) hle
          rcases Finset.mem_union.mp hmem with h1 | hbot2
          · rcases Finset.mem_union.mp h1 with htop | hRmem
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ htop)
            · rw [Finset.mem_singleton] at hRmem
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid, hRmem]))
          · rcases Finset.mem_image.mp hbot2 with ⟨j, hj, hjd⟩
            rw [Finset.mem_range] at hj
            rw [← hjd]
            dsimp only [B2]
            by_cases hjm : j < m - 1
            · rw [dig_add_mul_pow_lt (by omega) hB_lt hjm]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩)
            · have hjeq : j = m - 1 := by omega
              subst hjeq
              rw [dig_add_mul_pow_ge (by omega) hB_lt (le_refl _), Nat.sub_self]
              unfold dig
              rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid]))
        -- Thus Finset.range n ⊆ S_top ∪ S_mid ∪ S_bot, forcing exact equality and pairwise disjointness!
        have hsub_all : Finset.range n ⊆ S_top ∪ S_mid ∪ S_bot := by
          intro d hd
          rcases (mem_digits_iff (by omega) hM_pos).mp (hpan d (Finset.mem_range.mp hd)) with ⟨i, hle, hdig⟩
          rw [← hdig]; exact hM_digs i hle
        have hcard_top : S_top.card ≤ m - 1 := le_trans Finset.card_image_le (by simp)
        have hcard_bot : S_bot.card ≤ m - 1 := le_trans Finset.card_image_le (by simp)
        have hcard_mid : S_mid.card = 2 := by
          rw [Finset.card_pair (by omega)]
        have hcard_union : (S_top ∪ S_mid ∪ S_bot).card = n := by
          have hge : n ≤ (S_top ∪ S_mid ∪ S_bot).card := by
            simpa using Finset.card_le_card hsub_all
          have hle1 := Finset.card_union_le (S_top ∪ S_mid) S_bot
          have hle2 := Finset.card_union_le S_top S_mid
          omega
        have heq_range : S_top ∪ S_mid ∪ S_bot = Finset.range n :=
          (Finset.eq_of_subset_of_card_le hsub_all (by rw [hcard_union, Finset.card_range])).symm
        have hdisj_all : Disjoint (S_top ∪ S_mid) S_bot ∧ Disjoint S_top S_mid := by
          have h1 := Finset.card_union_add_card_inter (S_top ∪ S_mid) S_bot
          have h2 := Finset.card_union_add_card_inter S_top S_mid
          have hi1 : ((S_top ∪ S_mid) ∩ S_bot).card = 0 := by omega
          have hi2 : (S_top ∩ S_mid).card = 0 := by omega
          exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi1),
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi2)⟩
        have hctop_eq : S_top.card = m - 1 := by
          have h1 := Finset.card_union_le (S_top ∪ S_mid) S_bot
          have h2 := Finset.card_union_le S_top S_mid; omega
        have hcbot_eq : S_bot.card = m - 1 := by
          have h1 := Finset.card_union_le (S_top ∪ S_mid) S_bot
          have h2 := Finset.card_union_le S_top S_mid; omega
        -- Split R = 1 vs R >= 2
        by_cases hR1 : R = 1
        · -- Mod (n - 1) digit sum contradiction!
          have hsum_range : ∑ d ∈ Finset.range n, d = m * (n - 1) := by
            have := Finset.sum_range_id n
            rw [this, show n = 2 * m from rfl]
            have : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
              rw [show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring, Nat.mul_div_cancel_left _ (by omega)]
            exact this
          have hsum_part : ∑ d ∈ Finset.range n, d =
              (∑ d ∈ S_top, d) + (∑ d ∈ S_mid, d) + (∑ d ∈ S_bot, d) := by
            rw [← heq_range, Finset.sum_union hdisj_all.1, Finset.sum_union hdisj_all.2]
          have hsum_top : ∑ d ∈ S_top, d = ∑ i ∈ Finset.range (m - 1), dig n Q i := by
            rw [Finset.sum_image (Finset.injOn_of_card_image_eq (by simpa using hctop_eq))]
          have hsum_bot : ∑ d ∈ S_bot, d = ∑ i ∈ Finset.range (m - 1), dig n B i := by
            rw [Finset.sum_image (Finset.injOn_of_card_image_eq (by simpa using hcbot_eq))]
          have hsum_mid : ∑ d ∈ S_mid, d = 1 := by
            simp [S_mid, hR1]
          have hmod_Q : Q ≡ ∑ i ∈ Finset.range (m - 1), dig n Q i [MOD n - 1] :=
            mod_pred_sum_dig (by omega) hQ_small
          have hmod_B : B ≡ ∑ i ∈ Finset.range (m - 1), dig n B i [MOD n - 1] :=
            mod_pred_sum_dig (by omega) hB_lt
          have hmod_sum : Q + B + 1 ≡ m * (n - 1) [MOD n - 1] := by
            rw [← hsum_range, hsum_part, hsum_top, hsum_bot, hsum_mid]
            have h1 := (hmod_Q.add hmod_B).add (Nat.ModEq.refl 1)
            simpa [add_assoc, add_comm, add_left_comm] using h1
          have hmod_QB : Q + B ≡ m [MOD n - 1] := by
            rw [hQB, hR1, one_mul]
            have h1 : n ^ (m - 1) ≡ 1 [MOD n - 1] := by
              have hbase : n ≡ 1 [MOD n - 1] := by
                have htmp : (n - 1) + 1 ≡ 1 [MOD n - 1] := by
                  rw [Nat.ModEq, Nat.add_mod_left]
                rwa [show (n - 1) + 1 = n by omega] at htmp
              simpa [one_pow] using hbase.pow (m - 1)
            have h2 : repunit n (m - 1) ≡ m - 1 [MOD n - 1] := by
              have hdig1 : repunit n (m - 1) = 1 * repunit n (m - 1) := (one_mul _).symm
              have hlt1 : repunit n (m - 1) < n ^ (m - 1) := by
                rw [hdig1]; exact mul_repunit_lt_pow (by omega) (by omega) (m - 1)
              have hmod1 := mod_pred_sum_dig (by omega) hlt1
              have hsum1 : ∑ i ∈ Finset.range (m - 1), dig n (repunit n (m - 1)) i = m - 1 := by
                have hc : ∀ i ∈ Finset.range (m - 1), dig n (repunit n (m - 1)) i = 1 := by
                  intro i hi
                  rw [hdig1]; exact dig_repunit_mul (by omega) (by omega) (Finset.mem_range.mp hi)
                rw [Finset.sum_congr rfl hc]; simp
              rwa [hsum1] at hmod1
            simpa [show 1 + (m - 1) = m by omega] using h1.add h2
          have hmod_final : m + 1 ≡ 0 [MOD n - 1] := by
            have h1 : m + 1 ≡ Q + B + 1 [MOD n - 1] := (hmod_QB.symm).add (Nat.ModEq.refl 1)
            have h2 : m * (n - 1) ≡ 0 [MOD n - 1] := by
              rw [Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod]
            exact (h1.trans hmod_sum).trans h2
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : m + 1 < n - 1)] at hmod_final
          omega
        · -- R >= 2: digit 0 cannot appear in S_top or S_bot without forcing R or R-1 into S_top ∪ S_bot!
          have hR2 : 2 ≤ R := by omega
          have h0_mem : 0 ∈ S_top ∪ S_mid ∪ S_bot := by
            rw [heq_range]; exact Finset.mem_range.mpr (by omega)
          have h0_not_mid : 0 ∉ S_mid := by simp [S_mid]; omega
          have h0_in : 0 ∈ S_top ∨ 0 ∈ S_bot := by
            rcases Finset.mem_union.mp h0_mem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h3 | h4
              · exact Or.inl h3
              · exact absurd h4 h0_not_mid
            · exact Or.inr h2
          -- Extract index j < m - 1 where dig n Q j = 0 or dig n B j = 0
          obtain ⟨j, hj, hj0⟩ : ∃ j < m - 1, dig n Q j = 0 ∨ dig n B j = 0 := by
            rcases h0_in with h | h
            · rcases Finset.mem_image.mp h with ⟨j, hj, hdig⟩
              exact ⟨j, Finset.mem_range.mp hj, Or.inl hdig⟩
            · rcases Finset.mem_image.mp h with ⟨j, hj, hdig⟩
              exact ⟨j, Finset.mem_range.mp hj, Or.inr hdig⟩
          -- Divide Q + B = n^(m-1) + R * repunit n (m-1) by n^j and take mod n!
          set cj := (Q % n ^ j + B % n ^ j) / n ^ j
          have hcj_le : cj ≤ 1 := by
            have h1 : Q % n ^ j < n ^ j := Nat.mod_lt Q (Nat.pow_pos (by omega))
            have h2 : B % n ^ j < n ^ j := Nat.mod_lt B (Nat.pow_pos (by omega))
            dsimp only [cj]
            have : Q % n ^ j + B % n ^ j < 2 * n ^ j := by omega
            have hlt2 : (Q % n ^ j + B % n ^ j) / n ^ j < 2 := by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; linarith
            omega
          have hdiv_add : (Q + B) / n ^ j = Q / n ^ j + B / n ^ j + cj := by
            have hq := Nat.div_add_mod Q (n ^ j)
            have hb := Nat.div_add_mod B (n ^ j)
            have hsum : Q + B = (Q / n ^ j + B / n ^ j) * n ^ j + (Q % n ^ j + B % n ^ j) := by linarith
            rw [hsum, mul_comm _ (n ^ j), Nat.mul_add_div (Nat.pow_pos (by omega))]
          have hQB_div : (Q + B) / n ^ j = n ^ (m - 1 - j) + R * repunit n (m - 1 - j) := by
            rw [hQB, repunit_split (le_of_lt hj), mul_add, mul_left_comm]
            have hpow : n ^ (m - 1) = n ^ j * n ^ (m - 1 - j) := by
              rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega]
            rw [hpow, add_comm (R * repunit n j), ← add_assoc, ← mul_add,
              Nat.mul_add_div (Nat.pow_pos (by omega)),
              Nat.div_eq_of_lt (mul_repunit_lt_pow (by omega) (by omega) j), add_zero]
          have hmod_n : (dig n Q j + dig n B j + cj) % n = R := by
            have h1 : (Q + B) / n ^ j % n = (dig n Q j + dig n B j + cj) % n := by
              rw [hdiv_add]
              unfold dig
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [← h1, hQB_div]
            have hdvd : n ∣ n ^ (m - 1 - j) := dvd_pow_self n (by omega)
            rcases hdvd with ⟨c, hc⟩
            rw [hc, Nat.mul_add_mod]
            have hrep_pos : 1 ≤ m - 1 - j := by omega
            rw [show m - 1 - j = (m - 2 - j) + 1 by omega, repunit_succ', mul_add, mul_one,
              mul_left_comm, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          -- Since one of dig n Q j, dig n B j is 0, the sum is <= (n - 1) + 1 = n, so sum = R!
          have hsum_le : dig n Q j + dig n B j + cj ≤ n := by
            have hq : dig n Q j < n := Nat.mod_lt _ (by omega)
            have hb : dig n B j < n := Nat.mod_lt _ (by omega)
            rcases hj0 with h | h <;> omega
          have hsum_eq : dig n Q j + dig n B j + cj = R := by
            by_cases hlt : dig n Q j + dig n B j + cj < n
            · rwa [Nat.mod_eq_of_lt hlt] at hmod_n
            · have heqn : dig n Q j + dig n B j + cj = n := by omega
              rw [heqn, Nat.mod_self] at hmod_n
              omega
          rcases hj0 with hq0 | hb0
          · have hbj_in_mid : dig n B j ∈ S_mid := by
              simp only [S_mid, Finset.mem_insert, Finset.mem_singleton]
              rw [hq0, zero_add] at hsum_eq
              by_cases hcj0 : cj = 0
              · rw [hcj0, add_zero] at hsum_eq; left; exact hsum_eq
              · have hcj1 : cj = 1 := le_antisymm hcj_le (Nat.pos_of_ne_zero hcj0)
                rw [hcj1] at hsum_eq; right; exact Nat.eq_sub_of_add_eq hsum_eq
            have hbj_in_bot : dig n B j ∈ S_bot := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
            exact Finset.disjoint_left.mp hdisj_all.1 (Finset.mem_union_right _ hbj_in_mid) hbj_in_bot
          · have hqj_in_mid : dig n Q j ∈ S_mid := by
              simp only [S_mid, Finset.mem_insert, Finset.mem_singleton]
              rw [hb0, add_zero] at hsum_eq
              by_cases hcj0 : cj = 0
              · rw [hcj0, add_zero] at hsum_eq; left; exact hsum_eq
              · have hcj1 : cj = 1 := le_antisymm hcj_le (Nat.pos_of_ne_zero hcj0)
                rw [hcj1] at hsum_eq; right; exact Nat.eq_sub_of_add_eq hsum_eq
            have hqj_in_top : dig n Q j ∈ S_top := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
            exact Finset.disjoint_left.mp hdisj_all.2 hqj_in_top hqj_in_mid
    · -- Case 2b: n^(m-1) <= Q < Q0 m and 1 <= R < n - 1!
      push_neg at hQ_small
      have hQ_lt_top : Q < n ^ (m - 1) + n ^ (m - 2) := lt_trans hQ_lt (Q0_lt_top hm)
      have hQ_lt_rep : Q < R * repunit n m := by
        have h1 : n ^ (m - 1) + n ^ (m - 2) < repunit n m := by
          have hs1 : repunit n m = repunit n (m - 1) + n ^ (m - 1) := by
            have := repunit_succ n (m - 1); rwa [show m - 1 + 1 = m by omega] at this
          have hs2 : repunit n (m - 1) = repunit n (m - 2) + n ^ (m - 2) := by
            have := repunit_succ n (m - 2); rwa [show m - 2 + 1 = m - 1 by omega] at this
          have hpos : 1 ≤ repunit n (m - 2) := by
            rw [show m - 2 = (m - 3) + 1 by omega, repunit_succ']; omega
          omega
        have h2 : repunit n m ≤ R * repunit n m := Nat.le_mul_of_pos_left _ hR_pos
        omega
      set B := R * repunit n m - Q
      have hB_lt : B < n ^ m := lt_of_le_of_lt (Nat.sub_le _ _) (mul_repunit_lt_pow (by omega) (by omega) m)
      have hQ_lt_nm : Q < n ^ m := lt_trans hQ_lt_rep (mul_repunit_lt_pow (by omega) (by omega) m)
      have hM3 : k * repunit n L = Q * n ^ L + (R * (repunit n L - repunit n m) + B) := by
        rw [hM_eq]
        have hrep : repunit n m ≤ repunit n L := by
          rw [repunit_split (by omega : m ≤ L)]; exact Nat.le_add_right _ _
        have hmul_sub : R * (repunit n L - repunit n m) = R * repunit n L - R * repunit n m :=
          Nat.mul_sub_left_distrib _ _ _
        have hRle : R * repunit n m ≤ R * repunit n L := Nat.mul_le_mul_left R hrep
        omega
      -- Compute top two digits of B: dig n B (m - 1) = R - 1 and dig n B (m - 2) ∈ {R - 1, R}!
      have hQ_decomp : Q = n ^ (m - 1) + Q % n ^ (m - 2) := by
        have hdiv : Q / n ^ (m - 2) = n := by
          have hpow : n * n ^ (m - 2) = n ^ (m - 1) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          have h1 : n ≤ Q / n ^ (m - 2) := by
            rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]; omega
          have h2 : Q / n ^ (m - 2) < n + 1 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
            rw [add_mul, one_mul, hpow]; exact hQ_lt_top
          omega
        have h := Nat.div_add_mod Q (n ^ (m - 2))
        rw [hdiv, mul_comm _ n, ← pow_succ', show m - 2 + 1 = m - 1 by omega] at h
        linarith
      set Q' := Q % n ^ (m - 2)
      have hQ'_lt : Q' < n ^ (m - 2) := Nat.mod_lt Q (Nat.pow_pos (by omega))
      have hB_top : dig n B (m - 1) = R - 1 ∧ (dig n B (m - 2) = R ∨ dig n B (m - 2) = R - 1) := by
        have hrep_m : repunit n m = repunit n (m - 2) + n ^ (m - 2) + n ^ (m - 1) := by
          have hs1 : repunit n m = repunit n (m - 1) + n ^ (m - 1) := by
            have := repunit_succ n (m - 1); rwa [show m - 1 + 1 = m by omega] at this
          have hs2 : repunit n (m - 1) = repunit n (m - 2) + n ^ (m - 2) := by
            have := repunit_succ n (m - 2); rwa [show m - 2 + 1 = m - 1 by omega] at this
          omega
        have hB_exp : B = (R - 1) * n ^ (m - 1) + (R * n ^ (m - 2) + R * repunit n (m - 2) - Q') := by
          dsimp only [B]
          rw [hrep_m, hQ_decomp]
          have hRmul : R * n ^ (m - 1) = (R - 1) * n ^ (m - 1) + n ^ (m - 1) := by
            zify [hR_pos]; ring
          have hQ'le : Q' ≤ R * n ^ (m - 2) := le_trans (le_of_lt hQ'_lt) (Nat.le_mul_of_pos_left _ hR_pos)
          have hRdist : R * (repunit n (m - 2) + n ^ (m - 2) + n ^ (m - 1)) =
              R * repunit n (m - 2) + R * n ^ (m - 2) + R * n ^ (m - 1) := by ring
          rw [hRdist, hRmul]
          omega
        set X := R * n ^ (m - 2) + R * repunit n (m - 2) - Q'
        have hX_lt : X < n ^ (m - 1) := by
          have h1 : R * repunit n (m - 2) < n ^ (m - 2) := mul_repunit_lt_pow (by omega) (by omega) (m - 2)
          have h2 : (R + 1) * n ^ (m - 2) ≤ n * n ^ (m - 2) := Nat.mul_le_mul_right _ (by omega)
          have h3 : n * n ^ (m - 2) = n ^ (m - 1) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          have hsub : X ≤ R * n ^ (m - 2) + R * repunit n (m - 2) := Nat.sub_le _ _
          rw [add_mul, one_mul] at h2
          omega
        have hdig1 : dig n B (m - 1) = R - 1 := by
          rw [hB_exp, dig_add_mul_pow_ge (by omega) hX_lt (le_refl _), Nat.sub_self]
          unfold dig; rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
        have hdig2 : dig n B (m - 2) = R ∨ dig n B (m - 2) = R - 1 := by
          rw [hB_exp, dig_add_mul_pow_lt (by omega) hX_lt (by omega)]
          have h1 : R * repunit n (m - 2) < n ^ (m - 2) := mul_repunit_lt_pow (by omega) (by omega) (m - 2)
          by_cases hcmp : Q' ≤ R * repunit n (m - 2)
          · left
            have hXdiv : X / n ^ (m - 2) = R := by
              have hXeq : X = R * n ^ (m - 2) + (R * repunit n (m - 2) - Q') := by dsimp only [X]; omega
              rw [hXeq, mul_comm R, Nat.mul_add_div (Nat.pow_pos (by omega)),
                Nat.div_eq_of_lt (by omega : R * repunit n (m - 2) - Q' < n ^ (m - 2)), add_zero]
            unfold dig; rw [hXdiv, Nat.mod_eq_of_lt (by omega)]
          · right
            have hXdiv : X / n ^ (m - 2) = R - 1 := by
              have hXeq : X = (R - 1) * n ^ (m - 2) + (n ^ (m - 2) + R * repunit n (m - 2) - Q') := by
                have hRm : R * n ^ (m - 2) = (R - 1) * n ^ (m - 2) + n ^ (m - 2) := by
                  zify [hR_pos]; ring
                dsimp only [X]; omega
              rw [hXeq, mul_comm (R - 1), Nat.mul_add_div (Nat.pow_pos (by omega)),
                Nat.div_eq_of_lt (by omega : n ^ (m - 2) + R * repunit n (m - 2) - Q' < n ^ (m - 2)), add_zero]
            unfold dig; rw [hXdiv, Nat.mod_eq_of_lt (by omega)]
        exact ⟨hdig1, hdig2⟩
      set S_Q := (Finset.range m).image (dig n Q)
      set S_mid : Finset ℕ := {R, R - 1}
      set S_bot := (Finset.range (m - 2)).image (dig n B)
      have hM_digs : ∀ i : ℕ, n ^ i ≤ k * repunit n L → dig n (k * repunit n L) i ∈ S_Q ∪ S_mid ∪ S_bot := by
        intro i hle
        rw [hM3] at hle ⊢
        have hmem := dig_three_block (by omega) hQ_lt_nm hB_lt (by omega) (by omega) hle
        rcases Finset.mem_union.mp hmem with h1 | hbot2
        · rcases Finset.mem_union.mp h1 with htop | hRmem
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ htop)
          · rw [Finset.mem_singleton] at hRmem
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid, hRmem]))
        · rcases Finset.mem_image.mp hbot2 with ⟨j, hj, hjd⟩
          rw [Finset.mem_range] at hj
          rw [← hjd]
          by_cases hjm : j < m - 2
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩)
          · by_cases hj1 : j = m - 1
            · subst hj1; rw [hB_top.1]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid]))
            · have hj2 : j = m - 2 := by omega
              subst hj2
              rcases hB_top.2 with h | h <;> rw [h]
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid]))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S_mid]))
      have hsub_all : Finset.range n ⊆ S_Q ∪ S_mid ∪ S_bot := by
        intro d hd
        rcases (mem_digits_iff (by omega) hM_pos).mp (hpan d (Finset.mem_range.mp hd)) with ⟨i, hle, hdig⟩
        rw [← hdig]; exact hM_digs i hle
      have hcard_Q : S_Q.card ≤ m := le_trans Finset.card_image_le (by simp)
      have hcard_bot : S_bot.card ≤ m - 2 := le_trans Finset.card_image_le (by simp)
      have hcard_mid : S_mid.card = 2 := Finset.card_pair (by omega)
      have hcard_union : (S_Q ∪ S_mid ∪ S_bot).card = n := by
        have hge : n ≤ (S_Q ∪ S_mid ∪ S_bot).card := by simpa using Finset.card_le_card hsub_all
        have hle1 := Finset.card_union_le (S_Q ∪ S_mid) S_bot
        have hle2 := Finset.card_union_le S_Q S_mid
        omega
      have hcQ_eq : S_Q.card = m := by
        have hle1 := Finset.card_union_le (S_Q ∪ S_mid) S_bot
        have hle2 := Finset.card_union_le S_Q S_mid; omega
      have hdisj_Q_mid : Disjoint S_Q S_mid := by
        have h1 := Finset.card_union_add_card_inter (S_Q ∪ S_mid) S_bot
        have h2 := Finset.card_union_add_card_inter S_Q S_mid
        have hi : (S_Q ∩ S_mid).card = 0 := by omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi)
      have hdisj_Q_bot : Disjoint S_Q S_bot := by
        have h1 := Finset.card_union_add_card_inter (S_Q ∪ S_mid) S_bot
        have h2 := Finset.card_union_le S_Q S_mid
        have hi : ((S_Q ∪ S_mid) ∩ S_bot).card = 0 := by omega
        have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi)
        exact Finset.disjoint_of_subset_left Finset.subset_union_left hd
      -- Since S_Q.card = m and n^(m-1) <= Q < Q0 m, we must have Q = Q0Sub1 m!
      have hQ_eq : Q = Q0Sub1 m := by
        by_contra hne
        have hlt : Q < Q0Sub1 m := by unfold Q0 at hQ_lt; omega
        have hlt_card : S_Q.card < m := card_digits_lt_of_lt_Q0Sub1 hm hQ_small hlt
        omega
      -- S_Q = Finset.range m
      have hSQ_eq : S_Q = Finset.range m := by
        ext d
        simp only [S_Q, Finset.mem_image, Finset.mem_range, hQ_eq]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [dig_Q0Sub1 hm hj]
          unfold q0Dig; split_ifs <;> omega
        · intro hd
          by_cases h0 : d = 0
          · exact ⟨m - 2, by omega, by rw [dig_Q0Sub1 hm (by omega)]; simp [q0Dig, h0, show m - 2 ≠ m - 1 by omega]⟩
          · by_cases h1 : d = 1
            · exact ⟨m - 1, by omega, by rw [dig_Q0Sub1 hm (by omega)]; simp [q0Dig, h1]⟩
            · exact ⟨m - 1 - d, by omega, by
                rw [dig_Q0Sub1 hm (by omega)]
                unfold q0Dig; rw [if_neg (by omega), if_neg (by omega)]; omega⟩
      -- Since R - 1 ∈ S_mid and Disjoint S_Q S_mid, we have m <= R - 1, so m + 1 <= R <= 2*m - 2!
      have hR_ge : m + 1 ≤ R := by
        have hnot : R - 1 ∉ Finset.range m := by
          rw [← hSQ_eq]
          exact Finset.disjoint_right.mp hdisj_Q_mid (by simp [S_mid])
        rw [Finset.mem_range] at hnot
        omega
      -- Now dig n B 0 = R - (m - 1) ∈ Finset.range m = S_Q AND dig n B 0 ∈ S_bot -> contradiction!
      have hdigB0 : dig n B 0 = R - (m - 1) := by
        have hQ0_mod : Q0Sub1 m % n = m - 1 := by
          have := dig_Q0Sub1 hm (j := 0) (by omega)
          unfold dig q0Dig at this
          simp only [pow_zero, Nat.div_one, show (0 : ℕ) ≠ m - 1 by omega,
            show (0 : ℕ) ≠ m - 2 by omega, ↓reduceIte, Nat.sub_zero] at this
          exact this
        have hRrep_mod : (R * repunit n m) % n = R := by
          have := dig_repunit_mul (n := n) (r := R) (L := m) (i := 0) (by omega) (by omega) (by omega)
          simpa [dig] using this
        have hdiv_sub : B % n = R - (m - 1) := by
          have h1 := Nat.div_add_mod (R * repunit n m) n
          have h2 := Nat.div_add_mod (Q0Sub1 m) n
          rw [hRrep_mod] at h1
          rw [hQ0_mod] at h2
          have hqle : Q0Sub1 m / n ≤ R * repunit n m / n :=
            Nat.div_le_div_right (le_of_lt (by rwa [← hQ_eq]))
          have hmul_le : n * (Q0Sub1 m / n) ≤ n * (R * repunit n m / n) :=
            Nat.mul_le_mul_left n hqle
          have hBeq : B = n * (R * repunit n m / n - Q0Sub1 m / n) + (R - (m - 1)) := by
            dsimp only [B]
            rw [hQ_eq, Nat.mul_sub_left_distrib]
            omega
          rw [hBeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simpa [dig] using hdiv_sub
      have hmem_bot : dig n B 0 ∈ S_bot := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      have hmem_Q : dig n B 0 ∈ S_Q := by
        rw [hSQ_eq, hdigB0, Finset.mem_range]; omega
      exact Finset.disjoint_left.mp hdisj_Q_bot hmem_Q hmem_bot

theorem main_proof :
    ∀ n : ℕ, Even n → 4 < n →
      a277056 n = (n - 2) * n ^ (n / 2 - 1) + n ^ (n / 2 - 2) +
        (n ^ (n / 2) - 1) / (n - 1) + n / 2 - 1 := by
  intro n hev h4
  rcases hev with ⟨m, rfl⟩
  have hm : 3 ≤ m := by omega
  have h2m : m + m = 2 * m := by ring
  rw [h2m]
  have hdiv : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by omega)
  rw [hdiv, K_eq_mul_Q0 hm]
  unfold a277056
  apply IsLeast.csInf_eq
  refine ⟨⟨m + 1, fun L hL => upper_bound_pandigital hm hL⟩, ?_⟩
  intro k hk
  by_contra hlt
  push_neg at hlt
  exact lower_bound_not_good hm hlt hk

end OMA.A277056Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a277056.main :=
  OMA.A277056Proof.main_proof

