import OMAStatements.S_oeis_a109853

-- Based on https://github.com/lefttosolve2/open-math-agents/pull/57125

namespace OMA.S_oeis_a109852

/-- The next term after the list `L = [a(1), ..., a(N-1)]`, where `N = L.length + 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let N := L.length + 1
  let p := 2 ^ Nat.log 2 N
  let k := N - p
  let t := if k = 0 then 1 else L.getD (p - k - 1) 0
  sInf {x : ℕ | 0 < x ∧ t ∣ x ∧ x ∉ L}

/-- `terms j = [a(1), ..., a(j+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | j + 1 => terms j ++ [next (terms j)]

/-- A109852(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

end OMA.S_oeis_a109852


namespace Proof_S_oeis_a109852

open OMA.S_oeis_a109852

noncomputable def History (n : ℕ) : List ℕ := terms (n - 2)

lemma terms_length (j : ℕ) : (terms j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

lemma history_length {n : ℕ} (hn : 2 ≤ n) : (History n).length = n := by
  unfold History
  rw [terms_length]
  omega

lemma history_step {n : ℕ} (hn : 2 ≤ n) :
    History (n + 1) = History n ++ [next (History n)] := by
  unfold History
  rw [show n + 1 - 2 = (n - 2) + 1 by omega, terms]

lemma terms_getD {j k l : ℕ} (h : j ≤ k) (hl : l < (terms j).length) :
    (terms k).getD l 0 = (terms j).getD l 0 := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hj ih =>
    rw [terms, List.getD_append, ih]
    rw [terms_length] at hl ⊢
    omega

lemma history_getD {i n : ℕ} (hi : 0 < i) (hn : 2 ≤ n) (hin : i ≤ n) :
    (History n).getD (i - 1) 0 = a i := by
  unfold History a
  let j := min (n - 2) i
  have hj : i - 1 < (terms j).length := by
    rw [terms_length]
    dsimp [j]
    omega
  exact (terms_getD (Nat.min_le_left _ _) hj).trans
    (terms_getD (Nat.min_le_right _ _) hj).symm

lemma history_mono {n m : ℕ} (h : n ≤ m) : History n ⊆ History m := by
  have h' : n - 2 ≤ m - 2 := by omega
  unfold History
  suffices ∀ j k : ℕ, j ≤ k → terms j ⊆ terms k from this _ _ h'
  intro j k hj
  induction k, hj using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ k _ ih =>
    intro x hx
    exact List.mem_append_left _ (ih hx)

lemma mem_history_iff {x n : ℕ} (hn : 2 ≤ n) :
    x ∈ History n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ a i = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    refine ⟨k + 1, by omega, by rw [history_length hn] at hk; omega, ?_⟩
    rw [← history_getD (by omega) hn (by rw [history_length hn] at hk; omega),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk]
    exact hget
  · rintro ⟨i, hi, hin, rfl⟩
    have hk : i - 1 < (History n).length := by rw [history_length hn]; omega
    rw [← history_getD hi hn hin, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

lemma a_step {n : ℕ} (hn : 2 ≤ n) : a (n + 1) = next (History n) := by
  rw [← history_getD (by omega) (by omega) le_rfl, history_step hn,
    Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [history_length hn]),
    history_length hn, Nat.sub_self]
  rfl

def divisor (L : List ℕ) : ℕ :=
  let N := L.length + 1
  let p := 2 ^ Nat.log 2 N
  let k := N - p
  if k = 0 then 1 else L.getD (p - k - 1) 0

def candidates (L : List ℕ) (d : ℕ) : Set ℕ := {x | 0 < x ∧ d ∣ x ∧ x ∉ L}

lemma next_eq (L : List ℕ) : next L = sInf (candidates L (divisor L)) := rfl

lemma candidates_nonempty (L : List ℕ) {d : ℕ} (hd : 0 < d) :
    (candidates L d).Nonempty := by
  refine ⟨d * (L.sum + 1), Nat.mul_pos hd (by omega), dvd_mul_right _ _, ?_⟩
  intro hm
  have h := List.le_sum_of_mem hm
  have := Nat.mul_le_mul_right (L.sum + 1) hd
  omega

lemma next_least (L : List ℕ) (hd : 0 < divisor L) :
    IsLeast (candidates L (divisor L)) (next L) := by
  rw [next_eq]
  exact ⟨Nat.sInf_mem (candidates_nonempty L hd), fun x hx => Nat.sInf_le hx⟩

lemma divisor_cases (L : List ℕ) : divisor L = 1 ∨ divisor L ∈ L := by
  unfold divisor
  dsimp only
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hle := Nat.pow_log_le_self 2 (show L.length + 1 ≠ 0 by omega)
    have hk : 2 ^ Nat.log 2 (L.length + 1) - (L.length + 1 - 2 ^ Nat.log 2 (L.length + 1)) - 1 <
        L.length := by
      have hh : 0 < L.length + 1 - 2 ^ Nat.log 2 (L.length + 1) := Nat.pos_of_ne_zero h
      have hp : 0 < 2 ^ Nat.log 2 (L.length + 1) := by positivity
      omega
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

lemma terms_pos (j : ℕ) : ∀ x ∈ terms j, 0 < x := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    have hd : 0 < divisor (terms j) := by
      rcases divisor_cases (terms j) with h | h
      · omega
      · exact ih _ h
    intro x hx
    rw [terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (next_least _ hd).1.1

lemma history_next_least (n : ℕ) :
    IsLeast (candidates (History n) (divisor (History n))) (next (History n)) := by
  apply next_least
  rcases divisor_cases (History n) with h | h
  · omega
  · exact terms_pos _ _ h

lemma a_one : a 1 = 1 := by
  rw [← history_getD (by decide) (n := 2) (by decide) (by decide)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [← history_getD (by decide) (n := 2) (by decide) (by decide)]
  rfl

lemma a_ne_one {i : ℕ} (hi : 2 ≤ i) : a i ≠ 1 := by
  by_cases h : i = 2
  · subst i
    simp [a_two]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [a_step (by omega)]
    exact fun he => (history_next_least n).1.2.2
      (he.symm ▸ history_mono (show 2 ≤ n by omega) (by decide : 1 ∈ History 2))

lemma divisor_power {n : ℕ} (hn : 3 ≤ 2 ^ n) :
    divisor (History (2 ^ n - 1)) = 1 := by
  unfold divisor
  rw [history_length (by omega), show 2 ^ n - 1 + 1 = 2 ^ n by omega]
  dsimp only
  rw [Nat.log_pow (by decide : 1 < 2), Nat.sub_self, if_pos rfl]

lemma divisor_mirror {n i : ℕ} (hi : 0 < i) (hip : i < 2 ^ n)
    (_hN : 3 ≤ 2 * 2 ^ n - i) :
    divisor (History (2 * 2 ^ n - i - 1)) = a i := by
  have hlen : 2 ≤ 2 * 2 ^ n - i - 1 := by omega
  have harg : 2 * 2 ^ n - i - 1 + 1 = 2 * 2 ^ n - i := by omega
  have hlog : Nat.log 2 (2 * 2 ^ n - i) = n := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ']
      omega
  unfold divisor
  rw [history_length hlen, harg]
  dsimp only
  rw [hlog, if_neg (by omega), show 2 ^ n - (2 * 2 ^ n - i - 2 ^ n) - 1 = i - 1 by omega]
  exact history_getD hi hlen (by omega)

lemma only_boundary_prime {i : ℕ} (hi : 3 ≤ i) (hp : (a i).Prime) :
    ∃ n, i = 2 ^ n ∨ i = 2 ^ (n + 1) - 1 := by
  let n := Nat.log 2 i
  have h₁ : 2 ^ n ≤ i := Nat.pow_log_le_self 2 (by omega)
  have h₂ : i < 2 * 2 ^ n := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨n, ?_⟩
  by_cases h : i = 2 ^ n
  · exact Or.inl h
  right
  rw [pow_succ']
  by_contra he
  let j := 2 * 2 ^ n - i
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hj' : j < 2 ^ n := by dsimp [j]; omega
  have hij : i = 2 * 2 ^ n - j := by dsimp [j]; omega
  have hd : divisor (History (i - 1)) = a j := by
    rw [show i - 1 = 2 * 2 ^ n - j - 1 by omega]
    exact divisor_mirror (by omega) hj' (by omega)
  have ha : a i = next (History (i - 1)) := by
    nth_rw 1 [show i = (i - 1) + 1 by omega]
    exact a_step (by omega)
  have hleast := (history_next_least (i - 1)).1
  rw [hd, ← ha] at hleast
  rcases (Nat.dvd_prime hp).mp hleast.2.1 with heq | heq
  · exact a_ne_one hj heq
  · exact hleast.2.2 (heq ▸ (mem_history_iff (by omega)).2 ⟨j, by omega, by omega, rfl⟩)

noncomputable def done (n : ℕ) : List ℕ := History (2 ^ n - 2)

lemma pow_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hn

lemma done_mono {n m : ℕ} (h : n ≤ m) : done n ⊆ done m :=
  history_mono (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 2)

lemma multiply_round {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) (hmem : y ∈ done n) :
    ∃ z ∈ done (n + 1), 0 < z ∧ y ∣ z ∧ z ∉ done n ∧
      ∀ x, 0 < x → y ∣ x → x < z → x ∈ done (n + 1) := by
  have hp := pow_four hn
  obtain ⟨i, hi, hip, hiy⟩ := (mem_history_iff (n := 2 ^ n - 2) (by omega)).1 hmem
  have hi₂ : 2 ≤ i := by
    by_contra h
    rw [show i = 1 by omega, a_one] at hiy
    omega
  let k := 2 * 2 ^ n - i
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hk' : k ≤ 2 ^ (n + 1) - 2 := by rw [pow_succ']; dsimp [k]; omega
  have hs : a k = next (History (k - 1)) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]
    exact a_step (by omega)
  have hd : divisor (History (k - 1)) = y :=
    (divisor_mirror (by omega) (show i < 2 ^ n by omega) hk).trans hiy
  have h := history_next_least (k - 1)
  rw [hd, ← hs] at h
  refine ⟨a k, (mem_history_iff (by omega)).2 ⟨k, by omega, hk', rfl⟩, h.1.1, h.1.2.1, ?_, ?_⟩
  · exact fun hx => h.1.2.2 (history_mono (by dsimp [k]; omega) hx)
  · intro x hx hxy hlt
    by_contra hnot
    exact (Nat.not_le_of_lt hlt) (h.2 ⟨hx, hxy, fun hm => hnot (history_mono (by omega) hm)⟩)

lemma multiples_by_round {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) (hm : y ∈ done n)
    (k : ℕ) : ∀ j, 0 < j → j ≤ k + 1 → y * j ∈ done (n + k) := by
  induction k with
  | zero =>
    intro j hj hj'
    simpa [show j = 1 by omega] using hm
  | succ k ih =>
    have hny : y ∈ done (n + k) := done_mono (by omega) hm
    obtain ⟨z, hz, hzpos, ⟨l, hl⟩, hznot, hsmall⟩ :=
      multiply_round (by omega) hy hny
    have hlpos : 0 < l := by
      by_contra h
      have : l = 0 := by omega
      simp [this] at hl
      omega
    have hlarge : k + 1 < l := by
      by_contra h
      exact hznot (hl ▸ ih l hlpos (by omega))
    intro j hj hj'
    change y * j ∈ done (n + k + 1)
    rcases lt_or_eq_of_le (show j ≤ l by omega) with hlt | rfl
    · exact hsmall _ (Nat.mul_pos (by omega) hj) (dvd_mul_right _ _) (by
        rw [hl]
        exact Nat.mul_lt_mul_of_pos_left hlt (by omega))
    · simpa only [← hl] using hz

open Finset
open scoped Nat.Prime

/-- The central binomial coefficient bound retains the contribution from primes in (n, 2n]. -/
lemma central_binom_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n)) *
      4 ^ (2 * n / 3) := by
  let S := (2 * n).primesLE
  let f := fun p => p ^ n.centralBinom.factorization p
  have hprod : n.centralBinom = ∏ p ∈ S, f p := by
    unfold S
    rw [Nat.primesLE_eq_filter_range, ← n.prod_pow_factorization_centralBinom]
    symm
    exact Finset.prod_filter_of_ne fun p _ hp => by
      contrapose! hp
      simp [f, Nat.factorization_eq_zero_of_not_prime _ hp]
  let U := S.filter (· ≤ n)
  let V := S.filter (fun p => ¬ p ≤ n)
  have hsplit : (∏ p ∈ U, f p) * (∏ p ∈ V, f p) = ∏ p ∈ S, f p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hcardV : V.card = π (2 * n) - π n := by
    have hv : V = (2 * n).primesLE \ n.primesLE := by
      ext p
      simp only [V, S, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
      tauto
    rw [hv, Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega)),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hV : (∏ p ∈ V, f p) ≤ (2 * n) ^ (π (2 * n) - π n) := by
    rw [← hcardV, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
  let A := U.filter (· ≤ Nat.sqrt (2 * n))
  let B := U.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))
  have hsplit' : (∏ p ∈ A, f p) * (∏ p ∈ B, f p) = ∏ p ∈ U, f p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hA : (∏ p ∈ A, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    calc
      _ ≤ ∏ _p ∈ A, 2 * n :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ _ := by
        rw [Finset.prod_const]
        apply Nat.pow_le_pow_right (by omega)
        calc
          A.card ≤ (Icc 1 (Nat.sqrt (2 * n))).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [A, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
            exact Finset.mem_Icc.mpr ⟨hp.1.1.2.one_lt.le, hp.2⟩
          _ = _ := by simp
  have hB : (∏ p ∈ B, f p) ≤ 4 ^ (2 * n / 3) := by
    let T := B.filter (· ≤ 2 * n / 3)
    have ht : (∏ p ∈ T, f p) = ∏ p ∈ B, f p := by
      apply Finset.prod_filter_of_ne
      intro p hp hp'
      simp only [B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
      by_contra hpt
      apply hp'
      simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.1.2 (by omega : 2 * n < 3 * p)]
    rw [← ht]
    calc
      _ ≤ ∏ p ∈ T, p := by
        apply Finset.prod_le_prod'
        intro p hp
        simp only [T, B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
        have hp' : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp (by omega)
        exact (pow_right_mono₀ hp.1.1.1.2.one_lt.le
          (Nat.factorization_choose_le_one hp')).trans (pow_one p).le
      _ ≤ primorial (2 * n / 3) := by
        rw [primorial]
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          simp only [T, B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.1.1.1.2⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow _
  rw [hprod, ← hsplit, ← hsplit']
  calc
    _ ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) *
      (2 * n) ^ (π (2 * n) - π n) := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hV
    _ = _ := by rw [mul_right_comm, pow_add]

lemma large_exponent_bound {j : ℕ} (hj : 9 ≤ j) :
    6 * ((j + 1) * (3 * 2 ^ (j + 1) + 1)) + 1 ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ' 4 j, pow_succ' 2 (j + 1)]
    have ha : j + 1 + 1 ≤ 2 * (j + 1) := by omega
    have hb : 3 * (2 * 2 ^ (j + 1)) + 1 ≤ 2 * (3 * 2 ^ (j + 1) + 1) := by omega
    have hc := Nat.mul_le_mul ha hb
    rw [show 2 * (j + 1) * (2 * (3 * 2 ^ (j + 1) + 1)) =
      4 * ((j + 1) * (3 * 2 ^ (j + 1) + 1)) by ring] at hc
    omega

/-- The binomial estimate gives an interval count whenever its elementary exponent bound holds. -/
lemma prime_interval_of_exponent {x b t : ℕ} (hbase : x ≤ 2 ^ b)
    (hsq : Nat.sqrt x ≤ t) (he : 3 * (b * (3 * t + 1)) + 1 ≤ x)
    (hx : 8 ≤ x) : π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  let n := x / 2
  have hn : 2 < n := by dsimp [n]; omega
  have hnx : 2 * n ≤ x := by dsimp [n]; omega
  have hsq' : Nat.sqrt (2 * n) ≤ Nat.sqrt x := Nat.sqrt_le_sqrt hnx
  have hm : π (2 * n) ≤ π x := Nat.monotone_primeCounting hnx
  by_contra h
  change ¬ (π n + (2 * Nat.sqrt x - 1) ≤ π x) at h
  have hb : Nat.sqrt (2 * n) + (π (2 * n) - π n) + 1 ≤ 3 * t + 1 := by omega
  have hpow : b * (3 * t + 1) + 2 * (2 * n / 3) ≤ 2 * n := by
    have he' : 3 * (b * (3 * t + 1)) ≤ 2 * n := by dsimp [n]; omega
    omega
  apply (Nat.not_le_of_lt (Nat.four_pow_lt_mul_centralBinom n (by omega)))
  calc
    _ ≤ n * ((2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n)) *
      4 ^ (2 * n / 3)) := Nat.mul_le_mul_left _ (central_binom_bound n hn)
    _ ≤ (2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n) + 1) *
      4 ^ (2 * n / 3) := by
        rw [← mul_assoc, pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ (2 ^ b) ^ (3 * t + 1) * 4 ^ (2 * n / 3) := by
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left (hnx.trans hbase) _).trans
        (Nat.pow_le_pow_right (by positivity) hb)
    _ ≤ 4 ^ n := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hpow

lemma prime_interval_large {x : ℕ} (hx : 4 ^ 9 ≤ x) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  let j := Nat.log 4 x
  let t := 2 ^ (j + 1)
  have hj : 9 ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have hx₁ : 4 ^ j ≤ x := Nat.pow_log_le_self _ (by omega)
  have hx₂ : x < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hsq : Nat.sqrt x < t := by
    apply Nat.sqrt_lt'.mpr
    rw [show t ^ 2 = 4 ^ (j + 1) by
      dsimp [t]
      rw [← pow_mul, mul_comm, pow_mul]
      rfl]
    exact hx₂
  apply prime_interval_of_exponent (b := 2 * (j + 1)) (t := t) _ hsq.le _ (by omega)
  · rw [pow_mul]
    exact hx₂.le
  · have he := (large_exponent_bound hj).trans hx₁
    change 6 * ((j + 1) * (3 * t + 1)) + 1 ≤ x at he
    convert he using 1
    ring

lemma prime_interval_from_24576 {x : ℕ} (hx : 24576 ≤ x) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  by_cases h₁ : x < 32768
  · exact prime_interval_of_exponent (b := 15) (t := 181) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 182 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₂ : x < 49152
  · exact prime_interval_of_exponent (b := 16) (t := 221) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 222 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₃ : x < 65536
  · exact prime_interval_of_exponent (b := 16) (t := 255) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 256 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₄ : x < 131072
  · exact prime_interval_of_exponent (b := 17) (t := 362) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 363 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₅ : x < 262144
  · exact prime_interval_of_exponent (b := 18) (t := 511) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 512 ^ 2 by omega); omega) (by omega) (by omega)
  exact prime_interval_large (by omega)

/-- A bounded trial division test for the finite prime counts. -/
def noDivisor (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if x % d = 0 then false else noDivisor x k (d + 1)

lemma noDivisor_correct (x k d : ℕ) :
    noDivisor x k d = true ↔ ∀ i, d ≤ i → i < d + k → ¬ i ∣ x := by
  induction k generalizing d with
  | zero => simp [noDivisor]; omega
  | succ k ih =>
    constructor
    · intro h i hdi hik
      by_cases hd : x % d = 0
      · simp [noDivisor, hd] at h
      by_cases he : i = d
      · subst i
        exact fun hh => hd (Nat.dvd_iff_mod_eq_zero.mp hh)
      · exact (ih (d + 1)).mp (by simpa [noDivisor, hd] using h) i (by omega) (by omega)
    · intro h
      have hd : x % d ≠ 0 := fun he => h d le_rfl (by omega) (Nat.dvd_iff_mod_eq_zero.mpr he)
      simp only [noDivisor, if_neg hd]
      exact (ih (d + 1)).mpr (fun i hi hj => h i (by omega) (by omega))

def primeTest (x : ℕ) : Bool := decide (2 ≤ x) && noDivisor x (Nat.sqrt x - 1) 2

lemma primeTest_correct (x : ℕ) : primeTest x = true ↔ x.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_correct, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, fun i hi hj => ht i hi (by omega)⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, fun i hi hj => ht i hi (by omega)⟩


private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

set_option maxRecDepth 10000 in
private lemma smallPrimes_correct : smallPrimes = (List.range 600).filter primeTest := by
  decide +kernel

private def smallPi (x : ℕ) : ℕ := smallPrimes.countP (fun p => decide (p ≤ x))

private lemma smallPi_correct {x : ℕ} (hx : x < 600) : smallPi x = π x := by
  rw [smallPi, smallPrimes_correct, List.countP_eq_length_filter, List.filter_filter]
  rw [show 600 = (x + 1) + (600 - (x + 1)) by omega, List.range_add, List.filter_append]
  have hm : ((List.range (600 - (x + 1))).map (fun i => x + 1 + i)).filter
      (fun a => decide (a ≤ x) && primeTest a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simp [show ¬ x + 1 + i ≤ x by omega]
  rw [hm, List.append_nil]
  change _ = (List.range (x + 1)).countP (fun p => decide p.Prime)
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have hpx : p ≤ x := by have := List.mem_range.mp hp; omega
  simp only [hpx, decide_true, Bool.true_and]
  exact Bool.eq_iff_iff.mpr (by simp [primeTest_correct])

private def exceptions : List ℕ := [4, 6, 8, 9, 10, 12, 14, 15, 16, 21, 25, 35, 49]

private def arithmeticCheck (x : ℕ) : Bool :=
  decide (x < 2 ∨ x ∈ exceptions) || primeTest x ||
    decide (smallPi (x / x.minFac) + (2 * x.minFac - 1) ≤ smallPi x)

private lemma arithmetic_from_block {a k x : ℕ} (ha : a ≤ x) (hx : x < a + k)
    (hc : ((List.range k).map (a + ·)).all arithmeticCheck = true) :
    arithmeticCheck x = true := by
  apply List.all_eq_true.mp hc
  exact List.mem_map.mpr ⟨x - a, List.mem_range.mpr (by omega), by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma arithmeticCheck_small {x : ℕ} (hx : x < 600) : arithmeticCheck x = true := by
  by_cases h0 : x < 50
  · exact arithmetic_from_block (a := 0) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h50 : x < 100
  · exact arithmetic_from_block (a := 50) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h100 : x < 150
  · exact arithmetic_from_block (a := 100) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h150 : x < 200
  · exact arithmetic_from_block (a := 150) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h200 : x < 250
  · exact arithmetic_from_block (a := 200) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h250 : x < 300
  · exact arithmetic_from_block (a := 250) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h300 : x < 350
  · exact arithmetic_from_block (a := 300) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h350 : x < 400
  · exact arithmetic_from_block (a := 350) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h400 : x < 450
  · exact arithmetic_from_block (a := 400) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h450 : x < 500
  · exact arithmetic_from_block (a := 450) (k := 50) (by omega) (by omega) (by decide +kernel)
  by_cases h500 : x < 550
  · exact arithmetic_from_block (a := 500) (k := 50) (by omega) (by omega) (by decide +kernel)
  exact arithmetic_from_block (a := 550) (k := 50) (by omega) (by omega) (by decide +kernel)

private lemma composite_count_small {x : ℕ} (hx : 2 ≤ x) (h : x < 600)
    (hnp : ¬ x.Prime) (he : x ∉ exceptions) :
    π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x := by
  have hc := arithmeticCheck_small h
  have hy : x / x.minFac < 600 := (Nat.div_le_self _ _).trans_lt h
  simpa [arithmeticCheck, hx.not_gt, he, hnp, primeTest_correct,
    smallPi_correct h, smallPi_correct hy] using hc

private lemma smallPrimes_sorted : smallPrimes.Pairwise (· ≤ ·) := by decide +kernel

private def noPrimeDivisor (x : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if x < p ^ 2 then true else if x % p = 0 then false else noPrimeDivisor x ps

private lemma noPrimeDivisor_correct (x : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· ≤ ·)) :
    noPrimeDivisor x ps = true ↔ ∀ p ∈ ps, p ≤ Nat.sqrt x → ¬ p ∣ x := by
  induction ps with
  | nil => simp [noPrimeDivisor]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    specialize ih hs.2
    by_cases hp : x < p ^ 2
    · simp only [noPrimeDivisor, if_pos hp, true_iff]
      intro q hq hqx
      have hpq : p ≤ q := by
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact hs.1 q hq'
      exact (Nat.not_le_of_lt ((Nat.sqrt_lt'.mpr hp).trans_le hpq) hqx).elim
    · have hpx : p ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by simpa [pow_two] using le_of_not_gt hp)
      by_cases hd : x % p = 0
      · simp only [noPrimeDivisor, if_neg hp, if_pos hd, Bool.false_eq_true, false_iff]
        exact fun h => h p List.mem_cons_self hpx (Nat.dvd_iff_mod_eq_zero.mpr hd)
      · rw [noPrimeDivisor, if_neg hp, if_neg hd, ih]
        constructor
        · intro h q hq hqx
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact fun hdiv => hd (Nat.dvd_iff_mod_eq_zero.mp hdiv)
          · exact h q hq' hqx
        · intro h q hq
          exact h q (List.mem_cons_of_mem _ hq)

private def boundedPrimeTest (x : ℕ) : Bool := decide (2 ≤ x) && noPrimeDivisor x smallPrimes

private lemma boundedPrimeTest_correct {x : ℕ} (hx : x < 262144) :
    boundedPrimeTest x = true ↔ x.Prime := by
  rw [boundedPrimeTest, Bool.and_eq_true, decide_eq_true_eq,
    noPrimeDivisor_correct x smallPrimes smallPrimes_sorted]
  constructor
  · rintro ⟨h₂, h⟩
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs : x.minFac ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hn)
    have hl : Nat.sqrt x < 512 := Nat.sqrt_lt'.mpr (by omega)
    have hm : x.minFac ∈ smallPrimes := by
      rw [smallPrimes_correct, List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), (primeTest_correct _).mpr hp⟩
    exact h _ hm hs (Nat.minFac_dvd x)
  · intro h
    exact ⟨h.two_le, fun p hp hpx =>
      (Nat.prime_def_le_sqrt.mp h).2 p
        (by rw [smallPrimes_correct, List.mem_filter] at hp
            exact ((primeTest_correct _).mp hp.2).two_le) hpx⟩

private def primeWitness (l u p : ℕ) : Bool :=
  boundedPrimeTest p && decide (u / 2 < p ∧ p ≤ l)

private lemma covers_checked_interval {x l u : ℕ} (hl : l ≤ x) (hu : x ≤ u)
    (hlu : u / 2 ≤ l) (hl' : l < 262144) (ps : List ℕ)
    (hs : ps.IsChain (· < ·)) (hk : 2 * Nat.sqrt u - 1 ≤ ps.length)
    (hc : ps.all (primeWitness l u) = true) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  have hsub : ps.toFinset ⊆ l.primesLE \ (u / 2).primesLE := by
    intro p hp
    have hv := List.all_eq_true.mp hc p (List.mem_toFinset.mp hp)
    simp only [primeWitness, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hpp := (boundedPrimeTest_correct (hv.2.2.trans_lt hl')).mp hv.1
    simp [Nat.mem_primesLE, hpp, hv.2.2, hv.2.1.not_ge]
  have hcard := Finset.card_le_card hsub
  have hnodup : ps.Nodup := (List.isChain_iff_pairwise.mp hs).imp (fun h => h.ne)
  rw [List.toFinset_card_of_nodup hnodup,
    Finset.card_sdiff_of_subset (Nat.primesLE_mono hlu), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  have hlow : π (x / 2) ≤ π (u / 2) := Nat.monotone_primeCounting (by omega)
  have hhigh : π l ≤ π x := Nat.monotone_primeCounting hl
  have hsq := Nat.sqrt_le_sqrt hu
  have hmon : π (u / 2) ≤ π l := Nat.monotone_primeCounting hlu
  omega

private lemma count_le_iff {x j : ℕ} : π x ≤ j ↔ x < Nat.nth Nat.Prime j := by
  change Nat.count Nat.Prime (x + 1) ≤ j ↔ _
  rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.succ_le_iff]

private lemma count_prime_pos {x : ℕ} (hx : 2 ≤ x) : 1 ≤ π x := by
  have h : π 2 = 1 := by decide
  exact h.symm ▸ Nat.monotone_primeCounting hx

private lemma prime_index {x : ℕ} (hx : x.Prime) : Nat.nth Nat.Prime (π' x) = x :=
  Nat.nth_count hx

private lemma nth_one : Nat.nth Nat.Prime 1 = 3 := by
  have h : π' 3 = 1 := by decide
  exact h ▸ prime_index Nat.prime_three

private lemma earlier_power {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    2 ^ m ≤ 2 ^ n - 2 := by
  have hp := pow_four hm
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + 1 ≤ n by omega)
  rw [pow_succ'] at h
  omega

private lemma earlier_exponent {m n : ℕ} (hm : 2 ≤ m)
    (h : 2 ^ m - 1 ≤ 2 ^ n - 2) : m < n := by
  by_contra hh
  have hp := pow_four hm
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ m by omega)
  omega

private def PairAt (n : ℕ) : Prop :=
  a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
    a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)

private lemma small_prime_seen {n x : ℕ} (hn : 3 ≤ n) (hx : x.Prime)
    (hidx : π' x < 2 * n - 4) (ha₃ : a 3 = 3)
    (prev : ∀ m, 3 ≤ m → m < n → PairAt m) : x ∈ done n := by
  have hp := pow_four (show 2 ≤ n - 1 by omega)
  have hp' : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).2
  let j := π' x
  have hix : Nat.nth Nat.Prime j = x := prime_index hx
  by_cases hj : j < 2
  · have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with he | he
    · exact ⟨2, by omega, by omega,
        a_two.trans ((by simpa [he, Nat.nth_prime_zero_eq_two] using hix) : 2 = x)⟩
    · exact ⟨3, by omega, by omega,
        ha₃.trans ((by simpa [he, nth_one] using hix) : 3 = x)⟩
  let m := (j + 4) / 2
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hmn : m < n := by change j < 2 * n - 4 at hidx; dsimp [m]; omega
  have hp' := earlier_power (by omega : 2 ≤ m) hmn
  have hp'' := pow_four (by omega : 2 ≤ m)
  have hcases : j = 2 * m - 4 ∨ j = 2 * m - 3 := by dsimp [m]; omega
  rcases hcases with h | h
  · exact ⟨2 ^ m - 1, by omega, by omega, (prev m hm hmn).1.trans (h ▸ hix)⟩
  · exact ⟨2 ^ m, by omega, by omega, (prev m hm hmn).2.trans (h ▸ hix)⟩

private lemma later_prime_missing {n j : ℕ} (hn : 3 ≤ n) (hj : 2 * n - 4 ≤ j)
    (ha₃ : a 3 = 3) (ha₄ : a 4 = 4)
    (prev : ∀ m, 3 ≤ m → m < n → PairAt m) : Nat.nth Nat.Prime j ∉ done n := by
  intro hx
  have hp := pow_four (by omega : 2 ≤ n)
  obtain ⟨i, hi, hin, hix⟩ := (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).1 hx
  have hprime : (a i).Prime := hix ▸ Nat.prime_nth_prime j
  have hstrict (k : ℕ) := Nat.nth_lt_nth Nat.infinite_setOfPred_prime (k := k) (n := j)
  by_cases hsmall : i < 3
  · have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 1) (a_one ▸ hprime)
    · have hlt := (hstrict 0).mpr (show 0 < j by omega)
      rw [Nat.nth_prime_zero_eq_two] at hlt
      rw [a_two] at hix
      exact (ne_of_lt hlt) hix
  obtain ⟨b, hb | hb⟩ := only_boundary_prime (by omega) hprime
  · have hb₂ : 2 ≤ b := by
      by_contra h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 1 by omega)
      norm_num at hh
      omega
    by_cases he : b = 2
    · have hi₄ : i = 4 := by simpa [he] using hb
      rw [hi₄, ha₄] at hprime
      exact (by decide : ¬ Nat.Prime 4) hprime
    · have hbₙ := earlier_exponent hb₂ (show 2 ^ b - 1 ≤ 2 ^ n - 2 by omega)
      have hlt := (hstrict (2 * b - 3)).mpr (show 2 * b - 3 < j by omega)
      rw [hb, (prev b (by omega) hbₙ).2] at hix
      exact (ne_of_lt hlt) hix
  · let m := b + 1
    change i = 2 ^ m - 1 at hb
    have hm : 2 ≤ m := by
      by_contra h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 1 by omega)
      norm_num at hh
      omega
    by_cases he : m = 2
    · have hi₃ : i = 3 := by simpa [he] using hb
      have hlt := (hstrict 1).mpr (show 1 < j by omega)
      rw [hi₃, ha₃] at hix
      rw [nth_one] at hlt
      exact (ne_of_lt hlt) hix
    · have hmₙ := earlier_exponent hm (show 2 ^ m - 1 ≤ 2 ^ n - 2 by omega)
      have hlt := (hstrict (2 * m - 4)).mpr (show 2 * m - 4 < j by omega)
      rw [hb, (prev m (by omega) hmₙ).1] at hix
      exact (ne_of_lt hlt) hix

private lemma boundary_mex {i q : ℕ} (hi : 3 ≤ i) (hd : divisor (History (i - 1)) = 1)
    (hq : 0 < q) (hmiss : q ∉ History (i - 1))
    (hsmall : ∀ x, 0 < x → x < q → x ∈ History (i - 1)) : a i = q := by
  have hs : a i = next (History (i - 1)) := by
    nth_rw 1 [show i = (i - 1) + 1 by omega]
    exact a_step (by omega)
  have h := history_next_least (i - 1)
  rw [hd, ← hs] at h
  have hle := h.2 (show q ∈ candidates (History (i - 1)) 1 from ⟨hq, one_dvd _, hmiss⟩)
  exact le_antisymm hle (le_of_not_gt fun hlt => h.1.2.2 (hsmall _ h.1.1 hlt))

private lemma pair_from_coverage {n : ℕ} (hn : 3 ≤ n)
    (hm₁ : Nat.nth Nat.Prime (2 * n - 4) ∉ done n)
    (hm₂ : Nat.nth Nat.Prime (2 * n - 3) ∉ done n)
    (hc : ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
      (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n) : PairAt n := by
  let p := Nat.nth Nat.Prime (2 * n - 4)
  let q := Nat.nth Nat.Prime (2 * n - 3)
  have hpq : p < q := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp := (Nat.prime_nth_prime (2 * n - 4)).pos
  have hq := (Nat.prime_nth_prime (2 * n - 3)).pos
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpow : 8 ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hidx : 2 ^ (b + 1) - 1 - 1 = 2 ^ (b + 1) - 2 := by omega
  have hdiv₁ : divisor (History (2 ^ (b + 1) - 1 - 1)) = 1 := by
    rw [pow_succ', divisor_mirror (n := b) (i := 1) (by omega) ?_ (by simpa [pow_succ'] using
      (show 3 ≤ 2 ^ (b + 1) - 1 by omega)), a_one]
    rw [pow_succ'] at hpow
    omega
  have hfirst : a (2 ^ (b + 1) - 1) = p :=
    boundary_mex (by omega) hdiv₁ hp (by simpa only [hidx, p, done] using hm₁)
      (fun x hx hxp => by simpa only [hidx, done] using hc x hx (hxp.trans hpq) (Or.inr hxp))
  have hh : History (2 ^ (b + 1) - 1) = done (b + 1) ++ [p] := by
    have hl := history_step (show 2 ≤ 2 ^ (b + 1) - 2 by omega)
    rw [show 2 ^ (b + 1) - 2 + 1 = 2 ^ (b + 1) - 1 by omega] at hl
    have he := a_step (show 2 ≤ 2 ^ (b + 1) - 2 by omega)
    rw [show 2 ^ (b + 1) - 2 + 1 = 2 ^ (b + 1) - 1 by omega, hfirst] at he
    rw [hl, ← he]
    rfl
  have hsecond : a (2 ^ (b + 1)) = q := by
    apply boundary_mex (by omega) (divisor_power (by omega)) hq
    · rw [hh, List.mem_append, List.mem_singleton]
      exact fun h => h.elim hm₂ (ne_of_gt hpq)
    · intro x hx hlt
      rw [hh, List.mem_append, List.mem_singleton]
      by_cases hx' : x.Prime
      · have hix := prime_index hx'
        have hiq : π' x < 2 * (b + 1) - 3 :=
          (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by simpa only [hix] using hlt)
        by_cases he : π' x = 2 * (b + 1) - 4
        · right
          simpa only [he] using hix.symm
        · left
          have hip : π' x < 2 * (b + 1) - 4 := by omega
          exact hc x hx hlt (Or.inr (by rw [← hix]; exact
            (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hip))
      · exact Or.inl (hc x hx hlt (Or.inl hx'))
  exact ⟨hfirst, hsecond⟩

private lemma dyadic_pairs (exceptions : List ℕ)
    (ha₃ : a 3 = 3) (ha₄ : a 4 = 4)
    (arith : ∀ x, 2 ≤ x → ¬ x.Prime → x ∉ exceptions →
      π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x)
    (small : ∀ n x, 3 ≤ n → x ∈ exceptions → x < Nat.nth Nat.Prime (2 * n - 3) →
      x ∈ done n) :
    ∀ n, 3 ≤ n → PairAt n := by
  suffices ∀ n, 3 ≤ n → PairAt n ∧
    ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
      (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n by
    exact fun n hn => (this n hn).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have prev : ∀ m, 3 ≤ m → m < n → PairAt m := fun m hm hn' => (ih m hn' hm).1
    have hc : ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
        (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n := by
      intro x hx hq hp
      by_cases hx₁ : x = 1
      · subst x
        have hpow := pow_four (by omega : 2 ≤ n)
        exact history_mono (by omega : 2 ≤ 2 ^ n - 2) (by decide : 1 ∈ History 2)
      by_cases hprime : x.Prime
      · exact small_prime_seen hn hprime (by
          have hh := hp.resolve_left (not_not_intro hprime)
          exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by
            simpa only [prime_index hprime] using hh)) ha₃ prev
      by_cases hex : x ∈ exceptions
      · exact small n x hn hex hq
      let p := x.minFac
      let y := x / p
      have hpp : p.Prime := Nat.minFac_prime (by omega)
      have h₂p := hpp.two_le
      have hy : 2 ≤ y := h₂p.trans (Nat.minFac_le_div hx hprime)
      have hmul : y * p = x := Nat.div_mul_cancel (Nat.minFac_dvd x)
      have hcount : π y + (2 * p - 1) ≤ π x := arith x (by omega) hprime hex
      have hix : π x ≤ 2 * n - 3 := count_le_iff.mpr hq
      have hiy := count_prime_pos hy
      let m := n - (p - 1)
      have hm : 3 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hym : y < Nat.nth Nat.Prime (2 * m - 4) := count_le_iff.mp (by dsimp [m]; omega)
      have hyq : y < Nat.nth Nat.Prime (2 * m - 3) :=
        hym.trans ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega))
      have hmem := (ih m hmn hm).2 y (by omega) hyq (Or.inr hym)
      have hround := multiples_by_round (by omega) hy hmem (p - 1) p (by omega) (by omega)
      rwa [hmul, show m + (p - 1) = n by dsimp [m]; omega] at hround
    refine ⟨pair_from_coverage hn ?_ ?_ hc, hc⟩
    · exact later_prime_missing hn le_rfl ha₃ ha₄ prev
    · exact later_prime_missing hn (by omega) ha₃ ha₄ prev

/-- Validate a finite trace by checking the least-multiple condition at each step. -/
private def checkStep (L : List ℕ) (x : ℕ) : Bool :=
  let d := divisor L
  decide (0 < x ∧ d ∣ x ∧ x ∉ L) &&
    (List.range (x / d + 1)).all (fun i => decide (0 < i → d * i < x → d * i ∈ L))

private def checkTrace (L : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => checkStep L x && checkTrace (L ++ [x]) xs

private lemma checkStep_correct {j x : ℕ} (h : checkStep (terms j) x = true) :
    next (terms j) = x := by
  have hd : 0 < divisor (terms j) := by
    rcases divisor_cases (terms j) with h' | h'
    · omega
    · exact terms_pos _ _ h'
  have hnext : IsLeast (candidates (terms j) (divisor (terms j))) (next (terms j)) := by
    exact next_least _ hd
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  apply le_antisymm (hnext.2 h.1)
  by_contra hlt
  obtain ⟨i, hi⟩ := hnext.1.2.1
  have hip : 0 < i := by
    by_contra hh
    have hzero : i = 0 := by omega
    have := hnext.1.1
    simp [hi, hzero] at this
  have hix : divisor (terms j) * i < x := by omega
  have hdiv : i ≤ x / divisor (terms j) :=
    (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hix.le)
  exact hnext.1.2.2 (hi.symm ▸ h.2 i (by omega) hip hix)

private lemma checkTrace_correct (xs : List ℕ) (j : ℕ) (h : checkTrace (terms j) xs = true) :
    terms (j + xs.length) = terms j ++ xs := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    simp only [checkTrace, Bool.and_eq_true] at h
    have hs : terms (j + 1) = terms j ++ [x] := by
      rw [terms, checkStep_correct h.1]
    rw [List.length_cons, show j + (xs.length + 1) = j + 1 + xs.length by omega,
      ih (j + 1) (hs.symm ▸ h.2), hs, List.append_assoc]
    rfl

private def traceTail : List ℕ := [3, 4, 6, 8, 5, 7, 10, 16, 12, 20, 9, 14, 11, 13, 22, 28,
  18, 40, 24, 32, 30, 21, 15, 48, 36, 44, 27, 26, 17, 19, 34, 52,
  54, 88, 72, 96, 45, 42, 60, 64, 120, 80, 90, 56, 66, 39, 33, 70,
  63, 100, 84, 112, 50, 35, 25, 104, 78, 68, 51, 38, 23, 29, 46, 76,
  102, 136, 156, 208, 75, 105, 150, 224, 168, 200, 126, 140, 99, 117, 132, 280,
  180, 160, 240, 128, 300, 210, 135, 192, 144, 176, 108, 260, 170, 57, 85, 130,
  81, 220, 216, 288, 165, 147, 270, 256, 264, 320, 162, 196, 110, 65, 55, 98,
  153, 340, 204, 272, 190, 49, 95, 152, 114, 92, 69, 58]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma checkedTrace : checkTrace [1, 2] traceTail = true := by decide +kernel

private def traceList : List ℕ := [1, 2] ++ traceTail

private lemma traceList_correct : History 126 = traceList :=
  checkTrace_correct traceTail 0 checkedTrace

private lemma trace_a_three : a 3 = 3 := by
  rw [← history_getD (by decide) (n := 126) (by decide) (by decide), traceList_correct]
  decide

private lemma trace_a_four : a 4 = 4 := by
  rw [← history_getD (by decide) (n := 126) (by decide) (by decide), traceList_correct]
  decide

private def exceptionPosition (x : ℕ) : Bool :=
  let i := traceList.idxOf x + 1
  decide (x < 600 ∧ i ≤ 126 ∧ i ≤ 2 ^ ((smallPi x + 4) / 2) - 2 ∧
    traceList.getD (i - 1) 0 = x)

set_option maxRecDepth 10000 in
private lemma exceptionPositions_checked : exceptions.all exceptionPosition = true := by
  decide +kernel

private lemma small_composite_seen (n x : ℕ) (hn : 3 ≤ n) (he : x ∈ exceptions)
    (hx : x < Nat.nth Nat.Prime (2 * n - 3)) : x ∈ done n := by
  let i := traceList.idxOf x + 1
  have hi : 0 < i := by dsimp [i]; omega
  have hc := List.all_eq_true.mp exceptionPositions_checked x he
  change decide (x < 600 ∧ i ≤ 126 ∧ i ≤ 2 ^ ((smallPi x + 4) / 2) - 2 ∧
    traceList.getD (i - 1) 0 = x) = true at hc
  obtain ⟨hxs, hi₁, hi₂, hget⟩ := of_decide_eq_true hc
  have hnx : π x ≤ 2 * n - 3 := count_le_iff.mpr hx
  rw [smallPi_correct hxs] at hi₂
  have hexp : (π x + 4) / 2 ≤ n := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have hpow' := pow_four (show 2 ≤ n by omega)
  refine (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).2 ⟨i, hi, by omega, ?_⟩
  rwa [← history_getD hi (n := 126) (by decide) hi₁, traceList_correct]

/- Each list supplies distinct primes in the common interval `(u / 2, l]`. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma prime_interval_finite {x : ℕ} (hx : 600 ≤ x) (hx' : x < 24576) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  by_cases h1 : x ≤ 613
  · exact covers_checked_interval (l := 600) (u := 613) (by omega) (by omega)
      (by decide) (by decide)
      [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
        383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
        461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
        557, 563, 569, 571, 577, 587, 593, 599]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h2 : x ≤ 624
  · exact covers_checked_interval (l := 614) (u := 624) (by omega) (by omega)
      (by decide) (by decide)
      [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
        401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
        479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
        571, 577, 587, 593, 599, 601, 607, 613]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h3 : x ≤ 633
  · exact covers_checked_interval (l := 625) (u := 633) (by omega) (by omega)
      (by decide) (by decide)
      [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
        401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
        479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
        571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h4 : x ≤ 661
  · exact covers_checked_interval (l := 634) (u := 661) (by omega) (by omega)
      (by decide) (by decide)
      [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
        409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
        487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
        577, 587, 593, 599, 601, 607, 613, 617, 619, 631]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h5 : x ≤ 705
  · exact covers_checked_interval (l := 662) (u := 705) (by omega) (by omega)
      (by decide) (by decide)
      [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
        433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
        509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
        601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h6 : x ≤ 745
  · exact covers_checked_interval (l := 706) (u := 745) (by omega) (by omega)
      (by decide) (by decide)
      [373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
        449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
        541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
        617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691,
        701]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h7 : x ≤ 793
  · exact covers_checked_interval (l := 746) (u := 793) (by omega) (by omega)
      (by decide) (by decide)
      [397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
        467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
        569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
        643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
        733, 739, 743]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h8 : x ≤ 841
  · exact covers_checked_interval (l := 794) (u := 841) (by omega) (by omega)
      (by decide) (by decide)
      [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
        499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
        593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
        661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
        757, 761, 769, 773, 787]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h9 : x ≤ 913
  · exact covers_checked_interval (l := 842) (u := 913) (by omega) (by omega)
      (by decide) (by decide)
      [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
        547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
        619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
        709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
        809, 811, 821, 823, 827, 829, 839]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h10 : x ≤ 1005
  · exact covers_checked_interval (l := 914) (u := 1005) (by omega) (by omega)
      (by decide) (by decide)
      [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
        599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
        673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
        761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853,
        857, 859, 863, 877, 881, 883, 887, 907, 911]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h11 : x ≤ 1137
  · exact covers_checked_interval (l := 1006) (u := 1137) (by omega) (by omega)
      (by decide) (by decide)
      [569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
        643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
        733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
        823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
        911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h12 : x ≤ 1305
  · exact covers_checked_interval (l := 1138) (u := 1305) (by omega) (by omega)
      (by decide) (by decide)
      [653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
        743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
        829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
        929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
        1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
        1097, 1103, 1109, 1117, 1123, 1129]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h13 : x ≤ 1545
  · exact covers_checked_interval (l := 1306) (u := 1545) (by omega) (by omega)
      (by decide) (by decide)
      [773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
        863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
        967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
        1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123,
        1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
        1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h14 : x ≤ 1873
  · exact covers_checked_interval (l := 1546) (u := 1873) (by omega) (by omega)
      (by decide) (by decide)
      [937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
        1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
        1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201,
        1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
        1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
        1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487,
        1489, 1493, 1499, 1511, 1523, 1531, 1543]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h15 : x ≤ 2341
  · exact covers_checked_interval (l := 1874) (u := 2341) (by omega) (by omega)
      (by decide) (by decide)
      [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259,
        1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361,
        1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
        1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
        1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
        1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
        1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847,
        1861, 1867, 1871, 1873]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h16 : x ≤ 3024
  · exact covers_checked_interval (l := 2342) (u := 3024) (by omega) (by omega)
      (by decide) (by decide)
      [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
        1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
        1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
        1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
        1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
        2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
        2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221,
        2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311,
        2333, 2339, 2341]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h17 : x ≤ 4095
  · exact covers_checked_interval (l := 3025) (u := 4095) (by omega) (by omega)
      (by decide) (by decide)
      [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
        2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
        2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
        2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
        2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551,
        2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
        2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
        2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843,
        2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957,
        2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h18 : x ≤ 5721
  · exact covers_checked_interval (l := 4096) (u := 5721) (by omega) (by omega)
      (by decide) (by decide)
      [2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969,
        2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
        3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209,
        3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319,
        3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
        3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529,
        3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617,
        3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
        3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
        3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
        3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049,
        4051, 4057, 4073, 4079, 4091, 4093]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h19 : x ≤ 8317
  · exact covers_checked_interval (l := 5722) (u := 8317) (by omega) (by omega)
      (by decide) (by decide)
      [4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
        4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391,
        4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507,
        4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
        4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723,
        4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
        4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957,
        4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051,
        5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
        5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
        5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
        5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507,
        5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641,
        5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h20 : x ≤ 12633
  · exact covers_checked_interval (l := 8318) (u := 12633) (by omega) (by omega)
      (by decide) (by decide)
      [6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397,
        6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553,
        6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673,
        6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781,
        6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883,
        6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991,
        6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
        7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237,
        7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369,
        7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507,
        7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589,
        7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699,
        7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
        7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937,
        7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087,
        8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209,
        8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297,
        8311, 8317]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h21 : x ≤ 19933
  · exact covers_checked_interval (l := 12634) (u := 19933) (by omega) (by omega)
      (by decide) (by decide)
      [9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099,
        10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211,
        10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321,
        10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457,
        10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597,
        10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709,
        10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847,
        10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957,
        10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087,
        11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213,
        11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329,
        11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471,
        11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597,
        11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743,
        11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863,
        11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969,
        11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101,
        12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227,
        12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343,
        12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457,
        12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553,
        12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact covers_checked_interval (l := 19934) (u := 24575) (by omega) (by omega)
    (by decide) (by decide)
    [16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943,
      16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053,
      17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203,
      17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341,
      17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449,
      17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573,
      17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707,
      17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839,
      17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959,
      17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077,
      18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199,
      18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307,
      18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433,
      18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541,
      18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719,
      18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899,
      18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037,
      19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183,
      19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309,
      19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429,
      19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531,
      19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687,
      19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801,
      19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma composite_count (x : ℕ) (hx : 2 ≤ x) (hp : ¬ x.Prime)
    (he : x ∉ exceptions) : π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x := by
  by_cases hsmall : x < 600
  · exact composite_count_small hx hsmall hp he
  have hinterval : π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
    by_cases hlarge : 24576 ≤ x
    · exact prime_interval_from_24576 hlarge
    · exact prime_interval_finite (by omega) (by omega)
  have hfac := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have h₁ : π (x / x.minFac) ≤ π (x / 2) :=
    Nat.monotone_primeCounting (Nat.div_le_div_left hfac (by decide))
  have h₂ : x.minFac ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hp)
  omega

lemma complete_proof :
    (∀ n : ℕ, n ≠ 0 → n ≠ 2 → (a (2 ^ n)).Prime) ∧
    (∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) := by
  have hpairs := dyadic_pairs exceptions trace_a_three trace_a_four composite_count small_composite_seen
  refine ⟨?_, hpairs⟩
  intro n h₀ h₂
  by_cases h₁ : n = 1
  · subst n
    exact a_two ▸ Nat.prime_two
  · rw [(hpairs n (by omega)).2]
    exact Nat.prime_nth_prime _
end Proof_S_oeis_a109852

open Set

theorem union_prime (a : ℕ → ℕ)
    (h1 : a 1 = 1) (h2 : a 2 = 2) (h3 : a 3 = 3) (h4 : a 4 = 4)
    (hpair : ∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) :
    ({m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a (2 ^ n - 1) = m} ∪
      {m : ℕ | ∃ n : ℕ, a (2 ^ n) = m}) =
        {m : ℕ | m = 1 ∨ m = 4 ∨ m.Prime} := by
  ext m
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, h⟩)
    · by_cases hs : n < 3
      · interval_cases n <;> norm_num at hn h ⊢ <;> simp_all [Nat.prime_three]
      · right; right; rw [← h, (hpair n (by omega)).1]; exact Nat.prime_nth_prime _
    · by_cases hs : n < 3
      · interval_cases n <;> norm_num at h ⊢ <;> simp_all [Nat.prime_two]
      · right; right; rw [← h, (hpair n (by omega)).2]; exact Nat.prime_nth_prime _
  · rintro (rfl | rfl | hp)
    · right; exact ⟨0, by simpa using h1⟩
    · right; exact ⟨2, by simpa using h4⟩
    · by_cases hp2 : m = 2
      · subst m; right; exact ⟨1, by simpa using h2⟩
      by_cases hp3 : m = 3
      · subst m; left; exact ⟨2, by norm_num [h3]⟩
      have hcount2 : Nat.count Nat.Prime 2 = 0 := by decide
      have hcount3 : Nat.count Nat.Prime 3 = 1 := by decide
      have hzero : Nat.nth Nat.Prime 0 = 2 := by simpa [hcount2] using (Nat.nth_count Nat.prime_two)
      have hone : Nat.nth Nat.Prime 1 = 3 := by simpa [hcount3] using (Nat.nth_count Nat.prime_three)
      let j := Nat.count Nat.Prime m
      have hj : 2 ≤ j := by
        by_contra h; have hsmall : j = 0 ∨ j = 1 := by omega
        rcases hsmall with h | h
        · exact hp2 (by simpa [j,h,hzero] using (Nat.nth_count hp).symm)
        · exact hp3 (by simpa [j,h,hone] using (Nat.nth_count hp).symm)
      rcases Nat.mod_two_eq_zero_or_one j with he | ho
      · left; let n := j / 2 + 2
        have hn : 3 ≤ n := by dsimp [n]; omega
        refine ⟨n, by omega, ?_⟩
        rw [(hpair n hn).1]
        have : 2 * n - 4 = j := by dsimp [n]; omega
        rw [this]; exact Nat.nth_count hp
      · right; let n := j / 2 + 2
        have hn : 3 ≤ n := by dsimp [n]; omega
        refine ⟨n, ?_⟩
        rw [(hpair n hn).2]
        have : 2 * n - 3 = j := by dsimp [n]; omega
        rw [this]; exact Nat.nth_count hp

open OMA.S_oeis_a109853

theorem target_unique (a b : ℕ → ℕ) (ha : IsA109852 a) (hb : IsA109852 b) :
    ∀ i, 1 ≤ i → a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h1 : i = 1
    · subst i; exact ha.1.trans hb.1.symm
    have hi2 : 2 ≤ i := by omega
    let n := Nat.log 2 i
    have hn : 1 ≤ n := by
      dsimp [n]
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      simpa using hi2
    let p := 2 ^ n
    have hp : p ≤ i := Nat.pow_log_le_self 2 (by omega)
    have hupper : i < p + p := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
      dsimp [p, n]
      simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using h
    have hprev : ∀ j, 1 ≤ j → j < i → a j = b j := by
      intro j hj hji
      exact ih j hji hj
    by_cases hpi : i = p
    · have hs : {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j < p → a j ≠ m} =
        {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j < p → b j ≠ m} := by
        ext m; simp only [Set.mem_setOf_eq]
        have he : (∀ j : ℕ, 1 ≤ j → j < p → a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < p → b j ≠ m) := by
          apply forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjp => ?_
          rw [hprev j hj (by omega)]
        exact and_congr_right (fun _ => he)
      have hA := (ha.2 n hn).1
      have hB := (hb.2 n hn).1
      change IsLeast _ (a p) at hA
      change IsLeast _ (b p) at hB
      rw [hs] at hA
      rw [hpi]
      exact IsLeast.unique hA hB
    · let k := i - p
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkp : k < p := by dsimp [k]; omega
      have heq : p + k = i := by dsimp [k]; omega
      have hmirror : 1 ≤ p - k ∧ p - k < i := by omega
      have hs : {m : ℕ | 0 < m ∧ a (p - k) ∣ m ∧ ∀ j : ℕ, 1 ≤ j → j < p + k → a j ≠ m} =
        {m : ℕ | 0 < m ∧ b (p - k) ∣ m ∧ ∀ j : ℕ, 1 ≤ j → j < p + k → b j ≠ m} := by
        ext m; simp only [Set.mem_setOf_eq]
        rw [hprev (p-k) hmirror.1 hmirror.2]
        have he : (∀ j : ℕ, 1 ≤ j → j < p+k → a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < p+k → b j ≠ m) := by
          apply forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjp => ?_
          rw [hprev j hj (by omega)]
        exact and_congr_right (fun _ => and_congr_right (fun _ => he))
      have hA := (ha.2 n hn).2 k hk hkp
      have hB := (hb.2 n hn).2 k hk hkp
      change IsLeast _ (a (p+k)) at hA
      change IsLeast _ (b (p+k)) at hB
      rw [hs] at hA
      rw [← heq]
      exact IsLeast.unique hA hB

open OMA.S_oeis_a109852 Proof_S_oeis_a109852

theorem source_least {N d : ℕ} (hN : 3 ≤ N) (hd : divisor (History (N-1)) = d) :
    IsLeast {m : ℕ | 0 < m ∧ d ∣ m ∧ ∀ j, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m} (OMA.S_oeis_a109852.a N) := by
  have hs := history_next_least (N-1)
  rw [hd] at hs
  have ha : OMA.S_oeis_a109852.a N = next (History (N-1)) := by
    nth_rw 1 [show N = (N-1)+1 by omega]
    exact a_step (by omega)
  rw [ha]
  have he : candidates (History (N-1)) d =
      {m : ℕ | 0 < m ∧ d ∣ m ∧ ∀ j, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m} := by
    ext m
    simp only [candidates, Set.mem_setOf_eq, mem_history_iff (show 2 ≤ N-1 by omega)]
    simp only [not_exists, not_and]
    have hall : (∀ j : ℕ, 0 < j → j ≤ N-1 → OMA.S_oeis_a109852.a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m) := by
      constructor <;> intro h j hj hjN <;> exact h j (by omega) (by omega)
    exact and_congr_right (fun _ => and_congr_right (fun _ => hall))
  rwa [← he]

theorem source_is : OMA.S_oeis_a109853.IsA109852 OMA.S_oeis_a109852.a := by
  refine ⟨a_one, ?_⟩
  intro n hn
  have hp : 2 ≤ 2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  constructor
  · by_cases h : n = 1
    · subst n
      simp only [pow_one, a_two, Set.mem_setOf_eq]
      constructor
      · constructor
        · decide
        · intro j hj hj2
          have : j = 1 := by omega
          subst j
          rw [a_one]
          decide
      · intro m hm
        have hmpos : 0 < m := hm.1
        have := hm.2 1 (by decide) (by decide)
        rw [a_one] at this
        change 2 ≤ m
        omega
    · have hp3 : 3 ≤ 2^n := by
        have hh : 4 ≤ 2^n := by
          have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
          simpa using ht
        omega
      have hs := source_least (N := 2^n) (d := 1) hp3 (divisor_power hp3)
      simpa using hs
  · intro k hk hkp
    have hN : 3 ≤ 2^n + k := by omega
    have hm : 0 < 2^n-k := by omega
    have hmi : 2^n-k < 2^n := by omega
    have hd0 := divisor_mirror (n := n) hm hmi (by omega : 3 ≤ 2 * 2^n - (2^n-k))
    have hd : divisor (History (2^n+k-1)) = OMA.S_oeis_a109852.a (2^n-k) := by
      convert hd0 using 1 <;> congr 2 <;> omega
    exact source_least hN hd

theorem OMA.solution : type_of% @OMA.S_oeis_a109853.main := by
  intro a ha
  have he : ∀ n : ℕ, 1 ≤ n → a n = OMA.S_oeis_a109852.a n :=
    target_unique a OMA.S_oeis_a109852.a ha source_is
  have hpairs : ∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3) := by
    intro n hn
    have hp : 2 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega)
    rw [he (2 ^ n - 1) (by omega), he (2 ^ n) (by omega)]
    exact Proof_S_oeis_a109852.complete_proof.2 n hn
  refine ⟨?_, ?_, ?_⟩
  · intro n hn0 hn2
    rw [he (2 ^ n) (Nat.two_pow_pos n)]
    exact Proof_S_oeis_a109852.complete_proof.1 n hn0 hn2
  · intro n hn
    exact (hpairs n (by omega)).2
  · apply union_prime a
    · rw [he 1 (by decide)]; exact Proof_S_oeis_a109852.a_one
    · rw [he 2 (by decide)]; exact Proof_S_oeis_a109852.a_two
    · rw [he 3 (by decide)]; exact Proof_S_oeis_a109852.trace_a_three
    · rw [he 4 (by decide)]; exact Proof_S_oeis_a109852.trace_a_four
    · exact hpairs
