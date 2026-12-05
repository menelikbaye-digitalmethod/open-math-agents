import OMAStatements.S_oeis_a387231

namespace OMA.R_oeis_a387231_R1

open OMA.S_oeis_a387231

/-- Each positive odd square occurs. Its square root is eligible under exactly the same rule. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

/-- Every fixed point belongs to the list in the conjecture. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n = n →
  n ∈ ({1, 2, 8, 15, 32, 44, 50, 60, 90, 182, 198, 220} : Finset ℕ)

section

private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self] <;> rfl

private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

private theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k] <;> rfl

private theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

private theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k =>
      change next (terms k) ∈ next (terms k) :: terms k
      simp

private theorem mem_terms (k m : ℕ) :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [2, 1] ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨2, by decide, by decide, a_head 0⟩
        · exact ⟨1, by decide, by decide, a_one⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · simp [a_one]
        · rw [a_head 0]
          decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, he⟩)
        · exact ⟨k + 3, by omega, by omega, a_next k⟩
        · exact ⟨i, hi, by omega, he⟩
      · rintro ⟨i, hi, hik, he⟩
        by_cases h : i ≤ k + 2
        · exact Or.inr ⟨i, hi, h, he⟩
        · have h' : i = k + 3 := by omega
          rw [h', a_next] at he
          exact Or.inl he.symm

private theorem sharing_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hypos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hypos) (Nat.dvd_gcd hx hy))

private theorem next_spec (l : List ℕ) (hx : 1 < l.headD 0)
    (hdiff : l.headD 0 ≠ l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧
      ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd (next l) (l.headD 0)) ∨
        (l.headD 0 < l.getD 1 0 ∧ Nat.gcd (next l) (l.headD 0) = 1)) := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {m : ℕ | m ∈ l}) (by simp))
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  rcases lt_or_gt_of_ne hdiff with h | h
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B (l.headD 0) + 1)
    refine ⟨q, hq.pos, ?_, Or.inr ⟨h, ?_⟩⟩
    · intro hmem
      have hl := hB hmem
      change q ≤ B at hl
      have := le_max_left B (l.headD 0)
      omega
    · apply hq.coprime_iff_not_dvd.mpr
      apply Nat.not_dvd_of_pos_of_lt (by omega)
      have := le_max_right B (l.headD 0)
      omega
  · let v := l.headD 0 * (B + 1)
    have hle : B + 1 ≤ v := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨v, by omega, ?_, Or.inl ⟨h, sharing_dvd hx (dvd_mul_right _ _) dvd_rfl (by omega)⟩⟩
    intro hm
    have hh := hB hm
    change v ≤ B at hh
    omega

private theorem history (k : ℕ) : 1 ∈ terms k ∧ 1 < (terms k).headD 0 ∧
    (terms k).headD 0 ≠ (terms k).getD 1 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hs := next_spec (terms k) ih.2.1 ih.2.2
      rw [terms_succ]
      refine ⟨List.mem_cons_of_mem _ ih.1, ?_, ?_⟩
      · change 1 < next (terms k)
        have hnot : next (terms k) ≠ 1 := fun he => hs.2.1 (he.symm ▸ ih.1)
        omega
      · rw [getD_one_cons]
        change next (terms k) ≠ (terms k).headD 0
        intro he
        apply hs.2.1
        rw [he]
        exact head_mem k

/-- At each index after the two seeds, the term is the least unused positive admissible value. -/
private theorem step {n : ℕ} (hn : 3 ≤ n) :
    (∀ i, 1 ≤ i → i < n → a i ≠ a n) ∧
    ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd (a n) (a (n - 1))) ∨
      (a (n - 1) < a (n - 2) ∧ Nat.gcd (a n) (a (n - 1)) = 1)) ∧
    (∀ m, 0 < m → (∀ i, 1 ≤ i → i < n → a i ≠ m) →
      ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
        (a (n - 1) < a (n - 2) ∧ Nat.gcd m (a (n - 1)) = 1)) → a n ≤ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    a_next k, a_head k, ← second_at k]
  have hs := next_spec (terms k) (history k).2.1 (history k).2.2
  refine ⟨?_, hs.2.2, ?_⟩
  · intro i hi hlt h
    exact hs.2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)
  · intro m hm fresh eligible
    unfold next
    apply Nat.sInf_le
    refine ⟨hm, ?_, eligible⟩
    intro h
    obtain ⟨i, hi, hlt, he⟩ := (mem_terms k _).mp h
    exact fresh i hi (by omega) he

private theorem a_large {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_head]
  exact (history k).2.1

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h : n = 1
  · rw [h, a_one]
    decide
  · exact lt_trans zero_lt_one (a_large (by omega : 2 ≤ n))

private theorem a_injective : Function.Injective a := by
  have hlt : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    by_cases hi : i = 0
    · have hp := a_pos (show 1 ≤ j by omega)
      rw [hi] at he
      change 0 = a j at he
      omega
    by_cases hj : 3 ≤ j
    · exact (step hj).1 i (by omega) hij he
    · have h1 : i = 1 := by omega
      have ha := a_large (by omega : 2 ≤ j)
      rw [h1, a_one] at he
      omega
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

private theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ n > N, m < a n := by
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage a_injective.injOn).bddAbove
  refine ⟨N, ?_⟩
  intro n hn
  by_contra! h
  exact (not_le_of_gt hn) (hN (show n ∈ a ⁻¹' Set.Iic m from h))

private theorem common_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, Nat.minFac_prime (by omega), hp.trans (Nat.gcd_dvd_left _ _),
    hp.trans (Nat.gcd_dvd_right _ _)⟩

private theorem prime_of_share {q y : ℕ} (hq : q.Prime) (h : 1 < Nat.gcd y q) : q ∣ y := by
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right y q) with he | he
  · omega
  · simpa only [he] using Nat.gcd_dvd_left y q

private theorem factors_unbounded (B : ℕ) : ∃ n q : ℕ, 1 ≤ n ∧ q.Prime ∧ B < q ∧ q ∣ a n := by
  by_contra habs
  obtain ⟨Q, hQB, hQ⟩ := Nat.exists_infinite_primes (B + 1)
  have hnone {n : ℕ} (hn : 1 ≤ n) : ¬Q ∣ a n := fun h => habs ⟨n, Q, hn, hQ, by omega, h⟩
  obtain ⟨N, hN⟩ := eventually_large ((B + 1) * Q)
  let n := N + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hbig := hN n (by dsimp [n]; omega)
  obtain ⟨_, hcase, hmin⟩ := step hn
  rcases hcase with ⟨hcmp, _⟩ | ⟨hcmp, _⟩
  · let r := (a (n - 1)).minFac
    have hx := a_large (show 2 ≤ n - 1 by omega)
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ a (n - 1) := Nat.minFac_dvd _
    have hrB : r ≤ B := by
      by_contra! h
      exact habs ⟨n - 1, r, by omega, hr, h, hrd⟩
    have hle := hmin (r * Q) (Nat.mul_pos hr.pos hQ.pos) (by
      intro i hi _ he
      exact hnone hi (he.symm ▸ dvd_mul_left Q r))
      (Or.inl ⟨hcmp, sharing_dvd hr.one_lt (dvd_mul_right _ _) hrd (by omega)⟩)
    exact (not_le_of_gt hbig) (hle.trans (Nat.mul_le_mul_right Q (by omega)))
  · have hf : Nat.Coprime Q (a (n - 1)) := hQ.coprime_iff_not_dvd.mpr (hnone (by omega))
    have hle := hmin Q hQ.pos (by
      intro i hi _ he
      exact hnone hi (he.symm ▸ dvd_rfl)) (Or.inr ⟨hcmp, hf⟩)
    exact (not_le_of_gt hbig) (hle.trans (Nat.le_mul_of_pos_left _ (by omega)))

private theorem every_even (m : ℕ) (hm : 1 ≤ m) (heven : Even m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  by_contra habs
  obtain ⟨N, hN⟩ := eventually_large m
  have missing {i : ℕ} (hi : 1 ≤ i) : a i ≠ m := fun he => habs ⟨i, hi, he⟩
  have rising_coprime {i : ℕ} (hi : N + 2 ≤ i) (hup : a (i - 1) < a i) :
      Nat.Coprime m (a i) := by
    by_contra! h
    have hs := a_large (show 2 ≤ i by omega)
    have hg := Nat.gcd_pos_of_pos_right m (show 0 < a i by omega)
    have hmin := (step (show 3 ≤ i + 1 by omega)).2.2 m hm (fun j hj _ => missing hj)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hmin
    exact (not_le_of_gt (hN _ (by omega))) (hmin (Or.inl ⟨hup, by change Nat.gcd m (a i) ≠ 1 at h; omega⟩))
  have coprime_rising {i : ℕ} (hi : N + 2 ≤ i) (hc : Nat.Coprime m (a i)) :
      a (i - 1) < a i := by
    by_contra! h
    have hne : a i ≠ a (i - 1) := by
      intro he
      have := a_injective he
      omega
    have hmin := (step (show 3 ≤ i + 1 by omega)).2.2 m hm (fun j hj _ => missing hj)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hmin
    exact (not_le_of_gt (hN _ (by omega))) (hmin (Or.inr ⟨by omega, hc⟩))
  let B := max m (∑ i ∈ Finset.range (N + 4), a i)
  obtain ⟨j, q, hj, hq, hqB, hjq⟩ := factors_unbounded B
  have hqm : m < q := (le_max_left _ _).trans_lt hqB
  have hqcop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hqm)
  have hex : ∃ i, 1 ≤ i ∧ q ∣ a i := ⟨j, hj, hjq⟩
  let t := Nat.find hex
  obtain ⟨ht, htd⟩ : 1 ≤ t ∧ q ∣ a t := Nat.find_spec hex
  have hnot {i : ℕ} (hi : 1 ≤ i) (hit : i < t) : ¬q ∣ a i := fun h => Nat.find_min hex hit ⟨hi, h⟩
  have htlarge : N + 4 ≤ t := by
    by_contra! h
    have hle : a t ≤ ∑ i ∈ Finset.range (N + 4), a i :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    exact (not_le_of_gt hqB) ((Nat.le_of_dvd (a_pos ht) htd).trans (hle.trans (le_max_right _ _)))
  have ht3 : 3 ≤ t := by omega
  obtain ⟨fresh, hcase, hmin⟩ := step ht3
  obtain ⟨fresh', hcase', hmin'⟩ := step (show 3 ≤ t + 1 by omega)
  rw [show t + 1 - 2 = t - 1 by omega, show t + 1 - 1 = t by omega] at hcase' hmin'
  have qfresh (i : ℕ) (hi : 1 ≤ i) (hit : i < t) : a i ≠ q := fun he =>
    hnot hi hit (he.symm ▸ dvd_rfl)
  rcases hcase with ⟨hup, hshare⟩ | ⟨hdown, _⟩
  · obtain ⟨r, hr, hrt, hrprev⟩ := common_prime hshare
    have hrq : r ≠ q := fun he => hnot (show 1 ≤ t - 1 by omega) (by omega) (he ▸ hrprev)
    have hrcomp : Nat.Coprime r q := hr.coprime_iff_not_dvd.mpr (fun h =>
      hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
    have hdiv := hrcomp.mul_dvd_of_dvd_of_dvd hrt htd
    have hminrq := hmin (r * q) (Nat.mul_pos hr.pos hq.pos) (by
      intro i hi hit he
      exact hnot hi hit (he.symm ▸ dvd_mul_left q r))
      (Or.inl ⟨hup, sharing_dvd hr.one_lt (dvd_mul_right _ _) hrprev (a_pos (by omega))⟩)
    have hprod : a t = r * q := le_antisymm hminrq (Nat.le_of_dvd (a_pos ht) hdiv)
    have hmold : Nat.Coprime m (a (t - 1)) := rising_coprime (by omega) (by
      rw [show t - 1 - 1 = t - 2 by omega]; exact hup)
    have hmr : Nat.Coprime m r := (Nat.Coprime.coprime_dvd_left hrprev hmold.symm).symm
    have hmt : Nat.Coprime m (a t) := by rw [hprod]; exact hmr.mul_right hqcop.symm
    have hnewup := coprime_rising (show N + 2 ≤ t by omega) hmt
    have hqsmall : q < a t := by
      rw [hprod]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr.one_lt hq.pos
    have hqfresh' (i : ℕ) (hi : 1 ≤ i) (hit : i < t + 1) : a i ≠ q := by
      by_cases hie : i = t
      · rw [hie]; omega
      · exact qfresh i hi (by omega)
    have hsmall := hmin' q hq.pos hqfresh' (Or.inl ⟨hnewup,
      sharing_dvd hq.one_lt dvd_rfl htd (a_pos ht)⟩)
    have hshares : 1 < Nat.gcd (a (t + 1)) (a t) := by
      rcases hcase' with h | h
      · exact h.2
      · omega
    obtain ⟨s, hs, hsnext, hst⟩ := common_prime hshares
    rw [hprod] at hst
    have hfinal : a (t + 1) = q := by
      rcases (hs.dvd_mul).mp hst with hsr | hsq
      · have h := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
        have hrnext : r ∣ a (t + 1) := by simpa only [h] using hsnext
        have hle := hmin (a (t + 1)) (a_pos (by omega)) (fun i hi hit => fresh' i hi (by omega))
          (Or.inl ⟨hup, sharing_dvd hr.one_lt hrnext hrprev (a_pos (by omega))⟩)
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq
        have hh : q ∣ a (t + 1) := by simpa only [he] using hsnext
        exact le_antisymm hsmall (Nat.le_of_dvd (a_pos (by omega)) hh)
    have hc : Nat.Coprime m (a (t + 1)) := by rw [hfinal]; exact hqcop.symm
    have h := coprime_rising (show N + 2 ≤ t + 1 by omega) hc
    rw [show t + 1 - 1 = t by omega, hfinal] at h
    omega
  · have hqprev : Nat.Coprime q (a (t - 1)) := hq.coprime_iff_not_dvd.mpr (hnot (by omega) (by omega))
    have hval : a t = q := le_antisymm (hmin q hq.pos qfresh (Or.inr ⟨hdown, hqprev⟩))
      (Nat.le_of_dvd (a_pos ht) htd)
    have hnewup := coprime_rising (show N + 2 ≤ t by omega) (show Nat.Coprime m (a t) by
      rw [hval]; exact hqcop.symm)
    have hfresh2 (i : ℕ) (hi : 1 ≤ i) (hit : i < t + 1) : a i ≠ 2 * q := by
      intro h
      by_cases h' : i = t
      · rw [h', hval] at h
        have := hq.pos
        omega
      · exact hnot hi (by omega) (h.symm ▸ dvd_mul_left q 2)
    have hshare2 : 1 < Nat.gcd (2 * q) (a t) := sharing_dvd hq.one_lt (dvd_mul_left _ _) htd (a_pos ht)
    have hq2 : 0 < 2 * q := Nat.mul_pos (by decide) hq.pos
    have hle := hmin' (2 * q) hq2 hfresh2 (Or.inl ⟨hnewup, hshare2⟩)
    have hsharenext : 1 < Nat.gcd (a (t + 1)) q := by
      rw [← hval]
      rcases hcase' with h | h
      · exact h.2
      · omega
    obtain ⟨k, hk⟩ := prime_of_share hq hsharenext
    have hk2 : 2 ≤ k := by
      have hp := a_pos (show 1 ≤ t + 1 by omega)
      have hne := fresh' t ht (by omega)
      by_contra! h
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp [hk] at hp
      · apply hne
        rwa [hk, mul_one]
    have hge : 2 * q ≤ a (t + 1) := by
      rw [hk, Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q hk2
    have hfinal := le_antisymm hle hge
    have hup' : a (t + 1 - 1) < a (t + 1) := by
      rw [show t + 1 - 1 = t by omega, hval, hfinal]
      have := hq.pos
      omega
    have hc := rising_coprime (show N + 2 ≤ t + 1 by omega) hup'
    change Nat.gcd m (a (t + 1)) = 1 at hc
    have htwo : 2 ∣ m := even_iff_two_dvd.mp heven
    have hcontr := sharing_dvd (by decide : 1 < 2) htwo (dvd_mul_right 2 q) hq2
    have hcg : Nat.gcd m (2 * q) = 1 := by simpa only [hfinal] using hc
    omega

private theorem occurs_of_square {m : ℕ} (hm : 1 ≤ m)
    (hsquare : ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_cases hsmall : m ≤ 2
  · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact ⟨1, by decide, a_one⟩
    · exact ⟨2, by decide, a_head 0⟩
  obtain ⟨n, hn, hval⟩ := hsquare
  have hlt : m < m ^ 2 := by
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) (show 0 < m by omega)
  have hn3 : 3 ≤ n := by
    by_contra! h
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · rw [a_one] at hval
      omega
    · have htwo : a 2 = 2 := a_head 0
      rw [htwo] at hval
      omega
  by_contra hmissing
  obtain ⟨_, hcase, hmin⟩ := step hn3
  have hle := hmin m hm (fun i hi _ h => hmissing ⟨i, hi, h⟩)
  rcases hcase with ⟨hup, hshare⟩ | ⟨hdown, hcop⟩
  · rw [hval] at hshare
    obtain ⟨p, hp, hd, hdx⟩ := common_prime hshare
    have hd' : p ∣ m := hp.dvd_of_dvd_pow hd
    have hprior : 1 ≤ n - 1 := by omega
    have hg := sharing_dvd hp.one_lt hd' hdx (a_pos hprior)
    have hh := hle (Or.inl ⟨hup, hg⟩)
    omega
  · rw [hval] at hcop
    have hpow : m ∣ m ^ 2 := by rw [pow_two]; exact dvd_mul_right m m
    have hc : Nat.Coprime m (a (n - 1)) := Nat.Coprime.coprime_dvd_left hpow hcop
    have hh := hle (Or.inr ⟨hdown, hc⟩)
    omega

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387231.main := by
  intro hodd hfixed
  refine ⟨⟨fun n hn => a_pos hn, a_injective.injOn, ?_⟩, hfixed⟩
  intro m hm
  rcases Nat.even_or_odd m with he | ho
  · exact every_even m hm he
  · exact occurs_of_square hm (hodd m hm ho)

end OMA.R_oeis_a387231_R1
