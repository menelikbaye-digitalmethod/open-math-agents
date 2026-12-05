import OMAStatements.S_oeis_a381420

/-!
If all prime-divisible subsequences are bounded, choose a large exponent congruent to
three modulo six. For each prime below the resulting power of two, the two nearby
multipliers give unused candidates with different weights. This bounds the prime
factors of every term, contradicting injectivity.

Once a prime divides unboundedly many terms, a missing integer would give two
further missing multiples of that prime with different weights. At sufficiently
late terms divisible by the prime, at least one of those multiples would be eligible.
-/

namespace OeisA381420Proof

open OMA.S_oeis_a381420

private theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n := by
  by_contra! h
  have hz : (Nat.digits 2 n).sum = 0 := by unfold wt at h; omega
  have he := Nat.getLast_digit_ne_zero 2 (Nat.ne_of_gt hn)
  apply he
  exact List.sum_eq_zero_iff.mp hz _ (List.getLast_mem _)

private theorem wt_step (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  cases n with
  | zero => simp [wt]
  | succ n => unfold wt; rw [Nat.digits_def' (by decide : 1 < 2) (Nat.succ_pos n)]; rfl

private theorem wt_cat {j n m : ℕ} (hn : n < 2 ^ j) :
    wt (n + 2 ^ j * m) = wt n + wt m := by
  induction j generalizing n with
  | zero => simp at hn; simp [show n = 0 by omega, wt]
  | succ j ih =>
    rw [wt_step (n + 2 ^ (j + 1) * m), wt_step n, pow_succ]
    have e : n + 2 ^ j * 2 * m = n + 2 * (2 ^ j * m) := by ring
    rw [e]
    simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [ih (by rw [pow_succ] at hn; omega), Nat.add_assoc]

private theorem wt_complement {j n : ℕ} (hn : n < 2 ^ j) :
    wt n + wt (2 ^ j - 1 - n) = j := by
  induction j generalizing n with
  | zero => simp at hn; simp [show n = 0 by omega, wt]
  | succ j ih =>
    rw [pow_succ] at hn ⊢
    rw [wt_step n, wt_step (2 ^ j * 2 - 1 - n)]
    have e : (2 ^ j * 2 - 1 - n) / 2 = 2 ^ j - 1 - n / 2 := by omega
    have r : n % 2 + (2 ^ j * 2 - 1 - n) % 2 = 1 := by omega
    rw [e]
    have h := ih (n := n / 2) (by omega)
    omega

private theorem wt_plus {j p : ℕ} (hp : p < 2 ^ j) :
    wt (p * (2 ^ j + 1)) = 2 * wt p := by
  rw [show p * (2 ^ j + 1) = p + 2 ^ j * p by ring, wt_cat hp]
  omega

/-- The low block complements the digits of the high block. -/
private theorem wt_minus {j p : ℕ} (hp : 0 < p) (h : p ≤ 2 ^ j) :
    wt (p * (2 ^ j - 1)) = j := by
  have e : p * (2 ^ j - 1) = (2 ^ j - 1 - (p - 1)) + 2 ^ j * (p - 1) := by
    generalize 2 ^ j = N at h ⊢
    rw [Nat.mul_sub_left_distrib, mul_one]
    apply (Nat.sub_eq_iff_eq_add (by nlinarith : p ≤ p * N)).2
    have ha : N - 1 - (p - 1) = N - p := by omega
    have hb : N - p + p = N := Nat.sub_add_cancel h
    rw [ha, add_right_comm, hb]
    have hc : p - 1 + 1 = p := by omega
    rw [add_comm N, ← Nat.mul_succ, show (p - 1).succ = p from hc, mul_comm]
  rw [e, wt_cat (by omega)]
  have := wt_complement (n := p - 1) (j := j) (by omega)
  omega

private noncomputable def b (k : ℕ) : ℕ := (terms k).getD 0 0

private theorem b_zero : b 0 = 3 := rfl

private theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

private theorem terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private theorem candidate_le {k x : ℕ} (hx : 0 < x) (hf : x ∉ terms k)
    (hg : 1 < Nat.gcd x (b k)) (hw : wt x ≠ wt (b k)) :
    b (k + 1) ≤ x := Nat.sInf_le (s := {y | 0 < y ∧ y ∉ terms k ∧
      1 < Nat.gcd y (b k) ∧ wt y ≠ wt (b k)}) ⟨hx, hf, hg, hw⟩

private theorem common {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hpos) (Nat.dvd_gcd hx hy))

private theorem step_exists {k : ℕ} (hk : 1 < b k) :
    ∃ x : ℕ, 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (b k) ∧ wt x ≠ wt (b k) := by
  have ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {x | x ∈ terms k}) (by simp))
  let j := B + b k
  have hj : j < 2 ^ j := Nat.lt_pow_self (by decide)
  refine ⟨b k * (2 ^ j + 1), by positivity, ?_, ?_, ?_⟩
  · intro hm
    have hle := hB hm
    change b k * (2 ^ j + 1) ≤ B at hle
    have hl : 2 ^ j + 1 ≤ b k * (2 ^ j + 1) := Nat.le_mul_of_pos_left _ (by omega)
    change B + b k < 2 ^ j at hj
    omega
  · exact common hk (dvd_mul_right _ _) dvd_rfl (by omega)
  · rw [wt_plus (by change B + b k < 2 ^ j at hj; omega)]
    have := wt_pos (show 0 < b k by omega)
    omega

private theorem step (k : ℕ) : 1 < b k ∧ (0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧
    1 < Nat.gcd (b (k + 1)) (b k) ∧ wt (b (k + 1)) ≠ wt (b k)) := by
  induction k with
  | zero =>
    refine ⟨by rw [b_zero]; decide, ?_⟩
    exact Nat.sInf_mem (s := {y | 0 < y ∧ y ∉ terms 0 ∧
      1 < Nat.gcd y (b 0) ∧ wt y ≠ wt (b 0)}) (step_exists (by rw [b_zero]; decide))
  | succ k ih =>
    have hk : 1 < b (k + 1) := by
      have h := Nat.le_of_dvd ih.2.1 (Nat.gcd_dvd_left (b (k + 1)) (b k))
      omega
    exact ⟨hk, Nat.sInf_mem (s := {y | 0 < y ∧ y ∉ terms (k + 1) ∧
      1 < Nat.gcd y (b (k + 1)) ∧ wt y ≠ wt (b (k + 1))}) (step_exists hk)⟩

private theorem history (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, b i = x := by
  induction k with
  | zero => simp [terms, b_zero, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases e : i = k + 1
        · exact Or.inl (e ▸ h.symm)
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

private theorem b_injective : Function.Injective b := by
  have aux : ∀ i j, i < j → b i ≠ b j := by
    intro i j hlt he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).2.2.1 ((history _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j h
  by_contra! e
  rcases lt_or_gt_of_ne e with hlt | hlt
  · exact aux i j hlt h
  · exact aux j i hlt h.symm

private theorem eventually_gt (x : ℕ) : ∃ K : ℕ, ∀ k > K, x < b k := by
  have hf := (Set.finite_Iic x).preimage b_injective.injOn
  obtain ⟨K, hK⟩ := hf.bddAbove
  exact ⟨K, fun k hk => lt_of_not_ge fun h => (not_le_of_gt hk) (hK h)⟩

private theorem three_plus (t : ℕ) : 3 ∣ 2 ^ (6 * t + 3) + 1 := by
  have h : (2 ^ 6 : ℕ) ≡ 1 [MOD 3] := by decide
  have e := (h.pow t).mul (show (2 ^ 3 : ℕ) ≡ 2 [MOD 3] by decide)
  rw [← pow_mul, ← pow_add, one_pow, one_mul] at e
  apply Nat.modEq_zero_iff_dvd.mp
  exact
    (e.add (Nat.ModEq.refl 1)).trans (show (2 + 1 : ℕ) ≡ 0 [MOD 3] by decide)

private theorem seven_minus (t : ℕ) : 7 ∣ 2 ^ (6 * t + 3) - 1 := by
  have h : (2 ^ 6 : ℕ) ≡ 1 [MOD 7] := by decide
  have e := (h.pow t).mul (show (2 ^ 3 : ℕ) ≡ 1 [MOD 7] by decide)
  rw [← pow_mul, ← pow_add, one_pow, one_mul] at e
  exact Nat.modEq_zero_iff_dvd.mp (e.sub (Nat.one_le_pow _ _ (by decide)) le_rfl (Nat.ModEq.refl 1))

private theorem recurrent_prime :
    ∃ p : ℕ, p.Prime ∧ ∀ B : ℕ, ∃ k : ℕ, B < b k ∧ p ∣ b k := by
  by_contra! h
  obtain ⟨B3, h3⟩ := h 3 (by decide)
  obtain ⟨B7, h7⟩ := h 7 (by decide)
  let t := B3 + B7
  let j := 6 * t + 3
  let N := 2 ^ j
  have hN : j < N := Nat.lt_pow_self (by decide)
  have hlarge : B3 < N - 1 ∧ B7 < N - 1 ∧ 3 < N := by
    dsimp [j, t] at hN
    omega
  have hlo : ∀ k q, q.Prime → q ∣ b k → q < N := by
    intro k
    induction k with
    | zero =>
      intro q hq hd
      rw [b_zero] at hd
      exact (Nat.le_of_dvd (by decide) hd).trans_lt hlarge.2.2
    | succ k ih =>
      intro q hq hd
      have hg := (step k).2.2.2.1
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show
        Nat.gcd (b (k + 1)) (b k) ≠ 1 by omega)
      have hpk := hpg.trans (Nat.gcd_dvd_right _ _)
      have hps := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpN := ih p hp hpk
      have hpos : 0 < b k := (step k).1.bot_lt
      have admissible (m d B : ℕ) (hm : B < m) (hdm : d ∣ m)
          (hb : ∀ i, d ∣ b i → b i ≤ B) (hm1 : 1 < p * m)
          (hw : wt (p * m) ≠ wt (b k)) : b (k + 1) ≤ p * m := by
        apply candidate_le (by omega) _ (common hp.one_lt (dvd_mul_right _ _) hpk hpos) hw
        intro hmem
        rcases (history _ _).mp hmem with he | ⟨i, _, he⟩
        · omega
        · have hd' : d ∣ p * m := hdm.trans (dvd_mul_left m p)
          have hle := hb i (he ▸ hd')
          rw [he] at hle
          have := Nat.le_mul_of_pos_left m hp.pos
          omega
      have hbound : b (k + 1) ≤ p * (N + 1) := by
        by_cases hw : wt (p * (N + 1)) = wt (b k)
        · have hw' : wt (p * (N - 1)) ≠ wt (b k) := by
            rw [← hw, wt_plus hpN, wt_minus hp.pos hpN.le]
            dsimp [j]
            omega
          have hmul : 1 < p * (N - 1) := lt_of_lt_of_le (by omega)
            (Nat.le_mul_of_pos_left _ hp.pos)
          exact (admissible (N - 1) 7 B7 hlarge.2.1 (seven_minus t)
            (fun i hi => le_of_not_gt fun hgt => h7 i hgt hi) hmul hw').trans
            (Nat.mul_le_mul_left _ (by omega))
        · have hmul : 1 < p * (N + 1) := lt_of_lt_of_le (by omega)
            (Nat.le_mul_of_pos_left _ hp.pos)
          exact admissible (N + 1) 3 B3 (by omega) (three_plus t)
            (fun i hi => le_of_not_gt fun hgt => h3 i hgt hi) hmul hw
      by_contra! hqN
      have hqp : q ≠ p := by omega
      obtain ⟨m, hm⟩ := hps
      have hqm : q ∣ m := (hq.dvd_mul.mp (hm ▸ hd)).resolve_left
        (fun hpq => (hp.eq_one_or_self_of_dvd q hpq).elim hq.ne_one hqp)
      have hml : m ≤ N + 1 := Nat.le_of_mul_le_mul_left (hm ▸ hbound) hp.pos
      have hmpos : 0 < m := by
        by_contra! hh
        have hz : m = 0 := by omega
        have := (step k).2.1
        simp [hm, hz] at this
      have hql := Nat.le_of_dvd hmpos hqm
      have hncomp (v : ℕ) (hv : q = v) (d : ℕ) (hdv : d ∣ v) (hd1 : 1 < d)
          (hdlt : d < v) : False := by
        rcases hq.eq_one_or_self_of_dvd d (hv.symm ▸ hdv) with he | he <;> omega
      rcases (show q = N ∨ q = N + 1 by omega) with he | he
      · exact hncomp N he 2 (by
          obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by dsimp [j]; omega)
          change 2 ∣ 2 ^ j
          rw [hl, pow_succ]
          exact dvd_mul_left _ _) (by decide) (by omega)
      · exact hncomp (N + 1) he 3 (three_plus t) (by decide) (by omega)
  have bounded (L : ℕ) : ∃ B : ℕ, ∀ p ≤ L, p.Prime → ∀ i, p ∣ b i → b i ≤ B := by
    induction L with
    | zero => exact ⟨0, by intro p hp hprime; have := hprime.two_le; omega⟩
    | succ L ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hp : (L + 1).Prime
      · obtain ⟨C, hC⟩ := h (L + 1) hp
        refine ⟨max B C, ?_⟩
        intro p hpL hprime i hi
        by_cases he : p = L + 1
        · subst p
          exact (le_of_not_gt fun hg => hC i hg hi).trans (le_max_right _ _)
        · exact (hB p (by omega) hprime i hi).trans (le_max_left _ _)
      · exact ⟨B, fun p hpL hprime => hB p (by
          have : p ≠ L + 1 := fun he => hp (he ▸ hprime)
          omega) hprime⟩
  obtain ⟨B, hB⟩ := bounded N
  obtain ⟨K, hK⟩ := eventually_gt B
  have hb := (step (K + 1)).1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show b (K + 1) ≠ 1 by omega)
  exact (not_le_of_gt (hK _ (by omega))) (hB p (hlo _ _ hp hd).le hp _ hd)

private theorem appears {x : ℕ} (hx : 1 < x) : ∃ i, b i = x := by
  obtain ⟨p, hp, hr⟩ := recurrent_prime
  by_contra! hmiss
  obtain ⟨K, hK⟩ := eventually_gt x
  have hlate : ∀ i ≥ K, x ∣ b i → wt (b i) = wt x := by
    intro i hi hd
    by_contra hw
    have hle := candidate_le (k := i) (x := x) hx.bot_lt
      (fun hm => by
        rcases (history _ _).mp hm with he | ⟨k, _, he⟩
        · omega
        · exact hmiss k he)
      (common hx dvd_rfl hd (step i).1.bot_lt) (Ne.symm hw)
    exact (not_le_of_gt (hK (i + 1) (by omega))) hle
  obtain ⟨C, hC⟩ := (Set.Finite.bddAbove (s := {y | y ∈ terms K}) (by simp))
  let v := p * x
  have hv : 0 < v := Nat.mul_pos hp.pos hx.bot_lt
  have blocked (j : ℕ) (hj : C + v + wt x + 2 ≤ j) :
      ∀ i, b i ≠ v * (2 ^ j - 1) := by
    intro i he
    have hpow : j < 2 ^ j := Nat.lt_pow_self (by decide)
    have hweight := wt_minus hv (show v ≤ 2 ^ j by omega)
    have hdiv : x ∣ b i := by
      rw [he]
      exact (dvd_mul_left x p).trans (dvd_mul_right _ _)
    by_cases hi : K ≤ i
    · have hw := hlate i hi hdiv
      rw [he, hweight] at hw
      omega
    · have hle : b i ≤ C := hC ((history _ _).mpr (Or.inr ⟨i, by omega, rfl⟩))
      have hmul := Nat.le_mul_of_pos_left (2 ^ j - 1) hv
      omega
  let j := C + v + wt x + 2
  let y := v * (2 ^ j - 1)
  let z := v * (2 ^ (j + 1) - 1)
  have hpow : j < 2 ^ j := Nat.lt_pow_self (by decide)
  have hpow' : j + 1 < 2 ^ (j + 1) := Nat.lt_pow_self (by decide)
  have hwy : wt y = j := wt_minus hv (by change C + v + wt x + 2 < 2 ^ j at hpow; omega)
  have hwz : wt z = j + 1 := wt_minus hv (by change C + v + wt x + 2 + 1 < 2 ^ (j + 1) at hpow'; omega)
  have forced (u : ℕ) (hu : 1 < u) (hd : p ∣ u) (hm : ∀ i, b i ≠ u) :
      ∀ i, p ∣ b i → u < b (i + 1) → wt (b i) = wt u := by
    intro i hi hnext
    by_contra hw
    apply (not_le_of_gt hnext)
    apply candidate_le hu.bot_lt _ (common hp.one_lt hd hi (step i).1.bot_lt) (Ne.symm hw)
    intro hmem
    rcases (history _ _).mp hmem with e | ⟨k, _, e⟩
    · omega
    · exact hm k e
  obtain ⟨L, hL⟩ := eventually_gt (max y z)
  obtain ⟨D, hD⟩ := (Set.Finite.bddAbove (s := {u | u ∈ terms L}) (by simp))
  obtain ⟨i, hi, hpi⟩ := hr D
  have hil : L < i := by
    by_contra! hle
    exact (not_le_of_gt hi) (hD ((history _ _).mpr (Or.inr ⟨i, hle, rfl⟩)))
  have hnext := hL (i + 1) (by omega)
  have h1y : 1 < y := by
    have hmul := Nat.le_mul_of_pos_left (2 ^ j - 1) hv
    change 1 < v * (2 ^ j - 1)
    change C + v + wt x + 2 < 2 ^ j at hpow
    omega
  have h1z : 1 < z := by
    have hmul := Nat.le_mul_of_pos_left (2 ^ (j + 1) - 1) hv
    change 1 < v * (2 ^ (j + 1) - 1)
    change C + v + wt x + 2 + 1 < 2 ^ (j + 1) at hpow'
    omega
  have hpy : p ∣ y := (dvd_mul_right p x).trans (dvd_mul_right _ _)
  have hpz : p ∣ z := (dvd_mul_right p x).trans (dvd_mul_right _ _)
  have ey := forced y h1y hpy (blocked j le_rfl) i hpi ((le_max_left _ _).trans_lt hnext)
  have ez := forced z h1z hpz (blocked (j + 1) (by dsimp [j]; omega)) i hpi
    ((le_max_right _ _).trans_lt hnext)
  omega

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem reverse_first (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]

private theorem reverse_get {i k : ℕ} (h : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = b i := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons]
    by_cases hi : i ≤ k
    · rw [List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih hi]
    · have he : i = k + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
      rw [List.length_reverse, terms_length, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
      rfl

private theorem a_one : a 1 = 1 := by
  simpa [a] using reverse_first 1

private theorem a_shift (i : ℕ) : a (i + 2) = b i := by
  unfold a
  rw [if_neg (by omega : i + 2 ≠ 0)]
  exact reverse_get (by omega)

end OeisA381420Proof

open OMA.S_oeis_a381420 OeisA381420Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381420.main := by
  have split (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases he : n = 1
    · exact Or.inl he
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases split n hn with rfl | ⟨i, rfl⟩
    · rw [a_one]; decide
    · rw [a_shift]; exact (step i).1.le
  · intro n hn m hm he
    rcases split n hn with rfl | ⟨i, rfl⟩ <;>
      rcases split m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_shift] at he
      have := (step j).1
      omega
    · rw [a_one, a_shift] at he
      have := (step i).1
      omega
    · rw [a_shift, a_shift] at he
      rw [b_injective he]
  · intro x hx
    change 1 ≤ x at hx
    by_cases he : x = 1
    · subst x
      exact ⟨1, by decide, a_one⟩
    · obtain ⟨i, hi⟩ := appears (show 1 < x by omega)
      exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_shift i).trans hi⟩
